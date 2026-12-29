#include <Arduino.h>
#include <WiFi.h>
#include <WiFiMulti.h>
#include <HTTPClient.h>
#include <Update.h>
#include <HTTPUpdate.h>
#include <WiFiClientSecure.h>
WiFiMulti wifiMulti;
#include <WebServer.h>
#include <ArduinoJson.h>
#include <ArduinoOTA.h>
#include "driver/gpio.h"
#include <dirent.h>
#include <Wire.h>
#include <LiquidCrystal_I2C.h>
#include <FFat.h>
#define LittleFS FFat
#include <Preferences.h>
#include <ESPmDNS.h>
#include <time.h>

Preferences preferences;
String deviceName = "Loom1";
#include "freertos/FreeRTOS.h"
#include "freertos/task.h"
#include "freertos/event_groups.h"
#include "EspUsbHost.h"
#include "soc/rtc_cntl_reg.h"

EspUsbHost usb;
EspUsbHostMscFS usbFS;
bool usb_mounted = false;
bool usb_device_connected = false;

// --- Default WiFi Credentials (Optional: leave "" to use saved networks only) ---
const char* DEFAULT_SSID = "";
const char* DEFAULT_PASS = "";

String configuredSSID = "";
String configuredPASS = "";

// --- Web Server & NVS (Memory) ---
WebServer server(80);
bool serverStarted = false;
const char* DASHBOARD_USER = "admin";
const char* DASHBOARD_PASS = "Matang!2";

bool checkAuth() {
  if (!server.authenticate(DASHBOARD_USER, DASHBOARD_PASS)) {
    server.requestAuthentication();
    return false;
  }
  return true;
}

// --- LCD Display (I2C) ---
LiquidCrystal_I2C lcd(0x27, 20, 4);

// --- Shift Registers (Outputs) ---
const int SHIFT_SCLK = 4; 
const int SHIFT_OE   = 5; 
const int SDI_PINS[6] = {6, 7, 15, 16, 17, 18};
uint8_t outputStates[6] = {0, 0, 0, 0, 0, 0};

// --- Buttons & Sensor (Inputs) ---
const int SENSOR_PIN    = 10; // Safe pin for Sensor
const int UP_PIN        = 11;
const int DOWN_PIN      = 1;  
const int OK_PIN        = 2;
const int FILE_LIST_PIN = 42; 
const int PAUSE_PIN     = 41; 
const int PIC_UP_PIN    = 40;
const int PIC_DOWN_PIN  = 39;

// --- System Variables ---
enum State { WELCOME, MAIN_MENU, FILE_LIST, LINE_SELECT, REPEAT_SELECT, RUNNING, PAUSED, WIFI_SCAN, WIFI_PASS_ENTER, USB_MENU, USB_FILE_LIST, SAVED_WIFI_LIST, SAVED_WIFI_ACTION };
State currentState = WELCOME;
unsigned long lastInteractionTime = 0;

// --- Cloud & Security Settings ---
const String CLIENT_ID = "HARIOM_TRENDZ";
bool isMachineLocked = false;
volatile bool otaInProgress = false;
unsigned long lastCloudSync = 0;
unsigned long lastKillSwitchCheck = 0;
unsigned long totalActiveWeavingMs = 0;
unsigned long jobStartTime = 0;
TaskHandle_t cloudTask;

struct PicData {
  uint8_t out[6];
};
PicData* ramBuffer = nullptr;
bool otaPostponedThisSession = false;

int savedWifiCount = 0;
String savedWifiSSIDs[3];
String savedWifiPASSs[3];
int savedWifiIndex = 0;
int savedWifiActionIndex = 0;

const int MAX_FILES = 50;
String fileList[MAX_FILES];
int fileSizes[MAX_FILES];
int fileCount = 0;
int currentFileIndex = 0;

int menuIndex = 0;
const int MENU_ITEMS_COUNT = 7;
String MENU_ITEMS[MENU_ITEMS_COUNT] = {"1. Design List", "2. Delete Design", "3. USB Sync", "4. Resume Design", "5. WiFi Setup", "6. Edit WiFi Pass", "7. Update Firmware"};
bool deleting = false;

int usbMenuIndex = 0;
const int USB_MENU_COUNT = 2;
String USB_MENU_ITEMS[USB_MENU_COUNT] = {"1. Copy All", "2. Copy Single"};

int usbFileCount = 0;
String usbFileList[MAX_FILES];
int currentUsbFileIndex = 0;

int startLine = 1;
int totalLines = 0;
int repeatCount = 0;
String currentFileName = "";
int lineSelectCursorPos = 4; // 0=10k, 1=1k, 2=100, 3=10, 4=1

File currentDesignFile;
const int MAX_MARKERS = 500;
int markers[MAX_MARKERS];
int markerCount = 0;

const int OFFSET_INTERVAL = 50;
const int MAX_OFFSETS = 1000;
uint32_t lineOffsets[MAX_OFFSETS];
int offsetCount = 0;

bool stopRunning = false;
bool isPaused = false;
bool webStartRequested = false;
bool isWaitingForSensor = false;
bool webSensorTriggered = false;
int currentLineIndex = 0;
int currentRun = 1;
int pausedLineNumber = 0;
unsigned long lastPicTime = 0;
unsigned long lastSpeedMs = 0;

// --- Efficiency Tracking ---
unsigned long totalRunTimeMs = 0;
unsigned long totalIdleTimeMs = 0;
unsigned long lastTrackingTime = 0;

String formatTime(unsigned long ms) {
  unsigned long seconds = ms / 1000;
  unsigned long hrs = seconds / 3600;
  unsigned long mins = (seconds % 3600) / 60;
  unsigned long secs = seconds % 60;
  char buf[20];
  sprintf(buf, "%02lu:%02lu:%02lu", hrs, mins, secs);
  return String(buf);
}

String getClockString() {
  static String lastTime = "";
  static unsigned long lastCheck = 0;
  if (millis() - lastCheck > 1000 || lastTime == "") {
    lastCheck = millis();
    struct tm timeinfo;
    if (getLocalTime(&timeinfo, 10)) {
      char timeStr[10];
      if ((millis() / 3000) % 2 == 0) {
        strftime(timeStr, sizeof(timeStr), "%H:%M", &timeinfo);
      } else {
        strftime(timeStr, sizeof(timeStr), "%d/%m", &timeinfo);
      }
      lastTime = String(timeStr);
    }
  }
  return lastTime;
}

// ==========================================
// CLOUD SYNC & REMOTE DESIGN MANAGEMENT
// ==========================================
void pushFileListToFirebase(WiFiClientSecure& secureClient, String baseDevUrl) {
  String json = "{";
  File root = LittleFS.open("/");
  bool first = true;
  if (root) {
    int idx = 0;
    while (true) {
      File entry = root.openNextFile();
      if (!entry) break;
      if (!entry.isDirectory()) {
        String name = entry.name();
        if (name.startsWith("/")) name = name.substring(1);
        if (name.endsWith(".csv") || name.endsWith(".CSV")) {
          if (!first) json += ",";
          json += "\"f" + String(idx++) + "\":{\"name\":\"" + name + "\",\"size\":" + String(entry.size()) + "}";
          first = false;
        }
      }
      entry.close();
    }
    root.close();
  }
  json += "}";

  HTTPClient http;
  http.begin(secureClient, baseDevUrl + "/files.json");
  http.addHeader("Content-Type", "application/json");
  http.PUT(json);
  http.end();
}
// Escapes one byte for a JSON string, returns number of chars written
static size_t jsonEsc(uint8_t c, char* out) {
  if (c == '"' || c == '\\') { out[0] = '\\'; out[1] = c;   return 2; }
  if (c == '\n')             { out[0] = '\\'; out[1] = 'n'; return 2; }
  if (c == '\r')             { out[0] = '\\'; out[1] = 'r'; return 2; }
  if (c == '\t')             { out[0] = '\\'; out[1] = 't'; return 2; }
  if (c < 0x20)              { snprintf(out, 7, "\\u%04x", c); return 6; }
  out[0] = c;
  return 1;
}

void exportFileToFirebase(WiFiClientSecure& client, const String& baseDevUrl,
                          const String& path, const String& name) {
  File f = LittleFS.open(path, "r");
  if (!f) { Serial.println("Export: cannot open " + path); return; }

  uint8_t chunk[256];
  char esc[8];
  size_t n, dataLen = 0;

  // Pass 1: measure the escaped size
  while ((n = f.read(chunk, sizeof(chunk))) > 0)
    for (size_t i = 0; i < n; i++) dataLen += jsonEsc(chunk[i], esc);

  String head = "{\"name\":\"" + name + "\",\"data\":\"";
  size_t total = head.length() + dataLen + 2;   // 2 for closing "}

  char* body = (char*)ps_malloc(total);
  if (!body) body = (char*)malloc(total);
  if (!body) {
    Serial.printf("Export: no memory for %u bytes\n", total);
    f.close();
    return;
  }

  // Pass 2: fill the buffer
  memcpy(body, head.c_str(), head.length());
  size_t pos = head.length();
  f.seek(0);
  while ((n = f.read(chunk, sizeof(chunk))) > 0) {
    for (size_t i = 0; i < n; i++) {
      size_t k = jsonEsc(chunk[i], esc);
      if (pos + k + 2 > total) break;
      memcpy(body + pos, esc, k);
      pos += k;
    }
  }
  f.close();
  body[pos++] = '"';
  body[pos++] = '}';

  HTTPClient http;
  http.setTimeout(20000);
  http.begin(client, baseDevUrl + "/file_outbox.json");
  http.addHeader("Content-Type", "application/json");
  int code = http.PUT((uint8_t*)body, pos);
  Serial.printf("Export: %u bytes, HTTP %d, heap %u, psram %u\n",
                pos, code, ESP.getFreeHeap(), ESP.getFreePsram());
  http.end();
  free(body);
}
void cloudSyncTask(void * parameter) {
  while(true) {
    if (otaInProgress) {
      vTaskDelay(500 / portTICK_PERIOD_MS);
      continue;
    }

    if (WiFi.status() == WL_CONNECTED) {
      WiFiClientSecure secureClient;
      secureClient.setInsecure(); // Bypass SSL cert validation to prevent handshake panics
      
      HTTPClient http;
      
      String safeDeviceName = deviceName;
      safeDeviceName.replace(" ", "_"); // Firebase keys shouldn't have spaces
      
      String FIREBASE_BASE = "https://looms-de109-default-rtdb.firebaseio.com/clients/" + CLIENT_ID + "/devices/";
      String baseDevUrl = FIREBASE_BASE + safeDeviceName;
      
      String statusUrl = baseDevUrl + "/status.json";
      String killUrl = baseDevUrl + "/locked.json";
      String commandUrl = baseDevUrl + "/command.json";

      // 1. Check Kill Switch every 5 seconds
      if (!otaInProgress && (millis() - lastKillSwitchCheck > 5000 || lastKillSwitchCheck == 0)) {
         http.begin(secureClient, killUrl);
         int httpCode = http.GET();
         if (httpCode == HTTP_CODE_OK) {
            String payload = http.getString();
            if (payload == "true") {
               isMachineLocked = true;
            } else {
               isMachineLocked = false;
            }
         }
         http.end();
         lastKillSwitchCheck = millis();
      }
      
      // 1.5 Check for Remote Commands (OTA, Restart, Design Transfer) every 5 seconds
      static unsigned long lastCommandCheck = 0;
      static bool filesSyncedOnce = false;

      if (!filesSyncedOnce && !otaInProgress) {
        pushFileListToFirebase(secureClient, baseDevUrl);
        filesSyncedOnce = true;
      }

      if (!otaInProgress && (millis() - lastCommandCheck > 5000 || lastCommandCheck == 0)) {
          String pendingAction = "";
          String pendingFilename = "";
          String pendingUrl = "";
          bool clearCommand = false;

          http.begin(secureClient, commandUrl);
          if (http.GET() == HTTP_CODE_OK) {
             String payload = http.getString();
             if (payload != "null" && payload.length() > 5) {
                 DynamicJsonDocument doc(1024);
                 if (!deserializeJson(doc, payload)) {
                     if (doc.containsKey("update_url")) {
                         Preferences pref;
                         pref.begin("wifi", false);
                         pref.putString("ota_url", doc["update_url"].as<String>());
                         pref.end();
                         otaPostponedThisSession = false;
                         clearCommand = true;
                     }
                     if (doc.containsKey("action")) {
                         pendingAction = doc["action"].as<String>();
                         pendingFilename = doc["filename"] | "";
                         pendingUrl = doc["url"] | "";
                         clearCommand = true;
                     }
                 }
             }
          }
          http.end();

          // Always clear command.json FIRST (prevents reboot loops on restart)
          if (clearCommand) {
              http.begin(secureClient, commandUrl);
              http.addHeader("Content-Type", "application/json");
              http.PUT("null");
              http.end();
          }

          // Execute the requested remote action
          if (pendingAction == "restart") {
              delay(500);
              ESP.restart();
          }
          else if (pendingAction == "list_files") {
              pushFileListToFirebase(secureClient, baseDevUrl);
          }
          else if (pendingAction == "delete_file" && pendingFilename.length() > 0) {
              String path = pendingFilename.startsWith("/") ? pendingFilename : "/" + pendingFilename;
              LittleFS.remove(path);
              pushFileListToFirebase(secureClient, baseDevUrl);
          }
                    else if (pendingAction == "export_file" && pendingFilename.length() > 0) {
              String path = pendingFilename.startsWith("/") ? pendingFilename : "/" + pendingFilename;
              exportFileToFirebase(secureClient, baseDevUrl, path, pendingFilename);
          }
          else if (pendingAction == "import_file" && pendingFilename.length() > 0) {
              http.begin(secureClient, baseDevUrl + "/file_inbox.json");
              if (http.GET() == HTTP_CODE_OK) {
                  String inboxPayload = http.getString();
                  DynamicJsonDocument inDoc(inboxPayload.length() + 1024);
                  if (!deserializeJson(inDoc, inboxPayload) && inDoc.containsKey("data")) {
                      String path = pendingFilename.startsWith("/") ? pendingFilename : "/" + pendingFilename;
                      File f = LittleFS.open(path, "w");
                      if (f) {
                          f.print(inDoc["data"].as<String>());
                          f.close();
                      }
                  }
              }
              http.end();
              // Clear inbox and refresh file list
              http.begin(secureClient, baseDevUrl + "/file_inbox.json");
              http.addHeader("Content-Type", "application/json");
              http.PUT("null");
              http.end();
              pushFileListToFirebase(secureClient, baseDevUrl);
          }
          else if (pendingAction == "download_url" && pendingFilename.length() > 0 && pendingUrl.startsWith("http")) {
              String path = pendingFilename.startsWith("/") ? pendingFilename : "/" + pendingFilename;
              http.begin(secureClient, pendingUrl);
              if (http.GET() == HTTP_CODE_OK) {
                  File f = LittleFS.open(path, "w");
                  if (f) {
                      http.writeToStream(&f);
                      f.close();
                  }
              }
              http.end();
              pushFileListToFirebase(secureClient, baseDevUrl);
          }

          lastCommandCheck = millis();
      }

      // 2. Push to Firebase every 2 seconds
      if (!otaInProgress && (millis() - lastCloudSync > 2000)) {
          http.begin(secureClient, statusUrl);
          http.addHeader("Content-Type", "application/json");
          unsigned long jobTotalSec = (jobStartTime > 0 && currentState == RUNNING) ? (millis() - jobStartTime) / 1000 : 0;
          
          String json = "{";
          json += "\"file\":\"" + currentFileName + "\",";
          json += "\"line\":" + String(currentLineIndex + 1) + ",";
          json += "\"total\":" + String(totalLines) + ",";
          json += "\"run\":" + String(currentRun) + ",";
          json += "\"repeat\":" + String(repeatCount) + ",";
          json += "\"spd\":\"" + (lastSpeedMs > 0 ? String(lastSpeedMs) + "ms" : "--") + "\",";
          json += "\"active_sec\":" + String(totalActiveWeavingMs / 1000) + ",";
          json += "\"total_sec\":" + String(jobTotalSec) + ",";
          json += "\"state\":\"" + String(currentState == RUNNING ? "RUNNING" : (isPaused ? "PAUSED" : "IDLE")) + "\"";
          if (isMachineLocked) json += ",\"locked\":true";
          json += "}";
          
          http.PUT(json);
          http.end();
          lastCloudSync = millis();
      }
    }
    vTaskDelay(500 / portTICK_PERIOD_MS);
  }
}

String getCurrentDate() {
    struct tm timeinfo;
    if (!getLocalTime(&timeinfo)) return "";
    char dateString[20];
    strftime(dateString, sizeof(dateString), "%Y-%m-%d", &timeinfo);
    return String(dateString);
}

void pushHistoryToFirebase(String reason) {
    if (WiFi.status() != WL_CONNECTED) return;
    
    String currentDate = getCurrentDate();
    if (currentDate == "") return; // NTP not synced yet
    
    struct tm timeinfo;
    getLocalTime(&timeinfo);
    char timeString[20];
    strftime(timeString, sizeof(timeString), "%H:%M:%S", &timeinfo);

    unsigned long jobTotalSec = (jobStartTime > 0) ? (millis() - jobStartTime) / 1000 : 0;
    
    String safeDeviceName = deviceName;
    safeDeviceName.replace(" ", "_");
    
    String FIREBASE_BASE = "https://looms-de109-default-rtdb.firebaseio.com/clients/" + CLIENT_ID + "/devices/";
    String historyUrl = FIREBASE_BASE + safeDeviceName + "/history/" + currentDate + ".json";
    
    String json = "{";
    json += "\"time\":\"" + String(timeString) + "\",";
    json += "\"event\":\"" + reason + "\",";
    json += "\"design\":\"" + currentFileName + "\",";
    json += "\"pics\":" + String(currentLineIndex + (reason == "STOPPED" || reason == "FINISHED" ? 1 : 0)) + ",";
    json += "\"total_pics\":" + String(totalLines) + ",";
    json += "\"total_sec\":" + String(jobTotalSec) + ",";
    json += "\"active_sec\":" + String(totalActiveWeavingMs / 1000);
    json += "}";
    
    WiFiClientSecure secureClient;
    secureClient.setInsecure();
    HTTPClient http;
    http.begin(secureClient, historyUrl);
    http.addHeader("Content-Type", "application/json");
    http.POST(json); // POST appends a new unique ID
    http.end();
}

// ==========================================
// WIFI & WEB SERVER (FILE UPLOAD)
// ==========================================
void setupWiFiAndServer() {
  WiFi.mode(WIFI_STA); // Ensure LwIP / TCP-IP stack is always initialized
  preferences.begin("wifi", true);
  
  bool hasNetwork = false;

  // Hardcoded Wi-Fi for immediate connection on boot (if set)
  if (strlen(DEFAULT_SSID) > 0) {
    wifiMulti.addAP(DEFAULT_SSID, DEFAULT_PASS);
    hasNetwork = true;
    configuredSSID = DEFAULT_SSID;
    configuredPASS = DEFAULT_PASS;
  }

  for (int i = 0; i < 3; i++) {
    String s = preferences.getString(("ssid" + String(i)).c_str(), "");
    String p = preferences.getString(("pass" + String(i)).c_str(), "");
    s.trim(); p.trim();
    if (s.length() > 0) {
      wifiMulti.addAP(s.c_str(), p.c_str());
      hasNetwork = true;
      if (i == 0) {
        configuredSSID = s;
        configuredPASS = p;
      }
    }
  }
  
  if (!hasNetwork) {
    String legacySsid = preferences.getString("ssid", "");
    String legacyPass = preferences.getString("pass", "");
    legacySsid.trim(); legacyPass.trim();
    if (legacySsid.length() > 0) {
      wifiMulti.addAP(legacySsid.c_str(), legacyPass.c_str());
      hasNetwork = true;
      configuredSSID = legacySsid;
      configuredPASS = legacyPass;
    }
  }
  
  Serial.println("=== WiFi Config ===");
  Serial.println("Primary SSID: [" + configuredSSID + "]");
  Serial.println("Primary PASS: [" + configuredPASS + "]");
  Serial.println("===================");

  if (hasNetwork) {
    lcd.clear();
    lcd.print("Connecting WiFi...");
    
    String savedIP = preferences.getString("staticIP", "");
    preferences.end();
    
    if (savedIP.length() > 6 && savedIP.indexOf('.') > 0) {
      IPAddress ip;
      if (ip.fromString(savedIP)) {
        IPAddress gateway(ip[0], ip[1], ip[2], 1);
        IPAddress subnet(255, 255, 255, 0);
        IPAddress dns(8, 8, 8, 8);
        WiFi.config(ip, gateway, subnet, dns);
      }
    }
    
    int timeout = 0;
    while (wifiMulti.run() != WL_CONNECTED && timeout < 10) {
      delay(500);
      timeout++;
    }
  } else {
    preferences.end();
  }
  
  // Generate a unique fallback name from the chip's MAC address (e.g., "Loom-A3F2")
  uint64_t chipid = ESP.getEfuseMac();
  char autoName[20];
  sprintf(autoName, "Loom-%04X", (uint16_t)(chipid >> 32));

  preferences.begin("loom", true);
  deviceName = preferences.getString("devName", String(autoName));
  preferences.end();
  
  if (WiFi.status() == WL_CONNECTED) {
    configTime(19800, 0, "pool.ntp.org", "time.nist.gov"); // IST Time (GMT+5:30)
    
    MDNS.begin(deviceName.c_str());
    ArduinoOTA.setHostname(deviceName.c_str());
    ArduinoOTA.begin();
    
    // Spawn Cloud Sync Task on Core 0 (Network Core) with 20KB stack
    xTaskCreatePinnedToCore(
      cloudSyncTask,
      "CloudSyncTask",
      20480,
      NULL,
      1,
      &cloudTask,
      0
    );
    
    lcd.clear();
    lcd.setCursor(0, 0); lcd.print("WiFi Connected!");
    lcd.setCursor(0, 1); lcd.print("Name: " + deviceName);
    lcd.setCursor(0, 2); lcd.print(WiFi.localIP().toString());
    delay(2000);
  } else {
    // Start Hotspot (AP) Mode so you can configure Wi-Fi from your phone
    WiFi.mode(WIFI_AP_STA);
    String apName = deviceName + "-Setup";
    WiFi.softAP(apName.c_str(), "12345678");

    lcd.clear();
    lcd.setCursor(0, 0); lcd.print("WiFi Setup Mode");
    lcd.setCursor(0, 1); lcd.print("AP:" + apName.substring(0, 17));
    lcd.setCursor(0, 2); lcd.print("Pass: 12345678");
    lcd.setCursor(0, 3); lcd.print("IP: 192.168.4.1");
    delay(3000);
  }
  
  server.on("/", HTTP_GET, []() {
        // If not connected to a router, show a simple phone Wi-Fi Setup page
        if (WiFi.status() != WL_CONNECTED) {
          String html = "<!DOCTYPE html><html><head><meta charset='UTF-8'><meta name='viewport' content='width=device-width,initial-scale=1'>";
          html += "<style>body{font-family:sans-serif;background:#0f172a;color:#fff;padding:20px;}";
          html += "input,button{width:100%;padding:12px;margin:8px 0;border-radius:8px;border:none;box-sizing:border-box;font-size:16px;}";
          html += "button{background:#10b981;color:#fff;font-weight:bold;cursor:pointer;}</style></head><body>";
          html += "<h2>" + deviceName + " Wi-Fi Setup</h2>";
          html += "<form action='/save_ap_wifi' method='GET'>";
          html += "<input name='ssid' placeholder='Wi-Fi Name (SSID)' required>";
          html += "<input name='pass' type='password' placeholder='Wi-Fi Password'>";
          html += "<button type='submit'>Save & Reboot</button></form></body></html>";
          server.send(200, "text/html", html);
          return;
        }

        if (!checkAuth()) return;
        server.sendHeader("Connection", "close");
        String html = "<!DOCTYPE html><html><head><meta charset='UTF-8'><meta name='viewport' content='width=device-width, initial-scale=1'>";
        html += "<style>body{font-family:'Segoe UI',Roboto,sans-serif; background:#0f172a; color:#e2e8f0; margin:0; padding:20px;}";
        html += ".container{max-width:900px; margin:auto;}";
        html += ".header{background:linear-gradient(135deg, #3b82f6, #8b5cf6); padding:20px; border-radius:12px; margin-bottom:20px; box-shadow:0 4px 15px rgba(0,0,0,0.3); display:flex; justify-content:space-between; align-items:center;}";
        html += "h1{margin:0; font-size:24px; color:#fff;}";
        html += ".metrics-grid{display:grid; grid-template-columns:repeat(auto-fit, minmax(200px, 1fr)); gap:15px; margin-bottom:20px;}";
        html += ".metric-card{background:#1e293b; padding:20px; border-radius:12px; border:1px solid #334155; text-align:center; box-shadow:0 4px 6px rgba(0,0,0,0.2);}";
        html += ".metric-card h3{margin:0 0 10px 0; color:#94a3b8; font-size:12px; text-transform:uppercase;}";
        html += ".metric-card .val{font-size:28px; font-weight:bold; color:#fff;}";
        html += ".card{background:#1e293b; padding:20px; border-radius:12px; border:1px solid #334155; margin-bottom:20px;}";
        html += ".card h3{margin-top:0; color:#f8fafc; border-bottom:1px solid #334155; padding-bottom:10px;}";
        html += "button{padding:12px 20px; border:none; border-radius:8px; font-weight:bold; cursor:pointer; color:white; transition:all 0.2s; margin:5px;}";
        html += ".btn-start{background:#10b981;} .btn-start:hover{background:#059669;}";
        html += ".btn-pause{background:#f59e0b;} .btn-pause:hover{background:#d97706;}";
        html += ".btn-stop{background:#ef4444;} .btn-stop:hover{background:#dc2626;}";
        html += ".btn-sim{background:#3b82f6;} .btn-sim:hover{background:#2563eb;}";
        html += "input, select{padding:10px; border-radius:8px; border:1px solid #475569; background:#0f172a; color:white; margin:5px; outline:none;}";
        html += ".sdi-module{background:#0f172a; padding:15px; border-radius:8px; border:1px solid #334155; text-align:center;}";
        html += ".sdi-bits{display:flex; justify-content:center; gap:5px; margin:10px 0;}";
        html += ".bit{width:14px; height:14px; border-radius:50%;}";
        html += ".eff-high{color:#10b981;} .eff-med{color:#f59e0b;} .eff-low{color:#ef4444;}";
        html += "</style>";
        
        html += "<script>function fetchFiles(){ fetch('/get_files').then(r=>r.json()).then(data=>{ let s=document.getElementById('fileSel'); s.innerHTML=''; data.forEach(f=>{ let o=document.createElement('option'); o.value=f; o.innerText=f; s.appendChild(o); }); }); }";
        html += "function act(action){ let f=document.getElementById('fileSel').value; let r=document.getElementById('repInp').value; let q = (action==='start'? '?file='+f+'&repeat='+r : ''); fetch('/'+action+q); }";
        html += "function drawBins(bins) { let h=''; bins.forEach((bin, idx) => { let str=''; if(bin==='11111111') str='ALL'; else if(bin==='00000000') str='0'; else { for(let i=0; i<8; i++) { if(bin.charAt(i)==='1') str+=(i+1); } } h += '<div class=\"sdi-module\"><div style=\"color:#94a3b8;font-size:12px;\">Module ' + (idx+1) + '</div><div class=\"sdi-bits\">'; for(let i=0; i<8; i++) { let c = bin.charAt(i) === '0' ? '#334155' : '#10b981'; h += '<div class=\"bit\" style=\"background:' + c + ';\"></div>'; } h += '</div><div style=\"font-weight:bold;\">' + str + '</div></div>'; }); document.getElementById('sdi-grid').innerHTML = h; }";
        html += "function saveName(){ let n=document.getElementById('devName').value; fetch('/set_name?name='+n).then(r=>r.text()).then(t=>alert(t)); }";
        html += "function saveIP(){ let ip=document.getElementById('staticIp').value; fetch('/set_ip?ip='+ip).then(r=>r.text()).then(t=>alert(t)); }";
        html += "function saveWifi(){ let s=document.getElementById('wifiSsid').value; let p=document.getElementById('wifiPass').value; if(!s){alert('Enter SSID');return;} fetch('/add_wifi?ssid='+encodeURIComponent(s)+'&pass='+encodeURIComponent(p)).then(r=>r.text()).then(t=>{alert(t);document.getElementById('wifiSsid').value='';document.getElementById('wifiPass').value='';}); }";
        html += "function upCSV(){ let f=document.getElementById('upFile').files[0]; if(!f){alert('Select file');return;} let fd=new FormData(); fd.append('update', f); fetch('/upload', {method:'POST', body:fd}).then(r=>{if(r.ok){alert('Uploaded!');fetchFiles();}else{alert('Failed');}}); }";
        
        html += "setInterval(function(){ fetch('/status').then(r=>r.json()).then(data=>{";
        html += "document.title = data.name + ' Dashboard'; document.getElementById('titleName').innerText = data.name; if(data.ip) document.getElementById('ipBadge').innerText = data.ip;";
        html += "document.getElementById('file').innerText = data.file; document.getElementById('line').innerText = data.line + ' / ' + data.total + (data.nxt !== undefined && data.nxt !== -1 ? ' (NXT: ' + data.nxt + ')' : '');";
        html += "document.getElementById('state').innerText = data.state;";
        html += "document.getElementById('idle').innerText = data.idle_time || '00:00:00'; document.getElementById('run').innerText = data.run_time || '00:00:00';";
        html += "let eff = parseFloat(data.efficiency) || 0; let effEl = document.getElementById('eff'); effEl.innerText = data.efficiency || '0%';";
        html += "effEl.className = 'val ' + (eff >= 80 ? 'eff-high' : eff >= 50 ? 'eff-med' : 'eff-low');";
        html += "if(data.bins) drawBins(data.bins); }); }, 1000); window.onload=fetchFiles;</script>";
        
        html += "</head><body><div class='container'>";
        html += "<div class='header'><div style='display:flex; align-items:center; gap:12px;'><h1 id='titleName'>Loom Control</h1><span id='ipBadge' style='background:rgba(0,0,0,0.25); padding:4px 12px; border-radius:8px; font-size:14px; color:#cbd5e1; font-family:monospace; border:1px solid rgba(255,255,255,0.1);'>--</span></div><span id='state' style='background:rgba(255,255,255,0.2); padding:5px 15px; border-radius:20px; font-weight:bold; font-size:14px; text-transform:uppercase;'>Loading...</span></div>";
        html += "<div class='metrics-grid'>";
        html += "<div class='metric-card'><h3>Efficiency</h3><div class='val' id='eff'>0%</div></div>";
        html += "<div class='metric-card'><h3>Working Hours</h3><div class='val' id='run'>00:00:00</div></div>";
        html += "<div class='metric-card'><h3>Stoppage Time</h3><div class='val' id='idle'>00:00:00</div></div>";
        html += "<div class='metric-card'><h3>Current Design</h3><div class='val' style='font-size:18px;' id='file'>--</div><div style='color:#94a3b8; font-size:14px; margin-top:5px;'>PIC: <span id='line'>0/0</span></div></div>";
        html += "</div>";
        html += "<div class='card'><h3>Live SDI Output</h3><div id='sdi-grid' style='display:grid; grid-template-columns:repeat(auto-fit, minmax(110px, 1fr)); gap:15px;'></div></div>";
        html += "<div class='card'><h3>Control Panel</h3><select id='fileSel'></select><input type='number' id='repInp' value='1' style='width:60px;' title='Repeat Count'><button class='btn-start' onclick=\"act('start')\">&#9654; START</button><button class='btn-pause' onclick=\"act('pause')\">&#10074;&#10074; PAUSE/RESUME</button><button class='btn-stop' onclick=\"act('stop')\">&#9632; STOP</button><button class='btn-sim' onclick=\"act('simulate_sensor')\">Simulate Sensor</button></div>";
        html += "<div class='card'><h3>Settings & Upload</h3><input type='text' id='devName' placeholder='New Machine Name'><button class='btn-sim' onclick='saveName()'>Save Name</button>";
        html += "<input type='text' id='staticIp' placeholder='Fixed IP (e.g. 192.168.1.101)' style='width:185px;'><button class='btn-sim' onclick='saveIP()'>Set Fixed IP</button>";
        html += "<div style='margin-top:15px; border-top:1px solid #334155; padding-top:15px;'><input type='text' id='wifiSsid' placeholder='WiFi Name (SSID)' style='width:150px;'><input type='password' id='wifiPass' placeholder='Password' style='width:150px;'><button class='btn-sim' onclick='saveWifi()'>Add WiFi</button></div>";
        html += "<div style='margin-top:15px; border-top:1px solid #334155; padding-top:15px;'><input type='file' id='upFile' style='background:transparent; border:none;'><button class='btn-sim' onclick='upCSV()' style='padding:8px 15px;'>Upload CSV</button></div></div>";
        html += "</div></body></html>";
        server.send(200, "text/html", html);
      });

      server.on("/save_ap_wifi", HTTP_GET, []() {
        if (server.hasArg("ssid")) {
          String newSsid = server.arg("ssid");
          String newPass = server.arg("pass");
          newSsid.trim(); newPass.trim();
          if (newSsid.length() > 0) {
            preferences.begin("wifi", false);
            String s0 = preferences.getString("ssid0", "");
            String p0 = preferences.getString("pass0", "");
            String s1 = preferences.getString("ssid1", "");
            String p1 = preferences.getString("pass1", "");
            if (s0 != newSsid) {
              preferences.putString("ssid2", s1);
              preferences.putString("pass2", p1);
              preferences.putString("ssid1", s0);
              preferences.putString("pass1", p0);
            }
            preferences.putString("ssid0", newSsid);
            preferences.putString("pass0", newPass);
            preferences.end();

            server.send(200, "text/html", "<!DOCTYPE html><html><body style='font-family:sans-serif;background:#0f172a;color:#fff;padding:20px;'><h2>Saved! Rebooting loom...</h2></body></html>");
            delay(1500);
            ESP.restart();
            return;
          }
        }
        server.send(400, "text/plain", "SSID cannot be empty");
      });

      server.on("/set_name", HTTP_GET, []() {
        if (!checkAuth()) return;
        if (server.hasArg("name")) {
          deviceName = server.arg("name");
          preferences.begin("loom", false);
          preferences.putString("devName", deviceName);
          preferences.end();
          MDNS.begin(deviceName.c_str());
          server.sendHeader("Access-Control-Allow-Origin", "*");
          server.send(200, "text/plain", "Name updated to: " + deviceName + ". Reboot required for mDNS changes to fully propagate across network.");
        }
      });
      
      server.on("/set_ip", HTTP_GET, []() {
        if (!checkAuth()) return;
        if (server.hasArg("ip")) {
          String newIP = server.arg("ip");
          newIP.trim();
          preferences.begin("wifi", false);
          preferences.putString("staticIP", newIP);
          preferences.end();
          server.sendHeader("Access-Control-Allow-Origin", "*");
          if (newIP.length() == 0 || newIP == "0.0.0.0" || newIP.equalsIgnoreCase("DHCP")) {
            server.send(200, "text/plain", "Static IP cleared. Will use automatic DHCP on next boot.");
          } else {
            server.send(200, "text/plain", "Fixed IP set to: " + newIP + ". Please reboot the machine to connect with this permanent IP.");
          }
        }
      });
      
      server.on("/add_wifi", HTTP_GET, []() {
        if (!checkAuth()) return;
        if (server.hasArg("ssid") && server.hasArg("pass")) {
           String newSsid = server.arg("ssid");
           String newPass = server.arg("pass");
           newSsid.trim(); newPass.trim();
           if (newSsid.length() > 0) {
             preferences.begin("wifi", false);
             String s0 = preferences.getString("ssid0", "");
             String p0 = preferences.getString("pass0", "");
             String s1 = preferences.getString("ssid1", "");
             String p1 = preferences.getString("pass1", "");
             if (s0 != newSsid) {
               preferences.putString("ssid2", s1);
               preferences.putString("pass2", p1);
               preferences.putString("ssid1", s0);
               preferences.putString("pass1", p0);
             }
             preferences.putString("ssid0", newSsid);
             preferences.putString("pass0", newPass);
             preferences.end();
             wifiMulti.addAP(newSsid.c_str(), newPass.c_str());
             server.sendHeader("Access-Control-Allow-Origin", "*");
             server.send(200, "text/plain", "WiFi Network Added Successfully!\nIt has been saved to the device memory. It will seamlessly auto-connect to this network if its signal is stronger.");
           } else {
             server.sendHeader("Access-Control-Allow-Origin", "*");
             server.send(400, "text/plain", "SSID cannot be empty.");
           }
        }
      });
      
      server.on("/reset_stats", HTTP_GET, []() {
        if (!checkAuth()) return;
        totalRunTimeMs = 0;
        totalIdleTimeMs = 0;
        server.sendHeader("Access-Control-Allow-Origin", "*");
        server.send(200, "text/plain", "Efficiency Stats Reset Successfully!");
      });

      // --- REMOTE CONTROL ENDPOINTS ---
      server.on("/get_files", HTTP_GET, []() {
        if (!checkAuth()) return;
        loadFileList();
        String json = "[";
        for (int i=0; i<fileCount; i++) {
          json += "\"" + fileList[i] + "\"";
          if (i < fileCount-1) json += ",";
        }
        json += "]";
        server.sendHeader("Access-Control-Allow-Origin", "*");
        server.send(200, "application/json", json);
      });

      server.on("/start", HTTP_GET, []() {
        if (!checkAuth()) return;
        if (server.hasArg("file")) {
          currentFileName = server.arg("file");
          totalLines = countTotalLines(currentFileName);
          startLine = 1;
          repeatCount = server.hasArg("repeat") ? server.arg("repeat").toInt() : 1;
          webStartRequested = true;
          server.sendHeader("Access-Control-Allow-Origin", "*");
          server.send(200, "text/plain", "Starting loom...");
        } else {
          server.sendHeader("Access-Control-Allow-Origin", "*");
          server.send(400, "text/plain", "Missing file parameter");
        }
      });

      server.on("/simulate_sensor", HTTP_GET, []() {
        if (!checkAuth()) return;
        webSensorTriggered = true;
        server.sendHeader("Access-Control-Allow-Origin", "*");
        server.send(200, "text/plain", "Sensor Triggered!");
      });

      server.on("/stop", HTTP_GET, []() {
        if (!checkAuth()) return;
        stopRunning = true;
        isPaused = false;
        server.sendHeader("Access-Control-Allow-Origin", "*");
        server.send(200, "text/plain", "Emergency Stop Triggered");
      });

      server.on("/pause", HTTP_GET, []() {
        if (!checkAuth()) return;
        if (currentState == RUNNING || currentState == PAUSED) {
          isPaused = !isPaused;
          server.sendHeader("Access-Control-Allow-Origin", "*");
          server.send(200, "text/plain", isPaused ? "Machine Paused" : "Machine Resumed");
        } else {
          server.sendHeader("Access-Control-Allow-Origin", "*");
          server.send(400, "text/plain", "Machine is not running");
        }
      });
      // --------------------------------

      // Endpoint for the phone to fetch live data without refreshing the page
      server.on("/status", HTTP_GET, []() {
        if (!checkAuth()) return;
        String stateStr = "IDLE";
        if (currentState == RUNNING) {
          if (isWaitingForSensor) stateStr = "WAITING SENSOR";
          else stateStr = "RUNNING";
        }
        if (currentState == PAUSED) stateStr = "PAUSED";
        
        float eff = 0;
        if ((totalRunTimeMs + totalIdleTimeMs) > 0) {
          eff = ((float)totalRunTimeMs / (float)(totalRunTimeMs + totalIdleTimeMs)) * 100.0;
        }
        
        int nextMarker = -1;
        for (int i = 0; i < markerCount; i++) {
          if (markers[i] > (currentLineIndex + 1)) {
            nextMarker = markers[i];
            break;
          }
        }
        
        String json = "{";
        json += "\"nxt\":" + String(nextMarker) + ",";
        json += "\"name\":\"" + deviceName + "\",";
        json += "\"ip\":\"" + WiFi.localIP().toString() + "\",";
        json += "\"file\":\"" + currentFileName + "\",";
        json += "\"line\":" + String(currentLineIndex) + ",";
        json += "\"total\":" + String(totalLines) + ",";
        json += "\"speed\":" + String(lastSpeedMs) + ",";
        json += "\"state\":\"" + stateStr + "\",";
        json += "\"idle_time\":\"" + formatTime(totalIdleTimeMs) + "\",";
        json += "\"run_time\":\"" + formatTime(totalRunTimeMs) + "\",";
        json += "\"efficiency\":\"" + String(eff, 1) + "%\",";
        
        json += "\"bins\":[";
        for (int i=0; i<6; i++) {
          json += "\"";
          for (int b=7; b>=0; b--) {
            json += String((outputStates[i] >> b) & 1);
          }
          json += "\"";
          if (i < 5) json += ",";
        }
        json += "]";
        
        json += "}";
        server.sendHeader("Access-Control-Allow-Origin", "*");
        server.send(200, "application/json", json);
      });

      server.on("/upload", HTTP_POST, []() {
        if (!checkAuth()) return;
        server.send(200, "text/plain", "File Uploaded Successfully! You can now select it on the LCD.");
      }, []() {
        HTTPUpload& upload = server.upload();
        if (upload.status == UPLOAD_FILE_START) {
          String filename = upload.filename;
          if (!filename.startsWith("/")) filename = "/" + filename;
          LittleFS.open(filename, "w").close();
        } else if (upload.status == UPLOAD_FILE_WRITE) {
          String filename = upload.filename;
          if (!filename.startsWith("/")) filename = "/" + filename;
          File uploadFile = LittleFS.open(filename, "a");
          if (uploadFile) {
            uploadFile.write(upload.buf, upload.currentSize);
            uploadFile.close();
          }
        }
      });

  /* HTTP OTA UPDATE (LOCAL) */
  server.on("/update", HTTP_GET, []() {
      if (!checkAuth()) return;
      server.sendHeader("Connection", "close");
      String html = "<!DOCTYPE html><html><head><meta charset='UTF-8'><meta name='viewport' content='width=device-width, initial-scale=1'>";
      html += "<style>body{font-family:sans-serif; background:#0f172a; color:#e2e8f0; padding:20px;}";
      html += ".card{background:#1e293b; padding:20px; border-radius:12px; max-width:400px; margin:auto;}</style></head>";
      html += "<body><div class='card'><h2>Upload Firmware (.bin)</h2>";
      html += "<form method='POST' action='/update' enctype='multipart/form-data'>";
      html += "<input type='file' name='update' accept='.bin' style='margin-bottom:15px; width:100%;'>";
      html += "<button type='submit' style='padding:10px 20px; background:#10b981; border:none; border-radius:8px; color:white; cursor:pointer;'>Update Machine</button>";
      html += "</form></div></body></html>";
      server.send(200, "text/html", html);
  });
  
  server.on("/update", HTTP_POST, []() {
    server.sendHeader("Connection", "close");
    server.send(200, "text/plain", (Update.hasError()) ? "UPDATE FAILED" : "UPDATE SUCCESS! REBOOTING...");
    delay(1000);
    ESP.restart();
  }, []() {
    HTTPUpload& upload = server.upload();
    if (upload.status == UPLOAD_FILE_START) {
      otaInProgress = true;
      Serial.printf("Update: %s\n", upload.filename.c_str());
      if (!Update.begin(UPDATE_SIZE_UNKNOWN)) { 
        Update.printError(Serial);
      }
    } else if (upload.status == UPLOAD_FILE_WRITE) {
      if (Update.write(upload.buf, upload.currentSize) != upload.currentSize) {
        Update.printError(Serial);
      }
    } else if (upload.status == UPLOAD_FILE_END) {
      if (Update.end(true)) {
        Serial.printf("Update Success: %u\nRebooting...\n", upload.totalSize);
      } else {
        Update.printError(Serial);
        otaInProgress = false;
      }
    }
  });
      
  server.begin();
  serverStarted = true;
}

// ==========================================
// USB FLASH DRIVE SYNC
// ==========================================
void showUsbMenu() {
  currentState = USB_MENU;
  usbMenuIndex = 0;
  updateUsbMenuDisplay();
}

void updateUsbMenuDisplay() {
  lcd.clear();
  for (int i = 0; i < USB_MENU_COUNT; i++) {
    lcd.setCursor(0, i);
    if (i == usbMenuIndex) lcd.print(">");
    else lcd.print(" ");
    lcd.print(USB_MENU_ITEMS[i]);
  }
}

void loadUsbFileList() {
  usbFileCount = 0;
  if (!usb_mounted) return;
  File root = usbFS.open("/");
  if (!root || !root.isDirectory()) return;
  File f = root.openNextFile();
  while (f) {
    if (!f.isDirectory()) {
      String name = String(f.name());
      if (name.endsWith(".csv") || name.endsWith(".CSV")) {
        if (name.startsWith("/")) name = name.substring(1);
        if (usbFileCount < MAX_FILES) {
          usbFileList[usbFileCount++] = name;
        }
      }
    }
    f = root.openNextFile();
  }
}

void updateUsbFileDisplay() {
  lcd.clear();
  if (usbFileCount == 0) { lcd.print("No CSV on USB"); return; }
  
  int startIdx = 0;
  if (currentUsbFileIndex >= 4) {
    startIdx = currentUsbFileIndex - 3;
  }
  
  for (int i = 0; i < 4; i++) {
    int itemIdx = startIdx + i;
    if (itemIdx >= usbFileCount) break;
    
    lcd.setCursor(0, i);
    if (itemIdx == currentUsbFileIndex) lcd.print(">");
    else lcd.print(" ");
    
    String fn = usbFileList[itemIdx];
    if (fn.length() > 18) fn = fn.substring(0, 18);
    lcd.print(fn);
  }
}

void showUsbFileList() {
  lcd.clear(); lcd.print("Scanning USB...");
  loadUsbFileList();
  currentUsbFileIndex = 0;
  currentState = USB_FILE_LIST;
  updateUsbFileDisplay();
}

bool copySingleUSBFile(String filename) {
  if (!usb_mounted) {
    lcd.clear(); lcd.print("USB Not Mounted!"); delay(1500); return false;
  }
  
  lcd.clear(); lcd.print("Copying:");
  lcd.setCursor(0, 1); lcd.print(filename.substring(0, 20));
  
  File source = usbFS.open("/" + filename, "r");
  if (!source) {
    lcd.setCursor(0, 2); lcd.print("Failed to open!"); delay(1500); return false;
  }
  
  uint32_t fileSize = source.size();
  uint32_t freeSpace = LittleFS.totalBytes() - LittleFS.usedBytes();
  
  String destPath = filename;
  if (!destPath.startsWith("/")) destPath = "/" + destPath;
  
  if (LittleFS.exists(destPath)) {
    File existing = LittleFS.open(destPath, "r");
    if (existing) {
      freeSpace += existing.size();
      existing.close();
    }
  }
  
  if (fileSize > freeSpace) {
    lcd.clear(); 
    lcd.print("RAM Full!");
    lcd.setCursor(0, 1); lcd.print("Delete some files");
    lcd.setCursor(0, 2); lcd.print("from Design List");
    source.close(); delay(3000); return false;
  }
  
  if (LittleFS.exists(destPath)) {
    LittleFS.remove(destPath);
  }
  
  File dest = LittleFS.open(destPath, "w");
  if (!dest) {
    lcd.setCursor(0, 2); lcd.print("Write Error!"); source.close(); delay(1500); return false;
  }
  
  uint8_t buf[512];
  while (source.available()) {
    size_t n = source.read(buf, sizeof(buf));
    dest.write(buf, n);
  }
  
  dest.close();
  source.close();
  
  lcd.setCursor(0, 3); lcd.print("Done!"); delay(1000);
  return true;
}

void copyAllUSBFiles() {
  if (!usb_mounted) {
    lcd.clear(); lcd.print("USB Not Mounted!"); delay(1500); showMainMenu(); return;
  }
  lcd.clear(); lcd.print("Scanning USB...");
  loadUsbFileList();
  
  if (usbFileCount == 0) {
    lcd.clear(); lcd.print("No CSV Files Found"); delay(1500); showMainMenu(); return;
  }
  
  for (int i = 0; i < usbFileCount; i++) {
    if (!copySingleUSBFile(usbFileList[i])) {
      showMainMenu();
      return;
    }
  }
  
  lcd.clear(); lcd.print("All Files Copied!"); delay(1500);
  showMainMenu();
}

void syncUSBFlashDrive() {
  Serial.println(">>> [USB SYNC] Checking if USB drive is mounted... <<<");
  if (!usb_mounted) {
    lcd.clear();
    lcd.print("Checking USB Drive..");
    for (int i = 0; i < 30; i++) {
      delay(100);
      if (usb_mounted) break;
    }
  }
  if (!usb_mounted) {
    Serial.println(">>> [USB SYNC ERROR] USB Drive Not Found or Not Mounted! <<<");
    lcd.clear();
    lcd.print("USB Drive Not Found");
    lcd.setCursor(0, 1); lcd.print("1.Plug in OTG Port");
    lcd.setCursor(0, 2); lcd.print("2.USB Mode: TinyUSB");
    lcd.setCursor(0, 3); lcd.print("3.PSRAM: Disabled");
    delay(3500);
    showMainMenu();
    return;
  }
  Serial.println(">>> [USB SYNC SUCCESS] USB drive mounted! Showing USB Menu... <<<");
  showUsbMenu();
}

// ==========================================
// POWER-CUT RESUME LOGIC (Preferences)
// ==========================================
void clearStateFromMemory() {
  preferences.begin("loom", false);
  preferences.putBool("isRunning", false);
  preferences.putString("file", "");
  preferences.end();
}

void saveStateToMemory(bool manualStop) {
  preferences.begin("loom", false);
  preferences.putBool("isRunning", true);
  preferences.putBool("isManualStop", manualStop);
  preferences.putString("file", currentFileName);
  preferences.putInt("line", currentLineIndex);
  preferences.putInt("run", currentRun);
  preferences.putInt("repeat", repeatCount);
  preferences.end();
}

void saveLineToMemory() {
  preferences.begin("loom", false);
  preferences.putInt("line", currentLineIndex);
  preferences.end();
}

void resumeFromMemory(bool autoResume = false) {
  preferences.begin("loom", true);
  bool wasRunning = preferences.getBool("isRunning", false);
  bool wasManualStop = preferences.getBool("isManualStop", false);
  currentFileName = preferences.getString("file", "");
  int savedIndex = preferences.getInt("line", 0);
  currentRun = preferences.getInt("run", 1);
  repeatCount = preferences.getInt("repeat", 1);
  preferences.end();

  startLine = max(1, savedIndex);

  if (currentFileName != "" && !currentFileName.startsWith("/")) {
    currentFileName = "/" + currentFileName;
  }

  if (!wasRunning || currentFileName == "" || !LittleFS.exists(currentFileName)) {
    if (!autoResume) {
      lcd.clear(); lcd.print("No saved state found");
      delay(2000); showMainMenu();
    } else {
      showWelcome();
    }
    return;
  }
  
  if (autoResume) {
    if (wasManualStop) {
      showWelcome();
      return;
    }
    
    lcd.clear(); lcd.print("Power Loss Detected!");
    lcd.setCursor(0, 1); lcd.print("Auto Resuming...");
    delay(2000);
    
    lcd.clear();
    lcd.print("Design: " + currentFileName);
    totalLines = countTotalLines(currentFileName);
    pausedLineNumber = startLine;
    currentLineIndex = startLine - 1;
    
    lcd.clear(); lcd.print("Running...");
    runCSVFile();
  } else {
    lcd.clear();
    lcd.print("Design: " + currentFileName);
    totalLines = countTotalLines(currentFileName);
    pausedLineNumber = startLine;
    currentLineIndex = startLine - 1;
    
    if (totalLines <= 0) {
      lcd.clear(); lcd.print("File Empty!"); delay(1500); showMainMenu(); return;
    }
    
    stopRunning = false;
    pauseExecution();
    
    if (!stopRunning) {
      startLine = currentLineIndex + 1;
      lcd.clear(); lcd.print("Starting...");
      while(digitalRead(OK_PIN) == HIGH || digitalRead(PAUSE_PIN) == HIGH) { delay(10); }
      runCSVFile();
    } else {
      clearStateFromMemory();
    }
  }
}

// ==========================================
// SETUP & USB HOST EVENTS (EspUsbHost)
// ==========================================
void showMakeInIndia() {
  byte lion1[8] = { 0x00, 0x03, 0x07, 0x0E, 0x1F, 0x1F, 0x0F, 0x03 };
  byte lion2[8] = { 0x00, 0x1F, 0x1F, 0x1F, 0x1F, 0x1F, 0x1F, 0x06 };
  byte lion3[8] = { 0x00, 0x00, 0x1C, 0x1E, 0x1E, 0x1F, 0x19, 0x00 };
  byte lion4[8] = { 0x03, 0x06, 0x0C, 0x0C, 0x0E, 0x06, 0x07, 0x00 };
  byte lion5[8] = { 0x06, 0x06, 0x0C, 0x18, 0x18, 0x1C, 0x1E, 0x00 };
  
  lcd.createChar(1, lion1);
  lcd.createChar(2, lion2);
  lcd.createChar(3, lion3);
  lcd.createChar(4, lion4);
  lcd.createChar(5, lion5);
  
  lcd.clear();
  lcd.setCursor(3, 0); lcd.print("MAKE IN INDIA");
  
  lcd.setCursor(8, 1);
  lcd.write(1); lcd.write(2); lcd.write(3);
  
  lcd.setCursor(8, 2);
  lcd.write(4); lcd.write(5); lcd.print(" ");
  
  lcd.setCursor(3, 3); lcd.print("Proudly Indian");
  
  delay(3000);
}

bool executeOTAUpdate(String pendingUrl) {
    otaInProgress = true; // Pause cloudSyncTask so it doesn't compete for TLS heap
    delay(600);           // Let any active cloudSyncTask cycle finish cleanly

    lcd.clear();
    lcd.print("Checking Internet...");
    
    if (WiFi.status() == WL_CONNECTED) {
        HTTPClient httpPing;
        httpPing.begin("http://clients3.google.com/generate_204");
        int pingCode = httpPing.GET();
        httpPing.end();
        
        if (pingCode > 0) {
            lcd.clear(); lcd.print("Downloading...");
            httpUpdate.rebootOnUpdate(false);
            httpUpdate.setFollowRedirects(HTTPC_STRICT_FOLLOW_REDIRECTS);
            Update.onProgress([](size_t progress, size_t size) {
                static unsigned long lastProgressTime = 0;
                static size_t lastProgressBytes = 0;
                
                unsigned long now = millis();
                if (lastProgressTime == 0) {
                    lastProgressTime = now;
                    lastProgressBytes = progress;
                }
                
                if (now - lastProgressTime >= 1000 || progress == size) {
                    float speedKBs = ((progress - lastProgressBytes) / 1024.0) / ((now - lastProgressTime) / 1000.0);
                    lastProgressTime = now;
                    lastProgressBytes = progress;
                    
                    int percent = (progress * 100) / size;
                    float curMB = progress / 1048576.0;
                    float totMB = size / 1048576.0;
                    
                    lcd.setCursor(0,2);
                    lcd.print("Prog: ");
                    if (percent < 10) lcd.print(" ");
                    if (percent < 100) lcd.print(" ");
                    lcd.print(percent); lcd.print("% ");
                    lcd.print(speedKBs, 1); lcd.print("KB/s ");
                    
                    lcd.setCursor(0,3);
                    lcd.print(curMB, 2); lcd.print("MB / ");
                    lcd.print(totMB, 2); lcd.print("MB   ");
                }
            });
            
            t_httpUpdate_return ret;
            if (pendingUrl.startsWith("https://")) {
                WiFiClientSecure secureClient;
                secureClient.setInsecure();
                ret = httpUpdate.update(secureClient, pendingUrl);
            } else {
                WiFiClient client;
                ret = httpUpdate.update(client, pendingUrl);
            }
            
            if (ret == HTTP_UPDATE_OK) {
                Preferences pref;
                pref.begin("wifi", false);
                pref.putString("ota_url", "");
                pref.end();
                lcd.clear(); lcd.print("Update Success!");
                lcd.setCursor(0,1); lcd.print("Rebooting...");
                delay(2000);
                esp_restart();
                return true;
            } else {
                lcd.clear(); lcd.print("Update Failed!");
                lcd.setCursor(0,1); lcd.print(httpUpdate.getLastErrorString());
                lcd.setCursor(0,2); lcd.print("Postponed for now");
                delay(3000);
                otaInProgress = false;
                return false;
            }
        } else {
            lcd.clear(); lcd.print("No Internet Access!");
            lcd.setCursor(0,1); lcd.print("Postponed for now");
            delay(2000);
            otaInProgress = false;
            return false;
        }
    } else {
        lcd.clear(); lcd.print("No WiFi Connected!");
        lcd.setCursor(0,1); lcd.print("Postponed for now");
        delay(2000);
        otaInProgress = false;
        return false;
    }
}

void setup() {
  Serial.begin(115200);

  // Release JTAG function and default pull-ups on GPIO 39-42 immediately
  gpio_reset_pin((gpio_num_t)FILE_LIST_PIN); // GPIO 42 (MTMS)
  gpio_reset_pin((gpio_num_t)PAUSE_PIN);     // GPIO 41 (MTDI)
  gpio_reset_pin((gpio_num_t)PIC_UP_PIN);    // GPIO 40 (MTDO)
  gpio_reset_pin((gpio_num_t)PIC_DOWN_PIN);  // GPIO 39 (MTCK)

  pinMode(FILE_LIST_PIN, INPUT_PULLDOWN);
  pinMode(PAUSE_PIN, INPUT_PULLDOWN);
  pinMode(PIC_UP_PIN, INPUT_PULLDOWN);
  pinMode(PIC_DOWN_PIN, INPUT_PULLDOWN);
  pinMode(UP_PIN, INPUT_PULLDOWN);
  pinMode(DOWN_PIN, INPUT_PULLDOWN);
  pinMode(OK_PIN, INPUT_PULLDOWN);
  pinMode(SENSOR_PIN, INPUT_PULLUP);

  Wire.begin(8, 9);
  lcd.init();
  lcd.backlight();
  
  showMakeInIndia();

  lcd.clear();
  lcd.print("USB Init...");
  delay(1000);

  usb.onDeviceConnected([](const EspUsbHostDeviceInfo &device) {
    usb_device_connected = true;
  });

  usb.onDeviceDisconnected([](const EspUsbHostDeviceInfo &device) {
    usb_device_connected = false;
    usb_mounted = false;
  });

  usb.begin();

  if (!LittleFS.begin(true)) {
    if (!LittleFS.begin(true, "/littlefs", 10, "littlefs")) {
      LittleFS.begin(true, "/littlefs", 10, "spiffs");
    }
  }

  setupWiFiAndServer();

  pinMode(SHIFT_SCLK, OUTPUT);
  pinMode(SHIFT_OE, OUTPUT);
  gpio_set_drive_capability((gpio_num_t)SHIFT_SCLK, GPIO_DRIVE_CAP_3);
  gpio_set_drive_capability((gpio_num_t)SHIFT_OE, GPIO_DRIVE_CAP_3);
  
  for (int i = 0; i < 6; i++) {
    pinMode(SDI_PINS[i], OUTPUT);
    gpio_set_drive_capability((gpio_num_t)SDI_PINS[i], GPIO_DRIVE_CAP_3);
  }
  digitalWrite(SHIFT_OE, LOW);

  // --- OPTIONAL OTA PROMPT ---
  Preferences pref;
  pref.begin("wifi", false);
  String pendingUrl = pref.getString("ota_url", "");
  pref.end();
  
  if (pendingUrl.length() > 5) {
     lcd.clear();
     lcd.setCursor(0,0); lcd.print("Update Available!");
     lcd.setCursor(0,1); lcd.print("Installing Now...");
     delay(2000);
     if (!executeOTAUpdate(pendingUrl)) {
        otaPostponedThisSession = true;
     }
  }
  // ---------------------------

  turnOffAllCoils();
  
  // Auto Resume Check!
  preferences.begin("loom", true);
  bool wasRunning = preferences.getBool("isRunning", false);
  preferences.end();
  
  if (wasRunning) {
    resumeFromMemory(true);
  } else {
    showWelcome();
  }
}

// ==========================================
// CORE LOGIC
// ==========================================
bool wasPressed(int pin) {
  static unsigned long lastPressTime[50]; 
  if (digitalRead(pin) == HIGH) {
    if (millis() - lastPressTime[pin] > 250) {
      lastPressTime[pin] = millis();
      lastInteractionTime = millis();
      return true;
    }
  }
  return false;
}

int wrapDigit(int currentNumber, int cursorPos, int delta, int maxVal) {
  int powerOf10 = 1;
  for (int i = 0; i < (4 - cursorPos); i++) {
    powerOf10 *= 10;
  }
  
  int newNumber = currentNumber + (delta * powerOf10);
  
  if (newNumber > maxVal) {
    if (currentNumber == maxVal) newNumber = 1;
    else newNumber = maxVal;
  }
  if (newNumber < 1) {
    if (currentNumber == 1) newNumber = maxVal;
    else newNumber = 1;
  }
  
  return newNumber;
}

void sendToAllICs(uint8_t* data) {
  digitalWrite(SHIFT_SCLK, LOW);
  digitalWrite(SHIFT_OE, HIGH);
  delayMicroseconds(10);
  
  for (int b = 7; b >= 0; b--) {
    for (int ic = 0; ic < 6; ic++) {
      digitalWrite(SDI_PINS[ic], !((data[ic] >> b) & 1));
    }
    delayMicroseconds(500);
    
    digitalWrite(SHIFT_SCLK, HIGH);
    delayMicroseconds(500);
    
    digitalWrite(SHIFT_SCLK, LOW);
    delayMicroseconds(500);
  }
  
  digitalWrite(SHIFT_OE, LOW);
}

String byteToStr(uint8_t b) {
  if (b == 0xFF) return "ALL";
  if (b == 0x00) return "0";
  String s = "";
  for (int i = 0; i < 8; i++) {
    if ((b & (1 << i)) != 0) s += String(i + 1);
  }
  return s;
}

void drawPicPreview(int lineNum, int cursorPos) {
  lcd.noBlink();
  lcd.noCursor();
  lcd.clear();
  lcd.setCursor(0, 0); 
  char buf[10];
  sprintf(buf, "%05d", lineNum);
  String header = "PIC:" + String(buf) + " OK:Run";
  lcd.print(header);
  for (int i = header.length(); i < 20; i++) lcd.print(" ");
  
  if (lineNum >= 1 && lineNum <= totalLines) {
    String filename = currentFileName;
    if (!filename.startsWith("/")) filename = "/" + filename;
    File f = LittleFS.open(filename, "r");
    if (f) {
      seekToLine(f, lineNum - 1);
      String line = f.readStringUntil('\n');
      line.trim();
      String columns[7] = {"", "", "", "", "", "", ""};
      parseCSVLine(line, columns, 7);
      
      int SR_TO_COL_MAP[] = {0, 1, 2, 3, 4, 5}; 
      uint8_t outs[6] = {0x00, 0x00, 0x00, 0x00, 0x00, 0x00};
      for (int idx = 0; idx < 6; idx++) {
        int read_idx = SR_TO_COL_MAP[idx];
        String val = columns[read_idx];
        val.trim(); val.toUpperCase();
        if (val.length() > 0) {
          if (val == "ALL" || val == "12345678") outs[idx] = 0xFF; 
          else if (val == "OFF") outs[idx] = 0x00; 
          else {
            bool hasDigit = false;
            for (int i = 0; i < val.length(); i++) if (isDigit(val.charAt(i))) hasDigit = true;
            if (hasDigit) {
              for (int i = 0; i < val.length(); i++) {
                char c = val.charAt(i);
                if (c >= '1' && c <= '8') outs[idx] |= (1 << ((c - '0') - 1)); 
              }
            }
          }
        }
      }
      
      for (int i = 0; i < 6; i++) {
        int row = (i / 2) + 1;
        int col = (i % 2 == 0) ? 0 : 10;
        lcd.setCursor(col, row);
        lcd.print(String(i + 1) + ":");
        String dataStr = byteToStr(outs[i]);
        if (dataStr.length() > 7) dataStr = dataStr.substring(0, 7); 
        lcd.print(dataStr);
      }
      f.close();
    }
  } else {
    lcd.setCursor(0, 2);
    lcd.print(" No Data");
  }
  
  lcd.setCursor(cursorPos + 4, 0); 
  lcd.blink();
}

void turnOffAllCoils() {
  uint8_t offData[6] = {0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF};
  sendToAllICs(offData);
}

void turnOnAllCoils() {
  for(int i=0; i<6; i++) outputStates[i] = 0xFF;
  sendToAllICs(outputStates);
}

// ==========================================
// WIFI SETUP UI
// ==========================================
int wifiNetworkCount = 0;
int selectedWifiIndex = 0;
String selectedSSID = "";
String enteredPassword = "";
int passCharIndex = 0;
int passCursorPos = 0;
const char charset[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789!@#$%&*()-=_+";

void updateWifiScanDisplay() {
  lcd.clear();
  lcd.print("Select Network:");
  
  int startIdx = 0;
  if (selectedWifiIndex >= 3) {
    startIdx = selectedWifiIndex - 2;
  }
  
  for (int i = 0; i < 3; i++) {
    int itemIdx = startIdx + i;
    if (itemIdx >= wifiNetworkCount) break;
    
    lcd.setCursor(0, i + 1);
    if (itemIdx == selectedWifiIndex) lcd.print(">");
    else lcd.print(" ");
    
    String ssid = WiFi.SSID(itemIdx);
    if (ssid.length() > 18) ssid = ssid.substring(0,18);
    lcd.print(ssid);
  }
}

void scanWiFiNetworks() {
  lcd.clear(); lcd.print("Scanning WiFi...");
  WiFi.mode(WIFI_STA);
  WiFi.disconnect();
  delay(100);
  wifiNetworkCount = WiFi.scanNetworks();
  if (wifiNetworkCount == 0) {
    lcd.clear(); lcd.print("No networks found!"); delay(2000); showMainMenu(); return;
  }
  selectedWifiIndex = 0;
  currentState = WIFI_SCAN;
  updateWifiScanDisplay();
}

void updateSavedWifiListDisplay() {
  lcd.clear();
  lcd.print("Saved WiFi ("); lcd.print(savedWifiIndex + 1); lcd.print("/"); lcd.print(savedWifiCount); lcd.print(")");
  for (int i = 0; i < 3; i++) {
    int itemIdx = savedWifiIndex - 1 + i;
    if (savedWifiIndex == 0) itemIdx = i;
    else if (savedWifiIndex == savedWifiCount - 1 && savedWifiCount >= 3) itemIdx = savedWifiCount - 3 + i;
    
    if (itemIdx >= 0 && itemIdx < savedWifiCount) {
      lcd.setCursor(0, i + 1);
      if (itemIdx == savedWifiIndex) lcd.print(">");
      else lcd.print(" ");
      String ssid = savedWifiSSIDs[itemIdx];
      if (ssid.length() > 18) ssid = ssid.substring(0,18);
      lcd.print(ssid);
    }
  }
}

void updateSavedWifiActionDisplay() {
  lcd.clear();
  lcd.print("Network: ");
  String ssid = savedWifiSSIDs[savedWifiIndex];
  if (ssid.length() > 10) ssid = ssid.substring(0,10);
  lcd.print(ssid);
  
  lcd.setCursor(0, 1);
  if (savedWifiActionIndex == 0) lcd.print("> 1. Edit Password");
  else lcd.print("  1. Edit Password");
  
  lcd.setCursor(0, 2);
  if (savedWifiActionIndex == 1) lcd.print("> 2. Delete Network");
  else lcd.print("  2. Delete Network");
}

void updateWifiPassDisplay() {
  lcd.noCursor();
  lcd.noBlink();

  // Row 0: SSID header (padded to 20 chars, no lcd.clear() flicker)
  String row0 = "Pass: " + selectedSSID.substring(0, 14);
  while (row0.length() < 20) row0 += " ";
  lcd.setCursor(0, 0);
  lcd.print(row0);

  // Row 1: Password text
  String dispPass = enteredPassword;
  if (passCursorPos == (int)enteredPassword.length()) {
    dispPass += charset[passCharIndex];
  }

  int offset = 0;
  if (dispPass.length() > 19) {
    offset = dispPass.length() - 19;
    dispPass = dispPass.substring(offset);
  }

  String row1 = dispPass;
  while (row1.length() < 20) row1 += " ";
  lcd.setCursor(0, 1);
  lcd.print(row1);

  // Rows 2 & 3: Static instructions
  lcd.setCursor(0, 2);
  lcd.print("UP/DN:Char  PIC:Move");
  lcd.setCursor(0, 3);
  lcd.print("HOLD OK:Save&Connect");

  // Steady underline under the active character instead of a blinking block
  int curX = passCursorPos - offset;
  if (curX >= 0 && curX < 20) {
    lcd.setCursor(curX, 1);
    lcd.cursor();
  }
}

void showWelcome() {
  lcd.noBlink();
  lcd.noCursor();
  lcd.clear();
  lcd.setCursor(0, 0); lcd.print("      WELCOME       ");
  lcd.setCursor(0, 1); lcd.print("    HARIOM TRENDZ   ");
  
  if (WiFi.status() == WL_CONNECTED) {
    String ssidStr = "WiFi: " + WiFi.SSID();
    if (ssidStr.length() > 20) ssidStr = ssidStr.substring(0, 20);
    int pad1 = (20 - ssidStr.length()) / 2;
    lcd.setCursor(0, 2);
    for(int i=0; i<pad1; i++) lcd.print(" ");
    lcd.print(ssidStr);
    
    String ipStr = "IP: " + WiFi.localIP().toString();
    int pad2 = (20 - ipStr.length()) / 2;
    lcd.setCursor(0, 3);
    for(int i=0; i<pad2; i++) lcd.print(" ");
    lcd.print(ipStr);
  } else {
    String apLine = "AP:" + deviceName.substring(0, 11) + "-Setup";
    lcd.setCursor(0, 2); lcd.print(apLine);
    lcd.setCursor(0, 3); lcd.print("  IP: 192.168.4.1   ");
  }
  
  currentState = WELCOME;
}

void updateMenuDisplay() {
  lcd.clear();
  int startIdx = 0;
  if (menuIndex >= 4) {
    startIdx = menuIndex - 3;
  }
  
  for (int i = 0; i < 4; i++) {
    int itemIdx = startIdx + i;
    if (itemIdx >= MENU_ITEMS_COUNT) break;
    
    lcd.setCursor(0, i);
    String line = (itemIdx == menuIndex) ? ">" : " ";
    line += MENU_ITEMS[itemIdx];
    lcd.print(line);
    
    if (i == 0) {
      String clk = getClockString();
      if (clk != "") {
        lcd.setCursor(20 - clk.length(), 0);
        lcd.print(clk);
      }
    }
  }
}

void showMainMenu() {
  lcd.noBlink();
  lcd.noCursor();
  stopRunning = false;
  isPaused = false;
  currentState = MAIN_MENU;
  menuIndex = 0;
  updateMenuDisplay();
}

void loadFileList() {
  fileCount = 0;
  File root = LittleFS.open("/");
  if (!root) return;
  while (true) {
    File entry = root.openNextFile();
    if (!entry) break;
    if (!entry.isDirectory()) {
      String name = entry.name();
      if (name.endsWith(".csv") || name.endsWith(".CSV")) {
        if (fileCount < MAX_FILES) {
          fileSizes[fileCount] = entry.size();
          fileList[fileCount++] = name;
        }
      }
    }
    entry.close();
  }
  root.close();
}

void updateFileDisplay() {
  lcd.clear();
  if (fileCount == 0) { lcd.print("No CSV Files Found"); return; }
  
  int startIdx = 0;
  if (currentFileIndex >= 4) {
    startIdx = currentFileIndex - 3;
  }
  
  for (int i = 0; i < 4; i++) {
    int itemIdx = startIdx + i;
    if (itemIdx >= fileCount) break;
    
    lcd.setCursor(0, i);
    if (itemIdx == currentFileIndex) lcd.print(">");
    else lcd.print(" ");
    
    String fn = fileList[itemIdx];
    fn.replace("/", ""); 
    
    int szKB = fileSizes[itemIdx] / 1024;
    if (szKB < 1) szKB = 1;
    String szStr = String(szKB) + "K";
    
    int spaceLeft = 19 - (int)szStr.length() - 1; 
    if (spaceLeft < 0) spaceLeft = 0;
    
    if ((int)fn.length() > spaceLeft) {
      fn = fn.substring(0, spaceLeft);
    }
    
    lcd.print(fn);
    
    int spacesToPrint = 19 - (int)fn.length() - (int)szStr.length();
    for (int s = 0; s < spacesToPrint; s++) {
      lcd.print(" ");
    }
    
    lcd.print(szStr);
  }
}

void showFileList() {
  loadFileList(); currentFileIndex = 0; currentState = FILE_LIST; updateFileDisplay();
}

int countTotalLines(String filename) {
  if (!filename.startsWith("/")) filename = "/" + filename;
  File f = LittleFS.open(filename, "r");
  if (!f) return 0;
  
  markerCount = 0;
  offsetCount = 0;
  lineOffsets[0] = 0;
  offsetCount = 1;
  
  int lines = 0;
  int commas = 0;
  bool isMarker = false;
  
  char buf[512];
  while (f.available()) {
    int bytesRead = f.read((uint8_t*)buf, sizeof(buf));
    for (int i = 0; i < bytesRead; i++) {
      char c = buf[i];
      if (c == ',') {
        commas++;
      } else if (c == '1' && commas >= 6) {
        isMarker = true;
      } else if (c == '0' && commas >= 6) {
        isMarker = false;
      } else if (c == '\n') {
        lines++;
        if (isMarker && markerCount < MAX_MARKERS) {
          markers[markerCount++] = lines;
        }
        
        if (lines % OFFSET_INTERVAL == 0 && offsetCount < MAX_OFFSETS) {
          lineOffsets[offsetCount++] = f.position() - bytesRead + i + 1;
        }
        
        commas = 0;
        isMarker = false;
      }
    }
  }
  f.close(); 
  return lines > 0 ? lines : 1;
}

void parseCSVLine(String line, String* columns, int maxCols) {
  int col = 0; int start = 0;
  for (int i = 0; i < line.length(); i++) {
    if (line.charAt(i) == ',') {
      if (col < maxCols) columns[col] = line.substring(start, i);
      start = i + 1; col++;
    }
  }
  if (col < maxCols) columns[col] = line.substring(start);
}

bool waitForSensor() {
  isWaitingForSensor = true;
  webSensorTriggered = false;
  
  if (digitalRead(SENSOR_PIN) == LOW) {
    while (digitalRead(SENSOR_PIN) == LOW) {
      if (digitalRead(PAUSE_PIN) == HIGH || stopRunning || isPaused) { isWaitingForSensor = false; return false; }
      delay(2);
    }
    delay(5);
  }
  
  // 1. Wait for sensor to go LOW (Active)
  while (!webSensorTriggered) {
    if (digitalRead(PAUSE_PIN) == HIGH || stopRunning || isPaused) { isWaitingForSensor = false; return false; }
    
    if (digitalRead(SENSOR_PIN) == LOW) {
      int countLow = 0;
      for (int i = 0; i < 15; i++) {
        if (digitalRead(SENSOR_PIN) == LOW) countLow++;
        delay(1);
      }
      if (countLow >= 12) break; 
    }
    delay(1);
  }
  
  if (webSensorTriggered) {
    webSensorTriggered = false;
    isWaitingForSensor = false;
    return true; 
  }
  
  // 2. Wait for sensor to go HIGH (Inactive)
  while (true) {
    if (digitalRead(PAUSE_PIN) == HIGH || stopRunning || isPaused) { isWaitingForSensor = false; return false; }
    
    if (webSensorTriggered) {
      webSensorTriggered = false;
      isWaitingForSensor = false;
      return true;
    }
    
    if (digitalRead(SENSOR_PIN) == HIGH) {
      int countHigh = 0;
      for (int i = 0; i < 15; i++) {
        if (digitalRead(SENSOR_PIN) == HIGH) countHigh++;
        delay(1);
      }
      if (countHigh >= 12) break; 
    }
    delay(1);
  }
  
  isWaitingForSensor = false;
  return true;
}

void pauseExecution() {
  isPaused = true;
  currentState = PAUSED;
  
  saveStateToMemory(false); 
  
  int pauseCursorPos = 4;
  drawPicPreview(pausedLineNumber, pauseCursorPos);

  while (isPaused && !stopRunning) {
    if (serverStarted) server.handleClient();
    bool changed = false;
    
    if (wasPressed(PIC_DOWN_PIN)) { pauseCursorPos = min(4, pauseCursorPos + 1); changed = true; }
    if (wasPressed(PIC_UP_PIN)) { pauseCursorPos = max(0, pauseCursorPos - 1); changed = true; }
    
    if (wasPressed(UP_PIN)) {
      pausedLineNumber = wrapDigit(pausedLineNumber, pauseCursorPos, 1, totalLines);
      changed = true;
    }
    if (wasPressed(DOWN_PIN)) {
      pausedLineNumber = wrapDigit(pausedLineNumber, pauseCursorPos, -1, totalLines);
      changed = true;
    }
    
    if (changed) {
      drawPicPreview(pausedLineNumber, pauseCursorPos);
      currentLineIndex = pausedLineNumber - 1;
    }
    
    if (wasPressed(OK_PIN) || wasPressed(PAUSE_PIN)) { 
      lcd.noBlink();
      isPaused = false; delay(150); 
    }
    
    if (wasPressed(FILE_LIST_PIN)) {
      lcd.noBlink();
      stopRunning = true; isPaused = false; return;
    }
    delay(50);
  }
  lcd.noBlink();
  lcd.noCursor();
  lcd.clear(); // Wipe leftover pause preview text before resuming
  currentState = RUNNING;
}

void seekToLine(File& f, int targetLine) {
  if (targetLine <= 0) { f.seek(0); return; }
  
  int index = targetLine / OFFSET_INTERVAL;
  if (index >= offsetCount) index = offsetCount - 1;
  
  f.seek(lineOffsets[index]);
  int current = index * OFFSET_INTERVAL;
  
  char buf[256];
  while (f.available() && current < targetLine) {
    int bytesRead = f.read((uint8_t*)buf, sizeof(buf));
    for (int i = 0; i < bytesRead; i++) {
      if (buf[i] == '\n') {
        current++;
        if (current == targetLine) {
          f.seek(f.position() - bytesRead + i + 1);
          return;
        }
      }
    }
  }
}

bool loadDesignToRAM(String filename) {
  if (ramBuffer != nullptr) {
      free(ramBuffer);
      ramBuffer = nullptr;
  }
  
  ramBuffer = (PicData*) ps_malloc(totalLines * sizeof(PicData));
  if (ramBuffer == nullptr) {
      ramBuffer = (PicData*) malloc(totalLines * sizeof(PicData));
  }
  
  if (ramBuffer == nullptr) {
      return false;
  }
  
  lcd.clear(); lcd.print("Loading to RAM...");
  File f = LittleFS.open(filename, "r");
  if (!f) return false;
  
  int loadedLines = 0;
  while (f.available() && loadedLines < totalLines) {
      String line = f.readStringUntil('\n');
      line.trim();
      String columns[7] = {"", "", "", "", "", "", ""};
      parseCSVLine(line, columns, 7);
      
      int SR_TO_COL_MAP[] = {0, 1, 2, 3, 4, 5}; 
      uint8_t outs[6] = {0x00, 0x00, 0x00, 0x00, 0x00, 0x00};
      for (int idx = 0; idx < 6; idx++) {
          int read_idx = SR_TO_COL_MAP[idx];
          String val = columns[read_idx];
          val.trim(); val.toUpperCase();
          if (val.length() > 0) {
              if (val == "ALL" || val == "12345678") outs[idx] = 0xFF; 
              else if (val == "OFF") outs[idx] = 0x00; 
              else {
                  bool hasDigit = false;
                  for (int i = 0; i < val.length(); i++) if (isDigit(val.charAt(i))) hasDigit = true;
                  if (hasDigit) {
                      outs[idx] = 0x00; 
                      for (int i = 0; i < val.length(); i++) {
                          char c = val.charAt(i);
                          if (c >= '1' && c <= '8') outs[idx] |= (1 << ((c - '0') - 1)); 
                      }
                  }
              }
          }
      }
      memcpy(ramBuffer[loadedLines].out, outs, 6);
      loadedLines++;
      
      if (loadedLines % 500 == 0) {
          lcd.setCursor(0, 1);
          lcd.print(String(loadedLines) + "/" + String(totalLines) + "   ");
          if (serverStarted) server.handleClient();
      }
  }
  f.close();
  return true;
}

bool processDiskCoilData(int lineIndex, int curRun, int totalRuns) {
  if (stopRunning) return false;
  
  uint8_t outs[6];
  memcpy(outs, ramBuffer[lineIndex].out, 6);
  
  memcpy(outputStates, outs, 6);
  sendToAllICs(outputStates);
  
  String fn = currentFileName; fn.replace("/", "");
  String spd = lastSpeedMs > 0 ? String(lastSpeedMs) + "ms" : "--";
  String clockStr = getClockString();
  
  if (clockStr != "") {
    if (fn.length() > 8) fn = fn.substring(0, 5) + "...";
  } else {
    if (fn.length() > 13) fn = fn.substring(0, 10) + "...";
  }
  
  String topStr = "Design:" + fn;
  if (clockStr != "") {
    while (topStr.length() < (20 - clockStr.length())) topStr += " ";
    topStr += clockStr;
  } else {
    while (topStr.length() < 20) topStr += " ";
  }
  
  lcd.setCursor(0, 0); lcd.print(topStr);
  
  char picBuf[10];
  sprintf(picBuf, "%05d", lineIndex + 1);
  
  int nextMarker = -1;
  for (int i = 0; i < markerCount; i++) {
    if (markers[i] > (lineIndex + 1)) {
      nextMarker = markers[i];
      break;
    }
  }
  String markerStr = "";
  if (nextMarker != -1) markerStr = "NXT:" + String(nextMarker);
  
  String line2 = "PIC:" + String(picBuf) + "/" + String(totalLines);
  lcd.setCursor(0, 1); lcd.print((line2 + "                    ").substring(0, 20));
  
  // Always draw Row 2 so Repeat count never stays blank or keeps old pause text
  String line3 = "Repeat:" + String(curRun) + "/" + String(totalRuns);
  lcd.setCursor(0, 2); lcd.print((line3 + "                    ").substring(0, 20));
  
  String line4 = "SPD:" + spd;
  if (markerStr.length() > 0) {
      while (line4.length() + markerStr.length() < 20) line4 += " ";
      line4 += markerStr;
  }
  lcd.setCursor(0, 3); lcd.print((line4 + "                    ").substring(0, 20));
  
  if (!waitForSensor()) {
    return true; 
  }
  
  turnOffAllCoils();
  saveLineToMemory();
  unsigned long now = millis();
  if (lastPicTime > 0) {
      lastSpeedMs = now - lastPicTime;
      if (lastSpeedMs < 5000) {
          totalActiveWeavingMs += lastSpeedMs;
      }
  }
  lastPicTime = now;
  delay(20);
  return false;
}

void runCSVFile() {
  String filename = currentFileName;
  if (!filename.startsWith("/")) filename = "/" + filename;
  
  lcd.clear(); lcd.print("Scanning...");
  totalLines = countTotalLines(filename);
  if (totalLines <= 0) {
     lcd.clear(); lcd.print("File Empty!"); delay(1500);
     showMainMenu(); return;
  }
  
  if (!loadDesignToRAM(filename)) {
      lcd.clear(); lcd.print("RAM Load Failed!"); delay(1500);
      showMainMenu(); return;
  }

  stopRunning = false;
  currentState = RUNNING;
  totalActiveWeavingMs = 0;
  lastPicTime = 0;
  jobStartTime = millis();
  saveStateToMemory(false);
  pushHistoryToFirebase("STARTED");
  int runsToExecute = repeatCount;
  
  for (currentRun = 1; (runsToExecute == 0 || currentRun <= runsToExecute); currentRun++) {
    if (stopRunning) break;
    
    currentLineIndex = 0;
    while (currentLineIndex < totalLines) {
      if (serverStarted) server.handleClient();
      if (stopRunning) break;
      if (isPaused) { pauseExecution(); continue; }
      
      if (currentRun == 1 && currentLineIndex < (startLine - 1)) {
        if (currentLineIndex == 0) {
           lcd.clear(); lcd.print("Fast Forwarding...");
           currentLineIndex = startLine - 1;
        }
        continue;
      }
      
      bool pauseRequested = processDiskCoilData(currentLineIndex, currentRun, runsToExecute);
      
      if (pauseRequested) {
        turnOffAllCoils();
        pausedLineNumber = currentLineIndex + 1;
        while(digitalRead(PAUSE_PIN) == HIGH) {
          delay(10);
          if (serverStarted) server.handleClient();
        }
        pauseExecution();
        if (stopRunning) break;
        
        startLine = pausedLineNumber;
        currentLineIndex = startLine - 1; 
      } else {
        currentLineIndex++;
      }
    }
    if (stopRunning) break;
  }
  turnOffAllCoils(); 
  
  delay(2000); 
  if (stopRunning) {
    saveStateToMemory(true);
    lcd.clear(); lcd.print("Saved Design"); 
  } else {
    clearStateFromMemory();
    pushHistoryToFirebase("FINISHED");
    lcd.clear(); lcd.print("ALL Entries Done"); 
  }
  turnOffAllCoils(); 
  
  if (currentDesignFile) {
    currentDesignFile.close();
  }
  
  delay(2000); 
  if (stopRunning) {
    showMainMenu();
  } else {
    showWelcome();
  }
}

void loop() {
  static unsigned long lastOtaCheckLoop = 0;
  if (!otaPostponedThisSession && millis() - lastOtaCheckLoop > 5000) {
      lastOtaCheckLoop = millis();
      if (currentState != RUNNING && currentState != PAUSED) {
          Preferences pOta;
          pOta.begin("wifi", true);
          String loopOtaUrl = pOta.getString("ota_url", "");
          pOta.end();
          
          if (loopOtaUrl.length() > 5) {
             lcd.clear();
             lcd.setCursor(0,0); lcd.print("Admin Sent Update!");
             lcd.setCursor(0,1); lcd.print("Installing Now...");
             delay(2000);
             if (!executeOTAUpdate(loopOtaUrl)) {
                otaPostponedThisSession = true;
             }
             lcd.clear();
             if (currentState == MAIN_MENU) updateMenuDisplay();
             else if (currentState == FILE_LIST) updateFileDisplay();
             else showWelcome();
          }
      }
  }

  if (usb_device_connected && !usb_mounted) {
    if (usbFS.begin(usb, "/usb")) {
      usb_mounted = true;
    }
  }

  static unsigned long lastWifiCheck = 0;
  if (millis() - lastWifiCheck > 10000) {
    lastWifiCheck = millis();
  }

  unsigned long now = millis();
  if (lastTrackingTime > 0) {
    unsigned long delta = now - lastTrackingTime;
    if (currentState == RUNNING && (now - lastPicTime < 5000)) {
      totalRunTimeMs += delta;
    } else {
      totalIdleTimeMs += delta;
    }
  }
  lastTrackingTime = now;

  if (WiFi.status() == WL_CONNECTED) {
    ArduinoOTA.handle();
  }
  if (serverStarted) {
    server.handleClient();
  }
  
  static bool wasLocked = false;
  if (isMachineLocked) {
     if (!wasLocked) {
         turnOffAllCoils();
         lcd.clear();
         lcd.setCursor(0,1); lcd.print("   DEVICE LOCKED    ");
         lcd.setCursor(0,2); lcd.print("   CONTACT ADMIN    ");
         wasLocked = true;
     }
     delay(50);
     return;
  }
  
  if (wasLocked && !isMachineLocked) {
     wasLocked = false;
     lcd.clear();
     showMainMenu();
  }
  if (webStartRequested) {
    webStartRequested = false;
    totalLines = countTotalLines(currentFileName);
    runCSVFile();
  }
  
  if (currentState != WELCOME && currentState != RUNNING && currentState != PAUSED) {
    if (millis() - lastInteractionTime > 300000) { // 5 minutes
      showWelcome();
    }
  }
  
  if (currentState == WELCOME) {
    if (wasPressed(OK_PIN)) showMainMenu();
  }
  else if (currentState == MAIN_MENU) {
    if (wasPressed(UP_PIN)) { menuIndex = (menuIndex == 0) ? (MENU_ITEMS_COUNT - 1) : (menuIndex - 1); updateMenuDisplay(); }
    if (wasPressed(DOWN_PIN)) { menuIndex = (menuIndex == MENU_ITEMS_COUNT - 1) ? 0 : (menuIndex + 1); updateMenuDisplay(); }
    if (wasPressed(OK_PIN)) {
      if (menuIndex == 0) { deleting = false; showFileList(); }
      else if (menuIndex == 1) { deleting = true; showFileList(); }
      else if (menuIndex == 2) { syncUSBFlashDrive(); }
      else if (menuIndex == 3) { resumeFromMemory(false); }
      else if (menuIndex == 4) { scanWiFiNetworks(); }
      else if (menuIndex == 5) {
        preferences.begin("wifi", true);
        savedWifiCount = 0;
        for (int i = 0; i < 3; i++) {
           String s = preferences.getString(("ssid" + String(i)).c_str(), "");
           String p = preferences.getString(("pass" + String(i)).c_str(), "");
           if (s.length() > 0) {
             savedWifiSSIDs[savedWifiCount] = s;
             savedWifiPASSs[savedWifiCount] = p;
             savedWifiCount++;
           }
        }
        if (savedWifiCount == 0) {
           String legS = preferences.getString("ssid", "");
           String legP = preferences.getString("pass", "");
           if (legS.length() > 0) {
             savedWifiSSIDs[0] = legS;
             savedWifiPASSs[0] = legP;
             savedWifiCount = 1;
           }
        }
        preferences.end();
        if (savedWifiCount > 0) {
          savedWifiIndex = 0;
          currentState = SAVED_WIFI_LIST;
          updateSavedWifiListDisplay();
        } else {
          lcd.clear(); lcd.print("No WiFi Saved!");
          delay(1500);
          updateMenuDisplay();
        }
      }
      else if (menuIndex == 6) {
        lcd.clear();
        lcd.print("Checking Update...");
        otaPostponedThisSession = false;
        
        Preferences pOta;
        pOta.begin("wifi", false);
        String targetUrl = pOta.getString("ota_url", "");
        pOta.end();
        
        if (targetUrl.length() <= 5 && WiFi.status() == WL_CONNECTED) {
          otaInProgress = true;
          delay(600);
          WiFiClientSecure secureClient;
          secureClient.setInsecure();
          HTTPClient http;
          String safeDeviceName = deviceName;
          safeDeviceName.replace(" ", "_");
          String FIREBASE_BASE = "https://looms-de109-default-rtdb.firebaseio.com/clients/" + CLIENT_ID + "/devices/";
          String commandUrl = FIREBASE_BASE + safeDeviceName + "/command.json";
          
          bool clearCommand = false;
          http.begin(secureClient, commandUrl);
          if (http.GET() == HTTP_CODE_OK) {
            String payload = http.getString();
            if (payload != "null" && payload.length() > 5) {
              DynamicJsonDocument doc(1024);
              deserializeJson(doc, payload);
              if (doc.containsKey("update_url")) {
                targetUrl = doc["update_url"].as<String>();
                pOta.begin("wifi", false);
                pOta.putString("ota_url", targetUrl);
                pOta.end();
                clearCommand = true;
              }
            }
          }
          http.end();

          if (clearCommand) {
            http.begin(secureClient, commandUrl);
            http.addHeader("Content-Type", "application/json");
            http.PUT("null");
            http.end();
          }
          otaInProgress = false;
        }
        
        if (targetUrl.length() > 5) {
          lcd.clear();
          lcd.setCursor(0, 0); lcd.print("Update Found!");
          lcd.setCursor(0, 1); lcd.print("Installing Now...");
          delay(1500);
          if (!executeOTAUpdate(targetUrl)) {
            otaPostponedThisSession = true;
          }
          lcd.clear();
          updateMenuDisplay();
        } else {
          lcd.clear();
          if (WiFi.status() != WL_CONNECTED) {
            lcd.setCursor(0, 0); lcd.print("No WiFi Connected!");
            lcd.setCursor(0, 1); lcd.print("Check WiFi Setup");
          } else {
            lcd.setCursor(0, 0); lcd.print("No Update Found!");
            lcd.setCursor(0, 1); lcd.print("System Up To Date");
          }
          delay(2000);
          lcd.clear();
          updateMenuDisplay();
        }
      }
    }
  }
  else if (currentState == FILE_LIST) {
    if (wasPressed(UP_PIN)) { currentFileIndex = (currentFileIndex == 0) ? max(0, fileCount - 1) : (currentFileIndex - 1); updateFileDisplay(); }
    if (wasPressed(DOWN_PIN)) { currentFileIndex = (fileCount == 0 || currentFileIndex == fileCount - 1) ? 0 : (currentFileIndex + 1); updateFileDisplay(); }
    if (wasPressed(OK_PIN) && fileCount > 0) {
      currentFileName = fileList[currentFileIndex];
      if (deleting) {
        String delPath = currentFileName;
        if (!delPath.startsWith("/")) delPath = "/" + delPath;
        if (LittleFS.remove(delPath)) {
          lcd.clear(); lcd.print("Deleted!");
        } else {
          lcd.clear(); lcd.print("Delete Failed");
        }
        delay(1000);
        deleting = false; showMainMenu();
      } else {
        totalLines = countTotalLines(currentFileName);
        if (totalLines <= 0) {
          lcd.clear(); lcd.print("File Empty!"); delay(1500); showMainMenu(); return;
        }
        startLine = 1; currentState = LINE_SELECT;
        lineSelectCursorPos = 4;
        drawPicPreview(startLine, lineSelectCursorPos);
      }
    }
    if (wasPressed(FILE_LIST_PIN)) showMainMenu();
  }
  else if (currentState == LINE_SELECT) {
    bool changed = false;
    if (wasPressed(PIC_DOWN_PIN)) { lineSelectCursorPos = min(4, lineSelectCursorPos + 1); changed = true; }
    if (wasPressed(PIC_UP_PIN)) { lineSelectCursorPos = max(0, lineSelectCursorPos - 1); changed = true; }
    
    if (wasPressed(UP_PIN)) {
      startLine = wrapDigit(startLine, lineSelectCursorPos, 1, totalLines);
      changed = true; 
    }
    if (wasPressed(DOWN_PIN)) {
      startLine = wrapDigit(startLine, lineSelectCursorPos, -1, totalLines);
      changed = true; 
    }
    
    if (changed) {
      drawPicPreview(startLine, lineSelectCursorPos);
    }
    
    if (wasPressed(OK_PIN)) {
      lcd.noBlink();
      repeatCount = 0; currentState = REPEAT_SELECT;
      lcd.clear(); lcd.setCursor(0, 0); lcd.print("Repeat Count: 0");
      lcd.setCursor(0, 3); lcd.print("UP:+1 DN:-1 OK:Run");
    }
    if (wasPressed(FILE_LIST_PIN)) {
      lcd.noBlink();
      showFileList();
    }
  }
  else if (currentState == REPEAT_SELECT) {
    bool changed = false;
    if (wasPressed(UP_PIN)) { repeatCount++; changed = true; }
    if (wasPressed(DOWN_PIN)) { repeatCount = max(0, repeatCount - 1); changed = true; }
    
    if (changed) {
      lcd.setCursor(14, 0); lcd.print("      "); lcd.setCursor(14, 0); lcd.print(String(repeatCount));
    }
    
    if (wasPressed(OK_PIN)) runCSVFile(); 
    if (wasPressed(FILE_LIST_PIN)) showFileList();
  }
  else if (currentState == RUNNING) {
    if (wasPressed(PAUSE_PIN)) {
      pausedLineNumber = currentLineIndex + 1;
      pauseExecution();
    }
    if (wasPressed(FILE_LIST_PIN)) { 
        pushHistoryToFirebase("STOPPED");
        stopRunning = true; 
        showMainMenu(); 
    }
  }
  else if (currentState == USB_MENU) {
    if (wasPressed(UP_PIN)) { usbMenuIndex = (usbMenuIndex == 0) ? (USB_MENU_COUNT - 1) : (usbMenuIndex - 1); updateUsbMenuDisplay(); }
    if (wasPressed(DOWN_PIN)) { usbMenuIndex = (usbMenuIndex == USB_MENU_COUNT - 1) ? 0 : (usbMenuIndex + 1); updateUsbMenuDisplay(); }
    if (wasPressed(OK_PIN)) {
      if (usbMenuIndex == 0) { copyAllUSBFiles(); }
      else if (usbMenuIndex == 1) { showUsbFileList(); }
    }
    if (wasPressed(FILE_LIST_PIN)) showMainMenu();
  }
  else if (currentState == USB_FILE_LIST) {
    if (wasPressed(UP_PIN)) { currentUsbFileIndex = (currentUsbFileIndex == 0) ? max(0, usbFileCount - 1) : (currentUsbFileIndex - 1); updateUsbFileDisplay(); }
    if (wasPressed(DOWN_PIN)) { currentUsbFileIndex = (usbFileCount == 0 || currentUsbFileIndex == usbFileCount - 1) ? 0 : (currentUsbFileIndex + 1); updateUsbFileDisplay(); }
    if (wasPressed(OK_PIN) && usbFileCount > 0) {
      copySingleUSBFile(usbFileList[currentUsbFileIndex]);
      showMainMenu();
    }
    if (wasPressed(FILE_LIST_PIN)) showUsbMenu();
  }
  else if (currentState == WIFI_SCAN) {
    if (wasPressed(UP_PIN)) { selectedWifiIndex = max(0, selectedWifiIndex - 1); updateWifiScanDisplay(); }
    if (wasPressed(DOWN_PIN)) { selectedWifiIndex = min(wifiNetworkCount - 1, selectedWifiIndex + 1); updateWifiScanDisplay(); }
    if (wasPressed(OK_PIN)) {
      selectedSSID = WiFi.SSID(selectedWifiIndex);
      
      preferences.begin("wifi", true);
      bool isSaved = false;
      String savedPass = "";
      for(int i=0; i<3; i++) {
         String s = preferences.getString(("ssid" + String(i)).c_str(), "");
         if (s == selectedSSID) {
            isSaved = true;
            savedPass = preferences.getString(("pass" + String(i)).c_str(), "");
            break;
         }
      }
      preferences.end();
      
      if (isSaved) {
         lcd.clear(); lcd.print("Connecting...");
         WiFi.mode(WIFI_STA);
         WiFi.disconnect(true);
         WiFi.begin(selectedSSID.c_str(), savedPass.c_str());
         int t = 0;
         while (WiFi.status() != WL_CONNECTED && t < 15) {
            delay(500); t++;
         }
         if (WiFi.status() == WL_CONNECTED) {
            MDNS.begin(deviceName.c_str());
            if (!serverStarted) {
              server.begin();
              serverStarted = true;
            }
            lcd.clear(); lcd.print("Connected!"); delay(1500);
            showMainMenu();
         } else {
            lcd.clear(); lcd.print("Failed!"); delay(1500);
            updateWifiScanDisplay();
         }
      } else {
         enteredPassword = ""; passCharIndex = 0; passCursorPos = 0;
         currentState = WIFI_PASS_ENTER;
         updateWifiPassDisplay();
      }
    }
    if (wasPressed(FILE_LIST_PIN) || wasPressed(PAUSE_PIN)) { showMainMenu(); }
  }
  else if (currentState == SAVED_WIFI_LIST) {
    if (wasPressed(UP_PIN)) { savedWifiIndex = max(0, savedWifiIndex - 1); updateSavedWifiListDisplay(); }
    if (wasPressed(DOWN_PIN)) { savedWifiIndex = min(savedWifiCount - 1, savedWifiIndex + 1); updateSavedWifiListDisplay(); }
    if (wasPressed(OK_PIN)) {
      savedWifiActionIndex = 0;
      currentState = SAVED_WIFI_ACTION;
      updateSavedWifiActionDisplay();
    }
    if (wasPressed(FILE_LIST_PIN) || wasPressed(PAUSE_PIN)) { showMainMenu(); }
  }
  else if (currentState == SAVED_WIFI_ACTION) {
    if (wasPressed(UP_PIN) || wasPressed(DOWN_PIN)) {
      savedWifiActionIndex = (savedWifiActionIndex == 0) ? 1 : 0;
      updateSavedWifiActionDisplay();
    }
    if (wasPressed(OK_PIN)) {
      if (savedWifiActionIndex == 0) { 
        selectedSSID = savedWifiSSIDs[savedWifiIndex];
        enteredPassword = savedWifiPASSs[savedWifiIndex];
        passCharIndex = 0; passCursorPos = enteredPassword.length();
        currentState = WIFI_PASS_ENTER;
        updateWifiPassDisplay();
      } else { 
        preferences.begin("wifi", false);
        for (int i = savedWifiIndex; i < savedWifiCount - 1; i++) {
           savedWifiSSIDs[i] = savedWifiSSIDs[i+1];
           savedWifiPASSs[i] = savedWifiPASSs[i+1];
        }
        savedWifiCount--;
        for (int i = 0; i < 3; i++) {
           if (i < savedWifiCount) {
             preferences.putString(("ssid" + String(i)).c_str(), savedWifiSSIDs[i]);
             preferences.putString(("pass" + String(i)).c_str(), savedWifiPASSs[i]);
           } else {
             preferences.putString(("ssid" + String(i)).c_str(), "");
             preferences.putString(("pass" + String(i)).c_str(), "");
           }
        }
        preferences.end();
        lcd.clear(); lcd.print("Network Deleted!"); delay(1500);
        
        if (savedWifiCount == 0) {
           showMainMenu();
        } else {
           savedWifiIndex = 0;
           currentState = SAVED_WIFI_LIST;
           updateSavedWifiListDisplay();
        }
      }
    }
    if (wasPressed(FILE_LIST_PIN) || wasPressed(PAUSE_PIN)) {
      currentState = SAVED_WIFI_LIST;
      updateSavedWifiListDisplay();
    }
  }
  else if (currentState == WIFI_PASS_ENTER) {
    bool upPressed = wasPressed(UP_PIN);
    bool downPressed = wasPressed(DOWN_PIN);
    if (upPressed || downPressed) {
      if (passCursorPos < (int)enteredPassword.length()) {
        char curChar = enteredPassword.charAt(passCursorPos);
        int idx = 0;
        for (int i = 0; i < (int)strlen(charset); i++) {
          if (charset[i] == curChar) { idx = i; break; }
        }
        if (upPressed) idx = (idx + 1) % strlen(charset);
        else idx = (idx - 1 + strlen(charset)) % strlen(charset);
        enteredPassword.setCharAt(passCursorPos, charset[idx]);
      } else {
        if (upPressed) passCharIndex = (passCharIndex + 1) % strlen(charset);
        else passCharIndex = (passCharIndex - 1 + strlen(charset)) % strlen(charset);
      }
      updateWifiPassDisplay();
    }
    
    if (wasPressed(PIC_UP_PIN)) {
      if (passCursorPos > 0) {
        passCursorPos--;
        updateWifiPassDisplay();
      }
    }
    if (wasPressed(PIC_DOWN_PIN)) {
      if (passCursorPos < (int)enteredPassword.length()) {
        passCursorPos++;
        updateWifiPassDisplay();
      }
    }
    
    // Custom OK button logic for long press
    if (digitalRead(OK_PIN) == HIGH) {
      unsigned long startHold = millis();
      bool isLong = false;
      while(digitalRead(OK_PIN) == HIGH) {
        if (millis() - startHold > 800) { isLong = true; break; }
        delay(10);
      }
      while(digitalRead(OK_PIN) == HIGH) delay(10);
      
      if (isLong) {
         if (passCursorPos == (int)enteredPassword.length()) {
           enteredPassword += charset[passCharIndex];
         }
         lcd.noBlink();
         lcd.noCursor();
         
         lcd.clear(); lcd.print("Verifying Pass...");
         WiFi.mode(WIFI_STA);
         WiFi.disconnect(true);
         WiFi.begin(selectedSSID.c_str(), enteredPassword.c_str());
         int t = 0;
         while (WiFi.status() != WL_CONNECTED && t < 15) {
            delay(500); t++;
         }
         
         if (WiFi.status() == WL_CONNECTED) {
           MDNS.begin(deviceName.c_str());
           preferences.begin("wifi", false);
           String s0 = preferences.getString("ssid0", "");
           String p0 = preferences.getString("pass0", "");
           String s1 = preferences.getString("ssid1", "");
           String p1 = preferences.getString("pass1", "");
           
           if (s0 != selectedSSID) {
             preferences.putString("ssid2", s1);
             preferences.putString("pass2", p1);
             preferences.putString("ssid1", s0);
             preferences.putString("pass1", p0);
           }
           
           preferences.putString("ssid0", selectedSSID);
           preferences.putString("pass0", enteredPassword);
           
           if (preferences.getString("ssid", "").length() > 0) {
             preferences.putString("ssid", "");
           }
           
           preferences.end();
           lcd.clear(); lcd.print("Saved! Rebooting...");
           delay(2000); ESP.restart();
         } else {
           lcd.clear(); lcd.print("Wrong Password!");
           delay(2000);
           updateWifiPassDisplay();
         }
      } else if (millis() - startHold > 50) {
         if (passCursorPos < (int)enteredPassword.length()) {
           passCursorPos = enteredPassword.length();
         } else {
           enteredPassword += charset[passCharIndex];
           passCharIndex = 0;
           passCursorPos = enteredPassword.length();
         }
         updateWifiPassDisplay();
      }
    }
    
    if (wasPressed(FILE_LIST_PIN)) {
      lcd.noBlink();
      lcd.noCursor();
      showMainMenu();
    } else if (wasPressed(PAUSE_PIN) && enteredPassword.length() > 0) {
      if (passCursorPos == (int)enteredPassword.length()) {
        char lastChar = enteredPassword.charAt(enteredPassword.length() - 1);
        enteredPassword.remove(enteredPassword.length() - 1);
        passCursorPos = enteredPassword.length();
        for (int i = 0; i < (int)strlen(charset); i++) {
          if (charset[i] == lastChar) { passCharIndex = i; break; }
        }
      } else {
        enteredPassword.remove(passCursorPos, 1);
        if (passCursorPos > (int)enteredPassword.length()) {
          passCursorPos = enteredPassword.length();
        }
      }
      updateWifiPassDisplay();
    } else if (wasPressed(PAUSE_PIN) && enteredPassword.length() == 0) {
      lcd.noBlink();
      lcd.noCursor();
      showMainMenu();
    }
  }
  
  delay(5);
}