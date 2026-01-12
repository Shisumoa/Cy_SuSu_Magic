import sys
import os
import re
import time
import random
import math
import sqlite3
import requests
import json
import uuid  # 用于生成硬件唯一标识，实现多机器历史记录物理隔离
from concurrent.futures import ThreadPoolExecutor

# =========================================
# 核心功能库引入 (PyQt6 界面 + yt-dlp 强力内核)
# =========================================
import yt_dlp             # 全球最强流媒体解析下载引擎
import imageio_ffmpeg     # 自动寻址 FFMPEG 路径，保障视频合并与提取
from PyQt6.QtWidgets import (
    QApplication, QWidget, QVBoxLayout, QHBoxLayout, QTextEdit, QPushButton,
    QLabel, QCheckBox, QFileDialog, QFrame, QGraphicsDropShadowEffect,
    QProgressBar, QScrollArea, QMenu, QLineEdit
)
from PyQt6.QtCore import Qt, QThread, pyqtSignal, QTimer, QPointF, QRectF, QPropertyAnimation, QVariantAnimation, QEasingCurve
from PyQt6.QtGui import (
    QFont, QColor, QPainter, QPainterPath, QAction, QTextCursor,
    QBrush, QPen, QLinearGradient, QPixmap, QImage
)

# 强制静默 Qt 和控制台的各种冗余警告，保持命令行清爽
os.environ["QT_LOGGING_RULES"] = "*.debug=false;qt.qpa.mime=false"

# =========================================
# 🛠️ 顶级配置与隔离逻辑 (内核锁定)
# =========================================

# 尝试初始化动态嗅探环境 (Playwright)，用于解析高度加密站点
try:
    from playwright.sync_api import sync_playwright
    HAS_PLAYWRIGHT = True
except ImportError:
    HAS_PLAYWRIGHT = False

FFMPEG_PATH = imageio_ffmpeg.get_ffmpeg_exe()
CONFIG_FILE = "cy_susu_config.json"           # 本地配置：保存路径、代理、关键词
DB_FILE = "cy_magic_history.db"               # 数据库文件：存储解析记忆
DEFAULT_UA = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/123.0.0.0 Safari/537.36"

def clean_ansi(text):
    """日志净化逻辑：移除 [0;31m 等控制台转义字符，防止 UI 日志乱码"""
    ansi_escape = re.compile(r'\x1B(?:[@-Z\\-_]|\[[0-?]*[ -/]*[@-~])')
    return ansi_escape.sub('', text)

def load_config():
    """读取本地 JSON 配置"""
    if os.path.exists(CONFIG_FILE):
        try:
            with open(CONFIG_FILE, "r", encoding="utf-8") as f:
                return json.load(f)
        except:
            pass
    return {"save_path": os.path.join(os.path.expanduser("~"), "Downloads"), "proxy": "", "junk_words": "", "keep_words": ""}

def get_proxy(): 
    """实时获取当前的代理配置"""
    return load_config().get("proxy", "")

def init_db():
    """初始化数据库：执行硬件特征校验，若发现是从其他机器复制的，则自动清空记忆"""
    conn = sqlite3.connect(DB_FILE)
    c = conn.cursor()
    c.execute('''CREATE TABLE IF NOT EXISTS history (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        title TEXT, url TEXT, source_url TEXT UNIQUE, cover_url TEXT,
        timestamp DATETIME DEFAULT CURRENT_TIMESTAMP)''')
    c.execute('''CREATE TABLE IF NOT EXISTS machine_binding (machine_id TEXT PRIMARY KEY)''')
    
    current_mid = str(uuid.getnode()) # 获取当前机器指纹
    stored_mid_row = c.execute("SELECT machine_id FROM machine_binding").fetchone()
    
    if stored_mid_row:
        if stored_mid_row[0] != current_mid:
            # 检测到硬件环境变更，物理清空历史记录以防止路径错乱
            c.execute("DELETE FROM history")
            c.execute("UPDATE machine_binding SET machine_id = ?", (current_mid,))
    else:
        # 首次运行，绑定当前机器指纹
        c.execute("INSERT INTO machine_binding (machine_id) VALUES (?)", (current_mid,))
    
    conn.commit()
    conn.close()

def normalize_url(url):
    """URL 归一化：提取视频核心标识（如 BV 号），精准识别文本框重复"""
    if not url:
        return ""
    url = url.strip()
    if "bilibili.com" in url:
        m = re.search(r'(video/BV[a-zA-Z0-9]+)', url)
        if m:
            return m.group(1)
    return url.split('?')[0].rstrip('/')

def safe_name(s, custom_junk="", custom_keep=""):
    """标题清洗内核：移除各站前缀、过滤自定义垃圾词、截断 SEO 尾缀"""
    if not s or s.startswith("http"):
        return f"video_{int(time.time())}"
    s = str(s).strip()
    # 移除各站点头部干扰词
    s = re.sub(r'^(91porn|91|Jable|MissAV|Index|杏色|麻豆|Bilibili|哔哩哔哩|国产|自拍)\s*[-|]?\s*', '', s, flags=re.IGNORECASE)
    
    # 执行双重过滤逻辑：支持动态删除过滤词
    keep_list = [w.strip() for w in re.split(r'[,，\s]+', custom_keep) if w.strip()]
    if custom_junk:
        junk_list = [w.strip() for w in re.split(r'[,，\s]+', custom_junk) if w.strip()]
        for junk in junk_list:
            if junk in keep_list:
                continue
            s = re.sub(re.escape(junk), '', s, flags=re.IGNORECASE)
            
    # 强力截断 SEO 垃圾长尾词
    cutoff = [r'高清视频', r'MP4', r'mp4', r',成人', r' - 91', r'在线观看', r'免费播放', r'_bilibili']
    for kw in cutoff:
        s = re.split(kw, s, flags=re.IGNORECASE)[0]
        
    s = re.sub(r'[\\/:*?"<>|]', '', s).strip()
    return s[:80] if s else f"video_{int(time.time())}"

# =========================================
# ✨ UI 视觉组件 (100% 锁定风格，绝不动刀)
# =========================================

class SakuraOverlay(QWidget):
    """全窗体动态背景：物理模拟粒子飘落轨迹"""
    def __init__(self, parent=None):
        super().__init__(parent)
        self.setAttribute(Qt.WidgetAttribute.WA_TransparentForMouseEvents)
        self.ps = []
    def start(self):
        self.ps = [{'x': random.randint(0, 500), 'y': random.randint(0, 1000), 's': random.uniform(1, 3), 'a': random.randint(0, 360)} for _ in range(40)]
        self.timer = QTimer(self); self.timer.timeout.connect(self.update_scene); self.timer.start(30)
    def update_scene(self):
        if not self.isVisible(): return
        for p in self.ps:
            p['y'] += p['s']
            p['a'] += 2
            if p['y'] > 980:
                p['y'] = -20
                p['x'] = random.randint(0, 500)
        self.update()
    def paintEvent(self, e):
        painter = QPainter(self); painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        for p in self.ps:
            painter.save(); painter.translate(p['x'], p['y']); painter.rotate(p['a'])
            painter.setBrush(QColor(255, 183, 197, 180)); painter.setPen(Qt.PenStyle.NoPen)
            painter.drawEllipse(0, 0, 10, 6); painter.restore()

class MagicButton(QPushButton):
    """丝滑插值动画按钮：基于 QVariantAnimation 实现"""
    def __init__(self, text, base="#FFB7C5", hover="#FF85B2", radius=20):
        super().__init__(text)
        self.base = QColor(base); self.hover = QColor(hover); self.curr = QColor(base); self.radius = radius
        self.setCursor(Qt.CursorShape.PointingHandCursor); self.setFixedHeight(45)
        self.ani = QVariantAnimation(self); self.ani.setDuration(300); self.ani.valueChanged.connect(self._upd)
        shadow = QGraphicsDropShadowEffect(self); shadow.setBlurRadius(10); shadow.setColor(QColor(0,0,0,50)); shadow.setOffset(0,3); self.setGraphicsEffect(shadow)
    def _upd(self, c): 
        self.curr = c
        self.update()
    def enterEvent(self, e): 
        self.ani.setStartValue(self.curr); self.ani.setEndValue(self.hover); self.ani.start()
    def leaveEvent(self, e): 
        self.ani.setStartValue(self.curr); self.ani.setEndValue(self.base); self.ani.start()
    def paintEvent(self, e):
        p = QPainter(self); p.setRenderHint(QPainter.RenderHint.Antialiasing)
        path = QPainterPath(); path.addRoundedRect(QRectF(self.rect()).adjusted(1,1,-1,-1), self.radius, self.radius)
        p.setBrush(self.curr); p.setPen(QPen(Qt.GlobalColor.white, 2)); p.drawPath(path)
        p.setPen(Qt.GlobalColor.white); p.setFont(QFont("Microsoft YaHei", 10, QFont.Weight.Bold)); p.drawText(self.rect(), Qt.AlignmentFlag.AlignCenter, self.text())

class JellyProgressBar(QProgressBar):
    """极致果冻进度条：解决条不动、负数、越界等视觉 Bug"""
    def __init__(self, parent=None):
        super().__init__(parent); self.setFixedHeight(30); self.setTextVisible(False); self.txt = "✨ 准备就绪 ✨"
    def refresh(self, val, txt):
        self.setValue(min(100, max(0, val))); self.txt = txt; self.update()
    def paintEvent(self, e):
        p = QPainter(self); p.setRenderHint(QPainter.RenderHint.Antialiasing)
        rect = QRectF(self.rect())
        p.setBrush(QColor("#FFF0F5")); p.setPen(QPen(QColor("#FFB7C5"), 2)); p.drawRoundedRect(rect, 15, 15)
        val = self.value()
        if val > 0:
            inner_w = (rect.width() - 4) * (val / 100.0)
            chunk_rect = QRectF(2, 2, inner_w, rect.height() - 4)
            grad = QLinearGradient(chunk_rect.topLeft(), chunk_rect.bottomRight())
            grad.setColorAt(0, QColor("#FFB7C5")); grad.setColorAt(1, QColor("#FF69B4"))
            p.setPen(Qt.PenStyle.NoPen); p.setBrush(grad); p.drawRoundedRect(chunk_rect, 13, 13)
        p.setPen(QColor("#FF1493")); p.setFont(QFont("Microsoft YaHei", 9, QFont.Weight.Bold)); p.drawText(rect, Qt.AlignmentFlag.AlignCenter, self.txt)

# =========================================
# ⚙️ 内核层 (深度防御：解决获取不到数据块问题)
# =========================================

class DownloadWorker(QThread):
    """传送机：注入全套浏览器指纹 (Sec-Fetch)，彻底解决 91/麻豆 数据流阻断"""
    log = pyqtSignal(str); progress = pyqtSignal(int, str)
    def __init__(self, tasks, audio, path):
        super().__init__(); self.tasks = tasks; self.audio = audio; self.path = path
    def run(self):
        proxy = get_proxy()
        for t in self.tasks:
            self.log.emit(f"🚀 魔法降临: {t['title'][:18]}...")
            # 【终极修正】补齐浏览器会话所有权指纹
            headers = {
                "User-Agent": DEFAULT_UA, 
                "Referer": t['source_url'],
                "Accept": "*/*",
                "Accept-Language": "zh-CN,zh;q=0.9,en;q=0.8",
                "Sec-Fetch-Dest": "empty",
                "Sec-Fetch-Mode": "cors",
                "Sec-Fetch-Site": "cross-site",
                "Origin": "/".join(t['source_url'].split('/')[:3]),
                "Connection": "keep-alive"
            }
            def hook(d):
                if d['status'] == 'downloading':
                    try:
                        p_str = d.get('_percent_str', '0%').strip().replace('%','')
                        v = max(0, min(100, int(float(p_str)))); self.progress.emit(v, f"⚡ {v}%")
                    except: pass
            # 内核参数：16 并发分片下载
            opts = {
                "ffmpeg_location": FFMPEG_PATH, "quiet": True, "nocheckcertificate": True,
                "outtmpl": os.path.join(self.path, f"{t['title']}.%(ext)s"),
                "concurrent_fragment_downloads": 16, 
                "http_headers": headers, "proxy": proxy, "progress_hooks": [hook], "no_color": True,
                "format": "bestvideo+bestaudio/best",
                "legacy_server_connect": True,
                "socket_timeout": 60,
                "retries": 15
            }
            if self.audio:
                opts["format"] = "bestaudio/best"; opts["postprocessors"] = [{"key": "FFmpegExtractAudio", "preferredcodec": "mp3"}]
            try:
                with yt_dlp.YoutubeDL(opts) as ydl: ydl.download([t['url']])
                self.log.emit(f"✅ {t['title'][:15]} 传送完成!")
            except Exception as e:
                self.log.emit(f"❌ 传送中断: {clean_ansi(str(e))[:40]}")
        self.progress.emit(100, "🎉 魔法传送全部完成")

class AnalyzeWorker(QThread):
    """全能探测引擎：集成 850 处理与双引擎嗅探"""
    found = pyqtSignal(list); log = pyqtSignal(str)
    def __init__(self, text, junk="", keep=""): 
        super().__init__(); self.text = text; self.junk = junk; self.keep = keep
    def run(self):
        urls = list(set(re.findall(r'https?://[^\s,，;]+', self.text)))
        items = []
        proxy = get_proxy()
        for u in urls:
            self.log.emit(f"🔍 探测中: {u[:25]}...")
            try:
                opts = {'quiet':True, 'nocheckcertificate':True, 'socket_timeout':15, 
                        'proxy': proxy, 'http_headers':{"User-Agent":DEFAULT_UA,"Referer":u}}
                with yt_dlp.YoutubeDL(opts) as ydl:
                    info = ydl.extract_info(u, download=False)
                    items.append({"title": safe_name(info.get('title'), self.junk, self.keep), "url": info.get('webpage_url', u), 
                                  "source_url": u, "cover_url": info.get('thumbnail', '')})
                    continue
            except Exception:
                pass
            
            from __main__ import BrowserEngine
            m_list, title, cover = BrowserEngine.sniff(u)
            if m_list:
                m_list.sort(key=lambda x: 0 if '.m3u8' in x else 1)
                items.append({"title": safe_name(title, self.junk, self.keep), "url": m_list[0], "source_url": u, "cover_url": cover})
        self.found.emit(items)

class BrowserEngine:
    @staticmethod
    def sniff(url):
        if not HAS_PLAYWRIGHT: return [], "", ""
        found = []
        proxy = get_proxy(); p_cfg = {"server": proxy} if proxy else None
        try:
            with sync_playwright() as p:
                browser = p.chromium.launch(headless=True, proxy=p_cfg)
                page = browser.new_context(user_agent=DEFAULT_UA).new_page()
                page.on("response", lambda r: found.append(r.url) if any(x in r.url for x in [".m3u8", ".mp4"]) else None)
                page.goto(url, timeout=40000); time.sleep(6)
                # HTML 獵手：扫描标签隐藏源
                tags = page.evaluate("() => Array.from(document.querySelectorAll('video,source')).map(el => el.src)")
                found.extend(tags); title = page.title()
                cover = page.evaluate("() => document.querySelector('video')?.poster || document.querySelector('meta[property=\"og:image\"]')?.content || ''")
                browser.close()
                return list(set([f for f in found if f.startswith('http')])), safe_name(title), cover
        except: return [], "", ""

# =========================================
# 📅 历史记录与主界面 (语法全修复版)
# =========================================

class HistoryCard(QFrame):
    clicked = pyqtSignal(dict); deleted = pyqtSignal(str)
    def __init__(self, data):
        super().__init__(); self.data = data; self.setFixedSize(400, 270)
        self.setStyleSheet("QFrame{background:white;border:2px solid #FFB7C5;border-radius:25px;}QFrame:hover{border:2px solid #FF85B2;}")
        l = QVBoxLayout(self); l.setContentsMargins(10, 10, 10, 10); l.setSpacing(8)
        self.cover = QLabel("🔍 魔法拉取中..."); self.cover.setFixedSize(380, 180); self.cover.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.cover.setStyleSheet("background:#fdf2f4; border-radius:15px; color:#FFB7C5;")
        l.addWidget(self.cover, 0, Qt.AlignmentFlag.AlignHCenter)
        self.t_lab = QLabel(data['title']); self.t_lab.setFixedWidth(370); self.t_lab.setWordWrap(True)
        self.t_lab.setAlignment(Qt.AlignmentFlag.AlignCenter); self.t_lab.setStyleSheet("color:#FF85B2; font-weight:bold; border:none;")
        l.addWidget(self.t_lab, 0, Qt.AlignmentFlag.AlignHCenter)
        ThreadPoolExecutor().submit(self._load)

    def _load(self):
        """封印解除逻辑：带浏览器指纹加载图片"""
        try:
            url = self.data.get('cover_url')
            if not url:
                return
            headers = {
                "User-Agent": DEFAULT_UA, "Referer": self.data.get('source_url'), 
                "Accept": "image/webp,image/apng,image/*,*/*;q=0.8",
                "Sec-Fetch-Site": "cross-site", "Sec-Fetch-Mode": "no-cors", "Sec-Fetch-Dest": "image"
            }
            res = requests.get(url, timeout=10, headers=headers, verify=False, proxies={"http":get_proxy(),"https":get_proxy()})
            pix = QPixmap(); pix.loadFromData(res.content)
            if not pix.isNull():
                self.cover.setPixmap(pix.scaled(380, 180, Qt.AspectRatioMode.KeepAspectRatioByExpanding, Qt.TransformationMode.SmoothTransformation))
                self.cover.setText("")
            else:
                self.cover.setText("封印中")
        except Exception:
            self.cover.setText("封印中")

    def mousePressEvent(self, e):
        if e.button() == Qt.MouseButton.LeftButton: self.clicked.emit(self.data)
    def contextMenuEvent(self, e):
        menu = QMenu(self); menu.setWindowFlags(menu.windowFlags() | Qt.WindowType.FramelessWindowHint | Qt.WindowType.NoDropShadowWindowHint)
        menu.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground)
        menu.setStyleSheet("QMenu{background-color:rgba(255,255,255,245); border:2px solid #FFB7C5; border-radius:18px; padding:6px;} QMenu::item{padding:8px 28px; color:#555; font-weight:bold; border-radius:12px;} QMenu::item:selected{background-color:#FFF5F7; color:#FF69B4;}")
        del_act = QAction("✨ 抹除这段记忆", self); del_act.triggered.connect(lambda: self.deleted.emit(self.data['source_url']))
        menu.addAction(del_act); menu.exec(e.globalPos())

class Main(QWidget):
    def __init__(self):
        super().__init__(); init_db()
        self.setWindowFlags(Qt.WindowType.FramelessWindowHint); self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground)
        self.resize(520, 1020); self.cfg = load_config(); self.save_path = self.cfg["save_path"]
        self.init_ui(); self.refresh_history()
        QApplication.clipboard().dataChanged.connect(self.magic_scan)

    def init_ui(self):
        self.frame = QFrame(self); self.frame.setGeometry(10, 10, 500, 1000)
        self.frame.setStyleSheet("QFrame{background:qlineargradient(x1:0,y1:0,x2:1,y2:1,stop:0 #FFF5F7,stop:1 #FFE4E1);border-radius:35px;border:2px solid #FFB7C5;}")
        l = QVBoxLayout(self.frame); l.setContentsMargins(35, 35, 35, 35); l.setSpacing(8)
        
        top = QHBoxLayout(); title = QLabel("🌸 Cy:苏苏 V35.6 极致版"); title.setStyleSheet("font-size:20px; font-weight:900; color:#FF85B2;")
        m_btn = MagicButton("-", "#81D4FA", "#29B6F6", 17); m_btn.setFixedSize(35, 35); m_btn.clicked.connect(self.showMinimized)
        c_btn = MagicButton("✕", "#FF6B6B", "#FF4040", 17); c_btn.setFixedSize(35, 35); c_btn.clicked.connect(self.close)
        top.addWidget(title); top.addStretch(); top.addWidget(m_btn); top.addWidget(c_btn); l.addLayout(top)
        
        self.url_in = QTextEdit(); self.url_in.setAcceptRichText(False); self.url_in.setFixedHeight(70); self.url_in.setPlaceholderText("贴入链接..."); self.url_in.setStyleSheet("border-radius:20px; border:2px solid #FFB7C5; background:white; padding:10px;")
        l.addWidget(self.url_in)
        
        self.junk_in = QLineEdit(); self.junk_in.setPlaceholderText("🗑️ 垃圾过滤词"); self.junk_in.setText(self.cfg.get("junk_words", "")); self.junk_in.setStyleSheet("border-radius:15px; border:2px solid #FFB7C5; background:rgba(255,255,255,0.8); padding:8px 15px; color:#FF85B2;")
        self.junk_in.textChanged.connect(lambda: self._save_rule_cfg("规则同步")); l.addWidget(self.junk_in)

        self.keep_in = QLineEdit(); self.keep_in.setPlaceholderText("⭐ 白名单保留词"); self.keep_in.setText(self.cfg.get("keep_words", "")); self.keep_in.setStyleSheet("border-radius:15px; border:2px solid #B2EBF2; background:rgba(255,255,255,0.8); padding:8px 15px; color:#4FC3F7;")
        self.keep_in.textChanged.connect(lambda: self._save_rule_cfg("规则同步")); l.addWidget(self.keep_in)
        
        self.audio_only = QCheckBox("只要香喷喷的音频 (MP3)"); self.audio_only.setStyleSheet("color:#FF85B2; font-weight:bold;"); l.addWidget(self.audio_only)
        
        p_box = QHBoxLayout(); b_sel = MagicButton("📂 更换路径", "#B2EBF2", "#81D4FA"); b_sel.clicked.connect(self.choose_path); b_open = MagicButton("✨ 打开位置", "#C5CAE9", "#9FA8DA"); b_open.clicked.connect(lambda: os.startfile(self.save_path)); p_box.addWidget(b_sel); p_box.addWidget(b_open); l.addLayout(p_box)
        
        self.pbar = JellyProgressBar(); l.addWidget(self.pbar)

        sh = QHBoxLayout(); self.search_in = QLineEdit(); self.search_in.setPlaceholderText("🔍 搜寻魔法记忆..."); self.search_in.setFixedHeight(40); self.search_in.setStyleSheet("border-radius:15px; border:2px solid #FFB7C5; background:rgba(255,255,255,0.7); padding:5px 15px; color:#FF85B2; font-weight:bold;"); self.search_in.textChanged.connect(self.refresh_history)
        self.clear_all_btn = MagicButton("🔥 抹除全部记忆", "#FF6B6B", "#FF4040", 15); self.clear_all_btn.setFixedHeight(40); self.clear_all_btn.clicked.connect(self.delete_all_history); sh.addWidget(self.search_in); sh.addWidget(self.clear_all_btn); l.addLayout(sh)
        
        self.scroll = QScrollArea(); self.scroll.setFixedHeight(280); self.scroll.setWidgetResizable(True); self.scroll.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff); self.scroll.setStyleSheet("QScrollArea{border:2px solid #FFB7C5; border-radius:25px; background:rgba(255,255,255,0.3);} QScrollBar:vertical{background:transparent; width:8px;} QScrollBar::handle:vertical{background:#FFB7C5; border-radius:4px;}")
        self.scroll_content = QWidget(); self.scroll_layout = QVBoxLayout(self.scroll_content); self.scroll_content.setStyleSheet("background:transparent;"); self.scroll.setWidget(self.scroll_content); l.addWidget(self.scroll)
        
        # 魔法日志框：锁定自动拉底
        self.log_area = QTextEdit(); self.log_area.setReadOnly(True); self.log_area.setFixedHeight(100); self.log_area.setStyleSheet("border-radius:20px; background:rgba(255,255,255,0.6); border:2px solid #FFB7C5; font-size:11px; padding:10px;"); l.addWidget(self.log_area)
        
        self.go_btn = MagicButton("🚀 开启批量魔法", "#FF85B2", "#FF69B4", 25); self.go_btn.setFixedHeight(50); self.go_btn.clicked.connect(self.start_analyze); l.addWidget(self.go_btn)

        self.sakura = SakuraOverlay(self.frame); self.sakura.resize(500, 1000); self.sakura.start()
        from __main__ import ToastBubble, ChoiceBubble
        self.bubble = ToastBubble(self.frame); self.bubble.clicked.connect(self.paste_from_bubble); self.bubble_url = ""; self.ask_bubble = ChoiceBubble(self.frame); self.pending = []

    def _save_rule_cfg(self, msg):
        self.cfg["junk_words"] = self.junk_in.text(); self.cfg["keep_words"] = self.keep_in.text()
        with open(CONFIG_FILE,"w",encoding="utf-8") as f: json.dump(self.cfg, f)
        self.bubble.popup(f"✨ {msg}", "")

    def _log(self, text):
        """核心修复：追加日志并强制垂直滚动到最底部"""
        self.log_area.append(text)
        self.log_area.moveCursor(QTextCursor.MoveOperation.End)

    def delete_all_history(self):
        conn = sqlite3.connect(DB_FILE); c = conn.cursor(); c.execute("DELETE FROM history"); conn.commit(); conn.close(); self.refresh_history(); self.bubble.popup("🔥 记忆已化为尘埃", "")

    def magic_scan(self):
        t = QApplication.clipboard().text().strip()
        if "http" in t:
            self.bubble_url = t; current_box = self.url_in.toPlainText()
            if any(normalize_url(line) == normalize_url(t) for line in current_box.split('\n') if line.strip()):
                self.bubble.popup("🎀 智能识别：已在框内\n点我清理重复项", t)
            else: self.bubble.popup("🎀 发现新魔法链接！\n点我魔法贴贴", t)

    def paste_from_bubble(self):
        url = self.bubble_url; current = self.url_in.toPlainText().strip(); lines = current.split('\n') if current else []
        if any(normalize_url(l) == normalize_url(url) for l in lines):
            new_lines = [l for l in lines if normalize_url(l) != normalize_url(url)]
            self.url_in.setPlainText('\n'.join(new_lines)); self._log("✨ 已清理文本框重复项")
        else:
            self.url_in.setPlainText(f"{current}\n{url}" if current else url); self._log("✨ 魔法贴贴成功")
        self.bubble.hide()

    def refresh_history(self):
        kw = self.search_in.text().strip().lower()
        for i in reversed(range(self.scroll_layout.count())): 
            item = self.scroll_layout.itemAt(i); 
            if item and item.widget(): item.widget().setParent(None)
        conn = sqlite3.connect(DB_FILE); hists = conn.cursor().execute("SELECT title,url,source_url,cover_url FROM history WHERE title LIKE ? ORDER BY timestamp DESC LIMIT 30", (f'%{kw}%',)).fetchall(); conn.close()
        for h in hists:
            card = HistoryCard({"title":h[0],"url":h[1],"source_url":h[2],"cover_url":h[3]})
            card.clicked.connect(self.start_download_single); card.deleted.connect(self.delete_history_item); self.scroll_layout.addWidget(card, 0, Qt.AlignmentFlag.AlignHCenter)

    def delete_history_item(self, source_url):
        conn = sqlite3.connect(DB_FILE); c = conn.cursor(); c.execute("DELETE FROM history WHERE source_url=?", (source_url,)); conn.commit(); conn.close(); self.refresh_history()

    def start_analyze(self):
        t = self.url_in.toPlainText().strip()
        if not t:
            return
        self.go_btn.setEnabled(False); self.pbar.refresh(0, "🔮 探测中...")
        self.worker = AnalyzeWorker(t, self.junk_in.text(), self.keep_in.text()); self.worker.log.connect(self._log); self.worker.found.connect(self.check_dupes); self.worker.start()

    def check_dupes(self, items):
        self.pending = items; conn = sqlite3.connect(DB_FILE); c = conn.cursor(); has_dupe = False
        for it in items:
            if c.execute("SELECT 1 FROM history WHERE source_url LIKE ?", (f"%{normalize_url(it['source_url'])}%",)).fetchone(): has_dupe = True; break
        conn.close()
        if has_dupe:
            self.ask_bubble.ask(); self.ask_bubble.choice.connect(self.finalize)
        else:
            self.finalize(True)

    def finalize(self, proceed):
        try:
            self.ask_bubble.choice.disconnect()
        except Exception:
            pass
        if proceed:
            conn = sqlite3.connect(DB_FILE); c = conn.cursor()
            for it in self.pending:
                c.execute("DELETE FROM history WHERE source_url=?", (it['source_url'],))
                c.execute("INSERT INTO history (title,url,source_url,cover_url) VALUES (?,?,?,?)",(it['title'],it['url'],it['source_url'],it['cover_url']))
            conn.commit(); conn.close(); self.refresh_history(); self.start_download(self.pending)
        self.go_btn.setEnabled(True)

    def start_download_single(self, data):
        ext = "mp3" if self.audio_only.isChecked() else "mp4"
        if os.path.exists(os.path.join(self.save_path, f"{data['title']}.{ext}")):
            self.bubble.popup("✨ 魔法已存在本地！\n无需重复传送", ""); return
        self.start_download([data])

    def start_download(self, items):
        self.dw = DownloadWorker(items, self.audio_only.isChecked(), self.save_path)
        self.dw.log.connect(self._log); self.dw.progress.connect(self.pbar.refresh)
        self.dw.progress.connect(lambda v, txt: self.bubble.popup("🎉 全部任务完成啦！", "") if v >= 100 else None); self.dw.start()

    def choose_path(self):
        p = QFileDialog.getExistingDirectory(self, "选择存放地", self.save_path)
        if p: self.save_path = p; self.cfg["save_path"] = p; self._save_all_cfg()

    def _save_all_cfg(self):
        with open(CONFIG_FILE,"w",encoding="utf-8") as f: json.dump(self.cfg, f)

    def mousePressEvent(self, e):
        if e.button() == Qt.MouseButton.LeftButton:
            self.old_pos = e.globalPosition().toPoint()
    def mouseMoveEvent(self, e):
        if e.buttons() == Qt.MouseButton.LeftButton and hasattr(self, 'old_pos'):
            delta = e.globalPosition().toPoint() - self.old_pos
            self.move(self.x() + delta.x(), self.y() + delta.y()); self.old_pos = e.globalPosition().toPoint()

class ToastBubble(QPushButton):
    def __init__(self, parent):
        super().__init__(parent); self.setFixedSize(280, 80); self.hide()
        self.setStyleSheet("background:rgba(255,182,197,0.95); color:white; border:3px solid white; border-radius:35px; font-weight:bold; font-size:12px; padding:10px;")
        self.target = ""; self.timer = QTimer(); self.timer.timeout.connect(self.hide)
    def popup(self, text, url):
        self.setText(text); self.target = url; self.move(110, 220); self.show(); self.raise_(); self.timer.start(5000)

class ChoiceBubble(QFrame):
    choice = pyqtSignal(bool)
    def __init__(self, parent):
        super().__init__(parent); self.setFixedSize(320, 160); self.hide()
        self.setStyleSheet("background:white; border:3px solid #FFB7C5; border-radius:25px;")
        l = QVBoxLayout(self); txt = QLabel("发现重复的魔法目标！\n要抹除旧记忆重新传送吗？")
        txt.setAlignment(Qt.AlignmentFlag.AlignCenter); txt.setStyleSheet("color:#FF69B4; font-weight:bold; border:none;")
        l.addWidget(txt); bl = QHBoxLayout()
        y = MagicButton("是 (覆盖)", "#FF69B4", "#FF1493"); n = MagicButton("否 (跳过)", "#B2EBF2", "#81D4FA")
        y.clicked.connect(lambda: [self.hide(), self.choice.emit(True)])
        n.clicked.connect(lambda: [self.hide(), self.choice.emit(False)])
        bl.addWidget(y); bl.addWidget(n); l.addLayout(bl)
    def ask(self): self.move(90, 300); self.show(); self.raise_()

if __name__ == "__main__":
    app = QApplication(sys.argv); w = Main(); w.show(); sys.exit(app.exec())