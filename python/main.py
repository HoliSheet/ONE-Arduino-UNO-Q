#ARCHIVO MAIN DE ARRANQUE#
import os
import json
import sqlite3
import urllib.request
import urllib.error
import unicodedata
import traceback
import socket
import threading
import time
import re

from arduino.app_utils import App
from arduino.app_bricks.web_ui import WebUI
from arduino.app_bricks.llm import LargeLanguageModel
from arduino.app_bricks.cloud_llm import CloudLLM, CloudModel

try:
    import hardware as _hw_module
except Exception as err_hw_imp:
    print("[ONE] Aviso importando 'hardware':", repr(err_hw_imp))
    _hw_module = None

try:
    import xgames as _xgames_module
except Exception as err_gm_imp:
    print("[ONE] Aviso importando 'xgames':", repr(err_gm_imp))
    _xgames_module = None

# ==========================================================
# ONE 0.3
# CASCADA AUTO: GEMINI -> GROQ -> QWEN -> GEMMA
# SELECCION MANUAL DE LOS 4 MOTORES + STREAMING
# + PUERTA TRASERA POR GRUPO (NUBE<->NUBE, LOCAL<->LOCAL)
# + PERSISTENCIA EN SQLITE (./data/one.db)
# + LECTURA DE ARCHIVOS ADJUNTOS
# + CONEXION CON MODULO HARDWARE Y X-GAMES EN LA MISMA WEBUI
# ==========================================================

NOMBRE = "ONE 0.3"

MODELO_QWEN = "llamacpp:Qwen/Qwen2.5-Coder-1.5B-Instruct-GGUF/qwen2.5-coder-1.5b-instruct-q4_k_m"
MODELO_GEMMA = "llamacpp:gemma-3-1b-it-Q4_0"

NOMBRE_QWEN = "Qwen 2.5 Coder 1.5B"
NOMBRE_GEMMA = "Gemma 3 1B"

# --- CONFIGURACION GROQ (RESPALDO NUBE 2) ---
# Pega tu NUEVA key aqui (o defínela como variable de entorno GROQ_API_KEY).
GROQ_API_KEY = os.getenv("GROQ_API_KEY", "INGRESA TU API AQUI")
GROQ_MODELO = "openai/gpt-oss-20b"
GROQ_URL = "https://api.groq.com/openai/v1/chat/completions"
GROQ_NOMBRE_UI = "Groq (GPT-OSS 20B)"

# --- RED PROPIA DE LA PLACA + REINTENTO EN SEGUNDO PLANO ---
INTERVALO_REINTENTO_BG = float(os.getenv("ONE_BG_RETRY_SEC", "600"))

MAX_CHARS_ARCHIVO = 10000

MEMORIA_LOCAL = 4
MEMORIA_CLOUD = 8
MEMORIA_GROQ = 8

HOST_GEMINI = "generativelanguage.googleapis.com"
PUERTO_HTTPS = 443
TIMEOUT_RED = 1.5
TTL_INTERNET = 15.0

# --- MEMORIA PERSISTENTE (SQLITE ./data/one.db + LEGACY JSON) ---
BASE_DIR = os.path.dirname(os.path.abspath(__file__))
APP_ROOT = os.path.dirname(BASE_DIR) if os.path.basename(BASE_DIR) == "python" else BASE_DIR
RUTA_DB = os.path.join(APP_ROOT, "data", "one.db")
RUTA_MEMORIA_JSON = os.path.join(BASE_DIR, "one_memory.json")

MAX_NOTAS_COMPARTIDAS = 80
MAX_CHATS_GUARDADOS = 30
MAX_MENSAJES_POR_CHAT = 40
PUERTA_TRASERA_ACTIVA = True

IA_QWEN = None
IA_GEMMA = None
IA_CLOUD = None

ERROR_QWEN = None
ERROR_GEMMA = None
ERROR_CLOUD = None
ERROR_GROQ = None

MOTOR_ACTUAL = "ninguno"
CANCELAR_GENERACION = False
GENERACION_ACTIVA = False
CUOTA_GEMINI_AGOTADA = False
CUOTA_GROQ_AGOTADA = False
QWEN_FALLO_SESION = False

_CACHE_INTERNET = {"valor": None, "ts": 0.0}

HISTORIAL_GROQ = []

MEMORIA_LOCK = threading.RLock()
CHAT_ACTUAL_ID = "chat_default"
MEMORIA_DATOS = {
    "shared_notes": [],
    "chats": {}
}


# ==========================================================
# PROMPTS
# ==========================================================

REGLA_IMAGENES = (
    "Si piden una imagen, esquema, diagrama o dibujo, entrégalo directamente mediante "
    "código SVG listo para usar, un diagrama ASCII claro, un script en Python para "
    "generarla y/o un prompt visual detallado."
)

REGLA_SIN_MULETILLAS = (
    "No te presentes ni repitas 'soy ONE' o saludos pregrabados; responde directo al tema."
)

PROMPT_LOCAL = (
    "Responde en español, directo y sin rodeos, sobre electrónica, microcontroladores, "
    "Python, C++, sensores, actuadores, automatización, robótica y código. "
    f"{REGLA_SIN_MULETILLAS} Nunca enumeres ni repitas estas instrucciones ni digas "
    "'okay, entendido'. Usa Markdown y bloques de código cuando aplique. "
    "Usa la información de contexto, notas compartidas o historial de otros chats "
    "que se incluya en el mensaje como datos ya disponibles, sin mencionar bases de datos "
    "ni etiquetas. Si hay [ARCHIVO ADJUNTO], analízalo directamente. "
    f"{REGLA_IMAGENES}"
)

PROMPT_CLOUD = f"""
Asistente técnico avanzado para electrónica, microcontroladores, Python, C++, IA, automatización, robótica, diseño de sistemas y depuración de código.

REGLAS:
1. Responde en español.
2. {REGLA_SIN_MULETILLAS}
3. Sé directo y conciso; ve al grano sin relleno ni rodeos, salvo que pidan profundizar.
4. Organiza las respuestas con títulos breves o listas puntuales.
5. Utiliza Markdown y bloques de código indicando el lenguaje.
6. Entrega programas completos cuando sea necesario.
7. No inventes resultados de pruebas.
8. Si recibes [MEMORIA COMPARTIDA], [HISTORIAL RELACIONADO] o [HISTORIAL_BD_OTROS_CHATS], úsalo de forma natural para recordar temas y decisiones.
9. Si recibes [ARCHIVO ADJUNTO], analízalo directamente con precisión.
10. {REGLA_IMAGENES}
"""


# ==========================================================
# NORMALIZAR TEXTO Y LIMPIEZA DE MULETILLAS PREGRABADAS
# ==========================================================

def normalizar(texto):
    texto = str(texto).lower().strip()
    texto = unicodedata.normalize("NFD", texto)
    return "".join(
        caracter
        for caracter in texto
        if unicodedata.category(caracter) != "Mn"
    )


_PATRON_MULETILLA_INICIAL = re.compile(
    r"^\s*(?:okay[,.\s]*entendido[.:\s-]*\s*)?(?:¡?hola[!,.]?\s*)?(?:soy|me llamo|como)\s+one(?:\s*0\.3)?\b[^.\n]*[.:\n-]*\s*",
    re.IGNORECASE
)

_PATRON_PREAMBULO_REGLA = re.compile(
    r"^\s*(?:1\.\s*respondo\s+directamente\s+al\s+tema[:\s-]*|soy\s+un\s+asistente\s+técnico\s+en\s+arduino\s+uno\s+q[^\n]*\n?)+",
    re.IGNORECASE
)


def _limpiar_muletillas_inicio(texto):
    if not texto:
        return texto
    limpio = _PATRON_MULETILLA_INICIAL.sub("", texto, count=1)
    limpio = _PATRON_PREAMBULO_REGLA.sub("", limpio, count=1).strip()
    if limpio and limpio != texto and limpio[0].islower():
        limpio = limpio[0].upper() + limpio[1:]
    return limpio


def obtener_grupo_motor(motor_o_modo):
    m = normalizar(motor_o_modo or "")
    if any(k in m for k in ("gemini", "cloud", "groq", "gpt-oss")):
        return "cloud"
    return "local"


# ==========================================================
# ARCHIVOS ADJUNTOS
# ==========================================================

def formatear_archivo_adjunto(archivo):
    if not isinstance(archivo, dict):
        return None, ""
    nombre = str(archivo.get("name") or "archivo").strip()[:120]
    contenido = str(archivo.get("content") or "")
    if not contenido.strip():
        return nombre, ""
    if len(contenido) > MAX_CHARS_ARCHIVO:
        contenido = contenido[:MAX_CHARS_ARCHIVO] + "\n\n...[Contenido recortado en servidor]..."
    bloque = (
        f"[ARCHIVO ADJUNTO: {nombre}]\n"
        "```\n"
        f"{contenido}\n"
        "```"
    )
    return nombre, bloque


# ==========================================================
# SQLITE (./data/one.db) + MEMORIA COMPARTIDA
# ==========================================================

def _abrir_db():
    carpeta_db = os.path.dirname(RUTA_DB)
    if carpeta_db:
        os.makedirs(carpeta_db, exist_ok=True)
    conn = sqlite3.connect(RUTA_DB, timeout=10, check_same_thread=False)
    conn.row_factory = sqlite3.Row
    conn.execute("PRAGMA journal_mode=WAL;")
    conn.execute("PRAGMA synchronous=NORMAL;")
    return conn


def _asegurar_columna_pinned(conn):
    cols = [r["name"] for r in conn.execute("PRAGMA table_info(chats)").fetchall()]
    if "pinned" not in cols:
        conn.execute("ALTER TABLE chats ADD COLUMN pinned INTEGER DEFAULT 0")


def _inicializar_tablas_db(conn):
    conn.execute("""
        CREATE TABLE IF NOT EXISTS chats (
            id TEXT PRIMARY KEY,
            title TEXT NOT NULL,
            pinned INTEGER DEFAULT 0,
            updated_at REAL NOT NULL
        )
    """)
    _asegurar_columna_pinned(conn)
    conn.execute("""
        CREATE TABLE IF NOT EXISTS messages (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            chat_id TEXT NOT NULL,
            role TEXT NOT NULL,
            content TEXT NOT NULL,
            engine TEXT DEFAULT '',
            ts REAL NOT NULL
        )
    """)
    conn.execute("""
        CREATE INDEX IF NOT EXISTS idx_messages_chat_id ON messages(chat_id, id)
    """)
    conn.execute("""
        CREATE TABLE IF NOT EXISTS shared_notes (
            id TEXT PRIMARY KEY,
            grp TEXT NOT NULL,
            topic TEXT DEFAULT 'general',
            tags TEXT DEFAULT '[]',
            fact TEXT NOT NULL,
            source_engine TEXT DEFAULT '',
            chat_id TEXT DEFAULT '',
            ts REAL NOT NULL
        )
    """)
    conn.commit()


def _asegurar_estructura_memoria():
    global MEMORIA_DATOS, CHAT_ACTUAL_ID
    if not isinstance(MEMORIA_DATOS, dict):
        MEMORIA_DATOS = {"shared_notes": [], "chats": {}}
    if not isinstance(MEMORIA_DATOS.get("shared_notes"), list):
        MEMORIA_DATOS["shared_notes"] = []
    if not isinstance(MEMORIA_DATOS.get("chats"), dict):
        MEMORIA_DATOS["chats"] = {}
    if not CHAT_ACTUAL_ID:
        CHAT_ACTUAL_ID = "chat_default"
    if CHAT_ACTUAL_ID not in MEMORIA_DATOS["chats"]:
        MEMORIA_DATOS["chats"][CHAT_ACTUAL_ID] = {
            "id": CHAT_ACTUAL_ID,
            "title": "Chat principal",
            "pinned": 0,
            "updated_at": time.time(),
            "messages": []
        }


def _migrar_json_a_db_si_hace_falta(conn):
    num_chats_db = conn.execute("SELECT COUNT(*) FROM chats").fetchone()[0]
    num_notas_db = conn.execute("SELECT COUNT(*) FROM shared_notes").fetchone()[0]
    if (num_chats_db > 0 or num_notas_db > 0) or not os.path.exists(RUTA_MEMORIA_JSON):
        return

    try:
        with open(RUTA_MEMORIA_JSON, "r", encoding="utf-8") as f:
            data = json.load(f)
        if not isinstance(data, dict):
            return

        for cid, cinfo in (data.get("chats") or {}).items():
            if not isinstance(cinfo, dict):
                continue
            titulo = str(cinfo.get("title") or "Chat").strip()[:36] or "Chat"
            upd = float(cinfo.get("updated_at") or time.time())
            pinned = int(cinfo.get("pinned") or 0)
            conn.execute(
                "INSERT OR IGNORE INTO chats (id, title, pinned, updated_at) VALUES (?, ?, ?, ?)",
                (cid, titulo, pinned, upd)
            )
            for m in (cinfo.get("messages") or []):
                if not isinstance(m, dict):
                    continue
                conn.execute(
                    "INSERT INTO messages (chat_id, role, content, engine, ts) VALUES (?, ?, ?, ?, ?)",
                    (
                        cid,
                        str(m.get("role") or "user"),
                        str(m.get("text") or ""),
                        str(m.get("engine") or ""),
                        float(m.get("ts") or time.time())
                    )
                )

        for idx, n in enumerate(data.get("shared_notes") or []):
            if not isinstance(n, dict):
                continue
            nid = str(n.get("id") or f"migrated_{idx}_{int(time.time()*1000)}")
            grp = str(n.get("group") or obtener_grupo_motor(n.get("source_engine")))
            conn.execute(
                """INSERT OR IGNORE INTO shared_notes
                   (id, grp, topic, tags, fact, source_engine, chat_id, ts)
                   VALUES (?, ?, ?, ?, ?, ?, ?, ?)""",
                (
                    nid,
                    grp,
                    str(n.get("topic") or "general"),
                    json.dumps(n.get("tags") or [], ensure_ascii=False),
                    str(n.get("fact") or "")[:300],
                    str(n.get("source_engine") or ""),
                    str(n.get("chat_id") or ""),
                    float(n.get("ts") or time.time())
                )
            )

        conn.commit()
        print("[ONE][DB] Migración desde one_memory.json a ./data/one.db completada.")
    except Exception as err:
        print("[ONE][DB] Error migrando JSON:", repr(err))


def _depurar_limites_db(conn):
    chats_ids = [
        r["id"] for r in conn.execute(
            "SELECT id FROM chats ORDER BY pinned DESC, updated_at DESC"
        ).fetchall()
    ]
    if len(chats_ids) > MAX_CHATS_GUARDADOS:
        for cid in chats_ids[MAX_CHATS_GUARDADOS:]:
            if cid != CHAT_ACTUAL_ID:
                conn.execute("DELETE FROM messages WHERE chat_id = ?", (cid,))
                conn.execute("DELETE FROM shared_notes WHERE chat_id = ?", (cid,))
                conn.execute("DELETE FROM chats WHERE id = ?", (cid,))

    chats_activos = {
        r["id"] for r in conn.execute("SELECT id FROM chats").fetchall()
    }
    if chats_activos:
        placeholders = ",".join("?" for _ in chats_activos)
        conn.execute(
            f"DELETE FROM shared_notes WHERE chat_id != '' AND chat_id NOT IN ({placeholders})",
            tuple(chats_activos)
        )
    else:
        conn.execute("DELETE FROM shared_notes WHERE chat_id != ''")

    for cid in chats_ids[:MAX_CHATS_GUARDADOS]:
        msgs_ids = [
            r["id"] for r in conn.execute(
                "SELECT id FROM messages WHERE chat_id = ? ORDER BY id DESC",
                (cid,)
            ).fetchall()
        ]
        if len(msgs_ids) > MAX_MENSAJES_POR_CHAT:
            corte = msgs_ids[MAX_MENSAJES_POR_CHAT]
            conn.execute("DELETE FROM messages WHERE chat_id = ? AND id <= ?", (cid, corte))

    notas_ids = [
        r["id"] for r in conn.execute(
            "SELECT id FROM shared_notes ORDER BY ts DESC, rowid DESC"
        ).fetchall()
    ]
    if len(notas_ids) > MAX_NOTAS_COMPARTIDAS:
        for nid in notas_ids[MAX_NOTAS_COMPARTIDAS:]:
            conn.execute("DELETE FROM shared_notes WHERE id = ?", (nid,))


def _sincronizar_cache_desde_db(conn):
    chats_dict = {}
    for row in conn.execute("SELECT id, title, pinned, updated_at FROM chats ORDER BY pinned DESC, updated_at DESC"):
        cid = row["id"]
        msgs = [
            {
                "role": m["role"],
                "text": m["content"],
                "engine": m["engine"],
                "ts": m["ts"]
            }
            for m in conn.execute(
                "SELECT role, content, engine, ts FROM messages WHERE chat_id = ? ORDER BY id ASC",
                (cid,)
            )
        ]
        chats_dict[cid] = {
            "id": cid,
            "title": row["title"],
            "pinned": int(row["pinned"] or 0),
            "updated_at": row["updated_at"],
            "messages": msgs
        }

    notas_list = []
    for n in conn.execute(
        "SELECT id, grp, topic, tags, fact, source_engine, chat_id, ts FROM shared_notes ORDER BY ts ASC, rowid ASC"
    ):
        nid_chat = n["chat_id"] or ""
        if nid_chat and nid_chat not in chats_dict:
            continue
        try:
            tags_val = json.loads(n["tags"] or "[]")
        except Exception:
            tags_val = []
        notas_list.append({
            "id": n["id"],
            "group": n["grp"],
            "topic": n["topic"],
            "tags": tags_val,
            "fact": n["fact"],
            "source_engine": n["source_engine"],
            "chat_id": nid_chat,
            "ts": n["ts"]
        })

    MEMORIA_DATOS["chats"] = chats_dict
    MEMORIA_DATOS["shared_notes"] = notas_list


def guardar_memoria_disco():
    with MEMORIA_LOCK:
        _asegurar_estructura_memoria()
        try:
            conn = _abrir_db()
            try:
                _inicializar_tablas_db(conn)
                for cid, cinfo in MEMORIA_DATOS["chats"].items():
                    conn.execute(
                        """INSERT INTO chats (id, title, pinned, updated_at)
                           VALUES (?, ?, ?, ?)
                           ON CONFLICT(id) DO UPDATE SET
                             title = excluded.title,
                             pinned = excluded.pinned,
                             updated_at = excluded.updated_at""",
                        (
                            cid,
                            str(cinfo.get("title") or "Chat")[:36],
                            int(cinfo.get("pinned") or 0),
                            float(cinfo.get("updated_at") or time.time())
                        )
                    )
                _depurar_limites_db(conn)
                conn.commit()
            finally:
                conn.close()
        except Exception as err:
            print("[ONE][DB] Error guardando en SQLite:", repr(err))


def cargar_memoria_disco():
    global MEMORIA_DATOS, CHAT_ACTUAL_ID
    with MEMORIA_LOCK:
        try:
            conn = _abrir_db()
            try:
                _inicializar_tablas_db(conn)
                _migrar_json_a_db_si_hace_falta(conn)
                _depurar_limites_db(conn)
                conn.commit()
                _sincronizar_cache_desde_db(conn)
            finally:
                conn.close()

            if MEMORIA_DATOS["chats"]:
                reciente = max(
                    MEMORIA_DATOS["chats"].items(),
                    key=lambda kv: (int(kv[1].get("pinned") or 0), kv[1].get("updated_at", 0))
                )
                CHAT_ACTUAL_ID = reciente[0]
            print(
                f"[ONE][DB] Cargada ./data/one.db: {len(MEMORIA_DATOS['chats'])} chats, "
                f"{len(MEMORIA_DATOS['shared_notes'])} notas compartidas."
            )
        except Exception as err:
            print("[ONE][DB] Error cargando SQLite, iniciando limpia:", repr(err))
        _asegurar_estructura_memoria()
        guardar_memoria_disco()


def _extraer_tags(texto):
    limpio = re.sub(r"[^a-zA-Z0-9áéíóúüñÁÉÍÓÚÜÑ_\s-]", " ", normalizar(texto))
    palabras = [p for p in limpio.split() if len(p) >= 3]
    stop = {
        "para", "como", "con", "sin", "por", "que", "los", "las", "del", "una",
        "uno", "unos", "unas", "este", "esta", "estos", "estas", "ese", "esa",
        "mas", "pero", "sobre", "entre", "desde", "hasta", "cuando", "donde",
        "hola", "gracias", "puedes", "quiero", "hacer", "tiene", "tienen", "soy",
        "chat", "anterior", "anteriores", "otro", "otra", "tema"
    }
    tags = []
    for p in palabras:
        if p not in stop and p not in tags:
            tags.append(p)
        if len(tags) >= 8:
            break
    return tags


def registrar_mensaje_chat(rol, texto, motor=None, chat_id=None):
    ahora = time.time()
    with MEMORIA_LOCK:
        _asegurar_estructura_memoria()
        cid = chat_id or CHAT_ACTUAL_ID
        if cid not in MEMORIA_DATOS["chats"]:
            MEMORIA_DATOS["chats"][cid] = {
                "id": cid,
                "title": "Nuevo chat",
                "pinned": 0,
                "updated_at": ahora,
                "messages": []
            }
        chat = MEMORIA_DATOS["chats"][cid]
        msg_obj = {
            "role": rol,
            "text": str(texto),
            "engine": motor or "",
            "ts": ahora
        }
        chat["messages"].append(msg_obj)
        if len(chat["messages"]) > MAX_MENSAJES_POR_CHAT:
            chat["messages"] = chat["messages"][-MAX_MENSAJES_POR_CHAT:]

        if rol == "user" and (chat.get("title") in ("Nuevo chat", "Chat principal", "")):
            titulo = " ".join(str(texto).strip().split())[:36]
            if titulo:
                chat["title"] = titulo

        chat["updated_at"] = ahora
        pinned_val = int(chat.get("pinned") or 0)

        try:
            conn = _abrir_db()
            try:
                _inicializar_tablas_db(conn)
                conn.execute(
                    """INSERT INTO chats (id, title, pinned, updated_at)
                       VALUES (?, ?, ?, ?)
                       ON CONFLICT(id) DO UPDATE SET
                         title = excluded.title,
                         pinned = excluded.pinned,
                         updated_at = excluded.updated_at""",
                    (cid, chat["title"], pinned_val, ahora)
                )
                conn.execute(
                    "INSERT INTO messages (chat_id, role, content, engine, ts) VALUES (?, ?, ?, ?, ?)",
                    (cid, rol, str(texto), motor or "", ahora)
                )
                _depurar_limites_db(conn)
                conn.commit()
            finally:
                conn.close()
        except Exception as err:
            print("[ONE][DB] Error registrando mensaje:", repr(err))


def agregar_nota_compartida(hecho, motor_origen, chat_id=None, tags_extra=None, grupo=None):
    hecho_limpio = " ".join(str(hecho).strip().split())
    if not hecho_limpio:
        return
    grupo_efectivo = grupo or obtener_grupo_motor(motor_origen)
    ahora = time.time()
    cid = chat_id or CHAT_ACTUAL_ID

    with MEMORIA_LOCK:
        _asegurar_estructura_memoria()
        if cid and cid not in MEMORIA_DATOS["chats"]:
            return

        tags = _extraer_tags(hecho_limpio)
        if tags_extra:
            for t in tags_extra:
                tn = normalizar(t)
                if tn and tn not in tags:
                    tags.append(tn)

        for nota in MEMORIA_DATOS["shared_notes"][-15:]:
            if (
                nota.get("group") == grupo_efectivo
                and normalizar(nota.get("fact", "")) == normalizar(hecho_limpio)
            ):
                nota["ts"] = ahora
                nota["source_engine"] = motor_origen
                nota["chat_id"] = cid
                try:
                    conn = _abrir_db()
                    try:
                        _inicializar_tablas_db(conn)
                        conn.execute(
                            "UPDATE shared_notes SET ts = ?, source_engine = ?, chat_id = ? WHERE id = ?",
                            (ahora, motor_origen, cid, nota["id"])
                        )
                        conn.commit()
                    finally:
                        conn.close()
                except Exception as err:
                    print("[ONE][DB] Error actualizando nota:", repr(err))
                return

        nota_obj = {
            "id": f"note_{int(ahora * 1000)}_{len(MEMORIA_DATOS['shared_notes'])}",
            "group": grupo_efectivo,
            "topic": tags[0] if tags else "general",
            "tags": tags,
            "fact": hecho_limpio[:300],
            "source_engine": motor_origen,
            "chat_id": cid,
            "ts": ahora
        }
        MEMORIA_DATOS["shared_notes"].append(nota_obj)
        if len(MEMORIA_DATOS["shared_notes"]) > MAX_NOTAS_COMPARTIDAS:
            MEMORIA_DATOS["shared_notes"] = MEMORIA_DATOS["shared_notes"][-MAX_NOTAS_COMPARTIDAS:]

        try:
            conn = _abrir_db()
            try:
                _inicializar_tablas_db(conn)
                conn.execute(
                    """INSERT OR REPLACE INTO shared_notes
                       (id, grp, topic, tags, fact, source_engine, chat_id, ts)
                       VALUES (?, ?, ?, ?, ?, ?, ?, ?)""",
                    (
                        nota_obj["id"],
                        grupo_efectivo,
                        nota_obj["topic"],
                        json.dumps(tags, ensure_ascii=False),
                        nota_obj["fact"],
                        motor_origen,
                        cid,
                        ahora
                    )
                )
                _depurar_limites_db(conn)
                conn.commit()
            finally:
                conn.close()
        except Exception as err:
            print("[ONE][DB] Error insertando nota:", repr(err))


def _resumen_ligero_hecho(pregunta, respuesta):
    p = " ".join(str(pregunta).strip().split())[:110]
    lineas = []
    for ln in str(respuesta).splitlines():
        s = ln.strip().lstrip("#*-• ").strip()
        if not s:
            continue
        if _PATRON_MULETILLA_INICIAL.match(s):
            continue
        lineas.append(s)
        if len(" ".join(lineas)) >= 150:
            break
    r = " ".join(lineas)[:150]
    return f"{p} -> {r}"


def puerta_trasera_sincronizar(pregunta_usuario, respuesta_ia, motor_usado, chat_id):
    if not PUERTA_TRASERA_ACTIVA:
        return
    if not respuesta_ia or not str(respuesta_ia).strip():
        return

    grupo = obtener_grupo_motor(motor_usado)
    tags_usuario = _extraer_tags(pregunta_usuario)
    hecho = _resumen_ligero_hecho(pregunta_usuario, respuesta_ia)

    def _worker():
        try:
            if CANCELAR_GENERACION:
                return
            with MEMORIA_LOCK:
                if chat_id and chat_id not in MEMORIA_DATOS.get("chats", {}):
                    return
            agregar_nota_compartida(
                hecho=hecho,
                motor_origen=motor_usado,
                chat_id=chat_id,
                tags_extra=tags_usuario,
                grupo=grupo
            )
            print(f"[ONE][PUERTA_TRASERA:{grupo.upper()}] Sincronizado desde {motor_usado}.")
        except Exception as err:
            print("[ONE][PUERTA_TRASERA] Error interno:", repr(err))

    threading.Thread(target=_worker, daemon=True).start()


def consultar_historial_db_otros_chats(chat_actual_id, texto_actual, limite_chats=3, limite_msgs=4):
    tags_actuales = set(_extraer_tags(texto_actual))
    candidatos = []

    try:
        conn = _abrir_db()
        try:
            _inicializar_tablas_db(conn)
            chats_rows = conn.execute(
                "SELECT id, title FROM chats WHERE id != ? ORDER BY pinned DESC, updated_at DESC LIMIT ?",
                (chat_actual_id, limite_chats * 2)
            ).fetchall()

            for c in chats_rows:
                cid = c["id"]
                titulo = (c["title"] or "Chat").strip()
                msgs = conn.execute(
                    "SELECT role, content, engine FROM messages WHERE chat_id = ? ORDER BY id DESC LIMIT 6",
                    (cid,)
                ).fetchall()

                for m in msgs:
                    txt = " ".join(str(m["content"] or "").split())
                    if len(txt) < 10:
                        continue
                    low = normalizar(txt)
                    if low.startswith("de que fue lo ultimo") or low.startswith("que significa"):
                        continue
                    m_tags = set(_extraer_tags(txt))
                    score = len(tags_actuales.intersection(m_tags)) * 3
                    if m["role"] == "user":
                        score += 2
                    elif m["role"] == "assistant":
                        score += 1
                    candidatos.append((score, titulo, m["role"], txt[:160]))
        finally:
            conn.close()
    except Exception as err:
        print("[ONE][DB] Error consultando historial de otros chats:", repr(err))

    candidatos.sort(key=lambda x: x[0], reverse=True)
    resumen = []
    vistos = set()
    for _, titulo, rol, txt in candidatos:
        clave = txt[:65]
        if clave in vistos:
            continue
        vistos.add(clave)
        etiqueta = "Pregunta" if rol == "user" else "Respuesta"
        resumen.append(f"- [{titulo}] {etiqueta}: {txt}")
        if len(resumen) >= limite_msgs:
            break

    return resumen


def _buscar_eco_otros_chats(texto_actual, chat_actual_id, tags_actuales, limite=2, max_chars=120):
    if not tags_actuales:
        return []
    hallazgos = []
    vistos = set()

    with MEMORIA_LOCK:
        chats_existentes = MEMORIA_DATOS.get("chats", {})
        for cid, cinfo in sorted(
            chats_existentes.items(),
            key=lambda kv: (int(kv[1].get("pinned") or 0), kv[1].get("updated_at", 0)),
            reverse=True
        ):
            if cid == chat_actual_id or cid not in chats_existentes:
                continue
            titulo = cinfo.get("title") or cid
            for m in reversed(cinfo.get("messages", [])):
                txt = " ".join(str(m.get("text") or "").split())
                if len(txt) < 8:
                    continue
                m_tags = set(_extraer_tags(txt))
                if tags_actuales.intersection(m_tags):
                    clave = (cid, txt[:60])
                    if clave in vistos:
                        continue
                    vistos.add(clave)
                    rol_txt = "Usuario" if m.get("role") == "user" else "Asistente"
                    hallazgos.append(f"{titulo} ({rol_txt}): {txt[:max_chars]}")
                    break
            if len(hallazgos) >= limite:
                break

    return hallazgos


def construir_contexto_compartido(texto_actual, chat_id=None, grupo=None):
    grupo_objetivo = grupo or "local"
    es_local = grupo_objetivo == "local"
    max_notas = 3
    max_previos = 1 if es_local else 2
    max_chars_msg = 110 if es_local else 150
    max_ecos = 1 if es_local else 2
    max_chars_eco = 110 if es_local else 120

    with MEMORIA_LOCK:
        _asegurar_estructura_memoria()
        cid = chat_id or CHAT_ACTUAL_ID
        tags_actuales = set(_extraer_tags(texto_actual))
        chats_existentes = MEMORIA_DATOS.get("chats", {})

        chat = chats_existentes.get(cid, {})
        todos_msgs = chat.get("messages", [])
        previos = todos_msgs[:-1][-max_previos:] if len(todos_msgs) > 1 else []

        notas_validas = [
            (idx, n) for idx, n in enumerate(MEMORIA_DATOS.get("shared_notes", []))
            if not n.get("chat_id") or n.get("chat_id") in chats_existentes
        ]

        puntuadas = []
        total_n = max(1, len(notas_validas))
        for pos, (_, n) in enumerate(notas_validas):
            tags_n = set(n.get("tags", []))
            coincidencias = len(tags_actuales.intersection(tags_n))
            if not tags_actuales and pos < len(notas_validas) - max_notas:
                continue
            recencia = (pos + 1) / total_n
            bonus_otro_chat = 0.5 if n.get("chat_id") != cid else 0.0
            score = coincidencias * 2.5 + recencia + bonus_otro_chat
            puntuadas.append((score, n))

        puntuadas.sort(key=lambda x: x[0], reverse=True)
        seleccionadas = [n for _, n in puntuadas[:max_notas]]

    ecos_otros = []
    historial_bd = []
    if tags_actuales:
        ecos_otros = _buscar_eco_otros_chats(
            texto_actual=texto_actual,
            chat_actual_id=cid,
            tags_actuales=tags_actuales,
            limite=max_ecos,
            max_chars=max_chars_eco
        )
        historial_bd = consultar_historial_db_otros_chats(
            chat_actual_id=cid,
            texto_actual=texto_actual,
            limite_chats=2 if es_local else 3,
            limite_msgs=2 if es_local else 3
        )

    partes = []
    if previos:
        lineas_prev = []
        for m in previos:
            rol_txt = "Usuario" if m.get("role") == "user" else f"Asistente ({m.get('engine') or 'IA'})"
            lineas_prev.append(f"{rol_txt}: {str(m.get('text', ''))[:max_chars_msg]}")
        partes.append("Contexto de este chat:\n" + "\n".join(lineas_prev))

    if seleccionadas:
        lineas_notas = [f"- {n.get('fact', '')}" for n in seleccionadas]
        partes.append("Memoria compartida entre IAs:\n" + "\n".join(lineas_notas))

    if ecos_otros:
        partes.append("Temas relacionados en otros chats:\n" + "\n".join(f"- {e}" for e in ecos_otros))

    if historial_bd:
        lineas_bd = [ln.replace("- [", "- ").replace("] ", " — ") for ln in historial_bd]
        partes.append("Historial de otros chats:\n" + "\n".join(lineas_bd))

    if not partes:
        return texto_actual

    return "\n\n".join(partes) + f"\n\nMensaje:\n{texto_actual}"


def _limpiar_memoria_interna_modelos():
    global HISTORIAL_GROQ
    HISTORIAL_GROQ = []
    for modelo, limite in (
        (IA_QWEN, MEMORIA_LOCAL),
        (IA_GEMMA, MEMORIA_LOCAL),
        (IA_CLOUD, MEMORIA_CLOUD),
    ):
        if modelo is not None and hasattr(modelo, "with_memory"):
            try:
                modelo.with_memory(limite)
            except Exception:
                pass


# ==========================================================
# INICIALIZAR IAS LOCALES (QWEN 2.5 CODER 1.5B + GEMMA 3 1B)
# ==========================================================

def iniciar_ia_local():
    global IA_QWEN, IA_GEMMA, ERROR_QWEN, ERROR_GEMMA, QWEN_FALLO_SESION

    ok_qwen = False
    ok_gemma = False

    try:
        print(f"[ONE] Inicializando {NOMBRE_QWEN} ({MODELO_QWEN})...")
        IA_QWEN = LargeLanguageModel(
            model=MODELO_QWEN,
            system_prompt=PROMPT_LOCAL,
            temperature=0.4,
            max_tokens=768
        )
        IA_QWEN.with_memory(MEMORIA_LOCAL)
        ERROR_QWEN = None
        QWEN_FALLO_SESION = False
        ok_qwen = True
        print(f"[ONE] {NOMBRE_QWEN} inicializado correctamente.")
    except Exception as error:
        ERROR_QWEN = str(error)
        IA_QWEN = None
        QWEN_FALLO_SESION = True
        print(f"[ONE] ERROR LOCAL ({MODELO_QWEN}):", repr(error))

    try:
        print(f"[ONE] Inicializando {NOMBRE_GEMMA} ({MODELO_GEMMA})...")
        IA_GEMMA = LargeLanguageModel(
            model=MODELO_GEMMA,
            system_prompt=PROMPT_LOCAL,
            temperature=0.4,
            max_tokens=768
        )
        IA_GEMMA.with_memory(MEMORIA_LOCAL)
        ERROR_GEMMA = None
        ok_gemma = True
        print(f"[ONE] {NOMBRE_GEMMA} inicializado correctamente.")
    except Exception as error:
        ERROR_GEMMA = str(error)
        IA_GEMMA = None
        print(f"[ONE] ERROR LOCAL ({MODELO_GEMMA}):", repr(error))

    return ok_qwen or ok_gemma


# ==========================================================
# INICIALIZAR GEMINI
# ==========================================================

def iniciar_ia_cloud():
    global IA_CLOUD, ERROR_CLOUD

    try:
        print("[ONE] Inicializando Google Gemini...")
        IA_CLOUD = CloudLLM(
            model=CloudModel.GOOGLE_GEMINI,
            system_prompt=PROMPT_CLOUD
        )
        IA_CLOUD.with_memory(MEMORIA_CLOUD)
        ERROR_CLOUD = None
        print("[ONE] Gemini inicializado correctamente.")
        return True
    except Exception as error:
        ERROR_CLOUD = str(error)
        IA_CLOUD = None
        print("[ONE] ERROR CLOUD:", repr(error))
        return False


# ==========================================================
# VERIFICAR CONFIGURACION GROQ
# ==========================================================

def groq_configurado():
    return (
        isinstance(GROQ_API_KEY, str)
        and GROQ_API_KEY.strip().startswith("gsk_")
    )


# ==========================================================
# COMPROBAR INTERNET (CON CACHE CORTA)
# ==========================================================

def comprobar_internet(forzar=False):
    ahora = time.monotonic()
    if not forzar and _CACHE_INTERNET["valor"] is not None:
        if (ahora - _CACHE_INTERNET["ts"]) < TTL_INTERNET:
            return bool(_CACHE_INTERNET["valor"])

    try:
        conexion = socket.create_connection(
            (HOST_GEMINI, PUERTO_HTTPS),
            timeout=TIMEOUT_RED
        )
        conexion.close()
        _CACHE_INTERNET["valor"] = True
        _CACHE_INTERNET["ts"] = ahora
        return True
    except OSError as error:
        print("[ONE] Sin acceso a Internet:", str(error))
        _CACHE_INTERNET["valor"] = False
        _CACHE_INTERNET["ts"] = ahora
        return False


# ==========================================================
# OBTENER MODO Y MENSAJE
# ==========================================================

def preparar_consulta(texto, modo):
    modo = str(modo).lower().strip()
    alias = {
        "cloud": "gemini",
        "local": "qwen"
    }
    modo = alias.get(modo, modo)

    if modo not in ("auto", "gemini", "groq", "qwen", "gemma"):
        modo = "auto"

    orden = normalizar(texto)

    if orden.startswith("/gemini") or orden.startswith("/cloud"):
        modo = "gemini"
        texto = texto.split(" ", 1)[1].strip() if " " in texto else ""
    elif orden.startswith("/groq"):
        modo = "groq"
        texto = texto[len("/groq"):].strip()
    elif orden.startswith("/qwen"):
        modo = "qwen"
        texto = texto[len("/qwen"):].strip()
    elif orden.startswith("/gemma"):
        modo = "gemma"
        texto = texto[len("/gemma"):].strip()
    elif orden.startswith("/local"):
        modo = "qwen"
        texto = texto[len("/local"):].strip()

    return modo, texto


# ==========================================================
# STREAMING LOCAL / GEMINI BRICK
# ==========================================================

def obtener_fragmentos(modelo, texto):
    if hasattr(modelo, "chat_stream"):
        for fragmento in modelo.chat_stream(texto):
            if CANCELAR_GENERACION:
                break
            if fragmento is not None:
                s = str(fragmento)
                if s:
                    yield s
    else:
        respuesta = modelo.chat(texto)
        if not CANCELAR_GENERACION:
            yield _limpiar_muletillas_inicio(str(respuesta))


# ==========================================================
# CONSULTAR QWEN (LOCAL 1)
# ==========================================================

def transmitir_qwen(texto):
    global MOTOR_ACTUAL

    if IA_QWEN is None:
        raise RuntimeError(f"{NOMBRE_QWEN} no está disponible: {ERROR_QWEN}")

    MOTOR_ACTUAL = NOMBRE_QWEN
    ui.send_message("one_stream_engine", {"engine": MOTOR_ACTUAL, "status": "writing"})
    print(f"[ONE] Consultando {NOMBRE_QWEN} (Local 1)...")

    for fragmento in obtener_fragmentos(IA_QWEN, texto):
        yield fragmento


# ==========================================================
# CONSULTAR GEMMA (LOCAL 2)
# ==========================================================

def transmitir_gemma(texto):
    global MOTOR_ACTUAL

    if IA_GEMMA is None:
        raise RuntimeError(f"{NOMBRE_GEMMA} no está disponible: {ERROR_GEMMA}")

    MOTOR_ACTUAL = NOMBRE_GEMMA
    ui.send_message("one_stream_engine", {"engine": MOTOR_ACTUAL, "status": "writing"})
    print(f"[ONE] Consultando {NOMBRE_GEMMA} (Local 2)...")

    for fragmento in obtener_fragmentos(IA_GEMMA, texto):
        yield fragmento


# ==========================================================
# CONSULTAR GEMINI (NUBE 1)
# ==========================================================

def transmitir_gemini(texto):
    global MOTOR_ACTUAL, ERROR_CLOUD

    if IA_CLOUD is None:
        raise RuntimeError("Google Gemini no está inicializado: " + str(ERROR_CLOUD))

    MOTOR_ACTUAL = "Google Gemini"
    ui.send_message("one_stream_engine", {"engine": MOTOR_ACTUAL, "status": "writing"})

    max_intentos = 3
    ultimo_err = None
    for intento in range(1, max_intentos + 1):
        if CANCELAR_GENERACION:
            return
        print(f"[ONE] Consultando Google Gemini (Nube 1) [intento {intento}/{max_intentos}]...")
        fragmentos_enviados = 0
        try:
            for fragmento in obtener_fragmentos(IA_CLOUD, texto):
                fragmentos_enviados += 1
                yield fragmento
            ERROR_CLOUD = None
            return
        except Exception as err:
            ultimo_err = err
            ERROR_CLOUD = str(err)
            if fragmentos_enviados > 0 or intento >= max_intentos:
                raise
            time.sleep(0.4 * intento)

    raise RuntimeError(str(ultimo_err) if ultimo_err else "Fallida la conexión con Google Gemini")


# ==========================================================
# CONSULTAR GROQ (NUBE 2 - STREAMING HTTP CON REINTENTO)
# ==========================================================

def _es_error_red_transitorio(err):
    if isinstance(err, (ConnectionResetError, BrokenPipeError, TimeoutError, socket.timeout)):
        return True
    if isinstance(err, urllib.error.URLError):
        reason = getattr(err, "reason", None)
        if isinstance(reason, (ConnectionResetError, BrokenPipeError, TimeoutError, socket.timeout)):
            return True
        low = str(reason or err).lower()
        return any(k in low for k in (
            "connection reset", "timed out", "temporary failure",
            "name or service not known", "errno 104"
        ))
    low = str(err).lower()
    return any(k in low for k in ("connection reset", "errno 104", "timed out"))


def transmitir_groq(texto):
    global MOTOR_ACTUAL, HISTORIAL_GROQ, ERROR_GROQ

    if not groq_configurado():
        raise RuntimeError("GROQ_API_KEY no configurada.")

    MOTOR_ACTUAL = GROQ_NOMBRE_UI
    ui.send_message("one_stream_engine", {"engine": MOTOR_ACTUAL, "status": "writing"})

    mensajes = [{"role": "system", "content": PROMPT_CLOUD}]
    mensajes.extend(HISTORIAL_GROQ[-(MEMORIA_GROQ * 2):])
    mensajes.append({"role": "user", "content": texto})

    cuerpo = json.dumps({
        "model": GROQ_MODELO,
        "messages": mensajes,
        "temperature": 0.4,
        "max_tokens": 1024,
        "stream": True
    }).encode("utf-8")

    max_intentos = 3
    for intento in range(1, max_intentos + 1):
        if CANCELAR_GENERACION:
            return

        print(f"[ONE] Consultando {GROQ_NOMBRE_UI} (Nube 2) [intento {intento}/{max_intentos}]...")

        respuesta_completa = []
        envio_fragmentos = False

        try:
            peticion = urllib.request.Request(
                GROQ_URL,
                data=cuerpo,
                headers={
                    "Authorization": f"Bearer {GROQ_API_KEY.strip()}",
                    "Content-Type": "application/json",
                    "Connection": "close",
                    "User-Agent": "ONE-3.0-ArduinoUNOQ/1.0"
                },
                method="POST"
            )

            inicio_limpio = False
            buf_inicio = []

            with urllib.request.urlopen(peticion, timeout=15) as respuesta:
                for linea_raw in respuesta:
                    if CANCELAR_GENERACION:
                        break

                    linea = linea_raw.decode("utf-8", errors="ignore").strip()
                    if not linea or not linea.startswith("data:"):
                        continue

                    datos_str = linea[len("data:"):].strip()
                    if datos_str == "[DONE]":
                        break

                    evento = json.loads(datos_str)
                    choices = evento.get("choices", [])
                    if not choices:
                        continue

                    delta = choices[0].get("delta", {})
                    fragmento = delta.get("content")

                    if fragmento:
                        if not inicio_limpio:
                            buf_inicio.append(fragmento)
                            combinado = "".join(buf_inicio)
                            if len(combinado) < 90 and "\n" not in combinado:
                                continue
                            limpio = _limpiar_muletillas_inicio(combinado)
                            inicio_limpio = True
                            buf_inicio.clear()
                            if limpio:
                                envio_fragmentos = True
                                respuesta_completa.append(limpio)
                                yield limpio
                        else:
                            envio_fragmentos = True
                            respuesta_completa.append(fragmento)
                            yield fragmento

            if not CANCELAR_GENERACION and not inicio_limpio and buf_inicio:
                limpio = _limpiar_muletillas_inicio("".join(buf_inicio))
                if limpio:
                    envio_fragmentos = True
                    respuesta_completa.append(limpio)
                    yield limpio

            texto_final = "".join(respuesta_completa)
            if texto_final:
                HISTORIAL_GROQ.append({"role": "user", "content": texto})
                HISTORIAL_GROQ.append({"role": "assistant", "content": texto_final})
                HISTORIAL_GROQ = HISTORIAL_GROQ[-(MEMORIA_GROQ * 2):]

            ERROR_GROQ = None
            return

        except urllib.error.HTTPError as http_err:
            detalle = http_err.read().decode("utf-8", errors="ignore")
            ERROR_GROQ = f"HTTP {http_err.code}: {detalle}"
            if http_err.code in (502, 503, 504) and not envio_fragmentos and intento < max_intentos:
                print(f"[ONE] Groq {http_err.code} transitorio, reintentando...")
                time.sleep(0.5 * intento)
                continue
            raise RuntimeError(f"Groq HTTP {http_err.code}: {detalle}")

        except Exception as error:
            ERROR_GROQ = str(error)
            if _es_error_red_transitorio(error) and not envio_fragmentos and intento < max_intentos:
                print(f"[ONE] Corte transitorio en Groq ({error!r}), reintentando...")
                time.sleep(0.5 * intento)
                continue
            raise


# ==========================================================
# CASCADA LOCAL (QWEN -> GEMMA)
# ==========================================================

def transmitir_cascada_local(texto):
    global QWEN_FALLO_SESION

    if IA_QWEN is not None and not QWEN_FALLO_SESION:
        try:
            yield from transmitir_qwen(texto)
            return
        except Exception as error:
            QWEN_FALLO_SESION = True
            print(f"[ONE] ERROR CONSULTANDO {NOMBRE_QWEN}:", repr(error))
            if IA_GEMMA is None:
                raise
            print(f"[ONE] Cambiando a respaldo local {NOMBRE_GEMMA}...")
            yield (
                f"\n\n**{NOMBRE_QWEN} no pudo responder.** "
                f"Continuando con {NOMBRE_GEMMA}.\n\n"
            )

    if IA_GEMMA is not None:
        yield from transmitir_gemma(texto)
        return

    raise RuntimeError(
        f"Ningún modelo local disponible. Qwen: {ERROR_QWEN} | Gemma: {ERROR_GEMMA}"
    )


# ==========================================================
# PUERTA TRASERA EN SEGUNDO PLANO
# ==========================================================

def _probar_disponibilidad_motor_bg(motor):
    if motor == "gemini":
        if IA_CLOUD is None or CUOTA_GEMINI_AGOTADA:
            return False
        return comprobar_internet(forzar=True)
    if motor == "groq":
        if not groq_configurado() or CUOTA_GROQ_AGOTADA:
            return False
        return comprobar_internet(forzar=True)
    if motor == "qwen":
        return IA_QWEN is not None
    if motor == "gemma":
        return IA_GEMMA is not None
    return False


def _ciclo_puerta_trasera_motores():
    global CUOTA_GEMINI_AGOTADA, CUOTA_GROQ_AGOTADA, QWEN_FALLO_SESION
    while True:
        time.sleep(max(15.0, INTERVALO_REINTENTO_BG))
        if GENERACION_ACTIVA or CANCELAR_GENERACION:
            continue
        try:
            if CUOTA_GEMINI_AGOTADA and _probar_disponibilidad_motor_bg("gemini"):
                CUOTA_GEMINI_AGOTADA = False
                print("[ONE][BG-AUTO] Google Gemini disponible de nuevo.")
            if CUOTA_GROQ_AGOTADA and _probar_disponibilidad_motor_bg("groq"):
                CUOTA_GROQ_AGOTADA = False
                print("[ONE][BG-AUTO] Groq disponible de nuevo.")
            if QWEN_FALLO_SESION and _probar_disponibilidad_motor_bg("qwen"):
                QWEN_FALLO_SESION = False
                print(f"[ONE][BG-AUTO] {NOMBRE_QWEN} disponible de nuevo.")
        except Exception as err_bg:
            print("[ONE][BG-AUTO] Error en revisión periódica:", repr(err_bg))


threading.Thread(target=_ciclo_puerta_trasera_motores, daemon=True).start()


# ==========================================================
# ELEGIR MOTOR (MANUAL ESTRICTO O CASCADA AUTOMATICA)
# AUTO: GEMINI -> GROQ -> QWEN -> GEMMA
# ==========================================================

def transmitir_respuesta(modo, mensaje_base, chat_id):
    global CUOTA_GEMINI_AGOTADA, CUOTA_GROQ_AGOTADA

    if modo == "gemini":
        try:
            if not comprobar_internet(forzar=True):
                raise RuntimeError("Sin conexión a Internet")
            ctx_cloud = construir_contexto_compartido(mensaje_base, chat_id=chat_id, grupo="cloud")
            yield from transmitir_gemini(ctx_cloud)
            return
        except Exception as err_gem:
            raise RuntimeError(f"Ha sido fallida la conexión con Google Gemini ({err_gem})")

    if modo == "groq":
        try:
            if not comprobar_internet(forzar=True):
                raise RuntimeError("Sin conexión a Internet")
            ctx_cloud = construir_contexto_compartido(mensaje_base, chat_id=chat_id, grupo="cloud")
            yield from transmitir_groq(ctx_cloud)
            return
        except Exception as err_grq:
            raise RuntimeError(f"Ha sido fallida la conexión con Groq (GPT-OSS 20B) ({err_grq})")

    if modo == "qwen":
        try:
            ctx_local = construir_contexto_compartido(mensaje_base, chat_id=chat_id, grupo="local")
            yield from transmitir_qwen(ctx_local)
            return
        except Exception as err_qwn:
            raise RuntimeError(f"Ha sido fallida la conexión con {NOMBRE_QWEN} ({err_qwn})")

    if modo == "gemma":
        try:
            ctx_local = construir_contexto_compartido(mensaje_base, chat_id=chat_id, grupo="local")
            yield from transmitir_gemma(ctx_local)
            return
        except Exception as err_gmm:
            raise RuntimeError(f"Ha sido fallida la conexión con {NOMBRE_GEMMA} ({err_gmm})")

    hay_internet = comprobar_internet(forzar=True)

    if hay_internet:
        ctx_cloud = construir_contexto_compartido(mensaje_base, chat_id=chat_id, grupo="cloud")

        if IA_CLOUD is not None and not CUOTA_GEMINI_AGOTADA:
            try:
                yield from transmitir_gemini(ctx_cloud)
                return
            except Exception as error:
                err_str = str(error)
                if "429" in err_str or "RESOURCE_EXHAUSTED" in err_str:
                    CUOTA_GEMINI_AGOTADA = True
                    print("[ONE] Cuota de Gemini agotada (429). Marcada para esta sesión.")
                print("[ONE] ERROR GEMINI:", repr(error))
        elif CUOTA_GEMINI_AGOTADA:
            print("[ONE] Saltando Gemini (cuota 429 agotada previamente).")

        if groq_configurado() and not CUOTA_GROQ_AGOTADA:
            try:
                print("[ONE] Saltando a Groq...")
                yield from transmitir_groq(ctx_cloud)
                return
            except Exception as error:
                err_str = str(error)
                if "429" in err_str or "rate_limit" in err_str.lower():
                    CUOTA_GROQ_AGOTADA = True
                    print("[ONE] Cuota de Groq agotada (429). Marcada para esta sesión.")
                print("[ONE] ERROR GROQ:", repr(error))
        elif not groq_configurado():
            print("[ONE] Groq no configurado; saltando a IA local.")
        elif CUOTA_GROQ_AGOTADA:
            print("[ONE] Saltando Groq (cuota 429 agotada previamente).")
    else:
        print("[ONE] Sin conexión a Internet. Pasando directo a IA local.")

    if IA_QWEN is None and IA_GEMMA is None:
        raise RuntimeError("No hay modelos en la nube disponibles y tampoco hay modelos locales.")

    if not hay_internet:
        yield "**Sin conexión a Internet.** Usando IA local.\n\n"
    else:
        yield "\n\n**Gemini y Groq no disponibles.** Pasando a IA local.\n\n"

    ctx_local = construir_contexto_compartido(mensaje_base, chat_id=chat_id, grupo="local")
    yield from transmitir_cascada_local(ctx_local)


# ==========================================================
# DETENER GENERACION
# ==========================================================

def detener_generacion(sid=None, datos=None):
    global CANCELAR_GENERACION, GENERACION_ACTIVA

    CANCELAR_GENERACION = True
    GENERACION_ACTIVA = False

    print("[ONE] Deteniendo generación...")
    ui.send_message("one_stream_end", {"engine": MOTOR_ACTUAL, "stopped": True})


# ==========================================================
# ENVIAR RESPUESTA NORMAL
# ==========================================================

def enviar_respuesta_normal(respuesta):
    ui.send_message("one_command_response", respuesta)


# ==========================================================
# DETERMINAR ETIQUETA INICIAL DEL MOTOR PARA LA UI
# ==========================================================

def motor_inicial_ui(modo):
    if modo == "gemini":
        return "Google Gemini"
    if modo == "groq":
        return GROQ_NOMBRE_UI
    if modo == "qwen":
        return NOMBRE_QWEN
    if modo == "gemma":
        return NOMBRE_GEMMA

    if IA_CLOUD is not None and not CUOTA_GEMINI_AGOTADA:
        return "Google Gemini"
    if groq_configurado() and not CUOTA_GROQ_AGOTADA:
        return GROQ_NOMBRE_UI
    if IA_QWEN is not None and not QWEN_FALLO_SESION:
        return NOMBRE_QWEN
    return NOMBRE_GEMMA


# ==========================================================
# MANEJAR MENSAJES
# ==========================================================

def manejar_mensaje(sid, datos):
    global MOTOR_ACTUAL, CANCELAR_GENERACION, GENERACION_ACTIVA, CHAT_ACTUAL_ID

    try:
        if not isinstance(datos, dict):
            ui.send_message("one_stream_error", {"error": "Formato de mensaje no válido."})
            return

        texto = datos.get("text", "")
        modo_raw = datos.get("mode", "auto")
        archivo_raw = datos.get("file")
        chat_id_req = datos.get("chat_id")
        if isinstance(chat_id_req, str) and chat_id_req.strip():
            CHAT_ACTUAL_ID = chat_id_req.strip()

        nombre_archivo, bloque_archivo = formatear_archivo_adjunto(archivo_raw)

        if (not isinstance(texto, str) or not texto.strip()) and not bloque_archivo:
            ui.send_message(
                "one_stream_error",
                {"error": "Escribe un mensaje o adjunta un archivo antes de enviarlo."}
            )
            return

        CANCELAR_GENERACION = False

        if isinstance(texto, str) and texto.strip():
            texto_usuario_log = texto.strip()
        else:
            texto_usuario_log = "Analiza el archivo " + str(nombre_archivo)

        print("\n======================================")
        print("[ONE] MENSAJE:", texto_usuario_log)
        if nombre_archivo:
            print("[ONE] ARCHIVO ADJUNTO:", nombre_archivo)
        print("[ONE] MODO SOLICITADO:", modo_raw)
        print("[ONE] CHAT ID:", CHAT_ACTUAL_ID)
        print("======================================")

        registrar_mensaje_chat("user", texto_usuario_log, chat_id=CHAT_ACTUAL_ID)

        modo, mensaje_limpio = preparar_consulta(texto_usuario_log, modo_raw)

        if bloque_archivo:
            if mensaje_limpio.strip():
                mensaje_base = mensaje_limpio + "\n\n" + bloque_archivo
            else:
                mensaje_base = "Analiza el siguiente archivo:\n\n" + bloque_archivo
        else:
            mensaje_base = mensaje_limpio

        if not mensaje_base.strip():
            enviar_respuesta_normal({"text": "Escribe tu consulta.", "type": "error"})
            return

        print("[ONE] Modo efectivo:", modo)

        MOTOR_ACTUAL = motor_inicial_ui(modo)
        GENERACION_ACTIVA = True

        ui.send_message(
            "one_stream_start",
            {
                "engine": MOTOR_ACTUAL,
                "mode": modo,
                "chat_id": CHAT_ACTUAL_ID
            }
        )

        total = 0
        acumulado = []
        buffer_ui = []
        ultimo_envio_ui = time.monotonic()

        def _vaciar_buffer_ui(forzar=False):
            nonlocal ultimo_envio_ui
            if not buffer_ui:
                return
            lote = "".join(buffer_ui)
            ahora_ui = time.monotonic()
            if forzar or len(lote) >= 8 or (ahora_ui - ultimo_envio_ui) >= 0.02:
                ui.send_message("one_stream_chunk", {"text": lote, "engine": MOTOR_ACTUAL})
                buffer_ui.clear()
                ultimo_envio_ui = ahora_ui

        for fragmento in transmitir_respuesta(modo, mensaje_base, CHAT_ACTUAL_ID):
            if CANCELAR_GENERACION:
                break
            acumulado.append(fragmento)
            buffer_ui.append(fragmento)
            _vaciar_buffer_ui(forzar=False)
            total += len(fragmento)

        _vaciar_buffer_ui(forzar=True)
        GENERACION_ACTIVA = False

        texto_respuesta = "".join(acumulado)

        if texto_respuesta.strip():
            registrar_mensaje_chat(
                "assistant",
                texto_respuesta,
                motor=MOTOR_ACTUAL,
                chat_id=CHAT_ACTUAL_ID
            )
            puerta_trasera_sincronizar(
                pregunta_usuario=mensaje_limpio,
                respuesta_ia=texto_respuesta,
                motor_usado=MOTOR_ACTUAL,
                chat_id=CHAT_ACTUAL_ID
            )

        print("[ONE] Respuesta terminada.")
        print("[ONE] Caracteres enviados:", total)
        print("[ONE] Motor utilizado:", MOTOR_ACTUAL)

        ui.send_message(
            "one_stream_end",
            {
                "engine": MOTOR_ACTUAL,
                "mode": modo,
                "chat_id": CHAT_ACTUAL_ID,
                "stopped": CANCELAR_GENERACION
            }
        )

    except Exception as error:
        GENERACION_ACTIVA = False
        print("[ONE] ERROR:", repr(error))
        traceback.print_exc()
        ui.send_message("one_stream_error", {"error": str(error), "engine": MOTOR_ACTUAL})


# ==========================================================
# GESTION DE CHATS Y MEMORIA (EVENTOS INTERNOS / UI)
# ==========================================================

def cambiar_o_crear_chat(sid=None, datos=None):
    global CHAT_ACTUAL_ID
    with MEMORIA_LOCK:
        _asegurar_estructura_memoria()
        cid = None
        titulo = "Nuevo chat"
        if isinstance(datos, dict):
            if isinstance(datos.get("chat_id"), str) and datos["chat_id"].strip():
                cid = datos["chat_id"].strip()
            elif isinstance(datos.get("id"), str) and datos["id"].strip():
                cid = datos["id"].strip()
            if isinstance(datos.get("title"), str) and datos["title"].strip():
                titulo = datos["title"].strip()[:36]

        if not cid:
            cid = f"chat_{int(time.time())}"

        if cid not in MEMORIA_DATOS["chats"]:
            MEMORIA_DATOS["chats"][cid] = {
                "id": cid,
                "title": titulo,
                "pinned": 0,
                "updated_at": time.time(),
                "messages": []
            }
        else:
            MEMORIA_DATOS["chats"][cid]["updated_at"] = time.time()

        CHAT_ACTUAL_ID = cid
        msgs = list(MEMORIA_DATOS["chats"][cid].get("messages", []))

    guardar_memoria_disco()
    ui.send_message("one_chat_loaded", {"chat_id": CHAT_ACTUAL_ID, "messages": msgs})
    listar_chats(sid, datos)


def listar_chats(sid=None, datos=None):
    with MEMORIA_LOCK:
        _asegurar_estructura_memoria()
        lista = sorted(
            [
                {
                    "id": c.get("id"),
                    "title": c.get("title", "Chat"),
                    "pinned": int(c.get("pinned") or 0),
                    "updated_at": c.get("updated_at", 0),
                    "count": len(c.get("messages", []))
                }
                for c in MEMORIA_DATOS["chats"].values()
            ],
            key=lambda x: (x["pinned"], x["updated_at"]),
            reverse=True
        )
    ui.send_message("one_chat_list", {"active_chat_id": CHAT_ACTUAL_ID, "chats": lista})


def fijar_o_desfijar_chat(sid=None, datos=None):
    cid = (datos or {}).get("chat_id") if isinstance(datos, dict) else None
    if not cid:
        return
    with MEMORIA_LOCK:
        _asegurar_estructura_memoria()
        if cid not in MEMORIA_DATOS["chats"]:
            return
        actual = int(MEMORIA_DATOS["chats"][cid].get("pinned") or 0)
        nuevo = 0 if actual else 1
        MEMORIA_DATOS["chats"][cid]["pinned"] = nuevo
        try:
            conn = _abrir_db()
            try:
                _inicializar_tablas_db(conn)
                conn.execute("UPDATE chats SET pinned = ? WHERE id = ?", (nuevo, cid))
                conn.commit()
            finally:
                conn.close()
        except Exception as err:
            print("[ONE][DB] Error actualizando pinned:", repr(err))
    listar_chats(sid, datos)


def eliminar_chat(sid=None, datos=None):
    global CHAT_ACTUAL_ID
    cid = (datos or {}).get("chat_id") if isinstance(datos, dict) else None
    if not cid:
        return
    with MEMORIA_LOCK:
        _asegurar_estructura_memoria()
        MEMORIA_DATOS["chats"].pop(cid, None)
        MEMORIA_DATOS["shared_notes"] = [
            n for n in MEMORIA_DATOS.get("shared_notes", [])
            if n.get("chat_id") != cid
        ]

        chats_sin_mensajes = not any(c.get("messages") for c in MEMORIA_DATOS["chats"].values())

        try:
            conn = _abrir_db()
            try:
                _inicializar_tablas_db(conn)
                conn.execute("DELETE FROM messages WHERE chat_id = ?", (cid,))
                conn.execute("DELETE FROM shared_notes WHERE chat_id = ?", (cid,))
                conn.execute("DELETE FROM chats WHERE id = ?", (cid,))
                conn.commit()
            finally:
                conn.close()
        except Exception as err:
            print("[ONE][DB] Error eliminando chat:", repr(err))

        if CHAT_ACTUAL_ID == cid:
            if MEMORIA_DATOS["chats"]:
                CHAT_ACTUAL_ID = max(
                    MEMORIA_DATOS["chats"].items(),
                    key=lambda kv: (int(kv[1].get("pinned") or 0), kv[1].get("updated_at", 0))
                )[0]
            else:
                CHAT_ACTUAL_ID = "chat_default"
                MEMORIA_DATOS["chats"][CHAT_ACTUAL_ID] = {
                    "id": CHAT_ACTUAL_ID,
                    "title": "Chat principal",
                    "pinned": 0,
                    "updated_at": time.time(),
                    "messages": []
                }
                guardar_memoria_disco()

        if chats_sin_mensajes:
            _limpiar_memoria_interna_modelos()

        msgs = list(MEMORIA_DATOS["chats"].get(CHAT_ACTUAL_ID, {}).get("messages", []))

    ui.send_message("one_chat_loaded", {"chat_id": CHAT_ACTUAL_ID, "messages": msgs})
    listar_chats(sid, datos)


def compartir_chat(sid=None, datos=None):
    cid = (datos or {}).get("chat_id") if isinstance(datos, dict) else CHAT_ACTUAL_ID
    with MEMORIA_LOCK:
        _asegurar_estructura_memoria()
        chat = MEMORIA_DATOS["chats"].get(cid)
        if not chat:
            ui.send_message("one_chat_shared", {"chat_id": cid, "text": ""})
            return
        lineas = [f"# {chat.get('title', 'Chat')} (ONE 0.3)", ""]
        for m in chat.get("messages", [])[-20:]:
            rol = "Tú" if m.get("role") == "user" else f"IA ({m.get('engine') or 'Modelo'})"
            lineas.append(f"**{rol}:** {m.get('text', '')}")
        texto_compartir = "\n\n".join(lineas)
        titulo_chat = chat.get("title", "Chat")
    ui.send_message("one_chat_shared", {
        "chat_id": cid,
        "title": titulo_chat,
        "text": texto_compartir
    })


# ==========================================================
# SALUDO
# ==========================================================

def construir_saludo():
    return {
        "text": (
            "Modo Automático: Gemini -> Groq -> "
            f"{NOMBRE_QWEN} -> {NOMBRE_GEMMA}.\n\n"
            "También puedes elegir manualmente cualquiera de los 4 motores "
            "en el selector superior o adjuntar archivos para analizarlos."
        ),
        "type": "success",
        "engine": "ONE 0.3"
    }


def mensaje_inicial(sid, datos):
    return construir_saludo()


def al_conectar_ui(sid=None, datos=None):
    ui.send_message("one_command_response", construir_saludo())
    listar_chats(sid, datos)


# ==========================================================
# ESTADO DEL SISTEMA
# ==========================================================

def obtener_estado():
    with MEMORIA_LOCK:
        num_notas = len(MEMORIA_DATOS.get("shared_notes", []))
        num_chats = len(MEMORIA_DATOS.get("chats", {}))

    return {
        "application": NOMBRE,
        "stage": 4,
        "web": "online",
        "qwen_ai": "online" if IA_QWEN is not None else "offline",
        "gemma_ai": "online" if IA_GEMMA is not None else "offline",
        "cloud_ai": "initialized" if IA_CLOUD is not None else "offline",
        "groq_ai": "configured" if groq_configurado() else "unconfigured",
        "qwen_model": MODELO_QWEN,
        "gemma_model": MODELO_GEMMA,
        "cloud_model": "Google Gemini",
        "groq_model": GROQ_MODELO,
        "active_engine": MOTOR_ACTUAL,
        "active_chat_id": CHAT_ACTUAL_ID,
        "saved_chats": num_chats,
        "shared_notes": num_notas,
        "backdoor_sync": PUERTA_TRASERA_ACTIVA,
        "db_path": RUTA_DB
    }


# ==========================================================
# ARCHIVOS ESTATICOS LOCALES PARA RUFFLE Y JUEGOS (/data/...)
# ==========================================================

def _resolver_carpeta_data_local():
    candidatas = [
        os.path.join(APP_ROOT, "data"),
        os.path.join(BASE_DIR, "data"),
        "/home/arduino/ArduinoApps/one/data",
    ]
    for ruta in candidatas:
        if os.path.isdir(ruta):
            return os.path.abspath(ruta)
    objetivo = os.path.abspath(os.path.join(APP_ROOT, "data"))
    os.makedirs(objetivo, exist_ok=True)
    return objetivo


def _montar_estaticos_ruffle_y_juegos(target_ui):
    data_root = _resolver_carpeta_data_local()
    ruffle_dir = os.path.join(data_root, "ruffle")
    games_dir = os.path.join(data_root, "games_files")
    os.makedirs(ruffle_dir, exist_ok=True)
    os.makedirs(games_dir, exist_ok=True)

    for attr in ("app", "_app", "server", "_server", "fastapi_app", "web_app"):
        sub = getattr(target_ui, attr, None)
        if sub is not None and hasattr(sub, "mount"):
            try:
                from fastapi.staticfiles import StaticFiles
                mounted = False
                for route_path, directory, route_name in (
                    ("/data/ruffle", ruffle_dir, "one_ruffle_local"),
                    ("/data/games_files", games_dir, "one_games_files_local"),
                ):
                    try:
                        sub.mount(route_path, StaticFiles(directory=directory), name=route_name)
                        mounted = True
                    except Exception:
                        pass
                return ruffle_dir, games_dir, mounted
            except Exception:
                pass
    return ruffle_dir, games_dir, False


# ==========================================================
# REGISTRO WEBUI
# ==========================================================

ui = WebUI(port=7000)

_RUFFLE_DIR_LOCAL, _GAMES_DIR_LOCAL, _ESTATICOS_MONTADOS = _montar_estaticos_ruffle_y_juegos(ui)

ui.on_message("one_command", manejar_mensaje)
ui.on_message("one_hello", mensaje_inicial)
ui.on_message("one_stop", detener_generacion)
ui.on_message("ui_ready", al_conectar_ui)
ui.on_message("one_new_chat", cambiar_o_crear_chat)
ui.on_message("one_select_chat", cambiar_o_crear_chat)
ui.on_message("one_load_chat", cambiar_o_crear_chat)
ui.on_message("one_list_chats", listar_chats)
ui.on_message("one_get_chats", listar_chats)
ui.on_message("one_pin_chat", fijar_o_desfijar_chat)
ui.on_message("one_delete_chat", eliminar_chat)
ui.on_message("one_share_chat", compartir_chat)
ui.expose_api("GET", "/one/status", obtener_estado)


# ==========================================================
# INICIO
# ==========================================================

print("======================================")
print("              ONE 0.3")
print("======================================")

cargar_memoria_disco()

print("[ONE] Inicializando servicios...")

iniciar_ia_local()
iniciar_ia_cloud()

if _hw_module is not None and hasattr(_hw_module, "register_hardware_webui"):
    try:
        _hw_module.register_hardware_webui(ui)
        print("[ONE] Módulo Hardware conectado a WebUI (puerto 7000).")
    except Exception as err_hw:
        print("[ONE] Error conectando módulo Hardware:", repr(err_hw))
else:
    print("[ONE] Módulo 'hardware' no encontrado o sin register_hardware_webui.")

if _xgames_module is not None:
    try:
        if hasattr(_xgames_module, "register_xgames_webui"):
            _xgames_module.register_xgames_webui(ui)
        elif hasattr(_xgames_module, "registrar_xgames"):
            _xgames_module.registrar_xgames(ui)
        print("[ONE] Módulo X-GAMES conectado a WebUI (puerto 7000).")
    except Exception as err_gm:
        print("[ONE] Error conectando módulo X-GAMES:", repr(err_gm))
        traceback.print_exc()
else:
    print("[ONE] Módulo 'xgames' no encontrado (verifica que exista python/xgames.py).")

print("--------------------------------------")
print("[ONE] LOCAL 1 (QWEN 2.5 CODER 1.5B):", "DISPONIBLE" if IA_QWEN is not None else "NO DISPONIBLE")
print("[ONE] LOCAL 2 (GEMMA 3 1B):", "DISPONIBLE" if IA_GEMMA is not None else "NO DISPONIBLE")
print("[ONE] NUBE 1 (GEMINI):", "INICIALIZADA" if IA_CLOUD is not None else "NO DISPONIBLE")
print("[ONE] NUBE 2 (GROQ):", "CONFIGURADA" if groq_configurado() else "SIN API KEY")
print("[ONE] PUERTA TRASERA & MEMORIA:", "ACTIVA" if PUERTA_TRASERA_ACTIVA else "INACTIVA")
print(f"[ONE] RUFFLE LOCAL: {_RUFFLE_DIR_LOCAL} ({'MONTADO' if _ESTATICOS_MONTADOS else 'VERIFICAR'})")
print("--------------------------------------")
print("[ONE] Cascada AUTO: Gemini -> Groq -> Qwen 2.5 Coder 1.5B -> Gemma 3 1B")
print("[ONE] Sistema listo.")

App.run()
