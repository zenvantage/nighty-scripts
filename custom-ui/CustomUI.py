# Custom UI - by rzxu
@nightyScript(
    name="Custom UI",
    author="rzxu",
    description="Change how all of Nighty looks: colors, background, font, "
                "text size and corners.",
    usage="Open the Custom UI tab."
)
def CustomUI():
    import base64
    import json
    import os
    import re
    import threading
    import time
    from pathlib import Path

    # NightyKit 1 by rzxu. Paste inside your main function, above your tab code.
    import asyncio as nk_asyncio
    import html as nk_html
    import inspect as nk_inspect
    import json as nk_json

    NK_V = 3
    NK = getattr(UI, "_nk", None)
    if not isinstance(NK, dict) or not isinstance(NK.get("views"), dict):
        NK = {"views": {}, "on": {}, "sid": [None]}
        UI._nk = NK

    NK_JS = r'''(function(){
var V=3,MARK='⁣nk:';
if(window.NK&&window.NK.v>=V)return;
var old=window.NK,NK={v:V,specs:(old&&old.specs)||{},hosts:new Map(),pops:{}};
if(old){try{old.obs&&old.obs.disconnect();old.hosts&&old.hosts.forEach(function(h,p){h.remove();p.removeAttribute('data-nk-p')})}catch(e){}}
window.NK=NK;
var st=document.getElementById('nk-style')||document.createElement('style');st.id='nk-style';
st.textContent='[data-nk-p]{display:none!important}[data-nk-host]{display:block;width:100%;min-width:0;flex:1 1 100%;align-self:stretch}'+
'[data-nk-bare]{background:transparent!important;border-color:transparent!important;box-shadow:none!important;outline:none!important;backdrop-filter:none!important;-webkit-backdrop-filter:none!important;padding:0!important}'+
'[data-nk-bare]::before,[data-nk-bare]::after{display:none!important}';
(document.head||document.documentElement).appendChild(st);
function val(t){if(!t)return null;if(t.type==='checkbox'||t.type==='radio')return !!t.checked;if('value' in t&&t.tagName!=='BUTTON'&&t.tagName!=='LI')return t.value;var d=t.getAttribute('data-nk-value');return d==null?null:d}
NK.call=function(k,n,v){
 try{return Promise.resolve(window.pywebview.api.customCallback('_nk_cb',String(k),String(n),JSON.stringify(v===undefined?null:v))).then(function(r){if(typeof r==='string'){try{return JSON.parse(r)}catch(e){}}return r==null?null:r})}
 catch(e){console.error('NightyKit call failed',e);return Promise.resolve(null)}
};
function unit(k,root,host){
 var u={key:k,root:root,host:host,on:[],clean:[]};
 u.api={key:k,root:root,host:host,call:function(n,v){return NK.call(k,n,v)},on:function(f){u.on.push(f)},cleanup:function(f){u.clean.push(f)},close:function(){NK.close(k)},
  $:function(s){return root.querySelector(s)},$$:function(s){return Array.prototype.slice.call(root.querySelectorAll(s))}};
 return u;
}
function wire(u){
 var r=u.root;
 r.addEventListener('click',function(e){var t=e.target&&e.target.closest?e.target.closest('[data-nk-click]'):null;if(t&&r.contains(t))NK.call(u.key,t.getAttribute('data-nk-click'),val(t))});
 r.addEventListener('change',function(e){var t=e.target,n=t&&t.getAttribute&&t.getAttribute('data-nk-change');if(n)NK.call(u.key,n,val(t))});
 r.addEventListener('input',function(e){var t=e.target,n=t&&t.getAttribute&&t.getAttribute('data-nk-input');if(n)NK.call(u.key,n,val(t))});
}
function clean(u){if(!u)return;var c=u.clean.splice(0);for(var i=0;i<c.length;i++)try{c[i]()}catch(e){console.error(e)}u.on.length=0}
function run(u,js){if(!js)return;try{new Function('nk',js)(u.api)}catch(e){console.error('NightyKit script error ('+u.key+')',e)}}
function scroller(h){for(var e=h.parentElement;e&&e!==document.body;e=e.parentElement){var mh=getComputedStyle(e).maxHeight;if(mh&&mh!=='none'&&parseFloat(mh)>0)return e}return null}
function fit(h){
 var s=NK.specs[h.__nk]||{},el=s.mode==='frame'?h.__nkFrame:h;if(!el)return;
 if(s.height){el.style.height=typeof s.height==='number'?s.height+'px':s.height;return}
 if(!s.fill||!h.isConnected)return;
 var v=scroller(h),m=h.closest('main'),b;
 if(v)b=v.getBoundingClientRect().top+parseFloat(getComputedStyle(v).maxHeight)-(parseFloat(getComputedStyle(v).paddingBottom)||0);
 else b=m?m.getBoundingClientRect().bottom-(parseFloat(getComputedStyle(m).paddingBottom)||0):innerHeight;
 b=Math.min(innerHeight,b);
 el.style.height=Math.max(s.min||240,Math.floor(b-h.getBoundingClientRect().top-(s.gap==null?16:s.gap)))+'px';
}
NK.fit=function(){NK.hosts.forEach(function(h){fit(h)})};
var PRE='<script>(function(){var P=parent,H=[],nk=window.nk={busy:null,onpending:null,'+
 'call:function(n,v){try{return P.NK.callFrom(window,n,v)}catch(e){return Promise.resolve(null)}},'+
 'on:function(f){H.push(f)},swap:function(){try{P.NK.swapFrom(window)}catch(e){}}};'+
 'addEventListener("message",function(e){if(e.source!==P)return;var d=e.data;if(d&&d.__nk==="pending"){nk.onpending&&nk.onpending();return}'+
 'for(var i=0;i<H.length;i++)try{H[i](d)}catch(x){console.error(x)}})})()<\/script>';
function pre(html){
 html=String(html||'');
 var m=/<head[^>]*>/i.exec(html);if(m)return html.slice(0,m.index+m[0].length)+PRE+html.slice(m.index+m[0].length);
 m=/<!doctype[^>]*>/i.exec(html);if(m)return html.slice(0,m.index+m[0].length)+PRE+html.slice(m.index+m[0].length);
 return PRE+html;
}
function frameOf(w){var f=null;NK.hosts.forEach(function(h){if(h.__nkFrame&&h.__nkFrame.contentWindow===w)f=h});return f}
NK.callFrom=function(w,n,v){var h=frameOf(w);return h?NK.call(h.__nk,n,v):Promise.resolve(null)};
NK.swapFrom=function(w){var h=frameOf(w);if(h&&h.__nkPending){var s=h.__nkPending;h.__nkPending=null;h.__nkSig=JSON.stringify(s);h.__nkFrame.srcdoc=pre(s.html)}};
function busy(f){try{var w=f.contentWindow;return !!(w&&w.nk&&typeof w.nk.busy==='function'&&w.nk.busy())}catch(e){return false}}
function render(h,s,soft,force){
 var sig=JSON.stringify(s);if(h.__nkSig===sig&&!force)return;h.__nkSig=sig;
 if(s.mode==='frame'){
  var f=h.__nkFrame;
  if(!f){
   f=document.createElement('iframe');f.title=s.title||'';if(s.cls)f.className=s.cls;f.setAttribute('allow','clipboard-write; autoplay');
   f.style.cssText='display:block;width:100%;height:100%;border:0;outline:0;background:transparent;color-scheme:light;overflow:hidden'+(s.style?';'+s.style:'');
   h.__nkFrame=f;f.addEventListener('load',function(){fit(h)});h.appendChild(f);
  }else if(soft&&busy(f)){h.__nkSig=null;h.__nkPending=s;try{f.contentWindow.postMessage({__nk:'pending'},'*')}catch(e){}return}
  h.__nkPending=null;f.srcdoc=pre(s.html);fit(h);return;
 }
 clean(h.__nkU);
 var root=s.mode==='plain'?h:(h.shadowRoot||h.attachShadow({mode:'open'}));
 if(!h.__nkU||h.__nkU.root!==root){h.__nkU=unit(h.__nk,root,h);wire(h.__nkU)}
 root.innerHTML=(s.mode==='plain'?'':'<style>:host{display:block}</style>')+(s.css?'<style>'+s.css+'</style>':'')+(s.html||'');
 run(h.__nkU,s.js);fit(h);
}
function keyOf(p){var t=p.textContent;return t&&t.charCodeAt(0)===0x2063&&t.lastIndexOf(MARK,0)===0?t.slice(MARK.length).trim():null}
function drop(p){
 var h=NK.hosts.get(p);if(!h)return;NK.hosts.delete(p);clean(h.__nkU);h.remove();
 if(p.isConnected)p.removeAttribute('data-nk-p');
 var c=h.__nkCard;if(c){var still=false;NK.hosts.forEach(function(x){if(x.__nkCard===c)still=true});if(!still)c.removeAttribute('data-nk-bare')}
}
function mount(p,k){
 var s=NK.specs[k];if(!s||!p.parentNode)return;
 p.setAttribute('data-nk-p','');
 var h=document.createElement('div');h.setAttribute('data-nk-host',k);h.__nk=k;
 p.parentNode.insertBefore(h,p.nextSibling);NK.hosts.set(p,h);
 if(s.bare){var c=p.closest('.card');if(c){c.setAttribute('data-nk-bare','');h.__nkCard=c}}
 render(h,s,false);
 [60,250,700,1500].forEach(function(t){setTimeout(function(){fit(h)},t)});
}
function check(p){
 var k=keyOf(p),h=NK.hosts.get(p);
 if(k===null){if(h)drop(p);return}
 if(h&&h.__nk===k&&h.parentNode===p.parentNode)return;
 if(h)drop(p);
 mount(p,k);
}
function scan(n){if(n.nodeType!==1)return;if(n.tagName==='P'){check(n);return}if(!n.firstElementChild)return;var ps=n.getElementsByTagName('p');for(var i=0;i<ps.length;i++)check(ps[i])}
NK.scan=function(){scan(document.body)};
NK.put=function(k,s,soft){
 NK.specs[k]=s;var hit=false;
 NK.hosts.forEach(function(h){if(h.__nk===k){hit=true;render(h,s,!!soft)}});
 if(!hit)NK.scan();
};
NK.load=function(all){for(var k in all)NK.specs[k]=all[k];NK.hosts.forEach(function(h){var s=NK.specs[h.__nk];if(s)render(h,s,true)});NK.scan()};
NK.send=function(k,d){
 NK.hosts.forEach(function(h){if(h.__nk!==k)return;if(h.__nkFrame){try{h.__nkFrame.contentWindow.postMessage(d,'*')}catch(e){}}else if(h.__nkU)h.__nkU.on.forEach(function(f){try{f(d)}catch(e){console.error(e)}})});
 var o=NK.pops[k];if(o&&o.__nkU)o.__nkU.on.forEach(function(f){try{f(d)}catch(e){console.error(e)}});
};
NK.popup=function(k,s){
 NK.close(k,true);
 var o=document.createElement('div');o.setAttribute('data-nk-pop',k);
 o.style.cssText='position:fixed;inset:0;z-index:2147483000;display:grid;place-items:center;background:'+(s.dim===false?'transparent':'rgba(0,0,0,.45)')+';opacity:0;transition:opacity .16s ease';
 var box=document.createElement('div');o.appendChild(box);
 var root=box.attachShadow({mode:'open'});
 root.innerHTML='<style>:host{display:block;transform:translateY(6px) scale(.98);transition:transform .2s cubic-bezier(.2,.8,.2,1)}:host(.on){transform:none}</style>'+(s.css?'<style>'+s.css+'</style>':'')+(s.html||'');
 document.body.appendChild(o);o.__nkU=unit(k,root,box);o.__nkOut=s.outside!==false;wire(o.__nkU);NK.pops[k]=o;
 run(o.__nkU,s.js);
 requestAnimationFrame(function(){o.style.opacity='1';box.classList.add('on')});
 var down=false;
 o.addEventListener('mousedown',function(e){down=e.target===o});
 o.addEventListener('mouseup',function(e){if(down&&e.target===o&&o.__nkOut)NK.close(k);down=false});
};
NK.close=function(k,now){
 var o=NK.pops[k];if(!o)return;delete NK.pops[k];clean(o.__nkU);
 if(now){o.remove();return}
 o.style.opacity='0';o.style.pointerEvents='none';setTimeout(function(){o.remove()},170);
};
addEventListener('keydown',function(e){if(e.key!=='Escape')return;var ks=Object.keys(NK.pops);for(var i=ks.length-1;i>=0;i--){if(NK.pops[ks[i]].__nkOut){NK.close(ks[i]);break}}});
addEventListener('resize',function(){NK.fit()});
NK.obs=new MutationObserver(function(ms){
 var gone=false;
 for(var i=0;i<ms.length;i++){
  var m=ms[i];
  if(m.type==='characterData'){var p=m.target.parentNode;if(p&&p.tagName==='P')check(p);continue}
  if(m.target.tagName==='P')check(m.target);
  var a=m.addedNodes;for(var j=0;j<a.length;j++)scan(a[j]);
  if(m.removedNodes.length)gone=true;
 }
 if(gone)NK.hosts.forEach(function(h,p){if(!p.isConnected||!h.isConnected)drop(p)});
});
NK.obs.observe(document.body||document.documentElement,{childList:true,subtree:true,characterData:true});
NK.scan();
})();'''

    NK_SENT = [False]

    def nk_esc(v):
        return nk_html.escape("" if v is None else str(v), quote=True)

    def nk_js(code):
        try:
            evaluate_js(code)
            return True
        except Exception:
            return False

    def nk_log(msg):
        try:
            print(msg, type_="ERROR")
        except TypeError:
            print(msg)

    def nk_route(key, name, value=None):
        fn = (UI._nk["on"].get(str(key)) or {}).get(str(name))
        if fn is None:
            return None
        try:
            v = nk_json.loads(value) if isinstance(value, str) else value
        except Exception:
            v = value
        try:
            try:
                ps = list(nk_inspect.signature(fn).parameters.values())
                takes = any(p.kind in (p.POSITIONAL_ONLY, p.POSITIONAL_OR_KEYWORD, p.VAR_POSITIONAL) for p in ps)
            except (TypeError, ValueError):
                takes = True
            out = fn(v) if takes else fn()
            if nk_inspect.isawaitable(out):
                loop = getattr(bot, "loop", None)
                try:
                    here = nk_asyncio.get_running_loop()
                except RuntimeError:
                    here = None
                if loop is not None and here is loop:
                    loop.create_task(out)
                elif loop is not None:
                    nk_asyncio.run_coroutine_threadsafe(out, loop)
                return None
            return None if out is None else nk_json.dumps(out)
        except Exception as e:
            nk_log(f"NightyKit: {key}.{name} failed: {e}")
            return None

    nk_route.__name__ = "_nk_cb"
    nk_route.__qualname__ = "_nk_cb"

    def nk_boot():
        try:
            callback_store.register(nk_route)
        except Exception:
            pass
        NK_SENT[0] = nk_js(NK_JS + ";window.NK&&NK.load(%s)" % nk_json.dumps(UI._nk["views"]))

    def nk_push(key, soft=False):
        if not NK_SENT[0]:
            nk_boot()
            return
        nk_js("window.NK&&NK.put(%s,%s,%s)" % (nk_json.dumps(key), nk_json.dumps(UI._nk["views"][key]), "true" if soft else "false"))

    def nk_view(parent, key, html="", css="", js="", mode="shadow", on=None, bare=False, fill=False, height=None, **extra):
        key = str(key)
        spec = {"mode": mode, "html": html, "css": css, "js": js, "bare": bool(bare), "fill": bool(fill), "height": height}
        spec.update(extra)
        UI._nk["views"][key] = spec
        UI._nk["on"][key] = dict(on or {})
        el = parent.create_ui_element(UI.Text, content="⁣nk:" + key)
        nk_push(key)
        return el

    def nk_set(key, soft=False, on=None, **changes):
        key = str(key)
        if key not in UI._nk["views"]:
            return
        UI._nk["views"][key].update(changes)
        if on is not None:
            UI._nk["on"][key] = dict(on)
        nk_push(key, soft)

    def nk_send(key, data):
        nk_js("window.NK&&NK.send(%s,%s)" % (nk_json.dumps(str(key)), nk_json.dumps(data)))

    def nk_popup(key, html, css="", js="", on=None, outside=True, dim=True):
        key = str(key)
        UI._nk["on"][key] = dict(on or {})
        if not NK_SENT[0]:
            nk_boot()
        nk_js("window.NK&&NK.popup(%s,%s)" % (nk_json.dumps(key), nk_json.dumps({"html": html, "css": css, "js": js, "outside": bool(outside), "dim": bool(dim)})))

    def nk_close(key):
        nk_js("window.NK&&NK.close(%s)" % nk_json.dumps(str(key)))

    def nk_listen():
        if not getattr(socketio, "_is_multi_listener_patched", False):
            plain_on = socketio.on
            socketio._event_registry = {}
            socketio._is_multi_listener_patched = True

            def nk_patched_on(message, namespace=None):
                def deco(func):
                    k = (message, namespace)
                    if k not in socketio._event_registry:
                        socketio._event_registry[k] = []

                        def nk_dispatch(*args, **kwargs):
                            for h in list(socketio._event_registry[k]):
                                try:
                                    ps = nk_inspect.signature(h).parameters.values()
                                    va = any(p.kind == p.VAR_POSITIONAL for p in ps)
                                    vk = any(p.kind == p.VAR_KEYWORD for p in ps)
                                    n = sum(1 for p in ps if p.kind in (p.POSITIONAL_ONLY, p.POSITIONAL_OR_KEYWORD))
                                    names = {p.name for p in ps}
                                    h(*(args if va else args[:n]), **(kwargs if vk else {a: b for a, b in kwargs.items() if a in names}))
                                except Exception as e:
                                    print(f"SIO Registry: Error running listener for '{message}': {e}")
                        if namespace:
                            plain_on(message, namespace=namespace)(nk_dispatch)
                        else:
                            plain_on(message)(nk_dispatch)
                    if getattr(func, "_is_cui_con", False):
                        socketio._event_registry[k] = [h for h in socketio._event_registry[k] if not getattr(h, "_is_cui_con", False)]
                    if func not in socketio._event_registry[k]:
                        socketio._event_registry[k].append(func)
                    return func
                return deco
            socketio.on = nk_patched_on

        def nk_con(*_):
            try:
                sid = request.sid
            except Exception:
                sid = None
            if sid is None or sid != UI._nk["sid"][0]:
                UI._nk["sid"][0] = sid
                nk_boot()
        nk_con._nk_con = True
        reg = getattr(socketio, "_event_registry", None)
        if isinstance(reg, dict):
            for k in list(reg):
                if k[0] == "connect":
                    reg[k] = [h for h in reg[k] if not getattr(h, "_nk_con", False)]
        socketio.on("connect")(nk_con)

    try:
        nk_listen()
    except Exception as e:
        nk_log(f"NightyKit: reconnect hook failed: {e}")
    nk_boot()
    FILE = Path(getScriptsPath()) / "json" / "CustomUI.json"
    OLD = FILE.with_name("ThemeStudio.json")
    if not FILE.exists() and OLD.exists():
        FILE.write_bytes(OLD.read_bytes())
    COLORS = [
        ("accent", "Accent"), ("text", "Text"), ("muted", "Muted text"), ("surface", "Cards"),
        ("border", "Borders"), ("chrome", "Nav bars"), ("icon", "Icons"), ("danger", "Danger"),
        ("scrollbar", "Scrollbar"),
    ]
    TEXTS = [("bg", "Image", "url", "Image or media URL"), ("font", "Font", "font", "Default")]

    SLIDERS = [
        ("dim", "Dim image", 0, 100, 5, "%", 0), ("carddim", "Dim cards", 0, 100, 5, "%", 0),
        ("size", "Text size", 80, 130, 5, "%", 100), ("radius", "Corners", 0, 200, 10, "%", 100),
    ]
    SWITCHES = [
        ("pattern", "Pattern"), ("cardfill", "Card fill"), ("blur", "Glass blur"), ("borders", "Borders"),
        ("shadows", "Shadows"), ("motion", "Animations"),
    ]
    FLAGS = {"fill": False, "tilt": False, "tiltx": True, "tilty": True, "tiltz": False}
    FRAME = {"zoom": (30, 300, 100), "ox": (-150, 150, 0), "oy": (-150, 150, 0), "fillblur": (0, 60, 20), "tiltpower": (1, 20, 6)}
    RANGES = {s[0]: s for s in SLIDERS}
    TIPS = {
        "accent": "Buttons, switches, links and selected items", "text": "Main text", "muted": "Labels, hints and secondary text",
        "surface": "Cards, panels, inputs and menus", "border": "Card borders and dividers", "chrome": "Header bar and sidebar",
        "icon": "Sidebar icons and your profile ring", "danger": "Delete and stop buttons", "scrollbar": "Scrollbar handle",
        "bg": "Background image, GIF or video link", "font": "Any installed font or Google Fonts name",
    }
    COLOR_KEYS = [c[0] for c in COLORS]
    ON_KEYS = [s[0] for s in SWITCHES] + ["scrolls", "tips"]
    SETTINGS = COLOR_KEYS + [t[0] for t in TEXTS] + list(RANGES) + ON_KEYS + list(FRAME) + list(FLAGS)
    HEX = re.compile(r"#[0-9a-fA-F]{6}")
    FONT = re.compile(r"[A-Za-z0-9 _-]{1,40}")
    URL = re.compile(r"(https?://|data:image/)[^\s\"'<>\\]{1,4000}")
    NONE = "__none__"

    def valid(key, value):
        if key in COLOR_KEYS:
            return value.lower() if HEX.fullmatch(value) else None
        if key == "font":
            return value if FONT.fullmatch(value) else None
        return value if URL.fullmatch(value) else None

    def num(value, low, high, default):
        return min(high, max(low, int(value))) if isinstance(value, (int, float)) and not isinstance(value, bool) else default

    def clean(data):
        out = {}
        for key in COLOR_KEYS + [t[0] for t in TEXTS]:
            value = data.get(key)
            out[key] = valid(key, value.strip()) if isinstance(value, str) and value.strip() else None
        for key, _, low, high, _, _, default in SLIDERS:
            out[key] = num(data.get(key), low, high, default)
        for key, (low, high, default) in FRAME.items():
            out[key] = num(data.get(key), low, high, default)
        for key in ON_KEYS:
            out[key] = data.get(key) is not False
        for key, default in FLAGS.items():
            out[key] = data[key] if isinstance(data.get(key), bool) else default
        return out

    def parse(value):
        try:
            data = json.loads(value or "{}")
        except ValueError:
            return {}
        return data if isinstance(data, dict) else {}

    def read(tries=15):
        for _ in range(tries):
            try:
                data = json.loads(FILE.read_text(encoding="utf-8"))
            except FileNotFoundError:
                return {}
            except ValueError:
                try:
                    os.replace(str(FILE), str(FILE.with_name("CustomUI.broken.json")))
                except OSError:
                    pass
                return {}
            except OSError:
                time.sleep(0.2)
                continue
            return data if isinstance(data, dict) else {}
        return None

    save_lock = threading.Lock()
    blocked = [False]

    def save():
        if blocked[0]:
            return False
        with save_lock:
            text = json.dumps(cfg, indent=2)
            for attempt in range(15):
                temp = FILE.with_name("%s.%d.tmp" % (FILE.name, attempt))
                try:
                    FILE.parent.mkdir(parents=True, exist_ok=True)
                    temp.write_text(text, encoding="utf-8")
                    os.replace(str(temp), str(FILE))
                    return True
                except OSError:
                    try:
                        temp.unlink()
                    except OSError:
                        pass
                    time.sleep(0.2)
            return False

    def from_raw(raw):
        out = clean(raw)
        stored = raw.get("profiles")
        out["profiles"] = {str(n)[:40]: clean(p) for n, p in stored.items() if isinstance(p, dict)} if isinstance(stored, dict) else {}
        active = raw.get("active_profile")
        out["active_profile"] = active if isinstance(active, str) and active in out["profiles"] else None
        return out

    raw = read()
    if raw is None:
        blocked[0] = True
        raw = {"pyro_seen": []}
    cfg = from_raw(raw)

    PYRO_KEYS = ("interactive_color", "card_bg_color", "border_enabled", "icon_color", "accent_color")

    def card_tint(color):
        if not color or not HEX.fullmatch(color):
            return None
        mix = [round(int(color[i:i + 2], 16) * .4 + base * .6) for i, base in zip((1, 3, 5), (49, 65, 88))]
        return "#%02x%02x%02x" % tuple(mix)

    def from_pyro(p):
        def pick(*keys):
            for k in keys:
                if isinstance(p.get(k), str) and p[k].strip():
                    return p[k].strip()
        icon = pick("icon_color", "nav_icon_color", "accent_color")
        out = {"bg": pick("background"), "accent": pick("interactive_color", "button_color", "accent_color"),
               "icon": icon, "text": pick("text_color"), "border": pick("border_color"),
               "surface": card_tint(pick("card_bg_color", "modal_bg_color")),
               "scrollbar": icon if p.get("scrollbar_enabled") is not False else None}
        for key, ours in (("pattern", "pattern"), ("border_enabled", "borders"), ("card_bg_enabled", "cardfill"), ("scrollbar_enabled", "scrolls")):
            if isinstance(p.get(key), bool):
                out[ours] = p[key]
        return clean(out)

    def find_pyro():
        settings, profiles, picked = None, [], None
        folder = Path(getScriptsPath())
        paths = []
        for sub in ("CustomUITheme", "json", "scriptData"):
            if (folder / sub).is_dir():
                paths += sorted((folder / sub).rglob("*.json"))
        for path in paths:
            if path.name in ("CustomUI.json", "ThemeStudio.json") or path.stat().st_size > 1024 * 1024:
                continue
            try:
                data = json.loads(path.read_text(encoding="utf-8", errors="ignore"))
            except (ValueError, OSError):
                continue
            if not isinstance(data, dict):
                continue
            nested = data.get("profiles")
            if isinstance(nested, dict):
                for n, p in nested.items():
                    if isinstance(p, dict) and any(k in p for k in PYRO_KEYS):
                        profiles.append((path.name + ":" + str(n), str(n)[:40], from_pyro(p)))
            pyro = any(k in data for k in PYRO_KEYS)
            name = data.get("name") if pyro and isinstance(data.get("name"), str) and data["name"].strip() else None
            if pyro and not name and "CustomUITheme" in path.parts and path.name != "config.json":
                name = path.stem
            if name:
                profiles.append((path.name + ":" + name, name.strip()[:40], from_pyro(data)))
                continue
            if pyro:
                settings = from_pyro(data)
            if isinstance(data.get("active_profile"), str):
                picked = data["active_profile"][:40]
        return settings, profiles, picked

    CORE = ("bg", "accent", "icon", "text", "border", "surface")

    def same(a, b):
        both = [k for k in CORE if a.get(k) and b.get(k)]
        return bool(both) and all(a[k].lower() == b[k].lower() for k in both)

    tidied = False
    for name in list(cfg["profiles"]):
        base = name[:-len(" (Pyro)")] if name.endswith(" (Pyro)") else None
        if base in cfg["profiles"] and same(cfg["profiles"][base], cfg["profiles"][name]):
            del cfg["profiles"][name]
            if cfg["active_profile"] == name:
                cfg["active_profile"] = base
            tidied = True

    imported, brought = [], False
    seen = raw.get("pyro_seen") if isinstance(raw.get("pyro_seen"), list) else []
    try:
        settings, found, picked = (None, [], None) if blocked[0] else find_pyro()
    except OSError:
        settings, found, picked = None, [], None
    fresh = not raw
    if fresh and settings:
        cfg.update(settings)
        brought = True
    for ident, name, profile in found:
        if ident in seen:
            continue
        seen.append(ident)
        if not fresh and any(n in cfg["profiles"] and same(profile, cfg["profiles"][n]) for n in (name, name + " (Pyro)")):
            continue
        if name in cfg["profiles"] and not fresh:
            name += " (Pyro)"
        if name not in cfg["profiles"] or fresh:
            cfg["profiles"][name] = profile
            if name not in imported:
                imported.append(name)
    if fresh and picked in cfg["profiles"]:
        cfg["active_profile"] = picked
    cfg["pyro_seen"] = seen
    if brought or imported or tidied or seen != raw.get("pyro_seen"):
        save()

    ENGINE = r"""(function () {
    if (window.TStudio && window.TStudio.ver === '6f3d373d1c') return;
    var T = window.TStudio = window.TStudio || {};
    T.ver = '6f3d373d1c';
    var TOK = /color-mix\((?:[^()]|\((?:[^()]|\([^()]*\))*\))*\)|(?:hsla?|rgba?|oklch|oklab|lab|lch)\((?:[^()]|\([^()]*\))*\)|var\(--color-[\w-]+\)|#[0-9a-fA-F]{3,8}\b/g;
    var PROP = /^(color|caret-color|outline-color|background-color|background-image|border-(top|right|bottom|left|block|inline)(-start|-end)?-color|box-shadow|--tw-(gradient-(from|via|to)|shadow-color|ring-color))$/;
    var SHORT = {
        'background': /^background-/, 'outline': /^outline-/,
        'border': /^border-(top|right|bottom|left)-/, 'border-color': /^border-(top|right|bottom|left)-color$/,
        'border-top': /^border-top-/, 'border-right': /^border-right-/, 'border-bottom': /^border-bottom-/, 'border-left': /^border-left-/,
        'border-inline': /^border-inline-/, 'border-block': /^border-block-/,
        'border-inline-color': /^border-inline-(start|end)-color$/, 'border-block-color': /^border-block-(start|end)-color$/
    };
    var SKIP = { 'ts-theme': 1, 'ts-bg': 1, 'ts-extra': 1, 'ts-layer': 1, 'custom-bg-override': 1 };
    var KEEP = /ts-swatch|::?(before|after)/;
    var entries = [], mainKey = null, pending = 0, RATIO = {}, DEFAULT_BG = null, lastSig = null, tiltAt = [0, 0];
    var TEXT = { xs: .75, sm: .875, base: 1, lg: 1.125, xl: 1.25, '2xl': 1.5, '3xl': 1.875, '4xl': 2.25 };
    var HERO = { tiny: [.75, 1], small: [.875, 1.25], medium: [1, 1.5], large: [1.125, 1.75] };
    var RAD = { xs: .125, sm: .25, md: .375, lg: .5, xl: .75, '2xl': 1, '3xl': 1.5 };
    var HRAD = { small: 8, medium: 12, large: 14 };
    var VIDEO = /\.(mp4|webm|mov|m4v|ogv)([?#]|$)/i;
    var LOCAL = ['metropolis', 'gg sans', 'segoe ui', 'arial', 'verdana', 'tahoma', 'trebuchet ms', 'calibri', 'georgia', 'consolas', 'comic sans ms', 'impact'];
    var canvas = document.createElement('canvas');
    canvas.width = canvas.height = 1;
    var ctx = canvas.getContext('2d', { willReadFrequently: true });
    var probe, cache, REF;

    function rgba(tok) {
        if (cache.has(tok)) return cache.get(tok);
        var out = null;
        probe.style.color = '';
        probe.style.color = tok;
        if (probe.style.color) {
            ctx.clearRect(0, 0, 1, 1);
            ctx.fillStyle = '#010203';
            ctx.fillStyle = getComputedStyle(probe).color;
            ctx.fillRect(0, 0, 1, 1);
            var p = ctx.getImageData(0, 0, 1, 1).data;
            out = [p[0], p[1], p[2], p[3] / 255];
            if (p[0] === 1 && p[1] === 2 && p[2] === 3 && p[3] === 255) out = null;
        }
        cache.set(tok, out);
        return out;
    }

    function lin(v) { v /= 255; return v <= .04045 ? v / 12.92 : Math.pow((v + .055) / 1.055, 2.4); }

    function lightness(c) {
        var r = lin(c[0]), g = lin(c[1]), b = lin(c[2]);
        var l = Math.cbrt(.4122214708 * r + .5363325363 * g + .0514459929 * b);
        var m = Math.cbrt(.2119034982 * r + .6806995451 * g + .1073969566 * b);
        var s = Math.cbrt(.0883024619 * r + .2817188376 * g + .6299787005 * b);
        return .2104542553 * l + .793617785 * m - .0040720468 * s;
    }

    function hsl(c) {
        var r = c[0] / 255, g = c[1] / 255, b = c[2] / 255;
        var mx = Math.max(r, g, b), mn = Math.min(r, g, b), l = (mx + mn) / 2, d = mx - mn, h = 0, s = 0;
        if (d) {
            s = d / (1 - Math.abs(2 * l - 1));
            h = mx === r ? ((g - b) / d) % 6 : mx === g ? (b - r) / d + 2 : (r - g) / d + 4;
            h = (h * 60 + 360) % 360;
        }
        return [h, s, l];
    }

    function kind(prop, c) {
        if (!c || c[3] < .02) return null;
        var x = hsl(c), h = x[0], s = x[1], l = x[2];
        var bg = /^(background|--tw-gradient)/.test(prop), edge = /^(border|outline)/.test(prop) && !/width|style/.test(prop);
        if (s >= .45 && l >= .25 && l <= .85) {
            if (h >= 185 && h <= 225) return 'accent';
            if ((h >= 345 || h <= 15) && (bg || edge || prop === 'color')) return 'danger';
            return null;
        }
        if (/shadow|ring/.test(prop)) return null;
        if (prop === 'color' || prop === 'caret-color') return l >= .7 ? 'text' : l >= .4 ? 'muted' : null;
        if (edge) return 'border';
        if (bg) return (l > .95 || l < .03) && c[3] > .9 ? null : 'surface';
        return null;
    }

    function wrapper(r) {
        if (window.CSSMediaRule && r instanceof CSSMediaRule) return '@media ' + r.media.mediaText;
        if (window.CSSSupportsRule && r instanceof CSSSupportsRule) return '@supports ' + r.conditionText;
        if (window.CSSContainerRule && r instanceof CSSContainerRule) return r.cssText.slice(0, r.cssText.indexOf('{'));
        return null;
    }

    function family(p) {
        return /^(color|caret)/.test(p) ? 'fg' : /^(background|--tw-gradient)/.test(p) ? 'bg' : /^(border|outline)/.test(p) ? 'edge' : 'fx';
    }

    function tokens(p, v) {
        var parts = [], last = 0, m;
        TOK.lastIndex = 0;
        while ((m = TOK.exec(v))) {
            var c = rgba(m[0]), k = kind(p, c);
            if (!k) continue;
            parts.push(v.slice(last, m.index), { k: k, t: m[0], d: +(lightness(c) - REF[k]).toFixed(3), a: +c[3].toFixed(3) });
            last = TOK.lastIndex;
        }
        parts.push(v.slice(last));
        return parts;
    }

    function longhand(sh, v, parts) {
        var hits = parts.filter(function (x) { return typeof x !== 'string'; });
        var word = (v.match(/\b(transparent|currentcolor)\b/i) || [])[0];
        if (sh === 'background') {
            if (!hits.length) return v === 'none' ? ['background-image', ['none']] : word && v === word ? ['background-color', [word]] : null;
            if (hits.length === 1 && !(parts[0] + parts[2]).trim()) return ['background-color', parts];
            return /^(repeating-)?(linear|radial|conic)-gradient\(.*\)$/.test(v) ? ['background-image', parts] : null;
        }
        var prop = sh === 'border' ? 'border-color' : sh === 'outline' ? 'outline-color' : /-color$/.test(sh) ? sh : sh + '-color';
        if (/-color$/.test(sh)) return [prop, parts];
        if (hits.length === 1) return [prop, ['', hits[0], '']];
        return !hits.length && word ? [prop, [word]] : null;
    }

    function scan() {
        var out = [];
        function walk(rules, wrap, layer) {
            for (var i = 0; i < rules.length; i++) {
                var r = rules[i];
                if (r instanceof CSSStyleRule) {
                    var st = r.style, done = [], found = [];
                    Object.keys(SHORT).forEach(function (sh) {
                        var v = st.getPropertyValue(sh);
                        if (!v) return;
                        var lh = longhand(sh, v, tokens(sh, v));
                        if (!lh) return;
                        found.push([sh, lh[0], lh[1]]);
                        done.push(SHORT[sh]);
                    });
                    for (var j = 0; j < st.length; j++) {
                        var p = st[j], v = st.getPropertyValue(p);
                        if (v && PROP.test(p) && !done.some(function (re) { return re.test(p); })) found.push([p, p, tokens(p, v)]);
                    }
                    found.forEach(function (f) {
                        out.push({
                            L: layer, w: wrap, s: r.selectorText, p: f[1], f: family(f[1]), v: f[2],
                            i: st.getPropertyPriority(f[0]) === 'important',
                            keep: !/^border/.test(f[1]) || KEEP.test(r.selectorText)
                        });
                    });
                } else if (window.CSSLayerBlockRule && r instanceof CSSLayerBlockRule) {
                    walk(r.cssRules, wrap, layer ? layer + '.' + r.name : r.name);
                } else if (r.cssRules && !(r instanceof CSSKeyframesRule)) {
                    var w = wrapper(r);
                    walk(r.cssRules, w ? wrap.concat(w) : wrap, layer);
                }
            }
        }
        for (var s = 0; s < document.styleSheets.length; s++) {
            var sheet = document.styleSheets[s], node = sheet.ownerNode, rules = null;
            if (node && SKIP[node.id]) continue;
            try { rules = sheet.cssRules; } catch (e) { }
            if (rules) walk(rules, [], '');
        }
        return out;
    }

    function swap(x, cfg, e) {
        if (x.k === 'border' && !cfg.borders && !e.keep) return 'transparent';
        if (!cfg.colors[x.k]) return x.t;
        return 'oklch(from var(--ts-' + x.k + ') clamp(0, calc(l + ' + x.d + '), 1) c h / ' + x.a + ')';
    }

    function clones(cfg) {
        var live = {}, out = [], cur = [], key = null, body = [];
        entries.forEach(function (e) {
            e.out = e.v.map(function (x) {
                if (typeof x === 'string') return x;
                var y = swap(x, cfg, e);
                if (y !== x.t) live[e.f] = true;
                return y;
            }).join('');
        });
        function flush() {
            if (!body.length) return;
            var s = body.join('');
            for (var n = cur.length - 1; n >= 0; n--) s = cur[n] + '{' + s + '}';
            out.push(s);
            body = [];
        }
        entries.forEach(function (e) {
            if (!live[e.f]) return;
            var chain = (e.L ? ['@layer ' + (e.i ? 'tsimp.' : 'ts.') + e.L] : []).concat(e.w), k = chain.join('\n');
            if (k !== key) { flush(); key = k; cur = chain; }
            body.push(e.s + '{' + e.p + ':' + e.out + (e.i ? ' !important' : '') + '}');
        });
        flush();
        return out;
    }

    function extra(cfg) {
        var css = [], imp = [], root = [], dark = [], col = cfg.colors;
        Object.keys(col).forEach(function (k) { if (col[k]) root.push('--ts-' + k + ':' + col[k]); });
        if (cfg.font) {
            var f = JSON.stringify(cfg.font) + ', sans-serif';
            root.push('--font-metropolis:' + f, '--font-sans:' + f);
            css.push('body,[class*="_app_"],.ts-app{font-family:' + f + '}');
        }
        var fit = cfg.font ? widthRatio(cfg.font) : 1;
        if (fit < .995) {
            Object.keys(TEXT).forEach(function (n) { root.push('--text-' + n + ':' + (TEXT[n] * fit).toFixed(4) + 'rem'); });
            Object.keys(HERO).forEach(function (n) {
                dark.push('--heroui-font-size-' + n + ':' + (HERO[n][0] * fit).toFixed(4) + 'rem', '--heroui-line-height-' + n + ':' + (HERO[n][1] * Math.max(fit, .9)).toFixed(4) + 'rem');
            });
        }
        if (cfg.size > 100) css.push('main{align-items:safe center}main :has(> .monaco-editor){zoom:calc(1 / var(--ts-z, 1))}main [class*="absolute"][class*="w-[700px]"]{width:min(700px, calc(100% - 300px))}');
        if (cfg.font) {
            css.push('.bg-clip-text{padding:.22em .06em;margin:-.22em -.06em}');
            css.push('[class*="leading-"].bg-clip-text{line-height:max(var(--tw-leading, 0px), 1.12em)}');
        }
        css.push('nav [class*="_item_"] svg{flex-shrink:0}');
        if (cfg.bg || Object.keys(col).some(function (c) { return col[c]; })) {
            var tone = function (k, fallback) { return col[k] ? 'var(--ts-' + k + ')' : fallback; };
            var MIN = 'header button[aria-label="Minimize"]', TRAY = 'header button[aria-label="Hide to tray"]', CLOSE = 'header button[aria-label="Close"]';
            css.push(MIN + ',' + TRAY + ',' + CLOSE + '{width:30px;height:28px;display:flex;align-items:center;justify-content:center;border-radius:8px;' +
                'background:rgba(8,12,18,.62);box-shadow:inset 0 0 0 1px rgba(255,255,255,.14);transition:background .15s}');
            css.push(MIN + ':hover,' + TRAY + ':hover{background:rgba(8,12,18,.85)}');
            css.push(CLOSE + ':hover{background:' + tone('danger', '#e5484d') + '}');
            imp.push(MIN + ' > div{background-color:' + tone('text', '#e6ebf1') + '!important;transform:none!important;width:14px!important;height:3px!important}');
            imp.push(TRAY + ' svg,' + TRAY + ' svg *{fill:' + tone('accent', '#8fc8ff') + '!important}');
            imp.push(CLOSE + ' svg,' + CLOSE + ' svg *{fill:' + tone('danger', '#ff6b6b') + '!important}');
            imp.push(CLOSE + ':hover svg,' + CLOSE + ':hover svg *{fill:#fff!important}');
            css.push(TRAY + ' svg{width:18px;height:18px}' + CLOSE + ' svg{width:22px;height:22px}');
            imp.push('.Toastify__toast-container--top-left,.Toastify__toast-container--top-center,.Toastify__toast-container--top-right{top:calc(max(44px, var(--app-header-h, 0px)) + 8px)!important}');
            imp.push('.Toastify__toast{background-color:color-mix(in oklab,' + tone('surface', 'rgb(20 25 40)') + ' 88%,black)!important;-webkit-backdrop-filter:blur(14px)!important;backdrop-filter:blur(14px)!important}');
        }
        if (cfg.radius !== 100) {
            var q = cfg.radius / 100;
            Object.keys(RAD).forEach(function (n) { root.push('--radius-' + n + ':' + (RAD[n] * q).toFixed(4) + 'rem'); });
            Object.keys(HRAD).forEach(function (n) { dark.push('--heroui-radius-' + n + ':' + (HRAD[n] * q).toFixed(2) + 'px'); });
        }
        appEl();
        var APP = document.querySelector('[class*="_app_"]') ? '[class*="_app_"]' : '.ts-app', moving = cfg.zoom !== 100 || cfg.ox || cfg.oy || cfg.fill || cfg.tilt, bg = [];
        if (cfg.bg && VIDEO.test(cfg.bg)) bg.push(APP + '{background-image:none;isolation:isolate}');
        else {
            var url = cfg.bg || nightyBg(), r = moving || cfg.bg ? ratio(url) : 0;
            if (!moving) r = 0;
            if (r && !LOADED[url]) r = 0;
            if (cfg.bg && !r) bg.push(APP + (moving ? '{background-image:none}' : '{background-image:url(' + JSON.stringify(source(cfg.bg)) + ')}'));
            if (r) {
                if (!shownAt[url]) shownAt[url] = Date.now();
                var fade = Date.now() - shownAt[url] < 700 ? ';animation:ts-in .5s ease-out' : '';
                var u = 'url(' + JSON.stringify(source(url)) + ')', z = cfg.zoom / 100;
                var w = 'calc(max(100vw, 100vh * ' + r.toFixed(5) + ') * ' + z + ')';
                var h = 'calc(max(100vw, 100vh * ' + r.toFixed(5) + ') * ' + (z / r).toFixed(5) + ')';
                var at = 'calc(50vw - ' + w + ' / 2 + ' + cfg.ox + 'vw) calc(50vh - ' + h + ' / 2 + ' + cfg.oy + 'vh)';
                var layer = 'content:"";position:fixed;inset:0;pointer-events:none;background-repeat:no-repeat;';
                bg.push(APP + '{background-image:none;isolation:isolate}');
                var sharp = 'z-index:-1;background-image:' + u + ';background-size:' + w + ' auto;background-position:' + at + fade;
                if (fade) bg.push('@keyframes ts-in{from{opacity:0}}');
                if (cfg.tilt) bg.push('#ts-tilt{' + layer + sharp + ';transition:transform .18s ease-out;will-change:transform}');
                else bg.push(APP + '::after{' + layer + sharp + '}');
                if (cfg.fill) bg.push(APP + '::before{' + layer + 'z-index:-2;inset:-' + cfg.fillblur * 2 + 'px;background-image:' + u + ';background-size:cover;background-position:center;filter:blur(' + cfg.fillblur + 'px)' + fade + '}');
            }
        }
        var ink = function (k) { return 'oklch(from var(--ts-' + k + ') calc((0.66 - l) * 1000) 0 h)'; };
        if (col.accent) imp.push('.bg-primary,.bg-primary *,.text-primary-foreground,[class*="_cta_btn_"],[class*="_cta_btn_"] *{color:' + ink('accent') + '!important}');
        if (col.danger) imp.push('.bg-danger,.bg-danger *,.text-danger-foreground{color:' + ink('danger') + '!important}');
        if (!cfg.pattern) css.push('[class*="_pattern_"]{background-image:none}');
        if (cfg.dim) css.push('[class*="_pattern_"]{box-shadow:inset 0 0 0 100vmax rgba(0,0,0,' + cfg.dim / 100 + ')}');
        if (cfg.carddim && cfg.cardfill !== false) imp.push('.card,[class*="_notification_"]{background-image:linear-gradient(rgba(0,0,0,' + cfg.carddim / 100 + '),rgba(0,0,0,' + cfg.carddim / 100 + '))!important}');
        if (col.chrome) imp.push('header.fixed,nav[class*="sidebarShadow"]{background-color:color-mix(in srgb,var(--ts-chrome) 60%,transparent)!important}');
        if (col.icon) css.push('[fill="#909fbd"],[fill="#85acc4"]{fill:var(--ts-icon)}[stroke="#85acc4"],circle[stroke="#37a8f8"]{stroke:var(--ts-icon)}');
        var picks = [col.accent, col.icon].filter(Boolean);
        if (picks.length) {
            var mixed = picks.length > 1 ? 'color-mix(in oklab, ' + picks[0] + ', ' + picks[1] + ')' : picks[0];
            css.push('nav [fill="#b9d9ff"]{fill:oklch(from ' + mixed + ' max(l, 0.84) c h)}');
        }
        if (col.scrollbar) imp.push('::-webkit-scrollbar-thumb{background:var(--ts-scrollbar)!important}');
        if (cfg.scrolls === false) imp.push('*{scrollbar-width:none!important}::-webkit-scrollbar{display:none!important}');
        if (cfg.cardfill === false) imp.push('.card{background-color:transparent!important;background-image:none!important;-webkit-backdrop-filter:none!important;backdrop-filter:none!important}');
        if (!cfg.blur) imp.push('[class*="backdrop-blur"]{-webkit-backdrop-filter:none!important;backdrop-filter:none!important}');
        if (!cfg.shadows) {
            imp.push('[class*="shadow"],[class*="_cta_btn_"],[class*="_notification_"]{box-shadow:none!important}');
            dark.push('--heroui-box-shadow-small:none', '--heroui-box-shadow-medium:none', '--heroui-box-shadow-large:none');
        }
        if (!cfg.motion) imp.push('*,*::before,*::after{transition-duration:0s!important;transition-delay:0s!important;animation-duration:0s!important;animation-delay:0s!important}');
        if (root.length) css.unshift(':root{' + root.join(';') + '}');
        if (dark.length) css.unshift('.dark{' + dark.join(';') + '}');
        return { bg: bg.join('\n'), rest: css.join('\n') + (imp.length ? '\n@layer tsimp{\n' + imp.join('\n') + '\n}' : '') };
    }

    function stored(key) {
        try { var v = JSON.parse(localStorage.getItem(key)); return v && typeof v === 'object' ? v : {}; } catch (e) { return {}; }
    }
    function keep(key, map) {
        try {
            var names = Object.keys(map).filter(function (k) { return map[k] > 0; }).slice(-40), out = {};
            names.forEach(function (k) { out[k] = map[k]; });
            localStorage.setItem(key, JSON.stringify(out));
        } catch (e) { }
    }
    var WIDTHS = {}, SAVED_W = stored('ts-fontw');
    function widthRatio(name) {
        if (name in WIDTHS) return WIDTHS[name];
        var sample = 'Enable Nighty Discoverable Giveaway Joiner 0123456789', c = document.createElement('canvas').getContext('2d');
        var measure = function () {
            c.font = '16px Metropolis, sans-serif';
            var base = c.measureText(sample).width;
            c.font = '16px ' + JSON.stringify(name) + ', sans-serif';
            return Math.max(.72, Math.min(1, base / c.measureText(sample).width));
        };
        WIDTHS[name] = SAVED_W[name] || 1;
        var done = function () {
            var ready = !document.fonts || document.fonts.check('16px ' + JSON.stringify(name));
            if (!ready) return;
            var r = measure();
            if (Math.abs(r - (SAVED_W[name] || 0)) > .005) {
                SAVED_W[name] = r;
                keep('ts-fontw', SAVED_W);
            }
            if (Math.abs(r - WIDTHS[name]) > .005) {
                WIDTHS[name] = r;
                if (T.cfg) render(T.cfg, false);
            }
        };
        if (document.fonts && document.fonts.load) {
            Promise.all([document.fonts.load('16px Metropolis'), document.fonts.load('16px ' + JSON.stringify(name))]).then(done, done);
            document.fonts.addEventListener('loadingdone', done);
            setTimeout(done, 2500);
            setTimeout(done, 7000);
        } else done();
        return WIDTHS[name];
    }

    function ratio(url) {
        if (!url) return 0;
        if (url in RATIO) return RATIO[url];
        RATIO[url] = SAVED_R[url] || 0;
        load(url, source(url));
        return RATIO[url];
    }

    var BLOB = {}, asked = {};
    function source(url) { return BLOB[url] || url; }
    function load(url, from) {
        var im = new Image(), done = false;
        var ready = function () {
            if (done || !im.naturalHeight) return;
            done = true;
            var r = im.naturalWidth / im.naturalHeight;
            if (Math.abs(r - (SAVED_R[url] || 0)) > .001) {
                SAVED_R[url] = r;
                keep('ts-ratio', SAVED_R);
            }
            RATIO[url] = r;
            LOADED[url] = true;
            if (T.cfg) render(T.cfg, false);
        };
        im.onload = function () {
            if (im.decode) im.decode().then(ready, ready);
            else ready();
            setTimeout(ready, 1500);
        };
        if (from === url) {
            im.onerror = function () { ask(url); };
            setTimeout(function () { if (!im.complete) ask(url); }, 8000);
        }
        im.src = from;
    }
    function ask(url) {
        if (asked[url] || BLOB[url] || !/^https?:/i.test(url)) return;
        asked[url] = 1;
        var api = window.pywebview && window.pywebview.api;
        if (!api || !api.customCallback) { setTimeout(function () { delete asked[url]; ask(url); }, 2000); return; }
        try { Promise.resolve(api.customCallback('ts_image', url)).catch(function () { }); } catch (e) { }
    }
    T.image = function (url, data) {
        if (!data) { setTimeout(function () { delete asked[url]; delete RATIO[url]; if (T.cfg) render(T.cfg, false); }, 30000); return; }
        var head = data.slice(0, data.indexOf(',')), raw = atob(data.slice(head.length + 1)), bytes = new Uint8Array(raw.length);
        for (var i = 0; i < raw.length; i++) bytes[i] = raw.charCodeAt(i);
        BLOB[url] = URL.createObjectURL(new Blob([bytes], { type: head.slice(5).split(';')[0] }));
        load(url, BLOB[url]);
        if (T.cfg) render(T.cfg, false);
    };
    T.source = source;
    var SAVED_R = stored('ts-ratio'), LOADED = {}, shownAt = {};

    function appEl() {
        var el = document.querySelector('[class*="_app_"]');
        if (el) return el;
        el = document.querySelector('.ts-app');
        if (el) return el;
        var r = document.getElementById('root');
        el = (r && r.firstElementChild) || document.body.firstElementChild;
        if (el) el.classList.add('ts-app');
        return el;
    }

    function nightyBg() {
        if (DEFAULT_BG) return DEFAULT_BG;
        var app = appEl();
        var m = app && getComputedStyle(app).backgroundImage.match(/url\("?([^")]+)"?\)/);
        if (m && /^blob:/.test(m[1])) return null;
        if (m && !(T.cfg && m[1] === T.cfg.bg)) DEFAULT_BG = m[1];
        return m ? m[1] : null;
    }
    T.defaultBg = nightyBg;

    function video(cfg) {
        var url = cfg.bg, v = document.getElementById('ts-video'), app = appEl();
        if (!url || !VIDEO.test(url) || !app) { if (v) v.remove(); return; }
        if (!v) {
            v = document.createElement('video');
            v.id = 'ts-video';
            v.muted = v.loop = v.autoplay = v.playsInline = true;
            v.setAttribute('muted', '');
        }
        v.style.cssText = 'position:fixed;inset:0;width:100%;height:100%;object-fit:cover;z-index:-1;pointer-events:none;' +
            'transform:translate(' + cfg.ox + 'vw,' + cfg.oy + 'vh) scale(' + cfg.zoom / 100 + ')';
        if (v.getAttribute('src') !== url) v.src = url;
        if (v.parentNode !== app) app.prepend(v);
        var p = v.play();
        if (p && p.catch) p.catch(function () { });
    }

    function font(name) {
        var links = document.querySelectorAll('link[data-ts-font]');
        links.forEach(function (l) { if (!name || l.dataset.tsFont !== name) l.remove(); });
        if (!name || LOCAL.indexOf(name.toLowerCase()) >= 0 || document.querySelector('link[data-ts-font]')) return;
        var fam = encodeURIComponent(name).replace(/%20/g, '+');
        ['', ':wght@100..900'].forEach(function (w) {
            var l = document.createElement('link');
            l.rel = 'stylesheet';
            l.dataset.tsFont = name;
            l.href = 'https://fonts.googleapis.com/css2?family=' + fam + w + '&display=swap';
            document.head.appendChild(l);
        });
    }

    function settled(node) {
        for (var n = node.nextElementSibling; n; n = n.nextElementSibling) {
            if (n.tagName === 'STYLE' && !/^ts-/.test(n.id || '')) return false;
        }
        return true;
    }

    function write(id, css, move) {
        var style = document.getElementById(id);
        if (!style) {
            style = document.createElement('style');
            style.id = id;
            move = true;
        }
        if (style.textContent !== css) style.textContent = css;
        if (move && !(style.isConnected && settled(style))) document.head.appendChild(style);
        return css.length;
    }

    function tiltLayer(cfg) {
        var el = document.getElementById('ts-tilt'), app = appEl();
        var want = cfg.tilt && app && !(cfg.bg && VIDEO.test(cfg.bg));
        if (!want) { if (el) el.remove(); return; }
        if (!el) {
            el = document.createElement('div');
            el.id = 'ts-tilt';
        }
        if (el.parentNode !== app) app.prepend(el);
    }

    function tiltDraw() {
        var c = T.cfg, el = document.getElementById('ts-tilt') || document.getElementById('ts-video');
        if (!el || !c) return;
        var base = el.id === 'ts-video' ? 'translate(' + c.ox + 'vw,' + c.oy + 'vh) scale(' + c.zoom / 100 + ') ' : '';
        if (!c.tilt) { el.style.transform = base; return; }
        var p = c.tiltpower || 6, nx = tiltAt[0], ny = tiltAt[1];
        el.style.transform = base + 'perspective(1400px) rotateX(' + (c.tilty ? -ny * p : 0).toFixed(2) + 'deg) rotateY(' +
            (c.tiltx ? nx * p : 0).toFixed(2) + 'deg) rotateZ(' + (c.tiltz ? nx * ny * p * .5 : 0).toFixed(2) + 'deg) scale(' + (1 + p * .014).toFixed(3) + ')';
    }

    var tiltFrame = 0;
    function tiltMove(e) {
        if (!T.cfg || !T.cfg.tilt) return;
        tiltAt = e ? [e.clientX / innerWidth * 2 - 1, e.clientY / innerHeight * 2 - 1] : [0, 0];
        if (tiltFrame) return;
        tiltFrame = requestAnimationFrame(function () { tiltFrame = 0; tiltDraw(); });
    }
    window.addEventListener('mousemove', tiltMove, { passive: true });
    document.addEventListener('mouseleave', function () { tiltMove(null); });

    function textState(main) {
        var out = [], all = main.querySelectorAll('*');
        for (var i = 0; i < all.length && out.length < 900; i++) {
            var e = all[i], has = false;
            if (e.closest('svg,.monaco-editor')) continue;
            for (var j = 0; j < e.childNodes.length; j++) if (e.childNodes[j].nodeType === 3 && e.childNodes[j].textContent.trim()) { has = true; break; }
            if (!has) continue;
            var range = document.createRange();
            range.selectNodeContents(e);
            var rects = range.getClientRects(), lines = {}, n = 0, box = range.getBoundingClientRect();
            if (!box.width) continue;
            for (var k = 0; k < rects.length; k++) { var top = Math.round(rects[k].top / 4); if (!lines[top]) { lines[top] = 1; n++; } }
            out.push({ e: e, lines: n, r: box });
        }
        return out;
    }

    function spill(main) {
        return Math.max(main.scrollHeight - main.clientHeight, main.scrollWidth - main.clientWidth, 0);
    }

    function damage(main, base) {
        if (spill(main) > base.spill + 2) return Infinity;
        var now = textState(main), lines = new Map(), bad = 0;
        base.forEach(function (b) { lines.set(b.e, b.lines); });
        now.forEach(function (t) { var was = lines.get(t.e); if (was && t.lines > was + 1) bad++; });
        for (var i = 0; i < now.length; i++) {
            for (var j = i + 1; j < now.length; j++) {
                var a = now[i], b = now[j];
                if (a.e.contains(b.e) || b.e.contains(a.e)) continue;
                var w = Math.min(a.r.right, b.r.right) - Math.max(a.r.left, b.r.left), h = Math.min(a.r.bottom, b.r.bottom) - Math.max(a.r.top, b.r.top);
                if (w > 3 && h > 3) bad++;
            }
        }
        return bad;
    }

    var fitBusy = false, fitTimer = 0, fitObs = null;
    function mainEl() { return document.querySelector('main') || document.querySelector('[role=main]'); }
    function fitMain() {
        var main = mainEl(), want = T.cfg ? T.cfg.size / 100 : 1;
        if (!main) return;
        var clear = function () { main.style.zoom = ''; main.style.removeProperty('--ts-z'); };
        fitBusy = true;
        try {
            clear();
            if (want <= 1 || main.querySelector('.ts-field')) return;
            var base = textState(main);
            base.spill = spill(main);
            var limit = damage(main, base);
            for (var z = want; z > 1.001; z = Math.round((z - .05) * 100) / 100) {
                main.style.zoom = z;
                main.style.setProperty('--ts-z', z);
                if (damage(main, base) <= limit) return;
            }
            clear();
        } finally {
            fitBusy = false;
        }
    }

    function watchFit() {
        var main = mainEl();
        if (!main || (fitObs && fitObs.target === main)) return;
        if (fitObs) fitObs.disconnect();
        fitObs = new MutationObserver(function () {
            if (!fitBusy) fitSoon(350);
        });
        fitObs.observe(main, { childList: true, subtree: true });
        fitObs.target = main;
    }
    function fitSoon(ms) { clearTimeout(fitTimer); fitTimer = setTimeout(fitMain, ms); }
    window.addEventListener('resize', function () { fitSoon(250); });

    function signature() {
        var parts = [];
        for (var s = 0; s < document.styleSheets.length; s++) {
            var sheet = document.styleSheets[s], node = sheet.ownerNode, n = -1;
            if (node && SKIP[node.id]) continue;
            try { n = sheet.cssRules.length; } catch (e) { }
            parts.push((node && node.id || '') + ':' + n);
        }
        var root = getComputedStyle(document.documentElement);
        ['--heroui-primary', '--heroui-foreground', '--color-slate-700'].forEach(function (v) { parts.push(root.getPropertyValue(v)); });
        return parts.join('|');
    }

    function render(cfg, move, fresh) {
        var key = JSON.stringify([cfg.colors, cfg.borders]), n = 0;
        if (key !== mainKey || fresh) {
            mainKey = key;
            n += write('ts-theme', clones(cfg).join('\n'), move);
        } else if (move) {
            write('ts-theme', document.getElementById('ts-theme').textContent, true);
        }
        tiltLayer(cfg);
        var x = extra(cfg);
        n += write('ts-bg', x.bg, move);
        n += write('ts-extra', x.rest, move);
        font(cfg.font);
        video(cfg);
        tiltDraw();
        watchFit();
        fitSoon(60);
        return n;
    }

    T.apply = function (cfg) {
        var layer = document.getElementById('ts-layer');
        if (!layer) {
            layer = document.createElement('style');
            layer.id = 'ts-layer';
            layer.textContent = '@layer tsimp;';
        }
        if (document.head.firstChild !== layer) document.head.prepend(layer);
        var sig = signature(), fresh = sig !== lastSig || !document.getElementById('ts-theme');
        if (fresh) {
            cache = new Map();
            probe = document.createElement('i');
            probe.style.display = 'none';
            document.body.appendChild(probe);
            try {
                var slate = lightness(rgba('var(--color-slate-700)'));
                REF = {
                    accent: lightness(rgba('#1a85d3')), danger: lightness(rgba('#f34b4b')),
                    text: lightness(rgba('#ecedee')), muted: lightness(rgba('var(--color-gray-400)')), surface: slate, border: slate
                };
                entries = scan();
                lastSig = sig;
            } finally {
                probe.remove();
            }
        }
        T.cfg = JSON.parse(JSON.stringify(cfg));
        return render(T.cfg, true, fresh);
    };

    var setFrame = 0;
    T.set = function (cfg) {
        if (!T.cfg || !document.getElementById('ts-theme')) return T.apply(cfg);
        T.cfg = JSON.parse(JSON.stringify(cfg));
        cancelAnimationFrame(setFrame);
        setFrame = requestAnimationFrame(function () {
            setFrame = requestAnimationFrame(function () { setFrame = 0; render(T.cfg, false); });
        });
    };

    T.live = function (key, value) {
        if (!T.cfg) return;
        if (key && typeof key === 'object') Object.keys(key).forEach(function (k) { T.cfg[k] = key[k]; });
        else if (key in T.cfg.colors) T.cfg.colors[key] = value || null;
        else T.cfg[key] = value;
        if (pending) return;
        pending = requestAnimationFrame(function () {
            pending = 0;
            render(T.cfg, false);
        });
    };

    T.clear = function () {
        ['ts-theme', 'ts-bg', 'ts-extra', 'ts-layer'].forEach(function (id) { var n = document.getElementById(id); if (n) n.remove(); });
        mainKey = null;
        font(null);
        video({});
    };
    T.off = function () {
        cancelAnimationFrame(setFrame);
        cancelAnimationFrame(pending);
        pending = 0;
        clearTimeout(fitTimer);
        if (fitObs) { fitObs.disconnect(); fitObs = null; }
        T.cfg = null;
        T.clear();
        var main = mainEl();
        if (main) { main.style.zoom = ''; main.style.removeProperty('--ts-z'); }
        ['ts-tilt', 'ts-video', 'ts-ui'].forEach(function (id) { var n = document.getElementById(id); if (n) n.remove(); });
        var app = document.querySelector('.ts-app');
        if (app) app.classList.remove('ts-app');
    };
    ['apply', 'set', 'live', 'clear', 'off'].forEach(function (k) {
        var f = T[k];
        T[k] = function () {
            try { return f.apply(T, arguments); } catch (e) { if (!T.failed) { T.failed = 1; console.warn('Custom UI could not style this page:', e); } }
        };
    });
})();"""

    def payload():
        data = {k: cfg[k] for k in SETTINGS if k not in COLOR_KEYS}
        data["colors"] = {k: cfg[k] for k in COLOR_KEYS}
        return data

    def apply():
        evaluate_js(ENGINE + "\nTStudio.apply(%s);" % json.dumps(payload()))

    def refresh():
        evaluate_js("window.TStudio && TStudio.set(%s)" % json.dumps(payload()))

    UI_CSS = """
.flex-wrap:not(.flex-col):has(.ts-field){flex-wrap:wrap;align-items:stretch;height:auto}
.flex-wrap:not(.flex-col):has(.ts-field) > *{flex:1 1 260px;min-width:0;width:auto;height:auto}
.flex-wrap.flex-col:has(.ts-field){height:auto;gap:16px}
.flex-wrap.flex-col:has(.ts-field) > *{flex:none;width:100%}
.flex-wrap:has(.ts-field) .card{height:auto;overflow:visible}
.flex-wrap:has(.ts-field) .card > .flex.w-full{flex-wrap:wrap;row-gap:10px}
.flex-wrap:has(.ts-field) .card > .flex.w-full > *{flex:1 1 auto;min-width:fit-content;width:auto;max-width:none}
.flex-wrap:has(.ts-field) .card > .flex.w-full:has([role="switch"]){display:grid;grid-template-columns:repeat(auto-fill,minmax(120px,1fr));gap:10px 16px}
.ts-field{display:flex;align-items:center;gap:10px;width:100%;min-width:0}
.ts-label{flex:0 0 96px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;font-size:var(--heroui-font-size-small,14px);line-height:1.25;color:hsl(var(--heroui-foreground) / .72)}
.ts-box{flex:1;min-width:0;display:flex;align-items:center;gap:8px;height:36px;box-sizing:border-box;padding:0 6px 0 10px;border-radius:var(--heroui-radius-medium,12px);border:1px solid #4556812e;background:#1b25398f;color:hsl(var(--heroui-foreground) / .92);transition:background .15s,border-color .15s}
.ts-box:hover{background:#22304ab3;border-color:#45568166}
.ts-box:focus-within{border-color:hsl(var(--heroui-primary) / .7);background:#1b2539cc}
.ts-swatch{flex:0 0 18px;width:18px;height:18px;padding:0;border:0;background:none;cursor:pointer;-webkit-appearance:none;appearance:none}
.ts-swatch::-webkit-color-swatch-wrapper{padding:0}
.ts-swatch::-webkit-color-swatch{border:1px solid hsl(var(--heroui-foreground) / .25);border-radius:50%}
.ts-field[data-empty="1"] .ts-swatch::-webkit-color-swatch{background:transparent!important;border:1.5px dashed hsl(var(--heroui-foreground) / .35)}
.ts-field:not([data-kind="color"]) .ts-swatch{display:none}
.ts-text{flex:1;min-width:0;height:100%;padding:0;text-overflow:ellipsis;border:0;outline:0;background:none;color:inherit;font:inherit;font-size:var(--heroui-font-size-small,14px)}
.ts-text::placeholder{color:hsl(var(--heroui-foreground) / .38)}
[data-nk-host]:has(> .ts-field),[data-nk-host]:has(> .ts-auto){flex:none}
.card:has(> [data-nk-host] > .ts-auto){display:grid;grid-template-columns:max-content minmax(0,1fr);align-items:center}
.card:has(> [data-nk-host] > .ts-auto) > *:not(:first-child):not(:has(> .ts-auto)){grid-column:1 / -1}
.card:has(> [data-nk-host] > .ts-auto) > :first-child{white-space:nowrap}
[data-nk-host]:has(> .ts-auto){justify-self:end;width:auto}
.ts-auto{display:flex;flex-wrap:wrap;justify-content:flex-end;gap:6px}
.ts-auto button{display:flex;align-items:center;gap:6px;height:28px;padding:0 10px;border-radius:8px;border:1px solid #4556812e;background:#1b25398f;color:hsl(var(--heroui-foreground) / .85);font:inherit;font-size:var(--heroui-font-size-tiny,12px);cursor:pointer;transition:background .15s,border-color .15s}
.ts-auto button:hover{background:#22304ab3;border-color:#45568166}
.ts-auto button:disabled{opacity:.6;cursor:default}
.ts-auto svg{width:13px;height:13px}
.ts-eye{flex:0 0 24px;height:24px;display:flex;align-items:center;justify-content:center;padding:0;border:0;border-radius:6px;background:none;color:hsl(var(--heroui-foreground) / .5);cursor:pointer}
.ts-eye:hover{background:#45568140;color:hsl(var(--heroui-foreground))}
.ts-eye svg{width:15px;height:15px}
.ts-eye .ts-eye-off{display:none}
.ts-field[data-off="1"] .ts-eye .ts-eye-off{display:inline}
.ts-field[data-off="1"] .ts-swatch,.ts-field[data-off="1"] .ts-text{opacity:.35}
.ts-adjust{display:none}
.ts-field[data-kind="url"] .ts-adjust{display:flex}
.ts-adjust svg{width:14px;height:14px}
.ts-ov{position:fixed;inset:0;z-index:9985;display:flex;align-items:center;justify-content:center;background:rgba(0,0,0,.5)}
.ts-editor{display:flex;flex-direction:column;gap:12px;padding:16px;border-radius:var(--heroui-radius-large,14px);border:1px solid #2e3b54ca;background:#0f1622f2;box-shadow:0 20px 50px rgba(0,0,0,.5);color:hsl(var(--heroui-foreground) / .92);font-size:var(--heroui-font-size-small,14px)}
.ts-ed-title{font-size:16px;font-weight:600}
.ts-ed-hint{margin-top:-6px;color:hsl(var(--heroui-foreground) / .55)}
.ts-frame-box{position:relative;overflow:hidden;border-radius:10px;border:1px solid #4556812e;background:#0b0f16;cursor:grab;touch-action:none}
.ts-frame-box:active{cursor:grabbing}
.ts-fill{position:absolute;inset:-24px;background-size:cover;background-position:center}
.ts-pic{position:absolute;max-width:none;user-select:none;pointer-events:none}
.ts-ed-row{display:flex;align-items:center;gap:10px}
.ts-ed-label{flex:0 0 88px;color:hsl(var(--heroui-foreground) / .72)}
.ts-check{display:flex;align-items:center;gap:6px;cursor:pointer}
.ts-check input{width:15px;height:15px;margin:0;accent-color:hsl(var(--heroui-primary))}
.ts-range:disabled{opacity:.35;cursor:default}
.ts-axis{flex:none}
.ts-check input:disabled + span{opacity:.4}
.flex-wrap:has(.ts-field) > .card:last-child > :last-child{margin-top:auto}
.ts-tip{position:fixed;z-index:9970;max-width:168px;box-sizing:border-box;padding:7px 22px 7px 9px;border-radius:8px;border:1px solid #2e3b54ca;background:#0f1622f2;box-shadow:0 8px 22px rgba(0,0,0,.4);color:hsl(var(--heroui-foreground) / .9);font-size:11.5px;line-height:1.3}
.ts-tip-x{position:absolute;top:3px;right:3px;width:16px;height:16px;padding:0;border:0;border-radius:4px;background:none;color:hsl(var(--heroui-foreground) / .55);font-size:13px;line-height:1;cursor:pointer}
.ts-tip-x:hover{background:#45568140;color:hsl(var(--heroui-foreground))}
.ts-tip-arrow{position:absolute;width:10px;height:10px;background:inherit;border:inherit;transform:rotate(45deg)}
.ts-tip[data-side="below"] .ts-tip-arrow{top:-6px;border-right:0;border-bottom:0}
.ts-tip[data-side="above"] .ts-tip-arrow{bottom:-6px;border-left:0;border-top:0}
.ts-tip[data-side="right"] .ts-tip-arrow{left:-6px;border-top:0;border-right:0}
.ts-tip[data-side="left"] .ts-tip-arrow{right:-6px;border-left:0;border-bottom:0}
.ts-clear,.ts-chev,.ts-adjust{flex:0 0 24px;height:24px;display:flex;align-items:center;justify-content:center;padding:0;border:0;border-radius:6px;background:none;color:hsl(var(--heroui-foreground) / .5);font-size:16px;line-height:1;cursor:pointer}
.ts-clear:hover,.ts-chev:hover,.ts-adjust:hover{background:#45568140;color:hsl(var(--heroui-foreground))}
.ts-field[data-empty="1"] .ts-clear{display:none}
.ts-chev{display:none}
.ts-field[data-kind="font"] .ts-chev{display:flex}
.ts-chev svg{width:14px;height:14px}
.ts-range{flex:1;min-width:0;height:4px;accent-color:hsl(var(--heroui-primary));cursor:pointer}
.ts-num{flex:0 0 40px;text-align:right;font-size:var(--heroui-font-size-small,14px);color:hsl(var(--heroui-foreground) / .72)}
.ts-pop{position:fixed;z-index:9980;box-sizing:border-box;display:flex;flex-direction:column;padding:6px;border-radius:var(--heroui-radius-medium,12px);border:1px solid #2e3b54ca;background:#0f1622f2;box-shadow:0 12px 32px rgba(0,0,0,.45);-webkit-backdrop-filter:blur(12px);backdrop-filter:blur(12px);font-size:var(--heroui-font-size-small,14px);color:hsl(var(--heroui-foreground) / .92)}
.ts-list{flex:1;min-height:0;overflow-y:auto;overscroll-behavior:contain;scrollbar-width:thin;scrollbar-color:#45568188 transparent}
.ts-item{padding:7px 10px;border-radius:8px;cursor:pointer;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.ts-item:hover{background:#1b2539}
.ts-item[data-picked="1"]{color:hsl(var(--heroui-primary))}
.ts-none{padding:10px;text-align:center;color:hsl(var(--heroui-foreground) / .5)}
.ts-dialog-actions{display:flex;justify-content:flex-end;gap:8px;margin-top:4px}
.ts-btn{height:36px;padding:0 16px;border:0;border-radius:var(--heroui-radius-medium,12px);font:inherit;font-size:var(--heroui-font-size-small,14px);cursor:pointer}
.ts-btn[data-act="cancel"]{background:#1b25398f;border:1px solid #4556812e;color:hsl(var(--heroui-foreground))}
.ts-btn:hover{filter:brightness(1.15)}
.ts-btn:disabled{opacity:.5;cursor:default;filter:none}
"""
    UI_JS = r"""
(function (css) {
    var s = document.getElementById('ts-ui');
    if (!s) { s = document.createElement('style'); s.id = 'ts-ui'; document.head.appendChild(s); }
    s.textContent = css;
    var GOOGLE = ['Inter', 'Roboto', 'Open Sans', 'Montserrat', 'Poppins', 'Lato', 'Nunito', 'Raleway', 'Oswald', 'Ubuntu',
        'Rubik', 'Work Sans', 'Noto Sans', 'Source Sans 3', 'PT Sans', 'Mulish', 'Quicksand', 'Kanit', 'Manrope', 'DM Sans',
        'Outfit', 'Plus Jakarta Sans', 'Lexend', 'Space Grotesk', 'Josefin Sans', 'Barlow', 'Fira Sans', 'IBM Plex Sans',
        'Karla', 'Cabin', 'Exo 2', 'Titillium Web', 'Comfortaa', 'Archivo', 'Heebo', 'Urbanist', 'Sora', 'Figtree',
        'Red Hat Display', 'Rajdhani', 'Chakra Petch', 'Bebas Neue', 'Righteous', 'Orbitron', 'Audiowide', 'Press Start 2P',
        'Silkscreen', 'VT323', 'Pacifico', 'Lobster', 'Caveat', 'Playfair Display', 'Merriweather', 'Lora', 'Roboto Slab',
        'Roboto Mono', 'JetBrains Mono', 'Fira Code', 'Space Mono', 'Source Code Pro'];
    var FONTS = GOOGLE.concat(['gg sans', 'Segoe UI', 'Arial', 'Verdana', 'Tahoma', 'Trebuchet MS', 'Calibri', 'Georgia', 'Consolas', 'Comic Sans MS', 'Impact']);
    var VIDEO = /\.(mp4|webm|mov|m4v|ogv)([?#]|$)/i;
    function clamp(v, a, b) { return Math.max(a, Math.min(b, v)); }
    function rowOf(el) { return el.closest('.ts-field'); }
    var pop = null, tipsOn = false, tipClosed = window.__tsTipClosed = window.__tsTipClosed || {};
    var TIPS = [
        { id: 'auto', sel: '.ts-auto button[title^="Match"]', sides: ['above', 'left', 'below'], text: 'Builds all 9 colors from your background. Click again for a new mix, as many times as you like.' },
        { id: 'frame', sel: '.ts-field[data-key="bg"] .ts-adjust', sides: ['above', 'right', 'below'], text: 'Move, zoom, blur-fill or tilt your background.' },
        { id: 'bar', sel: '.ts-field[data-key="scrollbar"] .ts-eye', sides: ['right', 'above', 'below'], text: 'Show or hide the scrollbar.' }
    ];
    function drawTips() {
        TIPS.forEach(function (t) {
            var box = document.getElementById('ts-tip-' + t.id), target = document.querySelector(t.sel), r = target && target.getBoundingClientRect();
            var hit = r && r.width > 0 && r.top >= 0 && r.bottom <= innerHeight && document.elementsFromPoint(r.left + r.width / 2, r.top + r.height / 2).filter(function (e) { return !e.closest('.ts-tip'); })[0];
            var show = tipsOn && !tipClosed[t.id] && hit && (hit === target || target.contains(hit)) && !document.querySelector('.ts-ov, .ts-pop') && Date.now() - (window.__tsTipHold || 0) > 600;
            if (!show) { if (box) box.remove(); return; }
            if (!box) {
                box = document.createElement('div');
                box.id = 'ts-tip-' + t.id;
                box.className = 'ts-tip';
                box.innerHTML = '<button class="ts-tip-x" title="Close">&times;</button><div></div><i class="ts-tip-arrow"></i>';
                box.querySelector('div').textContent = t.text;
                box.querySelector('.ts-tip-x').onclick = function () { tipClosed[t.id] = true; box.remove(); };
                document.body.appendChild(box);
            }
            var w = box.offsetWidth, h = box.offsetHeight, g = 11, cx = r.left + r.width / 2, cy = r.top + r.height / 2;
            var spots = { above: [cx - w / 2, r.top - g - h], below: [cx - w / 2, r.bottom + g], right: [r.right + g, cy - h / 2], left: [r.left - g - w, cy - h / 2] };
            var side = t.sides.filter(function (s) {
                var q = spots[s];
                var across = s === 'above' || s === 'below' || (q[0] >= 6 && q[0] + w <= innerWidth - 6);
                return across && q[1] >= 6 && q[1] + h <= innerHeight - 6;
            })[0] || t.sides[0];
            var x = Math.max(6, Math.min(innerWidth - w - 6, spots[side][0])), y = Math.max(6, Math.min(innerHeight - h - 6, spots[side][1]));
            var arrow = box.querySelector('.ts-tip-arrow');
            box.style.left = x + 'px';
            box.style.top = y + 'px';
            box.dataset.side = side;
            arrow.style.left = side === 'above' || side === 'below' ? Math.max(8, Math.min(w - 18, cx - x - 6)) + 'px' : '';
            arrow.style.top = side === 'left' || side === 'right' ? (cy - y - 6) + 'px' : '';
        });
    }
    function outside(e) {
        if (pop && !pop.contains(e.target) && !pop.row.contains(e.target)) close();
    }
    function close() {
        if (!pop) return;
        pop.remove();
        pop = null;
        document.removeEventListener('mousedown', outside, true);
    }
    function preview() {
        if (window.__tsPreview) return;
        window.__tsPreview = true;
        GOOGLE.forEach(function (f) {
            var l = document.createElement('link');
            l.rel = 'stylesheet';
            l.href = 'https://fonts.googleapis.com/css2?family=' + encodeURIComponent(f).replace(/%20/g, '+') + '&display=swap';
            document.head.appendChild(l);
        });
    }
    function choose(row, name) {
        var input = row.querySelector('.ts-text');
        input.value = name;
        close();
        input.dispatchEvent(new Event('change'));
        input.blur();
    }
    function render(row, q) {
        var list = pop.querySelector('.ts-list'), cur = row.querySelector('.ts-text').value.trim() || 'Metropolis';
        var names = ['Metropolis'].concat(FONTS).filter(function (n) { return !q || n.toLowerCase().indexOf(q.toLowerCase()) >= 0; });
        list.innerHTML = names.length ? '' : '<div class="ts-none">No match. Press Enter to use it anyway.</div>';
        names.forEach(function (n) {
            var it = document.createElement('div');
            it.className = 'ts-item';
            it.textContent = n === 'Metropolis' ? 'Metropolis (default)' : n;
            it.style.fontFamily = '"' + n + '", sans-serif';
            if (n.toLowerCase() === cur.toLowerCase()) it.dataset.picked = '1';
            it.onmousedown = function (e) { e.preventDefault(); choose(row, n === 'Metropolis' ? '' : n); };
            list.appendChild(it);
        });
    }
    function place(row) {
        var b = row.querySelector('.ts-box').getBoundingClientRect(), below = innerHeight - b.bottom - 8, above = b.top - 8;
        pop.style.left = b.left + 'px';
        pop.style.width = b.width + 'px';
        if (below >= 220 || below >= above) {
            pop.style.top = (b.bottom + 4) + 'px';
            pop.style.maxHeight = Math.min(300, below) + 'px';
        } else {
            pop.style.bottom = (innerHeight - b.top + 4) + 'px';
            pop.style.maxHeight = Math.min(300, above) + 'px';
        }
    }
    var auto = {};
    function lin(v) { v /= 255; return v <= .04045 ? v / 12.92 : Math.pow((v + .055) / 1.055, 2.4); }
    function toLch(r, g, b) {
        r = lin(r); g = lin(g); b = lin(b);
        var l = Math.cbrt(.4122214708 * r + .5363325363 * g + .0514459929 * b);
        var m = Math.cbrt(.2119034982 * r + .6806995451 * g + .1073969566 * b);
        var s = Math.cbrt(.0883024619 * r + .2817188376 * g + .6299787005 * b);
        var L = .2104542553 * l + .793617785 * m - .0040720468 * s;
        var A = 1.9779984951 * l - 2.428592205 * m + .4505937099 * s;
        var B = .0259040371 * l + .7827717662 * m - .808675766 * s;
        return [L, Math.hypot(A, B), (Math.atan2(B, A) * 180 / Math.PI + 360) % 360];
    }
    function toHex(L, C, H) {
        for (var c = C; c >= 0; c -= .005) {
            var a = c * Math.cos(H * Math.PI / 180), b = c * Math.sin(H * Math.PI / 180);
            var l = Math.pow(L + .3963377774 * a + .2158037573 * b, 3);
            var m = Math.pow(L - .1055613458 * a - .0638541728 * b, 3);
            var s = Math.pow(L - .0894841775 * a - 1.291485548 * b, 3);
            var rgb = [4.0767416621 * l - 3.3077115913 * m + .2309699292 * s,
                -1.2684380046 * l + 2.6097574011 * m - .3413193965 * s,
                -.0041960863 * l - .7034186147 * m + 1.707614701 * s];
            if (rgb.every(function (v) { return v >= -.0005 && v <= 1.0005; })) {
                return '#' + rgb.map(function (v) {
                    v = Math.max(0, Math.min(1, v));
                    v = v <= .0031308 ? 12.92 * v : 1.055 * Math.pow(v, 1 / 2.4) - .055;
                    return ('0' + Math.round(v * 255).toString(16)).slice(-2);
                }).join('');
            }
        }
        return '#808080';
    }
    function shades(px) {
        var cells = {}, n = 0, groups = [];
        for (var i = 0; i < px.length; i += 4) {
            if (px[i + 3] < 128) continue;
            var p = toLch(px[i], px[i + 1], px[i + 2]), rad = p[2] * Math.PI / 180;
            var a = p[1] * Math.cos(rad), b = p[1] * Math.sin(rad);
            var key = Math.round(p[0] / .04) + ',' + Math.round(a / .03) + ',' + Math.round(b / .03);
            var cell = cells[key] || (cells[key] = { w: 0, l: 0, a: 0, b: 0 });
            cell.w++; cell.l += p[0]; cell.a += a; cell.b += b;
            n++;
        }
        if (!n) throw new Error('empty');
        Object.keys(cells).map(function (k) { return cells[k]; }).sort(function (x, y) { return y.w - x.w; }).forEach(function (c) {
            var l = c.l / c.w, a = c.a / c.w, b = c.b / c.w;
            var g = groups.find(function (o) { return Math.hypot(l - o.L, 2 * (a - o.A), 2 * (b - o.B)) < .17; });
            if (!g) groups.push(g = { L: l, A: a, B: b, w: 0, l: 0, a: 0, b: 0 });
            g.w += c.w; g.l += c.l; g.a += c.a; g.b += c.b;
        });
        var all = groups.map(function (g) {
            var a = g.a / g.w, b = g.b / g.w;
            return { share: g.w / n, l: g.l / g.w, c: Math.hypot(a, b), h: (Math.atan2(b, a) * 180 / Math.PI + 360) % 360 };
        }).sort(function (x, y) { return y.share - x.share; });
        return all.filter(function (s, i) { return !i || s.share >= .004 || (s.c > .1 && s.share >= .001); });
    }
    function pick(px) {
        var found = shades(px), main = found[0], rest = found.slice(1), v = auto.n;
        var light = found.filter(function (s) { return s.l > .75 && s.share >= .01; })[0] || main;
        if (rest.length > 2) rest = rest.filter(function (s) { return s !== light; });
        if (!rest.length) rest = [{ share: 0, l: main.l < .5 ? main.l + .4 : main.l - .4, c: main.c, h: main.h }];
        var rank = function (i) { return rest[Math.round(i * (rest.length - 1) / 4)]; };
        var use = { border: rank(0), muted: rank(1), icon: rank(2), accent: rank(3), scrollbar: rank(4) };
        var lift = [0, .05, -.04, .09, -.07, .03][v % 6], depth = 0;
        if (v) {
            var small = ['muted', 'icon', 'accent', 'scrollbar'], held = small.map(function (k) { return use[k]; });
            small.forEach(function (k, i) { use[k] = held[(i + v) % 4]; });
        }
        if (v >= 6) {
            lift = Math.random() * .16 - .08;
            depth = Math.random() * .08 - .03;
            ['border', 'muted', 'icon', 'accent', 'scrollbar'].forEach(function (k) {
                if (Math.random() < .4) use[k] = rest[Math.floor(Math.random() * rest.length)];
            });
        }
        var tone = function (s, low, high, most, add) { return toHex(clamp(s.l + (add || 0), low, high), Math.min(s.c, most), s.h); };
        var red = found.find(function (s) { return (s.h < 40 || s.h > 340) && s.c > .08; });
        return {
            surface: tone(main, .16, .36, .09, depth),
            chrome: tone(main, .1, .3, .07, depth - .05),
            text: toHex(clamp(light.l, .91, .97), Math.min(light.c, .035), light.h),
            border: tone(use.border, .3, .55, .09, lift),
            muted: tone(use.muted, .68, .8, .07, lift),
            icon: tone(use.icon, .64, .86, .15, lift),
            accent: tone(use.accent, .56, .82, .18, lift),
            scrollbar: tone(use.scrollbar, .45, .85, .18, lift),
            danger: toHex(.64, .19, red ? red.h : 25)
        };
    }
    function sample(src, cors) {
        var img = new Image();
        if (cors) img.crossOrigin = 'anonymous';
        img.onload = function () {
            try {
                var k = Math.min(1, 96 / Math.max(img.naturalWidth, img.naturalHeight));
                var cv = document.createElement('canvas'), w = Math.max(1, Math.round(img.naturalWidth * k)), h = Math.max(1, Math.round(img.naturalHeight * k));
                cv.width = w;
                cv.height = h;
                var cx = cv.getContext('2d', { willReadFrequently: true });
                cx.drawImage(img, 0, 0, w, h);
                var colors = pick(cx.getImageData(0, 0, w, h).data);
                auto.send({ colors: colors, variant: auto.n + 1 });
                auto.n++;
            } catch (e) {
                auto.send(cors ? { fetch: src } : { error: 'read' });
            }
        };
        img.onerror = function () { auto.send(cors ? { fetch: src } : { error: 'read' }); };
        img.src = src;
    }
    function hex(v) {
        var probe = document.createElement('i');
        probe.style.color = v;
        document.body.appendChild(probe);
        var m = getComputedStyle(probe).color.match(/[\d.]+/g);
        probe.remove();
        return m ? '#' + m.slice(0, 3).map(function (n) { return ('0' + Math.round(+n).toString(16)).slice(-2); }).join('') : '#000000';
    }
    function show(row, v) {
        if (row.dataset.kind === 'range') {
            row.querySelector('.ts-range').value = v;
            row.querySelector('.ts-num').textContent = v + row.dataset.unit;
            return;
        }
        row.dataset.empty = v ? '0' : '1';
        row.dataset.last = v;
        row.querySelector('.ts-text').value = v;
        row.querySelector('.ts-text').title = v;
        if (v && row.dataset.kind === 'color') row.querySelector('.ts-swatch').value = hex(v);
    }
    function live(key, v) { if (window.TStudio && TStudio.live) TStudio.live(key, v); }
    window.TSField = {
        pick: function (el) {
            var row = rowOf(el);
            show(row, el.value);
            live(row.dataset.key, el.value);
        },
        slide: function (el) {
            var row = rowOf(el);
            row.querySelector('.ts-num').textContent = el.value + row.dataset.unit;
            live(row.dataset.key, +el.value);
        },
        text: function (el) {
            var row = rowOf(el), v = el.value.trim();
            if (v && row.dataset.kind === 'color') {
                if (!CSS.supports('color', v)) { el.value = row.dataset.last || ''; return false; }
                v = hex(v);
            }
            var changed = v !== (row.dataset.last || '');
            show(row, v);
            el.value = v;
            return changed;
        },
        clear: function (el) { close(); show(rowOf(el), ''); el.value = ''; },
        hideBar: function (btn) {
            var row = rowOf(btn), off = row.dataset.off !== '1', out = row.querySelector('.ts-hide');
            row.dataset.off = off ? '1' : '0';
            out.value = off ? '1' : '0';
            out.dispatchEvent(new Event('change'));
        },
        open: function (el) {
            var row = rowOf(el);
            if (row.dataset.kind !== 'font' || (pop && pop.row === row)) return;
            close();
            preview();
            pop = document.createElement('div');
            pop.className = 'ts-pop';
            pop.row = row;
            pop.innerHTML = '<div class="ts-list"></div>';
            document.body.appendChild(pop);
            place(row);
            render(row, '');
            document.addEventListener('mousedown', outside, true);
        },
        toggle: function (el) {
            var row = rowOf(el), input = row.querySelector('.ts-text');
            if (pop && pop.row === row) input.blur(); else input.focus();
        },
        filter: function (el) { if (pop && pop.row === rowOf(el)) render(pop.row, el.value.trim()); },
        close: close,
        tips: function (on) {
            if (on && !tipsOn) Object.keys(tipClosed).forEach(function (k) { delete tipClosed[k]; });
            tipsOn = !!on;
            if (window.__tsTipObs) window.__tsTipObs.disconnect();
            if (window.__tsTipDown) document.removeEventListener('pointerdown', window.__tsTipDown, true);
            if (on) {
                var queued = 0;
                window.__tsTipObs = new MutationObserver(function () {
                    if (queued) return;
                    queued = requestAnimationFrame(function () { queued = 0; drawTips(); });
                });
                window.__tsTipObs.observe(document.body, { childList: true, subtree: true });
                window.__tsTipDown = function (e) {
                    if (!e.target.closest || !e.target.closest('nav')) return;
                    window.__tsTipHold = Date.now();
                    document.querySelectorAll('.ts-tip').forEach(function (b) { b.remove(); });
                };
                document.addEventListener('pointerdown', window.__tsTipDown, true);
            }
            clearInterval(window.__tsTipTimer);
            window.__tsTipTimer = on ? setInterval(drawTips, 400) : 0;
            drawTips();
        },
        auto: function (btn) {
            var S = window.TStudio, out = btn.closest('.ts-auto').querySelector('.ts-auto-out');
            var input = document.querySelector('.ts-field[data-key="bg"] .ts-text');
            var url = (input && input.value.trim()) || (S && S.defaultBg ? S.defaultBg() : '');
            auto.send = function (o) { out.value = JSON.stringify(o); out.dispatchEvent(new Event('change')); };
            auto.btn = btn;
            if (!url) return auto.send({ error: 'none' });
            if (VIDEO.test(url)) return auto.send({ error: 'video' });
            if (auto.url !== url) { auto.url = url; auto.n = 0; }
            btn.disabled = true;
            btn.querySelector('span').textContent = 'Matching...';
            sample(url, true);
        },
        palette: function (data) { sample(data, false); },
        autoDone: function () {
            if (!auto.btn) return;
            auto.btn.disabled = false;
            auto.btn.querySelector('span').textContent = 'Automatic';
        },
        frame: function (btn) {
            close();
            var S = window.TStudio, row = rowOf(btn), hidden = row.querySelector('.ts-frame');
            if (!S || !S.cfg) return;
            var url = row.querySelector('.ts-text').value.trim() || S.defaultBg();
            if (!url) return;
            var orig = {};
            ['zoom', 'ox', 'oy', 'fill', 'fillblur', 'tilt', 'tiltx', 'tilty', 'tiltz', 'tiltpower'].forEach(function (k) { orig[k] = S.cfg[k]; });
            var st = JSON.parse(JSON.stringify(orig)), video = VIDEO.test(url);
            var fw = 440, fh = Math.round(fw * innerHeight / innerWidth), r = 16 / 9, drag = null;
            if (fh > 300) { fw = Math.round(fw * 300 / fh); fh = 300; }
            var UNIT = { zoom: '%', fillblur: 'px', tiltpower: '' };
            var check = function (k, text, cls) { return '<label class="ts-check ' + cls + '"><input type="checkbox" data-k="' + k + '"><span>' + text + '</span></label>'; };
            var slider = function (k, low, high, step, title) {
                return '<input type="range" class="ts-range" data-k="' + k + '" min="' + low + '" max="' + high + '" step="' + step + '"' +
                    (title ? ' title="' + title + '"' : '') + '><span class="ts-num" data-n="' + k + '"></span>';
            };
            var ov = document.createElement('div');
            ov.className = 'ts-ov';
            ov.innerHTML = '<div class="ts-editor"><div class="ts-ed-title">Position background</div>' +
                '<div class="ts-ed-hint">Drag the image to move it. Scroll or use Zoom to resize. Tilt follows your mouse.</div>' +
                '<div class="ts-frame-box" style="width:' + fw + 'px;height:' + fh + 'px"><div class="ts-fill"></div>' +
                (video ? '<video class="ts-pic" muted loop autoplay playsinline></video>' : '<img class="ts-pic" draggable="false" alt="">') + '</div>' +
                '<div class="ts-ed-row"><span class="ts-ed-label">Zoom</span>' + slider('zoom', 30, 300, 5) + '</div>' +
                '<div class="ts-ed-row">' + check('fill', 'Blur fill', 'ts-ed-label') + slider('fillblur', 0, 60, 2) + '</div>' +
                '<div class="ts-ed-row">' + check('tilt', 'Tilt', 'ts-ed-label') + check('tiltx', 'X', 'ts-axis') + check('tilty', 'Y', 'ts-axis') +
                check('tiltz', 'Z', 'ts-axis') + slider('tiltpower', 1, 20, 1, 'Tilt strength') + '</div>' +
                '<div class="ts-dialog-actions"><button class="ts-btn" data-act="reset">Reset</button><span style="flex:1"></span>' +
                '<button class="ts-btn" data-act="cancel">Cancel</button><button class="ts-btn bg-primary text-primary-foreground" data-act="ok">Done</button></div></div>';
            document.body.appendChild(ov);
            var box = ov.querySelector('.ts-frame-box'), pic = ov.querySelector('.ts-pic'), fill = ov.querySelector('.ts-fill');
            var q = function (s) { return ov.querySelector(s); }, inputs = ov.querySelectorAll('[data-k]');
            pic.src = url;
            fill.style.backgroundImage = 'url(' + JSON.stringify(S.source ? S.source(url) : url) + ')';
            function draw() {
                if (pic.naturalWidth) r = pic.naturalWidth / pic.naturalHeight;
                else if (pic.videoWidth) r = pic.videoWidth / pic.videoHeight;
                var w = Math.max(fw, fh * r) * st.zoom / 100, h = w / r;
                pic.style.width = w + 'px';
                pic.style.height = h + 'px';
                pic.style.left = (fw / 2 - w / 2 + st.ox / 100 * fw) + 'px';
                pic.style.top = (fh / 2 - h / 2 + st.oy / 100 * fh) + 'px';
                fill.style.display = st.fill && !video ? 'block' : 'none';
                fill.style.filter = 'blur(' + (st.fillblur * fw / innerWidth).toFixed(1) + 'px)';
                var off = { fill: video, fillblur: !st.fill || video, tiltx: !st.tilt, tilty: !st.tilt, tiltz: !st.tilt, tiltpower: !st.tilt };
                inputs.forEach(function (el) {
                    var k = el.dataset.k;
                    if (el.type === 'checkbox') el.checked = st[k]; else el.value = st[k];
                    el.disabled = !!off[k];
                });
                ov.querySelectorAll('[data-n]').forEach(function (el) { el.textContent = st[el.dataset.n] + UNIT[el.dataset.n]; });
                S.live(JSON.parse(JSON.stringify(st)));
            }
            pic.onload = draw;
            pic.onloadedmetadata = draw;
            box.onpointerdown = function (e) { drag = { x: e.clientX, y: e.clientY, ox: st.ox, oy: st.oy }; box.setPointerCapture(e.pointerId); };
            box.onpointermove = function (e) {
                if (!drag) return;
                st.ox = clamp(Math.round(drag.ox + (e.clientX - drag.x) / fw * 100), -150, 150);
                st.oy = clamp(Math.round(drag.oy + (e.clientY - drag.y) / fh * 100), -150, 150);
                draw();
            };
            box.onpointerup = box.onpointercancel = function () { drag = null; };
            box.onwheel = function (e) { e.preventDefault(); st.zoom = clamp(Math.round(st.zoom * (e.deltaY < 0 ? 1.08 : 1 / 1.08)), 30, 300); draw(); };
            inputs.forEach(function (el) {
                var tick = el.type === 'checkbox';
                el[tick ? 'onchange' : 'oninput'] = function () { st[el.dataset.k] = tick ? el.checked : +el.value; draw(); };
            });
            function shut(keep) {
                document.removeEventListener('keydown', key, true);
                ov.remove();
                if (!keep) S.live(orig);
            }
            function done() {
                hidden.value = JSON.stringify(st);
                shut(true);
                hidden.dispatchEvent(new Event('change'));
            }
            function key(e) {
                if (!ov.isConnected) return document.removeEventListener('keydown', key, true);
                if (e.key === 'Escape') { e.preventDefault(); shut(false); }
                else if (e.key === 'Enter') { e.preventDefault(); done(); }
            }
            q('[data-act=reset]').onclick = function () { st.zoom = 100; st.ox = 0; st.oy = 0; draw(); };
            q('[data-act=cancel]').onclick = function () { shut(false); };
            q('[data-act=ok]').onclick = done;
            ov.onmousedown = function (e) { if (e.target === ov) shut(false); };
            document.addEventListener('keydown', key, true);
            draw();
        }
    };
    clearInterval(window.__tsKeepTimer);
})"""

    def prepare():
        evaluate_js(UI_JS + "(%s);TSField.tips(%s)" % (json.dumps(UI_CSS), json.dumps(cfg["tips"])))

    FIELD_HTML = (
        '<div class="ts-field" data-key="${data.key}" data-kind="${data.kind}" data-empty="${data.empty}" data-last="${data.value}" data-off="${data.off}">'
        '<span class="ts-label" title="${data.tip}">${data.label}</span><div class="ts-box">'
        '<input type="color" class="ts-swatch" value="${data.swatch}" oninput="TSField.pick(this)" onchange="TSField.pick(this);${on_change}">'
        '<input class="ts-text" value="${data.value}" title="${data.value}" placeholder="${data.hint}" spellcheck="false" autocomplete="off" '
        'onfocus="TSField.open(this)" oninput="TSField.filter(this)" onblur="TSField.close()" '
        'onkeydown="if(event.key===\'Enter\'||event.key===\'Escape\')this.blur()" onchange="if(TSField.text(this))${on_change}">'
        '<button class="ts-clear" title="Use default" onmousedown="event.preventDefault()" onclick="TSField.clear(this);${on_change}">&times;</button>'
        '<button class="ts-chev" title="Fonts" onmousedown="event.preventDefault();TSField.toggle(this)">'
        '<svg viewBox="0 0 16 16"><path d="M4 6l4 4 4-4" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round"/></svg>'
        '</button></div></div>')
    IMAGE_HTML = FIELD_HTML[:-len('</div></div>')] + (
        '<button class="ts-adjust" title="Position and zoom" onmousedown="event.preventDefault()" onclick="TSField.frame(this)">'
        '<svg viewBox="0 0 16 16"><path d="M8 1.5v13M1.5 8h13M8 1.5L6 3.5M8 1.5l2 2M8 14.5l-2-2M8 14.5l2-2M1.5 8l2-2M1.5 8l2 2M14.5 8l-2-2M14.5 8l-2 2" '
        'fill="none" stroke="currentColor" stroke-width="1.4" stroke-linecap="round" stroke-linejoin="round"/></svg></button>'
        '<input type="hidden" class="ts-frame" onchange="${on_frame}"></div></div>')
    RANGE_HTML = (
        '<div class="ts-field" data-key="${data.key}" data-kind="range" data-unit="${data.unit}">'
        '<span class="ts-label">${data.label}</span><div class="ts-box">'
        '<input type="range" class="ts-range" min="${data.low}" max="${data.high}" step="${data.step}" value="${data.value}" '
        'oninput="TSField.slide(this)" onchange="${on_change}">'
        '<span class="ts-num">${data.value}${data.unit}</span></div></div>')

    AUTO_HTML = (
        '<div class="ts-auto"><button title="Put every color back to Nighty\'s own" '
        'onclick="var o=this.parentNode.querySelector(\'.ts-auto-out\');o.value=\'{&quot;reset&quot;:true}\';o.dispatchEvent(new Event(\'change\'))">'
        '<svg viewBox="0 0 16 16"><path d="M3.5 8a4.5 4.5 0 1 0 1.4-3.3M3.5 2.5v2.6h2.6" fill="none" stroke="currentColor" stroke-width="1.4" '
        'stroke-linecap="round" stroke-linejoin="round"/></svg><span>Reset</span></button>'
        '<button title="Match the colors to your background" onclick="TSField.auto(this)">'
        '<svg viewBox="0 0 16 16"><path d="M3 13l7-7M9.5 2.5v2M8.5 3.5h2M13 5v2M12 6h2M12.5 10.5v2M11.5 11.5h2" fill="none" '
        'stroke="currentColor" stroke-width="1.4" stroke-linecap="round"/></svg><span>Automatic</span></button>'
        '<input type="hidden" class="ts-auto-out" onchange="${on_auto}"></div>')

    SCROLL_HTML = FIELD_HTML[:-len('</div></div>')] + (
        '<button class="ts-eye" title="Show or hide the scrollbar" onmousedown="event.preventDefault()" onclick="TSField.hideBar(this)">'
        '<svg viewBox="0 0 16 16"><path class="ts-eye-on" d="M1.5 8s2.4-4.5 6.5-4.5S14.5 8 14.5 8 12.1 12.5 8 12.5 1.5 8 1.5 8z" fill="none" stroke="currentColor" stroke-width="1.3"/>'
        '<circle class="ts-eye-on" cx="8" cy="8" r="2" fill="currentColor"/><path class="ts-eye-off" d="M2.5 2.5l11 11" stroke="currentColor" stroke-width="1.4" stroke-linecap="round"/></svg></button>'
        '<input type="hidden" class="ts-hide" onchange="${on_hide}"></div></div>')

    DIALOG_CSS = """
.ts-dialog{width:min(400px,calc(100vw - 32px));box-sizing:border-box;display:flex;flex-direction:column;gap:12px;padding:16px;border-radius:var(--heroui-radius-large,14px);border:1px solid color-mix(in srgb,var(--ts-border,#314158) 60%,transparent);background:color-mix(in srgb,var(--ts-surface,#314158) 30%,transparent);-webkit-backdrop-filter:blur(12px);backdrop-filter:blur(12px);box-shadow:0 25px 50px -12px rgba(0,0,0,.25);color:hsl(var(--heroui-foreground))}
.ts-dialog-title{font-size:16px;font-weight:600;color:hsl(var(--heroui-foreground) / .9)}
.ts-dialog-text{font-size:var(--heroui-font-size-small,14px);color:hsl(var(--heroui-foreground) / .6)}
.ts-box{display:flex;align-items:center;height:44px;box-sizing:border-box;padding:0 10px;border-radius:var(--heroui-radius-medium,12px);border:1px solid #4556812e;background:#1b25398f}
.ts-box:focus-within{border-color:hsl(var(--heroui-primary) / .7);background:#1b2539cc}
.ts-text{flex:1;min-width:0;height:100%;padding:0;border:0;outline:0;background:none;color:hsl(var(--heroui-foreground) / .92);font:inherit;font-size:15px;line-height:1.4}
.ts-dialog-actions{display:flex;justify-content:flex-end;gap:8px;margin-top:4px}
.ts-btn{height:36px;padding:0 16px;border:0;border-radius:var(--heroui-radius-medium,12px);font:inherit;font-size:var(--heroui-font-size-small,14px);cursor:pointer}
.ts-btn[data-act="cancel"]{background:#1b25398f;border:1px solid #4556812e;color:hsl(var(--heroui-foreground))}
.ts-ok{--c:var(--ts-accent,hsl(var(--heroui-primary)))}
.ts-danger{--c:var(--ts-danger,hsl(var(--heroui-danger)))}
.ts-ok,.ts-danger{background:var(--c);color:oklch(from var(--c) calc((.66 - l) * 1000) 0 h)}
.ts-btn:hover{filter:brightness(1.15)}
.ts-btn:disabled{opacity:.5;cursor:default;filter:none}
"""
    DIALOG_JS = r"""
var ok = nk.$('[data-act="ok"]'), input = nk.$('input');
function done() {
    if (ok.disabled) return;
    nk.call('ok', input ? input.value.trim() : '');
    nk.close();
}
if (input) {
    input.addEventListener('input', function () { ok.disabled = !input.value.trim(); });
    ok.disabled = !input.value.trim();
}
nk.$('[data-act="cancel"]').onclick = function () { nk.close(); };
ok.onclick = done;
nk.root.addEventListener('keydown', function (e) { if (e.key === 'Enter') { e.preventDefault(); done(); } });
if (input) { input.focus(); input.select(); } else ok.focus();
"""

    def dialog(on_ok, kind, title, confirm, text="", value="", danger=False):
        def ts_dialog_ok(value=None):
            on_ok(value if isinstance(value, str) else "")

        box = '<div class="ts-box"><input class="ts-text" maxlength="40" spellcheck="false" value="%s"></div>' % nk_esc(value) if kind == "name" else ""
        html = ('<div class="ts-dialog" data-kind="%s"><div class="ts-dialog-title">%s</div><div class="ts-dialog-text">%s</div>%s'
                '<div class="ts-dialog-actions"><button class="ts-btn" data-act="cancel">Cancel</button>'
                '<button class="ts-btn %s" data-act="ok">%s</button></div></div>') % (
            kind, nk_esc(title), nk_esc(text), box, "ts-danger" if danger else "ts-ok", nk_esc(confirm))
        nk_popup("customui_dialog", html, css=DIALOG_CSS, js=DIALOG_JS, on={"ok": ts_dialog_ok})

    def say(title, text, kind="SUCCESS"):
        tab.toast(type=kind, title=title, description=text.replace("'", "’").replace("\\", "/"))

    def field_props(key):
        if key in RANGES:
            return {"value": cfg[key]}
        value = cfg[key] or ""
        props = {"value": value,"swatch": value if HEX.fullmatch(value) else "#000000", "empty": "0" if value else "1"}
        props["off"] = "1" if key == "scrollbar" and not cfg["scrolls"] else "0"
        return props

    views = {}

    def fill(html, view, props):
        for k, v in props.items():
            html = html.replace("${data.%s}" % k, nk_esc(v))
        return re.sub(r"\$\{on_(\w+)\}", lambda m: "NK.call('%s','%s',this.value)" % (view, m.group(1)), html)

    def html_of(key):
        html, props = views[key]
        props.update(field_props(key))
        return fill(html, "customui_" + key, props)

    def show(key):
        nk_set("customui_" + key, html=html_of(key))

    def show_colors():
        for key in COLOR_KEYS:
            show(key)

    def show_all():
        for key in views:
            show(key)
        for key in toggles:
            toggles[key].checked = cfg[key]

    def commit():
        refresh()
        save()

    def changer(key):
        def on_change(value=None, *_):
            value, old = (value or "").strip(), cfg[key]
            if key in RANGES:
                try:
                    cfg[key] = num(float(value), RANGES[key][2], RANGES[key][3], old)
                except ValueError:
                    pass
            else:
                cfg[key] = valid(key, value) or old if value else None
            if cfg[key] != old:
                commit()
            show(key)
        return on_change

    def switcher(key):
        def handler(checked=False, *_):
            toggles[key].checked = bool(checked)
            cfg[key] = bool(checked)
            commit()
        handler.__name__ = "ts_switch_" + key
        return handler

    def profile_items():
        names = sorted(cfg["profiles"], key=str.lower)
        return [{"id": NONE, "title": "Select a profile" if names else "No saved profiles"}] + [{"id": n, "title": n} for n in names]

    def show_profiles():
        profile_select.items = profile_items()
        profile_select.selected_items = [cfg["active_profile"] or NONE]

    def ts_pick_profile(selected=None, *_):
        name = selected[0] if selected else None
        if name in cfg["profiles"]:
            cfg.update(cfg["profiles"][name])
            cfg["active_profile"] = name
            commit()
            show_all()
        profile_select.selected_items = [cfg["active_profile"] or NONE]

    def ts_save_profile(*_):
        dialog(saved, kind="name", title="Save / Create Profile",
               text="Type a new name to create a profile, or keep this name to update it.",
               value=cfg["active_profile"] or "", confirm="Save")

    def saved(name):
        name = name.strip()[:40]
        if not name or name == NONE:
            return
        cfg["profiles"][name] = {k: cfg[k] for k in SETTINGS}
        cfg["active_profile"] = name
        save()
        show_profiles()
        say("Saved", "Profile " + name + " saved.")

    def ts_delete_profile(*_):
        name = cfg["active_profile"]
        if not name:
            say("No profile", "Select a profile to delete first.", "ERROR")
            return

        def deleted(_):
            cfg["profiles"].pop(name, None)
            cfg["active_profile"] = None
            save()
            show_profiles()
            say("Deleted", "Profile " + name + " deleted.")

        dialog(deleted, kind="confirm", title="Delete " + name + "?", confirm="Delete", danger=True,
               text="The saved profile is removed. Your current theme stays as it is.")

    def ts_reset_theme(*_):
        def reset(_):
            cfg.update(clean({}))
            cfg["active_profile"] = None
            commit()
            show_profiles()
            show_all()

        dialog(reset, kind="confirm", title="Reset to default?", confirm="Reset", danger=True,
               text="Everything goes back to Nighty's default look. Saved profiles are kept.")

    def ts_reset_colors(*_):
        def reset(_):
            for key in COLOR_KEYS:
                cfg[key] = None
            commit()
            show_colors()

        dialog(reset, kind="confirm", title="Reset colors?", confirm="Reset", danger=True,
               text="All nine colors go back to Nighty's own. Everything else stays as it is.")

    def download(url):
        import urllib.request
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
            with urllib.request.urlopen(req, timeout=15) as resp:
                kind = resp.headers.get_content_type()
                body = resp.read(12 * 1024 * 1024 + 1)
            if kind.startswith("image/") and len(body) <= 12 * 1024 * 1024:
                return "data:%s;base64,%s" % (kind, base64.b64encode(body).decode("ascii"))
            print("Custom UI: that link is not an image under 12 MB (%s)" % kind)
        except Exception as e:
            print("Custom UI: the background could not be downloaded (%s)" % e)
        return ""

    def ts_image(url=None, *_):
        if url != cfg["bg"] or not str(url).startswith("http"):
            return

        def work():
            print("Custom UI: the page could not load the background, downloading it instead")
            evaluate_js("window.TStudio&&TStudio.image(%s,%s)" % (json.dumps(url), json.dumps(download(url))))

        threading.Thread(target=work, daemon=True).start()

    callback_store.register(ts_image)

    def auto_done():
        evaluate_js("window.TSField && TSField.autoDone()")

    def ts_auto(value=None, *_):
        data = parse(value)
        if data.get("reset") is True:
            ts_reset_colors()
            return
        colors = data.get("colors")
        if isinstance(colors, dict):
            for key in COLOR_KEYS:
                cfg[key] = valid(key, str(colors.get(key, ""))) or cfg[key]
            commit()
            show_colors()
            auto_done()
            variant = data.get("variant") if isinstance(data.get("variant"), int) else 1
            say("Palette %d" % variant, "Colors now follow your background. Click Automatic again for another mix.")
            return
        url = data.get("fetch")
        if isinstance(url, str) and URL.fullmatch(url) and url.startswith("http"):
            data_url = download(url)
            if data_url:
                evaluate_js("TSField.palette(%s)" % json.dumps(data_url))
                return
        auto_done()
        reason = {"video": "Automatic works with images, not videos.", "none": "Add a background image first."}
        say("Couldn't match colors", reason.get(data.get("error"), "The background image couldn't be read."), "ERROR")

    def ts_hide(value=None, *_):
        cfg["scrolls"] = value != "1"
        commit()
        show("scrollbar")

    def ts_frame(value=None, *_):
        data = parse(value)
        if not data:
            return
        for key, (low, high, _) in FRAME.items():
            cfg[key] = num(data.get(key), low, high, cfg[key])
        for key in FLAGS:
            if isinstance(data.get(key), bool):
                cfg[key] = data[key]
        commit()

    def add_field(card, key, label, **extra):
        if key in RANGES:
            html, props = RANGE_HTML, dict(zip(("key", "label", "low", "high", "step", "unit"), RANGES[key][:6]))
        else:
            kind, hint = {t[0]: t[2:] for t in TEXTS}.get(key, ("color", "Default"))
            html = {"bg": IMAGE_HTML, "scrollbar": SCROLL_HTML}.get(key, FIELD_HTML)
            props = {"key": key, "label": label, "kind": kind, "hint": hint, "tip": TIPS[key]}
        views[key] = (html, props)
        nk_view(card, "customui_" + key, html=html_of(key), mode="plain", on=dict(extra, change=changer(key)))

    def add_card(title):
        card = columns.create_card(height="auto", width="auto", gap=3)
        card.create_ui_element(UI.Text, content=title, size="lg", weight="bold")
        return card

    tab = Tab(name="Custom UI", title="Custom UI", icon="palette")
    columns = tab.create_container(type="columns", gap=4)

    color_card = add_card("Colors")
    nk_view(color_card, "customui_auto", html=fill(AUTO_HTML, "customui_auto", {}), mode="plain", on={"auto": ts_auto})
    for key, label in COLORS:
        add_field(color_card, key, label, **({"hide": ts_hide} if key == "scrollbar" else {}))

    look_card = add_card("Look")
    add_field(look_card, "bg", "Image", frame=ts_frame)
    add_field(look_card, "font", "Font")
    for spec in SLIDERS:
        add_field(look_card, spec[0], spec[1])
    toggles = {}
    for start in range(0, len(SWITCHES), 2):
        group = look_card.create_group(type="columns", gap=4, full_width=True)
        for key, label in SWITCHES[start:start + 2]:
            toggles[key] = group.create_ui_element(UI.Toggle, label=label, checked=cfg[key], onChange=switcher(key))

    profile_card = add_card("Profiles")
    profile_card.create_ui_element(UI.Text, content="Changes apply as you make them. Empty fields keep Nighty's own look.", size="sm")
    profile_select = profile_card.create_ui_element(
        UI.Select, label="Saved profiles", items=profile_items(), selected_items=[cfg["active_profile"] or NONE],
        disabled_items=[NONE], mode="single", full_width=True, onChange=ts_pick_profile)
    profile_card.create_ui_element(UI.Button, label="Save / Create Profile", variant="cta", full_width=True, onClick=ts_save_profile)
    profile_card.create_ui_element(UI.Button, label="Delete Profile", color="danger", full_width=True, onClick=ts_delete_profile)
    profile_card.create_ui_element(UI.Button, label="Reset to Default", variant="bordered", full_width=True, onClick=ts_reset_theme)

    def push_tips():
        evaluate_js("window.TSField && TSField.tips(%s)" % json.dumps(cfg["tips"]))

    def ts_tips(checked=False, *_):
        tips_toggle.checked = cfg["tips"] = bool(checked)
        save()
        push_tips()

    tips_toggle = profile_card.create_ui_element(UI.Toggle, label="Tooltips", checked=cfg["tips"], onChange=ts_tips)

    apply()
    tab.render()
    prepare()
    apply()
    if brought or imported:
        names = (" Profiles: " + ", ".join(imported) + ".") if imported else ""
        say("Imported from CustomUITheme", "Your Pyro theme was brought over. Some newer options start at their defaults." + names)

    listeners = getattr(socketio, "_event_registry", {}).get(("connect", None))
    if listeners:
        listeners[:] = [fn for fn in listeners if getattr(fn, "__name__", "") != "ts_connect"]

    @socketio.on("connect")
    def ts_connect(*_):
        ts_revive_ui()

    def ts_revive_ui(*_):
        nk_boot()
        prepare()
        apply()
        return True

    callback_store.register(ts_revive_ui)
    alive = object()
    callback_store._ts_alive = alive
    enabled = Path(getScriptsPath()).parent / "misc" / "scripts.json"

    def own_file(path):
        try:
            with open(str(path), encoding="utf-8", errors="ignore") as fh:
                head = fh.read(600)
        except OSError:
            return False
        return 'name="Custom UI"' in head and "def CustomUI():" in head

    mine = {path.stem.lower() for path in Path(getScriptsPath()).glob("*.py") if own_file(path)}
    CHECK = (
        "(function(){var W=window,d=document;try{if(W.NK&&W.TStudio&&W.TSField&&d.getElementById('ts-layer')&&d.getElementById('ts-ui')){W.NK.scan();W.__tsTries=0;return}}catch(e){}"
        "var t=Date.now(),k=W.__tsTries||0;if(W.__tsRevive&&t-W.__tsRevive<Math.min(60000,6000*Math.pow(2,Math.max(0,k-1))))return;"
        "var api=W.pywebview&&W.pywebview.api;if(!api||typeof api.customCallback!=='function')return;W.__tsRevive=t;W.__tsTries=k+1;"
        "try{Promise.resolve(api.customCallback('ts_revive_ui')).catch(function(){})}catch(e){}})()")

    def current():
        return getattr(callback_store, "_ts_alive", None) is alive

    def still_on():
        try:
            names = json.loads(enabled.read_text(encoding="utf-8")).get("enabled", [])
        except Exception:
            return True
        return not mine or any(isinstance(n, str) and n.lower() in mine for n in names)

    def recover():
        while blocked[0] and current():
            time.sleep(5)
            data = read(1)
            if data is None:
                continue
            new = from_raw(data)
            new["pyro_seen"] = data.get("pyro_seen") if isinstance(data.get("pyro_seen"), list) else []
            cfg.clear()
            cfg.update(new)
            blocked[0] = False
            refresh()
            show_all()
            show_profiles()
            tips_toggle.checked = cfg["tips"]
            push_tips()
            say("Settings loaded", "Your Custom UI settings are back.")

    if blocked[0]:
        say("Settings busy", "Another program is using your Custom UI settings file. They load by themselves once it is free.", "ERROR")
        threading.Thread(target=recover, name="CustomUI-recover", daemon=True).start()

    def watch():
        tick = 0
        stamp = None
        while True:
            time.sleep(0.25)
            if not current():
                return
            try:
                now = enabled.stat().st_mtime
            except OSError:
                now = stamp
            if now != stamp:
                stamp = now
                if not still_on():
                    try:
                        evaluate_js("window.TStudio&&TStudio.off()")
                    except Exception:
                        pass
                    return
            tick += 1
            if tick % 12:
                continue
            try:
                evaluate_js(CHECK)
            except Exception:
                pass

    threading.Thread(target=watch, name="CustomUI-watch", daemon=True).start()


CustomUI()
