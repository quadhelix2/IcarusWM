/*
 * IcarusWM — full single-file version with icarus.c integrated
 *
 * Build:
 *   gcc -O2 -Wall -Wextra main.c -o icaruswm \
 *       $(pkg-config --cflags freetype2 fontconfig xft x11 xinerama xrender) \
 *       $(pkg-config --libs   freetype2 fontconfig xft x11 xinerama xrender)
 *
 * Structure:
 *   [1] Headers and types
 *   [2] icarus_* forward declarations
 *   [3] Baseline functions (draw_frame / update_bar / manage / ipc_handle / reload_all)
 *   [4] #include "icarus.c"   (Xft rendering, rules, scratchpads, extended IPC)
 *   [5] main()
 */

#define _GNU_SOURCE

#include <X11/Xlib.h>
#include <X11/Xatom.h>
#include <X11/Xutil.h>
#include <X11/keysym.h>
#include <X11/cursorfont.h>
#include <X11/extensions/Xinerama.h>
#include <X11/Xft/Xft.h>
#include <X11/extensions/Xrender.h>
#include <fontconfig/fontconfig.h>

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <stdarg.h>
#include <unistd.h>
#include <signal.h>
#include <errno.h>
#include <ctype.h>
#include <fcntl.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <sys/select.h>
#include <sys/wait.h>
#include <sys/stat.h>

/* ------------------------------------------------------------------ */
/* Constants                                                          */
/* ------------------------------------------------------------------ */

#define MAX_MONITORS   8
#define NTAGS          9
#define TAG_W          28
#define TITLE_H        18
#define MAX_CLIENTS    512

#define CLIENT_MASK    (PropertyChangeMask | StructureNotifyMask | \
EnterWindowMask | FocusChangeMask)
#define FRAME_MASK     (ExposureMask | ButtonPressMask | EnterWindowMask)
#define ROOT_MASK      (SubstructureRedirectMask | SubstructureNotifyMask | \
ButtonPressMask | PropertyChangeMask | StructureNotifyMask)

/* ------------------------------------------------------------------ */
/* Types                                                              */
/* ------------------------------------------------------------------ */

typedef struct Client Client;
struct Client {
    Window  win;
    Window  frame;
    int     x, y, w, h;
    int     fw, fh;
    int     tag;
    int     mon;
    int     floating;
    int     fullscreen;
    char    title[256];
    Client *next;
};

typedef struct Monitor {
    int     x, y, w, h;
    int     index;
    int     curtag;
    int     bar_h;
    Window  barwin;
    Client *clients;
} Monitor;

typedef struct Config {
    char          terminal[256];
    char          autostart[512];
    int           bar_height;
    int           border_width;
    unsigned long border_focus;
    unsigned long border_normal;
    unsigned long bar_bg;
    unsigned long bar_fg;
    int           live_reload;
    unsigned int  modkey;

    /* Distinguish "not set" from "explicitly set to black" */
    int           has_border_focus;
    int           has_border_normal;
    int           has_bar_bg;
    int           has_bar_fg;
} Config;

/* ------------------------------------------------------------------ */
/* Global variables                                                   */
/* ------------------------------------------------------------------ */

static Display *dpy;
static Window   root;
static int      screen;
static int      running = 1;
static int      wm_error = 0;
static Window   wm_check_win = None;

static Atom atom_net_supported;
static Atom atom_net_supporting_wm_check;
static Atom atom_net_wm_name;
static Atom atom_utf8_string;
static Atom atom_net_active_window;
static Atom atom_net_client_list;
static Atom atom_net_client_list_stacking;
static Atom atom_net_number_of_desktops;
static Atom atom_net_current_desktop;
static Atom atom_net_desktop_names;
static Atom atom_net_wm_state;
static Atom atom_net_wm_state_fullscreen;
static Atom atom_net_wm_window_type;
static Atom atom_net_wm_window_type_dock;
static Atom atom_net_wm_window_type_desktop;
static Atom atom_net_wm_window_type_dialog;
static Atom atom_net_wm_strut_partial;
static Atom atom_net_workarea;
static Atom atom_net_close_window;
static Atom atom_net_request_frame_extents;
static Atom atom_wm_protocols;
static Atom atom_wm_delete_window;
static Atom atom_wm_state;

static Monitor monitors[MAX_MONITORS];
static int     nmonitors = 0;
static int     selmon = 0;
static Client *focused = NULL;

static Config config;
static char   config_path[512];

static XFontStruct *font;
static GC            gc;

static int  ipc_fd = -1;
static char ipc_path[256];
static int  no_ipc = 0;

/* Cursor */
static Cursor icarus_cursor = None;

/* Super-key tap detection */
static Time super_press_time = 0;
static Bool super_pressed = False;

/* ------------------------------------------------------------------ */
/* icarus_* forward declarations (defined later in icarus.c)          */
/* ------------------------------------------------------------------ */

static void  icarus_init(void);
static void  icarus_load_config(const char *path);
static void  icarus_draw_frame(Client *c);
static void  icarus_update_bar(Monitor *m);
static void  icarus_apply_rules(Client *c);
static int   icarus_ipc_command(const char *cmd, int cfd);

/* ------------------------------------------------------------------ */
/* Baseline function forward declarations                             */
/* ------------------------------------------------------------------ */

static void arrange(void);
static void tile(Monitor *m);
static void update_client_list(void);
static void update_active_window(void);
static void update_current_desktop(void);
static void set_focus(Client *c);
static void grab_keys(void);
static void ungrab_keys(void);
static void load_config(const char *path);
static void reload_all(void);

/* ------------------------------------------------------------------ */
/* Error handling                                                     */
/* ------------------------------------------------------------------ */

static int
xerror(Display *d, XErrorEvent *e)
{
    if (e->error_code == BadAccess) {
        wm_error = 1;
        return 0;
    }

    /*
     * Windows can disappear between asynchronous events and synchronous
     * queries. A window manager must tolerate BadWindow/BadDrawable/
     * BadMatch/BadValue, otherwise a transient race can make the WM
     * exit or print excessive noise.
     */
    if (e->error_code == BadWindow || e->error_code == BadDrawable ||
        e->error_code == BadMatch || e->error_code == BadValue)
        return 0;

    char buf[128];
    XGetErrorText(d, e->error_code, buf, sizeof(buf));
    fprintf(stderr, "icaruswm: X error: %s (request %d, minor %d)\n",
            buf, e->request_code, e->minor_code);
    return 0;
}

static void
sig_handler(int sig)
{
    (void)sig;
    running = 0;
}

/* ------------------------------------------------------------------ */
/* Helper functions                                                   */
/* ------------------------------------------------------------------ */

static int
int_sqrt_ceil(int n)
{
    int c = 1;
    while (c * c < n) c++;
    return c;
}

static void
spawn(const char *cmd)
{
    if (!cmd || !*cmd) return;

    pid_t pid = fork();
    if (pid == 0) {
        setsid();
        execl("/bin/sh", "sh", "-c", cmd, (char *)NULL);
        _exit(127);
    }
}

/*
 * Color parsing. ok distinguishes "parse failed" from "successfully
 * parsed as black". This matters: explicitly setting
 * border_focus = "#000000" must not be overwritten by the default.
 */
static unsigned long
parse_color_checked(const char *s, int *ok)
{
    if (ok) *ok = 0;
    if (!s || !*s) return BlackPixel(dpy, screen);

    XColor c;
    Colormap cmap = DefaultColormap(dpy, screen);
    if (XParseColor(dpy, cmap, s, &c) && XAllocColor(dpy, cmap, &c)) {
        if (ok) *ok = 1;
        return c.pixel;
    }

    return BlackPixel(dpy, screen);
}

static unsigned long
parse_color(const char *s)
{
    return parse_color_checked(s, NULL);
}

static char *
trim(char *s)
{
    while (isspace((unsigned char)*s)) s++;
    char *e = s + strlen(s);
    while (e > s && isspace((unsigned char)e[-1])) *--e = '\0';
    return s;
}

static void
strip_quotes(char *s)
{
    size_t n = strlen(s);
    if (n >= 2 && ((s[0] == '"' && s[n-1] == '"') ||
        (s[0] == '\'' && s[n-1] == '\''))) {
        memmove(s, s + 1, n - 2);
    s[n - 2] = '\0';
        }
}

/* ------------------------------------------------------------------ */
/* Atoms                                                              */
/* ------------------------------------------------------------------ */

static void
init_atoms(void)
{
    atom_net_supported              = XInternAtom(dpy, "_NET_SUPPORTED", False);
    atom_net_supporting_wm_check    = XInternAtom(dpy, "_NET_SUPPORTING_WM_CHECK", False);
    atom_net_wm_name                = XInternAtom(dpy, "_NET_WM_NAME", False);
    atom_utf8_string                = XInternAtom(dpy, "UTF8_STRING", False);
    atom_net_active_window          = XInternAtom(dpy, "_NET_ACTIVE_WINDOW", False);
    atom_net_client_list            = XInternAtom(dpy, "_NET_CLIENT_LIST", False);
    atom_net_client_list_stacking   = XInternAtom(dpy, "_NET_CLIENT_LIST_STACKING", False);
    atom_net_number_of_desktops     = XInternAtom(dpy, "_NET_NUMBER_OF_DESKTOPS", False);
    atom_net_current_desktop        = XInternAtom(dpy, "_NET_CURRENT_DESKTOP", False);
    atom_net_desktop_names          = XInternAtom(dpy, "_NET_DESKTOP_NAMES", False);
    atom_net_wm_state               = XInternAtom(dpy, "_NET_WM_STATE", False);
    atom_net_wm_state_fullscreen    = XInternAtom(dpy, "_NET_WM_STATE_FULLSCREEN", False);
    atom_net_wm_window_type         = XInternAtom(dpy, "_NET_WM_WINDOW_TYPE", False);
    atom_net_wm_window_type_dock    = XInternAtom(dpy, "_NET_WM_WINDOW_TYPE_DOCK", False);
    atom_net_wm_window_type_desktop = XInternAtom(dpy, "_NET_WM_WINDOW_TYPE_DESKTOP", False);
    atom_net_wm_window_type_dialog  = XInternAtom(dpy, "_NET_WM_WINDOW_TYPE_DIALOG", False);
    atom_net_wm_strut_partial       = XInternAtom(dpy, "_NET_WM_STRUT_PARTIAL", False);
    atom_net_workarea               = XInternAtom(dpy, "_NET_WORKAREA", False);
    atom_net_close_window           = XInternAtom(dpy, "_NET_CLOSE_WINDOW", False);
    atom_net_request_frame_extents  = XInternAtom(dpy, "_NET_REQUEST_FRAME_EXTENTS", False);
    atom_wm_protocols               = XInternAtom(dpy, "WM_PROTOCOLS", False);
    atom_wm_delete_window           = XInternAtom(dpy, "WM_DELETE_WINDOW", False);
    atom_wm_state                   = XInternAtom(dpy, "WM_STATE", False);
}

/* ------------------------------------------------------------------ */
/* Configuration parsing (baseline; icarus.c handles font/rules/      */
/* scratchpad/status command)                                         */
/* ------------------------------------------------------------------ */

static unsigned int
parse_modkey(const char *s)
{
    if (!strcasecmp(s, "Mod1") || !strcasecmp(s, "Alt"))  return Mod1Mask;
    if (!strcasecmp(s, "Mod2"))                          return Mod2Mask;
    if (!strcasecmp(s, "Mod3"))                          return Mod3Mask;
    if (!strcasecmp(s, "Mod4") || !strcasecmp(s, "Super")) return Mod4Mask;
    if (!strcasecmp(s, "Mod5"))                          return Mod5Mask;
    return Mod4Mask;
}

static void
config_defaults(void)
{
    memset(&config, 0, sizeof(config));
    snprintf(config.terminal, sizeof(config.terminal), "xterm");
    config.autostart[0]   = '\0';
    config.bar_height     = 22;
    config.border_width   = 2;
    config.border_focus   = 0;
    config.border_normal  = 0;
    config.bar_bg         = 0;
    config.bar_fg         = 0;
    config.live_reload    = 1;
    config.modkey         = Mod4Mask;
}

/*
 * FIX: Previously load_config() returned directly if the config file
 * was missing, so default colors were never initialized and the whole
 * screen/bar/title area was black. This must now be called
 * unconditionally after load_config().
 */
static void
config_defaults_colors(void)
{
    if (!dpy)
        return;

    if (!config.has_border_focus)
        config.border_focus = parse_color("#4a90d9");
    if (!config.has_border_normal)
        config.border_normal = parse_color("#333333");
    if (!config.has_bar_bg)
        config.bar_bg = parse_color("#1e1e1e");
    if (!config.has_bar_fg)
        config.bar_fg = parse_color("#cccccc");
}

static void
load_config(const char *path)
{
    FILE *f = fopen(path, "r");
    if (!f) return;

    char line[1024];
    while (fgets(line, sizeof(line), f)) {
        char *p = trim(line);
        if (*p == '#' || *p == '\0') continue;

        char *eq = strchr(p, '=');
        if (!eq) continue;
        *eq = '\0';

        char *key = trim(p);
        char *val = trim(eq + 1);
        strip_quotes(val);

        if (!strcmp(key, "terminal")) {
            snprintf(config.terminal, sizeof(config.terminal), "%s", val);
        } else if (!strcmp(key, "autostart")) {
            snprintf(config.autostart, sizeof(config.autostart), "%s", val);
        } else if (!strcmp(key, "bar_height")) {
            int v = atoi(val);
            if (v >= 12 && v <= 80) config.bar_height = v;
        } else if (!strcmp(key, "border_width")) {
            int v = atoi(val);
            if (v >= 0 && v <= 16) config.border_width = v;
        } else if (!strcmp(key, "border_focus")) {
            int ok = 0;
            unsigned long col = parse_color_checked(val, &ok);
            if (ok) {
                config.border_focus = col;
                config.has_border_focus = 1;
            }
        } else if (!strcmp(key, "border_normal")) {
            int ok = 0;
            unsigned long col = parse_color_checked(val, &ok);
            if (ok) {
                config.border_normal = col;
                config.has_border_normal = 1;
            }
        } else if (!strcmp(key, "bar_bg")) {
            int ok = 0;
            unsigned long col = parse_color_checked(val, &ok);
            if (ok) {
                config.bar_bg = col;
                config.has_bar_bg = 1;
            }
        } else if (!strcmp(key, "bar_fg")) {
            int ok = 0;
            unsigned long col = parse_color_checked(val, &ok);
            if (ok) {
                config.bar_fg = col;
                config.has_bar_fg = 1;
            }
        } else if (!strcmp(key, "live_reload")) {
            config.live_reload = (!strcmp(val, "true") || !strcmp(val, "1") ||
            !strcmp(val, "yes"));
        } else if (!strcmp(key, "modkey")) {
            config.modkey = parse_modkey(val);
        }
    }

    fclose(f);
}

static void
reload_all(void)
{
    load_config(config_path);
    config_defaults_colors();      /* FIX: missing config must still get colors */
    icarus_load_config(config_path);

    icarus_init();                 /* reload Xft font and colors */

    ungrab_keys();
    grab_keys();

    for (int i = 0; i < nmonitors; i++) {
        monitors[i].bar_h = config.bar_height;
        XMoveResizeWindow(dpy, monitors[i].barwin,
                          monitors[i].x, monitors[i].y,
                          monitors[i].w, monitors[i].bar_h);
        icarus_update_bar(&monitors[i]);
    }

    for (int i = 0; i < nmonitors; i++)
        for (Client *c = monitors[i].clients; c; c = c->next)
            XSetWindowBorderWidth(dpy, c->frame, config.border_width);

    arrange();
    if (focused) icarus_draw_frame(focused);
}

/* ------------------------------------------------------------------ */
/* Monitor discovery (Xinerama, fallback to single screen)            */
/* ------------------------------------------------------------------ */

static void
scan_monitors(void)
{
    nmonitors = 0;

    if (XineramaIsActive(dpy)) {
        int n = 0;
        XineramaScreenInfo *info = XineramaQueryScreens(dpy, &n);
        if (info) {
            for (int i = 0; i < n && nmonitors < MAX_MONITORS; i++) {
                Monitor *m = &monitors[nmonitors];
                memset(m, 0, sizeof(*m));
                m->x = info[i].x_org;
                m->y = info[i].y_org;
                m->w = info[i].width;
                m->h = info[i].height;
                m->index = nmonitors;
                m->curtag = 0;
                nmonitors++;
            }
            XFree(info);
        }
    }

    if (nmonitors == 0) {
        Monitor *m = &monitors[0];
        memset(m, 0, sizeof(*m));
        m->x = 0;
        m->y = 0;
        m->w = DisplayWidth(dpy, screen);
        m->h = DisplayHeight(dpy, screen);
        m->index = 0;
        m->curtag = 0;
        nmonitors = 1;
    }

    selmon = 0;
}

/* ------------------------------------------------------------------ */
/* Drawing initialization (Xlib fallback font; Xft handled by         */
/* icarus_init)                                                       */
/* ------------------------------------------------------------------ */

static void
init_drawing(void)
{
    font = XLoadQueryFont(dpy, "fixed");
    if (!font)
        font = XLoadQueryFont(dpy, "9x15");

    gc = XCreateGC(dpy, root, 0, NULL);
    if (font)
        XSetFont(dpy, gc, font->fid);
}

/* ------------------------------------------------------------------ */
/* Baseline draw_frame / update_bar — delegated to icarus.c           */
/* ------------------------------------------------------------------ */

static void
draw_frame(Client *c)
{
    icarus_draw_frame(c);
}

static void
update_bar(Monitor *m)
{
    icarus_update_bar(m);
}

/* ------------------------------------------------------------------ */
/* Create top bar (structure retained; drawing handled by             */
/* icarus_update_bar)                                                 */
/* ------------------------------------------------------------------ */

static void
create_bars(void)
{
    for (int i = 0; i < nmonitors; i++) {
        Monitor *m = &monitors[i];
        m->bar_h = config.bar_height;

        XSetWindowAttributes wa;
        memset(&wa, 0, sizeof(wa));
        wa.override_redirect = True;
        wa.background_pixel  = config.bar_bg;
        wa.event_mask        = ExposureMask | ButtonPressMask;
        wa.cursor            = icarus_cursor;

        m->barwin = XCreateWindow(dpy, root,
                                  m->x, m->y, m->w, m->bar_h, 0,
                                  CopyFromParent, InputOutput, CopyFromParent,
                                  CWOverrideRedirect | CWBackPixel | CWEventMask | CWCursor,
                                  &wa);
        XMapRaised(dpy, m->barwin);

        XChangeProperty(dpy, m->barwin, atom_net_wm_window_type,
                        XA_ATOM, 32, PropModeReplace,
                        (unsigned char *)&atom_net_wm_window_type_dock, 1);

        long strut[12] = {0};
        strut[2] = m->bar_h;
        strut[8] = m->x;
        strut[9] = m->x + m->w - 1;
        XChangeProperty(dpy, m->barwin, atom_net_wm_strut_partial,
                        XA_CARDINAL, 32, PropModeReplace,
                        (unsigned char *)strut, 12);

        icarus_update_bar(m);
    }
}

/* ------------------------------------------------------------------ */
/* Client helper functions                                            */
/* ------------------------------------------------------------------ */

static Client *
find_client(Window w)
{
    for (int i = 0; i < nmonitors; i++) {
        for (Client *c = monitors[i].clients; c; c = c->next) {
            if (c->win == w || c->frame == w)
                return c;
        }
    }
    return NULL;
}

static int
visible(Client *c, Monitor *m)
{
    return c->mon == m->index && c->tag == m->curtag;
}

static Client *
first_visible(Monitor *m)
{
    for (Client *c = m->clients; c; c = c->next)
        if (visible(c, m))
            return c;
    return NULL;
}

static void
get_title(Window w, char *buf, size_t n)
{
    Atom type; int fmt; unsigned long nitems, after;
    unsigned char *data = NULL;

    if (XGetWindowProperty(dpy, w, atom_net_wm_name, 0, 256, False,
        atom_utf8_string, &type, &fmt, &nitems, &after,
        &data) == Success && data) {
        snprintf(buf, n, "%s", (char *)data);
    XFree(data);
    return;
        }

        if (XGetWindowProperty(dpy, w, XA_WM_NAME, 0, 256, False,
            XA_STRING, &type, &fmt, &nitems, &after,
            &data) == Success && data) {
            snprintf(buf, n, "%s", (char *)data);
        XFree(data);
        return;
            }

            snprintf(buf, n, "(untitled)");
}

static void
set_focus(Client *c)
{
    Client *prev = focused;

    if (!c) {
        focused = NULL;
        if (prev) icarus_draw_frame(prev);
        update_active_window();
        return;
    }

    focused = c;
    XSetInputFocus(dpy, c->win, RevertToPointerRoot, CurrentTime);

    if (prev && prev != c) icarus_draw_frame(prev);
    icarus_draw_frame(c);
    icarus_update_bar(&monitors[c->mon]);
    update_active_window();
}

static void
kill_client(Client *c)
{
    if (!c) return;

    Atom *protocols = NULL;
    int n = 0;
    int supports_delete = 0;

    if (XGetWMProtocols(dpy, c->win, &protocols, &n)) {
        for (int i = 0; i < n; i++) {
            if (protocols[i] == atom_wm_delete_window) {
                supports_delete = 1;
                break;
            }
        }
        XFree(protocols);
    }

    if (supports_delete) {
        XEvent ev;
        memset(&ev, 0, sizeof(ev));
        ev.type = ClientMessage;
        ev.xclient.window = c->win;
        ev.xclient.message_type = atom_wm_protocols;
        ev.xclient.format = 32;
        ev.xclient.data.l[0] = (long)atom_wm_delete_window;
        ev.xclient.data.l[1] = CurrentTime;
        XSendEvent(dpy, c->win, False, NoEventMask, &ev);
    } else {
        XKillClient(dpy, c->win);
    }
}

static void
unmanage_window(Window w)
{
    Client *c = find_client(w);
    if (!c) return;

    Client **pp = &monitors[c->mon].clients;
    while (*pp && *pp != c) pp = &(*pp)->next;
    if (*pp) *pp = c->next;

    if (focused == c) focused = NULL;

    /*
     * ICCCM: when the window manager exits or unmanages a client, it
     * should reparent the client back to root. Otherwise the client
     * window may be destroyed along with the frame.
     */
    XReparentWindow(dpy, c->win, root, c->x, c->y);
    XRemoveFromSaveSet(dpy, c->win);
    if (c->frame) XDestroyWindow(dpy, c->frame);

    free(c);

    arrange();
    update_client_list();

    if (!focused) {
        Client *f = first_visible(&monitors[selmon]);
        if (f) set_focus(f);
    }
}

/* ------------------------------------------------------------------ */
/* Tiling layout                                                      */
/* ------------------------------------------------------------------ */

static void
tile(Monitor *m)
{
    int n = 0;
    for (Client *c = m->clients; c; c = c->next)
        if (visible(c, m) && !c->floating)
            n++;

    int cols = n > 0 ? int_sqrt_ceil(n) : 1;
    if (cols < 1) cols = 1;

    int rows = n > 0 ? (n + cols - 1) / cols : 1;
    if (rows < 1) rows = 1;

    int area_x = m->x;
    int area_y = m->y + m->bar_h;
    int area_w = m->w;
    int area_h = m->h - m->bar_h;

    int cw = 1, ch = 1;
    if (area_w > 0 && area_h > 0) {
        cw = area_w / cols;
        ch = area_h / rows;
        if (cw < 1) cw = 1;
        if (ch < 1) ch = 1;
    }

    int i = 0;

    for (Client *c = m->clients; c; c = c->next) {
        if (!visible(c, m)) {
            XUnmapWindow(dpy, c->frame);
            continue;
        }

        if (c->fullscreen) {
            XMoveResizeWindow(dpy, c->frame, m->x, m->y,
                              m->w - 2 * config.border_width,
                              m->h - 2 * config.border_width);
            c->fw = m->w - 2 * config.border_width;
            c->fh = m->h - 2 * config.border_width;

            XMoveResizeWindow(dpy, c->win, 0, TITLE_H,
                              c->fw, c->fh - TITLE_H);
            c->x = m->x;
            c->y = m->y;
            c->w = c->fw;
            c->h = c->fh - TITLE_H;

            XMapWindow(dpy, c->frame);
            icarus_draw_frame(c);
            i++;
            continue;
        }

        /*
         * FIX: Previously the floating flag was set but tile() ignored
         * it completely, so all dialogs and float-rule windows were
         * still forcibly tiled. Here, floating clients keep their own
         * geometry, clamped to the monitor work area.
         */
        if (c->floating) {
            int fw = c->fw > 1 ? c->fw : 320;
            int fh = c->fh > 1 ? c->fh : 240;
            int x = c->x;
            int y = c->y;

            if (area_w > 0 && fw > area_w) fw = area_w;
            if (area_h > 0 && fh > area_h) fh = area_h;

            if (x < area_x) x = area_x;
            if (y < area_y) y = area_y;

            if (area_w > 0 && x + fw > area_x + area_w)
                x = area_x + area_w - fw;
            if (area_h > 0 && y + fh > area_y + area_h)
                y = area_y + area_h - fh;

            if (x < area_x) x = area_x;
            if (y < area_y) y = area_y;

            XMoveResizeWindow(dpy, c->frame, x, y, fw, fh);
            c->x = x;
            c->y = y;
            c->fw = fw;
            c->fh = fh;

            XMoveResizeWindow(dpy, c->win, 0, TITLE_H,
                              fw, fh - TITLE_H);
            c->w = fw;
            c->h = fh - TITLE_H;

            XMapWindow(dpy, c->frame);
            icarus_draw_frame(c);
            continue;
        }

        int col = i % cols;
        int row = i / cols;

        int x = area_x + col * cw;
        int y = area_y + row * ch;

        int fw = cw - 2 * config.border_width;
        int fh = ch - 2 * config.border_width;
        if (fw < 1) fw = 1;
        if (fh < 1) fh = 1;

        XMoveResizeWindow(dpy, c->frame, x, y, fw, fh);
        c->fw = fw;
        c->fh = fh;

        XMoveResizeWindow(dpy, c->win, 0, TITLE_H, fw, fh - TITLE_H);
        c->x = x;
        c->y = y;
        c->w = fw;
        c->h = fh - TITLE_H;

        XMapWindow(dpy, c->frame);
        icarus_draw_frame(c);
        i++;
    }
}

static void
arrange(void)
{
    for (int i = 0; i < nmonitors; i++)
        tile(&monitors[i]);

    if (!focused) {
        for (int i = 0; i < nmonitors && !focused; i++) {
            Client *f = first_visible(&monitors[i]);
            if (f) set_focus(f);
        }
    }

    for (int i = 0; i < nmonitors; i++)
        icarus_update_bar(&monitors[i]);
}

/* ------------------------------------------------------------------ */
/* EWMH updates                                                       */
/* ------------------------------------------------------------------ */

static void
update_client_list(void)
{
    Window list[MAX_CLIENTS];
    int n = 0;

    for (int i = 0; i < nmonitors; i++)
        for (Client *c = monitors[i].clients; c && n < MAX_CLIENTS; c = c->next)
            list[n++] = c->win;

    XChangeProperty(dpy, root, atom_net_client_list,
                    XA_WINDOW, 32, PropModeReplace,
                    (unsigned char *)list, n);
    XChangeProperty(dpy, root, atom_net_client_list_stacking,
                    XA_WINDOW, 32, PropModeReplace,
                    (unsigned char *)list, n);
}

static void
update_active_window(void)
{
    Window w = focused ? focused->win : None;
    XChangeProperty(dpy, root, atom_net_active_window,
                    XA_WINDOW, 32, PropModeReplace,
                    (unsigned char *)&w, 1);
}

static void
update_current_desktop(void)
{
    long d = (selmon >= 0 && selmon < nmonitors)
    ? monitors[selmon].curtag
    : 0;
    XChangeProperty(dpy, root, atom_net_current_desktop,
                    XA_CARDINAL, 32, PropModeReplace,
                    (unsigned char *)&d, 1);
}

static void
set_ewmh_support(void)
{
    Atom supported[] = {
        atom_net_supported,
        atom_net_supporting_wm_check,
        atom_net_wm_name,
        atom_net_active_window,
        atom_net_client_list,
        atom_net_client_list_stacking,
        atom_net_number_of_desktops,
        atom_net_current_desktop,
        atom_net_desktop_names,
        atom_net_wm_state,
        atom_net_wm_state_fullscreen,
        atom_net_wm_window_type,
        atom_net_wm_window_type_dock,
        atom_net_wm_window_type_desktop,
        atom_net_wm_window_type_dialog,
        atom_net_wm_strut_partial,
        atom_net_workarea,
        atom_net_close_window,
        atom_net_request_frame_extents,
        atom_wm_protocols,
        atom_wm_delete_window,
        atom_wm_state
    };

    XChangeProperty(dpy, root, atom_net_supported,
                    XA_ATOM, 32, PropModeReplace,
                    (unsigned char *)supported,
                    (int)(sizeof(supported) / sizeof(supported[0])));

    if (wm_check_win)
        XDestroyWindow(dpy, wm_check_win);

    wm_check_win = XCreateSimpleWindow(dpy, root, -10, -10, 1, 1, 0, 0, 0);

    /*
     * _NET_SUPPORTING_WM_CHECK window should be override-redirect to
     * avoid being treated as a normal client by other/subsequent window
     * managers.
     */
    XSetWindowAttributes wa;
    memset(&wa, 0, sizeof(wa));
    wa.override_redirect = True;
    XChangeWindowAttributes(dpy, wm_check_win, CWOverrideRedirect, &wa);

    XChangeProperty(dpy, root, atom_net_supporting_wm_check,
                    XA_WINDOW, 32, PropModeReplace,
                    (unsigned char *)&wm_check_win, 1);
    XChangeProperty(dpy, wm_check_win, atom_net_supporting_wm_check,
                    XA_WINDOW, 32, PropModeReplace,
                    (unsigned char *)&wm_check_win, 1);

    const char *name = "IcarusWM";
    XChangeProperty(dpy, wm_check_win, atom_net_wm_name,
                    atom_utf8_string, 8, PropModeReplace,
                    (unsigned char *)name, (int)strlen(name));

    long nd = NTAGS;
    XChangeProperty(dpy, root, atom_net_number_of_desktops,
                    XA_CARDINAL, 32, PropModeReplace,
                    (unsigned char *)&nd, 1);

    char names[NTAGS * 2];
    int off = 0;
    for (int i = 0; i < NTAGS; i++) {
        names[off++] = (char)('1' + i);
        names[off++] = '\0';
    }
    XChangeProperty(dpy, root, atom_net_desktop_names,
                    atom_utf8_string, 8, PropModeReplace,
                    (unsigned char *)names, off);

    update_current_desktop();
    update_active_window();
    update_client_list();
}

/* ------------------------------------------------------------------ */
/* Workspace / focus                                                  */
/* ------------------------------------------------------------------ */

static void
view_tag(int tag)
{
    if (tag < 0 || tag >= NTAGS) return;
    if (selmon < 0 || selmon >= nmonitors) selmon = 0;

    monitors[selmon].curtag = tag;
    arrange();
    update_current_desktop();

    Client *f = first_visible(&monitors[selmon]);
    set_focus(f);
}

static void
move_to_tag(int tag)
{
    if (!focused || tag < 0 || tag >= NTAGS) return;

    focused->tag = tag;
    arrange();

    Client *f = first_visible(&monitors[focused->mon]);
    set_focus(f);
}

static void
focus_next(int dir)
{
    if (selmon < 0 || selmon >= nmonitors) return;

    Monitor *m = &monitors[selmon];
    Client *list[MAX_CLIENTS];
    int n = 0;

    for (Client *c = m->clients; c && n < MAX_CLIENTS; c = c->next)
        if (visible(c, m))
            list[n++] = c;

    if (n == 0) return;

    int idx = 0;
    if (focused) {
        for (int i = 0; i < n; i++) {
            if (list[i] == focused) {
                idx = i;
                break;
            }
        }
    }

    idx = (idx + dir + n) % n;
    set_focus(list[idx]);
}

static void
toggle_fullscreen(Client *c)
{
    if (!c) return;

    c->fullscreen = !c->fullscreen;

    if (c->fullscreen) {
        Atom state = atom_net_wm_state_fullscreen;
        XChangeProperty(dpy, c->win, atom_net_wm_state,
                        XA_ATOM, 32, PropModeReplace,
                        (unsigned char *)&state, 1);
    } else {
        XChangeProperty(dpy, c->win, atom_net_wm_state,
                        XA_ATOM, 32, PropModeReplace,
                        (unsigned char *)NULL, 0);
    }

    arrange();
}

/* ------------------------------------------------------------------ */
/* Key bindings                                                       */
/* ------------------------------------------------------------------ */

static void
grab_keys(void)
{
    unsigned int lockmasks[] = { 0, LockMask, Mod2Mask, LockMask | Mod2Mask };
    unsigned int mods[] = { config.modkey, config.modkey | ShiftMask };

    KeySym syms[64];
    int nsyms = 0;

    syms[nsyms++] = XK_Return;
    syms[nsyms++] = XK_q;
    syms[nsyms++] = XK_j;
    syms[nsyms++] = XK_k;
    syms[nsyms++] = XK_f;
    syms[nsyms++] = XK_r;
    syms[nsyms++] = XK_Tab;
    for (int t = 0; t < NTAGS; t++)
        syms[nsyms++] = (KeySym)(XK_1 + t);
    for (int t = 0; t < NTAGS; t++)
        syms[nsyms++] = (KeySym)(XK_1 + t);

    for (int mi = 0; mi < 2; mi++) {
        int count = (mi == 0) ? (7 + NTAGS) : (1 + NTAGS);
        int start = (mi == 0) ? 0 : (7 + NTAGS);

        for (int k = 0; k < count; k++) {
            KeyCode code = XKeysymToKeycode(dpy, syms[start + k]);
            if (!code) continue;
            for (unsigned int lm = 0; lm < 4; lm++)
                XGrabKey(dpy, code, mods[mi] | lockmasks[lm], root,
                         True, GrabModeAsync, GrabModeAsync);
        }
    }

    /*
     * Grab Super_L and Super_R with no modifiers so we can detect a
     * lone Super tap. Other Super+key combinations still work because
     * they are grabbed separately with Mod4Mask.
     */
    KeyCode super_l = XKeysymToKeycode(dpy, XK_Super_L);
    KeyCode super_r = XKeysymToKeycode(dpy, XK_Super_R);

    if (super_l) {
        for (unsigned int lm = 0; lm < 4; lm++)
            XGrabKey(dpy, super_l, lockmasks[lm], root,
                     True, GrabModeAsync, GrabModeAsync);
    }
    if (super_r) {
        for (unsigned int lm = 0; lm < 4; lm++)
            XGrabKey(dpy, super_r, lockmasks[lm], root,
                     True, GrabModeAsync, GrabModeAsync);
    }
}

static void
ungrab_keys(void)
{
    unsigned int lockmasks[] = { 0, LockMask, Mod2Mask, LockMask | Mod2Mask };
    unsigned int mods[] = { config.modkey, config.modkey | ShiftMask };

    KeySym syms[64];
    int nsyms = 0;

    syms[nsyms++] = XK_Return;
    syms[nsyms++] = XK_q;
    syms[nsyms++] = XK_j;
    syms[nsyms++] = XK_k;
    syms[nsyms++] = XK_f;
    syms[nsyms++] = XK_r;
    syms[nsyms++] = XK_Tab;
    for (int t = 0; t < NTAGS; t++)
        syms[nsyms++] = (KeySym)(XK_1 + t);
    for (int t = 0; t < NTAGS; t++)
        syms[nsyms++] = (KeySym)(XK_1 + t);

    for (int mi = 0; mi < 2; mi++) {
        int count = (mi == 0) ? (7 + NTAGS) : (1 + NTAGS);
        int start = (mi == 0) ? 0 : (7 + NTAGS);

        for (int k = 0; k < count; k++) {
            KeyCode code = XKeysymToKeycode(dpy, syms[start + k]);
            if (!code) continue;
            for (unsigned int lm = 0; lm < 4; lm++)
                XUngrabKey(dpy, code, mods[mi] | lockmasks[lm], root);
        }
    }

    KeyCode super_l = XKeysymToKeycode(dpy, XK_Super_L);
    KeyCode super_r = XKeysymToKeycode(dpy, XK_Super_R);

    if (super_l) {
        for (unsigned int lm = 0; lm < 4; lm++)
            XUngrabKey(dpy, super_l, lockmasks[lm], root);
    }
    if (super_r) {
        for (unsigned int lm = 0; lm < 4; lm++)
            XUngrabKey(dpy, super_r, lockmasks[lm], root);
    }
}

static void
handle_keypress(XKeyEvent *ev)
{
    KeySym ks = XLookupKeysym(ev, 0);
    unsigned int st = ev->state & ~(LockMask | Mod2Mask);

    /*
     * Detect a lone Super tap. If Super is pressed and no other key is
     * pressed before release, we spawn dmenu. Other Super+key combos
     * still work because they carry Mod4Mask and are handled below.
     */
    if ((ks == XK_Super_L || ks == XK_Super_R) && st == 0) {
        super_pressed = True;
        super_press_time = ev->time;
        return;
    }

    if (st == config.modkey) {
        if (ks == XK_Return) {
            spawn(config.terminal);
        } else if (ks == XK_q) {
            kill_client(focused);
        } else if (ks == XK_j) {
            focus_next(1);
        } else if (ks == XK_k) {
            focus_next(-1);
        } else if (ks == XK_f) {
            toggle_fullscreen(focused);
        } else if (ks == XK_r) {
            reload_all();
        } else if (ks == XK_Tab) {
            focus_next(1);
        } else if (ks >= XK_1 && ks <= XK_9) {
            view_tag((int)(ks - XK_1));
        }
    } else if (st == (config.modkey | ShiftMask)) {
        if (ks == XK_q) {
            running = 0;
        } else if (ks >= XK_1 && ks <= XK_9) {
            move_to_tag((int)(ks - XK_1));
        }
    }
}

static void
handle_keyrelease(XKeyEvent *ev)
{
    KeySym ks = XLookupKeysym(ev, 0);

    if (ks != XK_Super_L && ks != XK_Super_R)
        return;

    if (!super_pressed)
        return;

    super_pressed = False;

    /*
     * If the Super key was released within a short time and no other
     * key was pressed while it was held, treat it as a launcher tap.
     */
    if (ev->time - super_press_time < 200) {
        spawn("dmenu_run");
    }
}

/* ------------------------------------------------------------------ */
/* IPC                                                                */
/* ------------------------------------------------------------------ */

static void
ipc_path_init(void)
{
    const char *rt = getenv("XDG_RUNTIME_DIR");
    if (rt && *rt)
        snprintf(ipc_path, sizeof(ipc_path), "%s/icaruswm.sock", rt);
    else
        snprintf(ipc_path, sizeof(ipc_path), "/tmp/icaruswm-%d.sock",
                 (int)getuid());
}

static int
ipc_send(const char *cmd)
{
    int fd = socket(AF_UNIX, SOCK_STREAM, 0);
    if (fd < 0) return -1;

    struct sockaddr_un addr;
    memset(&addr, 0, sizeof(addr));
    addr.sun_family = AF_UNIX;
    strncpy(addr.sun_path, ipc_path, sizeof(addr.sun_path) - 1);

    if (connect(fd, (struct sockaddr *)&addr, sizeof(addr)) < 0) {
        close(fd);
        return -1;
    }

    size_t len = strlen(cmd);
    if (write(fd, cmd, len) < 0 || write(fd, "\n", 1) < 0) {
        close(fd);
        return -1;
    }

    char buf[256];
    (void)read(fd, buf, sizeof(buf));
    close(fd);
    return 0;
}

static void
ipc_init(void)
{
    if (no_ipc || !config.live_reload) return;

    ipc_fd = socket(AF_UNIX, SOCK_STREAM, 0);
    if (ipc_fd < 0) return;

    struct sockaddr_un addr;
    memset(&addr, 0, sizeof(addr));
    addr.sun_family = AF_UNIX;
    strncpy(addr.sun_path, ipc_path, sizeof(addr.sun_path) - 1);

    unlink(ipc_path);

    if (bind(ipc_fd, (struct sockaddr *)&addr, sizeof(addr)) < 0) {
        fprintf(stderr, "icaruswm: cannot bind IPC socket %s: %s\n",
                ipc_path, strerror(errno));
        close(ipc_fd);
        ipc_fd = -1;
        return;
    }

    chmod(ipc_path, 0600);
    listen(ipc_fd, 5);
    fcntl(ipc_fd, F_SETFL, O_NONBLOCK);
}

static void
ipc_handle(void)
{
    int cfd = accept(ipc_fd, NULL, NULL);
    if (cfd < 0) return;

    char buf[512];
    ssize_t n = read(cfd, buf, sizeof(buf) - 1);
    if (n > 0) {
        buf[n] = '\0';
        char *nl = strchr(buf, '\n');
        if (nl) *nl = '\0';

        /* icarus.c extended commands take precedence */
        if (icarus_ipc_command(buf, cfd)) {
            close(cfd);
            return;
        }

        if (!strcmp(buf, "reload")) {
            reload_all();
            (void)write(cfd, "reloaded\n", 9);
        } else if (!strcmp(buf, "quit")) {
            (void)write(cfd, "bye\n", 4);
            running = 0;
        } else if (!strncmp(buf, "view ", 5)) {
            int t = atoi(buf + 5) - 1;
            if (t >= 0 && t < NTAGS) view_tag(t);
            (void)write(cfd, "ok\n", 3);
        } else if (!strncmp(buf, "spawn ", 6)) {
            spawn(buf + 6);
            (void)write(cfd, "ok\n", 3);
        } else {
            (void)write(cfd, "unknown\n", 8);
        }
    }

    close(cfd);
}

/* ------------------------------------------------------------------ */
/* Window management events                                           */
/* ------------------------------------------------------------------ */

static void
create_frame(Client *c)
{
    XSetWindowAttributes wa;
    memset(&wa, 0, sizeof(wa));
    wa.background_pixel = config.border_normal;
    wa.border_pixel     = config.border_normal;
    wa.event_mask       = FRAME_MASK;
    wa.cursor           = icarus_cursor;

    c->frame = XCreateWindow(dpy, root,
                             0, 0, 100, 100,
                             config.border_width,
                             CopyFromParent, InputOutput, CopyFromParent,
                             CWBackPixel | CWBorderPixel | CWEventMask | CWCursor,
                             &wa);
    c->fw = 100;
    c->fh = 100;
}

static int
window_is_type(Window w, Atom type)
{
    Atom actual; int fmt; unsigned long n, after;
    unsigned char *data = NULL;
    int found = 0;

    if (XGetWindowProperty(dpy, w, atom_net_wm_window_type,
        0, 16, False, XA_ATOM,
        &actual, &fmt, &n, &after, &data) == Success && data) {
        Atom *atoms = (Atom *)data;
    for (unsigned long i = 0; i < n; i++) {
        if (atoms[i] == type) {
            found = 1;
            break;
        }
    }
    XFree(data);
        }

        return found;
}

static void
manage(Window w)
{
    XWindowAttributes wa;
    if (!XGetWindowAttributes(dpy, w, &wa)) return;
    if (wa.override_redirect) return;

    /*
     * Prevent duplicate handling of the same MapRequest.
     * Chromium/StumpWM/KWin all explicitly ignore MapRequests for
     * already-managed windows.
     */
    if (find_client(w))
        return;

    if (window_is_type(w, atom_net_wm_window_type_dock) ||
        window_is_type(w, atom_net_wm_window_type_desktop)) {
        XMapWindow(dpy, w);
    return;
        }

        Client *c = calloc(1, sizeof(Client));
        if (!c) return;

        c->win = w;
    c->mon = (selmon >= 0 && selmon < nmonitors) ? selmon : 0;
    c->tag = monitors[c->mon].curtag;
    c->floating = window_is_type(w, atom_net_wm_window_type_dialog);
    c->fullscreen = 0;

    get_title(w, c->title, sizeof(c->title));
    create_frame(c);

    XSetWindowBorderWidth(dpy, c->win, 0);
    XSelectInput(dpy, c->win, CLIENT_MASK);
    XAddToSaveSet(dpy, c->win);
    XReparentWindow(dpy, c->win, c->frame, 0, TITLE_H);
    XMapWindow(dpy, c->win);
    XMapWindow(dpy, c->frame);

    c->next = monitors[c->mon].clients;
    monitors[c->mon].clients = c;

    icarus_apply_rules(c);

    /*
     * If a rule moved the new client to another tag, it is now
     * invisible. Do not call XSetInputFocus() on it, otherwise the X
     * server returns BadMatch (window not viewable) and focused points
     * at an invisible client.
     */
    arrange();

    if (visible(c, &monitors[c->mon])) {
        set_focus(c);
    } else {
        Client *f = first_visible(&monitors[c->mon]);
        set_focus(f);
    }

    update_client_list();
}

static void
handle_configure_request(XConfigureRequestEvent *ev)
{
    Client *c = find_client(ev->window);

    if (c && !c->floating && !c->fullscreen) {
        XConfigureEvent cn;
        memset(&cn, 0, sizeof(cn));
        cn.type = ConfigureNotify;
        cn.display = dpy;
        cn.event = ev->window;
        cn.window = ev->window;
        cn.x = c->x;
        cn.y = c->y;
        cn.width = c->w;
        cn.height = c->h;
        cn.border_width = 0;
        cn.above = None;
        cn.override_redirect = False;
        XSendEvent(dpy, ev->window, False, StructureNotifyMask, (XEvent *)&cn);
        return;
    }

    XWindowChanges wc;
    wc.x = ev->x;
    wc.y = ev->y;
    wc.width = ev->width;
    wc.height = ev->height;
    wc.border_width = ev->border_width;
    wc.sibling = ev->above;
    wc.stack_mode = ev->detail;
    XConfigureWindow(dpy, ev->window, ev->value_mask, &wc);
}

static void
handle_client_message(XClientMessageEvent *ev)
{
    if (ev->message_type == atom_net_current_desktop) {
        int t = (int)ev->data.l[0];
        if (t >= 0 && t < NTAGS) view_tag(t);
    } else if (ev->message_type == atom_net_active_window) {
        Client *c = find_client(ev->window);
        if (c) {
            if (c->mon != selmon) {
                selmon = c->mon;
                icarus_update_bar(&monitors[selmon]);
            }

            /*
             * EWMH activation requests may come from another workspace.
             * Switch to the client's tag first to avoid calling
             * XSetInputFocus on a not-viewable window.
             */
            if (monitors[c->mon].curtag != c->tag)
                view_tag(c->tag);

            set_focus(c);
        }
    } else if (ev->message_type == atom_net_close_window) {
        Client *c = find_client(ev->window);
        if (c) kill_client(c);
    } else if (ev->message_type == atom_net_wm_state) {
        if (ev->data.l[1] == (long)atom_net_wm_state_fullscreen ||
            ev->data.l[2] == (long)atom_net_wm_state_fullscreen) {
            Client *c = find_client(ev->window);
        if (c) toggle_fullscreen(c);
            }
    } else if (ev->message_type == atom_net_request_frame_extents) {
        Client *c = find_client(ev->window);
        if (c) {
            long ext[4] = {
                config.border_width,
                config.border_width,
                config.border_width + TITLE_H,
                config.border_width
            };
            XChangeProperty(dpy, c->win, atom_net_request_frame_extents,
                            XA_CARDINAL, 32, PropModeReplace,
                            (unsigned char *)ext, 4);
        }
    }
}

static void
handle_event(XEvent *ev)
{
    Client *c;

    switch (ev->type) {
        case MapRequest:
            manage(ev->xmaprequest.window);
            break;

        case ConfigureRequest:
            handle_configure_request(&ev->xconfigurerequest);
            break;

        case UnmapNotify:
            if (ev->xunmap.event == ev->xunmap.window) {
                c = find_client(ev->xunmap.window);
                if (c && !c->fullscreen)
                    unmanage_window(ev->xunmap.window);
            }
            break;

        case DestroyNotify:
            unmanage_window(ev->xdestroywindow.window);
            break;

        case ClientMessage:
            handle_client_message(&ev->xclient);
            break;

        case KeyPress:
            handle_keypress(&ev->xkey);
            break;

        case KeyRelease:
            handle_keyrelease(&ev->xkey);
            break;

        case ButtonPress:
            if (ev->xbutton.window == root) {
                for (int i = 0; i < nmonitors; i++) {
                    Monitor *m = &monitors[i];
                    if (ev->xbutton.x_root >= m->x &&
                        ev->xbutton.x_root < m->x + m->w &&
                        ev->xbutton.y_root >= m->y &&
                        ev->xbutton.y_root < m->y + m->h) {
                        selmon = i;
                    icarus_update_bar(m);
                    break;
                        }
                }
            } else {
                for (int i = 0; i < nmonitors; i++) {
                    Monitor *m = &monitors[i];
                    if (ev->xbutton.window == m->barwin) {
                        int relx = ev->xbutton.x;
                        int tag = relx / TAG_W;
                        if (tag >= 0 && tag < NTAGS) {
                            selmon = i;
                            view_tag(tag);
                        }
                        break;
                    }
                }
            }
            break;

        case EnterNotify:
            if (ev->xcrossing.detail != NotifyInferior) {
                c = find_client(ev->xcrossing.window);
                if (c && c != focused) {
                    selmon = c->mon;
                    set_focus(c);
                }
            }
            break;

        case Expose:
            if (ev->xexpose.count == 0) {
                for (int i = 0; i < nmonitors; i++) {
                    Monitor *m = &monitors[i];
                    if (ev->xexpose.window == m->barwin)
                        icarus_update_bar(m);
                }

                c = find_client(ev->xexpose.window);
                if (c)
                    icarus_draw_frame(c);
            }
            break;

        case PropertyNotify:
            if (ev->xproperty.atom == atom_net_wm_name ||
                ev->xproperty.atom == XA_WM_NAME) {
                c = find_client(ev->xproperty.window);
            if (c) {
                get_title(c->win, c->title, sizeof(c->title));
                icarus_draw_frame(c);
                icarus_update_bar(&monitors[c->mon]);
            }
                }
                break;

        case MappingNotify:
            XRefreshKeyboardMapping(&ev->xmapping);
            break;

        default:
            break;
    }
}

/* ------------------------------------------------------------------ */
/* Main loop                                                          */
/* ------------------------------------------------------------------ */

static void
run_loop(void)
{
    int xfd = ConnectionNumber(dpy);

    while (running) {
        /*
         * FIX: Xlib buffers output requests. When the event loop uses
         * select(), it must explicitly flush before blocking. Otherwise
         * the server may never receive queued requests such as
         * create_bars()/view_tag(), and the screen stays black.
         *
         * Openbox/i3/X11 documentation use the same pattern: flush,
         * then wait on the fd.
         */
        XFlush(dpy);

        /*
         * First process events already queued in Xlib's input queue,
         * then enter select(). XPending() itself flushes, but the
         * explicit XFlush above makes the intent clear.
         */
        while (running && XPending(dpy)) {
            XEvent ev;
            XNextEvent(dpy, &ev);
            handle_event(&ev);
        }

        if (!running)
            break;

        fd_set fds;
        FD_ZERO(&fds);
        FD_SET(xfd, &fds);

        int maxfd = xfd;
        if (ipc_fd >= 0) {
            FD_SET(ipc_fd, &fds);
            if (ipc_fd > maxfd) maxfd = ipc_fd;
        }

        int r = select(maxfd + 1, &fds, NULL, NULL, NULL);
        if (r < 0) {
            if (errno == EINTR) continue;
            break;
        }

        if (FD_ISSET(xfd, &fds)) {
            while (XPending(dpy)) {
                XEvent ev;
                XNextEvent(dpy, &ev);
                handle_event(&ev);
            }
        }

        if (ipc_fd >= 0 && FD_ISSET(ipc_fd, &fds))
            ipc_handle();
    }
}

/*
 * Check whether another window manager is already running.
 *
 * FIX: The old version only checked whether the
 * _NET_SUPPORTING_WM_CHECK property existed. But after a WM crash, a
 * stale property pointing to a destroyed window may remain on root.
 * Now, following EWMH semantics, we also check whether the supporting
 * window itself still carries a _NET_SUPPORTING_WM_CHECK pointing to
 * itself.
 */
static int
wm_running(void)
{
    Atom type; int fmt; unsigned long n, after;
    unsigned char *data = NULL;
    int found = 0;

    if (XGetWindowProperty(dpy, root, atom_net_supporting_wm_check,
        0, 1, False, XA_WINDOW,
        &type, &fmt, &n, &after, &data) == Success && data) {
        if (type == XA_WINDOW && fmt == 32 && n == 1) {
            Window w = *(Window *)data;

            if (w) {
                Atom child_type; int child_fmt;
                unsigned long child_n, child_after;
                unsigned char *child_data = NULL;

                /*
                 * If the old WM's check window has been destroyed,
                 * this request generates BadWindow; xerror() ignores
                 * it and data remains NULL.
                 */
                if (XGetWindowProperty(dpy, w, atom_net_supporting_wm_check,
                    0, 1, False, XA_WINDOW,
                    &child_type, &child_fmt,
                    &child_n, &child_after,
                    &child_data) == Success && child_data) {
                    if (child_type == XA_WINDOW && child_fmt == 32 &&
                        child_n == 1) {
                        Window child_w = *(Window *)child_data;
                    if (child_w == w)
                        found = 1;
                        }
                        XFree(child_data);
                    }
            }
        }
        XFree(data);
        }

        return found;
}

static void
cleanup(void)
{
    ungrab_keys();

    /*
     * ICCCM requires the WM to return reparented clients to root on
     * exit. Otherwise client windows remain inside destroyed frames
     * and appear to "disappear".
     */
    for (int i = 0; i < nmonitors; i++) {
        Client *c = monitors[i].clients;
        while (c) {
            Client *next = c->next;

            if (c->frame) {
                XReparentWindow(dpy, c->win, root, c->x, c->y);
                XRemoveFromSaveSet(dpy, c->win);
                XDestroyWindow(dpy, c->frame);
            }

            free(c);
            c = next;
        }
        monitors[i].clients = NULL;
    }
    focused = NULL;

    /*
     * Delete the _NET_SUPPORTING_WM_CHECK property only if this WM
     * actually installed it. If startup failed because another WM had
     * already grabbed SubstructureRedirect, deleting the root property
     * would break the running WM.
     */
    if (dpy && root && wm_check_win) {
        XDeleteProperty(dpy, root, atom_net_supporting_wm_check);
        XDestroyWindow(dpy, wm_check_win);
        wm_check_win = None;
    }

    for (int i = 0; i < nmonitors; i++) {
        if (monitors[i].barwin) {
            XDestroyWindow(dpy, monitors[i].barwin);
            monitors[i].barwin = None;
        }
    }

    if (icarus_cursor != None) {
        XFreeCursor(dpy, icarus_cursor);
        icarus_cursor = None;
    }

    if (ipc_fd >= 0) {
        close(ipc_fd);
        unlink(ipc_path);
        ipc_fd = -1;
    }

    if (gc) {
        XFreeGC(dpy, gc);
        gc = NULL;
    }
    if (font) {
        XFreeFont(dpy, font);
        font = NULL;
    }
    if (dpy) {
        XCloseDisplay(dpy);
        dpy = NULL;
    }
}

static void
usage(const char *argv0)
{
    fprintf(stderr,
            "IcarusWM — X11 tiling window manager\n"
            "Usage: %s [options]\n"
            "  --config FILE   use FILE as config (default ~/.config/icaruswm/icarus.conf)\n"
            "  --replace       replace a running window manager\n"
            "  --reload        IPC: live-reload a running IcarusWM\n"
            "  --quit          IPC: quit a running IcarusWM\n"
            "  --no-ipc        disable the IPC socket\n"
            "  --version       print version\n"
            "  --help          this message\n",
            argv0);
}

/* ================================================================== */
/* icarus.c — integrated via #include                                 */
/* ================================================================== */

#include "icarus.c"

/* ================================================================== */
/* main                                                               */
/* ================================================================== */

int
main(int argc, char *argv[])
{
    int replace = 0;
    int ipc_client = 0;
    const char *config_arg = NULL;

    ipc_path_init();

    snprintf(config_path, sizeof(config_path), "%s/.config/icaruswm/icarus.conf",
             getenv("HOME") ? getenv("HOME") : ".");

    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--reload")) {
            ipc_client = 1;
        } else if (!strcmp(argv[i], "--quit")) {
            ipc_client = 2;
        } else if (!strcmp(argv[i], "--replace")) {
            replace = 1;
        } else if (!strcmp(argv[i], "--no-ipc")) {
            no_ipc = 1;
        } else if (!strcmp(argv[i], "--config") && i + 1 < argc) {
            config_arg = argv[++i];
        } else if (!strcmp(argv[i], "--version")) {
            printf("icaruswm 0.2.0\n");
            return 0;
        } else if (!strcmp(argv[i], "--help")) {
            usage(argv[0]);
            return 0;
        } else {
            fprintf(stderr, "icaruswm: unknown option '%s'\n", argv[i]);
            usage(argv[0]);
            return 1;
        }
    }

    if (config_arg)
        snprintf(config_path, sizeof(config_path), "%s", config_arg);

    if (ipc_client == 1) {
        if (ipc_send("reload") == 0) {
            printf("reloaded\n");
            return 0;
        }
        fprintf(stderr, "icaruswm: no running instance\n");
        return 1;
    }

    if (ipc_client == 2) {
        if (ipc_send("quit") == 0) {
            printf("quit\n");
            return 0;
        }
        fprintf(stderr, "icaruswm: no running instance\n");
        return 1;
    }

    signal(SIGCHLD, SIG_IGN);

    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = sig_handler;
    sigaction(SIGINT, &sa, NULL);
    sigaction(SIGTERM, &sa, NULL);

    dpy = XOpenDisplay(NULL);
    if (!dpy) {
        fprintf(stderr, "icaruswm: cannot open display '%s'\n",
                XDisplayName(NULL));
        return 1;
    }

    screen = DefaultScreen(dpy);
    root = RootWindow(dpy, screen);

    XSetErrorHandler(xerror);

    init_atoms();

    /*
     * Create the default cursor and set it on the root window.
     * Without this, many X servers leave the root cursor as None
     * (invisible), which is why the mouse pointer disappears when the
     * WM takes over.
     */
    icarus_cursor = XCreateFontCursor(dpy, XC_left_ptr);
    if (icarus_cursor != None) {
        XDefineCursor(dpy, root, icarus_cursor);
    }

    if (wm_running()) {
        if (replace) {
            ipc_send("quit");
            usleep(200000);
        } else {
            fprintf(stderr, "icaruswm: another window manager is running "
            "(use --replace)\n");
            XCloseDisplay(dpy);
            dpy = NULL;
            return 1;
        }
    }

    config_defaults();
    load_config(config_path);
    config_defaults_colors();          /* FIX: always initialize colors */
    icarus_load_config(config_path);

    init_drawing();
    scan_monitors();

    XSelectInput(dpy, root, ROOT_MASK);
    XSync(dpy, False);
    if (wm_error) {
        fprintf(stderr, "icaruswm: another window manager is already running\n");
        cleanup();
        return 1;
    }

    grab_keys();

    /*
     * FIX: icarus_init() must happen before create_bars().
     * create_bars() calls icarus_update_bar(), which needs Xft fonts
     * and colors to be initialized; otherwise the initial bar draws no
     * text.
     */
    set_ewmh_support();
    icarus_init();
    create_bars();

    if (!no_ipc && config.live_reload)
        ipc_init();

    if (config.autostart[0])
        spawn(config.autostart);

    run_loop();
    cleanup();
    return 0;
}
