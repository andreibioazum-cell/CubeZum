/* CubeZum — native GLES2 cube runner for Android */
#include <android/log.h>
#include <android_native_app_glue.h>
#include <EGL/egl.h>
#include <GLES2/gl2.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define LOGI(...) __android_log_print(ANDROID_LOG_INFO, "CubeZum", __VA_ARGS__)
#define LOGE(...) __android_log_print(ANDROID_LOG_ERROR, "CubeZum", __VA_ARGS__)
#define PI 3.14159265f
#define MAX_OBJ 512
#define MAX_PT  280
#define MAX_TR  48
#define MAX_V   12000

enum {
    ST_MENU = 0, ST_SELECT, ST_PLAY, ST_DEAD, ST_WIN, ST_PAUSE
};
enum {
    O_SPIKE = 1, O_BLOCK, O_PAD, O_ORB, O_SHIP, O_CUBE, O_END, O_SAW, O_SPIKE_U, O_COIN, O_FAST, O_GRAV
};

typedef struct { int type; float x, y, w, h; int used; } Obj;
typedef struct { float x, y, vx, vy, r, g, b, a, life, size; int alive; } Pt;
typedef struct { float x, y, a; } Tr;

static struct android_app *g_app;
static EGLDisplay g_dpy;
static EGLSurface g_surf;
static EGLContext g_ctx;
static EGLConfig  g_cfg;
static int g_w, g_h, g_ready;

static GLuint g_prog, g_a_pos, g_a_col, g_u_cam, g_u_half;
static float vpos[MAX_V * 2], vcol[MAX_V * 4];
static int nv;

static int state = ST_MENU, level = 0, attempts = 1, bestp[5], coinsBest[5];
static int nobj, grounded, ship, dead, won, hold, tap, jumped, coins, coinTotal;
static int practice, skin, nflags;
static float px, py, pvy, prot, camx, camy, view_hy, view_hx, spd, grav;
static float ttime, shake, flash, acc, endx, progress, best_run, wait_t;
static float jumpBuf, coyote, splash, portalFlash;
static float chk_x, chk_y, chk_spd, chk_grav;
static int chk_ship, chk_coins, has_chk;
static float flagx[64], flagy[64];
static float skinA[6][3] = {
    {0.15f,0.95f,1},{1,0.88f,0.29f},{0.49f,1,0.42f},{1,0.48f,0.17f},{1,0.23f,0.29f},{1,1,1}
};
static float skinB[6][3] = {
    {1,0.22f,0.82f},{0.23f,0.42f,1},{1,1,1},{0.61f,0.36f,1},{1,1,1},{0.08f,0.06f,0.09f}
};
static double last_t;
static Obj objs[MAX_OBJ];
static Pt  pts[MAX_PT];
static Tr  trail[MAX_TR];
static int ntr, tr_i;
static float bg_r, bg_g, bg_b;
static float menu_rot;

static const float GRAV  = 78.0f;
static const float JUMP  = 17.6f;
static const float SHIPG = 26.0f;
static const float SHIPT = 52.0f;

static const char *VS =
    "attribute vec2 a_pos;\n"
    "attribute vec4 a_col;\n"
    "uniform vec2 u_cam;\n"
    "uniform vec2 u_half;\n"
    "varying vec4 v_col;\n"
    "void main(){\n"
    "  vec2 p = (a_pos - u_cam) / u_half;\n"
    "  gl_Position = vec4(p.x, p.y, 0.0, 1.0);\n"
    "  v_col = a_col;\n"
    "}\n";
static const char *FS =
    "precision mediump float;\n"
    "varying vec4 v_col;\n"
    "void main(){ gl_FragColor = v_col; }\n";

/* 5x7 font, bit0 = top. Columns left→right. */
static const unsigned char FONT[96][5] = {
    {0,0,0,0,0},{0,0,0x5F,0,0},{0,3,0,3,0},{0x14,0x7F,0x14,0x7F,0x14},
    {0x24,0x2A,0x7F,0x2A,0x12},{0x23,0x13,0x08,0x64,0x62},{0x36,0x49,0x55,0x22,0x50},
    {0,5,3,0,0},{0,0x1C,0x22,0x41,0},{0,0x41,0x22,0x1C,0},{0x14,0x08,0x3E,0x08,0x14},
    {0x08,0x08,0x3E,0x08,0x08},{0,0x50,0x30,0,0},{0x08,0x08,0x08,0x08,0x08},
    {0,0x60,0x60,0,0},{0x20,0x10,0x08,0x04,0x02},
    {0x3E,0x51,0x49,0x45,0x3E},{0,0x42,0x7F,0x40,0},{0x42,0x61,0x51,0x49,0x46},
    {0x21,0x41,0x45,0x4B,0x31},{0x18,0x14,0x12,0x7F,0x10},{0x27,0x45,0x45,0x45,0x39},
    {0x3C,0x4A,0x49,0x49,0x30},{0x01,0x71,0x09,0x05,0x03},{0x36,0x49,0x49,0x49,0x36},
    {0x06,0x49,0x49,0x29,0x1E},{0,0x36,0x36,0,0},{0,0x56,0x36,0,0},
    {0x08,0x14,0x22,0x41,0},{0x14,0x14,0x14,0x14,0x14},{0,0x41,0x22,0x14,0x08},
    {0x02,0x01,0x51,0x09,0x06},{0x32,0x49,0x79,0x41,0x3E},
    {0x7E,0x11,0x11,0x11,0x7E},{0x7F,0x49,0x49,0x49,0x36},{0x3E,0x41,0x41,0x41,0x22},
    {0x7F,0x41,0x41,0x22,0x1C},{0x7F,0x49,0x49,0x49,0x41},{0x7F,0x09,0x09,0x09,0x01},
    {0x3E,0x41,0x49,0x49,0x7A},{0x7F,0x08,0x08,0x08,0x7F},{0,0x41,0x7F,0x41,0},
    {0x20,0x40,0x41,0x3F,0x01},{0x7F,0x08,0x14,0x22,0x41},{0x7F,0x40,0x40,0x40,0x40},
    {0x7F,0x02,0x0C,0x02,0x7F},{0x7F,0x04,0x08,0x10,0x7F},{0x3E,0x41,0x41,0x41,0x3E},
    {0x7F,0x09,0x09,0x09,0x06},{0x3E,0x41,0x51,0x21,0x5E},{0x7F,0x09,0x19,0x29,0x46},
    {0x26,0x49,0x49,0x49,0x32},{0x01,0x01,0x7F,0x01,0x01},{0x3F,0x40,0x40,0x40,0x3F},
    {0x1F,0x20,0x40,0x20,0x1F},{0x3F,0x40,0x38,0x40,0x3F},{0x63,0x14,0x08,0x14,0x63},
    {0x07,0x08,0x70,0x08,0x07},{0x61,0x51,0x49,0x45,0x43},{0,0x7F,0x41,0x41,0},
    {0x02,0x04,0x08,0x10,0x20},{0,0x41,0x41,0x7F,0},{0x04,0x02,0x01,0x02,0x04},
    {0x40,0x40,0x40,0x40,0x40},{0,1,2,4,0},
    {0x20,0x54,0x54,0x54,0x78},{0x7F,0x48,0x44,0x44,0x38},{0x38,0x44,0x44,0x44,0x20},
    {0x38,0x44,0x44,0x48,0x7F},{0x38,0x54,0x54,0x54,0x18},{0x08,0x7E,0x09,0x01,0x02},
    {0x0C,0x52,0x52,0x52,0x3E},{0x7F,0x08,0x04,0x04,0x78},{0,0x44,0x7D,0x40,0},
    {0x20,0x40,0x44,0x3D,0},{0x7F,0x10,0x28,0x44,0},{0,0x41,0x7F,0x40,0},
    {0x7C,0x04,0x18,0x04,0x78},{0x7C,0x08,0x04,0x04,0x78},{0x38,0x44,0x44,0x44,0x38},
    {0x7C,0x14,0x14,0x14,0x08},{0x08,0x14,0x14,0x18,0x7C},{0x7C,0x08,0x04,0x04,0x08},
    {0x48,0x54,0x54,0x54,0x20},{0x04,0x3F,0x44,0x40,0x20},{0x3C,0x40,0x40,0x20,0x7C},
    {0x1C,0x20,0x40,0x20,0x1C},{0x3C,0x40,0x30,0x40,0x3C},{0x44,0x28,0x10,0x28,0x44},
    {0x0C,0x50,0x50,0x50,0x3C},{0x44,0x64,0x54,0x4C,0x44},{0,0x08,0x36,0x41,0},
    {0,0,0x7F,0,0},{0,0x41,0x36,0x08,0},{0x08,0x04,0x08,0x10,0x08},{0}
};

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}
static float clampf(float v, float a, float b) {
    if (v < a) return a;
    if (v > b) return b;
    return v;
}
static float frand(void) { return (float)rand() / (float)RAND_MAX; }
static int aabb(float ax, float ay, float aw, float ah, float bx, float by, float bw, float bh) {
    return ax < bx + bw && ax + aw > bx && ay < by + bh && ay + ah > by;
}

static GLuint compile(GLenum type, const char *src) {
    GLuint s = glCreateShader(type);
    glShaderSource(s, 1, &src, NULL);
    glCompileShader(s);
    GLint ok = 0;
    glGetShaderiv(s, GL_COMPILE_STATUS, &ok);
    if (!ok) {
        char log[256];
        glGetShaderInfoLog(s, 256, NULL, log);
        LOGE("shader: %s", log);
    }
    return s;
}
static int make_prog(void) {
    GLuint vs = compile(GL_VERTEX_SHADER, VS);
    GLuint fs = compile(GL_FRAGMENT_SHADER, FS);
    g_prog = glCreateProgram();
    glAttachShader(g_prog, vs);
    glAttachShader(g_prog, fs);
    glLinkProgram(g_prog);
    g_a_pos = glGetAttribLocation(g_prog, "a_pos");
    g_a_col = glGetAttribLocation(g_prog, "a_col");
    g_u_cam = glGetUniformLocation(g_prog, "u_cam");
    g_u_half = glGetUniformLocation(g_prog, "u_half");
    return 1;
}

static void flush(void) {
    if (nv <= 0) return;
    glUseProgram(g_prog);
    glUniform2f(g_u_cam, camx, camy);
    glUniform2f(g_u_half, view_hx, view_hy);
    glVertexAttribPointer(g_a_pos, 2, GL_FLOAT, GL_FALSE, 0, vpos);
    glVertexAttribPointer(g_a_col, 4, GL_FLOAT, GL_FALSE, 0, vcol);
    glEnableVertexAttribArray(g_a_pos);
    glEnableVertexAttribArray(g_a_col);
    glDrawArrays(GL_TRIANGLES, 0, nv);
    nv = 0;
}
static void vert(float x, float y, float r, float g, float b, float a) {
    if (nv >= MAX_V) flush();
    vpos[nv * 2] = x;
    vpos[nv * 2 + 1] = y;
    vcol[nv * 4] = r;
    vcol[nv * 4 + 1] = g;
    vcol[nv * 4 + 2] = b;
    vcol[nv * 4 + 3] = a;
    nv++;
}
static void tri(float x0, float y0, float x1, float y1, float x2, float y2,
                float r, float g, float b, float a) {
    vert(x0, y0, r, g, b, a);
    vert(x1, y1, r, g, b, a);
    vert(x2, y2, r, g, b, a);
}
static void quad(float x0, float y0, float x1, float y1, float x2, float y2, float x3, float y3,
                 float r, float g, float b, float a) {
    tri(x0, y0, x1, y1, x2, y2, r, g, b, a);
    tri(x0, y0, x2, y2, x3, y3, r, g, b, a);
}
static void rect(float x, float y, float w, float h, float r, float g, float b, float a) {
    quad(x, y, x + w, y, x + w, y + h, x, y + h, r, g, b, a);
}
static void rect_rot(float cx, float cy, float w, float h, float ang,
                     float r, float g, float b, float a) {
    float rad = ang * PI / 180.f;
    float c = cosf(rad), s = sinf(rad);
    float hw = w * 0.5f, hh = h * 0.5f;
    float x0 = cx + (-hw) * c - (-hh) * s, y0 = cy + (-hw) * s + (-hh) * c;
    float x1 = cx + ( hw) * c - (-hh) * s, y1 = cy + ( hw) * s + (-hh) * c;
    float x2 = cx + ( hw) * c - ( hh) * s, y2 = cy + ( hw) * s + ( hh) * c;
    float x3 = cx + (-hw) * c - ( hh) * s, y3 = cy + (-hw) * s + ( hh) * c;
    quad(x0, y0, x1, y1, x2, y2, x3, y3, r, g, b, a);
}
static void circle(float cx, float cy, float rad, int n, float r, float g, float b, float a) {
    int i;
    for (i = 0; i < n; i++) {
        float a0 = (float)i / n * 2.f * PI;
        float a1 = (float)(i + 1) / n * 2.f * PI;
        tri(cx, cy, cx + cosf(a0) * rad, cy + sinf(a0) * rad,
            cx + cosf(a1) * rad, cy + sinf(a1) * rad, r, g, b, a);
    }
}
static void text_at(float x, float y, float s, const char *str, float r, float g, float b, float a) {
    float ox = x;
    while (*str) {
        unsigned char ch = (unsigned char)*str++;
        if (ch == '\n') { y -= s * 9.f; x = ox; continue; }
        if (ch < 32 || ch > 127) ch = 32;
        const unsigned char *col = FONT[ch - 32];
        int c, row;
        for (c = 0; c < 5; c++) {
            unsigned char bits = col[c];
            for (row = 0; row < 7; row++) {
                if (bits & (1 << row))
                    rect(x + c * s, y + (6 - row) * s, s, s, r, g, b, a);
            }
        }
        x += 6.f * s;
    }
}
static float text_w(const char *str, float s) {
    int n = (int)strlen(str);
    return n * 6.f * s;
}

static void add_obj(int type, float x, float y, float w, float h) {
    if (nobj >= MAX_OBJ) return;
    objs[nobj].type = type;
    objs[nobj].x = x;
    objs[nobj].y = y;
    objs[nobj].w = w;
    objs[nobj].h = h;
    objs[nobj].used = 0;
    nobj++;
}
static void spike_row(float x, int n) {
    int i;
    for (i = 0; i < n; i++) add_obj(O_SPIKE, x + i, 0, 1, 1);
}
static void block_row(float x, float y, int n) {
    int i;
    for (i = 0; i < n; i++) add_obj(O_BLOCK, x + i, y, 1, 1);
}

static void build_level(int id);
static void save_chk(void) {
    chk_x = px; chk_y = py; chk_spd = spd; chk_grav = grav;
    chk_ship = ship; chk_coins = coins; has_chk = 1;
}
static void restore_chk(void) {
    int i;
    build_level(level);
    coins = chk_coins;
    for (i = 0; i < nobj; i++) {
        if (objs[i].x < chk_x - 0.4f &&
            (objs[i].type == O_PAD || objs[i].type == O_ORB ||
             objs[i].type == O_COIN || objs[i].type == O_FAST))
            objs[i].used = 1;
    }
    px = chk_x; py = chk_y; spd = chk_spd; grav = chk_grav; ship = chk_ship;
    pvy = 0; dead = 0; won = 0; grounded = 1; hold = 0; tap = 0;
    jumpBuf = 0; coyote = 0.1f; splash = 0.45f; wait_t = 0;
    memset(pts, 0, sizeof(pts));
    camx = px + 5.2f;
}

static void build_level(int id) {
    int i;
    nobj = 0;
    spd = 10.4f;
    grav = 1.f;
    coins = 0;
    coinTotal = 0;
    if (id == 0) {
        spike_row(12, 1);
        spike_row(16, 2);
        add_obj(O_BLOCK, 21, 0, 1, 1);
        spike_row(24, 1);
        add_obj(O_BLOCK, 28, 0, 1, 1);
        add_obj(O_BLOCK, 29, 0, 1, 1);
        add_obj(O_BLOCK, 29, 1, 1, 1);
        add_obj(O_BLOCK, 30, 0, 1, 1);
        add_obj(O_BLOCK, 30, 1, 1, 1);
        add_obj(O_BLOCK, 30, 2, 1, 1);
        spike_row(33, 1);
        add_obj(O_PAD, 37.2f, 0, 1, 0.35f);
        spike_row(40, 2);
        add_obj(O_BLOCK, 45, 0, 2, 1);
        spike_row(48, 1);
        add_obj(O_ORB, 52.2f, 2.15f, 0.7f, 0.7f);
        spike_row(51, 3);
        block_row(57, 0, 3);
        spike_row(61, 2);
        add_obj(O_SAW, 66.5f, 1.35f, 1.1f, 1.1f);
        spike_row(70, 1);
        add_obj(O_BLOCK, 74, 0, 1, 1);
        add_obj(O_SPIKE, 74, 1, 1, 1);
        spike_row(78, 2);
        add_obj(O_PAD, 82, 0, 1, 0.35f);
        spike_row(85, 3);
        add_obj(O_COIN, 18.2f, 2.2f, 0.45f, 0.45f);
        add_obj(O_COIN, 41.5f, 3.4f, 0.45f, 0.45f);
        add_obj(O_COIN, 86.4f, 3.6f, 0.45f, 0.45f);
        add_obj(O_END, 94, 0, 1.2f, 4);
        endx = 94.f;
    } else if (id == 1) {
        spike_row(10, 2);
        add_obj(O_SAW, 15, 1.2f, 1.15f, 1.15f);
        spike_row(18, 1);
        add_obj(O_BLOCK, 22, 0, 1, 1);
        add_obj(O_BLOCK, 23, 0, 1, 2);
        spike_row(26, 2);
        add_obj(O_PAD, 30, 0, 1, 0.35f);
        add_obj(O_BLOCK, 33, 2, 2, 1);
        spike_row(33, 2);
        add_obj(O_ORB, 38.4f, 2.4f, 0.7f, 0.7f);
        spike_row(37, 3);
        add_obj(O_SAW, 43, 2.6f, 1.0f, 1.0f);
        add_obj(O_BLOCK, 47, 0, 1, 1);
        add_obj(O_SPIKE, 47, 1, 1, 1);
        spike_row(50, 1);
        add_obj(O_BLOCK, 54, 0, 3, 1);
        add_obj(O_SPIKE, 55, 1, 1, 1);
        add_obj(O_PAD, 59.5f, 0, 1, 0.35f);
        spike_row(62, 3);
        add_obj(O_ORB, 67, 2.3f, 0.7f, 0.7f);
        spike_row(66, 2);
        add_obj(O_SAW, 72, 1.3f, 1.2f, 1.2f);
        add_obj(O_SAW, 75.5f, 2.8f, 0.95f, 0.95f);
        spike_row(79, 2);
        add_obj(O_BLOCK, 83, 0, 1, 1);
        add_obj(O_BLOCK, 84, 0, 1, 2);
        add_obj(O_BLOCK, 85, 0, 1, 3);
        spike_row(88, 1);
        add_obj(O_PAD, 92, 0, 1, 0.35f);
        add_obj(O_ORB, 96, 3.1f, 0.7f, 0.7f);
        spike_row(95, 3);
        add_obj(O_COIN, 33.6f, 3.4f, 0.45f, 0.45f);
        add_obj(O_COIN, 75.5f, 4.4f, 0.45f, 0.45f);
        add_obj(O_COIN, 100, 2.1f, 0.45f, 0.45f);
        add_obj(O_END, 114, 0, 1.2f, 4);
        endx = 114.f;
    } else if (id == 2) {
        spike_row(11, 1);
        spike_row(14, 2);
        add_obj(O_SHIP, 20, 0, 1.1f, 3.5f);
        add_obj(O_BLOCK, 26, 0, 1.4f, 1.6f);
        add_obj(O_SPIKE_U, 30, 6.2f, 1, 1);
        add_obj(O_SPIKE_U, 31, 6.2f, 1, 1);
        add_obj(O_BLOCK, 35, 0, 2.2f, 2.1f);
        add_obj(O_SPIKE_U, 40, 6.2f, 1, 1);
        add_obj(O_SAW, 44, 3.4f, 1.05f, 1.05f);
        add_obj(O_BLOCK, 48, 5.2f, 2.0f, 1.6f);
        add_obj(O_SPIKE, 52, 0, 1, 1);
        add_obj(O_SPIKE, 53, 0, 1, 1);
        add_obj(O_BLOCK, 57, 0, 1.5f, 1.4f);
        add_obj(O_SPIKE_U, 62, 6.2f, 1, 1);
        add_obj(O_SPIKE_U, 66, 6.2f, 1, 1);
        add_obj(O_SAW, 70, 2.2f, 1.1f, 1.1f);
        add_obj(O_BLOCK, 74, 0, 2.4f, 2.4f);
        add_obj(O_CUBE, 80, 0, 1.1f, 3.5f);
        spike_row(84, 2);
        add_obj(O_PAD, 88, 0, 1, 0.35f);
        add_obj(O_ORB, 92.3f, 2.5f, 0.7f, 0.7f);
        spike_row(91, 3);
        add_obj(O_SAW, 97, 1.25f, 1.15f, 1.15f);
        add_obj(O_BLOCK, 101, 0, 1, 1);
        add_obj(O_SPIKE, 101, 1, 1, 1);
        spike_row(104, 2);
        add_obj(O_COIN, 32.5f, 3.4f, 0.45f, 0.45f);
        add_obj(O_COIN, 54.6f, 4.2f, 0.45f, 0.45f);
        add_obj(O_COIN, 108, 2.3f, 0.45f, 0.45f);
        add_obj(O_END, 116, 0, 1.2f, 4);
        endx = 116.f;
    } else if (id == 3) {
        spike_row(11, 2);
        add_obj(O_PAD, 15.5f, 0, 1, 0.35f);
        add_obj(O_ORB, 19.8f, 3.0f, 0.7f, 0.7f);
        add_obj(O_COIN, 20.0f, 4.3f, 0.45f, 0.45f);
        spike_row(19, 2);
        add_obj(O_BLOCK, 24, 0, 1, 1); add_obj(O_BLOCK, 25, 0, 1, 2); spike_row(28, 1);
        add_obj(O_GRAV, 33, 0, 1.1f, 3.4f);
        add_obj(O_SPIKE_U, 38, 6, 1, 1); add_obj(O_SPIKE_U, 39, 6, 1, 1);
        add_obj(O_COIN, 42, 4.2f, 0.45f, 0.45f);
        add_obj(O_SAW, 46, 4.6f, 1.05f, 1.05f);
        add_obj(O_BLOCK, 50, 5.5f, 2.2f, 1.5f);
        add_obj(O_GRAV, 56, 3.2f, 1.1f, 3.4f);
        spike_row(61, 2);
        add_obj(O_ORB, 65.4f, 2.3f, 0.7f, 0.7f); spike_row(64, 3);
        add_obj(O_PAD, 70, 0, 1, 0.35f);
        add_obj(O_COIN, 73.5f, 3.6f, 0.45f, 0.45f);
        add_obj(O_SAW, 78, 1.3f, 1.15f, 1.15f);
        add_obj(O_BLOCK, 83, 0, 1, 1); add_obj(O_SPIKE, 83, 1, 1, 1); spike_row(86, 2);
        add_obj(O_PAD, 90, 0, 1, 0.35f); spike_row(93, 3);
        add_obj(O_END, 102, 0, 1.2f, 4); endx = 102.f;
    } else {
        add_obj(O_FAST, 8, 0, 1.1f, 3.2f);
        spike_row(12, 1); spike_row(16, 2);
        add_obj(O_SAW, 20, 1.25f, 1.1f, 1.1f);
        add_obj(O_PAD, 24, 0, 1, 0.35f); spike_row(27, 3);
        add_obj(O_COIN, 28.2f, 3.7f, 0.45f, 0.45f);
        add_obj(O_ORB, 32.5f, 2.3f, 0.7f, 0.7f); spike_row(31, 3);
        add_obj(O_BLOCK, 37, 0, 1, 1); add_obj(O_SPIKE, 37, 1, 1, 1); spike_row(40, 2);
        add_obj(O_SAW, 45, 2.7f, 1, 1); add_obj(O_SAW, 48.5f, 1.3f, 1.1f, 1.1f);
        add_obj(O_SHIP, 53, 0, 1.1f, 3.5f);
        add_obj(O_BLOCK, 58, 0, 1.6f, 1.7f); add_obj(O_SPIKE_U, 62, 6.2f, 1, 1);
        add_obj(O_COIN, 64, 3.5f, 0.45f, 0.45f);
        add_obj(O_BLOCK, 67, 5.0f, 2.2f, 1.8f); add_obj(O_SAW, 72, 2.4f, 1.05f, 1.05f);
        add_obj(O_CUBE, 77, 0, 1.1f, 3.5f);
        spike_row(81, 2); add_obj(O_PAD, 85, 0, 1, 0.35f);
        add_obj(O_ORB, 89.4f, 2.6f, 0.7f, 0.7f); spike_row(88, 3);
        add_obj(O_COIN, 94, 2.2f, 0.45f, 0.45f);
        add_obj(O_SAW, 97, 1.3f, 1.2f, 1.2f); spike_row(101, 2);
        add_obj(O_END, 110, 0, 1.2f, 4); endx = 110.f;
    }
    for (i = 0; i < nobj; i++) if (objs[i].type == O_COIN) coinTotal++;
}

static void spawn_burst(float x, float y, float r, float g, float b, int n) {
    int i;
    for (i = 0; i < n; i++) {
        int k;
        for (k = 0; k < MAX_PT; k++) if (!pts[k].alive) {
            float ang = frand() * 2.f * PI;
            float sp = 4.f + frand() * 10.f;
            pts[k].alive = 1;
            pts[k].x = x; pts[k].y = y;
            pts[k].vx = cosf(ang) * sp;
            pts[k].vy = sinf(ang) * sp + 3.f;
            pts[k].r = r; pts[k].g = g; pts[k].b = b;
            pts[k].a = 1.f;
            pts[k].life = 0.45f + frand() * 0.5f;
            pts[k].size = 0.12f + frand() * 0.22f;
            break;
        }
    }
}

static void reset_run(void) {
    px = 0.f; py = 0.f; pvy = 0.f; prot = 0.f; grav = 1.f;
    grounded = 1; ship = 0; dead = 0; won = 0;
    hold = 0; tap = 0; jumped = 0;
    ttime = 0; shake = 0; flash = 0; progress = 0; best_run = 0;
    jumpBuf = 0; coyote = 0; splash = 0.9f; portalFlash = 0;
    ntr = 0; tr_i = 0; nflags = 0; has_chk = 0;
    memset(pts, 0, sizeof(pts));
    memset(trail, 0, sizeof(trail));
    camx = 4.f; camy = 3.6f;
    build_level(level);
    save_chk();
}

static void die(void) {
    if (dead || won) return;
    dead = 1;
    state = ST_DEAD;
    wait_t = 0;
    shake = 0.55f;
    flash = 0.35f;
    spawn_burst(px + 0.5f, py + 0.5f, 0.2f, 0.95f, 1.f, 28);
    spawn_burst(px + 0.5f, py + 0.5f, 1.f, 0.3f, 0.8f, 14);
}

static void win(void) {
    if (won || dead) return;
    won = 1;
    state = ST_WIN;
    wait_t = 0;
    spawn_burst(px + 0.5f, py + 1.2f, 1.f, 0.85f, 0.2f, 24);
    spawn_burst(px + 0.5f, py + 1.2f, 0.2f, 1.f, 0.9f, 18);
    if (!practice) {
        bestp[level] = 100;
        if (coins > coinsBest[level]) coinsBest[level] = coins;
    }
}

static void jump_now(float pwr) {
    pvy = pwr * grav;
    grounded = 0;
    jumped = 1;
    jumpBuf = 0;
    coyote = 0;
}

static void update_play(float dt) {
    int i;
    ttime += dt;
    if (shake > 0) shake -= dt;
    if (flash > 0) flash -= dt;
    if (splash > 0) splash -= dt;
    if (portalFlash > 0) portalFlash -= dt;

    if (dead || won) {
        wait_t += dt;
        if (dead && tap && wait_t > 0.32f) {
            attempts++;
            state = ST_PLAY;
            if (practice && has_chk) restore_chk();
            else reset_run();
            tap = 0;
        }
        if (won && tap && wait_t > 0.45f) {
            if (level < 4 && !practice) {
                level++;
                attempts = 1;
                state = ST_PLAY;
                reset_run();
            } else state = ST_SELECT;
            tap = 0;
        }
        goto particles;
    }

    jumpBuf -= dt; if (jumpBuf < 0) jumpBuf = 0;
    coyote -= dt; if (coyote < 0) coyote = 0;
    if (tap) jumpBuf = 0.12f;

    if (ship) {
        if (hold) pvy += SHIPT * dt;
        pvy -= SHIPG * dt;
        pvy = clampf(pvy, -14.f, 14.f);
        py += pvy * dt;
        if (py < 0.f || py > 6.2f) die();
        prot = pvy * 4.5f;
    } else {
        pvy -= GRAV * grav * dt;
        float prevy = py;
        py += pvy * dt;
        grounded = 0;
        if (grav > 0.f) {
            if (py <= 0.f) {
                py = 0.f; pvy = 0.f; grounded = 1;
                prot = floorf(prot / 90.f + 0.5f) * 90.f;
            } else prot += 400.f * dt;
        } else {
            if (py >= 6.f) {
                py = 6.f; pvy = 0.f; grounded = 1;
                prot = floorf(prot / 90.f + 0.5f) * 90.f;
            } else prot += 400.f * dt * grav;
        }
        for (i = 0; i < nobj; i++) {
            Obj *o = &objs[i];
            if (o->type != O_BLOCK) continue;
            if (grav > 0.f) {
                float top = o->y + o->h;
                if (prevy >= top - 0.08f && py < top &&
                    px + 0.18f < o->x + o->w && px + 0.82f > o->x && pvy <= 2.f) {
                    py = top; pvy = 0; grounded = 1;
                    prot = floorf(prot / 90.f + 0.5f) * 90.f;
                }
            } else if (prevy <= o->y + 0.08f && py + 1.f > o->y &&
                       px + 0.18f < o->x + o->w && px + 0.82f > o->x && pvy >= -2.f) {
                py = o->y - 1.f; pvy = 0; grounded = 1;
                prot = floorf(prot / 90.f + 0.5f) * 90.f;
            }
        }
        if (grounded) coyote = 0.08f;
        if (jumpBuf > 0 && coyote > 0) jump_now(JUMP);
    }

    px += spd * dt;
    progress = clampf(px / endx, 0.f, 1.f);
    if (!practice && (int)(progress * 100.f) > bestp[level] && !dead)
        bestp[level] = (int)(progress * 100.f);

    if (practice && grounded) {
        static float chkacc;
        chkacc += dt;
        if (chkacc > 0.18f) {
            chkacc = 0;
            save_chk();
            if (nflags < 64) {
                if (nflags == 0 || fabsf(flagx[nflags - 1] - px) > 1.2f) {
                    flagx[nflags] = px; flagy[nflags] = py; nflags++;
                } else {
                    flagx[nflags - 1] = px; flagy[nflags - 1] = py;
                }
            }
        }
    }

    /* trail */
    static float tracc;
    tracc += dt;
    if (tracc > 0.018f) {
        tracc = 0;
        trail[tr_i % MAX_TR].x = px + 0.5f;
        trail[tr_i % MAX_TR].y = py + 0.5f;
        trail[tr_i % MAX_TR].a = 1.f;
        tr_i++;
        if (ntr < MAX_TR) ntr++;
    }

    if (tap && !ship) {
        for (i = 0; i < nobj; i++) {
            Obj *o = &objs[i];
            if (o->type == O_ORB && !o->used &&
                aabb(px, py, 1, 1, o->x - 0.15f, o->y - 0.15f, o->w + 0.3f, o->h + 0.3f)) {
                jump_now(JUMP);
                o->used = 1;
                spawn_burst(o->x + 0.35f, o->y + 0.35f, 1.f, 0.85f, 0.2f, 10);
                break;
            }
        }
    }
    tap = 0;

    for (i = 0; i < nobj; i++) {
        Obj *o = &objs[i];
        float hx = 0.14f, hy = 0.12f;
        if (o->type == O_SPIKE || o->type == O_SPIKE_U) {
            if (aabb(px + hx, py + hy, 1.f - 2 * hx, 1.f - 2 * hy, o->x + 0.18f, o->y + 0.1f, o->w - 0.36f, o->h - 0.18f))
                die();
        } else if (o->type == O_SAW) {
            float dx = (px + 0.5f) - o->x, dy = (py + 0.5f) - o->y;
            float rr = o->w * 0.5f + 0.32f;
            if (dx * dx + dy * dy < rr * rr) die();
        } else if (o->type == O_BLOCK) {
            if (ship) {
                if (aabb(px + 0.12f, py + 0.12f, 0.76f, 0.76f, o->x, o->y, o->w, o->h)) die();
            } else if (!grounded || py + 0.05f < o->y + o->h) {
                if (aabb(px + 0.16f, py + 0.08f, 0.68f, 0.72f, o->x, o->y, o->w, o->h) &&
                    py + 0.2f < o->y + o->h)
                    die();
            }
        } else if (o->type == O_PAD && !o->used) {
            if (aabb(px, py, 1, 1, o->x, o->y, o->w, o->h + 0.25f)) {
                jump_now(JUMP * 1.38f);
                o->used = 1;
                spawn_burst(o->x + 0.5f, o->y + 0.4f, 1.f, 0.9f, 0.2f, 6);
            }
        } else if (o->type == O_SHIP) {
            if (aabb(px, py, 1, 1, o->x, o->y, o->w, o->h)) ship = 1;
        } else if (o->type == O_CUBE) {
            if (aabb(px, py, 1, 1, o->x, o->y, o->w, o->h)) {
                ship = 0;
                if (py < 0) py = 0;
            }
        } else if (o->type == O_FAST) {
            if (aabb(px, py, 1, 1, o->x, o->y, o->w, o->h)) { spd = 13.4f; portalFlash = 0.2f; }
        } else if (o->type == O_GRAV && !o->used) {
            if (aabb(px, py, 1, 1, o->x, o->y, o->w, o->h)) {
                o->used = 1; grav = -grav; pvy *= 0.35f; portalFlash = 0.3f;
            }
        } else if (o->type == O_COIN && !o->used) {
            if (aabb(px, py, 1, 1, o->x, o->y, o->w, o->h)) {
                o->used = 1;
                coins++;
                spawn_burst(o->x, o->y, 1.f, 0.85f, 0.2f, 10);
            }
        } else if (o->type == O_END) {
            if (px + 0.5f >= o->x) win();
        }
    }

particles:
    for (i = 0; i < MAX_PT; i++) if (pts[i].alive) {
        pts[i].life -= dt;
        pts[i].vy -= 18.f * dt;
        pts[i].x += pts[i].vx * dt;
        pts[i].y += pts[i].vy * dt;
        pts[i].a = clampf(pts[i].life * 2.f, 0, 1);
        if (pts[i].life <= 0) pts[i].alive = 0;
    }

    float target = px + 5.2f;
    camx += (target - camx) * clampf(dt * 8.f, 0, 1);
    {
        float ty = 3.55f + clampf((py - 1.2f) * 0.22f, -0.7f, 1.6f);
        camy += (ty - camy) * clampf(dt * 5.f, 0, 1);
    }
    if (shake > 0) {
        camx += (frand() - 0.5f) * shake * 0.6f;
        camy += (frand() - 0.5f) * shake * 0.6f;
    }
}

static void palette(float p) {
    /* pulse between two hues along the level */
    float u = 0.5f + 0.5f * sinf(ttime * 0.7f + p * 6.f);
    float r1 = 0.10f, g1 = 0.04f, b1 = 0.22f;
    float r2 = 0.04f, g2 = 0.10f, b2 = 0.24f;
    if (level == 1) { r1 = 0.18f; g1 = 0.03f; b1 = 0.12f; r2 = 0.08f; g2 = 0.02f; b2 = 0.18f; }
    if (level == 2) { r1 = 0.03f; g1 = 0.12f; b1 = 0.18f; r2 = 0.08f; g2 = 0.04f; b2 = 0.20f; }
    if (level == 3) { r1 = 0.14f; g1 = 0.05f; b1 = 0.03f; r2 = 0.07f; g2 = 0.03f; b2 = 0.16f; }
    if (level == 4) { r1 = 0.03f; g1 = 0.03f; b1 = 0.16f; r2 = 0.16f; g2 = 0.03f; b2 = 0.11f; }
    bg_r = r1 + (r2 - r1) * u;
    bg_g = g1 + (g2 - g1) * u;
    bg_b = b1 + (b2 - b1) * u;
}

static void draw_spike(float x, float y, float w, float h, int up) {
    float x0 = x, x1 = x + w * 0.5f, x2 = x + w;
    if (!up) {
        tri(x0, y, x2, y, x1, y + h, 0.93f, 0.95f, 1.f, 1.f);
        tri(x0 + 0.12f, y, x2 - 0.12f, y, x1, y + h * 0.62f, 0.55f, 0.62f, 0.78f, 1.f);
    } else {
        tri(x0, y + h, x2, y + h, x1, y, 0.93f, 0.95f, 1.f, 1.f);
        tri(x0 + 0.12f, y + h, x2 - 0.12f, y + h, x1, y + h * 0.38f, 0.55f, 0.62f, 0.78f, 1.f);
    }
}
static void draw_saw(float x, float y, float rad, float t) {
    int i, n = 8;
    float rot = t * 4.f;
    circle(x, y, rad * 0.55f, 16, 0.75f, 0.78f, 0.88f, 1.f);
    circle(x, y, rad * 0.22f, 12, 0.25f, 0.12f, 0.3f, 1.f);
    for (i = 0; i < n; i++) {
        float a0 = rot + (float)i / n * 2.f * PI;
        float a1 = rot + ((float)i + 0.5f) / n * 2.f * PI;
        float a2 = rot + ((float)i + 1.f) / n * 2.f * PI;
        tri(x + cosf(a0) * rad * 0.5f, y + sinf(a0) * rad * 0.5f,
            x + cosf(a1) * rad, y + sinf(a1) * rad,
            x + cosf(a2) * rad * 0.5f, y + sinf(a2) * rad * 0.5f,
            0.92f, 0.93f, 1.f, 1.f);
    }
}

static void draw_player(void) {
    float cx = px + 0.5f, cy = py + 0.5f;
    if (dead) return;
    if (ship) {
        float rad = prot * PI / 180.f;
        float c = cosf(rad), s = sinf(rad);
        float fx = cx + c * 0.62f, fy = cy + s * 0.62f;
        float lx = cx - c * 0.45f - s * 0.38f, ly = cy - s * 0.45f + c * 0.38f;
        float rx = cx - c * 0.45f + s * 0.38f, ry = cy - s * 0.45f - c * 0.38f;
        tri(fx, fy, lx, ly, rx, ry, skinA[skin][0], skinA[skin][1], skinA[skin][2], 1.f);
        tri(cx + c * 0.2f, cy + s * 0.2f, lx + c * 0.1f, ly + s * 0.1f, rx + c * 0.1f, ry + s * 0.1f,
            skinB[skin][0], skinB[skin][1], skinB[skin][2], 1.f);
    } else {
        rect_rot(cx, cy, 1.02f, 1.02f, prot, 0.05f, 0.08f, 0.14f, 1.f);
        rect_rot(cx, cy, 0.92f, 0.92f, prot, skinA[skin][0], skinA[skin][1], skinA[skin][2], 1.f);
        rect_rot(cx, cy, 0.42f, 0.42f, prot, skinB[skin][0], skinB[skin][1], skinB[skin][2], 1.f);
    }
}

static void draw_world(void) {
    int i;
    palette(progress);
    /* sky */
    rect(camx - view_hx - 2, camy - view_hy - 2, view_hx * 2 + 4, view_hy * 2 + 4,
         bg_r, bg_g, bg_b, 1.f);

    /* parallax squares */
    for (i = 0; i < 18; i++) {
        float bx = camx * 0.35f + i * 3.4f - 10.f;
        float by = 4.5f + sinf(i * 1.7f) * 2.2f;
        float s = 0.7f + fmodf(i * 0.37f, 0.8f);
        rect(bx, by, s, s, bg_r + 0.07f, bg_g + 0.05f, bg_b + 0.1f, 0.35f);
    }

    /* ground */
    float gx0 = camx - view_hx - 2.f;
    float gw = view_hx * 2.f + 4.f;
    rect(gx0, -4.f, gw, 4.f, bg_r * 0.45f, bg_g * 0.4f, bg_b * 0.5f, 1.f);
    rect(gx0, -0.08f, gw, 0.08f, 0.2f, 0.95f, 1.f, 0.85f);
    int k;
    int start = (int)(gx0) - 1;
    int end = (int)(camx + view_hx) + 2;
    for (k = start; k <= end; k++) {
        float shade = (k & 1) ? 0.06f : 0.02f;
        rect((float)k, -0.85f, 1.f, 0.77f, bg_r + shade, bg_g + shade, bg_b + shade + 0.04f, 1.f);
    }

    rect(gx0, 7.2f, gw, 0.08f, 0.2f, 0.95f, 1.f, 0.35f);

    if (practice) {
        for (i = 0; i < nflags; i++) {
            rect(flagx[i], flagy[i], 0.08f, 1.1f, 0.36f, 1.f, 0.69f, 1.f);
            rect(flagx[i], flagy[i] + 0.82f, 0.45f, 0.28f, 0.36f, 1.f, 0.69f, 1.f);
        }
    }

    /* trail */
    for (i = 0; i < ntr && i < MAX_TR; i++) {
        int idx = (tr_i - 1 - i + MAX_TR * 8) % MAX_TR;
        float a = 1.f - (float)i / (float)MAX_TR;
        float sz = 0.55f * a;
        rect(trail[idx].x - sz * 0.5f, trail[idx].y - sz * 0.5f, sz, sz,
             0.2f, 0.9f, 1.f, a * 0.35f);
    }

    for (i = 0; i < nobj; i++) {
        Obj *o = &objs[i];
        if (o->x > camx + view_hx + 2 || o->x + o->w < camx - view_hx - 2) continue;
        switch (o->type) {
        case O_SPIKE:   draw_spike(o->x, o->y, o->w, o->h, 0); break;
        case O_SPIKE_U: draw_spike(o->x, o->y, o->w, o->h, 1); break;
        case O_BLOCK:
            rect(o->x, o->y, o->w, o->h, 0.12f, 0.14f, 0.22f, 1.f);
            rect(o->x + 0.06f, o->y + 0.06f, o->w - 0.12f, o->h - 0.12f, 0.22f, 0.28f, 0.42f, 1.f);
            rect(o->x + 0.18f, o->y + o->h - 0.22f, o->w - 0.36f, 0.08f, 0.45f, 0.85f, 1.f, 0.5f);
            break;
        case O_PAD:
            if (o->used) rect(o->x, o->y, o->w, o->h, 0.45f, 0.38f, 0.1f, 1.f);
            else {
                rect(o->x, o->y, o->w, o->h, 1.f, 0.85f, 0.15f, 1.f);
                rect(o->x + 0.1f, o->y + 0.08f, o->w - 0.2f, 0.1f, 1.f, 1.f, 0.6f, 1.f);
            }
            break;
        case O_ORB:
            if (o->used) break;
            circle(o->x + o->w * 0.5f, o->y + o->h * 0.5f, 0.48f, 14, 1.f, 0.85f, 0.15f, 0.35f);
            circle(o->x + o->w * 0.5f, o->y + o->h * 0.5f, 0.32f, 12, 1.f, 0.9f, 0.2f, 1.f);
            circle(o->x + o->w * 0.5f, o->y + o->h * 0.5f, 0.14f, 10, 1.f, 1.f, 0.7f, 1.f);
            break;
        case O_SAW:
            draw_saw(o->x, o->y, o->w * 0.55f + 0.35f, ttime);
            break;
        case O_SHIP:
            rect(o->x, o->y, o->w, o->h, 0.2f, 0.7f, 1.f, 0.28f);
            rect(o->x + 0.15f, o->y, 0.18f, o->h, 0.2f, 0.9f, 1.f, 0.85f);
            rect(o->x + o->w - 0.33f, o->y, 0.18f, o->h, 0.2f, 0.9f, 1.f, 0.85f);
            break;
        case O_CUBE:
            rect(o->x, o->y, o->w, o->h, 1.f, 0.3f, 0.85f, 0.28f);
            rect(o->x + 0.15f, o->y, 0.18f, o->h, 1.f, 0.3f, 0.85f, 0.85f);
            rect(o->x + o->w - 0.33f, o->y, 0.18f, o->h, 1.f, 0.3f, 0.85f, 0.85f);
            break;
        case O_FAST:
            rect(o->x, o->y, o->w, o->h, 1.f, 0.45f, 0.15f, 0.28f);
            rect(o->x + 0.15f, o->y, 0.18f, o->h, 1.f, 0.5f, 0.15f, 0.85f);
            rect(o->x + o->w - 0.33f, o->y, 0.18f, o->h, 1.f, 0.5f, 0.15f, 0.85f);
            break;
        case O_GRAV:
            rect(o->x, o->y, o->w, o->h, 0.7f, 0.4f, 1.f, 0.28f);
            rect(o->x + 0.15f, o->y, 0.18f, o->h, 0.7f, 0.42f, 1.f, 0.85f);
            rect(o->x + o->w - 0.33f, o->y, 0.18f, o->h, 0.7f, 0.42f, 1.f, 0.85f);
            break;
        case O_COIN:
            if (!o->used)
                circle(o->x + o->w * 0.5f, o->y + o->h * 0.5f, 0.28f, 12, 1.f, 0.85f, 0.15f, 1.f);
            break;
        case O_END:
            rect(o->x, o->y, 0.35f, 8.f, 0.3f, 1.f, 0.55f, 0.85f);
            rect(o->x + 0.08f, o->y, 0.12f, 8.f, 0.85f, 1.f, 0.9f, 0.9f);
            break;
        }
    }

    for (i = 0; i < MAX_PT; i++) if (pts[i].alive)
        rect(pts[i].x, pts[i].y, pts[i].size, pts[i].size, pts[i].r, pts[i].g, pts[i].b, pts[i].a);

    draw_player();

    if (flash > 0 || portalFlash > 0)
        rect(camx - view_hx, camy - view_hy, view_hx * 2, view_hy * 2, 1, 1, 1,
             (flash > portalFlash ? flash : portalFlash) * 0.45f);
}

static void hud_play(void) {
    char buf[64];
    float left = camx - view_hx + 0.35f;
    float top = camy + view_hy - 0.55f;
    /* progress bar */
    float bw = view_hx * 1.15f, bh = 0.16f;
    float bx = camx - bw * 0.5f, by = top - 0.05f;
    rect(bx, by, bw, bh, 0, 0, 0, 0.45f);
    rect(bx, by, bw * progress, bh, 0.2f, 0.95f, 1.f, 0.95f);
    circle(bx + bw * progress, by + bh * 0.5f, 0.16f, 10, 0.2f, 1.f, 1.f, 1.f);

    snprintf(buf, sizeof(buf), "%d%%", (int)(progress * 100.f));
    float tw = text_w(buf, 0.055f);
    text_at(camx - tw * 0.5f, by + 0.22f, 0.055f, buf, 1, 1, 1, 0.9f);

    snprintf(buf, sizeof(buf), practice ? "PRAC %d" : "ATTEMPT %d", attempts);
    text_at(left, top - 0.15f, 0.048f, buf, 1, 1, 1, 0.75f);
    snprintf(buf, sizeof(buf), "* %d/%d", coins, coinTotal);
    text_at(left, top - 0.55f, 0.045f, buf, 1.f, 0.85f, 0.2f, 0.9f);

    /* pause button */
    rect(camx + view_hx - 1.15f, top - 0.15f, 0.8f, 0.8f, 0, 0, 0, 0.4f);
    if (state == ST_PAUSE) {
        tri(camx + view_hx - 0.95f, top, camx + view_hx - 0.5f, top + 0.25f,
            camx + view_hx - 0.95f, top + 0.5f, 1, 1, 1, 1);
    } else {
        rect(camx + view_hx - 0.95f, top + 0.05f, 0.14f, 0.5f, 1, 1, 1, 1);
        rect(camx + view_hx - 0.68f, top + 0.05f, 0.14f, 0.5f, 1, 1, 1, 1);
    }

    if (splash > 0 && state == ST_PLAY) {
        snprintf(buf, sizeof(buf), "ATTEMPT %d", attempts);
        text_at(camx - text_w(buf, 0.1f) * 0.5f, camy + 0.4f, 0.1f, buf, 1, 1, 1,
                clampf(splash * 1.4f, 0, 1));
    }
    if (state == ST_DEAD) {
        const char *m = "TAP TO RETRY";
        float s = 0.09f;
        text_at(camx - text_w(m, s) * 0.5f, camy + 0.2f, s, m, 1, 1, 1, 0.95f);
    }
    if (state == ST_WIN) {
        const char *m = "LEVEL COMPLETE";
        float s = 0.1f;
        text_at(camx - text_w(m, s) * 0.5f, camy + 0.6f, s, m, 0.3f, 1.f, 0.7f, 1.f);
        const char *m2 = level < 4 ? "TAP FOR NEXT" : "TAP TO CONTINUE";
        text_at(camx - text_w(m2, 0.07f) * 0.5f, camy - 0.3f, 0.07f, m2, 1, 1, 1, 0.9f);
    }
    if (state == ST_PAUSE) {
        rect(camx - view_hx, camy - view_hy, view_hx * 2, view_hy * 2, 0.02f, 0.01f, 0.08f, 0.45f);
        text_at(camx - text_w("PAUSE", 0.12f) * 0.5f, camy + 1.1f, 0.12f, "PAUSE", 1, 1, 1, 1);
        text_at(camx - text_w("RESUME", 0.07f) * 0.5f, camy + 0.2f, 0.07f, "RESUME", 0.3f, 1.f, 1.f, 1);
        text_at(camx - text_w("RETRY     MENU", 0.06f) * 0.5f, camy - 0.7f, 0.06f, "RETRY     MENU", 1, 1, 1, 0.9f);
    }
}

static int hit_btn(float mx, float my, float x, float y, float w, float h) {
    return mx >= x && mx <= x + w && my >= y && my <= y + h;
}

static float ui_x(float sx) {
    /* sx 0..g_w → world */
    return camx - view_hx + (sx / (float)g_w) * (view_hx * 2.f);
}
static float ui_y(float sy) {
    return camy + view_hy - (sy / (float)g_h) * (view_hy * 2.f);
}

static void draw_menu(float dt) {
    menu_rot += dt * 55.f;
    palette(0.2f);
    rect(camx - view_hx - 1, camy - view_hy - 1, view_hx * 2 + 2, view_hy * 2 + 2,
         0.07f, 0.03f, 0.16f, 1.f);
    int i;
    for (i = 0; i < 12; i++) {
        float bx = camx + sinf(ttime * 0.4f + i) * 6.f + i * 0.3f - 4.f;
        float by = camy + cosf(ttime * 0.3f + i * 1.3f) * 3.f;
        rect(bx, by, 0.8f, 0.8f, 0.15f, 0.08f, 0.28f, 0.35f);
    }
    rect(camx - view_hx, camy - view_hy, view_hx * 2, 1.6f, 0.04f, 0.02f, 0.1f, 1.f);
    rect(camx - view_hx, camy - view_hy + 1.52f, view_hx * 2, 0.07f, 0.2f, 0.95f, 1.f, 0.8f);

    rect_rot(camx, camy + 1.55f, 1.6f, 1.6f, menu_rot, skinA[skin][0], skinA[skin][1], skinA[skin][2], 1.f);
    rect_rot(camx, camy + 1.55f, 0.7f, 0.7f, menu_rot, skinB[skin][0], skinB[skin][1], skinB[skin][2], 1.f);

    const char *title = "CUBEZUM";
    float s = 0.16f;
    text_at(camx - text_w(title, s) * 0.5f, camy + 3.05f, s, title, 1, 1, 1, 1);

    const char *sub = "TAP TO PLAY";
    float pulse = 0.55f + 0.45f * sinf(ttime * 3.f);
    text_at(camx - text_w(sub, 0.08f) * 0.5f, camy - 0.35f, 0.08f, sub, 0.3f, 1.f, 1.f, pulse);

    const char *hint = "TAP CUBE TO RECOLOR";
    text_at(camx - text_w(hint, 0.045f) * 0.5f, camy - view_hy + 0.55f, 0.045f, hint, 1, 1, 1, 0.55f);
}

static void draw_select(void) {
    rect(camx - view_hx - 1, camy - view_hy - 1, view_hx * 2 + 2, view_hy * 2 + 2,
         0.07f, 0.03f, 0.16f, 1.f);
    const char *title = "SELECT LEVEL";
    text_at(camx - text_w(title, 0.09f) * 0.5f, camy + 3.35f, 0.09f, title, 1, 1, 1, 1);
    text_at(camx - text_w(practice ? "PRACTICE ON" : "PRACTICE OFF", 0.05f) * 0.5f,
            camy + 2.52f, 0.05f, practice ? "PRACTICE ON" : "PRACTICE OFF",
            practice ? 0.36f : 1.f, 1.f, practice ? 0.69f : 1.f, 1.f);

    const char *names[5] = {"PULSE", "SAWS", "SHIP", "VAULT", "RUSH"};
    int i;
    float cardW = 2.5f, gap = 0.28f;
    float total = 5 * cardW + 4 * gap;
    float x0 = camx - total * 0.5f;
    for (i = 0; i < 5; i++) {
        float x = x0 + i * (cardW + gap);
        float y = camy - 0.9f;
        rect(x, y, cardW, 3.1f, 0.12f, 0.08f, 0.22f, 1.f);
        rect(x + 0.07f, y + 0.07f, cardW - 0.14f, 2.96f, 0.18f, 0.1f, 0.32f, 1.f);
        text_at(x + 0.22f, y + 2.15f, 0.045f, names[i], 0.2f, 1.f, 1.f, 1.f);
        char b[32];
        snprintf(b, sizeof(b), "%d%%", bestp[i]);
        text_at(x + 0.35f, y + 1.15f, 0.05f, b, 1, 1, 1, 0.85f);
        snprintf(b, sizeof(b), "*%d", coinsBest[i]);
        text_at(x + 0.45f, y + 0.4f, 0.045f, b, 1.f, 0.85f, 0.2f, 0.9f);
    }
    const char *back = "TAP LEVEL  OR  BACK BELOW";
    text_at(camx - text_w(back, 0.04f) * 0.5f, camy - 2.7f, 0.04f, back, 1, 1, 1, 0.6f);
}

static void render(void) {
    float aspect = (g_h > 0) ? (float)g_w / (float)g_h : 1.777f;
    view_hy = 5.2f;
    view_hx = view_hy * aspect;
    if (state == ST_MENU || state == ST_SELECT) {
        camx = 0.f; camy = 3.2f;
    }
    glViewport(0, 0, g_w, g_h);
    glClearColor(0.05f, 0.02f, 0.1f, 1);
    glClear(GL_COLOR_BUFFER_BIT);
    glEnable(GL_BLEND);
    glBlendFunc(GL_SRC_ALPHA, GL_ONE_MINUS_SRC_ALPHA);
    nv = 0;
    if (state == ST_MENU) draw_menu(0);
    else if (state == ST_SELECT) draw_select();
    else {
        draw_world();
        hud_play();
    }
    flush();
    eglSwapBuffers(g_dpy, g_surf);
}

static void on_touch(float sx, float sy, int down) {
    float wx = ui_x(sx), wy = ui_y(sy);
    if (!down) { hold = 0; return; }
    if (state == ST_PLAY && sx > g_w * 0.88f && sy < g_h * 0.18f) {
        state = ST_PAUSE; hold = 0; tap = 0; return;
    }
    if (state == ST_PAUSE) {
        if (sx > g_w * 0.88f && sy < g_h * 0.18f) { state = ST_PLAY; return; }
        if (wy > camy + 0.0f) { state = ST_PLAY; return; }
        if (wx < camx) { attempts++; state = ST_PLAY; reset_run(); return; }
        state = ST_MENU; return;
    }
    hold = 1;
    tap = 1;
    if (state == ST_MENU) {
        if (wx > camx - 1.2f && wx < camx + 1.2f && wy > camy + 0.6f && wy < camy + 2.5f) {
            skin = (skin + 1) % 6;
            tap = 0; hold = 0;
            return;
        }
        state = ST_SELECT;
        tap = 0;
        return;
    }
    if (state == ST_SELECT) {
        int i;
        float cardW = 2.5f, gap = 0.28f;
        float total = 5 * cardW + 4 * gap;
        float x0 = camx - total * 0.5f;
        if (wy > camy + 2.3f && wy < camy + 3.1f) { practice = !practice; tap = 0; return; }
        if (wy < camy - 2.2f) { state = ST_MENU; tap = 0; return; }
        for (i = 0; i < 5; i++) {
            float x = x0 + i * (cardW + gap);
            float y = camy - 0.9f;
            if (hit_btn(wx, wy, x, y, cardW, 3.1f)) {
                level = i;
                attempts = 1;
                state = ST_PLAY;
                reset_run();
                tap = 0;
                return;
            }
        }
        tap = 0;
    }
}

static int32_t on_input(struct android_app *app, AInputEvent *ev) {
    (void)app;
    if (AInputEvent_getType(ev) == AINPUT_EVENT_TYPE_MOTION) {
        int action = AMotionEvent_getAction(ev);
        int masked = action & AMOTION_EVENT_ACTION_MASK;
        int idx = (action & AMOTION_EVENT_ACTION_POINTER_INDEX_MASK) >>
                  AMOTION_EVENT_ACTION_POINTER_INDEX_SHIFT;
        float x = AMotionEvent_getX(ev, idx);
        float y = AMotionEvent_getY(ev, idx);
        if (masked == AMOTION_EVENT_ACTION_DOWN || masked == AMOTION_EVENT_ACTION_POINTER_DOWN)
            on_touch(x, y, 1);
        else if (masked == AMOTION_EVENT_ACTION_UP ||
                 masked == AMOTION_EVENT_ACTION_POINTER_UP ||
                 masked == AMOTION_EVENT_ACTION_CANCEL)
            on_touch(x, y, 0);
        return 1;
    }
    if (AInputEvent_getType(ev) == AINPUT_EVENT_TYPE_KEY) {
        if (AKeyEvent_getKeyCode(ev) == AKEYCODE_BACK &&
            AKeyEvent_getAction(ev) == AKEY_EVENT_ACTION_DOWN) {
            if (state == ST_PLAY) { state = ST_PAUSE; return 1; }
            if (state != ST_MENU) { state = ST_MENU; return 1; }
        }
        if (AKeyEvent_getKeyCode(ev) == AKEYCODE_VOLUME_UP ||
            AKeyEvent_getKeyCode(ev) == AKEYCODE_VOLUME_DOWN)
            return 0;
    }
    return 0;
}

static int egl_init(ANativeWindow *win) {
    g_dpy = eglGetDisplay(EGL_DEFAULT_DISPLAY);
    eglInitialize(g_dpy, 0, 0);
    const EGLint attribs[] = {
        EGL_SURFACE_TYPE, EGL_WINDOW_BIT,
        EGL_RENDERABLE_TYPE, EGL_OPENGL_ES2_BIT,
        EGL_BLUE_SIZE, 8, EGL_GREEN_SIZE, 8, EGL_RED_SIZE, 8, EGL_ALPHA_SIZE, 8,
        EGL_NONE
    };
    EGLint n = 0;
    eglChooseConfig(g_dpy, attribs, &g_cfg, 1, &n);
    if (!n) return 0;
    EGLint fmt;
    eglGetConfigAttrib(g_dpy, g_cfg, EGL_NATIVE_VISUAL_ID, &fmt);
    ANativeWindow_setBuffersGeometry(win, 0, 0, fmt);
    g_surf = eglCreateWindowSurface(g_dpy, g_cfg, win, NULL);
    const EGLint ctxa[] = { EGL_CONTEXT_CLIENT_VERSION, 2, EGL_NONE };
    g_ctx = eglCreateContext(g_dpy, g_cfg, EGL_NO_CONTEXT, ctxa);
    if (eglMakeCurrent(g_dpy, g_surf, g_surf, g_ctx) == EGL_FALSE) return 0;
    eglQuerySurface(g_dpy, g_surf, EGL_WIDTH, &g_w);
    eglQuerySurface(g_dpy, g_surf, EGL_HEIGHT, &g_h);
    make_prog();
    glDisable(GL_DEPTH_TEST);
    g_ready = 1;
    last_t = now_sec();
    LOGI("GL %d x %d", g_w, g_h);
    return 1;
}
static void egl_term(void) {
    if (g_dpy != EGL_NO_DISPLAY) {
        eglMakeCurrent(g_dpy, EGL_NO_SURFACE, EGL_NO_SURFACE, EGL_NO_CONTEXT);
        if (g_ctx != EGL_NO_CONTEXT) eglDestroyContext(g_dpy, g_ctx);
        if (g_surf != EGL_NO_SURFACE) eglDestroySurface(g_dpy, g_surf);
        eglTerminate(g_dpy);
    }
    g_dpy = EGL_NO_DISPLAY;
    g_ctx = EGL_NO_CONTEXT;
    g_surf = EGL_NO_SURFACE;
    g_ready = 0;
}

static void on_cmd(struct android_app *app, int32_t cmd) {
    switch (cmd) {
    case APP_CMD_INIT_WINDOW:
        if (app->window) egl_init(app->window);
        break;
    case APP_CMD_TERM_WINDOW:
        egl_term();
        break;
    case APP_CMD_GAINED_FOCUS:
        break;
    case APP_CMD_LOST_FOCUS:
        hold = 0;
        if (state == ST_PLAY) state = ST_PAUSE;
        break;
    default: break;
    }
}

void android_main(struct android_app *app) {
    g_app = app;
    app->userData = NULL;
    app->onAppCmd = on_cmd;
    app->onInputEvent = on_input;
    srand(1);
    state = ST_MENU;
    last_t = now_sec();
    acc = 0;

    while (1) {
        int events;
        struct android_poll_source *source;
        int ident;
        while ((ident = ALooper_pollAll(g_ready ? 0 : -1, NULL, &events, (void **)&source)) >= 0) {
            if (source) source->process(app, source);
            if (app->destroyRequested) {
                egl_term();
                return;
            }
        }
        if (!g_ready) continue;
        double t = now_sec();
        float dt = (float)(t - last_t);
        last_t = t;
        if (dt > 0.05f) dt = 0.05f;
        acc += dt;
        ttime += dt;
        while (acc >= 1.f / 60.f) {
            if (state == ST_PLAY || state == ST_DEAD || state == ST_WIN)
                update_play(1.f / 60.f);
            acc -= 1.f / 60.f;
        }
        /* refresh size */
        EGLint nw, nh;
        eglQuerySurface(g_dpy, g_surf, EGL_WIDTH, &nw);
        eglQuerySurface(g_dpy, g_surf, EGL_HEIGHT, &nh);
        if (nw > 0 && nh > 0) { g_w = nw; g_h = nh; }
        render();
    }
}
