#!/usr/bin/env python3
"""A newspaper on a worn wooden desk under a brass magnifying glass, for the terminal (truecolor half blocks, no dependencies).

Run:       python3 paperlens.py [--zoom Z] [--still] [--seed N]
Snapshot:  python3 paperlens.py --at 3   (one plain-text frame at t = 3 s, the glass drifting on its own)
Checks:    python3 paperlens.py --selftest | --dump-twin

Keys:  click or drag aim the glass · arrows move it · - / + magnification · Space pause · Q/Esc quit

The PAGE section below is a line-for-line port of the pure code in the three.js page (ThreeJSPaperLens/index.html):
lampInWorld, focusOffset and the light constants, wrapLines, setColumn and paintPaper (drawn into a recording
canvas), resize, aimAt, setZoom, the HDR loader's callback, toScreen and the whole animation-loop body, plus the
three.js r170 Matrix4/Vector3/Vector2/PerspectiveCamera methods they call. checks/js-twin.mjs runs the page's own
code and compares every frame.
"""
import argparse
import base64
import json
import math
import os
import random
import re
import select
import shutil
import signal
import struct
import sys
import time
import zlib

try:
    import termios
    import tty
except ImportError:  # non-POSIX: run without keyboard or mouse controls
    termios = tty = None

CONTROL = False      # --selftest-control: the room photo turned upside down (ENV_ROT.x negated), so the checks must fail


def lehmer(seed):
    """The minimal standard generator: s = s * 16807 % 2147483647, returned as s / 2147483647."""
    s = seed

    def rand():
        nonlocal s
        s = (s * 16807) % 2147483647
        return s / 2147483647
    return rand


def js_num(x):
    """JavaScript's Number.prototype.toString(): what a template string like `${size}px` prints."""
    if x != x:
        return "NaN"
    if x == 0:
        return "0"
    if x in (math.inf, -math.inf):
        return "Infinity" if x > 0 else "-Infinity"
    sign = "-" if x < 0 else ""
    r = repr(float(abs(x)))                     # the shortest round-trip digits, as JS also picks
    mant, _, exp = r.partition("e")
    ip, _, fp = mant.partition(".")
    digits = ip + fp
    n = len(ip) + (int(exp) if exp else 0)      # value = 0.digits x 10^n
    k0 = len(digits) - len(digits.lstrip("0"))
    digits, n = digits[k0:], n - k0
    digits = digits.rstrip("0") or "0"
    k = len(digits)
    if k <= n <= 21:
        return sign + digits + "0" * (n - k)
    if 0 < n <= 21:
        return sign + digits[:n] + "." + digits[n:]
    if -6 < n <= 0:
        return sign + "0." + "0" * (-n) + digits
    e = n - 1
    es = ("+" if e >= 0 else "-") + str(abs(e))
    return sign + (digits if k == 1 else digits[0] + "." + digits[1:]) + "e" + es


def js_round(x):
    """Math.round: halves go up."""
    return math.floor(x + 0.5)


# ================================ PAGE (port of index.html's pure code) ================================
# ---------- three.js r170, the methods the page calls (same operation order) ----------
DEG2RAD = math.pi / 180


def mat4_rotation_from_euler(x, y, z):
    """Matrix4.makeRotationFromEuler, order XYZ. Elements column-major, as three.js stores them."""
    te = [1.0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 1.0]
    a, b = math.cos(x), math.sin(x)
    c, d = math.cos(y), math.sin(y)
    e, f = math.cos(z), math.sin(z)
    ae, af, be, bf = a * e, a * f, b * e, b * f
    te[0] = c * e
    te[4] = - c * f
    te[8] = d
    te[1] = af + be * d
    te[5] = ae - bf * d
    te[9] = - b * c
    te[2] = bf - ae * d
    te[6] = be + af * d
    te[10] = a * c
    te[3] = 0.0
    te[7] = 0.0
    te[11] = 0.0
    te[12] = 0.0
    te[13] = 0.0
    te[14] = 0.0
    te[15] = 1.0
    return te


def mat4_transpose(m):
    te = list(m)
    te[1], te[4] = te[4], te[1]
    te[2], te[8] = te[8], te[2]
    te[6], te[9] = te[9], te[6]
    te[3], te[12] = te[12], te[3]
    te[7], te[13] = te[13], te[7]
    te[11], te[14] = te[14], te[11]
    return te


def mat4_compose(px, py, pz):
    """Matrix4.compose with the identity quaternion and unit scale (the camera never turns)."""
    x, y, z, w = 0.0, 0.0, 0.0, 1.0
    x2, y2, z2 = x + x, y + y, z + z
    xx, xy, xz = x * x2, x * y2, x * z2
    yy, yz, zz = y * y2, y * z2, z * z2
    wx, wy, wz = w * x2, w * y2, w * z2
    sx = sy = sz = 1.0
    return [(1 - (yy + zz)) * sx, (xy + wz) * sx, (xz - wy) * sx, 0,
            (xy - wz) * sy, (1 - (xx + zz)) * sy, (yz + wx) * sy, 0,
            (xz + wy) * sz, (yz - wx) * sz, (1 - (xx + yy)) * sz, 0,
            px, py, pz, 1]


def mat4_invert(te):
    n11, n21, n31, n41 = te[0], te[1], te[2], te[3]
    n12, n22, n32, n42 = te[4], te[5], te[6], te[7]
    n13, n23, n33, n43 = te[8], te[9], te[10], te[11]
    n14, n24, n34, n44 = te[12], te[13], te[14], te[15]
    t11 = n23 * n34 * n42 - n24 * n33 * n42 + n24 * n32 * n43 - n22 * n34 * n43 - n23 * n32 * n44 + n22 * n33 * n44
    t12 = n14 * n33 * n42 - n13 * n34 * n42 - n14 * n32 * n43 + n12 * n34 * n43 + n13 * n32 * n44 - n12 * n33 * n44
    t13 = n13 * n24 * n42 - n14 * n23 * n42 + n14 * n22 * n43 - n12 * n24 * n43 - n13 * n22 * n44 + n12 * n23 * n44
    t14 = n14 * n23 * n32 - n13 * n24 * n32 - n14 * n22 * n33 + n12 * n24 * n33 + n13 * n22 * n34 - n12 * n23 * n34
    det = n11 * t11 + n21 * t12 + n31 * t13 + n41 * t14
    if det == 0:
        return [0] * 16
    det_inv = 1 / det
    return [
        t11 * det_inv,
        (n24 * n33 * n41 - n23 * n34 * n41 - n24 * n31 * n43 + n21 * n34 * n43 + n23 * n31 * n44 - n21 * n33 * n44) * det_inv,
        (n22 * n34 * n41 - n24 * n32 * n41 + n24 * n31 * n42 - n21 * n34 * n42 - n22 * n31 * n44 + n21 * n32 * n44) * det_inv,
        (n23 * n32 * n41 - n22 * n33 * n41 - n23 * n31 * n42 + n21 * n33 * n42 + n22 * n31 * n43 - n21 * n32 * n43) * det_inv,
        t12 * det_inv,
        (n13 * n34 * n41 - n14 * n33 * n41 + n14 * n31 * n43 - n11 * n34 * n43 - n13 * n31 * n44 + n11 * n33 * n44) * det_inv,
        (n14 * n32 * n41 - n12 * n34 * n41 - n14 * n31 * n42 + n11 * n34 * n42 + n12 * n31 * n44 - n11 * n32 * n44) * det_inv,
        (n12 * n33 * n41 - n13 * n32 * n41 + n13 * n31 * n42 - n11 * n33 * n42 - n12 * n31 * n43 + n11 * n32 * n43) * det_inv,
        t13 * det_inv,
        (n14 * n23 * n41 - n13 * n24 * n41 - n14 * n21 * n43 + n11 * n24 * n43 + n13 * n21 * n44 - n11 * n23 * n44) * det_inv,
        (n12 * n24 * n41 - n14 * n22 * n41 + n14 * n21 * n42 - n11 * n24 * n42 - n12 * n21 * n44 + n11 * n22 * n44) * det_inv,
        (n13 * n22 * n41 - n12 * n23 * n41 - n13 * n21 * n42 + n11 * n23 * n42 + n12 * n21 * n43 - n11 * n22 * n43) * det_inv,
        t14 * det_inv,
        (n13 * n24 * n31 - n14 * n23 * n31 + n14 * n21 * n33 - n11 * n24 * n33 - n13 * n21 * n34 + n11 * n23 * n34) * det_inv,
        (n14 * n22 * n31 - n12 * n24 * n31 - n14 * n21 * n32 + n11 * n24 * n32 + n12 * n21 * n34 - n11 * n22 * n34) * det_inv,
        (n12 * n23 * n31 - n13 * n22 * n31 + n13 * n21 * n32 - n11 * n23 * n32 - n12 * n21 * n33 + n11 * n22 * n33) * det_inv,
    ]


def mat4_perspective(left, right, top, bottom, near, far):
    """Matrix4.makePerspective, WebGL clip space."""
    x = 2 * near / (right - left)
    y = 2 * near / (top - bottom)
    a = (right + left) / (right - left)
    b = (top + bottom) / (top - bottom)
    c = - (far + near) / (far - near)
    d = (- 2 * far * near) / (far - near)
    return [x, 0, 0, 0, 0, y, 0, 0, a, b, c, -1, 0, 0, d, 0]


def v3_apply_matrix4(v, e):
    x, y, z = v
    w = 1 / (e[3] * x + e[7] * y + e[11] * z + e[15])
    return ((e[0] * x + e[4] * y + e[8] * z + e[12]) * w,
            (e[1] * x + e[5] * y + e[9] * z + e[13]) * w,
            (e[2] * x + e[6] * y + e[10] * z + e[14]) * w)


def v3_normalize(v):
    """Vector3.normalize: divideScalar(length() || 1), and divideScalar multiplies by the reciprocal."""
    x, y, z = v
    s = 1 / (math.sqrt(x * x + y * y + z * z) or 1)
    return (x * s, y * s, z * s)


class PerspectiveCamera:
    """The few parts of THREE.PerspectiveCamera the page's maths reads: aspect, the projection, the view matrix, the view offset."""

    def __init__(self, fov, aspect, near, far):
        self.fov, self.aspect, self.near, self.far, self.zoom = fov, aspect, near, far, 1
        self.view = None             # (full_width, full_height, x, y, width, height) while a view offset is set
        self.position = (0.0, 0.0, 0.0)
        self.projection_matrix = [0.0] * 16
        self.matrix_world_inverse = [0.0] * 16
        self.update_projection_matrix()

    def update_projection_matrix(self):
        near = self.near
        top = near * math.tan(DEG2RAD * 0.5 * self.fov) / self.zoom
        height = 2 * top
        width = self.aspect * height
        left = - 0.5 * width
        if self.view is not None:
            full_width, full_height, x, y, view_width, view_height = self.view
            left += x * width / full_width
            top -= y * height / full_height
            width *= view_width / full_width
            height *= view_height / full_height
        self.projection_matrix = mat4_perspective(left, left + width, top, top - height, near, self.far)

    def set_view_offset(self, full_width, full_height, x, y, width, height):
        self.aspect = full_width / full_height
        self.view = (full_width, full_height, x, y, width, height)
        self.update_projection_matrix()

    def clear_view_offset(self):
        self.view = None
        self.update_projection_matrix()

    def update_matrix_world(self):
        self.matrix_world_inverse = mat4_invert(mat4_compose(*self.position))


def project(v, cam):
    """Vector3.project: the world-to-view matrix, then the projection."""
    return v3_apply_matrix4(v3_apply_matrix4(v, cam.matrix_world_inverse), cam.projection_matrix)


def clamp(value, lo, hi):
    """MathUtils.clamp."""
    return max(lo, min(hi, value))


# ---------- light: the photographed room (index.html lines 106-157) ----------
ENV_ROT = (math.pi / 2, 0.0, -math.pi / 2)         # line 112, Euler XYZ


def env_lookup_matrix(env_rot):
    """Line 115: the matrix three.js applies to a world direction before it looks the photo up."""
    return mat4_rotation_from_euler(-env_rot[0], -env_rot[1], -env_rot[2])


ENV_LOOKUP = env_lookup_matrix(ENV_ROT)


def lamp_in_world(photo_dir, lookup):
    """Line 118: photo direction (y up) of a light in the HDR -> the same direction in this scene."""
    return v3_normalize(v3_apply_matrix4(photo_dir, mat4_transpose(lookup)))


def focus_offset(lamp, height):
    """Line 122: where light from direction `lamp` through a point `height` above the paper lands, relative to it."""
    return (-lamp[0] / lamp[2] * height, -lamp[1] / lamp[2] * height)


LAMP_PHOTO = (-0.5093, 0.7376, 0.4433)              # line 127: the brightest ceiling lamp in the photo
LAMP = lamp_in_world(LAMP_PHOTO, ENV_LOOKUP)        # line 128
ENV_FILL = 0.891 * math.pi                          # line 136: the stand-in ambient until the HDR lands
ENV_FADE = 0.5                                      # line 137: seconds of crossfade once the HDR lands
KEY_COLOR, KEY_INTENSITY = 0xfff4e8, 1.2            # line 142: DirectionalLight(0xfff4e8, 1.2)
EXPOSURE = 0.85                                     # line 97: toneMappingExposure, NeutralToneMapping (line 95)
PAPER_BG = 0xf3eee4                                 # line 104: scene.background
CAM_Z = 10                                          # line 153
FOV, NEAR, FAR = 30, 0.1, 50                        # line 154: PerspectiveCamera(30, 1, 0.1, 50)

# ---------- the newspaper (lines 159-330) ----------
STORY = [
    'For as long as people have read small print, they have reached for a curve of glass. Long before spectacles, scribes in medieval Europe laid reading stones, polished domes of glass or rock crystal, straight onto the page and watched the letters swell beneath them.',
    'The idea is older than the tool. Around the year 1015, Ibn al-Haytham finished his Book of Optics in Cairo, describing how light travels in straight lines and bends as it passes from one material into another. Two and a half centuries later, Roger Bacon wrote in his Opus Majus that a segment of a glass sphere, laid on letters, makes them appear larger.',
    'Spectacles followed in northern Italy near the end of the thirteenth century, and the reading glass on a handle became an ordinary object on desks and counters. The rule behind all of them waited until 1621, when Willebrord Snellius found the law of refraction: the sines of the angles on either side of a surface keep a fixed ratio, set by the two materials.',
    'A magnifying glass is that law put to work twice. Light from the page enters the curved face, bends toward the thick centre, leaves through the second face and bends again. To the eye it seems to come from a larger page, further away. Hold the glass closer to the paper and the effect softens; lift it and the letters grow until, past the focal point, they turn upside down.',
    'The edges tell the rest of the story. Glass bends blue light a little more than red, so near the rim the letters gain thin coloured fringes, and the outer zone stretches the page more than the middle. Lens makers spent centuries grinding those faults away. A cheap reading glass still shows them, and they are the reason a magnified line looks alive.',
    'Today most reading is done on screens that can enlarge text with a gesture. The curved glass has not gone away. It sits in phone cameras, in eyeglasses, in the jeweller\'s loupe and in the stamp collector\'s drawer, doing exactly what the reading stone did: taking a little light from a small thing and handing it to the eye at a size we can use.',
]
BRIEFS = [
    ['Crown glass', 'Common optical glass bends light by about one and a half times as much as air. Its refractive index, near 1.52, sets how strongly a lens of a given curve can magnify.'],
    ['Focal point', 'A simple magnifier works best with the page just inside its focal length. Move it further away and the image flips and blurs.'],
    ['Colour fringes', 'Chromatic aberration comes from dispersion: each colour has its own refractive index, so each comes to a slightly different focus.'],
    ['Reading stones', 'Medieval readers slid a smooth dome of glass along the line. It needed no frame and no handle, and it could not be dropped far.'],
    ['Weather', 'Clear and bright. Good light for reading at the window, and for burning a small hole in a leaf with a careful hand.'],
]
SERIF = '"Source Serif 4", Georgia, "Times New Roman", serif'
DISPLAY = '"Playfair Display", Georgia, serif'
BLACKLETTER = '"UnifrakturMaguntia", "Old English Text MT", Georgia, serif'

# The browser measures text with the page's web fonts; Python has none. measure_text uses these advance widths (in
# ems, close to Source Serif 4's) and BOLD_WIDTH for weights of 600 and up. checks/js-twin.mjs gives the page's
# paintPaper a canvas that measures with this same table, so the layout is the page's own code on both sides.
CHAR_EM = {}
for _chars, _w in (("il.,:;'!|", 0.28), ("jft()[]-·\"", 0.35), ("rsz/\\ ", 0.4), ("c", 0.45),
                   ("abdeghknopquvxy0123456789?$#_*+=<>~^`{}", 0.53), ("mw", 0.8), ("IJ", 0.38), ("MW", 0.9),
                   ("%&@", 0.8)):
    for _c in _chars:
        CHAR_EM[_c] = _w
for _c in "ABCDEFGHKLNOPQRSTUVXYZ":
    CHAR_EM[_c] = 0.68
CHAR_EM_DEFAULT = 0.55
BOLD_WIDTH = 1.06
FONT_SIZE_RE = re.compile(r"([0-9.eE+-]+)px")


class Measured:
    def __init__(self, width):
        self.width = width


class Canvas2D:
    """A recording CanvasRenderingContext2D: every call and every state assignment the page makes, in order."""
    PROPS = {"fill_style": "fillStyle", "stroke_style": "strokeStyle", "text_baseline": "textBaseline",
             "font": "font", "text_align": "textAlign", "line_width": "lineWidth"}

    def __init__(self):
        object.__setattr__(self, "ops", [])
        object.__setattr__(self, "font", "10px sans-serif")
        object.__setattr__(self, "_cache", {})

    def __setattr__(self, name, value):
        self.ops.append(["set", self.PROPS[name], "gradient" if isinstance(value, Gradient) else value])
        object.__setattr__(self, name, value)

    def measure_text(self, text):
        key = (self.font, text)
        w = self._cache.get(key)
        if w is None:
            size = float(FONT_SIZE_RE.search(self.font).group(1))
            weight = next((int(t) for t in self.font.split(" ") if t.isdigit()), 400)
            em = 0.0
            for ch in text:
                em += CHAR_EM.get(ch, CHAR_EM_DEFAULT)
            w = em * size * (BOLD_WIDTH if weight >= 600 else 1)
            self._cache[key] = w
        return Measured(w)

    def fill_rect(self, x, y, w, h):
        self.ops.append(["fillRect", x, y, w, h])

    def fill_text(self, text, x, y):
        self.ops.append(["fillText", text, x, y])

    def begin_path(self):
        self.ops.append(["beginPath"])

    def move_to(self, x, y):
        self.ops.append(["moveTo", x, y])

    def line_to(self, x, y):
        self.ops.append(["lineTo", x, y])

    def stroke(self):
        self.ops.append(["stroke"])

    def save(self):
        self.ops.append(["save"])

    def restore(self):
        self.ops.append(["restore"])

    def rect(self, x, y, w, h):
        self.ops.append(["rect", x, y, w, h])

    def clip(self):
        self.ops.append(["clip"])

    def arc(self, x, y, r, a0, a1):
        self.ops.append(["arc", x, y, r, a0, a1])

    def fill(self):
        self.ops.append(["fill"])

    def create_linear_gradient(self, x0, y0, x1, y1):
        self.ops.append(["createLinearGradient", x0, y0, x1, y1])
        return Gradient(self.ops, (x0, y0, x1, y1))


class Gradient:
    def __init__(self, ops, line):
        self.ops, self.line, self.stops = ops, line, []

    def add_color_stop(self, o, col):
        self.ops.append(["addColorStop", o, col])
        self.stops.append((o, col))


def wrap_lines(g, text, width):
    """Line 179."""
    words = text.split(' ')
    lines = []
    line = ''
    for w in words:
        test = line + ' ' + w if line else w
        if g.measure_text(test).width > width and line:
            lines.append(line)
            line = w
        else:
            line = test
    if line:
        lines.append(line)
    return lines


def set_column(g, paragraphs, x, y, width, bottom, size, lead):
    """Line 191: lay text into a column, top to bottom; returns the y where it stopped."""
    g.font = '400 %spx %s' % (js_num(size), SERIF)
    i = 0
    while y < bottom:
        para = paragraphs[i % len(paragraphs)]
        lines = wrap_lines(g, para, width)
        k = 0
        while k < len(lines) and y < bottom:
            # Justify every line but the last of a paragraph, as newspapers do.
            words = lines[k].split(' ')
            last = k == len(lines) - 1 or len(words) < 2
            if last:
                g.fill_text(lines[k], x, y)
            else:
                natural = g.measure_text(lines[k].replace(' ', '')).width
                gap = (width - natural) / (len(words) - 1)
                cx = x
                for w in words:
                    g.fill_text(w, cx, y)
                    cx += g.measure_text(w).width + gap
            y += lead
            k += 1
        y += lead * 0.4
        i += 1
    return y


class PaperState:
    fonts_ready = False      # line 215: set once the newspaper faces have loaded, or FONT_WAIT has passed
    random = random.random   # the page's Math.random; the twin check and --seed put a seeded one here


def paint_paper(g, W, H):
    """Line 216: newsprint, then (once the fonts are ready) the masthead, the lead story, the photo and In Brief."""
    # Newsprint: warm off-white, faint fibre speckle, a soft centre fold.
    g.fill_style = '#f3eee4'
    g.fill_rect(0, 0, W, H)
    grain = max(1, W / 4096)             # an 8192 canvas keeps the speckle the size it is at 4096
    i = 0
    while i < W * H / (900 * grain * grain):
        g.fill_style = 'rgba(120, 100, 70, %s)' % js_num(PaperState.random() * 0.06)
        g.fill_rect(PaperState.random() * W, PaperState.random() * H, (1 + PaperState.random() * 2) * grain, grain)
        i += 1
    fold = g.create_linear_gradient(0, H * 0.48, 0, H * 0.52)
    fold.add_color_stop(0, 'rgba(90, 70, 40, 0)')
    fold.add_color_stop(0.5, 'rgba(90, 70, 40, 0.07)')
    fold.add_color_stop(1, 'rgba(90, 70, 40, 0)')
    g.fill_style = fold
    g.fill_rect(0, H * 0.48, W, H * 0.04)

    if not PaperState.fonts_ready:
        return

    M = W * 0.04                         # outer margin
    ink = '#1d1a16'
    g.fill_style = ink
    g.stroke_style = ink
    g.text_baseline = 'alphabetic'
    # Masthead
    mast = min(W * 0.075, H * 0.12)
    g.font = '400 %spx %s' % (js_num(mast), BLACKLETTER)
    g.text_align = 'center'
    g.fill_text('The Daily Lens', W / 2, M + mast * 0.85)
    y = M + mast * 1.15
    g.line_width = max(2, W / 900)
    g.begin_path()
    g.move_to(M, y)
    g.line_to(W - M, y)
    g.stroke()
    small = max(14, W / 140)
    g.font = '600 %spx %s' % (js_num(small), SERIF)
    y += small * 1.5
    g.text_align = 'left'
    g.fill_text('Bangkok · Wednesday, 11 November 2026', M, y)
    g.text_align = 'right'
    g.fill_text('Vol. CLXXII · No. 312 · Price 20 baht', W - M, y)
    y += small * 0.8
    g.line_width = max(1, W / 2000)
    g.begin_path()
    g.move_to(M, y)
    g.line_to(W - M, y)
    g.stroke()
    g.begin_path()
    g.move_to(M, y + small * 0.25)
    g.line_to(W - M, y + small * 0.25)
    g.stroke()
    g.text_align = 'left'

    # Columns: five on a wide page, two on a tall one. The lead story spans most of them.
    cols = 5 if W / H > 1.2 else 2
    gutter = W * 0.018
    col_w = (W - 2 * M - gutter * (cols - 1)) / cols
    lead_cols = 4 if cols == 5 else 2
    lead_w = col_w * lead_cols + gutter * (lead_cols - 1)
    y += small * 2.4
    top = y
    # Lead headline
    hs = min(W * 0.045, H * 0.07)
    g.font = '900 %spx %s' % (js_num(hs), DISPLAY)
    head = wrap_lines(g, 'Glass Bends the Light, and Readers Lean Closer', lead_w)
    for l in head:
        g.fill_text(l, M, y + hs * 0.8)
        y += hs * 1.08
    deck = max(16, hs * 0.38)
    g.font = 'italic 400 %spx %s' % (js_num(deck), SERIF)
    for l in wrap_lines(g, 'From medieval reading stones to the curve of a phone camera, the oldest trick in optics still makes small print readable', lead_w):
        g.fill_text(l, M, y + deck)
        y += deck * 1.3
    y += deck * 0.6
    g.font = '600 %spx %s' % (js_num(small), SERIF)
    g.fill_text('BY OUR SCIENCE CORRESPONDENT', M, y + small)
    y += small * 2
    bottom = H - M
    body = max(11, W / 150)
    lead = body * 1.32
    # Halftone photo block in the first lead column, with a caption.
    photo_h = min((bottom - y) * 0.36, col_w * 0.8)
    px, py = M, y
    g.save()
    g.begin_path()
    g.rect(px, py, col_w, photo_h)
    g.clip()
    dot = max(4, W / 420)
    yy = py
    while yy < py + photo_h:
        xx = px
        while xx < px + col_w:
            # A soft round lens shape in halftone dots: darker toward the rim.
            u, v = (xx - px) / col_w - 0.5, (yy - py) / photo_h - 0.5
            r = math.hypot(u * 1.2, v)
            tone = 0.25 + 0.6 * math.pow(r / 0.38, 3) if r < 0.38 else 0.35 + 0.25 * math.sin(xx * 0.01 + yy * 0.02)
            g.begin_path()
            g.arc(xx + dot / 2, yy + dot / 2, (dot / 2) * min(1, tone), 0, math.pi * 2)
            g.fill()
            xx += dot
        yy += dot
    g.restore()
    g.font = 'italic 400 %spx %s' % (js_num(body * 0.92), SERIF)
    cy = py + photo_h + body * 1.3
    for l in wrap_lines(g, 'A reading glass, photographed in a shop window. The rim stretches the street behind it.', col_w):
        g.fill_text(l, px, cy)
        cy += body * 1.15
    cy += body * 0.6
    set_column(g, STORY, px, cy, col_w, bottom, body, lead)
    for c in range(1, lead_cols):
        set_column(g, STORY[c % len(STORY):] + STORY[0:c % len(STORY)], M + c * (col_w + gutter), y, col_w, bottom, body, lead)
    # Column rules
    g.line_width = max(1, W / 3000)
    for c in range(1, cols):
        rx = M + c * (col_w + gutter) - gutter / 2
        g.begin_path()
        g.move_to(rx, y if c < lead_cols else top)
        g.line_to(rx, bottom)
        g.stroke()
    # "In Brief" side column on wide pages.
    if cols == 5:
        bx = M + lead_cols * (col_w + gutter)
        by = top
        g.font = '700 %spx %s' % (js_num(hs * 0.42), DISPLAY)
        g.fill_text('In Brief', bx, by + hs * 0.4)
        by += hs * 0.7
        for t, txt in BRIEFS:
            if by > bottom - lead * 3:
                break
            g.font = '700 %spx %s' % (js_num(body * 1.15), DISPLAY)
            g.fill_text(t, bx, by + body)
            by += body * 1.6
            g.font = '400 %spx %s' % (js_num(body), SERIF)
            for l in wrap_lines(g, txt, col_w):
                if by > bottom:
                    break
                g.fill_text(l, bx, by + body)
                by += lead
            by += lead * 0.8
            g.begin_path()
            g.move_to(bx + col_w * 0.35, by)
            g.line_to(bx + col_w * 0.65, by)
            g.stroke()
            by += lead


# ---------- the desk, the caustic and the glass (lines 341-495) ----------
PAGE_FILL = 0.92                                    # line 341: the page covers 92% of the view
DESK_W, DESK_H, TILE = 40, 30, 9.2                  # line 346: desk size and one 55 cm wood tile
DESK_Z = -0.02                                      # line 361
CAUSTIC_Z = 0.02                                    # line 383
CAUSTIC_STOPS = ((0, (255, 240, 200, 0.85)), (0.35, (255, 230, 180, 0.35)), (1, (255, 230, 180, 0)))   # line 380
ZOOM_DEFAULT = 2.4                                  # line 405: uZoom
ZOOM_MIN, ZOOM_MAX, ZOOM_STEP, WHEEL_STEP = 1.4, 4.5, 0.3, 0.2   # lines 599-604
RIM_TUBE = 0.07                                     # line 458: TorusGeometry(1.0, 0.07, ...)
BRASS_COLOR, BRASS_ROUGH, BRASS_CC, BRASS_CC_ROUGH = 0xb48a4a, 0.28, 0.4, 0.2     # line 457
FERRULE_R, FERRULE_LEN, FERRULE_Y = 0.1, 0.35, -1.22                             # lines 461-462
GRIP_R, GRIP_LEN, GRIP_Y = 0.13, 1.5, -2.2                                       # lines 463-464
GRIP_COLOR, GRIP_ROUGH, GRIP_CC, GRIP_CC_ROUGH = 0x3a2214, 0.42, 0.6, 0.25       # line 463
CAP_R, CAP_Y = 0.11, -3.05                                                       # lines 465-466
HANDLE_ROT = math.pi / 5                            # line 468: handle out to the lower right
LENS_REACH = 1.5                                    # line 397: half the lens target's side, in lens radii / zoom
LENS_Z = 1.1                                        # line 489
LENS_VIEW = (CAM_Z - LENS_Z) / CAM_Z                # line 495
MAX_TEXTURE = 16384                                 # renderer.capabilities.maxTextureSize on a desktop GPU
FONT_WAIT = 3000                                    # line 574
IDLE_MS = 4000                                      # line 629: idle for 4 s, then the glass drifts
DT_CAP = 0.05                                       # line 616


def frame_lens_target(cam, below, rad, zoom):
    """Line 500: point the camera at the square rtPage holds, centred on the page point under the lens. Returns uSpan,
    the part of the screen that square covers. Undo with cam.clear_view_offset()."""
    half = LENS_REACH * rad / zoom       # half the side, in units of screen height
    cam.set_view_offset(cam.aspect, 1, below[0] * cam.aspect - half, 1 - below[1] - half, 2 * half, 2 * half)
    return (2 * half / cam.aspect, 2 * half)


def canvas_width(w, h, dpr, max_texture):
    """Line 509: about twice the screen, up to 4096, or 8192 on a landscape screen already wider than 4096 pixels."""
    cap = 8192 if w > h and w * dpr > 4096 and max_texture >= 8192 else 4096
    return min(cap, js_round(w * dpr * 2))


class Page:
    """The page's module state: the camera, the sizes resize() sets, the lens uniforms and the loop's variables."""

    def __init__(self, device_pixel_ratio=1):
        self.DPR = min(device_pixel_ratio or 1, 2)            # line 93
        self.cam = PerspectiveCamera(FOV, 1, NEAR, FAR)        # line 154
        self.cam.position = (0, 0, CAM_Z)                      # line 155
        self.env_fade = 0                                      # line 140
        self.env_fading = False                                # line 141
        self.environment = False                               # scene.environment: null until the HDR lands
        self.environment_intensity = 1                         # scene.environmentIntensity (three.js default 1)
        self.fill_intensity = ENV_FILL                         # line 138: the AmbientLight
        self.renderer_size = (0, 0)
        self.rt_size = (1, 1)                                  # line 388
        self.u_res = (1, 1)                                    # lines 398-408: the lens uniforms
        self.u_span = (1, 1)                                   # the part of the screen rtPage holds
        self.lens_projection = None                            # the camera's projection while rtPage is drawn
        self.u_lens = (0.5, 0.5)
        self.u_below = (0.5, 0.5)
        self.u_rad = 0.2
        self.u_zoom = ZOOM_DEFAULT
        self.u_env_on = 0
        self.zoom_text = '2.4×'                                # line 69: the zoom chip
        self.view = {'w': 1, 'h': 1}                           # line 539
        self.lens_r = 1                                        # line 540
        self.page_scale = (1, 1, 1)
        self.glass_scale = 1
        self.caustic_scale = 1
        self.canvas_size = (300, 150)
        self.paper_ops = []
        self.window = (1, 1)
        self.target = (-0.12, 0.18)                            # line 586: in view fractions; starts over the headline
        self.pos = (-0.12, 0.18)                               # line 587
        self.last_pointer = -1e9                               # line 588
        self.glass_position = (0, 0, LENS_Z)                   # line 490
        self.caustic_position = (0, 0, CAUSTIC_Z)              # line 383
        self.t = 0                                             # line 614


FOCUS = focus_offset(LAMP, LENS_Z)                  # line 612: the lamp's light through the lens centre lands here


def hdr_landed(pg):
    """The RGBELoader callback (lines 519-529): the room arrives, and the environment starts at nothing."""
    pg.environment = True                  # scene.environment = hdr; lensUniforms.tEnv.value = hdr
    pg.environment_intensity = 0
    pg.env_fading = True


def resize(pg, w, h, paint=True):
    """Line 541: the window resize handler. `w`, `h` are window.innerWidth / innerHeight."""
    pg.window = (w, h)
    pg.renderer_size = (w, h)                                  # renderer.setSize(w, h, false)
    cam = pg.cam
    cam.aspect = w / h
    cam.update_projection_matrix()
    cam.update_matrix_world()   # the lens maths projects points before the first render, so the camera matrices must be current
    vh = 2 * math.tan((cam.fov / 2) * DEG2RAD) * CAM_Z
    pg.view = {'w': vh * cam.aspect, 'h': vh}
    pg.page_scale = (pg.view['w'] * PAGE_FILL, pg.view['h'] * PAGE_FILL, 1)
    DPR = pg.DPR
    pg.u_res = (math.floor(w * DPR), math.floor(h * DPR))     # renderer.getDrawingBufferSize(...)
    pg.lens_r = min(pg.view['w'], pg.view['h']) * 0.16
    pg.glass_scale = pg.lens_r
    pg.caustic_scale = pg.lens_r * 0.5
    # rtPage holds just the square under the glass: LENS_REACH lens diameters of screen pixels across.
    lens_px = pg.lens_r / (pg.view['h'] * LENS_VIEW) * pg.u_res[1]   # lens radius on screen
    side = math.ceil(2 * LENS_REACH * lens_px)
    pg.rt_size = (side, side)
    tex_w = canvas_width(w, h, DPR, MAX_TEXTURE)
    pg.canvas_size = (tex_w, js_round(tex_w * (h / w)))
    if paint:
        g = Canvas2D()
        paint_paper(g, pg.canvas_size[0], pg.canvas_size[1])
        pg.paper_ops = g.ops


def fonts_loaded(pg, w, h, paint=True):
    """Line 583: the fonts are ready (or FONT_WAIT passed): draw the type."""
    PaperState.fonts_ready = True
    resize(pg, w, h, paint)


def aim_at(pg, client_x, client_y, now):
    """Line 589: pointermove / pointerdown."""
    pg.target = (client_x / pg.window[0] - 0.5, 0.5 - client_y / pg.window[1])
    pg.last_pointer = now


def set_zoom(pg, z):
    """Line 598."""
    pg.u_zoom = clamp(js_round(z * 10) / 10, ZOOM_MIN, ZOOM_MAX)
    pg.zoom_text = '%.1f' % pg.u_zoom + '×'


def zoom_out_click(pg):
    set_zoom(pg, pg.u_zoom - ZOOM_STEP)                        # line 602


def zoom_in_click(pg):
    set_zoom(pg, pg.u_zoom + ZOOM_STEP)                        # line 603


def wheel(pg, delta_y):
    """Line 604 (the terminal ignores the wheel; the twin check runs this)."""
    sign = (delta_y > 0) - (delta_y < 0)                       # Math.sign
    set_zoom(pg, pg.u_zoom - sign * WHEEL_STEP)


def to_screen(pg, x, y, z):
    """Line 608."""
    v = project((x, y, z), pg.cam)
    return (v[0] * 0.5 + 0.5, v[1] * 0.5 + 0.5)


def frame(pg, delta, now, still):
    """The animation loop's body (lines 615-645). `delta` is clock.getDelta(), `now` performance.now()."""
    dt = min(delta, DT_CAP)
    if not still:
        pg.t += dt
    # Crossfade the room in over ENV_FADE seconds. Instant under reduced motion.
    if pg.env_fading and pg.env_fade < 1:
        pg.env_fade = 1 if still else min(1, pg.env_fade + dt / ENV_FADE)
        pg.environment_intensity = pg.env_fade
        pg.fill_intensity = ENV_FILL * (1 - pg.env_fade)
        pg.u_env_on = pg.env_fade
        if pg.env_fade >= 1:
            pg.env_fading = False
    # Idle for 4 s: the glass drifts slowly across the headline and the lead story.
    if not still and now - pg.last_pointer > IDLE_MS:
        pg.target = (-0.12 + math.sin(pg.t * 0.18) * 0.22, 0.12 + math.sin(pg.t * 0.13 + 1) * 0.16)
    alpha = 1 if still else 1 - math.exp(-dt * 10)
    px, py = pg.pos
    tx, ty = pg.target
    px += (tx - px) * alpha                                    # Vector2.lerp
    py += (ty - py) * alpha
    pg.pos = (px, py)
    x, y = px * pg.view['w'] * LENS_VIEW, py * pg.view['h'] * LENS_VIEW
    pg.glass_position = (x, y, LENS_Z)
    pg.caustic_position = (x + FOCUS[0], y + FOCUS[1], CAUSTIC_Z)
    # Screen positions the lens shader needs.
    pg.u_lens = to_screen(pg, x, y, LENS_Z)
    pg.u_below = to_screen(pg, x, y, 0)
    edge = to_screen(pg, x + pg.lens_r, y, LENS_Z)
    pg.u_rad = (edge[0] - pg.u_lens[0]) * pg.cam.aspect
    # The page alone goes into rtPage through the camera aimed at the square under the glass.
    pg.u_span = frame_lens_target(pg.cam, pg.u_below, pg.u_rad, pg.u_zoom)
    pg.lens_projection = pg.cam.projection_matrix
    pg.cam.clear_view_offset()

# ============================================ END PAGE ============================================


def set_control():
    """--selftest-control: the room photo turned upside down, so its ceiling and lamp end up under the desk."""
    global CONTROL, ENV_ROT, ENV_LOOKUP, LAMP, FOCUS
    CONTROL = True
    ENV_ROT = (-ENV_ROT[0], ENV_ROT[1], ENV_ROT[2])
    ENV_LOOKUP = env_lookup_matrix(ENV_ROT)
    LAMP = lamp_in_world(LAMP_PHOTO, ENV_LOOKUP)
    FOCUS = focus_offset(LAMP, LENS_Z)


# ---------- twin check data ----------
# Window sizes (CSS px and devicePixelRatio) the page is opened at: a laptop, a phone (DPR 3, capped at 2), a 720p
# screen at DPR 1, the virtual window a 120 x 40 terminal stands for (12 CSS px per terminal pixel, DPR 2), and a 1440p
# screen at DPR 2, wide enough for the 8192 canvas.
TWIN_SIZES = [(1440, 900, 2), (390, 844, 3), (1280, 720, 1), (1440, 912, 2), (2560, 1440, 2)]
TWIN_SEED = 7
TWIN_RUN_SIZE = (1440, 900, 2)
TWIN_FRAMES = 900


def twin_scenario():
    """The input the page gets in the twin run: frame times with jitter and stalls, the HDR landing, pointer moves,
    zoom clicks and wheel turns, a stretch of reduced motion and a resize. The same list drives both sides."""
    r = lehmer(2026)
    frames, now = [], 1000.0
    for i in range(TWIN_FRAMES):
        delta = (1 / 60) * (0.6 + 0.8 * r())
        if i % 97 == 50:
            delta = 0.2                                   # a stall: the page caps dt at 0.05
        now += delta * 1000
        ev = []
        if i == 30:
            ev.append(["hdr"])
        if i in (120, 125, 160, 400, 620, 760):
            ev.append(["aim", 1440 * r(), 900 * r()])
        if i == 200:
            ev += [["zoomIn"]] * 3
        if i == 220:
            ev += [["wheel", -100], ["wheel", -100], ["wheel", 53]]
        if i == 300:
            ev += [["zoomOut"]] * 12
        if i == 320:
            ev += [["zoomIn"]] * 15
        if i == 700:
            ev.append(["resize", 1280, 800])
        frames.append({"delta": delta, "now": now, "still": 600 <= i < 650, "events": ev})
    return frames


def page_geometry(pg):
    return {"view": [pg.view['w'], pg.view['h']], "lensR": pg.lens_r, "rt": list(pg.rt_size), "uRes": list(pg.u_res),
            "pageScale": list(pg.page_scale), "glassScale": pg.glass_scale, "causticScale": pg.caustic_scale,
            "canvas": list(pg.canvas_size), "aspect": pg.cam.aspect, "proj": pg.cam.projection_matrix,
            "mwi": pg.cam.matrix_world_inverse}


def loop_state(pg):
    return {"t": pg.t, "envFade": pg.env_fade, "envFading": pg.env_fading, "envIntensity": pg.environment_intensity,
            "fill": pg.fill_intensity, "uEnvOn": pg.u_env_on, "target": list(pg.target), "pos": list(pg.pos),
            "glass": list(pg.glass_position), "caustic": list(pg.caustic_position), "uLens": list(pg.u_lens),
            "uBelow": list(pg.u_below), "uSpan": list(pg.u_span), "lensProj": pg.lens_projection, "uRad": pg.u_rad, "uZoom": pg.u_zoom, "zoomText": pg.zoom_text}


def apply_event(pg, ev, now):
    kind = ev[0]
    if kind == "hdr":
        hdr_landed(pg)
    elif kind == "aim":
        aim_at(pg, ev[1], ev[2], now)
    elif kind == "zoomIn":
        zoom_in_click(pg)
    elif kind == "zoomOut":
        zoom_out_click(pg)
    elif kind == "wheel":
        wheel(pg, ev[1])
    elif kind == "resize":
        resize(pg, ev[1], ev[2])


def dump_twin():
    """JSON lines for checks/js-twin.mjs: the page's light set-up, resize() and paintPaper() at five window sizes,
    then TWIN_FRAMES frames of the animation loop with the scenario's input, every frame."""
    out = [{"kind": "setup", "envLookup": ENV_LOOKUP, "LAMP": list(LAMP), "FOCUS": list(FOCUS), "LENS_VIEW": LENS_VIEW,
            "ENV_FILL": ENV_FILL, "charEm": CHAR_EM, "charEmDefault": CHAR_EM_DEFAULT, "boldWidth": BOLD_WIDTH,
            "seed": TWIN_SEED, "maxTexture": MAX_TEXTURE, "sizes": TWIN_SIZES, "runSize": TWIN_RUN_SIZE, "frames": twin_scenario()}]
    for k, (w, h, dpr) in enumerate(TWIN_SIZES):
        pg = Page(dpr)
        PaperState.random, PaperState.fonts_ready = lehmer(TWIN_SEED + k), False
        resize(pg, w, h)                                   # the page's first resize(), fonts not ready
        rec = {"kind": "resize", "size": [w, h, dpr], "fonts": False}
        rec.update(page_geometry(pg))
        if k == 0:
            rec["ops"] = pg.paper_ops
        out.append(rec)
        fonts_loaded(pg, w, h)
        rec = {"kind": "resize", "size": [w, h, dpr], "fonts": True}
        rec.update(page_geometry(pg))
        rec["ops"] = pg.paper_ops
        out.append(rec)
    w, h, dpr = TWIN_RUN_SIZE
    pg = Page(dpr)
    PaperState.random, PaperState.fonts_ready = lehmer(TWIN_SEED + 100), False
    resize(pg, w, h)
    fonts_loaded(pg, w, h)
    for i, f in enumerate(out[0]["frames"]):
        for ev in f["events"]:
            apply_event(pg, ev, f["now"])
        frame(pg, f["delta"], f["now"], f["still"])
        rec = {"kind": "frame", "i": i}
        rec.update(loop_state(pg))
        if any(ev[0] == "resize" for ev in f["events"]):
            rec.update(page_geometry(pg))
        out.append(rec)
    return [json.dumps(x, ensure_ascii=False) for x in out]



# ---------- baked textures ----------
ENV_W, ENV_H = 128, 64              # the page's room HDR, box-filtered, for the glass's reflection and the light
WOOD_N = 128                        # one tile of the desk's colour map, as sRGB bytes
HDR_REL = "../../ThreeJS/ThreeJSPaperLens/textures/poly_haven_studio_1k.hdr.b64.txt"
WOOD_REL = "../../ThreeJS/ThreeJSPaperLens/textures/wood_table_worn_diff_2k.jpg"


def decode_hdr(raw):
    """Radiance .hdr with new-style RLE scanlines (what RGBELoader reads) to (W, H, RGBE bytes, rows top to bottom)."""
    end = raw.index(b"\n\n") + 2
    nl = raw.index(b"\n", end)
    dims = raw[end:nl].split()
    if len(dims) != 4 or dims[0] != b"-Y" or dims[2] != b"+X":
        raise ValueError("unsupported HDR orientation %r" % raw[end:nl])
    H, W = int(dims[1]), int(dims[3])
    pos, data = nl + 1, bytearray(W * H * 4)
    for y in range(H):
        if raw[pos] != 2 or raw[pos + 1] != 2 or ((raw[pos + 2] << 8) | raw[pos + 3]) != W:
            raise ValueError("scanline %d is not new-style RLE" % y)
        pos += 4
        for c in range(4):
            x, base = 0, y * W * 4 + c
            while x < W:
                n = raw[pos]
                pos += 1
                if n > 128:
                    n -= 128
                    data[base + x * 4:base + (x + n) * 4:4] = bytes([raw[pos]]) * n
                    pos += 1
                else:
                    data[base + x * 4:base + (x + n) * 4:4] = raw[pos:pos + n]
                    pos += n
                x += n
    return W, H, data


def rgbe_float(r, g, b, e):
    """RGBELoader's decode: byte * 2^(e - 128) / 255."""
    if e == 0:
        return 0.0, 0.0, 0.0
    s = math.pow(2.0, e - 128.0) / 255.0
    return r * s, g * s, b * s


def float_rgbe(r, g, b):
    m = max(r, g, b)
    if m < 1e-30:
        return (0, 0, 0, 0)
    e = math.frexp(m)[1]                       # m / 2^e in [0.5, 1), so every byte stays <= 255
    s = 255 / math.pow(2.0, e)
    return (min(255, int(r * s + 0.5)), min(255, int(g * s + 0.5)), min(255, int(b * s + 0.5)), e + 128)


def pack(data, filter_width, row_bytes):
    """PNG's Sub filter (each byte minus the one filter_width before it in the row), zlib, base64, 100-char lines."""
    out = bytearray(len(data))
    for i in range(len(data)):
        out[i] = (data[i] - data[i - filter_width]) & 255 if i % row_bytes >= filter_width else data[i]
    text = base64.b64encode(zlib.compress(bytes(out), 9)).decode()
    return "\n".join(text[i:i + 100] for i in range(0, len(text), 100))


def unpack(text, filter_width, row_bytes):
    data = bytearray(zlib.decompress(base64.b64decode("".join(text.split()))))
    for i in range(len(data)):
        if i % row_bytes >= filter_width:
            data[i] = (data[i] + data[i - filter_width]) & 255
    return data


def bake_env(path):
    """ENV_DATA: the page's HDR (textures/poly_haven_studio_1k.hdr.b64.txt) box-filtered to ENV_W x ENV_H, RGBE."""
    raw = base64.b64decode("".join(open(path, encoding="ascii").read().split()))
    W, H, data = decode_hdr(raw)
    env = bytearray()
    bx, by = W // ENV_W, H // ENV_H
    for ey in range(ENV_H):
        for ex in range(ENV_W):
            acc = [0.0, 0.0, 0.0]
            for y in range(ey * by, ey * by + by):
                o = (y * W + ex * bx) * 4
                for x in range(bx):
                    p = rgbe_float(data[o], data[o + 1], data[o + 2], data[o + 3])
                    acc[0] += p[0]
                    acc[1] += p[1]
                    acc[2] += p[2]
                    o += 4
            env += bytes(float_rgbe(*(v / (bx * by) for v in acc)))
    return 'ENV_SIZE = (%d, %d)   # from a %dx%d HDR\nENV_DATA = """\n%s\n"""\n' % (ENV_W, ENV_H, W, H, pack(env, 4, ENV_W * 4))


def bake_wood(bmp_path):
    """WOOD_DATA from a WOOD_N x WOOD_N 24-bit BMP of the desk's colour map. Python cannot decode the page's JPEG, so
    the BMP comes from macOS's sips: sips -s format bmp -z 128 128 wood_table_worn_diff_2k.jpg --out wood.bmp"""
    raw = open(bmp_path, "rb").read()
    if raw[:2] != b"BM":
        raise ValueError("not a BMP file")
    off, w, h, bpp = struct.unpack_from("<I", raw, 10)[0], *struct.unpack_from("<iiH", raw, 18)[:2], struct.unpack_from("<H", raw, 28)[0]
    if bpp != 24 or w != WOOD_N or abs(h) != WOOD_N:
        raise ValueError("want a %dx%d 24-bit BMP, got %dx%d at %d bits" % (WOOD_N, WOOD_N, w, abs(h), bpp))
    stride = (w * 3 + 3) & ~3
    out = bytearray()
    for r in range(WOOD_N):
        row = r if h < 0 else WOOD_N - 1 - r          # BMP rows run bottom-up unless the height is negative
        o = off + row * stride
        for x in range(WOOD_N):
            b, g, rr = raw[o + x * 3:o + x * 3 + 3]
            out += bytes((rr, g, b))
    return 'WOOD_DATA = """\n%s\n"""\n' % pack(out, 3, WOOD_N * 3)

# ================================ RENDERING (an approximation of three.js) ================================
# One terminal cell is an upper half block: two square pixels. The camera is the page's: at (0, 0, CAM_Z), 30 degrees
# vertical, looking straight down at the desk. Each terminal pixel stands for CSS_PX CSS pixels of a DPR 2 window, so
# a 120-column terminal is a 1440-pixel-wide browser window and paintPaper lays the page out on a 4096-wide canvas.
CSS_PX, VIRTUAL_DPR = 12, 2
TEX_PER_PX = 4                      # paper raster texels per terminal pixel across the page, for the magnified view
RASTER_MAX = 1600

FONT_CHARS = ' !"#$%&\'()*+,-./0123456789:;<=>?@ABCDEFGHIJKLMNOPQRSTUVWXYZ[\\]^_`abcdefghijklmnopqrstuvwxyz{|}~·'
FONT_DATA = (
    '0000000044444040aa000000aavavaa04fke5u40op248j30cik8lid044800000248884208422248004lel400044v440000000c48000e0000'
    '00000cc001248g00ehjlphe04c4444e0eh1248v0v2421he026aiv220vgu11he068guhhe0v1248880ehhehhe0ehhf12c00cc0cc000cc0c480'
    '248g842000v0v00084212480eh124040eh1dlle0ehhvhhh0uhhuhhu0ehggghe0uhhhhhu0vgguggv0vgguggg0ehgnhhf0hhhvhhh0e44444e0'
    '72222ic0hikokih0ggggggv0hrllhhh0hhpljhh0ehhhhhe0uhhuggg0ehhhlid0uhhukih0fgge11u0v4444440hhhhhhe0hhhhha40hhhllla0'
    'hha4ahh0hha44440v1248gv0e88888e00g842100e22222e04ah00000000000v08420000000e1fhf0ggmphhu000egghe011djhhf000ehvge0'
    '698s888000fhhf1eggmphhh040c444e0206222icggikoki0c44444e000qllhh000mphhh000ehhhe000uhhugg00djhf1100mpggg000ege1u0'
    '88s8896000hhhjd000hhha4000hhlla000ha4ah000hhhf1e00v248v0244844204444444084424480008l200000040000'
)
GLYPHS = {ch: [int(FONT_DATA[i * 8 + k], 32) for k in range(8)] for i, ch in enumerate(FONT_CHARS)}   # 5 x 8 bits, row 7 below the baseline


def srgb_to_linear(v):
    """three.js sRGBTransferEOTF."""
    return v * 0.0773993808 if v <= 0.04045 else math.pow(v * 0.9478672986 + 0.0521327014, 2.4)


def linear_to_srgb(v):
    """three.js sRGBTransferOETF, clamped to 0..1 as the framebuffer does."""
    v = 0.0 if v < 0 else 1.0 if v > 1 else v
    return v * 12.92 if v <= 0.0031308 else math.pow(v, 0.41666) * 1.055 - 0.055


def hex_linear(c):
    return tuple(srgb_to_linear(((c >> s) & 255) / 255) for s in (16, 8, 0))


def neutral(r, g, b):
    """three.js r170 NeutralToneMapping (Khronos PBR Neutral) at the page's exposure."""
    r, g, b = r * EXPOSURE, g * EXPOSURE, b * EXPOSURE
    x = min(r, g, b)
    offset = x - 6.25 * x * x if x < 0.08 else 0.04
    r, g, b = r - offset, g - offset, b - offset
    peak = max(r, g, b)
    if peak < 0.76:                                # StartCompression = 0.8 - 0.04
        return r, g, b
    d = 0.24
    new_peak = 1. - d * d / (peak + d - 0.76)
    k = new_peak / peak
    r, g, b = r * k, g * k, b * k
    gg = 1. - 1. / (0.15 * (peak - new_peak) + 1.)  # Desaturation = 0.15
    return r + (new_peak - r) * gg, g + (new_peak - g) * gg, b + (new_peak - b) * gg


ENCODE_N = 4096
ENCODE = bytes(int(linear_to_srgb(i / (ENCODE_N - 1)) * 255 + 0.5) for i in range(ENCODE_N))   # display-linear -> sRGB byte
SRGB_LIN_1K = [srgb_to_linear(i / 1023) for i in range(1024)]


def tone_bytes(r, g, b):
    r, g, b = neutral(r, g, b)
    n = ENCODE_N - 1
    return (ENCODE[0 if r <= 0 else n if r >= 1 else int(r * n + 0.5)], ENCODE[0 if g <= 0 else n if g >= 1 else int(g * n + 0.5)],
            ENCODE[0 if b <= 0 else n if b >= 1 else int(b * n + 0.5)])


KEY_LIN = tuple(KEY_INTENSITY * c for c in hex_linear(KEY_COLOR))
BRASS_LIN = hex_linear(BRASS_COLOR)
GRIP_LIN = hex_linear(GRIP_COLOR)
CAUSTIC_LIN = tuple((o, tuple(srgb_to_linear(c / 255) for c in col[:3]), col[3]) for o, col in CAUSTIC_STOPS)
COS_H, SIN_H = math.cos(HANDLE_ROT), math.sin(HANDLE_ROT)


def caustic_at(t):
    """The radial gradient of radialTex() (line 367) at t = distance / radius: (sRGB colour, linear colour, alpha)."""
    if t >= 1:
        return None
    for k in range(len(CAUSTIC_STOPS) - 1):
        o0, c0 = CAUSTIC_STOPS[k]
        o1, c1 = CAUSTIC_STOPS[k + 1]
        if t <= o1:
            f = (t - o0) / (o1 - o0)
            col = [c0[i] + (c1[i] - c0[i]) * f for i in range(4)]
            return [c / 255 for c in col[:3]], [srgb_to_linear(c / 255) for c in col[:3]], col[3]
    return None


class Env:
    """The page's room photo (ENV_DATA): lookups the way the lens shader's room() does them, a blurred copy for the
    brass, and the irradiance it gives a surface (three.js's diffuse IBL)."""

    def __init__(self):
        raw = unpack(ENV_DATA, 4, ENV_W * 4)
        self.R, self.G, self.B = [], [], []
        for i in range(0, len(raw), 4):
            r, g, b = rgbe_float(raw[i], raw[i + 1], raw[i + 2], raw[i + 3])
            self.R.append(r)
            self.G.append(g)
            self.B.append(b)
        self.W, self.H = ENV_W, ENV_H
        # 32 x 16 box-filtered and blurred once more: what a rough metal (brass at roughness 0.28) reflects
        sw, sh = 32, 16
        bx, by = ENV_W // sw, ENV_H // sh
        small = [[0.0] * (sw * sh) for _ in range(3)]
        for y in range(sh):
            for x in range(sw):
                acc = [0.0, 0.0, 0.0]
                for yy in range(y * by, y * by + by):
                    for xx in range(x * bx, x * bx + bx):
                        o = yy * ENV_W + xx
                        acc[0] += self.R[o]
                        acc[1] += self.G[o]
                        acc[2] += self.B[o]
                for c in range(3):
                    small[c][y * sw + x] = acc[c] / (bx * by)
        blur = [[0.0] * (sw * sh) for _ in range(3)]
        for c in range(3):
            for y in range(sh):
                for x in range(sw):
                    acc, n = 0.0, 0
                    for dy in (-1, 0, 1):
                        yy = y + dy
                        if 0 <= yy < sh:
                            for dx in (-1, 0, 1):
                                acc += small[c][yy * sw + (x + dx) % sw]
                                n += 1
                    blur[c][y * sw + x] = acc / n
        self.blur = (blur, sw, sh)
        self.small = (small, sw, sh)
        self.paper_irr = self.irradiance((0.0, 0.0, 1.0), full=True)
        # 16 x 8 irradiance map over world normals (azimuth x elevation, upper hemisphere and below), for the grip
        self.irr_map = [[self.irradiance(self.irr_dir(i, j)) for i in range(16)] for j in range(9)]

    @staticmethod
    def irr_dir(i, j):
        az, el = i / 16 * 2 * math.pi, (j / 8 - 0.5) * math.pi
        return (math.cos(el) * math.cos(az), math.cos(el) * math.sin(az), math.sin(el))

    @staticmethod
    def to_photo(d):
        """uEnvLookup * dir (the Matrix3 of envLookup), normalised."""
        e = ENV_LOOKUP
        x = e[0] * d[0] + e[4] * d[1] + e[8] * d[2]
        y = e[1] * d[0] + e[5] * d[1] + e[9] * d[2]
        z = e[2] * d[0] + e[6] * d[1] + e[10] * d[2]
        s = 1 / (math.sqrt(x * x + y * y + z * z) or 1)
        return x * s, y * s, z * s

    def irradiance(self, n, full=False):
        """E = sum of L cos(theta) d(omega) about world normal n (lens-check.mjs check 4 does the same over the 1k HDR)."""
        nx, ny, nz = self.to_photo(n)
        if full:
            W, H, chans = self.W, self.H, (self.R, self.G, self.B)
        else:
            (chans, W, H) = self.small
        E = [0.0, 0.0, 0.0]
        for y in range(H):
            lat = (0.5 - (y + 0.5) / H) * math.pi
            cl, sl = math.cos(lat), math.sin(lat)
            dw = cl * (math.pi / H) * (2 * math.pi / W)
            for x in range(W):
                phi = ((x + 0.5) / W - 0.5) * 2 * math.pi
                c = cl * math.cos(phi) * nx + sl * ny + cl * math.sin(phi) * nz
                if c > 0:
                    o = y * W + x
                    E[0] += chans[0][o] * c * dw
                    E[1] += chans[1][o] * c * dw
                    E[2] += chans[2][o] * c * dw
        return E

    def irr_lookup(self, n):
        el = math.asin(max(-1.0, min(1.0, n[2])))
        az = math.atan2(n[1], n[0]) % (2 * math.pi)
        i = int(az / (2 * math.pi) * 16 + 0.5) % 16
        j = max(0, min(8, int((el / math.pi + 0.5) * 8 + 0.5)))
        return self.irr_map[j][i]

    def sample(self, d, blurred=False):
        """The room seen along world direction d: equirect u from atan(z, x), v from asin(y), as room() and three.js."""
        x, y, z = self.to_photo(d)
        u = math.atan2(z, x) * 0.15915494 + 0.5
        v = math.asin(max(-1.0, min(1.0, y))) * 0.31830989 + 0.5
        if blurred:
            (chans, W, H) = self.blur
        else:
            chans, W, H = (self.R, self.G, self.B), self.W, self.H
        fx, fy = u * W - 0.5, (1 - v) * H - 0.5
        x0, y0 = math.floor(fx), max(0, min(H - 2, math.floor(fy)))
        wx, wy = fx - x0, min(1.0, max(0.0, fy - y0))
        xa, xb = x0 % W, (x0 + 1) % W
        out = []
        for ch in chans:
            a, b = ch[y0 * W + xa], ch[y0 * W + xb]
            c, d2 = ch[(y0 + 1) * W + xa], ch[(y0 + 1) * W + xb]
            out.append((a * (1 - wx) + b * wx) * (1 - wy) + (c * (1 - wx) + d2 * wx) * wy)
        return out


class Wood:
    """One tile of the desk's colour map (WOOD_DATA), linear, wrapping like RepeatWrapping."""

    def __init__(self):
        raw = unpack(WOOD_DATA, 3, WOOD_N * 3)
        self.R = [SRGB_LIN_1K[int(raw[i] / 255 * 1023 + 0.5)] for i in range(0, len(raw), 3)]
        self.G = [SRGB_LIN_1K[int(raw[i] / 255 * 1023 + 0.5)] for i in range(1, len(raw), 3)]
        self.B = [SRGB_LIN_1K[int(raw[i] / 255 * 1023 + 0.5)] for i in range(2, len(raw), 3)]

    def at(self, X, Y):
        """Albedo at desk point (X, Y): uv = position / TILE (repeat DESK_W / TILE over DESK_W), flipY."""
        n = WOOD_N
        fu = ((X + DESK_W / 2) / TILE) % 1.0
        fv = ((Y + DESK_H / 2) / TILE) % 1.0
        fx, fy = fu * n - 0.5, (1 - fv) * n - 0.5
        x0, y0 = math.floor(fx), math.floor(fy)
        wx, wy = fx - x0, fy - y0
        xa, xb, ya, yb = x0 % n, (x0 + 1) % n, y0 % n, (y0 + 1) % n
        out = []
        for ch in (self.R, self.G, self.B):
            out.append((ch[ya * n + xa] * (1 - wx) + ch[ya * n + xb] * wx) * (1 - wy)
                       + (ch[yb * n + xa] * (1 - wx) + ch[yb * n + xb] * wx) * wy)
        return out


def parse_color(s):
    if s.startswith("#"):
        return (int(s[1:3], 16) / 255, int(s[3:5], 16) / 255, int(s[5:7], 16) / 255, 1.0)
    m = re.match(r"rgba?\(([^)]*)\)", s)
    p = [float(v) for v in m.group(1).split(",")]
    return (p[0] / 255, p[1] / 255, p[2] / 255, p[3] if len(p) > 3 else 1.0)


def font_parts(font):
    size = float(FONT_SIZE_RE.search(font).group(1))
    weight = next((int(t) for t in font.split(" ") if t.isdigit()), 400)
    return size, weight, font.startswith("italic"), "Unifraktur" in font


BOLD_EXTRA = {400: 0.0, 600: 0.25, 700: 0.45, 900: 0.6}   # extra stroke width, in bitmap columns


class PaperRaster:
    """Plays the page's recorded canvas calls back into an RW x RH raster (sRGB, source-over, as a 2D canvas does),
    then keeps it linear with a summed-area table, so the lens can box-filter any footprint."""

    def __init__(self, ops, W, H, RW):
        self.W, self.H = W, H
        self.RW = RW = max(16, RW)
        self.RH = RH = max(8, js_round(RW * H / W))
        self.sx, self.sy = RW / W, RH / H
        self.R, self.G, self.B = [0.0] * (RW * RH), [0.0] * (RW * RH), [0.0] * (RW * RH)
        self.clip = None
        self.tiles = {}
        self.play(ops)
        lut = SRGB_LIN_1K
        self.LR = [lut[int(v * 1023 + 0.5)] for v in self.R]
        self.LG = [lut[int(v * 1023 + 0.5)] for v in self.G]
        self.LB = [lut[int(v * 1023 + 0.5)] for v in self.B]
        self.SR, self.SG, self.SB = self.sat(self.LR), self.sat(self.LG), self.sat(self.LB)

    def sat(self, ch):
        RW, RH = self.RW, self.RH
        W1 = RW + 1
        s = [0.0] * (W1 * (RH + 1))
        for j in range(RH):
            run, o, so, sp = 0.0, j * RW, (j + 1) * W1 + 1, j * W1 + 1
            for i in range(RW):
                run += ch[o + i]
                s[so + i] = s[sp + i] + run
        return s

    def rect(self, x0, y0, x1, y1, col, a):
        """Blend col over the raster rectangle [x0, x1) x [y0, y1) (raster units) with fractional edge coverage."""
        if self.clip:
            cx0, cy0, cx1, cy1 = self.clip
            x0, y0, x1, y1 = max(x0, cx0), max(y0, cy0), min(x1, cx1), min(y1, cy1)
        x0, y0, x1, y1 = max(0.0, x0), max(0.0, y0), min(float(self.RW), x1), min(float(self.RH), y1)
        if x1 <= x0 or y1 <= y0 or a <= 0:
            return
        R, G, B, RW = self.R, self.G, self.B, self.RW
        cr, cg, cb = col
        i0, i1 = int(x0), min(self.RW, math.ceil(x1))
        for j in range(int(y0), min(self.RH, math.ceil(y1))):
            cy = min(y1, j + 1) - max(y0, j)
            o = j * RW
            for i in range(i0, i1):
                k = a * cy * (min(x1, i + 1) - max(x0, i))
                p = o + i
                R[p] += (cr - R[p]) * k
                G[p] += (cg - G[p]) * k
                B[p] += (cb - B[p]) * k

    def glyph_tile(self, ch, S, aw, extra, italic, qx, qy):
        """Coverage of one 5 x 8 bitmap glyph, em S and advance aw raster px, its origin at (qx, qy) / 4 in its pixel."""
        key = (ch, S, aw, extra, italic, qx, qy)
        tile = self.tiles.get(key)
        if tile is not None:
            return tile
        bits = GLYPHS.get(ch, GLYPHS["?"])
        fx, fy = qx / 4 + 0.125, qy / 4 + 0.125
        rh, cw = 0.1 * S, aw * 0.8 / 5
        cov = {}
        for k, row in enumerate(bits):
            if not row:
                continue
            y0 = fy + (k - 7) * rh
            y1 = y0 + rh
            slant = (fy - (y0 + y1) / 2) * 0.2 if italic else 0.0
            for c in range(5):
                if row & (16 >> c):
                    x0 = fx + aw * 0.1 + c * cw + slant
                    x1 = x0 + cw * (1 + extra)
                    for j in range(math.floor(y0), math.ceil(y1)):
                        cy = min(y1, j + 1) - max(y0, j)
                        for i in range(math.floor(x0), math.ceil(x1)):
                            cx = min(x1, i + 1) - max(x0, i)
                            if cx > 0 and cy > 0:
                                cov[(i, j)] = cov.get((i, j), 0.0) + cx * cy
        tile = [(i, j, min(1.0, v)) for (i, j), v in cov.items()]
        self.tiles[key] = tile
        return tile

    def text(self, s, x, y, font, align, col, a):
        size, weight, italic, black = font_parts(font)
        bf = BOLD_WIDTH if weight >= 600 else 1
        em = 0.0
        for ch in s:
            em += CHAR_EM.get(ch, CHAR_EM_DEFAULT)
        width = em * size * bf
        pen = x - (width / 2 if align == "center" else width if align in ("right", "end") else 0)
        extra = 0.6 if black else BOLD_EXTRA.get(weight, 0.0)
        S = round(size * self.sy * 4) / 4
        base = y * self.sy
        qy, by = int((base % 1) * 4), math.floor(base)
        R, G, B, RW, RH = self.R, self.G, self.B, self.RW, self.RH
        cr, cg, cb = col
        clip = self.clip
        for ch in s:
            adv = CHAR_EM.get(ch, CHAR_EM_DEFAULT) * size * bf
            gx = pen * self.sx
            pen += adv
            if ch == " ":
                continue
            aw = round(adv * self.sx * 4) / 4
            bx = math.floor(gx)
            for i, j, c in self.glyph_tile(ch, S, aw, extra, italic, int((gx % 1) * 4), qy):
                px, py = bx + i, by + j
                if 0 <= px < RW and 0 <= py < RH:
                    if clip and not (clip[0] <= px < clip[2] and clip[1] <= py < clip[3]):
                        continue
                    k = c * a
                    p = py * RW + px
                    R[p] += (cr - R[p]) * k
                    G[p] += (cg - G[p]) * k
                    B[p] += (cb - B[p]) * k

    def disc(self, x, y, r, col, a):
        """A filled circle (canvas arc + fill): sampled 4 x 4 per pixel when it spans pixels, splatted when it does not."""
        cx, cy, rr = x * self.sx, y * self.sy, r * self.sx
        if self.clip and not (self.clip[0] <= cx < self.clip[2] and self.clip[1] <= cy < self.clip[3]):
            return
        if rr < 0.75:
            area = math.pi * rr * rr
            fx, fy = cx - 0.5, cy - 0.5
            x0, y0 = math.floor(fx), math.floor(fy)
            wx, wy = fx - x0, fy - y0
            for i, j, w in ((x0, y0, (1 - wx) * (1 - wy)), (x0 + 1, y0, wx * (1 - wy)), (x0, y0 + 1, (1 - wx) * wy), (x0 + 1, y0 + 1, wx * wy)):
                if 0 <= i < self.RW and 0 <= j < self.RH:
                    self.rect(i, j, i + 1, j + 1, col, min(1.0, a * area * w))
            return
        for j in range(math.floor(cy - rr), math.ceil(cy + rr)):
            for i in range(math.floor(cx - rr), math.ceil(cx + rr)):
                n = 0
                for sj in range(4):
                    for si in range(4):
                        dx, dy = i + (si + 0.5) / 4 - cx, j + (sj + 0.5) / 4 - cy
                        n += dx * dx + dy * dy <= rr * rr
                if n:
                    self.rect(i, j, i + 1, j + 1, col, a * n / 16)

    def play(self, ops):
        fill = stroke = (0.0, 0.0, 0.0, 1.0)
        font, align, lw = "10px sans-serif", "start", 1.0
        grads, path, arcs, cur, stack = [], [], [], None, []
        sx, sy = self.sx, self.sy
        for op in ops:
            name = op[0]
            if name == "set":
                prop, v = op[1], op[2]
                if prop == "fillStyle":
                    fill = grads[-1] if v == "gradient" else parse_color(v)
                elif prop == "strokeStyle":
                    stroke = parse_color(v)
                elif prop == "font":
                    font = v
                elif prop == "textAlign":
                    align = v
                elif prop == "lineWidth":
                    lw = v
            elif name == "fillRect":
                x, y, w, h = op[1:]
                if isinstance(fill, list):           # a linear gradient along y (the page's fold)
                    gx0, gy0, gx1, gy1, stops = fill
                    for j in range(max(0, math.floor(y * sy)), min(self.RH, math.ceil((y + h) * sy))):
                        t = ((j + 0.5) / sy - gy0) / (gy1 - gy0) if gy1 != gy0 else 0
                        t = max(0.0, min(1.0, t))
                        for k in range(len(stops) - 1):
                            if t <= stops[k + 1][0]:
                                o0, c0 = stops[k]
                                o1, c1 = stops[k + 1]
                                f = (t - o0) / (o1 - o0) if o1 > o0 else 0
                                col = [c0[i] + (c1[i] - c0[i]) * f for i in range(4)]
                                break
                        self.rect(x * sx, max(y * sy, j), (x + w) * sx, min((y + h) * sy, j + 1), col[:3], col[3])
                elif x <= 0 and y <= 0 and (x + w) * sx >= self.RW and (y + h) * sy >= self.RH and fill[3] >= 1 and not self.clip:
                    self.R, self.G, self.B = [fill[0]] * len(self.R), [fill[1]] * len(self.R), [fill[2]] * len(self.R)
                else:
                    self.rect(x * sx, y * sy, (x + w) * sx, (y + h) * sy, fill[:3], fill[3])
            elif name == "fillText":
                self.text(op[1], op[2], op[3], font, align, fill[:3], fill[3])
            elif name == "beginPath":
                path, arcs, cur = [], [], None
            elif name == "moveTo":
                cur = (op[1], op[2])
            elif name == "lineTo":
                if cur is not None:
                    path.append((cur[0], cur[1], op[1], op[2]))
                cur = (op[1], op[2])
            elif name == "stroke":
                for x0, y0, x1, y1 in path:
                    h = lw / 2
                    if y0 == y1:
                        self.rect(min(x0, x1) * sx, (y0 - h) * sy, max(x0, x1) * sx, (y0 + h) * sy, stroke[:3], stroke[3])
                    elif x0 == x1:
                        self.rect((x0 - h) * sx, min(y0, y1) * sy, (x0 + h) * sx, max(y0, y1) * sy, stroke[:3], stroke[3])
                    else:
                        n = max(2, int(math.hypot(x1 - x0, y1 - y0) * sx * 2))
                        for k in range(n + 1):
                            px, py = x0 + (x1 - x0) * k / n, y0 + (y1 - y0) * k / n
                            self.rect((px - h) * sx, (py - h) * sy, (px + h) * sx, (py + h) * sy, stroke[:3], stroke[3] / 2)
            elif name == "rect":
                path.append(("rect",) + tuple(op[1:]))
            elif name == "clip":
                rects = [p for p in path if p[0] == "rect"]
                if rects:
                    _, x, y, w, h = rects[-1]
                    c = (x * sx, y * sy, (x + w) * sx, (y + h) * sy)
                    self.clip = c if not self.clip else (max(c[0], self.clip[0]), max(c[1], self.clip[1]), min(c[2], self.clip[2]), min(c[3], self.clip[3]))
            elif name == "arc":
                arcs.append((op[1], op[2], op[3]))
            elif name == "fill":
                for x, y, r in arcs:
                    self.disc(x, y, r, fill[:3], fill[3])
            elif name == "save":
                stack.append((fill, stroke, font, align, lw, self.clip))
            elif name == "restore":
                if stack:
                    fill, stroke, font, align, lw, self.clip = stack.pop()
            elif name == "createLinearGradient":
                grads.append([op[1], op[2], op[3], op[4], []])
            elif name == "addColorStop":
                grads[-1][4].append((op[1], parse_color(op[2])))

    def box(self, x, y, hw, hh):
        """Mean linear colour over the box centred on raster point (x, y), half sizes hw, hh (summed-area table)."""
        RW, RH, W1 = self.RW, self.RH, self.RW + 1
        x0 = min(RW - 1, max(0, int(x - hw + 0.5)))
        y0 = min(RH - 1, max(0, int(y - hh + 0.5)))
        x1 = min(RW, max(x0 + 1, int(x + hw + 0.5)))
        y1 = min(RH, max(y0 + 1, int(y + hh + 0.5)))
        a, b, c, d = y0 * W1 + x0, y0 * W1 + x1, y1 * W1 + x0, y1 * W1 + x1
        n = 1 / ((x1 - x0) * (y1 - y0))
        SR, SG, SB = self.SR, self.SG, self.SB
        return ((SR[d] - SR[b] - SR[c] + SR[a]) * n, (SG[d] - SG[b] - SG[c] + SG[a]) * n, (SB[d] - SB[b] - SB[c] + SB[a]) * n)

    def box1(self, ch, x, y, hw, hh):
        """One channel of box() (0 r, 1 g, 2 b): the lens samples each colour at its own point."""
        RW, RH, W1 = self.RW, self.RH, self.RW + 1
        x0 = min(RW - 1, max(0, int(x - hw + 0.5)))
        y0 = min(RH - 1, max(0, int(y - hh + 0.5)))
        x1 = min(RW, max(x0 + 1, int(x + hw + 0.5)))
        y1 = min(RH, max(y0 + 1, int(y + hh + 0.5)))
        S = self.SR if ch == 0 else self.SG if ch == 1 else self.SB
        return (S[y1 * W1 + x1] - S[y0 * W1 + x1] - S[y1 * W1 + x0] + S[y0 * W1 + x0]) / ((x1 - x0) * (y1 - y0))


def glass_sd(qx, qy, margin=0.0):
    """Signed distance (in lens radii) to the glass seen from above: lens and rim, ferrule, grip and cap. Points
    further than `margin` outside get a cheaper lower bound instead (the handle's hull), which is all callers need."""
    d = math.sqrt(qx * qx + qy * qy) - (1 + RIM_TUBE)
    lx, ly = COS_H * qx + SIN_H * qy, -SIN_H * qx + COS_H * qy           # into the handle's frame (rotation -pi/5)
    yh = min(max(ly, HANDLE_Y1), HANDLE_Y0)
    hull = math.sqrt(lx * lx + (ly - yh) ** 2) - GRIP_R                   # the whole handle fits in this capsule
    if d > margin and hull > margin:
        return min(d, hull)
    ax, ay = abs(lx) - FERRULE_R, abs(ly - FERRULE_Y) - FERRULE_LEN / 2
    db = math.sqrt(max(ax, 0) ** 2 + max(ay, 0) ** 2) + min(max(ax, ay), 0)
    yc = min(max(ly, GRIP_Y - GRIP_LEN / 2), GRIP_Y + GRIP_LEN / 2)
    dc = math.sqrt(lx * lx + (ly - yc) ** 2) - GRIP_R
    ds = math.sqrt(lx * lx + (ly - CAP_Y) ** 2) - CAP_R
    return min(d, db, dc, ds)


GLASS_REACH = -(CAP_Y - CAP_R)      # the far end of the handle, in lens radii
HANDLE_Y0, HANDLE_Y1 = FERRULE_Y + FERRULE_LEN / 2, CAP_Y              # the handle's axis, in its own frame


def dfg(spec, f90, rough, nv):
    """three.js EnvironmentBRDF (DFGApprox): the split-sum scale and bias for a specular colour."""
    r0, r1, r2, r3 = rough * -1 + 1, rough * -0.0275 + 0.0425, rough * -0.572 + 1.04, rough * 0.022 - 0.04
    a004 = min(r0 * r0, math.pow(2, -9.28 * nv)) * r0 + r1
    fa, fb = -1.04 * a004 + r2, 1.04 * a004 + r3
    return [c * fa + f90 * fb for c in spec]


def ggx(n, v, l, rough, f0):
    """three.js BRDF_GGX: F * V_GGX_SmithCorrelated * D_GGX, per colour channel."""
    hx, hy, hz = v[0] + l[0], v[1] + l[1], v[2] + l[2]
    hs = 1 / (math.sqrt(hx * hx + hy * hy + hz * hz) or 1)
    hx, hy, hz = hx * hs, hy * hs, hz * hs
    nl = max(0.0, n[0] * l[0] + n[1] * l[1] + n[2] * l[2])
    nv = max(1e-4, n[0] * v[0] + n[1] * v[1] + n[2] * v[2])
    nh = max(0.0, n[0] * hx + n[1] * hy + n[2] * hz)
    vh = max(0.0, v[0] * hx + v[1] * hy + v[2] * hz)
    a = rough * rough
    a2 = a * a
    gv = nl * math.sqrt(a2 + (1 - a2) * nv * nv)
    gl = nv * math.sqrt(a2 + (1 - a2) * nl * nl)
    vis = 0.5 / max(gv + gl, 1e-6)
    dd = nh * nh * (a2 - 1) + 1
    D = a2 / (math.pi * dd * dd)
    fw = math.pow(1 - vh, 5)
    return [(c + (1 - c) * fw) * vis * D for c in f0], nl


class View:
    """Everything that depends only on the terminal size: the page's resize() for the matching window, the paper
    raster, and per screen pixel its surface (paper or desk) and albedo."""

    def __init__(self, W, rows, pg, env, wood):
        self.W, self.rows = W, rows
        self.PW, self.PH = PW, PH = W, rows * 2
        self.vw, self.vh = PW * CSS_PX, PH * CSS_PX
        resize(pg, self.vw, self.vh)                        # the page's own resize(): view, lensR, the canvas size
        self.paper = PaperRaster(pg.paper_ops, pg.canvas_size[0], pg.canvas_size[1],
                                 min(RASTER_MAX, js_round(PW * PAGE_FILL * TEX_PER_PX)))
        self.env, self.wood = env, wood
        self.vw_w, self.vw_h = pg.view['w'], pg.view['h']
        self.pw, self.ph = pg.page_scale[0], pg.page_scale[1]   # the page plane's size in world units
        self.aspect = PW / PH
        self.px_world = self.vw_w / PW                       # one terminal pixel at the paper, in world units
        n = PW * PH
        self.AR, self.AG, self.AB = [0.0] * n, [0.0] * n, [0.0] * n
        rs = self.paper
        hw, hh = self.px_world / self.pw * rs.RW / 2, self.px_world / self.ph * rs.RH / 2
        for j in range(PH):
            Y = (0.5 - (j + 0.5) / PH) * self.vw_h
            for i in range(PW):
                X = ((i + 0.5) / PW - 0.5) * self.vw_w
                # how much of this pixel the page covers (it lies on the desk, which shows round its edges)
                cx = max(0.0, min(1.0, (self.pw / 2 - abs(X)) / self.px_world + 0.5))
                cy = max(0.0, min(1.0, (self.ph / 2 - abs(Y)) / self.px_world + 0.5))
                cov = cx * cy
                a = [0.0, 0.0, 0.0]
                if cov > 0:
                    a = list(rs.box((X / self.pw + 0.5) * rs.RW, (0.5 - Y / self.ph) * rs.RH, hw, hh))
                if cov < 1:
                    k = (CAM_Z - DESK_Z) / CAM_Z                 # the desk is 2 cm lower: a little more of it per pixel
                    w = wood.at(X * k, Y * k)
                    a = [a[c] * cov + w[c] * (1 - cov) for c in range(3)]
                p = j * PW + i
                self.AR[p], self.AG[p], self.AB[p] = a
        self.base_key = None
        self.base = None

    def surface(self, u, v, hw):
        """Linear albedo of the page-layer surface under screen point (u, v), box-filtered over hw world units."""
        X, Y = (u - 0.5) * self.vw_w, (v - 0.5) * self.vw_h
        if abs(X) <= self.pw / 2 and abs(Y) <= self.ph / 2:
            rs = self.paper
            return rs.box((X / self.pw + 0.5) * rs.RW, (0.5 - Y / self.ph) * rs.RH, hw / self.pw * rs.RW, hw / self.ph * rs.RH)
        return self.wood.at(X, Y)

    def base_frame(self, amb):
        """The paper and desk fully lit (no glass, no shadow), tone mapped: rebuilt only when the light changes."""
        key = tuple(round(a, 9) for a in amb)
        if key != self.base_key:
            lz = max(LAMP[2], 0.0)
            kr, kg, kb = ((amb[c] + KEY_LIN[c] * lz) / math.pi for c in range(3))
            R, G, B = bytearray(len(self.AR)), bytearray(len(self.AR)), bytearray(len(self.AR))
            for p in range(len(self.AR)):
                R[p], G[p], B[p] = tone_bytes(self.AR[p] * kr, self.AG[p] * kg, self.AB[p] * kb)
            self.base_key, self.base = key, (R, G, B)
        return self.base


class Renderer:
    def __init__(self):
        self.env = Env()
        self.wood = Wood()

    def render(self, pg, view, stride=1):
        """One frame: the page's two passes (the page layer, then everything) at terminal resolution."""
        env = self.env
        PW, PH = view.PW, view.PH
        f_env = pg.environment_intensity if pg.environment else 0.0
        # Screen pass light: the photo (scaled by environmentIntensity) plus the stand-in AmbientLight. The page
        # pass gets no AmbientLight: it sits on layer 0 only and three.js r170 drops lights off the camera's layers.
        amb = [env.paper_irr[c] * f_env + pg.fill_intensity for c in range(3)]
        amb_page = [env.paper_irr[c] * f_env for c in range(3)]
        R0, G0, B0 = view.base_frame(amb)
        R, G, B = bytearray(R0), bytearray(G0), bytearray(B0)
        lz = max(LAMP[2], 0.0)
        key = [KEY_LIN[c] * lz for c in range(3)]
        gx, gy = pg.glass_position[0], pg.glass_position[1]
        lr = pg.lens_r
        cxw, cyw = pg.caustic_position[0], pg.caustic_position[1]
        rc = pg.caustic_scale * 0.5                                 # the gradient's radius: half the caustic plane
        sxw, syw = gx + FOCUS[0], gy + FOCUS[1]                     # the glass's shadow is the glass moved by FOCUS
        pix_l = view.px_world / lr
        vw_w, vw_h = view.vw_w, view.vw_h

        def page_light(X, Y, amb_c):
            """What multiplies the albedo at (X, Y) (the light, less the lamp inside the glass's shadow), and the
            caustic there, if any: (sRGB colour, linear colour, alpha)."""
            sd = glass_sd((X - sxw) / lr, (Y - syw) / lr, pix_l)
            vis = 1.0 if sd >= pix_l * 0.5 else 0.0 if sd <= -pix_l * 0.5 else 0.5 + sd / pix_l
            mult = [(amb_c[c] + key[c] * vis) / math.pi for c in range(3)]
            dx, dy = X - cxw, Y - cyw
            cs = caustic_at(math.sqrt(dx * dx + dy * dy) / rc) if dx * dx + dy * dy < rc * rc else None
            return mult, cs

        # 1. the shadow and the caustic on the paper (screen pass): only the pixels near them change
        box = self.pixel_box(view, *self.glass_bounds(sxw, syw, lr), 0.0)
        for j in range(box[1], box[3]):
            Y = (0.5 - (j + 0.5) / PH) * vw_h
            prev = None
            for i in range(box[0], box[2]):
                X = ((i + 0.5) / PW - 0.5) * vw_w
                if glass_sd((X - sxw) / lr, (Y - syw) / lr, pix_l) >= pix_l * 0.5:
                    dx, dy = X - cxw, Y - cyw
                    if dx * dx + dy * dy >= rc * rc:
                        prev = None
                        continue
                p = j * PW + i
                if stride == 2 and (i - box[0]) % 2 and prev is not None:
                    R[p], G[p], B[p] = prev
                    continue
                mult, cs = page_light(X, Y, amb)
                r8, g8, b8 = tone_bytes(view.AR[p] * mult[0], view.AG[p] * mult[1], view.AB[p] * mult[2])
                if cs:                                   # additive, not tone mapped, on the sRGB framebuffer
                    a = cs[2] * 255
                    r8, g8, b8 = (min(255, int(r8 + cs[0][0] * a + 0.5)), min(255, int(g8 + cs[0][1] * a + 0.5)),
                                  min(255, int(b8 + cs[0][2] * a + 0.5)))
                R[p], G[p], B[p] = prev = r8, g8, b8

        # 2. the lens: the page layer sampled through the page's lens shader
        ulx, uly = pg.u_lens
        ubx, uby = pg.u_below
        urad, zoom, env_on = pg.u_rad, pg.u_zoom, pg.u_env_on
        aspect = view.aspect
        rpx = urad * PH
        i0, i1 = max(0, math.floor(ulx * PW - rpx - 1)), min(PW, math.ceil(ulx * PW + rpx + 1))
        j0, j1 = max(0, math.floor((1 - uly) * PH - rpx - 1)), min(PH, math.ceil((1 - uly) * PH + rpx + 1))
        surface = view.surface
        for j in range(j0, j1):
            v = 1 - (j + 0.5) / PH
            dy = v - uly
            last = None
            for i in range(i0, i1):
                u = (i + 0.5) / PW
                dx = u - ulx
                ddx = dx * aspect
                L = math.sqrt(ddx * ddx + dy * dy)
                if L > urad:
                    continue
                p = j * PW + i
                if stride == 2 and (i - i0) % 2 and last is not None:
                    R[p], G[p], B[p] = last
                    continue
                r = min(1.0, L / urad)
                r2 = r * r
                stretch = 1.0 + 0.45 * r2
                fr, fb = zoom * (1.0 + 0.028 * r2), zoom * (1.0 - 0.028 * r2)
                hw = view.px_world / zoom * stretch * 0.5
                col = [0.0, 0.0, 0.0]
                sgx = min(1.0, max(0.0, ubx + dx / zoom * stretch))
                sgy = min(1.0, max(0.0, uby + dy / zoom * stretch))
                X, Y = (sgx - 0.5) * vw_w, (sgy - 0.5) * vw_h
                # The page layer (no tone mapping, no AmbientLight): albedo x light, plus the caustic added in
                # linear light. Each colour is read at its own point (the fringes); the light at the green one.
                mult, cs = page_light(X, Y, amb_page)
                for c, fz in ((0, fr), (1, zoom), (2, fb)):
                    su = min(1.0, max(0.0, ubx + dx / fz * stretch))
                    sv = min(1.0, max(0.0, uby + dy / fz * stretch))
                    col[c] = surface(su, sv, hw)[c] * mult[c] + (cs[1][c] * cs[2] if cs else 0.0)
                # Glass surface: a domed normal, Fresnel 4% face-on rising to the rim, the room reflected in it.
                dnx, dny = ddx / urad, dy / urad
                nx, ny, nz = dnx * 0.85, dny * 0.85, math.sqrt(max(0.0, 1.0 - r2)) + 0.15
                s = 1 / math.sqrt(nx * nx + ny * ny + nz * nz)
                nx, ny, nz = nx * s, ny * s, nz * s
                F = 0.04 + 0.96 * math.pow(1.0 - nz, 5.0)
                t = max(0.0, min(1.0, (r - 0.82) / 0.18))
                dark = 1.0 + (0.82 - 1.0) * (t * t * (3 - 2 * t))
                col = [col[0] * dark, col[1] * dark, col[2] * dark]
                col = [col[0] + (col[0] * 0.97 - col[0]) * 0.5, col[1], col[2] + (col[2] * 0.99 - col[2]) * 0.5]
                if env_on > 0:
                    room = env.sample((2 * nz * nx, 2 * nz * ny, 2 * nz * nz - 1))
                    k = F * env_on
                    col = [col[c] + (room[c] - col[c]) * k for c in range(3)]
                last = tone_bytes(*col)
                R[p], G[p], B[p] = last

        # 3. the brass rim, ferrule and cap and the wooden grip, at LENS_Z
        box = self.pixel_box(view, *self.glass_bounds(gx, gy, lr), LENS_Z)
        pl = view.px_world * LENS_VIEW / lr
        cam_h = CAM_Z - LENS_Z
        for j in range(box[1], box[3]):
            Y = (0.5 - (j + 0.5) / PH) * vw_h * LENS_VIEW
            qy = (Y - gy) / lr
            prev = None
            for i in range(box[0], box[2]):
                X = ((i + 0.5) / PW - 0.5) * vw_w * LENS_VIEW
                qx = (X - gx) / lr
                rho = math.sqrt(qx * qx + qy * qy)
                lx, ly = COS_H * qx + SIN_H * qy, -SIN_H * qx + COS_H * qy
                if rho > 1 + RIM_TUBE + pl and (ly > HANDLE_Y0 + pl or ly < HANDLE_Y1 - CAP_R - pl or abs(lx) > GRIP_R + pl):
                    prev = None
                    continue
                best = None                               # (height, coverage, normal, brass?)
                ut = (rho - 1) / RIM_TUBE
                if abs(ut) < 1 + pl / RIM_TUBE * 0.5:
                    uc = max(-1.0, min(1.0, ut))
                    nz = math.sqrt(max(0.0, 1 - uc * uc))
                    cov = max(0.0, min(1.0, (RIM_TUBE - abs(rho - 1)) / pl + 0.5))
                    if rho > 0:
                        best = (RIM_TUBE * nz, cov, (uc * qx / rho, uc * qy / rho, nz), True)
                for rad, kind in ((FERRULE_R, 0), (GRIP_R, 1), (CAP_R, 2)):
                    if kind == 0:
                        if abs(ly - FERRULE_Y) > FERRULE_LEN / 2:
                            continue
                        ox, oy = lx, 0.0
                    elif kind == 1:
                        yc = min(max(ly, GRIP_Y - GRIP_LEN / 2), GRIP_Y + GRIP_LEN / 2)
                        ox, oy = lx, ly - yc
                    else:
                        ox, oy = lx, ly - CAP_Y
                    dd = math.sqrt(ox * ox + oy * oy)
                    if dd > rad + pl * 0.5:
                        continue
                    cov = max(0.0, min(1.0, (rad - dd) / pl + 0.5))
                    sx_, sy_ = min(1.0, ox / rad), min(1.0, oy / rad)
                    nzl = math.sqrt(max(0.0, 1 - sx_ * sx_ - sy_ * sy_))
                    h = rad * nzl
                    if best is None or h > best[0]:
                        n = (COS_H * sx_ - SIN_H * sy_, SIN_H * sx_ + COS_H * sy_, nzl)
                        best = (h, cov, n, kind != 1)
                if best is None or best[1] <= 0:
                    prev = None
                    continue
                _, cov, n, is_brass = best
                p = j * PW + i
                if stride == 2 and (i - box[0]) % 2 and prev is not None and cov >= 1:
                    R[p], G[p], B[p] = prev
                    continue
                vx, vy, vz = -X, -Y, cam_h
                s = 1 / math.sqrt(vx * vx + vy * vy + vz * vz)
                V = (vx * s, vy * s, vz * s)
                col = self.shade_glass(n, V, is_brass, f_env, pg.fill_intensity)
                r8, g8, b8 = prev = tone_bytes(*col)
                if cov < 1:
                    r8 = int(R[p] + (r8 - R[p]) * cov + 0.5)
                    g8 = int(G[p] + (g8 - G[p]) * cov + 0.5)
                    b8 = int(B[p] + (b8 - B[p]) * cov + 0.5)
                R[p], G[p], B[p] = r8, g8, b8
        return R, G, B

    def shade_glass(self, n, V, is_brass, f_env, fill):
        """MeshPhysicalMaterial, simplified: brass (metal 1, roughness 0.28, clearcoat 0.4) or the grip (dielectric
        0x3a2214, roughness 0.42, clearcoat 0.6), lit by the room (environmentIntensity) and the lamp."""
        env = self.env
        nv = max(1e-4, n[0] * V[0] + n[1] * V[1] + n[2] * V[2])
        Rv = (2 * nv * n[0] - V[0], 2 * nv * n[1] - V[1], 2 * nv * n[2] - V[2])
        room = env.sample(Rv, blurred=True)
        key = KEY_LIN
        if is_brass:
            base_spec, rough, cc, cc_rough, diffuse = BRASS_LIN, BRASS_ROUGH, BRASS_CC, BRASS_CC_ROUGH, (0.0, 0.0, 0.0)
        else:
            base_spec, rough, cc, cc_rough, diffuse = (0.04, 0.04, 0.04), GRIP_ROUGH, GRIP_CC, GRIP_CC_ROUGH, GRIP_LIN
        spec_ibl = dfg(base_spec, 1.0, rough, nv)
        spec_key, nl = ggx(n, V, LAMP, rough, base_spec)
        cc_ibl = dfg((0.04, 0.04, 0.04), 1.0, cc_rough, nv)
        cc_key, _ = ggx(n, V, LAMP, cc_rough, (0.04, 0.04, 0.04))
        fcc = 0.04 + 0.96 * math.pow(1 - nv, 5)
        irr = env.irr_lookup(n) if not is_brass else (0.0, 0.0, 0.0)
        out = []
        for c in range(3):
            d = diffuse[c] / math.pi * (irr[c] * f_env + fill + key[c] * nl)
            s_ = room[c] * f_env * spec_ibl[c] + key[c] * nl * spec_key[c]
            ccv = cc * (room[c] * f_env * cc_ibl[c] + key[c] * nl * cc_key[c])
            out.append((d + s_) * (1 - cc * fcc) + ccv)
        return out

    @staticmethod
    def glass_bounds(cx, cy, lr):
        """World rectangle round the glass's outline centred at (cx, cy): the rim's square and the handle's end."""
        rim = (1 + RIM_TUBE) * lr
        ex, ey = cx + SIN_H * GLASS_REACH * lr, cy - COS_H * GLASS_REACH * lr
        g = GRIP_R * lr
        return min(cx - rim, ex - g), min(cy - rim, ey - g), max(cx + rim, ex + g), max(cy + rim, ey + g)

    @staticmethod
    def pixel_box(view, x0, y0, x1, y1, z):
        """The terminal pixels that world rectangle [x0, x1] x [y0, y1] at height z covers, clipped to the picture."""
        s = (CAM_Z - z) / CAM_Z
        PW, PH = view.PW, view.PH
        i0 = math.floor((x0 / (view.vw_w * s) + 0.5) * PW) - 1
        i1 = math.ceil((x1 / (view.vw_w * s) + 0.5) * PW) + 1
        j0 = math.floor((0.5 - y1 / (view.vw_h * s)) * PH) - 1
        j1 = math.ceil((0.5 - y0 / (view.vw_h * s)) * PH) + 1
        return max(0, i0), max(0, j0), min(PW, i1), min(PH, j1)

def write_safely(text):
    try:
        sys.stdout.write(text)
        sys.stdout.flush()
    except BrokenPipeError:
        devnull = os.open(os.devnull, os.O_WRONLY)
        os.dup2(devnull, sys.stdout.fileno())


# ================================ TERMINAL ================================
RAMP = " .,:-~=+*vxo%#&W@"
HUD_BG, HUD_FG = (243, 238, 228), (29, 26, 22)    # the page's --paper and --ink
STATUS_ROWS = 2
MIN_W, MIN_H = 40, 16
FPS_CAP = 30
ARROW_STEP = 0.03                                   # an arrow key moves the glass 3% of the view
MOUSE_ON, MOUSE_OFF = "\x1b[?1000h\x1b[?1002h\x1b[?1006h", "\x1b[?1000l\x1b[?1002l\x1b[?1006l"   # SGR clicks and drags
MOUSE_RE = re.compile(r"\x1b\[<(\d+);(\d+);(\d+)([Mm])")
ESC_PREFIX_RE = re.compile(r"\x1b(\[[0-?]*[ -/]*|O)")      # a sequence cut off mid-way
CSI_RE = re.compile(r"\x1b(\[[0-?]*[ -/]*[@-~]|O.)")          # any complete CSI or SS3 key sequence
ARROWS = {"A": "up", "B": "down", "C": "right", "D": "left"}


class Scene:
    """The page running: its state, the clock performance.now() would read, and reduced motion."""

    def __init__(self, zoom, still, rand):
        self.pg = Page(VIRTUAL_DPR)
        self.still = still
        self.clock = 0.0
        PaperState.random, PaperState.fonts_ready = rand, False
        if zoom != ZOOM_DEFAULT:
            set_zoom(self.pg, zoom)
        hdr_landed(self.pg)              # the room is baked into this file: it lands before the first frame

    def first_paint(self, view_w, view_h):
        """The page's load: resize() with the fonts not ready yet (blank newsprint), then the fonts arrive."""
        resize(self.pg, view_w, view_h)
        PaperState.fonts_ready = True

    def step(self, delta):
        self.clock += delta
        frame(self.pg, delta, self.clock * 1000, self.still)

    def now(self):
        return self.clock * 1000


def to_ansi(fr, view, lines):
    r8, g8, b8 = fr
    PW = view.PW
    out = ["\x1b[H\x1b[48;2;%d;%d;%dm\x1b[38;2;%d;%d;%dm" % (HUD_BG + HUD_FG)]
    for s in lines:
        out.append(s + "\r\n")
    for k in range(view.rows):
        a, b = 2 * k * PW, (2 * k + 1) * PW
        last = None
        for x in range(PW):
            cell = (r8[a + x], g8[a + x], b8[a + x], r8[b + x], g8[b + x], b8[b + x])
            if cell == last:
                out.append("\u2580")
            else:
                out.append("\x1b[38;2;%d;%d;%d;48;2;%d;%d;%dm\u2580" % cell)
                last = cell
        if k < view.rows - 1:
            out.append("\r\n")
    return "".join(out)


def to_text(fr, view):
    """One letter per cell from RAMP by brightness, as the other terminal twins print it."""
    r8, g8, b8 = fr
    PW, n = view.PW, len(RAMP) - 1
    rows = []
    for k in range(view.rows):
        a, b = 2 * k * PW, (2 * k + 1) * PW
        s = []
        for x in range(PW):
            m = (max(r8[a + x], g8[a + x], b8[a + x]) + max(r8[b + x], g8[b + x], b8[b + x])) / 510
            s.append(RAMP[min(n, int(m * n + 0.5))])
        rows.append("".join(s).rstrip())
    return rows


def status_lines(sc, W, paused, fps, stride):
    pg = sc.pg
    if sc.still:
        mode = "reduced motion"
    elif sc.now() - pg.last_pointer > IDLE_MS:
        mode = "drifting"
    else:
        mode = "following the pointer"
    parts = ["paper lens", "The Daily Lens", "zoom %s" % pg.zoom_text, "glass %s" % mode,
             "room light %d%%" % round(pg.env_fade * 100)]
    extra = "t %.1fs%s%s%s · click/drag aim · arrows move · -/+ zoom · Space pause · Q quit" % (
        pg.t, " · %.0f fps" % fps if fps else "", " · half width" if stride == 2 else "", " · paused" if paused else "")
    full = " · ".join(parts)
    if len(full) <= W:
        lines = [full, extra]
    else:
        lines = [" · ".join(parts[:3]), " · ".join(parts[3:]) + " · " + extra]
    return [(" " + x)[:W].ljust(W) for x in lines]


_pending, _pending_at = "", 0.0   # unfinished escape sequence carried over to later reads, and when it began
ESC_WAIT = 0.25                    # how long a cut-off sequence may wait for its end before it is dropped


def read_keys(fd):
    """Keys pressed since the last frame: names ("up", "esc", letters), plus ("mouse", b, x, y, down)."""
    global _pending, _pending_at
    fresh = ""
    while select.select([fd], [], [], 0)[0]:
        chunk = os.read(fd, 64)
        if not chunk:
            break
        fresh += chunk.decode(errors="ignore")
    now = time.monotonic()
    carried = _pending
    data, _pending = carried + fresh, ""
    keys, i = [], 0
    while i < len(data):
        if data[i] == "\x1b":
            if data[i + 1:i + 2] in ("[", "O") and data[i + 2:i + 3] in ARROWS:
                keys.append(ARROWS[data[i + 2]])         # plain arrows; Shift/Ctrl+arrows carry a ;2 and fall to CSI_RE
                i += 3
                continue
            m = MOUSE_RE.match(data, i)
            if m:
                keys.append(("mouse", int(m[1]), int(m[2]), int(m[3]), m[4] == "M"))
                i = m.end()
                continue
            if ESC_PREFIX_RE.fullmatch(data, i):   # cut off mid-sequence: wait for the rest over the next reads,
                since = _pending_at if carried and i == 0 else now
                if now - since < ESC_WAIT:          # and drop it if it never comes: never read it as Esc
                    _pending, _pending_at = data[i:], since
                break
            if data.startswith("\x1b[<", i):   # malformed mouse report: skip it, never treat it as Esc
                i += 3
                continue
            m = CSI_RE.match(data, i)          # Home, End, PageUp, F-keys, Shift+arrows...: ignore, don't quit
            if m:
                i = m.end()
                continue
            keys.append("esc")
        else:
            keys.append(data[i].lower())
        i += 1
    return keys


def handle_key(sc, view, k):
    """One key: True if it quits. The zoom keys are the page's − / + chip, the arrows a keyboard pointer."""
    pg = sc.pg
    if k in ("q", "esc", "\x03"):
        return True
    if k in ("-", "_"):
        zoom_out_click(pg)
    elif k in ("+", "="):
        zoom_in_click(pg)
    elif k in ARROWS.values() and view:
        tx, ty = pg.target
        dx = {"left": -ARROW_STEP, "right": ARROW_STEP}.get(k, 0.0)
        dy = {"up": ARROW_STEP, "down": -ARROW_STEP}.get(k, 0.0)
        tx, ty = min(0.5, max(-0.5, tx + dx)), min(0.5, max(-0.5, ty + dy))
        aim_at(pg, (tx + 0.5) * view.vw, (0.5 - ty) * view.vh, sc.now())
    return False


def click_aim(sc, view, col, row):
    """A click or drag on terminal cell (col, row), both from 0, as the page's pointer event in the virtual window."""
    aim_at(sc.pg, (col + 0.5) * CSS_PX, (2 * row + 1) * CSS_PX, sc.now())


# ---------- checks ----------
def selftest():
    ok = True

    def report(name, passed, detail):
        nonlocal ok
        ok = ok and passed
        print("%s  %s: %s" % ("PASS" if passed else "FAIL", name, detail))

    # 1. The seeded rand is the minimal standard generator: 16807, 282475249, 1622650073 from seed 1.
    r = lehmer(1)
    got = [round(r() * 2147483647) for _ in range(3)]
    report("lehmer(1) = minstd", got == [16807, 282475249, 1622650073], "%s" % got)

    # 2. Numbers in the page's template strings (font sizes, speckle alphas) print as JavaScript prints them.
    cases = [(11, "11"), (27.306666666666665, "27.306666666666665"), (1e-7, "1e-7"), (5e-5, "0.00005"),
             (1e21, "1e+21"), (123456789012345680000, "123456789012345680000"), (0.1 + 0.2, "0.30000000000000004"),
             (-2.5e-7, "-2.5e-7"), (4096 * 0.075, "307.2"), (0.0, "0")]
    bad = [(x, js_num(x), want) for x, want in cases if js_num(x) != want]
    report("js_num = Number.toString", not bad, "%d cases, %d wrong%s" % (len(cases), len(bad), " (first: %r)" % (bad[0],) if bad else ""))

    # 3. lens-check.mjs 2: with ENV_ROT the photo's ceiling (y up) lands above the desk (+z), and the lamp lands at
    #    (-0.4433, 0.5093, 0.7376), worked out by hand from Rz(-90 deg) Rx(90 deg).
    up = lamp_in_world((0, 1, 0), ENV_LOOKUP)
    want = v3_normalize((-0.4433, 0.5093, 0.7376))
    e1 = max(abs(a - b) for a, b in zip(up, (0, 0, 1)))
    e2 = max(abs(a - b) for a, b in zip(LAMP, want))
    report("room turned so the lamp is upper left", e1 < 1e-9 and e2 < 1e-4,
           "ceiling -> (%.4f, %.4f, %.4f), lamp (%.4f, %.4f, %.4f), %.1f deg up" % (up + LAMP + (math.degrees(math.asin(max(-1, min(1, LAMP[2])))),)))

    # 4. lens-check.mjs 3: focusOffset is where a ray from the lens centre along the light meets the paper (z = 0).
    worst = 0.0
    for L, h in ((LAMP, 1.1), (v3_normalize((1, 0, 1)), 1.0), ((0.0, 0.0, 1.0), 2.0)):
        tt = h / L[2]                                 # (0, 0, h) - t L reaches z = 0
        hit = (-L[0] * tt, -L[1] * tt)
        f = focus_offset(L, h)
        worst = max(worst, abs(f[0] - hit[0]), abs(f[1] - hit[1]))
    f45 = focus_offset(v3_normalize((1, 0, 1)), 1)
    report("focus offset = ray hit", worst < 1e-9 and abs(f45[0] + 1) < 1e-12 and abs(f45[1]) < 1e-12,
           "worst %.1e over 3 lights; at 45 deg from +x the spot is %.3f, %.3f (expected -1, 0); FOCUS at LENS_Z %.3f, %.3f"
           % (worst, f45[0], f45[1], FOCUS[0], FOCUS[1]))

    # 5. lens-check.mjs 5: the glass lands under the pointer. The page's own aimAt and frame (reduced motion, so pos
    #    jumps to target), projected with the page's camera: the lens centre is the pointer's screen fraction.
    pg = Page(2)
    resize(pg, 1600, 900, paint=False)
    worst = 0.0
    for fx in (-0.45, -0.2, 0, 0.3, 0.48):
        for fy in (-0.45, -0.1, 0, 0.25, 0.48):
            aim_at(pg, (fx + 0.5) * 1600, (0.5 - fy) * 900, 0)
            frame(pg, 1 / 60, 100, True)
            worst = max(worst, abs(pg.u_lens[0] - (fx + 0.5)), abs(pg.u_lens[1] - (fy + 0.5)))
    report("glass under the pointer", worst < 1e-6, "25 pointer positions at 16:9, worst miss %.1e of the screen (LENS_VIEW %.4f)"
           % (worst, LENS_VIEW))

    # 6. lens-check.mjs 6: rtPage holds only the square under the glass. At every zoom it has one texel per screen pixel
    #    at the lens centre, holds every point the shader reads, and is drawn where the shader reads it.
    rows, problems = [], []
    for w, h, dpr in ((390, 844, 3), (768, 1024, 2), (1440, 900, 2), (2560, 1440, 2), (5120, 2880, 2)):
        pg = Page(dpr)
        resize(pg, w, h, paint=False)
        cam, bh, side = pg.cam, pg.u_res[1], pg.rt_size[0]
        rad = project((pg.lens_r, 0, LENS_Z), cam)[0] * 0.5 * cam.aspect     # the lens radius as the loop measures it
        for zoom in (ZOOM_MIN, ZOOM_DEFAULT, ZOOM_MAX):
            for bx, by in ((0.5, 0.5), (0.05, 0.9), (0.93, 0.12)):
                span = frame_lens_target(cam, (bx, by), rad, zoom)
                for a in range(16):
                    for r in (0, 0.5, 1):
                        dx, dy = math.cos(a / 8 * math.pi) * r * rad / cam.aspect, math.sin(a / 8 * math.pi) * r * rad
                        for f in (zoom * (1 + 0.028 * r * r), zoom, zoom * (1 - 0.028 * r * r)):
                            ox, oy = dx / f * (1 + 0.45 * r * r), dy / f * (1 + 0.45 * r * r)
                            u, v = 0.5 + ox / span[0], 0.5 + oy / span[1]            # where the shader reads it
                            p = project(((bx + ox - 0.5) * pg.view['w'], (by + oy - 0.5) * pg.view['h'], 0), cam)
                            if max(abs(u - (p[0] * 0.5 + 0.5)), abs(v - (p[1] * 0.5 + 0.5))) > 1e-6:
                                problems.append("%dx%d at %.1fx read away from where it was drawn" % (w, h, zoom))
                            if not (0 <= u <= 1 and 0 <= v <= 1):
                                problems.append("%dx%d at %.1fx read outside" % (w, h, zoom))
                cam.clear_view_offset()
                density = side / (span[1] * bh) / zoom
                if not 1 - 1e-9 <= density < 1.01:
                    problems.append("%dx%d at %.1fx %.3f texels per pixel" % (w, h, zoom, density))
        if max(pg.canvas_size) > 8192 or canvas_width(w, h, pg.DPR, 4096) > 4096:
            problems.append("%dx%d canvas %dx%d" % ((w, h) + pg.canvas_size))
        rows.append("%dx%d@%d %dpx, canvas %d" % (w, h, dpr, side, pg.canvas_size[0]))
    report("lens target", not problems, ", ".join(rows) + (" (problems: %s)" % problems[:3] if problems else ""))

    # 7. lens-check.mjs 4 and 7: the paper's light from the baked room (irradiance about +z) plus the lamp, times the
    #    exposure, is about 1, and it stays flat while the room crossfades in for the stand-in ambient.
    env = Env()
    lum = lambda c: 0.2126 * c[0] + 0.7152 * c[1] + 0.0722 * c[2]
    E = lum(env.paper_irr)
    lamp = KEY_INTENSITY * max(LAMP[2], 0)
    shown = (E + lamp) / math.pi * EXPOSURE
    lo = min(((ENV_FILL * (1 - f / 20) + E * f / 20) + lamp) / math.pi * EXPOSURE for f in range(21))
    hi = max(((ENV_FILL * (1 - f / 20) + E * f / 20) + lamp) / math.pi * EXPOSURE for f in range(21))
    report("paper light", 0.9 < shown < 1.1 and (hi - lo) / hi < 0.02,
           "photo %.3f + lamp %.3f = %.3f, x exposure %.2f = %.3f (about 1); %.2f%% swing over the HDR crossfade"
           % (E / math.pi, lamp / math.pi, (E + lamp) / math.pi, EXPOSURE, shown, (hi - lo) / hi * 100))

    # 8. The zoom chip: steps of 0.3 from 2.4, clamped to 1.4..4.5, always on the 0.1 grid; the wheel steps 0.2.
    pg = Page(1)
    seen = []
    for _ in range(10):
        zoom_in_click(pg)
        seen.append(pg.u_zoom)
    top = pg.u_zoom
    for _ in range(20):
        zoom_out_click(pg)
        seen.append(pg.u_zoom)
    bottom = pg.u_zoom
    wheel(pg, -120)
    grid = all(abs(z * 10 - round(z * 10)) < 1e-9 for z in seen)
    report("zoom chip", top == 4.5 and bottom == 1.4 and grid and pg.u_zoom == 1.6 and pg.zoom_text == "1.6×",
           "+0.3 x10 stops at %.1f, -0.3 x20 at %.1f, all on the 0.1 grid: %s; a wheel turn up gives %s" % (top, bottom, grid, pg.zoom_text))

    # 9. The loop: the room fades in over 0.5 s, the idle glass follows the drift formula, and after a pointer move
    #    it settles on the pointer (1 - e^(-10 dt) per frame: 1 s at 60 fps leaves e^-10 of the gap).
    pg = Page(2)
    resize(pg, 1440, 900, paint=False)
    hdr_landed(pg)
    now, fade_at = 1000.0, None
    for k in range(120):
        now += 1000 / 60
        frame(pg, 1 / 60, now, False)
        if fade_at is None and not pg.env_fading:
            fade_at = (k + 1) / 60
    drift = (-0.12 + math.sin(pg.t * 0.18) * 0.22, 0.12 + math.sin(pg.t * 0.13 + 1) * 0.16)
    on_drift = abs(pg.target[0] - drift[0]) < 1e-12 and abs(pg.target[1] - drift[1]) < 1e-12
    aim_at(pg, 1000, 300, now)
    gap0 = math.hypot(pg.target[0] - pg.pos[0], pg.target[1] - pg.pos[1])
    for _ in range(60):
        now += 1000 / 60
        frame(pg, 1 / 60, now, False)
    gap1 = math.hypot(pg.target[0] - pg.pos[0], pg.target[1] - pg.pos[1])
    held = pg.target == (1000 / 1440 - 0.5, 0.5 - 300 / 900)
    for _ in range(250):                              # 4 s with no pointer: the drift takes over again
        now += 1000 / 60
        frame(pg, 1 / 60, now, False)
    back = pg.target != (1000 / 1440 - 0.5, 0.5 - 300 / 900)
    ratio = gap1 / gap0 if gap0 else 0
    report("glass motion", fade_at is not None and abs(fade_at - 0.5) < 0.02 and on_drift and held and back
           and abs(ratio - math.exp(-10)) < 1e-9 * max(1, ratio),
           "room faded in after %.3f s; idle target on the drift curve: %s; 1 s after a pointer move the gap is %.3e of what it was "
           "(e^-10 = %.3e); drift again after 4 s idle: %s" % (fade_at or -1, on_drift, ratio, math.exp(-10), back))

    # 10. The newspaper's layout (paintPaper on a recording canvas): five columns and In Brief on a wide page, two on a
    #     tall one; the masthead centred; one speckle per 900 canvas pixels; no text set past the page's margins.
    def layout(W, H):
        PaperState.random, PaperState.fonts_ready = lehmer(3), True
        g = Canvas2D()
        paint_paper(g, W, H)
        texts, font, align = [], "", "start"
        for op in g.ops:
            if op[0] == "set" and op[1] == "font":
                font = op[2]
            elif op[0] == "set" and op[1] == "textAlign":
                align = op[2]
            elif op[0] == "fillText":
                g2 = Canvas2D()
                object.__setattr__(g2, "font", font)
                wdt = g2.measure_text(op[1]).width
                x0 = op[2] - (wdt / 2 if align == "center" else wdt if align == "right" else 0)
                texts.append((op[1], x0, x0 + wdt, op[3]))
        rules = sum(1 for k, op in enumerate(g.ops) if op[0] == "stroke") - 3
        speckles = sum(1 for op in g.ops if op[0] == "fillRect") - 2
        return texts, rules, speckles
    W, H = 4096, 2560
    texts, rules, speckles = layout(W, H)
    M = W * 0.04
    mast = [t for t in texts if t[0] == "The Daily Lens"]
    outside = [t for t in texts if t[1] < M - 1e-6 or t[2] > W - M + 1e-6 or t[3] > H - M + 1e-6]
    brief = any(t[0] == "In Brief" for t in texts)
    t2, rules2, _ = layout(1560, 3376)
    report("newspaper layout", len(mast) == 1 and abs((mast[0][1] + mast[0][2]) / 2 - W / 2) < 1e-9 and not outside and brief
           and speckles == math.ceil(W * H / 900) and not any(t[0] == "In Brief" for t in t2),
           "%d text runs on a %dx%d canvas, masthead centred, %d past the margins, In Brief: %s, %d speckles; a tall "
           "1560x3376 page has %d text runs and no In Brief" % (len(texts), W, H, len(outside), brief, speckles, len(t2)))

    # 11. NeutralToneMapping at exposure 0.85, known answers worked from the GLSL by hand, and the paper's tone.
    k1 = neutral(0.0, 0.0, 0.0)
    k2 = neutral(0.5, 0.5, 0.5)                      # 0.425 - 0.04 = 0.385, below the compression knee
    k3 = neutral(100.0, 100.0, 100.0)
    paper = tone_bytes(*(srgb_to_linear(c / 255) * (E + lamp) / math.pi for c in (0xf3, 0xee, 0xe4)))
    report("tone mapping", k1 == (0.0, 0.0, 0.0) and all(abs(v - 0.385) < 1e-12 for v in k2) and all(0.999 < v <= 1 for v in k3)
           and abs(paper[0] - 0xf3) < 16, "0 -> %.3f, 0.5 -> %.4f, 100 -> %.5f; newsprint #f3eee4 lit and tone mapped shows as "
           "#%02x%02x%02x" % (k1[0], k2[0], k3[0], *paper))

    # 12. The picture: paper away from the glass is newsprint; the glass's shadow takes the lamp off the paper; the
    #     lens shows the paper; the rim is brass. 120 x 40, the glass parked with reduced motion.
    sc = Scene(ZOOM_DEFAULT, True, lehmer(1))
    view_w, view_h = 120 * CSS_PX, 76 * CSS_PX
    sc.first_paint(view_w, view_h)
    ren = Renderer()
    view = View(120, 38, sc.pg, ren.env, ren.wood)
    aim_at(sc.pg, 0.42 * view_w, 0.55 * view_h, 0)
    sc.step(1.0)
    R, G, B = ren.render(sc.pg, view)
    pg = sc.pg
    gx, gy = pg.glass_position[0], pg.glass_position[1]

    def px_at(X, Y, z=0.0):
        s = (CAM_Z - z) / CAM_Z
        i = int((X / (view.vw_w * s) + 0.5) * view.PW)
        j = int((0.5 - Y / (view.vw_h * s)) * view.PH)
        return j * view.PW + i
    # A point in the disc's shadow but beside the glass on screen: from the shadow's centre, 0.7 lens radii across the
    # light (the handle points along it), clear of the rim, the handle and the caustic.
    fl = math.hypot(FOCUS[0], FOCUS[1])
    p_shadow = px_at(gx + FOCUS[0] + 0.7 * pg.lens_r * -FOCUS[1] / fl, gy + FOCUS[1] + 0.7 * pg.lens_r * FOCUS[0] / fl)
    p_free = px_at(gx - 2.5 * pg.lens_r * FOCUS[0] / fl, gy - 2.5 * pg.lens_r * FOCUS[1] / fl)
    p_rim = px_at(gx - pg.lens_r, gy, LENS_Z)
    base = view.base_frame([ren.env.paper_irr[c] * pg.environment_intensity + pg.fill_intensity for c in range(3)])
    lum8 = lambda p, a=(R, G, B): 0.2126 * a[0][p] + 0.7152 * a[1][p] + 0.0722 * a[2][p]
    ratio = lum8(p_shadow) / max(1, lum8(p_shadow, base))
    want = E / (E + lamp)
    report("picture", R[p_free] == base[0][p_free] and 0.6 < ratio < 0.95 and R[p_rim] > B[p_rim] + 30,
           "free paper rgb(%d, %d, %d); in the glass's shadow %.2f of the lit paper (the lamp's share gone: radiance x %.2f); "
           "rim rgb(%d, %d, %d)" % (R[p_free], G[p_free], B[p_free], ratio, want, R[p_rim], G[p_rim], B[p_rim]))

    # 13. The embedded room is the page's own HDR: re-bake it from ThreeJSPaperLens when that repo is next door.
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), HDR_REL)
    if os.path.exists(path):
        fresh = {}
        exec(bake_env(path), fresh)
        same = unpack(fresh["ENV_DATA"], 4, ENV_W * 4) == unpack(ENV_DATA, 4, ENV_W * 4)
        report("room is the page's HDR", same, "re-baked %s: %s" % (os.path.basename(path),
               "byte-identical to ENV_DATA" if same else "differs from the embedded data"))
    else:
        print("SKIP  room is the page's HDR: %s not found" % os.path.normpath(path))
    return 0 if ok else 1


# ---------- main ----------
def parse_args(argv):
    ap = argparse.ArgumentParser(description="A newspaper under a brass magnifying glass, in the terminal.")
    ap.add_argument("--zoom", type=float, default=ZOOM_DEFAULT, help="magnification, %.1f..%.1f (the page's chip)" % (ZOOM_MIN, ZOOM_MAX))
    ap.add_argument("--still", action="store_true", help="reduced motion, as prefers-reduced-motion: the glass does not drift")
    ap.add_argument("--seed", type=int, help="seed the newsprint's speckle for a repeatable picture")
    ap.add_argument("--at", type=float, metavar="T", help="print one plain-text frame at T seconds and exit")
    ap.add_argument("--dump-twin", action="store_true", help="print the page port's results as JSON lines (checks/js-twin.mjs)")
    ap.add_argument("--selftest", action="store_true", help="run the self-checks (exit 0 pass, 1 fail)")
    ap.add_argument("--selftest-control", action="store_true", help="self-checks with the room photo upside down: must exit 1")
    ap.add_argument("--bench", type=int, metavar="FRAMES", help=argparse.SUPPRESS)
    ap.add_argument("--bake-env", metavar="HDR_B64", help=argparse.SUPPRESS)
    ap.add_argument("--bake-wood", metavar="BMP", help=argparse.SUPPRESS)
    args = ap.parse_args(argv)
    if not ZOOM_MIN <= args.zoom <= ZOOM_MAX:
        ap.error("--zoom must be between %.1f and %.1f" % (ZOOM_MIN, ZOOM_MAX))
    if args.at is not None and not 0 <= args.at <= 600:
        ap.error("--at must be between 0 and 600 seconds")
    return args


def scene_size():
    W, H = shutil.get_terminal_size((100, 40))
    return W, H - STATUS_ROWS


def make_scene(args, W, rows):
    rand = random.random if args.seed is None else lehmer(args.seed)
    sc = Scene(args.zoom, args.still, rand)
    sc.first_paint(W * CSS_PX, rows * 2 * CSS_PX)
    return sc


def bench(frames, args):
    W, rows = scene_size()
    ren = Renderer()
    sc = make_scene(args, W, rows)
    t0 = time.perf_counter()
    view = View(W, rows, sc.pg, ren.env, ren.wood)
    print("%dx%d view built in %.0f ms (paper raster %dx%d)" % (W, rows + STATUS_ROWS, (time.perf_counter() - t0) * 1000,
                                                              view.paper.RW, view.paper.RH))

    def run(label, n, stride):
        tim = {"sim": 0.0, "render": 0.0, "encode": 0.0}
        t0 = time.perf_counter()
        for _ in range(n):
            a = time.perf_counter()
            sc.step(1 / 30)
            b = time.perf_counter()
            fr = ren.render(sc.pg, view, stride)
            c = time.perf_counter()
            to_ansi(fr, view, status_lines(sc, W, False, 0, stride))
            d = time.perf_counter()
            tim["sim"] += b - a
            tim["render"] += c - b
            tim["encode"] += d - c
        total = time.perf_counter() - t0
        print("%dx%d %-34s %5.1f fps (%s ms per frame)" % (W, rows + STATUS_ROWS, label, n / total,
              ", ".join("%s %.1f" % (k, v / n * 1000) for k, v in tim.items())))
    run("t 0..0.5 s: the room fades in", 15, 1)
    run("drifting, zoom %.1f" % sc.pg.u_zoom, frames, 1)
    set_zoom(sc.pg, ZOOM_MAX)
    run("drifting, zoom 4.5", frames, 1)
    run("drifting, zoom 4.5, half width", frames, 2)


def main():
    args = parse_args(sys.argv[1:])
    if args.selftest or args.selftest_control:
        if args.selftest_control:
            set_control()
            print("control run: the room photo is turned upside down (ENV_ROT.x negated), the checks must fail")
        sys.exit(selftest())
    if args.dump_twin:
        write_safely("\n".join(dump_twin()) + "\n")
        return
    if args.bake_env:
        write_safely(bake_env(args.bake_env))
        return
    if args.bake_wood:
        write_safely(bake_wood(args.bake_wood))
        return
    if args.bench:
        bench(args.bench, args)
        return

    if args.at is not None:
        W, rows = scene_size()
        if W < MIN_W or rows < MIN_H - STATUS_ROWS:
            print("Make the terminal at least %dx%d." % (MIN_W, MIN_H))
            return
        if args.seed is None:
            args.seed = 1
        ren = Renderer()
        sc = make_scene(args, W, rows)
        view = View(W, rows, sc.pg, ren.env, ren.wood)
        while sc.clock + 1e-9 < args.at:
            sc.step(min(1 / 30, args.at - sc.clock))
        fr = ren.render(sc.pg, view)
        text = [s.rstrip() for s in status_lines(sc, W, False, 0, 1)] + to_text(fr, view)
        write_safely("\n".join(text) + "\n")
        return

    # Everything that can fail is built before the terminal changes, so nothing here can strand it.
    ren = Renderer()
    W0, rows0 = scene_size()
    sc = make_scene(args, max(W0, 1), max(rows0, 1))
    out = sys.stdout
    fd = sys.stdin.fileno()
    old = None
    if termios and sys.stdin.isatty():
        old = termios.tcgetattr(fd)

    def enter():
        if old:
            tty.setcbreak(fd)
        out.write("\x1b[?1049h\x1b[?25l\x1b[48;2;%d;%d;%dm\x1b[2J" % HUD_BG + (MOUSE_ON if old else ""))
        out.flush()

    def leave():
        if old:
            termios.tcsetattr(fd, termios.TCSADRAIN, old)
        out.write((MOUSE_OFF if old else "") + "\x1b[0m\x1b[2J\x1b[?25h\x1b[?1049l")
        out.flush()

    redraw, suspend = [False], [False]

    def on_suspend(signum, frame_):           # Ctrl+Z: only note it; the loop suspends between frames
        suspend[0] = True

    def do_suspend():                         # give the shell a clean terminal, take it back on fg
        suspend[0] = False
        leave()
        signal.signal(signal.SIGTSTP, signal.SIG_DFL)
        os.kill(os.getpid(), signal.SIGTSTP)  # stops here until the shell resumes us
        signal.signal(signal.SIGTSTP, on_suspend)
        enter()
        redraw[0] = True

    if old and hasattr(signal, "SIGTSTP"):
        signal.signal(signal.SIGTSTP, on_suspend)
    enter()
    view, size, paused, stride = None, None, False, 1
    fps, slow, quick, frames, acc = 0.0, 0, 0, 0, 0.0
    last = time.monotonic()
    try:
        while True:
            if suspend[0]:
                do_suspend()
            now = time.monotonic()
            dt, last = now - last, now
            W, rows = scene_size()
            if (W, rows) != size or redraw[0]:
                size, redraw[0] = (W, rows), False
                out.write("\x1b[0m\x1b[48;2;%d;%d;%dm\x1b[2J" % HUD_BG)
                view = View(W, rows, sc.pg, ren.env, ren.wood) if W >= MIN_W and rows >= MIN_H - STATUS_ROWS else None
                last = time.monotonic()            # building the tables is not scene time
            for k in read_keys(fd) if old else []:
                if isinstance(k, tuple):
                    _, b, x, y, down = k
                    r = y - 1 - STATUS_ROWS
                    # a left press or a drag with it held moves the glass (pointerdown / pointermove); the wheel is ignored
                    if view and down and not b & 64 and (b & 3) == 0 and 0 <= r < view.rows:
                        click_aim(sc, view, min(view.PW - 1, max(0, x - 1)), r)
                    continue
                if k == " ":
                    paused = not paused
                elif handle_key(sc, view, k):
                    return
            if not view:
                out.write("\x1b[H\x1b[38;2;29;26;22mMake the terminal at least %dx%d." % (MIN_W, MIN_H))
                out.flush()
                time.sleep(0.3)
                continue
            if not paused:
                sc.step(dt)
            fr = ren.render(sc.pg, view, stride)
            out.write(to_ansi(fr, view, status_lines(sc, W, paused, fps, stride)))
            out.flush()
            spent = time.monotonic() - now
            frames += 1
            acc += max(spent, 1 / FPS_CAP)
            if acc >= 0.5:
                fps, frames, acc = frames / acc, 0, 0.0
                # Below 12 fps the lens is shaded at half width; above 22 it goes back.
                slow = slow + 1 if fps < 12 else 0
                quick = quick + 1 if fps > 22 else 0
                if stride == 1 and slow >= 2:
                    stride, slow = 2, 0
                elif stride == 2 and quick >= 4:
                    stride, quick = 1, 0
            time.sleep(max(0.0, 1 / FPS_CAP - spent))
    except KeyboardInterrupt:
        pass
    finally:
        if old and hasattr(signal, "SIGTSTP"):
            signal.signal(signal.SIGTSTP, signal.SIG_DFL)
        leave()




# ---------- baked data (generated: python3 paperlens.py --bake-env ../../ThreeJS/ThreeJSPaperLens/textures/poly_haven_studio_1k.hdr.b64.txt, and
# --bake-wood wood.bmp from sips -s format bmp -z 128 128 textures/wood_table_worn_diff_2k.jpg) ----------
# ENV_DATA: the room HDR box-filtered to 128 x 64, RGBE, PNG Sub filter, zlib, base64. WOOD_DATA: one 128 x 128 tile of the desk's
# colour map, sRGB bytes, same packing.
ENV_SIZE = (128, 64)   # from a 1024x512 HDR
ENV_DATA = """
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
"""
WOOD_DATA = """
eNpNvYmvrNl13XfON1bVva+b3e91N2koSIDAgc2hmyIp2pkQZEJsk+bQLVGiKDuxYSSA/3UDsbrfvVX1Tedkr9869RRKorrfu7fq
+86wh7XXXvuvvnpbU6o59X1Xa7dsR5dSyrWktK7H0OVxyGP8X8q3dZ+HoZTSD904Tt++3PZ9j79Kte7HPvTDsqz+q5zS/b6dpj4+
5L7s8fF9zsPY5VL7IQ19v+5lP0rucq1pHro+/iF1fR//2sXPpZzqsddShrFftyM+bd+PvutKLX08W6pDny9Pl9fb/vffvXx0HkrK
8VTneTyOchz1dt+msZun6ahlO9K210OP1x1VLxafk1MZ44Hilbv476zXj68f9O77cXRZf1xqfP8xdfEzXc1538s8x8vF2uRpHpf1
eLnezvOQc39f967ra/ynxEPm+Pgu5Xi79Sjxr9PQHzW/3pb443HohqGPZbze1/MU65Gmsf/TL7/I3bAd+t14/iU+LcejlngGfVKq
sRY1niAWocQu6fPjh7dYkJ53yDl+RQ8ZPxi/1et9hi7FS3Z61S7eru9SPEN8eOzqadJDxOuUVIs2OT44vijt+p4S39mP0xJPv6+x
GfNpit+KNY+HOfTjdR7S8yUeffz25b7cY9v3j96cxmm63pZ4lxJPGscmVrzUMb415/u68fH6r1JTbE08c6zi1Gsl4w8Hnza9Znx/
jT85UorN7+KH6nE5TR0/dsS+aPHjRfT5Wzxqqk+XUxyMeMJtj7fR1sbBmMf+OOLAxKlL8WNx6OKIruu+6gfLKY5rPKFeqp5i+7ru
b3/5g/je27JPQ76c5/fXJZ5jnqf4mVjUjpMYb6UD3HfxgbHIWuia4n/1/+KRylFS8hbESTyNYzxDZdH429gUvWxsWdZr6gTHs8br
6vR1cVR4ee1ELHLa9XE6DNq9+BZtUuy7njb2LJbychpP8Xjrtq1xDDYd/qrzH6txixNca7yaLmnufEDirsUXxe0exuH19Z79H55i
K1rGXkut508prmTcsqpN7zsd3RL/fIxD71+KjV31uHFO8hDniB/WZY3TXuNNY7n01ruWRvc6liv+cRrjZ+Nnavxr2JO4/lu8YHxT
HIlS//pnX8Sb39YtXip+Mg5S0cr3cbY63b5Bh/HQt8SncCurrmHYnH3XS8mwxMP0sThaYb1FnL2+yJToHu36wz513RY/37Hu2pT4
kBTPFT8WS1Z8D7QJSV+hy5x0d+Lp2bP4otM8hj2M336ahtM8//37W/xQfG+P/bhvsU0dn130sSXtW9icuP4dtza+Pza6btsW5zkO
ZHynljo2Ny5+lhnsbDh0K7Q74zToIXIXvzLoAunmh90o/IjMV3xCHJgSpqyPnVqLbELVBYpTpNee4kDnHI8cfxwvHmfSlyK+vdM3
yqwce/nNjz/rx047uG5ZhiteNt5drxxfWTlaZY/vCgvZy77qavd6r7iSvS5FHI9+0N2PBwgzkkocGB34OMxa2ti7rgtDEY9sZ3Gk
2K+kRw2bxq2UMeJ+aXd1E/R42ogjTL1smRYn3ksvWOLWvrnM71/Xl+sWBzH+9TyNcSzjnMfa9IMuTnxo7LFeFFPMB8ZVKtPUscty
JbEv8S2xknEothLHIO5jijUbdHiaxTt0z8sl9n4c9nKEpY2X2la9y/PTKbYm++LG54zyL9vufy0cC76o1LC1ccY63E34I1m5VOdp
iKeKR/3f/vEncTzjK27hI3CIg7xt3JR+WVcdgV6/mGRw9N96nRJLWOOy6B9jMfv4JNmisOrxzHHqTuH/umE5jtg8uSQdCoyVDL4O
VTjWuPpxr7gZOZxsXM+e+6VN0cdWeZztiFMUl/Eo9kFernj4ORYz7PBNN7ycxzH+On4hnkt7Ke9Z4vCNMkBajh0DF8sRvx4fGN+1
YwzjL+NH7MLkOmoOJyLPJT+nIxG7NE+jrJNihl3efCtsU2xa/3K9x1LJlVSdk/j5dY+bGGeqxmmPn0na5hLfHsc3XECsdyz+qmUK
aznHey3b9r/812/ip+JR47T04Rm3PX5AfhDnG68Se697tMl6jHKdcWl8tMITHdrEOM25xp5tXI94g15fLdONr8OGxFbpDMdzDrqn
usWxRPFe4YOSTVzC2cdyL7vO/qil0MXvdH0OvEGcojApw23RrYlNjieJ4xpf+HJfY225dFURl2+TIpCw0hkf1LMYMuyHzKmsnx6i
6JNxvolTWsMKZxxBPM55nuJ9bRVjBeJVY/HwVKnsW7wm0UUv48xGhru/b3ETj3irOIcj5tFXOx7p5XWRQ0k6hmHMwwvEYfn6y0+z
Dow+c9uO0xjhiYJMWcsiR9P75MW90NnLimriKeNs5y4+Dis0cE6GcNRxN2XdCCjjrxStjbZjeF15w7CTfGyf7XfxFAmrI1PecSZj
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
"""

if __name__ == "__main__":
    main()
