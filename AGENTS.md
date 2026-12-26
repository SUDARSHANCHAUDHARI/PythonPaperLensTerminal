# PythonPaperLensTerminal Repository Instructions

## Scope

PythonPaperLensTerminal is a single Python 3 script, `paperlens.py`, that draws a newspaper on a worn wooden desk under a brass magnifying glass. It uses 24-bit colour upper half blocks in the terminal. It uses the standard library only and has no build step. `checks/js-twin.mjs` is a Node script that compares it with its three.js twin. Do not add third-party packages (numpy included), a `requirements.txt`, a framework, a curses dependency, a backend or analytics unless the project owner explicitly asks.

## Behavior contracts

- Standard library only. `termios` and `tty` are optional: without them (non-POSIX) the scene plays without keyboard or mouse controls.
- The scene logic (the `PAGE` section, down to `END PAGE`) is a line-for-line port of the page's pure code in `ThreeJSPaperLens/index.html`: `ENV_ROT`, `envLookup`, `lampInWorld`, `focusOffset` and the light constants, `wrapLines`, `setColumn` and `paintPaper` (drawn into the recording `Canvas2D`), `frameLensTarget`, `canvasWidth`, `resize`, `aimAt`, `setZoom` and the zoom handlers, the HDR loader's callback, `toScreen` and the animation-loop body, plus the three.js r170 `Matrix4`, `Vector3`, `Vector2` and `PerspectiveCamera` methods they call. Same constants (each with its index.html line), same names in snake_case, the same order of `Math.random` calls and the same floating-point operation order. Keep the two in step, and never change the page to make the port pass.
- Do not use `sum()` on floats inside the port: since Python 3.12 it uses compensated summation and stops matching the page's plain `+=` loops.
- Numbers that the page prints into strings (font sizes, speckle alphas) go through `js_num`, which prints them as JavaScript's `Number.toString` does. Text is measured with `CHAR_EM` and `BOLD_WIDTH`; the twin check gives the page's canvas the same table, so change it only together with the check.
- Each terminal cell is an upper half block `▀`: foreground = top pixel, background = bottom pixel. One terminal pixel stands for 12 CSS pixels of a DPR 2 window. The camera is the page's: 30 degree vertical field of view, 10 units up, looking straight down. NeutralToneMapping at exposure 0.85. The room is the page's own HDR, decoded in pure Python and baked into `ENV_DATA`; one tile of the desk's colour map is baked into `WOOD_DATA`.
- The lens follows the page's fragment shader: magnification `uZoom`, the outer zone stretched by 1 + 0.45 r^2, red and blue at uZoom x (1 +/- 0.028 r^2), the domed normal, glass Fresnel, the darkened rim, the slight green and the room's reflection. It reads the page layer, which, as in three.js r170, has no AmbientLight. Keep that, even though it makes the glass darker while the room fades in: it is the page's behaviour.
- The glass casts its shadow (lens, rim and handle) along the lamp, and the bright spot sits inside it. The brass rim, ferrule and cap and the wooden grip are drawn at the glass's height over the lens and the paper.
- Pointer clicks and drags (SGR mouse) move the glass, as the page's pointerdown and pointermove. Arrow keys move it 3% of the view. `+`/`=` and `-`/`_` are the page's zoom buttons: 0.3 a step, rounded to 0.1, kept in 1.4..4.5. The mouse wheel is ignored. After 4 s without a pointer move the glass drifts, as the page does.
- Everything that depends only on the terminal size is built once in `View` (the page's `resize()`, the paper raster, the per-pixel albedo). The live loop is capped at 30 fps; at 120 × 40 it runs at about 80 fps uncapped, so keep it above 30. Below 12 fps the glass is shaded at half width, back at full width above 22.
- Two status lines sit at the top: `paper lens · The Daily Lens · zoom 2.4× · glass drifting · room light 100%`, then the time, frame rate and keys.
- `--at T` runs the scene from 0 to T seconds in 1/30 s steps and prints one plain-text frame (no escape codes, one letter per cell from ` .,:-~=+*vxo%#&W@`) with the two status lines on top, sized to the terminal (`COLUMNS` and `LINES` win), and exits 0. It never touches terminal modes.
- The live view needs at least 40 × 16; below that it shows "Make the terminal at least 40x16." instead of drawing. A resize rebuilds the size tables and keeps the scene running.
- Home, End, F-keys, Shift+arrows and escape sequences that arrive in pieces never quit: a cut-off sequence waits up to `ESC_WAIT` (0.25 s) for its end.
- On every exit (`Q`, `Esc`, Ctrl+C or an error) the terminal is restored: input mode, mouse reporting off, cursor shown, alternate screen left. Ctrl+Z only sets a flag; the program suspends between frames.
- Change the look only when the project owner asks, one part at a time.

## Verification

Byte-compile the script, run the self-checks and the twin check, and print snapshots before committing:

```sh
PYTHONPYCACHEPREFIX="$TMPDIR/pycache" python3 -m py_compile paperlens.py         # no __pycache__ in the repo
python3 -B paperlens.py --selftest                                              # exit 0, 13 PASS lines
python3 -B paperlens.py --selftest-control                                      # exit 1: the room photo turned upside down
node checks/js-twin.mjs                                                         # exit 0: setup, resize + paintPaper and 900 loop frames match the page to 1e-9
node checks/js-twin.mjs --control                                               # exit 1: the page's first frame is 1e-6 s longer
COLUMNS=120 LINES=40 python3 -B paperlens.py --at 3                             # exit 0: 2 status lines, then 38 rows of 120 characters
COLUMNS=30 LINES=10 python3 -B paperlens.py --at 1                              # exit 0: "Make the terminal at least 40x16."
COLUMNS=120 LINES=40 python3 -B paperlens.py --bench 90                         # frame rate: room fading in, drifting at 2.4x and 4.5x, half width
```

`checks/js-twin.mjs` cuts the page's code out of `../../ThreeJS/ThreeJSPaperLens/index.html` (relative to this repository) by its section markers (`/* ---------- light`, `the newspaper`, `the magnifying glass`, `sizing`, `controls`, `loop`) and stops with exit 2 if the page, a marker or the three.js r170 copy in the page's `checks/vendor/` is missing. If that code changes, port the change here and run the twin check again. Do not edit the source page from this repository.

The live view, colours, keys and mouse only show in a real terminal, so ask the owner to run `python3 paperlens.py` and confirm. Do not use screenshots or recordings unless the project owner explicitly authorizes that exact action in the current request.

## Repository safety

- Use `SUDARSHANCHAUDHARI <sunny.sudarshan@gmail.com>` for Git operations.
- Stage files explicitly; do not use `git add .`.
- Never commit `.env*`, credentials, private keys, host-local state, or generated caches.
- Visibility is not decided yet. Treat everything committed here as if it will be world-readable.
- Do not add GitHub Actions workflows.
