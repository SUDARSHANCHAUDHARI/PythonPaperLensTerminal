# PythonPaperLensTerminal

**Web version:** https://paperlens-three.sudarshantechlabs.com

![License: MIT](https://img.shields.io/badge/license-MIT-green) ![Python 3](https://img.shields.io/badge/python-3-blue) ![Terminal](https://img.shields.io/badge/platform-terminal-lightgrey)

> A newspaper in tiny print on a worn wooden desk, with a brass magnifying glass that drifts over it and enlarges the words under it, drawn in the terminal with 24-bit colour upper half blocks.

PythonPaperLensTerminal is the terminal version of the ThreeJS PaperLens. "The Daily Lens" lies on a desk of photographed wood planks under the light of a photographed room. A brass magnifying glass with a wooden handle hangs 1.1 units above it. It casts its shadow on the paper, focuses a bright spot inside that shadow, and magnifies the print under it with the page's own lens shader: a stretched outer zone, colour fringes at the rim and the room reflected in the glass. Click or drag to move the glass; leave it alone for 4 s and it drifts across the headline and the lead story. It is a single Python file with no dependencies.

## Overview

`paperlens.py` runs the same scene logic as the three.js page, ported line for line from its twin, [ThreeJSPaperLens](https://paperlens-three.sudarshantechlabs.com). The light set-up: `ENV_ROT`, `envLookup`, `lampInWorld`, `focusOffset` and `LAMP` (lines 112-128). The newspaper: `wrapLines`, `setColumn` and `paintPaper` (lines 179-330), with every `Math.random` call in the page's order. The lens's own render target and the canvas size: `frameLensTarget` and `canvasWidth` (lines 500-512). The window handler `resize` (lines 541-567). The controls `aimAt` and `setZoom` and the zoom buttons and wheel (lines 586-604). The HDR loader's callback (lines 519-529). `toScreen` and the whole animation-loop body (lines 608-645): the frame step, the room's crossfade, the idle drift, the glass's easing, and the screen positions the lens shader reads. The three.js r170 methods they call are ported with the same operation order: `Matrix4.makeRotationFromEuler`, `transpose`, `compose`, `invert`, `makePerspective`, `PerspectiveCamera.updateProjectionMatrix`, `Vector3.applyMatrix4`, `normalize`, `project`, `Vector2.lerp` and `MathUtils.clamp`.

`paintPaper` draws into a recording canvas. The same list of calls the page makes on its 2D canvas is then played back into a raster in Python: fills, the centre fold's gradient, the rules, the halftone dots, and the text in a 5 x 8 bitmap font. Python has no web fonts, so text is measured with an advance-width table in the file, and `checks/js-twin.mjs` gives the page's own `paintPaper` a canvas that measures with the same table.

Each terminal cell is an upper half block `▀` with its own top and bottom colour, so every cell holds two square pixels. One terminal pixel stands for 12 CSS pixels of a window at devicePixelRatio 2, so a 120-column terminal lays the paper out the way a 1440-pixel-wide browser window does: on a 4096-pixel canvas, five columns and "In Brief". The room is the page's own HDR (`textures/poly_haven_studio_1k.hdr.b64.txt`), decoded in pure Python and box-filtered to 128 x 64. One tile of the desk's colour map is baked in at 128 x 128.

## Features

- Camera: 30 degree vertical field of view, 10 units above the desk, looking straight down (lines 153-155). The page fills 92% of the view (line 341). The desk is 40 x 30 units of wood planks, one 55 cm tile every 9.2 units (line 346), 0.02 below the paper (line 361).
- Light: the photographed room, turned by `ENV_ROT` = (pi/2, 0, -pi/2) so its ceiling is above the desk (line 112). A lamp from the photo's brightest ceiling light, (-0.5093, 0.7376, 0.4433) in the photo (line 127), lands at (-0.4433, 0.5093, 0.7376) in the scene, 47.5 degrees up. A DirectionalLight 0xfff4e8 at 1.2 points along it (line 142). The paper gets 0.891 from the photo and 0.282 from the lamp, 1.173 in all, x exposure 0.85 = 0.997 (measured by `--selftest`, the same sum as the page's `checks/lens-check.mjs`).
- Tone mapping: NeutralToneMapping at exposure 0.85 (lines 95-97).
- Room crossfade: until the HDR arrives an AmbientLight of 0.891 x pi stands in for it, and both cross over 0.5 s (lines 136-137, 621-627). The brightness swing over the fade is 0.02% (`--selftest`).
- The glass: lens radius 0.16 x the shorter side of the view (line 551), held 1.1 units above the paper (line 489). Brass rim 0xb48a4a with a 0.07 tube, metalness 1, roughness 0.28, clearcoat 0.4 (lines 457-458). Brass ferrule (radius 0.1, 0.35 long), wooden grip 0x3a2214 (a capsule of radius 0.13 and 1.5 long, roughness 0.42, clearcoat 0.6), brass cap (radius 0.11), the handle turned pi/5 to the lower right (lines 461-468).
- The lens shader (lines 410-451): 2.4x in the middle, the outer zone stretched by 1 + 0.45 r^2, red and blue at zoom x (1 +/- 0.028 r^2) for the colour fringes, a domed normal, Fresnel 0.04 + 0.96 (1 - n.z)^5, the rim darkened to 0.82, a slight green, and the room reflected.
- Shadow and caustic: the glass's shadow falls 0.661, -0.760 units from it (`focusOffset` at 1.1, line 612). A radial bright spot, 0.85 alpha at its centre, sits inside the shadow (lines 367-385).
- Magnification: the page's chip, 1.4x to 4.5x in steps of 0.3, rounded to 0.1 (lines 598-603). Default 2.4x (line 405).
- Motion: the frame step is capped at 0.05 s (line 616). After 4 s with no pointer the glass drifts to (-0.12 + 0.22 sin 0.18t, 0.12 + 0.16 sin(0.13t + 1)) of the view (line 629). It eases toward its target by 1 - e^(-10 dt) a frame (line 630).
- The newspaper (lines 160-330): masthead "The Daily Lens", the dateline, the lead headline and deck, a halftone photo with its caption, the lead story in four columns and "In Brief" on a wide page, two columns on a tall one. One fibre speckle per 900 canvas pixels (fewer and larger on a canvas wider than 4096) and the centre fold.
- Status lines: zoom, whether the glass is drifting or following the pointer, how far the room has faded in, time, fps, paused.
- Follows the terminal size and rebuilds its tables on resize, down to a 40 x 16 minimum. The frame loop is capped at 30 fps.
- A snapshot mode (`--at`) that prints one plain-text frame and exits, with the size settable through `COLUMNS` and `LINES`.

## Usage

```sh
git clone https://github.com/SUDARSHANCHAUDHARI/PythonPaperLensTerminal.git
cd PythonPaperLensTerminal
python3 paperlens.py
```

The picture fills the terminal and follows it when you resize the window. Quit with `Q`, `Esc` or `Ctrl-C`; the terminal is restored on the way out. Tip: shrink the terminal font (`Cmd -`) for more detail.

## Keys

- click, or drag with the left button: move the glass there (the page's pointerdown and pointermove)
- arrow keys: move the glass 3% of the view (a keyboard stand-in for the pointer)
- `+` or `=`: more magnification, +0.3 (the page's + button)
- `-` or `_`: less magnification, -0.3 (the page's − button)
- the mouse wheel is ignored; the page's wheel steps of 0.2 are on `+` and `-` in steps of 0.3
- `Space`: pause / resume
- `Q` or `Esc`: quit

## Options

- `--zoom Z`: start at magnification Z, 1.4..4.5 (default 2.4), rounded to 0.1 as the page's `setZoom` does.
- `--still`: reduced motion, as the page does under `prefers-reduced-motion`: no drift, the glass jumps to the pointer, the room is lit at once.
- `--seed N`: seeds the newsprint's speckle with the Lehmer rand (s = s x 16807 mod 2^31 - 1) for a repeatable picture. Without it the live program uses `random.random` (the page uses `Math.random`).
- `--at T` runs the scene from 0 to T seconds in 1/30 s steps, with the glass drifting, and prints one plain-text frame: 2 status lines plus the picture as an ASCII ramp, no escape codes. Repeatable (seed 1 unless `--seed`).
  ```sh
  python3 paperlens.py --at 3
  ```
- The frame size follows the terminal. Set `COLUMNS` and `LINES` to pick a size, for example `COLUMNS=120 LINES=40 python3 paperlens.py --at 3`. The smallest size is 40 x 16.
- `--selftest`, `--selftest-control`, `--dump-twin` (JSON lines for the twin check).
- Hidden: `--bench N`, `--bake-env HDR_B64` and `--bake-wood BMP` (regenerate the embedded room and wood data).

## Requirements

- Python 3, standard library only. Nothing to install.
- A terminal with truecolor (24-bit) support, such as iTerm2, Kitty, WezTerm, Ghostty or Windows Terminal.
- The keys and mouse need a POSIX terminal (macOS or Linux). Elsewhere the scene runs without them.

## How It Works

- **Scene logic.** The page's light set-up, `paintPaper`, `frameLensTarget`, `canvasWidth`, `resize`, `aimAt`, `setZoom`, the HDR callback and the animation loop are ported line for line. `checks/js-twin.mjs` runs the page's own code next to them over 900 frames and compares every value.
- **Two passes, as the page renders.** The page draws the page layer (paper, desk, caustic, the lamp's shadow) into a render target, then everything to the screen, and the lens shader reads the first pass. Here the lens evaluates the paper under each of its pixels directly, each colour at its own point, at the magnified footprint, from a raster four texels per terminal pixel, box-filtered through a summed-area table. Like three.js r170, the page layer gets no AmbientLight (it is on layer 0 only), so until the room has faded in, the glass shows the paper darker than the paper round it (at the start, the lamp's 0.282 against 1.173), as on the page.
- **Paper and desk.** Albedo x (the room's light + the lamp's, minus the lamp inside the glass's shadow) / pi, then NeutralToneMapping and the sRGB curve. The bright spot is added after tone mapping, as the page's additive, un-tone-mapped material is. The page's soft shadow edge is narrower than a terminal pixel, so the shadow is drawn with a pixel-wide antialiased edge.
- **Glass.** The lens follows the page's fragment shader. The brass and the grip are a simplified physical material: the split-sum environment term (three.js's DFG approximation) over a blurred copy of the room, the lamp through GGX, and a clearcoat layer.
- **Approximations.** The page's web fonts are a 5 x 8 bitmap font here, with a width table close to Source Serif 4. The desk uses its colour map only, without the normal and roughness maps. Paper and desk are diffuse only. The fonts count as loaded at once (the page waits for them, at most 3 s), and the room counts as arrived before the first frame (the 0.5 s crossfade still plays).
- **Speed.** At 120 x 40 on an M4 Pro, uncapped: about 80 fps with the glass drifting at 2.4x or 4.5x, and 52 to 55 fps (two runs) while the room fades in. The live program is capped at 30 fps. At 240 x 72 it is 25 fps, and below 12 fps the glass is shaded at half width (35 fps there), going back above 22.

## Checks

```sh
python3 -B paperlens.py --selftest            # exit 0, 13 PASS lines, about 0.6 s
python3 -B paperlens.py --selftest-control    # exit 1
node checks/js-twin.mjs                       # exit 0, about 1 s
node checks/js-twin.mjs --control             # exit 1
```

`checks/js-twin.mjs` needs the twin checked out at `../../ThreeJS/ThreeJSPaperLens` and Node 18 or newer.

## Tech Stack

- **Language**: Python 3, standard library only — no `pip install`, no `requirements.txt`
- **Rendering**: 24-bit ANSI escape codes, one upper half block `▀` per cell with separate top and bottom colours
- **Input**: `termios` and `tty` for cbreak-mode keys and SGR mouse reports, both optional — without them (Windows) the scene runs without keys
- **Maths**: a perspective camera and its projection, an equirectangular room lookup, NeutralToneMapping, GGX and the split-sum environment term, a summed-area table for box filtering, ported or matched to the three.js twin
- **Build**: none

## License

MIT © 2026 Sudarshan Kishor Chaudhari (SudarshanTechLabs) — see [LICENSE](LICENSE).

---

## About

I'm Sudarshan Kishor Chaudhari, a Senior Quality Engineer, Test Automation specialist, and AI systems builder based in Bangkok, Thailand.

I have 13+ years of experience in software quality engineering, working across SaaS, fintech, gaming, web, mobile, cloud, and digital signage platforms. My background combines hands-on test automation with QA leadership, test strategy, CI/CD, release quality, production investigation, and cross-platform validation.

Alongside my professional QA career, I run [SudarshanTechLabs](https://sudarshantechlabs.com/), my independent engineering and product lab where I design, build, test, and ship software across Android, web, AI, cybersecurity, developer tooling, and cross-platform applications.

### What I work on

- ⚙️ **Quality Engineering & Test Automation** — Playwright, Selenium, Cypress, Appium, API testing, automation frameworks, end-to-end testing, CI/CD, release gates, GitHub Actions, risk-based testing, and production validation
- 🤖 **AI Systems & Automation** — AI agents, multi-agent orchestration, MCP servers, AI-assisted QA, prompt tooling, developer workflows, automation systems, and Claude Code plugins
- 📱 **Mobile & Cross-Platform Applications** — Android applications built with Kotlin and Jetpack Compose, Google Play releases, automated build and publishing pipelines, and cross-platform development spanning iOS, web, Windows, and macOS
- 🌐 **Web Applications & Platforms** — Full-stack applications using Next.js, TypeScript, Firebase, Cloudflare, REST APIs, and modern web infrastructure
- 🛠️ **Developer Tooling & CLI Engineering** — Rust, Python, TypeScript, CLI utilities, multi-repository tooling, build automation, release tooling, and engineering productivity systems
- 🛡️ **Cybersecurity & Observability** — Threat detection, log analysis, security auditing, vulnerability assessment, monitoring, and security-focused developer tools
- 📺 **Digital Signage & Device Platforms** — Content validation, playback testing, device compatibility, production investigation, monitoring, and QA across diverse hardware and operating-system environments

My work sits at the intersection of quality engineering, automation, AI, and software development. I approach products with a QA mindset from the beginning: understanding failure modes, designing for testability, automating repetitive work, and building release confidence into the engineering process.

Through SudarshanTechLabs, I also build products and tools from idea to production, covering architecture, development, testing, CI/CD, automation, monitoring, and ongoing maintenance.

🌐 [sudarshantechlabs.com](https://sudarshantechlabs.com/) · 💼 [LinkedIn](https://linkedin.com/in/sudarshan-chaudhari) · 🐙 [GitHub](https://github.com/SUDARSHANCHAUDHARI) · ✉️ [sunny.sudarshan@gmail.com](mailto:sunny.sudarshan@gmail.com)
