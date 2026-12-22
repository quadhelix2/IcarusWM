#!/usr/bin/env bash
set -euo pipefail

# IcarusWM build & install script
# Works on any Linux with a C compiler and X11 dev headers.
# FORK THE FUCKING CODE BITCH
CC="${CC:-cc}"
PREFIX="${PREFIX:-/usr/local}"
BINDIR="$PREFIX/bin"

echo "==> IcarusWM buildinstall.sh"
echo "    CC=$CC PREFIX=$PREFIX"

# --- check for compiler ---
if ! command -v "$CC" >/dev/null 2>&1; then
    echo "error: no C compiler found (tried '$CC'). Install gcc or clang." >&2
    exit 1
fi

# --- check for X11 headers ---
if ! echo '#include <X11/Xlib.h>' | "$CC" -E - >/dev/null 2>&1; then
    echo "error: X11 headers not found." >&2
    echo "  Debian/Ubuntu: sudo apt install libx11-dev" >&2
    echo "  Arch/EndeavourOS: sudo pacman -S libx11" >&2
    echo "  Fedora: sudo dnf install libX11-devel" >&2
    exit 1
fi

# --- find the source ---
SRC=""
for f in icaruswm.c icarus.c wm.c main.c src/*.c; do
    if [ -f "$f" ]; then
        SRC="$f"
        break
    fi
done

if [ -z "$SRC" ]; then
    echo "error: could not find a source file (tried icaruswm.c, icarus.c, wm.c, main.c, src/*.c)." >&2
    echo "  Edit SRC in this script to point at your source." >&2
    exit 1
fi

OUT="icaruswm"
echo "==> compiling $SRC -> $OUT"
"$CC" -O2 -Wall -Wextra -o "$OUT" "$SRC" -lX11

# --- install ---
if [ -w "$BINDIR" ]; then
    echo "==> installing to $BINDIR/$OUT"
    install -Dm755 "$OUT" "$BINDIR/$OUT"
else
    echo "==> installing to $BINDIR/$OUT (needs sudo)"
    sudo install -Dm755 "$OUT" "$BINDIR/$OUT"
fi

echo "==> done. run '$OUT' from your .xinitrc or startx."
