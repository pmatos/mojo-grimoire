#!/usr/bin/env bash
# Install the reference Mojo compiler, the nightly wheel pinned below
# (ADR-2026-11-15-1907), into a directory outside this repository. Print on
# stdout the path of a `mojo` wrapper that runs it isolated from any other
# Mojo; everything else goes to stderr. Run the reference compiler only
# through that wrapper.
# Usage: scripts/install-mojo.sh [--newest] <install-dir>
# With --newest it installs instead the newest nightly on Modular's index,
# whose wheels have no approved sha256, only for the weekly run that
# reports what a new compiler changes, on GitHub's machines (human's ruling
# of 2026-12-17, #1503). It checks each wheel against the sha256 that the
# index gives, prints them on stderr, and isolates the wrapper as for the
# pin. Never record the suite or move the pin with it.
# The pin is recorded in docs/conformance/decision-log.md; a move of the pin
# edits both, records the suite again and runs `scripts/conformance.py
# levels` (docs/decisions/conformance-pin.md#the-move). Needs curl,
# sha256sum and uv.
set -euo pipefail

readonly version="1.4.0.dev2026121305"
readonly version_line="Mojo 1.4.0.dev2026121305 (bc7fccf2)"
readonly modular_index="https://whl.modular.com/nightly/simple"
readonly pypi_index="https://pypi.org/simple"
readonly platform="manylinux_2_34_x86_64"
# Project, wheel file and sha256 of each wheel that is checked before it is
# installed: the driver, the compiler and the standard library. The human
# approved the hashes on 2026-12-14 (#1393).
readonly wheels=(
    "mojo mojo-$version-py3-none-$platform.whl c73fb0c5f6d654397290682c08673280c0c74f28484672f654f2788115eebf3b"
    "mojo-compiler mojo_compiler-$version-py3-none-$platform.whl 17c617a180f9d47718e4f6d71323e9bb4d42a8019cee67f58dbdc18b7e6782fc"
    "mojo-compiler-mojo-libs mojo_compiler_mojo_libs-$version-py3-none-any.whl 4f64092cc3d099329da9c87c78c304f3be77fd6f7969202279faca9c4082b36f"
)
readonly marker=".mojo-grimoire-reference"

newest=false
if [[ $# -eq 2 && $1 == --newest ]]; then
    newest=true
    shift
fi
if [[ $# -ne 1 ]]; then
    echo "Usage: $0 [--newest] <install-dir>" >&2
    exit 2
fi
if [[ "$(uname -s)/$(uname -m)" != "Linux/x86_64" ]]; then
    echo "The pinned wheel is for $platform; this host is $(uname -s)/$(uname -m)." >&2
    exit 1
fi
glibc=$(getconf GNU_LIBC_VERSION 2>/dev/null | awk '{print $2}')
if [[ -z "$glibc" ]] || ! printf '2.34\n%s\n' "$glibc" | sort -C -V; then
    echo "The pinned wheel is for $platform; this host has glibc ${glibc:-unknown}." >&2
    exit 1
fi
for tool in curl sha256sum uv; do
    if ! command -v "$tool" >/dev/null; then
        echo "$tool is required." >&2
        exit 1
    fi
done

root=$(realpath -m "$1")
here=$(dirname "${BASH_SOURCE[0]}")
repo_root=$(git -C "$here" rev-parse --show-toplevel)
# In a worktree, the main checkout holds the worktree; refuse both.
main_root=$(dirname "$(git -C "$here" rev-parse --path-format=absolute --git-common-dir)")
for tree in "$repo_root" "$main_root"; do
    if [[ "$root" == "$tree" || "$root" == "$tree"/* ]]; then
        echo "The install directory must be outside this repository: $root" >&2
        exit 1
    fi
done

# The virtual environment is made afresh on every run, so that it holds
# exactly the pinned wheels; refuse to clear a directory this script did not
# make.
if [[ -e "$root" && ! -e "$root/$marker" && -n "$(ls -A "$root")" ]]; then
    echo "$root is not empty and was not made by $0; give a new directory." >&2
    exit 1
fi
mkdir -p "$root/wheels" "$root/home"
echo "Written by mojo-grimoire's scripts/install-mojo.sh." >"$root/$marker"

# The version to install: the pin, or the newest nightly that the index
# lists for this platform.
target=$version
if $newest; then
    target=$(curl -fsSL "$modular_index/mojo/" |
        grep -oE "mojo-[0-9]+\.[0-9]+\.[0-9]+\.dev[0-9]+-py3-none-$platform" |
        sed -E "s/^mojo-//; s/-py3-none-$platform\$//" | sort -uV | tail -n 1)
    if [[ -z "$target" ]]; then
        echo "Modular's index lists no nightly for $platform." >&2
        exit 1
    fi
    echo "The newest nightly is $target; its wheels have no approved sha256." >&2
fi

# Download each checked wheel from the URL that Modular's index gives for it,
# and compare its sha256 with the pinned one, not with the index's.
local_wheels=()
for entry in "${wheels[@]}"; do
    read -r project file sha <<<"$entry"
    file=${file/$version/$target}
    path="$root/wheels/$file"
    if $newest; then
        listed=$(curl -fsSL "$modular_index/$project/" |
            grep -o "href=\"[^\"]*/${file}#sha256=[0-9a-f]\{64\}\"" | head -n 1)
        sha=${listed##*#sha256=}
        sha=${sha%\"}
        if [[ ! $sha =~ ^[0-9a-f]{64}$ ]]; then
            echo "Modular's index gives no sha256 for $file." >&2
            exit 1
        fi
        echo "$sha  $file (from the index, not approved)" >&2
    fi
    if [[ ! -f "$path" ]] || ! sha256sum --quiet -c <<<"$sha  $path" 2>/dev/null; then
        url=$(curl -fsSL "$modular_index/$project/" |
            grep -o "href=\"[^\"#]*/${file}[#\"]" | head -n 1 | sed 's/^href="//; s/[#"]$//')
        if [[ -z "$url" ]]; then
            echo "Modular's index has no $file." >&2
            exit 1
        fi
        if ! curl -fsSL -o "$path.part" "$url"; then
            rm -f "$path.part"
            echo "Could not download $url." >&2
            exit 1
        fi
        mv "$path.part" "$path"
    fi
    if ! sha256sum --quiet -c <<<"$sha  $path" >&2; then
        echo "$file does not have the expected sha256 $sha." >&2
        exit 1
    fi
    local_wheels+=("$path")
done

# The wheels' other dependencies are pinned by exact version in their
# metadata. Modular's index comes first, so that a project it holds is never
# taken from PyPI.
venv="$root/venv"
uv venv --quiet --clear "$venv" >&2
uv pip install --quiet --python "$venv/bin/python" \
    --index "$modular_index" --default-index "$pypi_index" \
    "${local_wheels[@]}" >&2

installed=$(uv pip list --python "$venv/bin/python" --format freeze 2>/dev/null)
while read -r dist; do
    if [[ "$dist" != *"==$target" ]]; then
        echo "The environment holds $dist, not version $target." >&2
        exit 1
    fi
done < <(grep -E '^mojo(-[a-z-]+)?==' <<<"$installed")
for entry in "${wheels[@]}"; do
    read -r project _ <<<"$entry"
    if ! grep -qx "$project==$target" <<<"$installed"; then
        echo "The environment lacks $project==$target." >&2
        exit 1
    fi
done

# The wheel's `mojo` takes its package root and import path from inherited
# MODULAR_* variables when they are set, and the driver reads the first
# modular.cfg it finds. It is a Python script, which an inherited PYTHON*
# variable, such as PYTHONPATH, can point at another install's `mojo`
# package. The wrapper removes every inherited MODULAR_* and PYTHON*
# variable and gives the driver a home whose modular.cfg is empty.
echo "# Written by mojo-grimoire's scripts/install-mojo.sh; intentionally empty." \
    >"$root/home/modular.cfg"
wrapper="$root/mojo"
{
    echo '#!/usr/bin/env bash'
    echo "# Written by mojo-grimoire's scripts/install-mojo.sh for Mojo $target."
    echo 'set -euo pipefail'
    # shellcheck disable=SC2016 # the wrapper expands it, not this script
    echo 'for var in $(compgen -e); do [[ $var != MODULAR_* && $var != PYTHON* ]] || unset "$var"; done'
    printf 'export MODULAR_HOME=%q\n' "$root/home"
    printf 'exec %q "$@"\n' "$venv/bin/mojo"
} >"$wrapper"
chmod +x "$wrapper"

reported=$("$wrapper" --version)
if $newest; then
    if [[ ! $reported =~ ^"Mojo $target ("[0-9a-f]+")"$ ]]; then
        echo "$wrapper reports $reported, not Mojo $target." >&2
        exit 1
    fi
elif [[ "$reported" != "$version_line" ]]; then
    echo "$wrapper reports $reported, not $version_line." >&2
    exit 1
fi

# Check the isolation against a hostile environment: a home whose modular.cfg
# names another install, and inherited MODULAR_* and PYTHON* variables that
# point elsewhere; the `mojo` package planted there would fail. The test program must build, run, and load every non-system
# library from the installed wheels.
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
mkdir -p "$scratch/home/.config/modular" "$scratch/elsewhere/lib" "$scratch/elsewhere/python/mojo"
printf 'raise SystemExit("the planted mojo package was imported")\n' \
    >"$scratch/elsewhere/python/mojo/__init__.py"
printf '[mojo-max]\npackage_root = %s\nimport_path = %s\n' \
    "$scratch/elsewhere" "$scratch/elsewhere/lib/mojo" \
    >"$scratch/home/.config/modular/modular.cfg"
printf 'def main():\n    var xs = [1, 2, 3]\n    print("isolated", len(xs))\n' >"$scratch/check.mojo"
(
    cd "$scratch"
    env HOME="$scratch/home" \
        PYTHONPATH="$scratch/elsewhere/python" \
        MODULAR_MOJO_MAX_DRIVER_PATH="$scratch/elsewhere/mojo" \
        MODULAR_MOJO_MAX_IMPORT_PATH="$scratch/elsewhere/lib/mojo" \
        MODULAR_MOJO_MAX_SHARED_LIBS="-Xlinker,-rpath,-Xlinker,$scratch/elsewhere/lib" \
        "$wrapper" build check.mojo -o check >&2
)
if [[ "$("$scratch/check")" != "isolated 3" ]]; then
    echo "The test program built by $wrapper printed the wrong output." >&2
    exit 1
fi
while read -r lib _ path _; do
    case "$path" in
        "$venv"/* | /usr/lib/* | /usr/lib64/* | /lib/* | /lib64/*) ;;
        *)
            echo "The test program loads $lib from $path, outside the installed wheels." >&2
            exit 1
            ;;
    esac
done < <(ldd "$scratch/check" | grep '=>')

echo "Run the reference compiler only through $wrapper" >&2
echo "$wrapper"
