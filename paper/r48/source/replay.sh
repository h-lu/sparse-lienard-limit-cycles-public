#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
python3 -B companion/verify.py --bits 320
python3 -S -B companion/rational_depths.py
bash portrait26/replay.sh
