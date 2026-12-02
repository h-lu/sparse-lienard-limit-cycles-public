#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PYTHONDONTWRITEBYTECODE=1
export OPENBLAS_NUM_THREADS=1
python3 -B certify.py
python3 -B certify.py --bits 576 --compare certificate.json
python3 -B parameter.py
python3 -B seed_check.py
python3 -B rounded_field.py
python3 -B shoot.py
python3 -B sections.py
python3 -B audit.py
python3 -B draw.py
python3 -B draw_paper.py
