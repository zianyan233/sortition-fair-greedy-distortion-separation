#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
./locked.sh bash -ec '
  lean --version
  lake build Sortition
' 2>&1 | tee build.log
python3 audit.py
