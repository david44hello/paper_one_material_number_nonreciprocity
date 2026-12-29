#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail

cd "$(dirname "$0")/.."

echo "==> Building NonreciprocalMaxwell and RegistrySolution"
lake build NonreciprocalMaxwell RegistrySolution

echo "==> Running axiom and source audit"
python3 scripts/audit.py

echo "==> Running lake comparator"
lake --no-cache comparator

echo "ALL CHECKS PASSED"
