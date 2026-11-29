#!/usr/bin/env bash
# build.sh <Name> [imports...] : copies src/<Name>.lean to Dy/<Name>.lean with imports and builds it
set -uo pipefail
ROOT=/agent/repos/open-math-agents; FC=$ROOT/.oma/formal-conjectures; source ~/.elan/env
n=$1; shift
{ echo "import Mathlib"; for i in "$@"; do echo "import Dy.$i"; done; echo; cat $ROOT/.oma/work/dy/src/$n.lean; } > /tmp/dy_$n.lean
cmp -s /tmp/dy_$n.lean $FC/Dy/$n.lean || cp /tmp/dy_$n.lean $FC/Dy/$n.lean
cd $FC && lake build Dy.$n 2>&1 | grep -E "^error|Built|✔.*Dy\.$n" -A12 | grep -vE "^trace|linter" | head -${LINES_MAX:-80}
