#!/usr/bin/env bash
# b.sh <SectionName> [maxlines]: split master.lean and build the chain up to that section; print errors compactly
source ~/.elan/env
D=$(dirname "$(readlink -f "$0")")
python3 "$D/split.py" >/dev/null || exit 1
cd /agent/repos/open-math-agents/.oma/formal-conjectures
lake build "Geo1.$1" > /tmp/w/build.log 2>&1; rc=$?
if [ $rc = 0 ]; then echo "OK $1"; else echo "FAIL $1";
awk '/^error: .*Geo1\//{p=1} /^(warning|info|⚠|✔|ℹ|✖)|^Note: This linter|^\/-$/{p=0} /^error: .*Geo1\//{p=1} p' /tmp/w/build.log | cut -c1-1200 | head -${2:-80}; grep -E "^- Geo1" /tmp/w/build.log | head -3; fi
exit $rc
