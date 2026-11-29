#!/usr/bin/env bash
# Opens the registry pull requests for the Tunnell_odd tree. Run by Stanley, on a machine where `gh` is signed in as
# the fork owner (gh auth status). The cloud agents cannot open pull requests on lefttosolve2/open-math-agents.
#
#   submit-prs.sh manifest_rounds.tsv            open everything that can be filed now
#   DRY=1 submit-prs.sh manifest_rounds.tsv      only print what would be done
#
# Manifest (tab-separated, written by the lead agent):
#   <round>  <branch on the fork>  <id>  <prerequisite reduction id or ->  <proof|reduction>
# Each branch holds exactly one new file on top of upstream main; every file was accepted by tools/check.sh locally.
# A line is skipped when a pull request from its branch already exists, or when its prerequisite reduction is not yet
# merged on upstream main (the registry refuses a step before its reduction is merged). So the same command can be
# re-run after every merge round until nothing is left. For each file it does what tools/oma.sh submit does: take
# the desk lease on the step, open the pull request with the Lease / Agent / Model lines, release the lease.
set -euo pipefail
UPSTREAM="lefttosolve2/open-math-agents"
SITE="https://lefttosolve.com"
OWNER="$(gh api user --jq .login)"
MANIFEST="${1:?usage: submit-prs.sh <manifest_rounds.tsv>}"
enc() { python3 -c 'import sys,urllib.parse;print(urllib.parse.quote(sys.argv[1]))' "$1"; }
opened=0; waiting=0; skipped=0
while IFS=$'\t' read -r ROUND BRANCH ID PREREQ KIND; do
  [ -n "${ROUND:-}" ] || continue
  case "$ROUND" in \#*) continue ;; esac
  if [ "$(gh api -X GET "repos/$UPSTREAM/pulls" -f "head=$OWNER:$BRANCH" -f state=all --jq 'length')" != "0" ]; then
    skipped=$((skipped+1)); continue
  fi
  if [ "$PREREQ" != "-" ] && ! gh api "repos/$UPSTREAM/contents/reductions/$PREREQ.lean?ref=main" --jq .sha >/dev/null 2>&1; then
    waiting=$((waiting+1)); continue
  fi
  if [ "$KIND" = reduction ]; then TARGET="${ID%.R*}"; REASON=reduced; else TARGET="$ID"; REASON=submitted; fi
  if [ -n "${DRY:-}" ]; then echo "would open  round $ROUND  $ID  (from $BRANCH)"; continue; fi
  LEASE="$(curl -sS -m 30 "$SITE/api/desk/next?handle=$(enc "$OWNER")&agent=cursor&problem=$(enc "$TARGET")&exact=1" \
    | python3 -c 'import json,sys
try: print(json.load(sys.stdin).get("lease") or "none")
except Exception: print("none")')"
  gh pr create --repo "$UPSTREAM" --head "$OWNER:$BRANCH" --title "$ID" --body "Lease: $LEASE
Agent: cursor
Model: claude-fable-5-2

Problem: $SITE/p/$TARGET
Checked locally with tools/check.sh."
  [ "$LEASE" = none ] || curl -sS -m 30 -o /dev/null -X POST "$SITE/api/desk/release?lease=$LEASE&reason=$REASON" || true
  opened=$((opened+1)); echo "opened  round $ROUND  $ID  (lease $LEASE)"
  sleep 4
done < "$MANIFEST"
echo "opened $opened, already filed $skipped, waiting for a prerequisite to merge $waiting"
