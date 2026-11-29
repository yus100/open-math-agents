#!/usr/bin/env python3
"""Delete declarations of a concatenated proof file that nothing refers to.

usage: prune.py <file.lean> [--keep NAME ...] [--keep-modules M ...] [--dry]

A declaration (theorem, lemma, def, abbrev) is deleted when its short name occurs nowhere in
the file outside its own text; this is repeated until nothing changes. Instances are never
deleted, because class resolution uses them without naming them. The
test is by name only, so a declaration whose name is also an ordinary word or a local variable
survives; it never deletes something that is used. `OMA.solution` is always kept. --keep adds
names; --keep-modules keeps every declaration between the `/- module M -/` marker written by
concat.py and the next marker (use it for the modules the final theorem will cite while the
final theorem does not exist yet). The lines `include … in`, `omit … in`, `open … in`,
`set_option … in`, attribute lines and the doc comment directly above a deleted declaration go
with it. Compile the result: a deleted `@[simp]` lemma that was used without being named
shows up as an error there.
"""
import re, sys
from collections import Counter

DECL = re.compile(r'^(?:private |noncomputable |protected |@\[simp\] |@\[local simp\] )*(theorem|lemma|def|abbrev)\s+([^\s:({\[]+)')
STOP = re.compile(r'^(?:private |noncomputable |protected |@\[simp\] |@\[local simp\] )*(theorem|lemma|def|abbrev|instance|structure|inductive|class|variable|include|omit|open|end |end$|namespace |section|noncomputable section|/-|set_option|@\[)')
TOK = re.compile(r"[A-Za-zα-ωΑ-Ω_][A-Za-z0-9_'.₀-₉α-ωΑ-Ω!?]*")
PREFIX = re.compile(r'^(include |omit |set_option |@\[)|^open .* in\s*$')
MARK = re.compile(r'^/- module (\w+) -/\s*$')

def main():
    args = sys.argv[1:]
    dry = '--dry' in args
    if dry: args.remove('--dry')
    keep, keepmods, mode, path = {'solution'}, set(), None, None
    for a in args:
        if a == '--keep': mode = 'k'
        elif a == '--keep-modules': mode = 'm'
        elif mode == 'k': keep.add(a.split('.')[-1])
        elif mode == 'm': keepmods.add(a)
        else: path = a
    L = open(path, encoding='utf-8').read().split('\n')
    before = len('\n'.join(L).encode())
    removed = 0
    while True:
        cnt = Counter()
        for t in TOK.findall('\n'.join(L)):
            for part in set(t.split('.')): cnt[part] += 1
        kill, mod = None, None
        for i, l in enumerate(L):
            mm = MARK.match(l)
            if mm: mod = mm.group(1)
            m = DECL.match(l)
            if not m or mod in keepmods: continue
            short = m.group(2).split('.')[-1]
            if short in keep: continue
            j = i + 1
            while j < len(L) and not STOP.match(L[j]): j += 1
            own = sum(1 for t in TOK.findall('\n'.join(L[i:j])) for part in set(t.split('.')) if part == short)
            if cnt[short] - own <= 0:
                k = i
                while k > 0 and PREFIX.match(L[k - 1]): k -= 1
                if k > 0 and L[k - 1].rstrip().endswith('-/'):
                    d = k - 1
                    while d > 0 and not L[d].startswith('/-'): d -= 1
                    if L[d].startswith('/--'): k = d
                kill = (k, j); break
        if not kill: break
        del L[kill[0]:kill[1]]
        removed += 1
    after = len('\n'.join(L).encode())
    print('declarations removed %d, bytes %d -> %d (saved %d)' % (removed, before, after, before - after))
    if not dry:
        open(path, 'w', encoding='utf-8').write('\n'.join(L))

if __name__ == '__main__':
    main()
