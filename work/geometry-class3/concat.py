#!/usr/bin/env python3
"""Concatenate the class-3 geometry modules into one proof file.

usage: concat.py <module-dir> <output.lean> [--final <term>] [--target <hypothesis>]

Reads every <module-dir>/*.lean, orders the modules by their `import OMADev.Geo3.X` lines
(a module comes after everything it imports; ties in name order), drops all import lines and
writes them after the single import of the reduction. With --final the file ends with
`theorem OMA.solution : <namespace>.<hypothesis> := <term>` (default hypothesis H2); without it
no final theorem is written, which is the form used to time the chain before the assembly exists.
Prints the order, the size of each module and the total against the cap of 512 KiB.
"""
import re, sys, pathlib

RED = 'OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H2_R1_H2_R1'
NS = 'OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H2_R1_H2_R1'
CAP = 512 * 1024

def main():
    args = sys.argv[1:]
    final = target = None
    if '--final' in args:
        i = args.index('--final'); final = args[i + 1]; del args[i:i + 2]
    if '--target' in args:
        i = args.index('--target'); target = args[i + 1]; del args[i:i + 2]
    moddir, out = pathlib.Path(args[0]), pathlib.Path(args[1])
    text, deps = {}, {}
    for f in sorted(moddir.glob('*.lean')):
        s = f.read_text(encoding='utf-8')
        deps[f.stem] = [m.group(1) for m in re.finditer(r'^import OMADev\.Geo3\.(\w+)\s*$', s, re.M)]
        other = [l for l in s.split('\n') if l.startswith('import ') and not re.match(r'^import (Mathlib|OMADev\.Geo3\.\w+)\s*$', l)]
        if other:
            sys.exit('%s: unexpected import %s' % (f.name, other))
        text[f.stem] = '\n'.join(l for l in s.split('\n') if not l.startswith('import ')).strip('\n') + '\n'
    order, done = [], set()
    def visit(m, stack=()):
        if m in done:
            return
        if m in stack:
            sys.exit('import cycle through ' + m)
        for d in deps[m]:
            if d not in text:
                sys.exit('%s imports %s, which is not in %s' % (m, d, moddir))
            visit(d, stack + (m,))
        done.add(m); order.append(m)
    for m in sorted(text):
        visit(m)
    parts = ['import %s\n' % RED]
    for m in order:
        parts.append('/- module %s -/\n%s' % (m, text[m]))
    if final:
        parts.append('theorem OMA.solution : %s.%s := %s\n' % (NS, target or 'H2', final))
    body = '\n'.join(parts)
    out.write_text(body, encoding='utf-8')
    for m in order:
        print('%-4s %7d' % (m, len(text[m].encode())))
    n = len(body.encode())
    print('total %d bytes, cap %d, room %d' % (n, CAP, CAP - n))

if __name__ == '__main__':
    main()
