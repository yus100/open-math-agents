#!/usr/bin/env python3
"""sec.py get <Name> > file | sec.py put <Name> < file | sec.py del <Name> | sec.py insert-after <Name> < file"""
import re,sys
p='/agent/repos/open-math-agents/work/geometry-class1/master.lean'
s=open(p).read()
parts=re.split(r'(?m)^(?=/- Tunnell\w+ -/$)',s)
names=[None]+[re.match(r'/- (\w+) -/',x).group(1) for x in parts[1:]]
cmd,name=sys.argv[1],sys.argv[2]
i=names.index(name)
if cmd=='get': sys.stdout.write(parts[i])
elif cmd=='put':
    t=sys.stdin.read()
    if not t.endswith('\n\n\n'): t=t.rstrip('\n')+'\n\n\n'
    parts[i]=t; open(p,'w').write(''.join(parts))
elif cmd=='del':
    del parts[i]; open(p,'w').write(''.join(parts))
elif cmd=='insert-after':
    t=sys.stdin.read()
    if not t.endswith('\n\n\n'): t=t.rstrip('\n')+'\n\n\n'
    parts.insert(i+1,t); open(p,'w').write(''.join(parts))
