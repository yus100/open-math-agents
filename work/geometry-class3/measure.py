#!/usr/bin/env python3
"""Run a command, print wall time, CPU time and the peak resident memory of its largest process.

usage: measure.py <log-file> <command> [args...]
The command's output goes to the log file. Peak memory is ru_maxrss of the waited-for
descendants (the Lean process when the command is `lake env lean <file>`).
"""
import resource, subprocess, sys, time

log, cmd = sys.argv[1], sys.argv[2:]
t = time.time()
with open(log, 'w') as f:
    rc = subprocess.call(cmd, stdout=f, stderr=subprocess.STDOUT)
r = resource.getrusage(resource.RUSAGE_CHILDREN)
print('exit %d  wall %.1f s  user %.1f s  sys %.1f s  peak RSS %.2f GB' %
      (rc, time.time() - t, r.ru_utime, r.ru_stime, r.ru_maxrss / 1024 / 1024))
