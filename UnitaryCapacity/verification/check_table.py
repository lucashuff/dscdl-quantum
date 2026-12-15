"""Confirm every copy of a path parameter in the manuscript table."""
from pathlib import Path
import sys, re
from itertools import product
ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/'certificate'))
import replay as r

keys=list(dict.fromkeys(r.key(*q) for q in product(r.D,r.I,r.I)))
keys=[''.join(str(int(x)) for x in k) for k in keys]
s=(ROOT/'manuscript'/'certificate.tex').read_text(encoding='utf8')
rows=[line.rstrip('\\').split(' & ') for line in s.splitlines()
      if re.match(r'^(\d{4}|\$k\$) & \d+',line)]
r.require(len(rows)==23 and all(len(row)==5 for row in rows),'table size')
r.require([row[0] for row in rows]==['$k$']+keys,'key order')
data=(ROOT/'certificate'/'pauli_path.txt').read_text(encoding='ascii')
for i,row in enumerate(data.splitlines()):
    values=list(map(int,row.split()))
    expected=[values[0],10**8,43005000]+values[1:]
    r.require([int(x[i+1]) for x in rows]==expected,'column',i)
print("All 22 orbit keys, four k values and 88 matrix parameters match.")
