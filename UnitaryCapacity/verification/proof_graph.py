"""Recompute the two dependency checks from a fresh proof export.

Usage from the package root
    python -I -B verification/proof_graph.py path/to/export.jsonl

This optional reader only uses the Python standard library. It visits
type and proof expressions, checks the set of permitted axioms, and
compares with proof-edges.tsv and axioms.txt. It assumes a valid
Lean 4.35 export and does not check typing, reduction or well-formedness.
Use the stock checker and an independent kernel for those tasks.
"""
from pathlib import Path
from array import array
from collections import Counter
from hashlib import sha256
import sys,csv,json
data = Path(__file__).resolve().parent
if len(sys.argv) != 2:
    raise SystemExit("Pass the path to a fresh Lean 4.35 exported JSON lines file")
stream = Path(sys.argv[1])
inventory = {r['name']: r['kind'] for r in csv.DictReader(
    (data/'declarations.tsv').read_text(encoding='utf8').splitlines(), delimiter='\t')}
subset = set((data/'proof-roots.txt').read_text(encoding='utf8').split())
if not subset or not subset <= inventory.keys():
    raise ValueError(('unknown names', subset-inventory.keys()))
expected = {x[0]: set(x[1].split(', ')) - {'(none)'} for x in csv.reader(
    (data/'axioms.txt').read_text(encoding='utf8').splitlines()[1:], delimiter='\t')}
if set(expected)!=set(inventory):raise ValueError('axiom inventory')
names=['']
kinds=Counter()
E1,E2,E3,seen=array('i'),array('i'),array('i'),array('i')
entries={}
refs={}
public={}
axioms={}
unsupported={}
levels=1
def expr(j):
    i=j['ie']
    if i!=len(E1):raise ValueError(i)
    a=b=c=-1
    if 'app' in j:
        x=j['app'];a=x['fn'];b=x['arg']
    elif 'const' in j:a=-2-j['const']['name']
    elif 'lam' in j:
        x=j['lam'];a=x['type'];b=x['body']
    elif 'forallE' in j:
        x=j['forallE'];a=x['type'];b=x['body']
    elif 'letE' in j:
        x=j['letE'];a=x['type'];b=x['value'];c=x['body']
    elif 'proj' in j:
        x=j['proj'];a=x['struct'];b=-2-x['typeName']
    elif 'mdata' in j:a=j['mdata']['expr']
    elif not ('sort' in j or 'bvar' in j or 'strVal' in j or 'natVal' in j):
        raise ValueError(j)
    E1.append(a);E2.append(b);E3.append(c);seen.append(0)
def collect(v):
    global tick
    tick+=1
    stack=[v['type']]
    if 'value' in v:stack.append(v['value'])
    # Inductive dependency includes every constructor, including structures.
    out=set(v.get('ctors',[]))
    for r in v.get('rules',[]):
        stack.append(r['rhs']);out.add(r['ctor'])
    while stack:
        i=stack.pop()
        if i<0:
            if i<-1:out.add(-2-i)
            continue
        if seen[i]==tick:continue
        seen[i]=tick
        if E1[i]!=-1:stack.append(E1[i])
        if E2[i]!=-1:stack.append(E2[i])
        if E3[i]!=-1:stack.append(E3[i])
    return out
def introduce(kind,v):
    n=v['name']
    if v.get('isUnsafe') or v.get('safety') in ('unsafe','partial'):
        raise ValueError(('unsafe or partial',names[n]))
    if kind in ('thm','def','opaque') and 'value' not in v:
        raise ValueError(('body absent',names[n],kind))
    if n in entries:raise ValueError(('duplicate',n))
    entries[n]=kind
    refs[n]=array('I',sorted(collect(v)))
    kinds[kind]+=1
    if names[n] in inventory:
        if names[n] in public:raise ValueError(('ambiguous',names[n]))
        public[names[n]]=n
        if inventory[names[n]] in ('lemma','theorem') and (kind!='thm' or 'value' not in v):
            raise ValueError(('missing proof',names[n],kind))
    if kind=='axiom':axioms[n]=names[n]
tick=0
digest=sha256()
with stream.open('rb') as f:
    for num,raw in enumerate(f,1):
        digest.update(raw)
        row=json.loads(raw)
        if num==1:
            meta=row['meta']
            if meta['format']['version']!='3.1.0' or meta['lean']['version']!='4.35.0':raise ValueError(meta)
            print(meta,flush=True)
        elif 'ie' in row:expr(row)
        elif 'in' in row:
            if row['in']!=len(names):raise ValueError(num)
            x=row.get('str',row.get('num'))
            s=str(x['str'] if 'str' in x else x['i'])
            names.append((names[x['pre']]+'.' if x['pre'] else '')+s)
        elif 'il' in row:
            if row['il']!=levels:raise ValueError(num)
            levels+=1
        elif 'inductive' in row:
            for kind,group in row['inductive'].items():
                for v in group:introduce(kind,v)
        else:
            if len(row)!=1:raise ValueError(num)
            kind,v=next(iter(row.items()))
            if kind not in ('def','thm','quot','axiom','opaque'):raise ValueError(row)
            introduce(kind,v)
        if num%3000000==0:print(num,'rows read',flush=True)
h=digest.hexdigest()
print('digest',h,'bytes',stream.stat().st_size,'lines',num,'expressions',len(E1),'levels',levels,'names',len(names)-1)
print('declarations',len(entries),kinds,'axioms',sorted(axioms.values()))
print('public',len(public),'requested',len(subset),'missing from closure',len(set(inventory)-public.keys()))
if inventory.keys()!=public.keys():raise ValueError(('missing inventory names',inventory.keys()-public.keys()))
if set(axioms.values())-{'Classical.choice','Quot.sound','propext'}:raise ValueError(axioms)
for n,r in refs.items():
    for q in r:
        if q not in entries:
            unsupported.setdefault(names[q],names[n])
if unsupported:raise ValueError(('reference without declaration',len(unsupported),list(unsupported.items())[:10]))
del E1,E2,E3,seen
# Carry identifiers for axioms and audited names through all other
# nodes. A worklist handles mutually recursive groups without assuming
# a topological order inside the group.
reverse={}
for n,qs in refs.items():
    for q in qs:
        if q not in reverse:reverse[q]=array('I')
        reverse[q].append(n)
public_ids=set(public.values())
def reachable(seed,blocked):
    out={};work=list(seed)
    for q in work:out[q]={q}
    while work:
        q=work.pop()
        s=out[q]
        for parent in reverse.get(q,()):
            if parent in blocked:continue
            if parent not in out:out[parent]=set()
            if not s<=out[parent]:
                out[parent]|=s
                work.append(parent)
    return out
found=reachable(axioms,set())
failures=[]
for name,n in public.items():
    deps={names[x] for x in found.get(n,())}
    if expected[name]!=deps:failures.append((name,sorted(expected[name]),sorted(deps)))
if failures:raise ValueError(('axiom discrepancy',len(failures),failures[:10]))
skeleton=reachable(public_ids,public_ids)
relation=set()
for name,n in public.items():
    for q in refs[n]:
        for k in skeleton.get(q,()):
            if n!=k:relation.add((name,names[k]))
saved = (data/'proof-edges.tsv').read_text(encoding='utf8').splitlines()
edges = [tuple(s.split('\t')) for s in saved[1:]]
if saved[0] != 'declaration\tuses' or sorted(relation) != edges:
    raise ValueError('Dependency graph differs', list(set(edges)^relation)[:10])
print("All inventory axiom sets agree with axioms.txt")
print(len(relation), "edges agree with proof-edges.tsv")
print("These checks examine dependencies. Use the proof checker separately.")
