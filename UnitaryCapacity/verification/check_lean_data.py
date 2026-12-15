"""Cross-check Lean literals and dyadic leaves against the independent verifier.
This comparison does not certify any Lean theorem or invoke a theorem prover.
"""
from pathlib import Path
from itertools import product
from collections import Counter
import re,sys
root=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root/"certificate"))
import replay as r

src=root/"lean"/"UnitaryCapacity"
text=(src/"PauliData.lean").read_text("utf8")
H,k,digest=r.read(root/"certificate"/"pauli_path.txt")
def literals(name):
    section=re.search(r"^def "+name+r" : .*? :=\s*(!\[.*?\])\n",text,re.M|re.S)
    r.require(section,"missing definition",name)
    value=section[1]
    r.require(re.fullmatch(r"[\s!,\[\]0-9]+",value),"unexpected literal syntax",name)
    return [int(z) for z in re.findall(r"\d+",value)]
keys=list(dict.fromkeys(r.key(*q) for q in product(r.D,r.I,r.I)))
r.require(literals("keys")==[int(''.join(str(int(x)) for x in key)) for key in keys],"keys")
r.require(literals("axis")==list(r.A),"axes")
r.require(literals("bits")==[i.bit_count() for i in r.D],"mask weights")
r.require(literals("beta")==[x*4000 for x in r.v],"endpoints")
r.require(literals("kNum")==[x*10**6 for x in k],"bias constants")
idx=literals("orbit")
data=literals("data")
amp=literals("amp")
r.require(len(idx)==128 and len(data)==88 and len(amp)==4,"shape")
for h,(d,i,j) in enumerate(product(r.D,r.I,r.I)):
    r.require(idx[h]==keys.index(r.key(d,i,j)),"orbit index",d,i,j)
    for l in r.I:
        r.require(data[22*l+idx[h]]==10**8*H[l][d,i,j],"node entry",l,d,i,j)
    r.require(amp[i]*amp[j]==10**10*H[4][d,i,j],"terminal entry",d,i,j)
print("Verified all 640 node entries, eight masks, axes, orbit keys, endpoints and bias constants.")
class Collect:
    def __init__(self):
        self.count=Counter()
        self.leaves=[]
    def record(self,kind,info,*_):
        l,y,w,path,j=info
        if j!=8: return
        step=4000*(r.v[l+1]-r.v[l])/2**len(path)
        start=4000*r.v[l]+step*int(path or '0',2)
        self.leaves.append((l,y,w,start,start+step))
p=Collect()
checked=[]
for l in r.I:
    power,scale=r.power(H,l)
    for y,w in product(r.D,repeat=2):
        r.certify(p,r.polynomial(power,y,w),scale,l,y,w)
    lean=(src/f"Leaves{l}.lean").read_text("utf8")
    rows=re.findall(r"valid \(poly (\d+) (\d+)\) (\d+) (\d+) = true := by decide \+kernel",lean)
    for fields in rows:
        row=tuple(map(int,fields))
        r.require(row[0]==l,"leaf interval index",row)
        checked.append(row)
lifted=[(l,y,y^u,a,b) for (l,u,a,b) in checked for y in r.D]
r.require(Counter(lifted)==Counter(p.leaves),"different accepted partitions")
print(len(checked),"representative leaves cover",len(p.leaves),"accepted leaves, with multiplicities.")
print("Input SHA-256",digest)
