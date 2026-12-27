"""Cross-check the five-completion decision against independent row enumeration."""
from pathlib import Path
from math import isqrt
from random import Random
import sys,json,hashlib
import rays
from verify import require,score
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root/'second'))
import decide as other
def limit(D,m):
    # Restrict the alternative checker's old height-dependent loop.
    for c in other.cycles(D,m):
        u,v=1,0
        for a,b,z in c:
            u,v=u*((isqrt(D)+b)//abs(z))+v,u
        if u>5000:return False
    return True
def check(D,m):
    x=rays.decide(D,m)
    if not limit(D,m):
        if x['classification']=='empty':raise ArithmeticError(x)
        require(tuple(t=='2' for t in x['classification'])==other.decide(D,m),x)
        return x['classification'],'strict only'
    f=other.decide(D,m);g=other.including_ties(D,m)
    truth=''.join('2' if t else 'T' if w else '1' for t,w in zip(f,g)) if f else 'empty'
    require(x['classification']==truth,D,m,x,truth)
    return truth,'strict and tie'
def main():
    rng=Random(417301)
    for _ in range(2000):
        M=[tuple(rng.randint(-24,24) for i in range(4)) for k in range(4)]
        a,b,u,v=M
        T=rays.feasible(*M)
        comparisons=[[x-y for x,y in zip(score(other.add(a,u,t)),score(other.add(b,v,t)))] for t in T]
        for i in range(3):
            for weak in (True,False):
                want=other.wins(a,u,b,v,i,weak)
                require(any(q[i]>=int(not weak) for q in comparisons)==(want is not None),i,M,T,want,weak)
    values=[]
    for delta in range(5,401):
        if delta%4 not in (0,1) or isqrt(delta)**2==delta:continue
        d,m=(delta,2) if delta%4 else (delta//4,1)
        t,k=check(d,m)
        require(t!='empty' and rays.decide(4*d,2*m)['classification']==t,d,m,t)
        values.append((delta,t,k))
    for d,m in [(2,2),(5,3),(150,1),(79,1),(87,1),(96,4),(37,2),(101,1)]:
        check(d,m)
    print(json.dumps(dict(sources={p:hashlib.sha256((root/p).read_bytes()).hexdigest() for p in ('rays.py','verify.py','compare.py','second/decide.py','second/check.py')},
                    comparisons=12000,order='Frobenius, maximum, sum',legend={'1':'one always enough, no tie at two','T':'one enough, but can tie at two','2':'two necessary for some pair'},columns=['4D/m^2','decision','alternate check'],rows=values),indent=2))
if __name__=='__main__':main()
