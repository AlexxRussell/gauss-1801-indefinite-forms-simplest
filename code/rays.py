"""Exact decision for the three norms using signed Gauss neighbors.
The period acts on columns. Scores compare -1 to -2 in that order.
Run with D m, or run with no argument for built-in checks.
"""
import sys,json
from itertools import product
from math import isqrt, gcd
from verify import I,det,times,inverse,successor,reduced,invariants,period,require,score
from fractions import Fraction as F

def cycles(D,m):
    q=isqrt(D)
    if q*q==D or m<1:raise ValueError('require D positive nonsquare and m positive')
    unused=set()
    for b in range(1,q+1):
        t=D-b*b
        for x in range(1,isqrt(t)+1):
            if t%x: continue
            for a in (x,t//x,-x,-t//x):
                f=a,b,-(t//a)
                if reduced(f) and invariants(f)==(D,m):unused.add(f)
    for step in range(len(unused)):
        if not unused:break
        C,U=period(min(unused))
        require(C.keys()<=unused)
        unused.difference_update(C)
        yield C,U
    require(not unused)

def cross(a,b):return a[0]*b[1]-a[1]*b[0]
def apply(A,v):
    x,y=v
    return (A[0]*x+A[1]*y,A[2]*x+A[3]*y)
def add(v,w,t=1):return v[0]+t*w[0],v[1]+t*w[1]
e=(1,0);z=(0,-1)
def occurs(pair,d):
    a,b=pair
    if abs(cross(a,b))!=1:return False
    def slope(t):return F(-t[0],t[1]) if t[1] else None
    s1,s2=slope(a),slope(b)
    if all(s is None or s<=-1 for s in (s1,s2)):return True
    if d>=2 and all(s is not None and 0<=s<=d-1 for s in (s1,s2)):return True
    if None in (s1,s2):
        s=s1 if s2 is None else s2
        return s.denominator==1 and s!=d
    if d>=2 and d-1 in (s1,s2):
        t=max(s1,s2)-(d-1)
        return t>0 and t.numerator==1
    return False

def completions(v,V,d):
    b=(0,1) if v[1]==0 else e
    require(cross(v,b)==1)
    w=apply(V,v)
    shift=F(-cross(b,w),cross(v,w))
    left=shift.__ceil__()-2
    right=shift.__floor__()+2
    require(right-left<5)
    for i in range(left,right+1):
        partner=add(b,v,i)
        if occurs((v,partner),d):
            yield (v,partner)

def table(C,U,source,ties):
    n=len(C);forms=list(C)
    # Absolute exit index from each first hit, traversing at most one period.
    exit_at=[None]*n
    cur=None
    for j in reversed(range(2*n)):
        a,b,c=forms[j%n]
        if abs(a)<=abs(c):cur=j
        if j<n:
            require(cur is not None and j<=cur<j+n)
            exit_at[j]=cur
    for j,(f,P) in enumerate(C.items()):
        a,b,c=f
        d=(isqrt(invariants(f)[0])+b)//abs(a)
        frame=times(P,(1,0,0,1 if a>0 else -1))
        V=times(inverse(P),times(U,P))
        S=(1,0,0,1 if a>0 else -1)
        V=times(S,times(V,S))
        yield j,j,'initial',tuple(apply(frame,v) for v in (e,z)),None
        def choices():
            if d==1:yield 'zero',(e,z),None
            if source:
                yield 'direct',(e,(d+1,-1)),e
                if d>=2:
                    w=(d-1,-1)
                    yield 'tail',(w,add(w,e)),w
            singles=([e]+([(d-1,-1)] if d>=2 else []) if source else [(-1,-1)]+([z] if d>=2 else []))
            for v in singles:
                if ties:
                    for p in completions(v,V if source else inverse(V),d):
                        yield 'completion',p,None
                else:yield 'limit',(v,),None
        for label,vs,h in choices():
            yield j,exit_at[j],label,tuple(apply(frame,v) for v in vs),apply(frame,h) if h else None

def lines(v,w):
    return [cross(x,y) for x in v for y in w]
def coefficient(u,h,r):
    if h is None:return [0]*(len(u)*len(r))
    return [0]*len(r)+lines((h,),r)
def feasible(v,w,l,h):
    # v + t*l is the score array at -1; w + t*h at -2.
    # Each piece is affine between successive sign/crossing points.
    candidates={0}
    for a,b in ((v,l),(w,h)):
        for i in range(len(a)):
            if b[i]:
                k=-a[i]//b[i]
                if k>=0:candidates.update((k,k+1))
            for j in range(i):
                for sign in (1,-1):
                    d=b[i]-sign*b[j]
                    if d:
                        k=(sign*a[j]-a[i])//d
                        if k>=0:candidates.update((k,k+1))
    A=sum(i*i-j*j for i,j in zip(l,h))
    B=2*sum(i*j-k*m for i,j,k,m in zip(v,l,w,h))
    C=sum(i*i-j*j for i,j in zip(v,w))
    if A:
        k=-B//(2*A)
        if k>=0:candidates.update((k,k+1))
    # Include a point beyond all possible positive roots of any score difference.
    cutoff=2+sum(map(abs,v+w))+abs(B)+abs(C)
    candidates.add(max(max(candidates)+1, cutoff))
    return candidates

def analyze(C,U,weak):
    src=list(table(C,U,True,weak)); dst=list(table(C,U,False,weak))
    out=[None]*3
    inv=inverse(U)
    for (i,r,A,X,H),(j,s,B,Y,_) in product(src,dst):
        k=(r-s+len(C)-1)//len(C)
        require(-1<=k<=2 and r<=s+k*len(C)<r+len(C))
        for _ in range(abs(k-1)):Y=tuple(apply(U if k>1 else inv,y) for y in Y)
        Z=tuple(apply(inv,y) for y in Y)
        v,w=lines(X,Y),lines(X,Z)
        if H:
            l,h=coefficient(X,H,Y),coefficient(X,H,Z)
            ts=sorted(feasible(v,w,l,h))
        else:ts=(0,)
        for t in ts:
            a=score(v if not t else [x+t*y for x,y in zip(v,l)])
            b=score(w if not t else [x+t*y for x,y in zip(w,h)])
            for q in range(3):
                if out[q] is None and (a[q]>b[q] or (weak and a[q]==b[q])):
                    out[q]=dict(head=next(iter(C)),source=(i,A),target=(j,B),parameter=t,inner=a,outer=b)
        if all(out):break
    return out

def decide(D,m):
    ans=[None]*3
    extra=[None]*3
    ns=[]
    for C,U in cycles(D,m):
        ns.append(len(C))
        sol=analyze(C,U,False)
        ans=[x or y for x,y in zip(ans,sol)]
        if not all(x or z for x,z in zip(ans,extra)):
            sol=analyze(C,U,True)
            extra=[x or y for x,y in zip(extra,sol)]
    conv=''.join('2' if x else 'T' if y else '1' for x,y in zip(ans,extra)) if ns else 'empty'
    return dict(D=D,m=m,classification=conv,periods=ns,strict=ans,tie_only=[None if x else y for x,y in zip(ans,extra)])

if __name__=='__main__':
    if len(sys.argv)==3: print(json.dumps(decide(*map(int,sys.argv[1:])),indent=2))
    else:
        for D,m,expected in [(2,1,'111'),(3,1,'222'),(5,2,'222'),(8,2,'111'),(8,1,'222'),(87,1,'1T2'),(150,1,'122'),(79,1,'222')]:
            data=decide(D,m)
            print(D,m,data['classification'])
            require(data['classification']==expected,data)
