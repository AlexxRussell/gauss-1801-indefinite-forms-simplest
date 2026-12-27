"""Exact tests for the literal descent. Uses the polynomial identity at (1,0),(0,1),(1,1).
No external packages, assertions, floating point, or imported reduction code.
"""
from math import gcd,isqrt
from functools import lru_cache
from itertools import product
from collections import Counter,defaultdict
from random import Random
import json
I=(1,0,0,1)
def require(f,*msg):
    if not f:raise ArithmeticError(msg)
def det(M):a,b,c,d=M;return a*d-c*b
def times(M,N):
    a,b,c,d=M;x,y,z,w=N
    return (a*x+b*z,a*y+b*w,c*x+d*z,c*y+d*w)
def inverse(M):a,b,c,d=M;require(det(M)==1,M);return d,-b,-c,a
def form(f,M):
    a,b,c=f
    def v(x,y):return a*x*x+2*b*x*y+c*y*y
    i,j,k,l=M
    A=v(i,k);C=v(j,l);B=v(i+j,k+l)-A-C
    require(B%2==0,M)
    return (A,B//2,C)
def invariants(f):
    a,b,c=f
    return b*b-a*c,gcd(a,2*b,c)
def reduced(f):
    a,b,c=f
    D,_=invariants(f)
    return b>0 and b*b<D and (abs(a)+b)**2>D and (abs(a)-b<0 or (abs(a)-b)**2<D)
def successor(f):
    a,b,c=f
    D,_=invariants(f)
    s=isqrt(D)
    k=(s+b)//abs(c) * (1 if c>0 else -1)
    S=(0,-1,1,k);h=form(f,S)
    require(s-abs(c)<h[1]<=s and h[0]==c and invariants(h)==invariants(f),f,h)
    return h,S
@lru_cache(None)
def descend(f):
    P=I;cur=f;early=0
    if reduced(cur):return cur,P,early
    for i in range(65536):
        prev=cur
        cur,S=successor(cur)
        P=times(P,S)
        if abs(cur[2])>=abs(cur[0]):
            require(reduced(cur) and form(f,P)==cur and det(P)==1,f,cur)
            return cur,P,early
        early+=int(reduced(cur))
        require(abs(cur[2])<abs(prev[2]),f,cur)
    raise TimeoutError(('path',f,cur))
@lru_cache(None)
def period(exit):
    orbit={};P=I;cur=exit
    for _ in range(5000):
        if cur in orbit:
            require(cur==exit and len(orbit)%2==0 and form(exit,P)==exit,exit)
            sgn=1 if P[0]+P[3]>0 else -1
            return orbit,tuple(sgn*z for z in P)
        require(reduced(cur),cur)
        orbit[cur]=P
        cur,S=successor(cur)
        P=times(P,S)
    raise TimeoutError('cycle')
@lru_cache(None)
def pell(f):
    a,b,c=f
    D,m=invariants(f)
    exit,P,_=descend(f)
    U=times(times(P,period(exit)[1]),inverse(P))
    t=(U[0]+U[3])*m//2;u=U[2]*m//a
    require(t>0 and u>0 and t*t-D*u*u==m*m and tuple(m*z for z in U)==(t-b*u,-c*u,a*u,t+b*u),f,U)
    require(form(f,U)==f and det(U)==1)
    checkleast(D,m,u)
    return U
@lru_cache(None)
def checkleast(D,m,u):
    # A nonfundamental positive solution is a power at least two of the
    # fundamental one. Its u >= 2 t0 u0 / m > u0^2 since 4D/m^2 > 1.
    # Either scan all smaller u, or exclude every possible root this way.
    b=min(u-1,isqrt(u))
    if b>1000000:raise TimeoutError((D,m,u))
    for i in range(1,b+1):
        v=D*i*i+m*m
        require(isqrt(v)**2!=v,D,i)
def score(M):return sum(z*z for z in M),max(map(abs,M)),sum(map(abs,M))
freq=[Counter() for _ in range(3)]
examples={}
def evaluate(f,h):
    older,A,_=descend(f);newer,B,_=descend(h)
    M=times(times(A,period(older)[0][newer]),inverse(B))
    require(form(f,M)==h and det(M)==1,f,h)
    W={0:M}
    U=pell(f)
    for sign,L in [(1,U),(-1,inverse(U))]:
        for i in range(1,7):
            u=sign*i
            W[u]=times(L,W[u-sign])
            if i>=3:
                require(all(abs(x)>=abs(y) for x,y in zip(W[u],W[u-sign])),f,h,u)
                require(all(x>y for x,y in zip(score(W[u]),score(W[u-sign]))),f,h,u,'outer')
    scores={i:score(X) for i,X in W.items()}
    for j in range(3):
        seq=[scores[i][j] for i in range(-6,7)]
        require(all(x+z>2*y for x,y,z in zip(seq,seq[1:],seq[2:])),f,h,j)
        choice=tuple(i for i in range(-6,7) if scores[i][j]==min(seq))
        require(all(abs(i)<=2 for i in choice),choice)
        freq[j][choice]+=1
        if any(abs(i)==2 for i in choice):
            examples.setdefault((j,choice),(f,h))
    return W
def run():
    B=9;pool=defaultdict(list);early=0
    for f in product(range(-B,B+1),repeat=3):
        D,m=invariants(f)
        if not 2<=D<=96 or isqrt(D)**2==D:continue
        e,A,v=descend(f);early+=int(v>0)
        pool[min(period(e)[0])].append(f)
    require(early>0)
    for vals in pool.values():
        for f,h in product(vals,repeat=2):evaluate(f,h)
    direct=[
    ((-3,3,-2),(1,-5,22),(-3,10,-7,23),(70,7,14),(63,6,13)),
    ((-10,5,-2),(2,-7,22),(2,-5,7,-17),(83,8,15),(70,7,14)),
    ((-10,13,-9),(-5,8,3),(331,-1118,805,-2719),(367,17,31),(151,11,19)),
    ((-7,6,-4),(136,148,161),(-46,-51,-101,-112),(1023,21,61),(786,15,56)),
    ((2,11,17),(-3,9,2),None,(63,6,13),(102,10,12)),
    ((41,28,17),(-3,9,2),None,(151,11,19),(223,11,23)),
    ((2,14,23),(-3,12,2),None,(115,8,17),(171,13,15)),
    ((53,37,23),(-3,12,2),None,(279,15,25),(367,14,29))]
    for f,h,M,v,w in direct:
        W=evaluate(f,h)
        require((M is None or W[0]==M) and score(W[-1])==v and score(W[-2])==w,f,h,W[0],score(W[-1]),score(W[-2]))
        evaluate(h,f)
    for k in range(4,80):
        W=evaluate((24*k+8,18*k+2,12*k-1),(-4,6*k,3))
        diff=tuple(x-y for x,y in zip(score(W[-2]),score(W[-1])))
        require(diff==(-13*k*k+42*k,3-2*k,4-k),k,diff)
    r=Random(227)
    for _ in range(1900):
        f=r.choice(r.choice(list(pool.values())))
        scale=r.choice([1,2,3,4,37])
        f=tuple(x*scale for x in f)
        M=I
        for _ in range(r.randrange(2,15)):
            M=times(M,(0,-1,1,r.randint(-2000,2000)))
        evaluate(f,form(f,M))
    return {'box':B,'forms':sum(map(len,pool.values())),'discriminants_content':checkleast.cache_info().currsize,'classes':len(pool),'first_reduced_before_stop':early,'box_pairs':sum(len(v)**2 for v in pool.values()),'total_pairs':freq[0].total(),'norms':[{str(k):v for k,v in sorted(c.items())} for c in freq]}
if __name__=='__main__':print(json.dumps(run(),sort_keys=True))
