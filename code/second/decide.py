"""Decide the universal one-step rule in the three entry norms. Exact integer arithmetic."""
from itertools import product
from math import isqrt
from sys import argv
from check import I,adj,det,mul,normval,data,step,period,reduced,norms,form


def cycles(D,m):
    if D<=0 or isqrt(D)**2==D or m<=0:
        raise ValueError("Requires D positive nonsquare and m positive")
    d=isqrt(D)
    unused=set()
    for a in range(m,2*d+2,m):
        for b in range(max(1,d+1-a,a-d),d+1):
            if (b*b-D)%a==0:
                c=(b*b-D)//a
                for sign in (-1,1):
                    F=sign*a,b,sign*c
                    assert reduced(F)
                    if data(F)==(D,m):
                        unused.add(F)
    for _ in range(len(unused)):
        if not unused:
            break
        cyc,_=period(min(unused))
        assert set(cyc)<=unused
        unused.difference_update(cyc)
        yield cyc
    assert not unused

zero=(0,0,0,0)


def cases(F,source):
    # (identifier, generated, constant matrix, slope in a variable r >= 0)
    N=(isqrt(data(F)[0])+F[1])//abs(F[0])
    assert N>=1
    yield 'initial', False, I, zero
    if N==1:
        yield 'k=0',True,(0,1,1,0),zero
    if source:
        yield 'inf',True,(0,1,0,0),zero
        yield 'direct',True,(0,1,1,N+1),(0,0,0,1)
        if N>=2:
            yield 'end',True,(1,N-1,0,0),zero
            yield 'two',True,(1,N-1,1,N),(0,0,1,N-1)
    else:
        yield 'minus',True,(1,-1,0,0),zero
        if N>=2:
            yield 'zero',True,(1,0,0,0),zero


def add(A,B,r):
    return tuple(a+r*b for a,b in zip(A,B))


def val(A,B,r,n):
    return normval(add(A,B,r))[n]


def wins(A,B,C,D,n,weak=False):
    # Any integer r>=0 with ||A+rB|| > ||C+rD|| (>= when weak).
    delta=0 if weak else 1
    if normval(A)[n]>=normval(C)[n]+delta:
        return 0
    if B==D==zero:
        return None
    if n==0:
        a=normval(B)[0]-normval(D)[0]
        b=2*sum(x*y-z*w for x,y,z,w in zip(A,B,C,D))
        c=normval(A)[0]-normval(C)[0]+1-delta
        if a>0 or (a==0 and b>0):
            r=2+abs(b)+abs(c)
            assert a*r*r+b*r+c>0
            return r
        if a<0 and b>0:
            v=b//(-2*a)
            for r in (v,v+1):
                if a*r*r+b*r+c>0:
                    return r
        return None
    def pieces(M,N):
        if n==1:
            return [(s*m,s*y) for m,y in zip(M,N) for s in (-1,1)]
        return [(sum(s*x for s,x in zip(signs,M)),sum(s*y for s,y in zip(signs,N)))
                for signs in product((-1,1),repeat=4)]
    right=pieces(C,D)
    for a,b in pieces(A,B):
        lo,hi=0,None
        for c,d in right:
            if b==d and a<c+delta:
                hi=-1
                break
            if b>d:
                lo=max(lo,(c+delta-a-1)//(b-d)+1)
            if b<d:
                v=(a-c-delta)//(d-b)
                hi=v if hi is None else min(hi,v)
        if hi is None or lo<=hi:
            assert val(A,B,lo,n)>=val(C,D,lo,n)+delta
            return lo
    return None


def realized(F,R):
    # Check all row sign and order choices compatible with a proper substitution.
    S=(1 if F[0]>0 else -1,0,0,1)
    for a,b in product((-1,1),repeat=2):
        for P in ((a,0,0,b),(0,a,b,0)):
            A=mul(P,mul(R,S))
            if det(A)!=1:
                continue
            G=form(F,adj(A))
            if reduced(G):
                continue
            T=I
            for _ in range(abs(G[2])+1):
                G,L=step(G)
                T=mul(T,L)
                if reduced(G):
                    if G==F and A==T:
                        return True
                    break
    return False


def actual_cases(F,source,V):
    # In the tie-only branch replace limiting rows by realizable completions.
    for name,gen,R,B in cases(F,source):
        if det(R):
            yield name,gen,R,B
            continue
        a,b=R[:2]
        if source:
            # distinguished row times inverse unit
            u,v=mul(R,adj(V))[:2]
        else:
            # column (−b,a) acted on by inverse unit
            u,v=mul(adj(V),adj(R))[1::2]
        L=2*max(abs(a),abs(b))+max(abs(u),abs(v))
        for l in range(-L,L+1):
            c,d=(1,l) if a==0 else (l,l*b+1)
            Q=a,b,c,d
            if abs(d)<=L and realized(F,Q):
                yield (name,l),True,Q,zero


def analyze(cyc,weak=False,complete=False):
    """One witness per norm, using Section 5 or the tie completion in Section 6."""
    n=len(cyc)
    def digit(G):
        return (isqrt(data(G)[0])+G[1])//abs(G[2])
    L=[(0,1,1,digit(G)) for G in cyc]
    prefixes=[I]
    for W in L:
        prefixes.append(mul(prefixes[-1],W))
    def seg(j,k):
        # May use adj rather than inverse because global sign is irrelevant.
        P=mul(adj(prefixes[j]),prefixes[-1]) if k<j else adj(prefixes[j])
        return mul(P,prefixes[k])
    def stop(j):
        for z in range(n):
            k=(j+z)%n
            if abs(cyc[k][2])>=abs(cyc[k][0]):
                return k
        raise AssertionError('exit')
    exits=[stop(j) for j in range(n)]
    out=[None]*3
    def V_at(j):
        return mul(mul(adj(prefixes[j]),prefixes[-1]),prefixes[j])
    def options(j,source):
        return list(actual_cases(cyc[j],source,V_at(j)) if complete else cases(cyc[j],source))
    sources=[options(j,True) for j in range(n)]
    targets=[options(j,False) for j in range(n)]
    for j,t in product(range(n),repeat=2):
        V=V_at(j)
        assert det(V)==1
        for a,ga,R,B in sources[j]:
            r=exits[j] if ga else j
            for h,gh,H,_ in targets[t]:
                s=exits[t] if gh else t
                C=mul(mul(seg(j,r),seg(r,s)),adj(seg(t,s)))
                W=mul(adj(V),mul(C,adj(H)))
                X=mul(adj(V),W)
                for p in range(3):
                    if out[p] is not None:
                        continue
                    u=wins(mul(R,W),mul(B,W),mul(R,X),mul(B,X),p,weak)
                    if u is not None:
                        M=add(R,B,u)
                        v,w=normval(mul(M,W))[p],normval(mul(M,X))[p]
                        assert v>w or (weak and v==w)
                        out[p]=(j,t,a,h,u,v,w)
    return out


def decide(D,m,verbose=False):
    """Return whether two steps can be forced (F, max, sum), or None if empty."""
    out=[False]*3
    seen=False
    for cyc in cycles(D,m):
        seen=True
        w=analyze(cyc)
        if verbose:
            print('cycle',cyc,'witness tests',dict(zip(norms,w)))
        for i in range(3):
            out[i]|=w[i] is not None
    return tuple(out) if seen else None


def including_ties(D,m):
    strict=decide(D,m)
    if strict is None or all(strict):
        return strict
    any_opt=list(strict)
    for cyc in cycles(D,m):
        upper=analyze(cyc,weak=True)
        if any(upper[p] is not None and not any_opt[p] for p in range(3)):
            true_cases=analyze(cyc,weak=True,complete=True)
            for p in range(3):
                any_opt[p]|=true_cases[p] is not None
    return tuple(any_opt)


if __name__=='__main__':
    if len(argv)==3:
        D,m=map(int,argv[1:])
        print('can force two steps (F,max,sum)',decide(D,m,True))
        print('can have a two-step minimizer, including ties',including_ties(D,m))
    else:
        # Success and near-miss controls, then actual cases.
        for p in range(3):
            assert wins(I,zero,I,zero,p) is None
            k=wins(I,I,I,zero,p)
            assert k is not None and val(I,I,k,p)>normval(I)[p]
            assert wins(I,zero,I,I,p) is None
        assert decide(3,2) is None
        assert decide(3,1)==(True,True,True)
        assert decide(5,2)==(True,True,True)
        for D,m in ((2,1),(3,1),(5,2),(8,1),(15,1),(79,1),(20,4),(12,2)):
            print((D,m),'can force two steps (F,max,sum)',decide(D,m,True))
