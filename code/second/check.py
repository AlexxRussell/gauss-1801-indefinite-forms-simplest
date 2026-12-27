"""Literal Gauss steps, small Pell controls and exact orbit checks. Python 3.10+."""
from math import gcd, isqrt

I = (1,0,0,1)
norms = ('F2','max','sum')


def mul(M,N):
    a,b,c,d=M
    e,f,g,h=N
    return (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)


def adj(M):
    a,b,c,d=M
    return d,-b,-c,a


def det(M):
    a,b,c,d=M
    return a*d-b*c


def opposite(M,N):
    return M==N or M==tuple(-x for x in N)


def normval(M):
    return sum(x*x for x in M), max(map(abs,M)),sum(map(abs,M))


def form(F,M):
    a,b,c=F
    p,q,r,s=M
    return a*p*p+2*b*p*r+c*r*r,a*p*q+b*(p*s+q*r)+c*r*s,a*q*q+2*b*q*s+c*s*s


def data(F):
    a,b,c=F
    return b*b-a*c,gcd(a,2*b,c)


def reduced(F):
    a,b,c=F
    D,_=data(F)
    return 0<b<=isqrt(D) and abs(a)+b>isqrt(D) and abs(a)-b<=isqrt(D)


def step(F):
    """Return the right neighbor and its signed proper substitution."""
    a,b,c=F
    D,_=data(F)
    k=(isqrt(D)+b)//abs(c)
    B=k*abs(c)-b
    M=(0,-1,1,k if c>0 else -k)
    G=c,B,(B*B-D)//c
    assert form(F,M)==G and data(F)==data(G)
    return G,M


def reduce183(F):
    if reduced(F):
        return F,I,[F]
    R=I
    seq=[F]
    for _ in range(abs(F[2])+1):
        F,W=step(F)
        seq.append(F)
        R=mul(R,W)
        if abs(F[2])>=abs(F[0]):
            assert reduced(F)
            return F,R,seq
    raise AssertionError('descent bound')


def period(F):
    """A reduced cycle and signed full turn. There are fewer than 4D states."""
    assert reduced(F)
    D,_=data(F)
    G=F
    P=I
    cycle=[]
    for _ in range(4*D+1):
        cycle.append(G)
        G,W=step(G)
        P=mul(P,W)
        assert reduced(G)
        if G==F:
            assert len(cycle)%2==0
            return cycle,P
    raise AssertionError('cycle bound')


def pell_small(F):
    D,m=data(F)
    a,b,c=F
    for u in range(1,100000):
        t=isqrt(D*u*u+m*m)
        if t*t==D*u*u+m*m:
            v=t-b*u,-c*u,a*u,t+b*u
            assert all(z%m==0 for z in v)
            U=tuple(z//m for z in v)
            assert form(F,U)==F and det(U)==1
            return (t,u),U
    raise ValueError('small Pell control cap')


def initial(F,G):
    """Source to target via the first forward occurrence of its return."""
    assert data(F)==data(G)
    f,A,ss=reduce183(F)
    g,B,tt=reduce183(G)
    cycle,_=period(f)
    for _ in range(cycle.index(g)):
        f,W=step(f)
        A=mul(A,W)
    assert f==g
    M=mul(A,adj(B))
    assert det(M)==1 and form(F,M)==G
    return M,ss,tt


def orbit(F,G,show=True):
    M,ss,tt=initial(F,G)
    tu,U=pell_small(F)
    row={0:M}
    for i in range(1,4):
        row[i]=mul(U,row[i-1])
        row[-i]=mul(adj(U),row[1-i])
    report={i:normval(row[i]) for i in range(-3,4)}
    if show:
        print(data(F),F,G,'Pell',tu,'chains',ss,tt,'M0',M,'M-2',row[-2],report)
    assert all(form(F,X)==G and det(X)==1 for X in row.values())
    for j in range(3):
        assert report[3][j]>report[2][j] and report[-3][j]>report[-2][j]
        assert all(report[i-1][j]+report[i+1][j]>2*report[i][j] for i in range(-2,3))
    return report,row


def controls():
    assert reduce183((67,97,140))[2]==[(67,97,140),(140,-97,67),(67,-37,20),(20,-3,-1),(-1,5,4)]
    a=(129,92,65)
    b=(42,-59,81)
    z,w=orbit(a,b)
    assert opposite(w[0],(-47,56,73,-87)) and opposite(w[-1],(29,-47,-37,60))
    assert z[0][0]==18243 and z[-1][0]==8019 and z[-2][0]>8019
    # Intentional near miss: omitting the reflection gives determinant -1.
    assert det((-47,-56,73,87))==-1 and form(a,(-47,-56,73,87))!=b
    # Already reduced with |c|<|a| must not advance. Identity walk.
    f=(-2,1,1)
    assert reduce183(f)==(f,I,[f]) and initial(f,f)[0]==I
    # Equality is a stopping case.
    assert reduce183((2,-1,-2))[0]==(-2,1,2)
    a=(-3,3,-2)
    b=(1,-5,22)
    z,w=orbit(a,b)
    assert (z[0],z[-1],z[-2])==((687,23,43),(70,7,14),(63,6,13))
    assert all(z[-2][i]<z[-1][i] for i in range(3))
    assert opposite(w[-2],(-1,6,-1,5))
    zz,ww=orbit(b,a,False)
    assert all(zz[i]==z[-i] for i in range(-3,4))
    z,w=orbit((-10,5,-2),(2,-7,22))
    assert (z[0],z[-1],z[-2])==((367,17,31),(83,8,15),(70,7,14))
    print('literal controls passed')


if __name__=='__main__':
    controls()
