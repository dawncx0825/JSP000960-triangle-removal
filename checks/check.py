"""Finite consistency checks for the JSP-000960 draft, standard library only.
The first-moment and limiting distribution statements require the proof.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import prod

def check_exponents():
    for b in [1,2,3,6,68,70,71,128,4096,10**9]:
        B=50+b
        L=2*B
        eps=Q(1,20*L)
        r=4/eps
        assert r.denominator==1 and r%2==0
        assert Q(1,2)+eps-r*eps<0  # link trace
        assert -Q(1,2)+(2*L+1)*eps<0 and L>B
        assert 15-B < -Q(b,2)    # collision relative to q^b
        assert (b+3)*eps<Q(1,2)  # b = 4t, second-moment errors
        assert 5*eps<Q(1,2)      # closed six-walk remainder

def enumerate_terminal(n):
    V=range(n)
    E=list(combinations(V,2))
    edge={e:1<<i for i,e in enumerate(E)}
    tris=[sum(edge[e] for e in combinations(t,2)) for t in combinations(V,3)]
    active={(1<<len(E))-1:Q(1)}
    terminal={}
    total=0
    while active:
        new=defaultdict(Q)
        total+=len(active)
        for g,p in active.items():
            moves=[t for t in tris if t&g==t]
            if not moves:
                terminal[g]=p
                continue
            w=p/len(moves)
            for t in moves:
                new[g^t]+=w
        active=new
    assert sum(terminal.values())==1
    return V,E,terminal,total

def check_graph(V,E,g):
    n=len(V)
    N=[set() for _ in V]
    for i,(x,y) in enumerate(E):
        if g>>i&1:
            N[x].add(y)
            N[y].add(x)
    d=[len(v) for v in N]
    assert all((j-n+1)%2==0 for j in d)
    assert (len(E)-g.bit_count())%3==0
    assert all(not (N[x]&N[y]) for x in V for y in N[x])
    walks=[[len(a&b) for a in N] for b in N]
    tr4=sum(k*k for row in walks for k in row)
    tr6=sum(sum(walks[i][x] for x in N[j])**2 for i in V for j in V)
    # Labelled simple C6 counts by depth-first walk enumeration.
    def paths(start,last,used):
        if len(used)==6:
            return int(start in N[last])
        return sum(paths(start,x,used|{x}) for x in N[last]-used)
    inj6=sum(paths(i,i,{i}) for i in V)
    assert 0<=tr6-inj6<=6*max(d)*tr4
    # Three pairs of anchors. Repeated-leaf correction, tested with each
    # choice of 1, 2 or 3 pairs and with the same pair used twice.
    for x,y,z in combinations(V,3):
        roots={x,y,z}
        leaves=[N[x]&N[y],N[x]&N[z],N[y]&N[z]]
        exceptional=any(N[u]&roots for u in roots) or bool(N[x]&N[y]&N[z])
        for blocks in [leaves[:1],leaves[:2],leaves,[leaves[0],leaves[0]]]:
            repeated=len(blocks)==2 and blocks[0] is blocks[1]
            full=prod(map(len,blocks))
            if repeated:
                full-=len(blocks[0])
            inj=sum(not (roots&set(t)) and len(set(t))==len(t) for t in product(*blocks))
            assert 0<=inj<=full
            assert exceptional or inj==full
    return tr6,inj6

def run():
    check_exponents()
    print('n  reachable  terminal  E[F]  E[tr A^6]  E[inj(C6)]')
    for n in range(3,8):
        V,E,out,total=enumerate_terminal(n)
        means=[Q(0)]*3
        for g,p in out.items():
            for i,val in enumerate((g.bit_count(),*check_graph(V,E,g))):
                means[i]+=p*val
        print(n,total,len(out),*means)
    print('Exact rational checks passed. No asymptotic claim is certified by this program.')

if __name__=='__main__':
    run()
