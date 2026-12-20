"""Exact finite identities for the additional JSP960 arguments."""
from pathlib import Path
import runpy
from itertools import combinations, permutations
from collections import deque
base=Path(__file__).resolve().parent
enum=runpy.run_path(str(base/'check.py'))['enumerate_terminal']

def check(V,E,g):
    n=len(V)
    N=[set() for _ in V]
    for i,(u,v) in enumerate(E):
        if (g>>i)&1:
            N[u].add(v)
            N[v].add(u)
    W=[[0]*n for _ in V]
    for i in V:
        for a in N[i]:
            for b in N[a]:
                for j in N[b]:
                    W[i][j]+=1
    # Use a separate closed-walk enumeration via repeated adjacency action.
    trace=0
    for i in V:
        row=[int(j==i) for j in V]
        for _ in range(6):
            row=[sum(row[a] for a in N[j]) for j in V]
        trace+=row[i]
        dist={i:0}
        queue=deque([i])
        while queue:
            u=queue.popleft()
            for v in N[u]-dist.keys():
                dist[v]=dist[u]+1
                queue.append(v)
        for j in V:
            if i!=j and j not in N[i] and W[i][j]:
                assert dist[j]==(2 if N[i]&N[j] else 3)
    assert trace==sum(w*w for row in W for w in row)
    # Test with the empirical centre to avoid irrational arithmetic.
    total=sum(map(sum,W))
    err=sum((n*n*w-total)**2 for row in W for w in row)
    assert err==n**4*trace-n*n*total**2
    assert sum(row.count(0) for row in W)*total**2<=err
    paths=extra=induced=0
    for i,a,b,j in permutations(V,4):
        if a in N[i] and b in N[a] and j in N[b]:
            paths+=1
            chords=(b in N[i])+(j in N[a])+(j in N[i])
            extra+=chords
            induced+=int(not chords)
    assert paths<=total and 0<=paths-induced<=extra

if __name__=='__main__':
    for n in range(3,8):
        V,E,out,reachable=enum(n)
        for g in out:
            check(V,E,g)
        print(n,reachable,len(out),'passed')
