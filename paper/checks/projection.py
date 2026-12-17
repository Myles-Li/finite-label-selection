"""Exact check of Appendix C on four tokens. A hit is tested on the original list."""
from collections import defaultdict, deque
from fractions import Fraction as F
from itertools import permutations, product
from math import prod

def best(lists, capacities):
    """Maximum direct flow and its allocation, checked by enumerating all cuts."""
    graph = defaultdict(dict)
    def edge(a,b,c):
        graph[a][b] = c
        graph[b][a] = F(0)
    for xs, prob in lists.items():
        edge('s', xs, prob)
        for i in set(xs):
            edge(xs, i, F(2))
    for i, cap in enumerate(capacities):
        edge(i, 't', cap)
    flow = F(0)
    while True:
        prev = {'s': None}
        queue = deque(['s'])
        while queue and 't' not in prev:
            x = queue.popleft()
            for y, cap in graph[x].items():
                if cap > 0 and y not in prev:
                    prev[y] = x
                    queue.append(y)
        if 't' not in prev:
            break
        path = []
        y = 't'
        while y != 's':
            path.append((prev[y],y))
            y = prev[y]
        amount = min(graph[a][b] for a,b in path)
        for a,b in path:
            graph[a][b] -= amount
            graph[b][a] += amount
        flow += amount
    cuts = []
    for mask in product((0,1), repeat=len(capacities)):
        forced = sum(v for xs,v in lists.items() if all(mask[i] for i in xs))
        cuts.append(forced - sum(v*s for v,s in zip(capacities,mask)))
    assert flow == 1 - max(cuts)
    return flow, {xs: {i: graph[i][xs]/v for i in set(xs)} for xs,v in lists.items()}

def run():
    q = [F(i,10) for i in (4,3,2,1)]
    p = [F(i,50) for i in (3,9,11,27)]
    ell = 1-q[0]
    successive = {}
    joint, aux = defaultdict(F), defaultdict(F)
    def extend(orig, consumed, ys, mass):
        if len(ys) == 3:
            assert set(ys) <= set(orig)
            joint[orig,ys] += mass
            aux[ys] += mass
            return
        seen = orig[:consumed]
        denom = 1 - q[0] if 0 in seen else F(1)
        for i in seen:
            if i:
                extend(orig,consumed,ys+(i,),mass*q[i]/denom)
        new = 1-sum(q[i] for i in seen)
        extend(orig,consumed+1,ys+(orig[consumed],),mass*new/denom)
    for xs in permutations(range(4),3):
        successive[xs] = prod(q[x]/(1-sum(q[i] for i in xs[:j])) for j,x in enumerate(xs))
        extend(xs,0,(),successive[xs])
    assert sum(successive.values()) == sum(aux.values()) == 1
    for ys in product(range(4),repeat=3):
        prob = 0 if ys.count(0)>1 else prod(
            q[i]/(ell if 0 in ys[:j] else 1) for j,i in enumerate(ys))
        assert aux.get(ys,0) == prob
    knots = [F(0),F(3,2),F(3)]
    R = [{0:F(1)}]
    cap = [p[0],F(0),F(0),F(0)]
    for i in range(1,4):
        w = q[i]/ell
        ratio = min(F(3),p[i]/w)
        j = 0 if ratio <= knots[1] else 1
        b = (ratio-knots[j])/(knots[j+1]-knots[j])
        R.append({g:v for g,v in ((1+j,1-b),(2+j,b)) if v})
        for g,v in R[-1].items():
            cap[g] += knots[g-1]*w*v
    assert sum(cap) == F(24,25)
    marked = defaultdict(F)
    paths = []
    for (xs,ys),v in joint.items():
        for gs in product(*(R[i] for i in ys)):
            s = v*prod(R[i][g] for i,g in zip(ys,gs))
            marked[gs] += s
            paths.append((xs,ys,gs,s))
    full,_ = best(successive,p)
    projected,_ = best(aux,p)
    grouped,rule = best(marked,cap)
    assert full >= projected >= grouped
    direct = [F(0)]*4
    for xs,ys,gs,s in paths:
        for g,f in rule[gs].items():
            direct[ys[gs.index(g)]] += f*s
    assert sum(direct) == grouped and all(a<=t for a,t in zip(direct,p))
    residual = [(t-a)/(1-grouped) for t,a in zip(p,direct)]
    out = direct[:]
    hit = grouped
    for xs,ys,gs,s in paths:
        rem = s*(1-sum(rule[gs].values()))
        for i,r in enumerate(residual):
            out[i] += rem*r
            if i in xs:
                hit += rem*r
    assert out == p and grouped <= hit <= full
    print('Projection: orders, auxiliary lists, marked paths:',len(successive),len(aux),len(paths))
    print('Full optimum, projected optimum, grouped direct, original-list hit:',full,projected,grouped,hit)

if __name__ == '__main__':
    run()
