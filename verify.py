#!/usr/bin/env python3
"""Finite checks for exceptional Whitehead groups. CPython 3.8+, standard library only.
This is a test of computations, not formal verification of theorems about fields.
"""
import sys
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache, reduce
from itertools import combinations, product
from math import gcd
from operator import mul, xor
from random import Random

if not __debug__:
    raise SystemExit("Assertions required. Run python3 -B -W error verify.py")

def prod(xs):
    return reduce(mul, xs, 1)

def dot(a, b):
    return sum(x*y for x, y in zip(a, b))

def unit(n, i):
    return tuple(int(i == j) for j in range(n))

def matrix(rows):
    return tuple(tuple(row) for row in rows)

def sub(A, S):
    return matrix([[A[i][j] for j in S] for i in S])

def solve(A, b):
    n = len(A)
    rows = [list(map(Q, row)) + [Q(b[i])] for i, row in enumerate(A)]
    for i in range(n):
        j = next(j for j in range(i, n) if rows[j][i])
        rows[i], rows[j] = rows[j], rows[i]
        rows[i] = [x / rows[i][i] for x in rows[i]]
        for j in range(n):
            if i != j:
                rows[j] = [y-rows[j][i]*x for x, y in zip(rows[i], rows[j])]
    ans = tuple(row[-1] for row in rows)
    assert all(dot(row, ans) == y for row, y in zip(A, b))
    return ans

def cartan(name):
    n = int(name[-1])
    edges = [(i, i+1) for i in range(n-1)]
    d = [1]*n                       # squared root lengths divided by 2
    if name.startswith("E"):
        edges = [(0, 2), (1, 3)] + [(i, i+1) for i in range(2,n-1)]
    if name == "F4":
        d = [2,2,1,1]
    if name == "G2":
        d = [1,3]
    A = [[2*int(i==j) for j in range(n)] for i in range(n)]
    for i, j in edges:
        A[i][j] = -max(d[i], d[j]) // d[i]
        A[j][i] = -max(d[i], d[j]) // d[j]
    return matrix(A), d              # row i pairs with the ith simple coroot

def refl(A, r, i):
    v = list(r)
    v[i] -= dot(A[i], r)
    return tuple(v)

@lru_cache(None)
def roots(A):
    todo = [unit(len(A), i) for i in range(len(A))]
    seen = set(todo)
    while todo:
        r = todo.pop()
        for i in range(len(A)):
            v = refl(A, r, i)
            if v not in seen:
                seen.add(v)
                todo.append(v)
                assert len(seen) <= 240
    assert all(min(r) >= 0 or max(r) <= 0 for r in seen)
    assert {tuple(-x for x in r) for r in seen} == seen
    return frozenset(seen)

def components(A):
    left = set(range(len(A)))
    while left:
        comp = {left.pop()}
        while True:
            add = {i for i in left if any(A[i][j] for j in comp)}
            if not add:
                break
            left -= add
            comp |= add
        yield tuple(sorted(comp))

@lru_cache(None)
def weyl(A):
    # Stabilizer of a dominant highest root is the parabolic on its zero walls.
    parts = list(components(A))
    if len(parts) != 1:
        return prod(weyl(sub(A, s)) for s in parts)
    h = max(roots(A), key=sum)
    assert all(dot(a,h) >= 0 for a in A)
    orbit, todo = {h}, [h]
    while todo:
        x = todo.pop()
        for i in range(len(A)):
            y = refl(A, x, i)
            if y not in orbit:
                orbit.add(y)
                todo.append(y)
    return len(orbit) * weyl(sub(A,[i for i,a in enumerate(A) if dot(a,h)==0]))

def extended(A,d):
    n = len(A)
    h = max(roots(A), key=sum)
    G = matrix([[x*d[i] for x in row] for i,row in enumerate(A)])
    assert G == matrix(zip(*G))
    basis = [unit(n, i) for i in range(n)] + [tuple(-x for x in h)]
    def bil(x,y):
        return dot(x,[dot(a,y) for a in G])
    E = matrix([[2*bil(x,y)//bil(x,x) for y in basis] for x in basis])
    assert all(E[i][j]*bil(x,x) == 2*bil(x,y)
               for i,x in enumerate(basis) for j,y in enumerate(basis))
    assert sub(E,range(n)) == A
    return E

@lru_cache(None)
def opposition(A):
    # Send rho to -rho by descent, applying the same word to the simple roots.
    n = len(A)
    labels = [1]*n
    base = [unit(n,i) for i in range(n)]
    images = base[:]
    steps = 0
    while max(labels,default=-1)>0:
        i = next(i for i,a in enumerate(labels) if a>0)
        labels = [v-labels[i]*A[j][i] for j,v in enumerate(labels)]
        images = [refl(A,v,i) for v in images]
        steps += 1
        assert steps <= 120
    assert labels == [-1]*n and 2*steps == len(roots(A))
    ans = tuple(base.index(tuple(-x for x in v)) for v in images)
    assert all(ans[ans[i]]==i for i in range(n))
    return ans

def key(S):
    return ''.join(str(i+1) for i in sorted(S))

def test_indices():
    # Values are targets from the classification: (anisotropic dimension, factor types).
    rows = {
        "G2": {},
        "F4": {"4":(21,"B3")},
        "E6": {"16":(28,"D4"),"24":(16,"A2 A2")},
        "2E6":{"2":(35,"A5"),"16":(29,"D4"),"126":(16,"A3"),"24":(16,"A2 A2")},
        "E7": {"1":(66,"D6"),"6":(48,"A1 D5"),"7":(78,"E6"),"16":(31,"A1 D4"),
               "167":(28,"D4"),"1346":(9,"A1 A1 A1")},
        "E8": {"1":(91,"D7"),"8":(133,"E7"),"18":(66,"D6"),"78":(78,"E6"),"1678":(28,"D4")}}
    extra = {"G2":{"2"}, "F4":{"1","12","14"}, "E6":{"2"}, "2E6":set(), "E7":{"13"}, "E8":set()}
    orders = {"G2":(12,12), "F4":(48,1152),"E6":(72,51840),
              "E7":(126,2903040), "E8":(240,696729600)}
    types = {(1,2):"A1",(2,6):"A2",(3,12):"A3",(3,18):"B3",(4,24):"D4",
             (5,30):"A5",(5,40):"D5",(6,60):"D6",(6,72):"E6",(7,84):"D7",(7,126):"E7"}
    columns = {("2E6",2):(1,2,2,3,2,1),("E7",6):(2,3,4,6,5,4,2),
               ("E7",1):(2,2,3,4,3,2,1),("E8",1):(4,5,7,10,8,6,4,2),
               ("E8",8):(2,3,4,6,5,4,3,2)}
    grades = {("F4",4):(8,7),("2E6",2):(20,1),("E7",6):(32,10),("E7",1):(32,1),
              ("E8",1):(64,14),("E8",8):(56,1),("E7",7):(27,)}
    tested = 0
    for name, known in rows.items():
        typ = name[-2:]
        A, d = cartan(typ)
        n = len(A)
        R = roots(A)
        assert (len(R),weyl(A)) == orders[typ]
        E = extended(A,d)
        star = (5,1,4,3,2,0) if name=="2E6" else tuple(range(n))
        assert sub(A,star)==A
        orbs = [{i,star[i]} for i in range(n) if star[i]>=i]
        candidates = set()
        for bits in product((0,1), repeat=len(orbs)):
            selected = [orb for orb,flag in zip(orbs,bits) if flag]
            if not selected:
                continue
            S = set.union(*selected)
            U = set(range(n))-S
            ok = True
            for orb in selected + [{n}]:
                L = sorted(U|orb)
                op = opposition(sub(E,L))
                if {L[op[L.index(i)]] for i in orb} != orb:
                    ok = False
                    break
            if not ok:
                continue
            code = key(S)
            candidates.add(code)
            if code in extra[name]:
                # Test the primary obstruction in the residual Tits class.
                deleted, prime, k = {("G2","2"):(2,2,1),("F4","1"):(1,2,2),
                    ("F4","12"):(2,3,3),("F4","14"):(4,2,3),
                    ("E6","2"):(2,2,4),("E7","13"):(3,3,4)}[name,code]
                U0 = sorted(U)
                A0 = sub(A,U0)
                # The multiplier-one statement is for the admissible rows.
                # The two excluded short-root diagrams give different values.
                if (name, code) in (("G2", "2"), ("F4", "12")):
                    multiplier = reduce(gcd, (max(d)//d[i] for i in U0))
                    assert multiplier == (3 if name == "G2" else 2)
                # A functional on weights killing all Levi roots must kill
                # every restricted circled root if it comes from a Tits class.
                chars = [v for v in product(range(prime),repeat=len(U0))
                         if any(v) and all(dot(v,col)%prime==0 for col in zip(*A0))]
                res = [A[i][deleted-1] for i in U0]
                assert len(chars)==prime-1
                assert all(dot(v,res)%prime and v[U0.index(k-1)] for v in chars)
                continue
            tested += 1
            L = sorted(U)
            M = sub(A,L)
            anis = n-len(selected)+len(roots(M))
            factors = sorted(types[(len(c),len(roots(sub(M,c))))] for c in components(M))
            assert (anis, " ".join(factors)) == known.get(code, (n-len(orbs),""))
            if code=="4" and name=="F4":
                assert [d[i] for i in L]==[2,2,1]
            if name=="2E6" and U:
                fixed = {j+1 for j in U if star[j]==j}
                assert fixed == {"2":{4},"16":{2,4},"126":{4},"24":set()}[code]
            levi = {r for r in R if not any(r[i] for i in S)}
            assert len(levi)==len(roots(M))
            radical = {r for r in R if sum(r[i] for i in S)>0}
            assert len(levi)+2*len(radical)==len(R)
            # Check each absolute parabolic radical is an ideal of the parabolic.
            for r in radical:
                for i in range(n):
                    for sign in ((1,-1) if i in U else (1,)):
                        rr = list(r)
                        rr[i] += sign
                        assert tuple(rr) not in R or tuple(rr) in radical
            for comp in components(M):
                # primitive integral quadratic form on coroots, value on simple coroot i
                vals = [max(d)//d[L[j]] for j in comp]
                assert reduce(gcd, vals)==1
            if len(S)==1:
                i = next(iter(S))
                gg = Counter(r[i] for r in radical)
                idx = name,i+1
                if idx in grades:
                    assert tuple(gg[j] for j in range(1,max(gg)+1))==grades[idx]
                if idx in columns:
                    c = solve(matrix(zip(*A)),unit(n,i))
                    assert all(v.denominator==1 for v in c)
                    c = tuple(map(int,c))
                    assert reduce(gcd,c)==1 and c==columns[idx]
                    assert tuple(c[j] for j in star)==c
                    residues = tuple(v%c[i] for v in c)
                    assert all(dot(col,c)%c[i]==0 for j,col in enumerate(zip(*A)) if j!=i)
                    print("  {} node {} grades {} mu_{} weights {}".format(name,i+1,dict(sorted(gg.items())),c[i],residues))
            if name=="E7":
                assert bool(S & {1,4,6}) == (6 in S)
        assert candidates == set(known) | extra[name] | {key(range(n))}, (name,candidates)
        print("  {} roots={} |W|={} opposition={} arithmetic exclusions={}".format(
            name,len(R),weyl(A),sorted(candidates),sorted(extra[name])))
    A,_ = cartan("E7")
    odd = {i+1 for i in range(7) if any(x.denominator>1 for x in solve(A,unit(7,i)))}
    assert odd=={2,5,7}
    for n in (5,6,7):
        # Fundamental spin/vector classes expressed in the root lattice.
        D=[[2*int(i==j) for j in range(n)] for i in range(n)]
        for i,j in [(j,j+1) for j in range(n-2)]+[(n-3,n-1)]:
            D[i][j]=D[j][i]=-1
        w=[solve(D,unit(n,i)) for i in range(n)]
        def eqmod(v,u):
            return all((x-y).denominator==1 for x,y in zip(v,u))
        assert not eqmod(w[0],(0,)*n)
        if n%2:
            assert eqmod(tuple(2*x for x in w[-1]),w[0])
        else:
            assert eqmod(tuple(x+y for x,y in zip(w[-1],w[-2])),w[0])
            assert all(not eqmod(x,w[-1]) for x in w[:-2])
    d6 = sub(A,[1,2,3,4,5,6])
    col = solve(d6,unit(6,1))
    assert (col[5],col[1],col[0]) == (Q(1,2),Q(3,2),Q(1))
    # The minuscule weight orbits (27 and 56) computed by actual reflections.
    for name,node,sz in (("E6",1,27),("E7",7,56)):
        A,_ = cartan(name)
        todo = [unit(len(A),node-1)]
        seen = set(todo)
        while todo:
            v = todo.pop()
            for i in range(len(A)):
                w = tuple(x-v[i]*row[i] for row,x in zip(A,v))
                if w not in seen:
                    todo.append(w)
                    seen.add(w)
        assert len(seen)==sz
        assert all(abs(x)<=1 for v in seen for x in v)
    print("PASS root systems, parabolics, weight lattices, Rost normalizations,", tested, "isotropic rows")


def span(basis):
    return {reduce(xor, (x for x,b in zip(basis,bits) if b),0)
            for bits in product((0,1), repeat=len(basis))}

def test_norms():
    # Exponents (four factors, U) in one block of the unit lattice of (5).
    def act(g,w):
        r = w[4]
        return tuple(w[j^(g&3)]+(r if g&4 else 0) for j in range(4))+(-r if g&4 else r,)
    def trace(P,w):
        return tuple(map(sum,zip(*(act(g,w) for g in P))))
    basis = [unit(5,i) for i in range(5)]
    V = set(range(8))
    for w in basis:
        for g,h in product(V,repeat=2):
            assert act(g,act(h,w)) == act(g^h,w)
        assert trace(V,w) == ((2,2,2,2,0) if w[-1]==0 else (4,4,4,4,0))
    planes = {frozenset(span(x)) for x in combinations(range(1,8),2)}
    assert len(planes)==7
    for tau in V-{0}:
        complements = [P for P in planes if tau not in P and (tau==4 or 4 in P)]
        assert complements
        for P in complements:
            assert P | {x^tau for x in P} == V
            if tau!=4:
                assert all(all(x%2==0 for x in trace(P,w)) for w in basis)
            else:
                w = (1,1,1,1,-2)  # generator of the integral kernel of 1+gamma
                assert tuple(-x for x in act(tau,w)) == w
                assert trace(P,w)==(tuple(4*x for x in w) if P==frozenset(range(4)) else (0,)*5)
                for z in product(range(4),repeat=5):
                    if all((x+y)%4==0 for x,y in zip(z,act(4,z))):
                        assert all(x%2==0 for x in trace(P,z))
    # All 512 maps of square-class spaces, including rank drops.
    ranks=Counter()
    for cols in product(range(8),repeat=3):
        a = [reduce(xor,(cols[i] for i in range(3) if j>>i&1),0) for j in range(8)]
        T = {j for j in V if a[j]==0}
        S = V-T
        assert {j for j in V if {x^j for x in S}==S}==T
        assert all(a[i]==a[i^j] for i in S for j in T)
        assert len(S) in (0,4,6,7)
        ranks[len(S)] += 1
    assert ranks=={0:1,4:49,6:294,7:168}
    # Test the parity implication for every element of small rank-three
    # value-group quotients in invariant-factor coordinates.
    count=0
    for m in product(range(1,10),repeat=3):
        e = prod(m)
        if e%2: continue
        for b in product(*(range(v) for v in m)):
            n=1
            for t,r in zip(m,b):
                d=t//gcd(t,r)
                n=n*d//gcd(n,d)
            assert e%n==0
            if all((e*r//t)%2==0 for t,r in zip(m,b)):
                assert (e//n)%2==0
            count+=1
    assert count == 75500
    # Exact polynomial identity over Z, checked on a unisolvent grid.
    # Degree bounds in (sqrt(a),sqrt(b),Z) are (4,4,4).
    for a,b,z in product(range(-2,3),repeat=3):
        assert prod(z-i*a-j*b for i,j in product((-1,1),repeat=2)) == (
            z**4-2*(a*a+b*b)*z*z+(a*a-b*b)**2)
    # Product of conjugates in a biquadratic field, with common norm enforced.
    for x,y,u,v,d in product(range(1,5), repeat=5):
        z = x*x-d*y*y
        e = Q(u*u-z,v*v)
        lhs = ((x+u)**2+d*y*y-e*v*v)**2-4*d*y*y*(x+u)**2
        assert lhs == 4*(x+u)**2*z
    # For f=z^m and g=z-c the pole at infinity is shared. Check only the
    # sign in the ratio for t=(s-1)/s. The moving argument is in Section 8.3.
    for m,c,s in product(range(2,8),range(-4,5),map(lambda i:Q(i,7),range(1,7))):
        if c==0: continue
        t=(s-1)/s
        assert (c**m-t)/(-t)==(1-s+s*c**m)/(1-s)
        # For g=(z-c)/(z-d) the divisors are disjoint. The norm is the
        # ratio of the two evaluations of z^m-t, normalized to 1 at infinity.
        d=5
        assert (c**m-t)/(d**m-t)==(1-s+s*c**m)/(1-s+s*d**m)
    # Scalar removal in the degree-four argument by composing quadratic norms.
    for x,y,d,s in product(range(-2,3),range(-2,3),(2,3,5),(Q(0),Q(1,3),Q(1))):
        a,b=1-s+s*x,s*y
        assert (a*a-d*b*b)**2 == (a*a+d*b*b)**2-d*(2*a*b)**2
    # Restrictions of H^2((Z/2)^3,F2) to cyclic subgroups in the polynomial basis.
    mon = list(combinations(range(3),2))+[(i,i) for i in range(3)]
    words = {tuple(sum(z*((x>>i)&1)*((x>>j)&1) for z,(i,j) in zip(c,mon))%2
                   for x in range(1,8)) for c in product(range(2),repeat=6)}
    assert len(words)==64
    print("PASS norm lattice, 512 residue maps,",count,"ramification cases, norm ratios, cyclic restrictions")

def test_generators():
    """Small exact checks for the generation and parameter arguments."""
    V = set(range(8))
    planes = {frozenset(span((a, b))) for a, b in combinations(range(1, 8), 2)}
    # In each plane the three quadratic traces, less the plane trace,
    # give twice the identity. The induced quartic norms give the full norm.
    assert len(planes) == 7
    for P in planes:
        trace = Counter()
        for tau in P-{0}:
            trace.update((0, tau))
        trace.subtract(P)
        assert all(trace[g] == 2*int(g == 0) for g in V)
        for tau in P-{0}:
            Q0 = next(Q0 for Q0 in planes if tau not in Q0)
            assert Counter(g^h for g in Q0 for h in (0, tau)) == Counter(V)
            assert Counter(g^h for g in Q0 for h in P) == Counter({g: 2 for g in V})

    # Twice the values of t^m j_I lie in a finite box for this test.
    # The last variable is compared first. The exponent of the first
    # coordinate d (t^m)^4 t_I^2 must be four times that of the second.
    weighted = {}
    weights = (1, 10, 100)
    for m in product(range(-2, 3), repeat=3):
        for I in product(range(2), repeat=3):
            v = tuple(2*a+b for a, b in zip(m, I))
            n = dot(weights, v)
            assert n not in weighted
            weighted[n] = v
            assert 2*dot(weights, [4*a+2*b for a, b in zip(m, I)]) == 4*n
            assert 2*dot(weights, [2*a+b for a, b in zip(m, I)]) == 2*n
    assert [weighted[n] for n in sorted(weighted)] == sorted(weighted.values(), key=lambda v: v[::-1])
    assert len(weighted) == 1000

    # Coinvariants in the two split Lie summands. Even sign changes
    # detect every off-diagonal matrix unit and every exterior 4-weight.
    # A transvection applied to E_(i+1,i) supplies each simple diagonal.
    signs = list(combinations(V, 2))
    for support in signs + list(combinations(V, 4)):
        assert any(len(set(support) & set(change)) == 1 for change in signs)
    for i in range(7):
        j = i+1
        A = matrix([[int(r == t) + int((r, t) == (i, j)) for t in range(8)] for r in range(8)])
        B = matrix([[int(r == t) - int((r, t) == (i, j)) for t in range(8)] for r in range(8)])
        diag = [A[r][j]*B[i][r] for r in range(8)]
        assert diag == [int(r == i)-int(r == j) for r in range(8)]
    print("PASS 7 plane identities, 1000 weighted monomials and split Lie coinvariants")

    # In (5), invariant unit exponents mod 2 reduce to 1 or the quartic.
    fixed = []
    for w in product(range(2), repeat=5):
        if all(w[i] == (w[i^(g&3)] + (g>>2)*w[4]) % 2
               for i in range(4) for g in V):
            fixed.append(w)
    assert fixed == [(0, 0, 0, 0, 0), (1, 1, 1, 1, 0)]

    # In the split torus lattice write b X + sum m_g Y_g.
    # On each tau-pair the cocycle condition is m_g + m_(g+tau) = -b.
    # Normalize by the relation 2X=sum Y_g and by a coboundary.
    count = 0
    for tau, P in product(range(1, 8), planes):
        if tau in P:
            continue
        assert {g^tau for g in P} == V-set(P)
        for b, vals in product(range(-2, 3), product(range(-1, 2), repeat=4)):
            m = dict(zip(sorted(P), vals))
            m.update({g^tau: -b-m[g] for g in P})
            q, bit = divmod(b, 2)
            n = {g: m[g]+q for g in V}
            assert all(n[g]+n[g^tau] == -bit for g in V)
            # w -> w * tau(v)/v, where v is supported on P.
            v = {g: (n[g]+bit if g in P else 0) for g in V}
            out = {g: n[g]+v[g^tau]-v[g] for g in V}
            assert all(out[g] == -bit*int(g in P) for g in V)
            assert all(out[g^p] == out[g] for p in P for g in V)
            count += 1
    assert count == 11340

    # Norm of 1-z/alpha from the companion matrix of p. Compute it
    # as a determinant, including the sign for odd degrees.
    def det(M):
        a = [list(map(Q, row)) for row in M]
        d = Q(1)
        for j in range(len(a)):
            i = next((i for i in range(j, len(a)) if a[i][j]), None)
            if i is None:
                return Q(0)
            if j != i:
                a[i], a[j] = a[j], a[i]
                d = -d
            d *= a[j][j]
            for i in range(j+1, len(a)):
                ratio = a[i][j]/a[j][j]
                a[i] = [x-ratio*y for x, y in zip(a[i], a[j])]
        return d

    trials = 0
    for n in range(1, 8):
        coeff = [2]+[2*(-1)**i for i in range(1, n)]+[1]
        A = [[-coeff[i] if j == n-1 else int(i == j+1)
              for j in range(n)] for i in range(n)]
        assert det(A) == (-1)**n*coeff[0]
        for z in range(-4, 5):
            B = [[x-z*int(i == j) for j, x in enumerate(row)] for i, row in enumerate(A)]
            assert det(B)/det(A) == Q(sum(c*z**i for i, c in enumerate(coeff)), coeff[0])
            trials += 1

    # The quaternion monomials in a split matrix model have reduced norm
    # t_I^4. Left multiplication by the split maximal subfield contributes
    # the product of the eight diagonal entries.
    for ts in ((2, 3, 5), (-1, 3, -2)):
        for I in V:
            B = [[(i+1)*prod(t for h, t in enumerate(ts) if I & j & (1<<h))
                  if i == j^I else 0 for j in range(8)] for i in range(8)]
            assert det(B) == prod(range(1, 9))*prod(
                t for h, t in enumerate(ts) if I & (1<<h))**4
    # Over a splitting field y consists of four conjugate pairs.
    # Vary d and e independently and recover both entries and their norm.
    blocks = 0
    for d in product((-2, 1), repeat=4):
        for e in product((-1, 0, 1), repeat=4):
            y = [(a+3*b, a-3*b) for a, b in zip(d, e)]
            z = [Q(u-v, 3*(u+v)) for u, v in y]
            assert all((a*(1+3*b), a*(1-3*b)) == pair
                       for a, b, pair in zip(d, z, y))
            assert prod(u*v for u, v in y) == prod(d)**2 * prod(1-9*b*b for b in z)
            blocks += 1
    assert blocks == 1296

    # Three quadratic subfields of a split biquadratic algebra.
    # Coordinates are indexed by V_4. Use Hilbert 90 witnesses (w_i,1),
    # which also work when w_i=-1. Check both choices of the sign of x.
    samples = 0
    for x, a, b, c in product(map(Q, (-2, -1, 1, 2)), repeat=4):
        u = [a, b, c, x*x/(a*b*c)]
        fs = []
        for i in range(1, 4):
            w = [u[g]*u[g^i]/x for g in range(4)]
            f = [w[0] if g in (0, i) else Q(1) for g in range(4)]
            h = next(g for g in range(1, 4) if g != i)
            assert all(f[g]/f[g^h] == w[g] for g in range(4))
            fs.append(f)
        scalars = [u[g]/prod(f[g] for f in fs) for g in range(4)]
        assert len(set(scalars)) == 1
        assert scalars[0]**2 * prod(f[0] for f in fs) == x
        samples += 1
    assert samples == 256
    print("PASS", samples, "three-subfield identities with signed first coordinates")
    print("PASS invariant units,", count, "cocycle normalizations,", trials,
          "parameter norms, 16 split monomial determinants and", blocks, "quartic reductions")


def test_fields():
    # For Q_p a square class is u^i p^j, u a nonsquare unit, p odd.
    # Compare Hilbert symbols with smooth residue solutions modulo p.
    # For d=1 the algebra is split. For p | d and p | a, first put x=pX
    # in x^2-d*y^2=a and divide by p. The reduced equation is
    # -(d/p)*y^2 = a/p, with nonzero y required for a smooth lift.

    for p in (3,5,7,11,13,17,19):
        nonsquares={j for j in range(1,p) if pow(j,(p-1)//2,p)==p-1}
        u=min(nonsquares)
        vals=[1,u,p,u*p]
        norms=[]
        for i,d in enumerate(vals):
            row=set()
            for j,a in enumerate(vals):
                bit=(((p-1)//2)*(i>>1)*(j>>1)+(i&1)*(j>>1)+(j&1)*(i>>1))%2
                if d==1:
                    lifts=True
                elif d==u:
                    lifts=any((x*x-d*y*y-a)%p==0 and (x or y)
                              for x,y in product(range(p),repeat=2))
                elif a%p:
                    lifts=any((x*x-a)%p==0 and x for x in range(p))
                else:
                    lifts=any((-(d//p)*y*y-a//p)%p==0 and y for y in range(p))
                assert bool(lifts)==(bit==0)
                if not bit: row.add(j)
            norms.append(row)
        assert [len(r) for r in norms]==[4,2,2,2]
        assert set.intersection(*norms[1:])=={0}
        # Q_p((t)) has classes (u,p,t); exterior degree-two part is generated
        # by {u,p},{u,t},{p,t}. The local {-1} contribution to {t,t} is retained.
        def wedge(x,y):
            a,b,c = [(x>>i)&1 for i in range(3)]
            A,B,C = [(y>>i)&1 for i in range(3)]
            return (a*B+b*A+((p-1)//2)*b*B)%2 + 2*((a*C+c*A+((p-1)//2)*c*C)%2)+4*((b*C+c*B)%2)
        assert {wedge(x,y) for x,y in product(range(8),repeat=2)} == set(range(8))
        assert all(wedge(x,x)==wedge(x,((p-1)//2)%2) for x in range(8))
        # Exhaustive norm-one and determinant checks in the quadratic residue field.
        elems=list(product(range(p),repeat=2))
        def nm(x):
            return (x[0]**2-u*x[1]**2)%p
        cnt = Counter(map(nm,elems))
        assert cnt[0]==1 and all(cnt[x]==p+1 for x in range(1,p))
        for x,y in elems:
            a=nm((x,y))
            if not a: continue
            # [[x,uy],[y,x]] is a proper similitude of diag(1,-u).
            assert (x*x-u*y*y-a)%p==0 and (u*u*y*y-u*x*x+u*a)%p==0
            assert (x*u*y-u*x*y)%p==0
            g = [a]*3+[1]*3
            assert prod(g)==a**3 and all(g[j]*g[j+3]==a for j in range(3))
            assert pow(a,6,p)==pow(a,2,p)*pow(a,4,p)%p
        if p<=11:
            quat=Counter((a*d-b*c)%p for a,b,c,d in product(range(p),repeat=4))
            assert all(quat[x]==p*(p*p-1) for x in range(1,p))
    # At p=2 use odd unit classes mod 8 and the standard Hilbert formula.
    # A primitive solution mod 32 is sufficient by strong Hensel.
    vals=[1,3,5,7,2,6,10,14]
    isotropic={(a,d) for a,d in product(vals,repeat=2)
               if any((x*x-d*y*y-a*z*z)%32==0 and (x|y|z)&1
                      for x,y,z in product(range(17),repeat=3))}
    for a,d in product(vals,repeat=2):
        i,j=int(a%2==0),int(d%2==0)
        u,v=a>>i,d>>j
        bit=((u-1)*(v-1)//4+i*(v*v-1)//8+j*(u*u-1)//8)%2
        assert ((a,d) in isotropic)==(bit==0)
    # For finite fields, split group order mod characteristic and group dimensions.
    for p in (2,3,5,7):
        for t,degrees in (("G2",[2,6]),("F4",[2,6,8,12]),("E6",[2,5,6,8,9,12]),
                          ("E7",[2,6,8,10,12,14,18]),("E8",[2,8,12,14,18,20,24,30])):
            A,_=cartan(t)
            N=len(roots(A))//2
            assert prod(degrees)==weyl(A) and sum(i-1 for i in degrees)==N
            qpart=prod(p**i-1 for i in degrees)
            assert qpart%p and qpart%(p-1)**len(A)==0
            assert sum(degrees)+N==len(A)+2*N
    print("PASS finite-field norms, proper similitudes, group degree products, Q_2 and smooth reductions at 7 odd primes")


def test_exceptional():
    # Zorn's split octonions. Coordinates (a,u,v,b), N=ab-u.v.
    # J has coordinates (a_i, x_1,x_2,x_3) with x_i in positions 23,31,12.
    # Delta = (alpha beta - T(A,B))^2
    #         + 4(alpha N(A)+ beta N(B)-T(A#,B#)).
    rng = Random(743803)
    for p in (2,3,5,11,101):
        def rand(n):
            return tuple(rng.randrange(p) for _ in range(n))
        def lin(*terms):
            return tuple(sum(c*x[j] for c,x in terms)%p for j in range(len(terms[0][1])))
        def add(x,y): return lin((1,x),(1,y))
        def scal(c,x): return lin((c,x))
        def cross(x,y):
            return tuple(x[i-2]*y[i-1]-x[i-1]*y[i-2] for i in range(3))
        def conj(x): return (x[-1],)+scal(-1,x[1:7])+(x[0],)
        def on(x): return (x[0]*x[-1]-dot(x[1:4],x[4:7]))%p
        def om(x,y):
            a,u,v,b=x[0],x[1:4],x[4:7],x[7]
            c,w,z,d=y[0],y[1:4],y[4:7],y[7]
            return ((a*c+dot(u,z))%p,)+lin((a,w),(d,u),(-1,cross(v,z)))+lin(
                (c,v),(b,z),(1,cross(u,w)))+((b*d+dot(v,w))%p,)
        def unpack(A):
            return A[:3],[A[i:i+8] for i in (3,11,19)]
        def tr(A,B):
            a,x=unpack(A)
            b,y=unpack(B)
            return (dot(a,b)+sum(on(add(u,v))-on(u)-on(v) for u,v in zip(x,y)))%p
        def jnorm(A):
            a,x=unpack(A)
            t=om(om(x[0],x[1]),x[2])
            return (prod(a)-sum(u*on(v) for u,v in zip(a,x))+t[0]+t[-1])%p
        def sharp(A):
            a,x=unpack(A)
            b=tuple((a[i-2]*a[i-1]-on(x[i]))%p for i in range(3))
            return b+sum((lin((1,conj(om(x[i-2],x[i-1]))),(-a[i],x[i])) for i in range(3)),())
        def jcross(A,B):
            return lin((1,sharp(add(A,B))),(-1,sharp(A)),(-1,sharp(B)))
        def unpack56(x): return x[0],x[1],x[2:29],x[29:]
        def pairing(x,y):
            a,b,A,B=unpack56(x)
            c,d,C,D=unpack56(y)
            return (a*d-b*c+tr(A,D)-tr(B,C))%p
        def delta(x):
            a,b,A,B=unpack56(x)
            return ((a*b-tr(A,B))**2+4*(a*jnorm(A)+b*jnorm(B)-tr(sharp(A),sharp(B))))%p
        def cubic(x):
            a,b,A,B=unpack56(x)
            s=(a*b-tr(A,B))%p
            C,D=sharp(A),sharp(B)
            return ((a*s+2*jnorm(B))%p,(-b*s-2*jnorm(A))%p)+lin(
                (-s,A),(2*b,D),(-2,jcross(B,C)))+lin((s,B),(-2*a,C),(2,jcross(A,D)))
        one = (1,)+(0,)*6+(1,)
        assert on(one)==1
        if p<=3:
            assert sum(on(x)==0 for x in product(range(p),repeat=8))==p**7+(p-1)*p**3
        good=0
        for _ in range(42):
            x,y,z=rand(8),rand(8),rand(8)
            assert om(x,conj(x))==scal(on(x),one)
            assert conj(om(x,y))==om(conj(y),conj(x))
            assert on(om(x,y))==on(x)*on(y)%p
            assert om(om(x,x),y)==om(x,om(x,y))
            assert om(om(x,y),om(z,x))==om(om(x,om(y,z)),x)
            v,w=rand(56),rand(56)
            a,b,A,B=unpack56(v)
            assert sharp(sharp(A))==scal(jnorm(A),A)
            assert jnorm(sharp(A))==jnorm(A)**2%p
            assert tr(sharp(A),A)==3*jnorm(A)%p
            assert jnorm(add(A,B))==(jnorm(A)+tr(sharp(A),B)+tr(sharp(B),A)+jnorm(B))%p
            assert pairing(v,v)==0 and (pairing(v,w)+pairing(w,v))%p==0
            d=delta(v)
            u=cubic(v)
            assert pairing(u,v)==2*d%p
            assert delta(u)==d**3%p
            assert cubic(u)==scal(-d*d,v)
            if p>=5:
                # Derivative from five evaluations, without using the cubic formula.
                h=[delta(lin((1,v),(i,w))) for i in (1,-1,2,-2)]
                assert (8*(h[0]-h[1])-h[2]+h[3]-24*pairing(u,w))%p==0
            good+=int(bool(d))
        assert good
        print("  F_{}: Zorn, cubic adjoint, quartic and triple product ({} nonzero quartics)".format(p,good))
    print("PASS split coordinate identities, including reductions at 2 and 3")


def test_a7():
    # Independent realization of E7 in sum-zero R^8, scaled by 4.
    V = range(8)
    differences={tuple(4*((i==a)-(i==b)) for i in V) for a,b in product(V,repeat=2) if a!=b}
    halves={tuple(2 if i in S else -2 for i in V) for S in combinations(V,4)}
    plus={tuple(4*(i in S)-1 for i in V) for S in combinations(V,2)}
    minus={tuple(-z for z in w) for w in plus}
    R=differences|halves
    W=plus|minus
    assert len(R)==126 and len(W)==56
    assert all(sum(r)==0 and dot(r,r)==32 for r in R)
    assert all(sum(w)==0 and dot(w,w)==24 and tuple(2*z for z in w) not in R for w in W)
    def reflection(r,x):
        assert dot(r,x)%16==0
        return tuple(z-y*(dot(r,x)//16) for z,y in zip(x,r))
    for r in R:
        assert {reflection(r,x) for x in R}==R
        assert {reflection(r,x) for x in W}==W
        assert all(abs(dot(r,w))<=16 for w in W)
        for w in W:
            y=reflection(r,w)
            if y!=w:
                assert ((w in plus)==(y in plus)) == (r in differences)
    seed=next(iter(plus))
    assert sum(dot(seed,r)<0 for r in R)==27
    assert len({z for z in range(8) if z*2%8==0})==2
    assert len({z for z in range(8) if z*4%8==0})==4
    assert [(m*(8-m)+m*(m-1)//2) for m in (2,4,6,8)]==[13,22,27,28]
    # Six invertible examples for the twisted equations of Section 9.3.
    # With c=1 use u=prod(z), varying by example, and B=lambda*A^(-1).
    # These are coordinate identities and do not test Galois descent.
    def pf(A):
        if not A: return 1
        return sum((-1)**(j+1)*A[0][j]*pf(sub(A,[i for i in range(1,len(A)) if i!=j]))
                   for j in range(1,len(A)) if A[0][j])
    def mm(A,B):
        return matrix([[dot(row,col) for col in zip(*B)] for row in A])
    def scale(A,x):
        return matrix([[x*y for y in row] for row in A])
    def diag_blocks(b):
        return matrix([[b[i//2]*(1 if j>i else -1) if i!=j and i//2==j//2 else 0 for j in V] for i in V])
    def trans(A): return matrix(zip(*A))
    ident=matrix([unit(8,i) for i in V])
    rng=Random(819133)
    twists=set()
    minors=0
    for _ in range(6):
        z=[rng.randint(1,7) for _ in range(4)]
        P=[list(row) for row in ident]
        for i in V:
            for j in range(i):
                P[i][j]=rng.randint(-2,2)
        U=trans([solve(P,v) for v in ident])
        assert mm(P,U)==ident
        A=mm(mm(P,diag_blocks(z)),trans(P))
        a0=mm(mm(P,diag_blocks([1]*4)),trans(P))
        u=prod(z)
        twists.add(u)
        assert pf(a0)==1 and pf(A)==u
        lam=u
        B=mm(mm(trans(U),diag_blocks([-lam//x for x in z])),U)
        assert mm(A,B)==scale(ident,lam)
        assert u*pf(A)==lam*lam
        for S in combinations(V,4):
            T=sorted(set(V)-set(S))
            sign=(-1)**sum(i>j for i in S for j in T)
            assert u*pf(sub(A,S))==sign*pf(sub(B,T))
            minors+=1
        for t in range(5):
            assert pf(matrix([[t*x-y for x,y in zip(j,k)] for j,k in zip(a0,A)]))==prod(t-i for i in z)
    assert minors==6*70 and len(twists)>1
    # Section 9.1. Ambient characters may coincide after restriction to H.
    # Count both the loop iterations and the distinct restrictions per
    # stabilizer, complement and plane. Check every translate in Q0.

    planes={frozenset(span((a,b))) for a,b in combinations(range(1,8),2)}
    subspaces=[{0},set(V)]+[{0,a} for a in range(1,8)]+list(planes)
    count=distinct=pairs=0
    for H,Q0 in product(subspaces,repeat=2):
        if len(H)*len(Q0)!=8 or H & Q0 != {0}: continue
        pairs+=1
        restrictions=set()
        pi={a^b:a for a in H for b in Q0}
        for char in V:
            value=[bin(pi[i]&char).count("1")%2 for i in V]
            for P in planes:
                assert all(sum(value[g^q] for g in P)%2==0 for q in Q0)
                restrictions.add((P,tuple(value[h] for h in sorted(H))))
                count+=1
        assert len(restrictions)==len(H)*len(planes)
        distinct+=len(restrictions)
    assert (pairs,count,distinct)==(58,3248,1239)
    # Support of the tensor sum in (16) is the row space, tested for all
    # residual rank maps and all possible cyclic losses of value parity.
    cases=0
    for columns in product(V,repeat=3):
        a=[reduce(xor,(columns[i] for i in range(3) if j>>i&1),0) for j in V]
        U=span([sum(((columns[i]>>j)&1)<<i for i in range(3)) for j in range(3)])
        assert len(U)==len(set(a))
        for J in range(1,8):
            rem={min(x,x^J) for x in U}
            assert len(rem)*(2 if J in U else 1)==len(U)
            if len(U)>=4 and len(rem)<=2:
                assert len(U)==4 and J in U
                ker=[i for i in range(1,8) if a[i]==0]
                assert len(ker)==1
                for i in V:
                    if a[i]: assert len(span([ker[0],i]))==4
            cases+=1
    assert cases==3584
    print("PASS A7 inside E7, 56 weights,",minors,
          "twisted complementary Pfaffian tests (6 matrices, u=prod(z))")
    print("PASS",count,"character iterations,",distinct,
          "distinct restricted cases and",cases,"cyclic rank tests")


def test_char_two():
    # p-rank <=2.  The exponents of a p-basis are bit vectors, so passing
    # to the inseparable quadratic root of a basis entry kills one direction.
    for r in (0,1,2):
        basis=set(range(1<<r))
        for a in basis-{0}:
            assert len({min(b,b^a) for b in basis}) == 1<<(r-1)
            if r==2:
                # Every complementary choice completes the first entry.
                assert all(span((a,b))==basis for b in basis-{0,a})
        for m in (6,7):
            assert m>len(basis)
            # Binary models only. Enumerate m-tuples of vectors in dimensions
            # 1 and 2. In dimension 4 test one full-rank tuple per length.
            if r<=1:
                for coeff in product(range(1<<len(basis)),repeat=m):
                    assert len(span(coeff)) < (1<<m)
            else:
                assert len(span([1,2,4,8]+[0]*(m-4)))==16 < (1<<m)
    # X^e-a with e=2,4 in characteristic two.  The single nonzero entry
    # per column of multiplication by X yields a determinant of a.
    for e in (2,4):
        for a in (1,2,3,4,5):
            perm=[(i+1)%e for i in range(e)]
            assert sorted(perm)==list(range(e))
            sign=(-1)**sum(i<j and perm[i]>perm[j] for i,j in product(range(e),repeat=2))
            assert (sign*prod(a if j==0 else 1 for j in perm)-a)%2==0
    print("PASS characteristic-two basis counts, polar dimensions and pure-root norm parity")

if __name__ == "__main__":
    test_indices()
    test_norms()
    test_generators()
    test_fields()
    test_exceptional()
    test_a7()
    test_char_two()
    print("ALL FINITE CHECKS PASSED | no formal proof of field-uniform statements")

