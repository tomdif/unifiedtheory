#!/usr/bin/env python3
"""Exact combinatorial checks for finite-rank matching.

Enumerates the connected unlabeled posets through five vertices. The lower
part of the matrix uses a discrete benchmark with incomparable same-site
draws. The diagonal argument covers arbitrary within-site distributions.
"""
import json
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import factorial, prod
from pathlib import Path

DATA = Path(__file__).resolve().parents[1]/"data"


@lru_cache(None)
def canonical(rows):
    n = len(rows)
    return (n, min(sum(1 << (i*n+j) for i,a in enumerate(order)
                       for j,b in enumerate(order) if rows[a] >> b & 1)
                   for order in permutations(range(n))))


def connected(rows):
    seen = {0}
    while True:
        trial = seen | {i for i,row in enumerate(rows) if any(
            (row >> j & 1) or (rows[j] >> i & 1) for j in seen)}
        if trial == seen:
            return len(seen) == len(rows)
        seen = trial


def transitive(rows):
    return all((r & ~row) == 0 for row in rows for j,r in enumerate(rows)
               if row >> j & 1)


def graph_model(rows):
    # Integer lengths, integer times. One unit of strict slack per edge.
    n = len(rows)
    unit = 4*n
    d = [[0 if i==j else 10**7 for j in range(n)] for i in range(n)]
    for i,j in combinations(range(n),2):
        if rows[i] >> j & 1:
            d[i][j] = d[j][i] = unit*(j-i)-1
    for k,i,j in product(range(n),repeat=3):
        d[i][j] = min(d[i][j],d[i][k]+d[k][j])
    for i,j in combinations(range(n),2):
        assert d[i][j] != unit*(j-i)
        assert (d[i][j] < unit*(j-i)) == bool(rows[i] >> j & 1)


def catalog(n):
    pairs = list(combinations(range(n),2))
    allkeys, examples = set(), {}
    for mask in range(1 << len(pairs)):
        rows = [0]*n
        for k,(i,j) in enumerate(pairs):
            if mask >> k & 1:
                rows[i] |= 1 << j
        rows = tuple(rows)
        if not transitive(rows):
            continue
        key = canonical(rows)
        allkeys.add(key)
        if connected(rows):
            graph_model(rows)
            examples[key] = rows
    return len(allkeys), examples


@lru_cache(None)
def derivative(mult):
    # Direct sum over all copies, with the first weight varied. The
    # product formula is tested independently, including exponent zero.
    m = len(mult)
    value = 0
    for w in product((1,2),repeat=m-1):
        sign = (-1)**w.count(1)
        value += sign*mult[0]*prod(v**e for v,e in zip(w,mult[1:]))
    assert value == mult[0]*prod(2**e-1 for e in mult[1:])
    if sum(mult) <= m:
        assert value == int(all(x==1 for x in mult))
    return value


def benchmark(K):
    records, count = {}, []
    for n in range(1,K+1):
        c, examples = catalog(n)
        count.append(dict(size=n, unlabeled=c, connected=len(examples)))
        records.update(examples)
    keys = sorted(records)
    index = {k:j for j,k in enumerate(keys)}
    jac = [[0]*len(keys) for _ in keys]
    tested = 0
    for col,key in enumerate(keys):
        n = key[0]
        rows = records[key]
        for size in range(1,K+1):
            for draws in combinations_with_replacement(range(n),size):
                mult = tuple(draws.count(i) for i in range(n))
                val = derivative(mult)
                tested += 1
                # For the discrete benchmark repeated draws from the same
                # bump are incomparable. In other models only rows of
                # strictly larger size may change after cancellation.
                rel = tuple(sum(1<<j for j,b in enumerate(draws) if rows[a] >> b & 1)
                            for a in draws)
                if connected(rel):
                    target = index[canonical(rel)]
                    jac[target][col] += val*factorial(size)//prod(factorial(m) for m in mult)
    for i,key in enumerate(keys):
        for j,k in enumerate(keys):
            if key[0] <= k[0]:
                assert jac[i][j] == (factorial(k[0]) if i == j else 0)
    assert [c["unlabeled"] for c in count] == [1,2,5,16,63][:K]
    return dict(K=K, orders=count, sample_multiplicities=tested,
                independent_parameters=len(keys), copies=sum(2**(k[0]-1) for k in keys),
                bumps=sum(k[0]*2**(k[0]-1) for k in keys),
                determinant=str(prod(jac[i][i] for i in range(len(keys)))),
                basis=keys, jacobian=jac)


if __name__ == "__main__":
    obj = benchmark(5)
    print({k:v for k,v in obj.items() if k not in ("basis","jacobian")})
    (DATA/"boundary_smooth_patterns.json").write_text(json.dumps(obj,indent=2)+"\n")
