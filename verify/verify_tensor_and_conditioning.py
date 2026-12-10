#!/usr/bin/env python3
"""Exact tensor, conditioning and transfer checks. Standard library only."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, prod


def check(condition, description):
    if not condition:
        raise RuntimeError(description)


S = tuple(t for t in product(range(3), repeat=3) if sum(t) == 3)
MIDDLE = (1, 1, 1)


def law(p):
    return {t: p if t == MIDDLE else (1-p)/6 for t in S}


def moments(p):
    q = (1-p)/3
    middle = 1-2*q
    return {(0, 0, 0): F(1), (0, 1, 1): -q, (0, 2, 2): p-middle**2,
            (1, 1, 2): -q*(1-middle), (2, 2, 2): p*(1-3*middle)+2*middle**3}


def spectral_tests():
    parameters = sorted({F(j, 12) for j in range(1, 12)} | {F(1, 7)})
    for p in parameters:
        measure = law(p)
        q = (1-p)/3
        middle = 1-2*q
        marginal = [q, middle, q]
        basis = [[F(1)]*3, [-1, 0, 1], [F(x == 1)-middle for x in range(3)]]
        spectrum = [1, -F(1, 2), (4*p-1)/(2*(1+2*p))]
        lengths = [1, 2*q, middle*(1-middle)]
        for a, b in product(range(3), repeat=2):
            dot = sum(marginal[x]*basis[a][x]*basis[b][x] for x in range(3))
            check(dot == (lengths[a] if a == b else 0), "unary Gram matrix")
        for j, k in ((0, 1), (1, 2), (2, 0)):
            pair = Counter()
            for t, weight in measure.items():
                pair[t[j], t[k]] += weight
            b = (1-p)/6
            for vector, image in (((-1, 0, 1), (b, 0, -b)),
                                  ((1, 0, 1), (b, 2*b, b)),
                                  ((0, 1, 0), (b, p, b))):
                raw = tuple(sum(pair[x, y]*vector[y] for y in range(3)) for x in range(3))
                check(raw == image, "raw Euclidean spectral blocks")
            for x, a in product(range(3), repeat=2):
                value = sum(pair[x, y]*basis[a][y] for y in range(3))
                check(value == marginal[x]*spectrum[a]*basis[a][x], "signed transfer")
            independent = all(pair[1, y] == middle*marginal[y] for y in range(3))
            check(independent == (p == F(1, 4)), "middle indicator versus full letter")
        theoretical = moments(p)
        for index in product(range(3), repeat=3):
            value = sum(w*prod(basis[a][x] for a, x in zip(index, t))
                        for t, w in measure.items())
            check(value == theoretical.get(tuple(sorted(index)), 0), "trilinear coefficient")
        if p in (F(1, 7), F(1, 4), F(1, 3)):
            print("center", p, "signed nonconstant spectrum", *spectrum[1:],
                  "tensor 011/022/112/222",
                  *(theoretical[key] for key in ((0, 1, 1), (0, 2, 2), (1, 1, 2), (2, 2, 2))))
    print("all 27 polynomial moments at", len(parameters), "distinct parameters")


def parity_and_slices():
    fair = law(F(1, 4))
    sign = (-1, 1, -1)
    for n in range(1, 5):
        joint = Counter()
        for word in product(S, repeat=n):
            signs = tuple(prod(sign[x] for x in local) for local in zip(*word))
            joint[signs] += prod(fair[t] for t in word)
        check(joint == Counter({t: F(1, 4) for t in product((-1, 1), repeat=3)
                                if prod(t) == 1}), "parity survives tensor powers")
    for p, expected in ((F(1, 7), F(1, 7)), (F(1, 4), F(5, 32))):
        measure = law(p)
        for modulus in (0, 3, 5):
            selected = {}
            for t, s in product(S, repeat=2):
                totals = [a+b-2 for a, b in zip(t, s)]
                if all((v % modulus if modulus else v) == 0 for v in totals):
                    selected[t, s] = measure[t]*measure[s]
            check(sum(selected.values()) == expected, "two-copy sum-slice mass")
            check(all(t == tuple(2-x for x in s) for t, s in selected),
                  "public non-target fixes the target in the sum slice")
    # X_i-1 = A_i-B_i. The two marginal binomials combine to this exact law.
    for n in range(1, 8):
        sums = Counter(a-b for a, b in product(
            [sum(v) for v in product(range(2), repeat=n)], repeat=2))
        check(all(sums[j] == comb(2*n, n+j) for j in range(-n, n+1)), "sum distribution")
    print("center parity through 4 copies; exact and modular two-coordinate slices")


def eight_cycle_majority():
    triples = [(x, (x+d) % 4, z) for x, d, z in product(range(4), range(2), range(2))]
    pair = Counter((int(x < 2), int(y < 2)) for x, y, _ in triples)
    check(sorted(pair.values()) == [2, 2, 6, 6], "cycle sign law")
    for n in (3, 5, 9, 15):
        dist = Counter({(0, 0): 1})
        for _ in range(n):
            updated = Counter()
            for (a, b), count in dist.items():
                for (x, y), weight in pair.items():
                    updated[a+x, b+y] += count*weight
            dist = updated
        probability = F(sum(w for (a, b), w in dist.items() if 2*a > n and 2*b > n), 16**n)
        pivotal = F(comb(n-1, (n-1)//2), 2**(n-1))
        check(probability-F(1, 4) >= n*pivotal**2/8 > F(1, 16),
              "persistent majority covariance on the connected cycle")
    print("sixteen-triple majority covariance and singleton lower bound through n=15")


def sparse_fourier():
    # At Y=1, X=U+V uses two independent fair bits. At Y=0 or 2 the
    # first bit is forced to 1 or 0. Every uncovered second bit stays fair.
    n = 3
    rare = F(1, 32)
    ys = tuple(product(range(3), repeat=n))
    bits = tuple(product(range(2), repeat=n))
    py = {y: prod(1-rare if x == 1 else rare/2 for x in y) for y in ys}
    marks = {y: tuple(None if s == 1 else int(s == 0) for s in y) for y in ys}
    for variant in range(3):
        def observe(u, v):
            w = tuple(a+b for a, b in zip(u, v))
            if variant == 0:
                return int(w[0] == 1 and (w[1]+w[2]) % 2 == 0)
            if variant == 1:
                return int(w[0] != 2) * (-1)**(w[1]*w[2])
            return int(w == (0, 1, 2))

        # Only masks on the first n bits can survive averaging all the V's.
        coeff = {}
        for s in bits:
            coeff[s] = F(sum(observe(u, v)*(-1)**sum(a*b for a, b in zip(s, u))
                             for u, v in product(bits, repeat=2)), 4**n)
        zero = (0,)*n
        direct = {}
        for y in ys:
            allowed = [u for u in bits if all(t is None or t == a
                                               for a, t in zip(u, marks[y]))]
            direct[y] = F(sum(observe(u, v) for u in allowed for v in bits), len(allowed)*2**n)
            fourier = sum(c*(-1)**sum(bit for bit, hit in zip(marks[y], s) if hit)
                          for s, c in coeff.items()
                          if all(not hit or bit is not None for bit, hit in zip(marks[y], s)))
            check(fourier == direct[y], "sparse conditioning Fourier formula")
        bound = sum(abs(c)*rare**sum(s) for s, c in coeff.items() if any(s))
        # The positive and negative parts maximize the unnormalized signed
        # discrepancy over Bob's events, certifying every event at this n.
        discrepancies = [(direct[y]-coeff[zero])*py[y] for y in ys]
        check(sum(discrepancies) == 0 and sum(max(d, 0) for d in discrepancies) <= bound,
              "all Bob-event sparse Fourier bounds")
    print("sparse ternary law: all 27 Bob words for three signed/indicator tests")


def mixture_test():
    fair = law(F(1, 4))
    for raw in (dict.fromkeys(S, F(1, 7)), {t: F(i+1, 28) for i, t in enumerate(S)}):
        lam = min(raw[t]/fair[t] for t in S)
        residual = {t: (raw[t]-lam*fair[t])/(1-lam) for t in S}
        check(min(residual.values()) == 0 and sum(residual.values()) == 1, "residual mixture law")
        for word in product(S, repeat=3):
            expanded = sum(prod(lam*fair[t] if pick else (1-lam)*residual[t]
                                for pick, t in zip(flags, word))
                           for flags in product(range(2), repeat=3))
            check(expanded == prod(raw[t] for t in word), "joint thinning law")
        r = F(11, 12)
        for n in range(1, 10):
            binomial = sum(comb(n, j)*lam**j*(1-lam)**(n-j)*r**j for j in range(n+1))
            check(binomial == (1-lam+lam*r)**n, "exponential mixture transfer")
    print("all 343 length-three words in each of two positive-law mixtures")


def interval_rigidity():
    # A small digit sphere gives the progression-free set for the finite
    # image test. Raw scores 0,1,2 have steps at most two at word length two.
    spheres = defaultdict(list)
    for digits in product(range(4), repeat=3):
        spheres[sum(a*a for a in digits)].append(sum(a*8**i for i, a in enumerate(digits)))
    sphere = set(max(spheres.values(), key=len))
    modulus = 2*8**3
    check(all(a == b or (2*b-a) % modulus not in sphere for a, b in product(sphere, repeat=2)),
          "digit-sphere progression test")
    slices = 0
    for width in range(1, 8):
        for target in range(width, 2*width+1):
            slices += 1
            support = tuple(t for t in product(range(width+1), repeat=3) if sum(t) == target)
            edges = set(support)
            check(all((x, target-width, width-x) in edges for x in range(width+1)),
                  "pair projection has a universal neighbor")
            y = min(target-width, width-1)
            for x in range(width):
                z = target-1-x-y
                check((x+1, y, z) in edges and (x, y+1, z) in edges,
                      "common-increment comparison")
            reflect = 2*target == 3*width
            rev = lambda t: tuple(width-x for x in t)
            orbits = sorted({min(t, rev(t)) if reflect else t for t in support})
            check(len(orbits) >= 3, "three score orbits")
            score = {t: min(2, orbits.index(min(t, rev(t)) if reflect else t)) for t in support}
            if width <= 2:
                ident = tuple(range(width+1))
                maps = set()
                options = tuple(product(range(width+1), repeat=width+1))
                for fs in product(options, repeat=3):
                    if all(tuple(f[x] for f, x in zip(fs, t)) in edges for t in support):
                        maps.add(fs)
                expected = {tuple((x,)*(width+1) for x in t) for t in support} | {(ident,)*3}
                if reflect:
                    expected.add((ident[::-1],)*3)
                check(maps == expected, "full endomorphism enumeration")
            if (width, target) in ((2, 2), (2, 3), (4, 6)):
                words = tuple(product(support, repeat=2))
                mass = Counter(sum(score[t] for t in w) for w in words)
                shift, total = max(((h, sum(v for s, v in mass.items() if (s-h) % modulus in sphere))
                                    for h in range(modulus)), key=lambda hv: hv[1])
                check(total*modulus >= len(sphere)*len(words), "density by translating")
                image_rows = {tuple(t for _ in support) for t in support}
                variable = {support}
                if reflect:
                    variable.add(tuple(rev(t) for t in support))
                for a, b in product(image_rows | variable, repeat=2):
                    if a in variable or b in variable:
                        check(any((score[t]+score[u]-shift) % modulus not in sphere
                                  for t, u in zip(a, b)), "translated layer has no live image")
    print("interval increment/score orbits on", slices,
          "slices; exhaustive endomorphisms through width 2 and three image tests")


def main():
    spectral_tests()
    parity_and_slices()
    eight_cycle_majority()
    sparse_fourier()
    mixture_test()
    interval_rigidity()


if __name__ == "__main__":
    main()
