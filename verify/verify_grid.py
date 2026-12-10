#!/usr/bin/env python3
"""Exact finite checks for the grid, collision and product theorems."""

import ast
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb
from pathlib import Path


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def check_syntax():
    source = Path(__file__).read_text(encoding="utf-8")
    require(not any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(source))),
            "unexpected assertion statement")


def grid_inequality():
    # All relations of arity four on independent bits. A side sample of two
    # bits gives the set {0}, {1}, or {0,1}, with multiplicities 1,1,2.
    vertices = tuple(product(range(2), repeat=4))
    hits = [0] * (1 << len(vertices))
    sides = (((0,), 1), ((1,), 1), ((0, 1), 2))
    for sample in product(sides, repeat=4):
        points = product(*(s[0] for s in sample))
        mask = sum(1 << vertices.index(t) for t in points)
        weight = 1
        for _, mult in sample:
            weight *= mult
        hits[mask] += weight
    for i in range(len(vertices)):
        bit = 1 << i
        for mask in range(len(hits)):
            if mask & bit:
                hits[mask] += hits[mask ^ bit]
    for mask, hit in enumerate(hits):
        density_num = bin(mask).count("1")
        require(hit * 16**16 >= 256 * density_num**16, "four-side Jensen")
    print("Four-side grids: all 65,536 bit relations.")


def cycle(t):
    return tuple(x - y for x, y in zip(t, t[1:] + t[:1]))


def collision_count():
    # For a binary center the exact failure probability is 2^(classes - rows).
    for colors in product(range(3), repeat=5):
        bad = sum(all(len({bits[i] for i, c in enumerate(colors) if c == a}) <= 1
                      for a in set(colors)) for bits in product(range(2), repeat=5))
        require(bad == 2**len(set(colors)), "binary collision count")
    for colors in product(range(2), repeat=5):
        bad = sum(all(len({labels[i] for i, c in enumerate(colors) if c == a}) < 3
                      for a in set(colors)) for labels in product(range(3), repeat=5))
        require(bad <= 3**len(set(colors)) * 2**5, "missing representative bound")
    for k in range(1, 7):
        length = 16*k
        bound = sum(comb(length, n) * 3**(length-n) *
                    Fraction(1, 2**max(0, n-k)) for n in range(length+1)) / 4**length
        require(bound <= 2**k * Fraction(7, 8)**length < 1, "averaged binary collision")
    print("Collision profiles: exhaustive two- and three-label tests; K=1 through 6.")


def quotient(a, b):
    inverse = tuple(b.index(i) for i in range(len(b)))
    return tuple(a[i] for i in inverse)


def graph_and_hypergraph():
    for k in range(3, 10):
        fibers = Counter(cycle(p) for p in product(range(2), repeat=k))
        require(len(fibers) == 2**k-1 and sorted(fibers.values()) == [1]*(2**k-2)+[2],
                "binary cycle fibers")
        whole = {t for t in product(range(-1, 2), repeat=k) if sum(t) == 0}
        require((set(fibers) == whole) == (k == 3), "cycle versus slice")
    graph_count = 0
    for size in range(2, 6):
        edges = tuple(combinations(range(size), 2))
        for mask in range(1, 1 << len(edges)):
            selected = [edge for i, edge in enumerate(edges) if mask & (1 << i)]
            reached = {0}
            for _ in range(size):
                for u, v in selected:
                    if u in reached or v in reached:
                        reached.update((u, v))
            if len(reached) != size:
                continue
            output = Counter(tuple(p[u]-p[v] for u, v in selected)
                             for p in product(range(2), repeat=size))
            require(len(output) == 2**size-1 and max(output.values()) == 2, "graph image")
            graph_count += 1

    # Noncommuting permutations of four points in image-list notation.
    identity = (0, 1, 2, 3)
    a, b = (0, 2, 3, 1), (1, 2, 0, 3)
    domain = (identity, a, b)
    require(tuple(a[i] for i in b) != tuple(b[i] for i in a), "commuting example")
    require(len({quotient(u, v) for u, v in permutations(domain, 2)}) == 6, "Sidon")
    edges = ((0, 1, 2), (1, 3, 4), (2, 3), (4, 0))
    output = Counter(tuple(tuple(quotient(row[v], row[e[-1]]) for v in e[:-1])
                           for e in edges) for row in product(domain, repeat=5))
    require(len(output) == 3**5-3+1 and max(output.values()) == 3, "nonabelian hypergraph")
    print("Binary connected labeled graphs through 5 vertices:", graph_count)
    print("Binary cycles through 9 edges; nonabelian hypergraph image:", len(output))


def multifiber_section():
    # Two different central letters. Check that every coarse local letter
    # has a single canonical slot on the complete box of four labels.
    edges = ((0, 1, 2), (1, 3), (2, 3), (3, 0))
    blocks = (0, 0, 1, 1)
    orderings = 0
    for indices in permutations(range(4)):
        inverse = {v: i for i, v in enumerate(indices)}
        fibers = Counter()
        local_slots = defaultdict(set)
        for row in product(range(4), repeat=4):
            questions = []
            for j, e in enumerate(edges):
                values = tuple(row[v] for v in e)
                labels = tuple(inverse[z] for z in values)
                if len(set(values)) == 1:
                    letter = ("constant", blocks[values[0]])
                    slot = ("diagonal", blocks[indices[labels[0]]])
                else:
                    letter = ("tuple", values)
                    slot = ("mixed", labels)
                questions.append(letter)
                local_slots[j, letter].add(slot)
            fibers[tuple(questions)] += 1
        require(all(len(s) == 1 for s in local_slots.values()), "multifiber section")
        require(Counter(fibers.values()) == {1: 252, 2: 2}, "two collapsed fibers")
        orderings += 1
    print("Two-fiber hypergraph: 254 questions, all", orderings, "row orderings.")


def canonical_slots(d):
    rows = tuple(product(range(d), repeat=3))
    types = tuple(map(cycle, rows))
    by_question = defaultdict(set)
    for indices in product(range(len(rows)), repeat=3):
        actual = tuple(rows[r][j] for j, r in enumerate(indices))
        slots = tuple(("diagonal", types[r]) if r == s else ("mixed", r, s)
                      for r, s in zip(indices, indices[1:] + indices[:1]))
        by_question[cycle(actual)].add(slots)
    return by_question


def check_canonical_obstruction():
    relation = canonical_slots(3)
    possible = {}
    for j, x in product(range(3), range(-2, 3)):
        domains = [{a[j] for a in acts} for t, acts in relation.items() if t[j] == x]
        possible[j, x] = set.intersection(*domains)
    require(possible[0, 1] == {("diagonal", (1, 0, -1)), ("diagonal", (1, -1, 0))},
            "forced slots for +1")
    viable = {t for t, acts in relation.items()
              if any(all(a[j] in possible[j, x] for j, x in enumerate(t)) for a in acts)}
    require(len(viable) == 7 and (1, 1, -2) not in viable, "canonical section failed to break")
    smaller = canonical_slots(2)
    # Constants indexed by the all-zero coarse triple; mixed slots use rows 000 and 111.
    i0, i1 = 0, 7
    by_letter = {0: ("diagonal", (0, 0, 0)), 1: ("mixed", i1, i0),
                 -1: ("mixed", i0, i1)}
    require(all(tuple(by_letter[x] for x in t) in a for t, a in smaller.items()),
            "binary canonical section")
    print("All-fiber canonical lift: section for S7; 12 of 19 ternary tests fail unary pruning.")


def component_slots(d):
    ports = [(width, shift, offset) for width in range(d+1)
             for shift in range(d-width+1) for offset in range(width+1)]
    result = defaultdict(set)
    for vertices in product(ports, repeat=3):
        edges = tuple(zip(vertices, vertices[1:] + vertices[:1]))
        t = tuple(a[1]+a[2]-b[1]-b[2] for a, b in edges)
        slots = tuple(("internal", a[0], a[2], b[2]) if a[:2] == b[:2]
                      else ("external", a, b) for a, b in edges)
        result[t].add(slots)
    return result


def sum_slots():
    seven = tuple(t for t in product(range(-1, 2), repeat=3) if sum(t) == 0)
    relation = defaultdict(set)
    for left, right in product(seven, repeat=2):
        t = tuple(x+y for x, y in zip(left, right))
        relation[t].add(tuple(zip(left, right)))
    require(len(relation) == 19, "binary-layer sum image")
    return relation


def parity_lift():
    # A local answer is an even vector indexed by the incident coarse triples.
    # Eliminate its last entry, then solve every lifted parity equation over F2.
    cases = (("diagonal S7", canonical_slots(2), False),
             ("diagonal P(5,6)", canonical_slots(3), True),
             ("component S7", component_slots(1), False),
             ("component P(5,6)", component_slots(2), True),
             ("two binary layers", sum_slots(), True))
    for name, relation, expected in cases:
        incident = defaultdict(list)
        for t in sorted(relation):
            for j, x in enumerate(t):
                incident[j, x].append(t)
        forms, pivots, equations = {}, {}, []
        next_bit = 0
        consistent = True
        for t in sorted(relation):
            for slots in sorted(relation[t]):
                row = 0
                for j, (x, slot) in enumerate(zip(t, slots)):
                    key = (j, slot)
                    if key not in forms:
                        tests = incident[j, x]
                        bits = [1 << i for i in range(next_bit, next_bit + len(tests)-1)]
                        next_bit += len(bits)
                        forms[key] = dict(zip(tests, bits + [sum(bits)]))
                    row ^= forms[key][t]
                rhs = int(t == (0, 0, 0))
                equations.append((row, rhs))
                while row:
                    p = row.bit_length()-1
                    if p not in pivots:
                        pivots[p] = row, rhs
                        break
                    other, bit = pivots[p]
                    row ^= other
                    rhs ^= bit
                if not row and rhs:
                    consistent = False
                    break
            if not consistent:
                break
        require(consistent == expected, "unexpected parity feasibility on canonical lift")
        if consistent:
            solution = 0
            for p in sorted(pivots):
                row, rhs = pivots[p]
                if (bin(row & solution).count("1") % 2) ^ rhs:
                    solution |= 1 << p
            require(all(bin(row & solution).count("1") % 2 == rhs for row, rhs in equations),
                    "reconstructed parity assignment")
            # Independently decode every player-slot answer vector and replay every
            # refined play directly against the original incidence-parity acceptance rule.
            decoded = {}
            for key, local in forms.items():
                vec = {t_inc: bin(row & solution).count("1") % 2 for t_inc, row in local.items()}
                require(sum(vec.values()) % 2 == 0, "odd decoded local certificate")
                decoded[key] = vec
            replayed = 0
            for t, slot_set in relation.items():
                target = int(t == (0, 0, 0))
                for slots in slot_set:
                    parity_sum = (decoded[0, slots[0]][t]
                                  ^ decoded[1, slots[1]][t]
                                  ^ decoded[2, slots[2]][t])
                    require(parity_sum == target, "independent decoded parity replay failed")
                    replayed += 1
            require(replayed == len(equations), "replayed play count mismatch")
            print(name + " parity witness:", len(equations), "equations,",
                  next_bit, "unknowns, rank", len(pivots), "over F2; decoded replay:", replayed, "plays.")


def triangle_product_maps():
    # Test separated integer potentials against every input of a binary
    # and a ternary collapsed-diagonal triangle. Include all normalized
    # potential ranges and output translations compatible with target width.
    def triangle_vertices(n):
        return tuple(product(range(n), repeat=3))
    def contributions(points, potential):
        return {cycle(tuple(potential[x] for x in v)) for v in points}
    first, second = triangle_vertices(2), triangle_vertices(3)
    seven_sum = set(sum_slots())
    full = 0
    for a in product(range(3), repeat=2):
        if min(a):
            continue
        for b in product(range(3), repeat=3):
            if min(b) or max(a)+max(b) > 2:
                continue
            radius = max(a)+max(b)
            differences = {tuple(x+y for x, y in zip(t, u))
                           for t, u in product(contributions(first, a), contributions(second, b))}
            require(max(t[0] for t in differences)-min(t[0] for t in differences) == 2*radius,
                    "nonadditive unary width")
            if differences == seven_sum:
                full += 1
                require((max(a), max(b)) == (1, 1) or set(b) == {0, 1, 2},
                        "unclassified surjective layered map")
            for c in (4, 5):
                target = {t for t in product(range(4), repeat=3) if sum(t) == c}
                for shifts in product(range(radius, 4-radius), repeat=3):
                    if sum(shifts) == c:
                        image = {tuple(z+s for z, s in zip(t, shifts)) for t in differences}
                        require(image < target, "surjective map to odd active width")
    require(full > 0, "untested full central images")
    print("Two- and three-label triangle potentials:", full, "full central images; odd width excluded.")


def conditional_and_product():
    # Dependence on another coordinate in both core and auxiliary questions.
    # The auxiliary consists of two independent bits, sampled in a 2x2 grid.
    # Duplicate the grid, conditioned on the two diagonal XOR words. Check the
    # Jensen chain exactly with a two-round core and a coupled winning relation.
    columns = tuple(product(range(2), repeat=4))
    bits = tuple(product(range(2), repeat=2))
    def projections(col):
        a, b, c, d = col
        return (a ^ c, a ^ d, b ^ c, b ^ d)
    counts = Counter()
    for core in bits:
        hits = defaultdict(Counter)
        win_count = single = 0
        for left, right in product(columns, repeat=2):
            grids = projections(left), projections(right)
            words = tuple(zip(*grids))
            def wins(w):
                return (w[0] ^ core[1]) + (w[1] ^ core[0]) <= 1
            all_win = all(map(wins, words))
            single += wins(words[0])
            win_count += all_win
            hits[words[0], words[3]][all_win] += 1
        p = Fraction(single, 256)
        grid = Fraction(win_count, 256)
        clone = sum(Fraction(h[True]**2, 256*sum(h.values())) for h in hits.values())
        require(clone >= grid**2 and grid >= p**4, "coupled grid/re-exposure Jensen")
        counts["single"] += p / 4
        counts["grid"] += grid / 4
        counts["clone"] += clone / 4
    require(counts["clone"] >= counts["single"]**8, "unconditional product lower bound")

    # Vectors stand for the responses at BOTH possible core letters, with all
    # other players' central answers fixed. Off-center vectors remain arbitrary.
    checked = 0
    for tags in product(range(4), repeat=5):
        a, b = next((a, b) for a, b in combinations(range(5), 2) if tags[a] == tags[b])
        for orientation in (0, 1):
            completion = [0]*5
            completion[a], completion[b] = orientation, 1-orientation
            observed = defaultdict(set)
            for idx in product((a, b), repeat=3):
                q = cycle(tuple(completion[h] for h in idx))
                for j, (r, s) in enumerate(zip(idx, idx[1:] + idx[:1])):
                    vector = tags[r] if r == s else (r + 2*s + j) % 4
                    observed[j, q[j]].add(vector)
            require(len(observed) == 9 and all(len(v) == 1 for v in observed.values()),
                    "core-vector table extraction after conditional copies")
            checked += 1
    print("Two-round coupled sampling (single, grid, duplicate):",
          counts["single"], counts["grid"], counts["clone"])
    print("Conditional-copy extractions with two-entry core vectors:", checked)


def main():
    check_syntax()
    grid_inequality()
    collision_count()
    graph_and_hypergraph()
    multifiber_section()
    check_canonical_obstruction()
    parity_lift()
    triangle_product_maps()
    conditional_and_product()


if __name__ == "__main__":
    main()
