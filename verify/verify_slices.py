#!/usr/bin/env python3
"""Finite falsifications and exact checks on integer-sum supports."""

import ast
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def pairs(v):
    return tuple(zip(v, v[1:] + v[:1]))


def differences(v):
    return tuple(a-b for a, b in pairs(v))


def fibers(d):
    result = defaultdict(list)
    for v in product(range(d+1), repeat=3):
        result[differences(v)].append(v)
    return result


def endpoints():
    lifts = fibers(2)
    require(Counter(map(len, lifts.values())) == {1: 12, 2: 6, 3: 1}, "ternary fibers")
    allowed = {q: {tuple(p if qj else None for p, qj in zip(pairs(v), q))
                   for v in vertices} for q, vertices in lifts.items()}
    options = {x: (tuple((u, v) for u, v in product(range(3), repeat=2) if u-v == x)
                   if x else (None,)) for x in range(-2, 3)}
    tables = [dict(zip(options, a)) for a in product(*options.values())]
    scores = [sum(tuple(f[x] for f, x in zip(profile, q)) in answers
                  for q, answers in allowed.items()) for profile in product(tables, repeat=3)]
    require(len(scores) == 64 and max(scores) == 13, "true coarse optimum")
    marginal = max(sum(any(a[0] == f[q[0]] for a in acts) for q, acts in allowed.items())
                   for f in tables)
    require(marginal == 17, "one-player feasibility")
    # Cartesian posterior at two rounds, arbitrary dependence of Alice on her full word.
    two = 0
    for x, y in product(options, repeat=2):
        tests = [(q, r) for q, r in product(allowed, repeat=2) if (q[0], r[0]) == (x, y)]
        two += max(sum(any(a[0] == c for a in allowed[q]) and any(a[0] == e for a in allowed[r])
                       for q, r in tests) for c, e in product(options[x], options[y]))
    require(two == 17**2, "two-round projection optimum")

    lo, hi = lifts[(1, 0, -1)]
    support = {differences((p[0], p[1], w)) for p in (lo, hi) for w in (0, 2)}
    hard = ((1, 1, -2), (1, -2, 1))
    require(set(hard) <= support, "noncentral collision missing extreme tests")
    require(set.intersection(*[{a[0] for a in allowed[t]} for t in hard]) == set(),
            "no first-player contradiction")
    print("Endpoint game: 64 tables, 13/19; Alice's feasibility 17/19, two rounds 289/361.")


def exposure_fibers():
    shifts = tuple(product(range(3), repeat=3))
    target = (0, 1, 2)
    observations = ((1, 0), (2, 1), (0, 2))
    sizes = []
    for prefix in range(4):
        edges = observations[:prefix]
        def obs(v):
            return tuple(v[a]-v[b] for a, b in edges)
        sizes.append(sum(obs(v) == obs(target) for v in shifts))
    require(sizes == [27, 6, 1, 1], "mixed transcripts did not leak the shifts")
    # Two disjoint length-one windows: each has an independent offset. Sharing
    # the upper endpoint of the first and the lower endpoint of the second fixes both.
    disjoint = [(a, b) for a, b in product(range(2), repeat=2)]
    glued = [(a, b) for a, b in disjoint if a+1 == b]
    require(len(disjoint) == 4 and glued == [(0, 1)], "glued-window posterior")
    print("Central shift assignments after successive views:", *sizes, "; glued windows: 1 of 4.")


def word_ramsey_counterexample():
    # Four-coordinate legal words. Repeating the three row types gives any
    # desired sample size containing all levels.
    words = [(t,) + tuple(int(t == a) for a in range(3)) for t in range(3)]
    local = {}
    for r, s in product(range(3), repeat=2):
        word = tuple(x-y for x, y in zip(words[r], words[s]))
        answers = tuple((u, v) if u != v else None for u, v in zip(words[r], words[s]))
        require(word not in local or local[word] == answers, "illegal use of a latent vertex")
        local[word] = answers
    allowed = {t: {tuple(e if x else None for e, x in zip(pairs(v), t)) for v in vs}
               for t, vs in fibers(2).items()}
    for row in product(range(3), repeat=3):
        local_words = tuple(tuple(x-y for x, y in zip(words[a], words[b])) for a, b in pairs(row))
        for t, a in zip(zip(*local_words), zip(*(local[w] for w in local_words))):
            require(a in allowed[t], "word grid lost an endpoint test")
    unit_answers = {ans[0] for w, ans in local.items() if w[0] == 1}
    require(unit_answers == {(1, 0), (2, 1)}, "missing incompatible off-diagonal colors")
    print("Genuine four-round strategy: all 27 mixed plays win, +1 has two required colors.")


PARTITIONS = ((0, 1, 2), (0, 0, 1), (0, 1, 0), (1, 0, 0), (0, 0, 0))


def interval_answer(v, partition, bounds):
    answers = []
    for j, (x, y) in enumerate(pairs(v)):
        h, k = partition[j], partition[(j+1) % 3]
        if h == k:
            low, high = bounds[h]
            answers.append(("I", high-low, x-low, y-low))
        else:
            answers.append(("R", x, y))
    return tuple(answers)


def width_game(d):
    accepted = defaultdict(set)
    for v in product(range(d+1), repeat=3):
        for partition in PARTITIONS:
            labels = sorted(set(partition))
            intervals = []
            for h in labels:
                points = [x for x, c in zip(v, partition) if c == h]
                intervals.append(tuple((a, b) for a in range(min(points)+1)
                                       for b in range(max(points), d+1)))
            for bounds in product(*intervals):
                accepted[differences(v)].add(interval_answer(v, partition, dict(zip(labels, bounds))))
    return accepted


def prune(game):
    domains = defaultdict(set)
    for t, responses in game.items():
        for a in responses:
            for j, x in enumerate(t):
                domains[j, x].add(a[j])
    rounds = 0
    while True:
        surviving = {t: [a for a in responses
                         if all(v in domains[j, x] for j, (x, v) in enumerate(zip(t, a)))]
                     for t, responses in game.items()}
        if not all(surviving.values()):
            return rounds
        updated = {key: values.copy() for key, values in domains.items()}
        for t, responses in surviving.items():
            for j, x in enumerate(t):
                updated[j, x].intersection_update(a[j] for a in responses)
        if updated == domains:
            return None
        domains = updated
        rounds += 1


def check_width_games():
    for d in range(2, 6):
        game = width_game(d)
        require(len(game) == 3*d*(d+1)+1, "central slice size")
        for j, x in product(range(3), range(1, d)):
            possible = set.intersection(*[{a[j] for a in acts}
                                           for t, acts in game.items() if t[j] == x])
            require(possible == {("I", x, x, 0)}, "interior width forced incorrectly")
        extreme = game[1, d-1, -d]
        require(not any(a[0] == ("I", 1, 1, 0) and a[1] == ("I", d-1, d-1, 0)
                        for a in extreme), "two adjacent short intervals fit both endpoints")
        require(prune(game) == 1, "interval game survived domain pruning")
    print("Interval-component predicates: forced widths and incompatible boundary, radii 2 to 5.")


def check_diagrams():
    # Test arbitrary overlapping revelations, including intra-side revelations.
    # Two U indices plus V,W suffice to see all 64 graphs on four vertices.
    game = width_game(2)
    vertices = range(4)
    edges = tuple(combinations(vertices, 2))
    samples = tuple(product(range(3), repeat=4))
    checks = 0
    for mask in range(1 << len(edges)):
        exposed = [e for i, e in enumerate(edges) if mask & (1 << i)]
        component = list(vertices)
        for u, v in exposed:
            old, new = component[v], component[u]
            component = [new if c == old else c for c in component]
        transcripts = {}
        for s in samples:
            views = tuple(s[u]-s[v] for u, v in exposed)
            bounds = {}
            for h in set(component):
                points = [x for x, c in zip(s, component) if c == h]
                bounds[h] = (min(points), max(points))
            normalized = tuple((bounds[h][1]-bounds[h][0], x-bounds[h][0])
                               for x, h in zip(s, component))
            require(views not in transcripts or normalized == transcripts[views],
                    "observed component normalization leaked a shift")
            transcripts[views] = normalized
            for ids in ((0, 2, 3), (1, 2, 3)):
                v = tuple(s[i] for i in ids)
                flags = tuple(component[i] for i in ids)
                answer = interval_answer(v, flags, bounds)
                require(answer in game[differences(v)], "overlapping-view obstruction")
                checks += 1
    print("Arbitrary revealed difference graphs on four vertices: 64 graphs,", checks, "plays.")


def full_slice(m, c):
    return tuple(t for t in product(range(m), repeat=3) if sum(t) == c)


def nested_rectangles():
    for m, c, offset in ((5, 6, 2), (4, 4, 0), (4, 5, 0)):
        support = {tuple(z-offset for z in t) for t in full_slice(m, c)}
        total = c-3*offset
        neighbors, law = defaultdict(list), defaultdict(Counter)
        for x, y, _ in support:
            neighbors[x].append(y)
        for x, ys in neighbors.items():
            for a, b in product(ys, repeat=2):
                law[a, b][x] += Fraction(1, len(support)*len(ys))
        images = Counter()
        for (a, b), weights in law.items():
            mass = sum(weights.values())
            for x, u in product(weights, repeat=2):
                image = frozenset((v, y, total-v-y) for v in (x, u) for y in (a, b))
                images[image] += weights[x]*weights[u]/mass
        require(sum(images.values()) == 1, "nested rectangle mass")
        for t in support:
            for event in ({t}, support-{t}, {q for q in support if q[0] == t[0] or q[2] == t[2]}):
                p = sum(mass for image, mass in images.items() if image <= event)
                require(p >= Fraction(len(event), len(support))**4, "nested Jensen")
        if m == 5:
            weights = law[1, -2]
            mass = sum(weights.values())
            require(mass == Fraction(9, 380) and weights[1]/mass == Fraction(5, 9)
                    and mass*(1-(weights[0]/mass)**2) == Fraction(13, 684),
                    "two-stage endpoint collision")
        print("Nested rectangle images for P(%d,%d):" % (m, c), len(images))


def endomorphisms(m, c):
    # The first two maps force the third, or prove inconsistent in its fiber.
    support = full_slice(m, c)
    maps = tuple(product(range(m), repeat=m))
    valid = set()
    for f, g in product(maps, repeat=2):
        h = [None]*m
        for x, y, z in support:
            w = c-f[x]-g[y]
            if w < 0 or w >= m or (h[z] is not None and h[z] != w):
                break
            h[z] = w
        else:
            valid.add((f, g, tuple(h)))
    return valid


def connected(support):
    nodes = {(j, x) for t in support for j, x in enumerate(t)}
    reached = {min(nodes)}
    for _ in nodes:
        for t in support:
            edge = {(j, x) for j, x in enumerate(t)}
            if reached & edge:
                reached.update(edge)
    return reached == nodes


def parity_deletions(support, odd_target=None):
    # A spanning tree realizes any even total demand over F2. Use the specified
    # odd_target (e.g. the center (2,2,2) on P(5,6)) as the designated odd test,
    # and read back every incident sum on the original graph.
    graph = defaultdict(set)
    for t in support:
        edge = ("test", t)
        for j, x in enumerate(t):
            local = (j, x)
            graph[edge].add(local)
            graph[local].add(edge)
    root = ("test", odd_target if odd_target is not None else support[0])
    require(root in graph, "odd target not in support")
    order, parent = [root], {root: None}
    for v in order:
        for w in graph[v]:
            if w not in parent:
                parent[w] = v
                order.append(w)
    require(len(order) == len(graph), "disconnected incidence graph")
    for t in support:
        demand = {v: int(v == root) ^ int(v == ("test", t)) for v in order}
        remaining, actual = demand.copy(), dict.fromkeys(order, 0)
        for v in reversed(order[1:]):
            if remaining[v]:
                w = parent[v]
                actual[v] ^= 1
                actual[w] ^= 1
                remaining[w] ^= 1
        require(actual == demand, "parity deletion witness")


def slice_and_flags():
    for m, c in ((3, 3), (4, 4), (4, 5)):
        support = full_slice(m, c)
        expected = {tuple((x,)*m for x in t) for t in support}
        expected.add((tuple(range(m)),)*3)
        if c*2 == 3*(m-1):
            expected.add((tuple(reversed(range(m))),)*3)
        require(endomorphisms(m, c) == expected, "endomorphism list")
    for k in range(1, 4):
        potentials = tuple(product(range(k+1), repeat=3))
        image = {differences(v) for v in potentials}
        require(image == {tuple(x-k for x in t) for t in full_slice(2*k+1, 3*k)},
                "balanced triangle coverage")
    for m, c in ((4, 4), (4, 5), (5, 6)):
        support = full_slice(m, c)
        size = len(support)
        require(size == (19 if m == 5 else 12) and connected(support), "flag connectivity")
        parity_deletions(support, odd_target=(2, 2, 2) if (m, c) == (5, 6) else None)
        require(all(sum(t != omitted for t in support) == size-1 for omitted in support),
                "every deletion flag")
        # Both players may use their entire words. Check the two branch bounds
        # (including the p=2 Cauchy-Schwarz marginal diagnostic) on nine two-round flag words.
        flags = support[:3]
        chosen = [Counter(), Counter()]
        agree, win, fixed = Counter(), Counter(), Counter()
        labels = tuple(product(flags, repeat=2))
        for t, u in product(support, repeat=2):
            outputs = [tuple(flags[(v[j]+(2*j+1)*w[j]) % 3] for v, w in ((t, u), (u, t)))
                       for j in range(2)]
            for j, out in enumerate(outputs):
                chosen[j][out] += 1
            if outputs[0] == outputs[1]:
                out = outputs[0]
                agree[out] += 1
                win[out] += int(out[0] != t and out[1] != u)
            for out in labels:
                fixed[out] += int(out[0] != t and out[1] != u)
        for out in labels:
            require(fixed[out] == (size-1)**2 and win[out] <= min(fixed[out], agree[out]),
                    "common-flag branch bound")
            require(agree[out]**2 <= chosen[0][out]*chosen[1][out], "p=2 agreement marginals")
    print("Endomorphism counts 9, 13, 13; both asymmetric slices have 12 points.")
    print("Deletion flags (center-rooted on P(5,6)) and p=2 whole-word agreement diagnostics: P(4,4), P(4,5), P(5,6).")


def main():
    source = Path(__file__).read_text(encoding="utf-8")
    require(not any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(source))),
            "unexpected assertion statement")
    endpoints()
    exposure_fibers()
    word_ramsey_counterexample()
    check_width_games()
    check_diagrams()
    nested_rectangles()
    slice_and_flags()


if __name__ == "__main__":
    main()
