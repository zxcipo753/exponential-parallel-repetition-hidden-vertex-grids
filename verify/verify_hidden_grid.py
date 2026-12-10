#!/usr/bin/env python3
"""Finite exact checks for the hidden-bit grid proof. No dependencies."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb


def check(condition, description):
    if not condition:
        raise RuntimeError(description)


BITS = tuple(product(range(2), repeat=3))
SEVEN = tuple(t for t in product(range(3), repeat=3) if sum(t) == 3)
CENTER = (1, 1, 1)


def edges(vertices):
    return tuple((vertices[j], vertices[(j + 1) % 3]) for j in range(3))


def differences(vertices, offset=1):
    return tuple(offset + a - b for a, b in edges(vertices))


def legal(encoding, questions, answers):
    return answers in encoding[questions]


def certificate_games():
    endpoint = defaultdict(set)
    onehot = defaultdict(set)
    for vertices in BITS:
        endpoint[differences(vertices)].add(edges(vertices))
    for first, second in product(range(3), repeat=2):
        answers = tuple((int(j == first), int(j == second)) for j in range(3))
        onehot[tuple(1 + a - b for a, b in answers)].add(answers)
    return endpoint, onehot


def coarse_value(game, occurrences):
    # Invalid local certificates never help. At 0 and 2 there is a unique
    # valid local answer. The only remaining decisions are the three diagonals.
    weights = Counter(occurrences)
    best = 0
    winning_sets = []
    for choices in BITS:
        wins = set()
        for t in SEVEN:
            answers = tuple(((0, 1), (choices[j],) * 2, (1, 0))[x]
                            for j, x in enumerate(t))
            if legal(game, t, answers):
                wins.add(t)
        winning_sets.append(wins)
        best = max(best, sum(weights[t] for t in wins))
    return Fraction(best, sum(weights.values())), winning_sets


def triangle_lift_value(game):
    # A player distinguishes 00 and 11 even though both have coarse symbol 1.
    best = 0
    for choices in product(range(2), repeat=6):
        score = 0
        for v in BITS:
            answers = tuple((choices[2*j+a],) * 2 if a == b else (a, b)
                            for j, (a, b) in enumerate(edges(v)))
            score += legal(game, differences(v), answers)
        best = max(best, score)
    return Fraction(best, 8)


def onehot_lift_value(game):
    draws = []
    for r, s in product(range(3), repeat=2):
        pairs = tuple((int(j == r), int(j == s)) for j in range(3))
        draws.append((tuple(1 + a - b for a, b in pairs), pairs))
    scores = []
    for choices in product(range(2), repeat=6):
        score = 0
        for t, pairs in draws:
            answers = tuple((choices[2*j+a],) * 2 if a == b else (a, b)
                            for j, (a, b) in enumerate(pairs))
            score += legal(game, t, answers)
        scores.append(score)
    return Fraction(max(scores), 9), [t for t, _ in draws]


def check_games():
    endpoint, onehot = certificate_games()
    triangle_draws = [differences(v) for v in BITS]
    for game, expected in ((endpoint, Fraction(4, 7)), (onehot, Fraction(6, 7))):
        value, winners = coarse_value(game, SEVEN)
        check(value == expected, "uniform certificate game")
        lifted, draws = onehot_lift_value(game)
        row = (value, coarse_value(game, triangle_draws)[0], coarse_value(game, draws)[0],
               triangle_lift_value(game), lifted)
        expected_row = ((Fraction(4, 7), Fraction(5, 8), Fraction(2, 3), 1, Fraction(2, 3))
                        if game is endpoint else
                        (Fraction(6, 7), Fraction(3, 4), Fraction(7, 9), Fraction(3, 4), 1))
        check(row == expected_row, "all five base and exposed values")
        print("base uniform / triangle law / convolution / exposed triangle / exposed one-hot:", *row)
        if game is onehot:
            for box in product(combinations(range(3), 2), repeat=3):
                sub = {t for t in SEVEN if all(x in side for x, side in zip(t, box))}
                check(any(sub <= win for win in winners), "binary box")


def two_round_values(game):
    # Fix the first two players' tables. Charlie optimizes separately at each
    # local word. Outer letters have forced certificates in both games.
    letters = (((0, 1),), ((0, 0), (1, 1)), ((1, 0),))
    words = tuple(product(range(3), repeat=2))
    options = [tuple(product(letters[x], letters[y])) for x, y in words]
    strategies = tuple(product(*(range(len(o)) for o in options)))
    check(len(strategies) == 64, "complete two-round local strategy set")
    tests = []
    for t, s in product(SEVEN, repeat=2):
        x, y, z = (words.index(w) for w in zip(t, s))
        replies = [[tuple(k for k, c in enumerate(options[z])
                          if legal(game, t, (a[0], b[0], c[0])) and
                          legal(game, s, (a[1], b[1], c[1])))
                    for b in options[y]] for a in options[x]]
        tests.append((x, y, z, int(t == CENTER) + int(s == CENTER), replies))

    @lru_cache(None)
    def scores(histogram):
        # Three counts, each at most 49, packed in base 64.
        counts = [(histogram >> (6*i)) % 64 for i in range(3)]
        return tuple(sum(c*weight**i for i, c in enumerate(counts)) for weight in (1, 2, 3))

    optimum = [0, 0, 0]
    for alice, bob in product(strategies, repeat=2):
        hist = [[0]*len(o) for o in options]
        for x, y, z, centers, replies in tests:
            for k in replies[alice[x]][bob[y]]:
                hist[z][k] += 1 << (6*centers)
        total = [0, 0, 0]
        for row in hist:
            local = tuple(scores(code) for code in row)
            for j, choices in enumerate(zip(*local)):
                total[j] += max(choices)
        optimum = list(map(max, zip(optimum, total)))
    return tuple(Fraction(best, mass**2) for best, mass in zip(optimum, (7, 8, 9)))


def box_count(subset, side):
    # Each side supplies two ordered samples from an alphabet of size 'side'.
    pairs = tuple(product(range(side), repeat=2))
    return sum(all(t in subset for t in product(x, y, z))
               for x, y, z in product(pairs, repeat=3))


def check_jensen():
    smallest = Fraction(1)
    for mask in range(1 << len(BITS)):
        subset = {v for j, v in enumerate(BITS) if mask & (1 << j)}
        delta = Fraction(len(subset), 8)
        box = Fraction(box_count(subset, 2), 64)
        check(box >= delta ** 8, "complete tripartite grid lower bound")
        if 0 < delta < 1:
            smallest = min(smallest, box - delta ** 8)
    print("Jensen tested on all 256 bit relations; minimum nontrivial slack", smallest)


def extraction_test():
    count = 0
    for labels in permutations(range(2)):
        # Bit-color arrays on the actual lifted local edges, including every
        # possible off-diagonal answer. Equal diagonals are the only constraint.
        for answers in product(range(2), repeat=9):
            tables = tuple(answers[3*j:3*j+3] for j in range(3))
            by_question = defaultdict(set)
            for indices in BITS:
                latent = tuple(labels[r] for r in indices)
                raw_answers = []
                for j, (r, s) in enumerate(edges(indices)):
                    slot = 1 if r == s else (0 if (r, s) == (0, 1) else 2)
                    raw_answers.append(tables[j][slot])
                t = differences(latent)
                for j, x in enumerate(t):
                    by_question[j, x].add(raw_answers[j])
            check(len(by_question) == 9 and all(len(a) == 1 for a in by_question.values()),
                  "extracted tables must be unary in the coarse question")
            count += 1
    print("all binary-colored extractions, both orientations:", count)


def word_strategy(player, word, coordinate, salt):
    # The answer at either coordinate can depend on the other coordinate.
    x = word[coordinate]
    middle = (word[1 - coordinate] + player + coordinate + salt) % 2
    return ((0, 1), (middle, middle), (1, 0))[x]


def check_word_strategies():
    words = tuple(product(range(2), repeat=2))
    trials = 0
    for game, salt in product(certificate_games(), range(2)):
        wins = set()
        central_colors = {}
        for indices in product(range(4), repeat=3):
            latent = [words[j] for j in indices]
            questions = tuple(differences(v) for v in zip(*latent))
            local_words = tuple(zip(*questions))
            outputs = [tuple(word_strategy(j, w, i, salt) for j, w in enumerate(local_words))
                       for i in range(2)]
            if all(legal(game, t, a) for t, a in zip(questions, outputs)):
                wins.add(indices)
            central_colors[indices] = [
                (outputs[i], latent[0][i]) if t == CENTER else None
                for i, t in enumerate(questions)]
        count = 0
        excluded = 0
        for a, b, c in product(product(range(4), repeat=2), repeat=3):
            diagonal = [central_colors[a[r], b[r], c[r]] for r in range(2)]
            conflict = any(x and y and x[0] == y[0] and x[1] != y[1]
                           for x, y in zip(*diagonal))
            all_win = all(t in wins for t in product(a, b, c))
            check(not (all_win and conflict), "whole-word strategy bypassed extraction")
            count += all_win
            excluded += conflict
            trials += 1
        check(excluded > 0 and count == box_count(wins, 4), "nonvacuous grid test")
        check(Fraction(count, 4**6) >= Fraction(len(wins), 4**3)**8, "word-grid Jensen")
    print("two-round endpoint grids on both imperfect games:", trials)


def check_conditional_masks():
    n = 3
    histogram = defaultdict(Counter)
    for latent_columns in product(BITS, repeat=n):
        coarse = tuple(differences(v) for v in latent_columns)
        hidden = tuple(v[0] for v, t in zip(latent_columns, coarse) if t == CENTER)
        histogram[coarse][hidden] += 1
    for coarse, counts in histogram.items():
        expected = Counter(product(range(2), repeat=coarse.count(CENTER)))
        check(counts == expected, "conditional transcript has independent fair hidden bits")
    check(len(histogram) == 7**n, "missing diagonal transcript")
    # Arbitrarily color a central row. For an answer class of size h, all h
    # bits must agree to avoid an opposite-bit pair in that class.
    for colors in product(range(3), repeat=5):
        survivors = sum(all(colors[r] != colors[s] or bits[r] == bits[s]
                            for r, s in combinations(range(5), 2))
                        for bits in product(range(2), repeat=5))
        check(survivors == 2 ** len(set(colors)), "adaptive color collision")
    for k in (1, 2, 3, 8, 64):
        size = 16*k
        small = Fraction(sum(comb(size, j)*3**(size-j) for j in range(k+1)), 4**size)
        check(small <= Fraction(1, 3*k), "binomial Chebyshev bound")
    print("masked-word fibers:", len(histogram), "; conditional colorings:", 3**5)


def adaptive_pair_test():
    # The chosen pair at i uses tags that read the other coordinate. Test the
    # joint survival probability by enumerating the original independent bits.
    latent_types = []
    for first, second in product(BITS, repeat=2):
        coarse = (differences(first), differences(second))
        tags = tuple((coarse[1-i][0] == 1) if coarse[i] == CENTER else None
                     for i in range(2))
        latent_types.append((tags, (first[0], second[0])))
    survivors = 0
    predicted_quarters = 0
    pair_choices = set()
    for sample in product(latent_types, repeat=3):
        trials = 0
        survives = True
        for i in range(2):
            for r, s in ((0, 1), (0, 2), (1, 2)):
                label = sample[r][0][i]
                if label is not None and label == sample[s][0][i]:
                    pair_choices.add((r, s))
                    trials += 1
                    survives = survives and (sample[r][1][i] == sample[s][1][i])
                    break
        survivors += survives
        predicted_quarters += 4 >> trials
    check(4*survivors == predicted_quarters and len(pair_choices) == 3,
          "joint mask law for adaptively chosen full-transcript pairs")
    print("adaptive-pair survival at two coordinates:", Fraction(survivors, 64**3))


def check_incidence_game():
    # Fix the odd prescription at the center. Verify each edge deletion has a
    # global even response at each vertex using a spanning tree parity solver.
    adj = defaultdict(set)
    for i, t in enumerate(SEVEN):
        for j, x in enumerate(t):
            a, b = ("t", i), ("x", j, x)
            adj[a].add(b)
            adj[b].add(a)
    root = ("t", 0)
    parent = {root: None}
    order = [root]
    for v in order:
        for u in adj[v]:
            if u not in parent:
                parent[u] = v
                order.append(u)
    check(len(order) == 16, "incidence connectivity")
    for omit in range(7):
        parity = {v: int(v == ("t", SEVEN.index(CENTER))) ^ int(v == ("t", omit))
                  for v in adj}
        residual = parity.copy()
        selected = set()
        for v in reversed(order[1:]):
            if residual[v]:
                u = parent[v]
                selected.add(frozenset((u, v)))
                residual[u] ^= 1
        for v in adj:
            actual = sum(frozenset((u, v)) in selected for u in adj[v]) % 2
            check(actual == parity[v], "incidence witness on a proper restriction")
    print("all seven deletion witnesses for the incidence-parity game")


def check_larger_supports():
    sidon = (0, 1, 3)
    seen = defaultdict(set)
    for a, b in product(sidon, repeat=2):
        seen[a-b].add((a, b))
    check(all(len(pairs) == 1 for x, pairs in seen.items() if x), "Sidon differences")
    support = {differences(v, 3) for v in product(sidon, repeat=3)}
    check(len(support) == 25 and len({t[0] for t in support}) == 7, "25-triple example")
    for perm in permutations(sidon):
        slots = defaultdict(set)
        for idx in product(range(3), repeat=3):
            t = differences(tuple(perm[r] for r in idx), 3)
            for j, (r, s) in enumerate(edges(idx)):
                slots[j, t[j]].add("diagonal" if r == s else (r, s))
        check(all(len(s) == 1 for s in slots.values()), "three-label extraction")
    for d in range(1, 6):
        generated = {differences(v, d) for v in product(range(d+1), repeat=3)}
        interval = {t for t in product(range(2*d+1), repeat=3) if sum(t) == 3*d}
        check(generated == interval, "interval endpoint representation")
    # Nonzero endpoint certificates on {-2,-1,0,1,2}; the diagonal is erased.
    allowed = defaultdict(set)
    for v in product(range(3), repeat=3):
        t = differences(v, 0)
        allowed[t].add(tuple(pair if x else None for x, pair in zip(t, edges(v))))
    choices = {x: [(a, b) for a, b in product(range(3), repeat=2) if a-b == x]
               if x else [None] for x in range(-2, 3)}
    actions = [dict(zip(choices, v)) for v in product(*choices.values())]
    best = max(sum(tuple(f[x] for f, x in zip(fs, t)) in certificates
                   for t, certificates in allowed.items()) for fs in product(actions, repeat=3))
    check(len(allowed) == 19 and best == 13, "nonzero-difference ambiguity")
    opposite = [allowed[t] for t in ((1, 1, -2), (1, -2, 1))]
    check({a[0] for a in opposite[0]}.isdisjoint(a[0] for a in opposite[1]),
          "two equiprobable questions require distinct first answers")
    print("Sidon support 25, balanced intervals through radius 5, erased-diagonal game", Fraction(best, 19))


def check_cycle_sampler():
    # Bits 2e and 2e+1 encode the two third-party choices at edge {e,e+1}
    # in the cyclic numbering. Weight 3072 clears all bridge denominators.
    mass_unit = 3072
    hit = [0]*(1 << 16)
    identity = 0
    for start in (0, 2, 4, 6):
        paths = []
        for steps in product((-1, 1), repeat=4):
            path = [start]
            for step in steps:
                path.append((path[-1]+step) % 8)
            paths.append(path)
        for walk in paths:
            alternatives = [p for p in paths if p[-1] == walk[-1]]
            denominator = 4*16*len(alternatives)*4
            check(mass_unit % denominator == 0, "cycle normalization")
            for bridge, bit_map in product(alternatives, product(range(2), repeat=2)):
                mapping = walk + bridge[3:0:-1]
                mask = 0
                for a, b in zip(mapping, mapping[1:]+mapping[:1]):
                    check((a-b) % 8 in (1, 7), "cycle adjacency")
                    edge = a if (a+1) % 8 == b else b
                    for z in bit_map:
                        mask |= 1 << (2*edge+z)
                hit[mask] += mass_unit // denominator
                if mapping == list(range(8)) and bit_map == (0, 1):
                    identity += mass_unit // denominator
    check(sum(hit) == mass_unit and Fraction(identity, mass_unit) == Fraction(1, 512),
          "identity and total mass of the sixteen-triple sampler")
    # Subset zeta transform: collect every image contained in a given set.
    for j in range(16):
        for mask in range(1 << 16):
            if mask & (1 << j):
                hit[mask] += hit[mask ^ (1 << j)]
    for mask, count in enumerate(hit):
        cardinality = bin(mask).count("1")
        check(count*16**16 >= mass_unit*cardinality**16, "same-set hitting on the cycle")
    print("cycle sampler: exact identity 1/512, all 65,536 one-round sets")


def main():
    check_games()
    expected = ((Fraction(17, 49), Fraction(25, 64), Fraction(4, 9)),
                (Fraction(36, 49), Fraction(21, 32), Fraction(2, 3)))
    for game, row in zip(certificate_games(), expected):
        values = two_round_values(game)
        check(values == row, "unrestricted optimal two-round values")
        print("exact two-round values, uniform / triangle / convolution:", *values)
    check_incidence_game()
    check_jensen()
    extraction_test()
    check_word_strategies()
    check_conditional_masks()
    adaptive_pair_test()
    check_larger_supports()
    check_cycle_sampler()


if __name__ == "__main__":
    main()
