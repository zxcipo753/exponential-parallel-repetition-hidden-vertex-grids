"""Small independent tests of two obstructions and the diagonal rate example."""

from itertools import product, permutations


def require(test, message):
    if not test:
        raise RuntimeError(message)


def subsets(items):
    result = [frozenset()]
    for item in items:
        result += [s | {item} for s in result]
    return result


def components(vertices, edges):
    unseen = set(vertices)
    while unseen:
        reach = {unseen.pop()}
        while True:
            more = {u for e in edges if reach.intersection(e) for u in e if u in unseen}
            if not more:
                break
            unseen -= more
            reach |= more
        yield reach


def consistent(rows):
    """Elimination on sets of variables, with parity in the second component."""
    pivots = {}
    for row, value in rows:
        while row:
            key = min(row)
            if key not in pivots:
                pivots[key] = row, value
                break
            other, v = pivots[key]
            row = row ^ other
            value ^= v
        if not row and value:
            return False
    return True


def parity_test(edges, rectangles, pins):
    # A maximal family of copies has every rectangle compatible with the pins.
    # Identify one slot per pinned letter across copies. All other letters are
    # separate in each copy. Include local evenness constraints even at leaves.
    rows = []
    for i, region in enumerate(rectangles):
        if not pins <= region:
            continue
        def bit(u, e):
            return u, (-1 if u in pins else i), e
        for u in region:
            rows.append(({bit(u, e) for e in edges if u in e}, 0))
        for e in edges:
            if set(e) <= region:
                rows.append(({bit(u, e) for u in e}, int(e == min(edges))))
    return consistent(rows)


def pair_checks():
    counts = [0, 0, 0]
    for m, n in [(3, 3), (3, 4)]:
        left, right = set(range(m)), set(range(m, m+n))
        vertices = left | right
        possible = list(product(left, right))
        for edges in subsets(possible):
            if len(edges) < m+n-1 or len(list(components(vertices, edges))) != 1:
                continue
            universal = {u for u in vertices
                         if sum(u in e for e in edges) == (n if u in left else m)}
            blocks = list(components(vertices-universal, edges))
            good = all((x, y) in edges for c in blocks
                       for x in left & c for y in right & c)
            rectangles = [x | y for x in subsets(left)[1:] for y in subsets(right)[1:]
                          if all(e in edges for e in product(x, y))]
            if good:
                # Cover every edge once or more. Each vertex outside the
                # common slots belongs to exactly one chosen rectangle.
                cover = [universal | c for c in blocks] or [universal]
                require(all(c in rectangles for c in cover), "not a rectangle")
                require(all(any(set(e) <= c for c in cover) for e in edges), "missed edge")
                require(all(sum(u in c for c in cover) == 1
                            for u in vertices-universal), "ambiguous slot")
                require(not parity_test(edges, rectangles, universal), "unexpected solution")
                counts[0] += 1
            else:
                counts[1] += 1
                for pins in subsets(vertices):
                    if any(pins <= r for r in rectangles):
                        require(parity_test(edges, rectangles, pins), "inconsistent lift")
                        counts[2] += 1
    print("Connected 3x3 and 3x4 graphs (section, obstruction, pin sets):", *counts)


def check_graph(edges, K, sides):
    # The first oriented edge is marked. Colors 0,1 are reserved. Star replies
    # are -1 and -2, and None is the dummy on an unmarked constant edge.
    m = len(sides)
    choices = list(permutations(range(K), 2))
    flat = [-1, -2] + list(range(2, K))
    def coarse(bits):
        return tuple(bits[u]-bits[v] for u, v in edges)
    def accepts(bits, replies):
        colors = {}
        t = coarse(bits)
        for j, ((u, v), a) in enumerate(zip(edges, replies)):
            if not t[j]:
                if (j and a is not None) or (not j and a not in flat):
                    return False
            else:
                if a not in choices:
                    return False
                for w, c in zip((u, v), a):
                    if colors.setdefault(w, c) != c:
                        return False
        if t[0] or not any(t):
            return True
        a = replies[0]
        if a < 0:
            return -1-a == bits[edges[0][0]]
        return all(colors.get(w, a) == a for w in edges[0])

    # Search directly for a perfect table by joining the allowed answer sets.
    allowed = {}
    for bits in product(range(2), repeat=m):
        t = coarse(bits)
        options = [choices if x else ([None] if j else flat) for j, x in enumerate(t)]
        tables = [dict(zip(enumerate(t), a)) for a in product(*options) if accepts(bits, a)]
        if not any(t):
            require(len(tables) == K, "center count")
        require(allowed.setdefault(t, tables) == tables, "ambiguous predicate")
    def solvable(lists, assignments):
        if not lists:
            return True
        return any(solvable(lists[1:], {**assignments, **a})
                   for a in lists[0] if all(assignments.get(i, v) == v for i, v in a.items()))
    require(not solvable(sorted(allowed.values(), key=len), {}), "perfect base table")

    # For every transcript count successful extensions and check that their
    # preassigned replies agree. Include indices beyond the common diagonal.
    counts, pinned = {}, {}
    L = min(sides)
    for arrays in product(*(list(product(range(2), repeat=l)) for l in sides)):
        rows = list(zip(*arrays))
        transcript = tuple(map(coarse, rows))
        central = [i for i, t in enumerate(transcript) if not any(t)]
        free = {i: j+2 for j, i in enumerate(central[:K-2])}
        total, ok = counts.get(transcript, (0, 0))
        success = all(rows[i][0] == 0 for i in central[K-2:])
        counts[transcript] = total+1, ok+int(success)
        if not success:
            continue
        slots = {}
        for p in product(*(range(l) for l in sides)):
            bits = [a[i] for a, i in zip(arrays, p)]
            color = [free.get(i, b) for i, b in zip(p, bits)]
            replies = []
            for j, (u, v) in enumerate(edges):
                if bits[u] != bits[v]:
                    a = color[u], color[v]
                elif j:
                    a = None
                elif color[u] == color[v] and color[u] >= 2:
                    a = color[u]
                else:
                    a = -1-bits[u]
                key = j, p[u], p[v]
                require(slots.setdefault(key, a) == a, "slot disagreement")
                if p[u] == p[v] and p[u] < L:
                    require(pinned.setdefault((transcript, key), a) == a, "changed preassignment")
                replies.append(a)
            require(accepts(bits, replies), "rejected play")
    for t, (total, ok) in counts.items():
        require(ok * 2**max(0, sum(not any(r) for r in t)-K+2) == total, "fiber count")
    print("Marked graph (sides, K, transcripts, arrays):", sides, K, len(counts),
          sum(x for x, _ in counts.values()))


def corner_checks():
    players = frozenset(range(3))
    sets = subsets(players)[1:]
    star = -1

    def accept(i, first, second):
        D, u = first
        E, v = second
        if D != E:
            return False
        if u == v == star:
            return i not in D
        names = {u, v} - {star}
        return len(names) == 1 and names <= D - {i}

    # Search the entire one-round table space, allowing different sets.
    options = [(D, s) for D in sets for s in [star, *D]]
    for answers in product(options, repeat=3):
        require(not all(accept(i, answers[(i+1) % 3], answers[(i+2) % 3])
                        for i in players), "perfect corner table")

    # Try every nonempty family of possible missing sets of a group.
    # A pair of designated zeros forces the corner in all completions.
    families = subsets(sets)[1:]
    checks = 0
    for family in families:
        D = frozenset().union(*family)
        for missing in family:
            for i, h in product(players-missing, missing):
                for u, v in product([star, h], repeat=2):
                    if u == v == star and i in D:
                        continue
                    require(accept(i, (D, u), (D, v)), "rejected corner")
                    checks += 1

    # Two indices on each of the three pair variables. Enumerate the first
    # two question maps directly. The third map, if it exists, is forced.
    counts = []
    for w in (1, 2):
        count = 0
        for f, g in product(product(range(w+1), repeat=4), repeat=2):
            z = {(c, a): w - f[2*a]-g[c] for c, a in product(range(2), repeat=2)}
            if (min(z.values()) < 0 or max(z.values()) > w or
                    any(f[2*a+1] + g[2+c] + z[c, a] != w for c, a in z)):
                continue
            count += 1
            require(any(w not in h for h in [f, g, z.values()]), "all corners present")
        counts.append(count)
    print("Corner game (tables, families, local tests, images with multiplicity):",
          len(options)**3, len(families), checks, *counts)


if __name__ == "__main__":
    pair_checks()
    corner_checks()
    for K in (3, 4):
        check_graph([(0, 1), (1, 2), (2, 0)], K, (3, 3, 4))
        check_graph([(1, 2), (0, 1), (2, 3)], K, (2, 3, 2, 2))
