"""Bounded, deterministic checks on abstract calls and suffix templates."""
from itertools import combinations
from collections import Counter


def edge(a, b):
    return min(a, b), max(a, b)


def check(n, roots, limit):
    stats = Counter()

    def visit(births, focus, edges):
        m = n + len(births)
        stats["graphs"] += 1
        # Every possible list entry on the formal graph, including unused ones.
        exposed = []
        for x, y in focus:
            for w in range(m):
                if edge(x, w) in edges and edge(y, w) in edges:
                    if max(x, y) >= n and w in births[max(x, y)-n]:
                        continue  # omitted parent
                    exposed.append(tuple(sorted((x, y, w))))
        assert len(exposed) == len(set(exposed)) == len(births)
        # One or two marked paths, ordered by time of birth. Other nodes
        # are discarded before taking a suffix.
        for x, y in combinations(range(m), 2):
            if (x, y) in edges:
                continue
            keep = {x, y}
            for z in reversed(range(n, m)):
                if z in keep:
                    keep.update(births[z-n])
            paths = sorted(z for z in keep if z >= n)
            for i in range(len(paths)):
                suffix = paths[i:]
                # Roots and earlier path vertices are all retained.
                for mask in range((1 << len(suffix))-1):
                    removed = {z for j,z in enumerate(suffix) if (mask >> j) & 1 == 0}
                    present = set(suffix) - removed
                    sides = sum(a not in removed for z in present for a in births[z-n])
                    extra = x not in removed and y not in removed
                    assert sides + extra <= 2*len(present)
                    stats["proper_subsets"] += 1
        if len(births) < limit:
            for x, y in focus:
                new = [(x, m), (y, m)]
                visit(births+[(x, y)], focus+new, edges.union(new))

    visit([], roots, set(roots))
    return dict(stats)


if __name__ == "__main__":
    # All ordered sequences of up to the indicated number of attachments.
    cases = [
        ("edge", 2, [(0, 1)], 5),
        ("two disjoint edges", 4, [(0, 1), (2, 3)], 4),
        ("path", 4, [(0, 1), (1, 2), (2, 3)], 4),
        ("cycle", 4, [(0, 1), (1, 2), (2, 3), (0, 3)], 4),
        ("K4,4", 8, [(i, j) for i in range(4) for j in range(4, 8)], 3),
    ]
    for name, n, roots, depth in cases:
        print(name, depth, check(n, roots, depth))
    try:
        check(3, [(0, 1), (1, 2), (0, 2)], 0)
    except AssertionError:
        print("Triangle root rejected as expected.")
    else:
        raise AssertionError("Triangle root should expose a repeated candidate.")
