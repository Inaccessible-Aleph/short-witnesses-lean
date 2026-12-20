"""Independent finite test for the cutoff-to-symbol construction in Section 1.3.

Compare shortest paths in the original graph with evaluation of the compiled
symbol DAG. The exhaustive family includes loops and simultaneous silent and
literal edges. The seeded family exercises more than one bit per symbol.
"""
from itertools import product
from random import Random


def distance(vertices, edges, x):
    # Min-plus transitive closure on the compatible labeled graph.
    d = [[0 if i == j else float('inf') for j in vertices] for i in vertices]
    for v, test, w in edges:
        if test is None:
            d[v][w] = 0
        elif x[test[0]] == test[1]:
            d[v][w] = min(1, d[v][w])
    for via, i, j in product(vertices, repeat=3):
        d[i][j] = min(d[i][j], d[i][via] + d[via][j])
    return d[0]


def compile_program(vertices, edges, bits, alphabet, width, sink, T):
    m = min(T, len(vertices) - 1)
    closure = [{v} for v in vertices]
    for _ in vertices:
        for v, test, w in edges:
            if test is None:
                closure[v].update(closure[w])
    # Use strings for the three special nodes and tuples for tests.
    def choices(v, left):
        yield 'reject'
        if sink in closure[v]:
            yield 'accept'
        if left:
            for i in bits:
                yield (v, i, left - 1)
    def transitions(node, symbol):
        if node == 'start':
            yield from choices(0, m)
        else:
            yield 'reject'
            v, i, left = node
            bit = (symbol >> (i % width)) & 1
            for u, test, w in edges:
                if u in closure[v] and test == (i, bit):
                    for t in closure[w]:
                        yield from choices(t, left)
    pending = ['start']
    seen = set(pending)
    address, arcs = {}, {}
    while pending:
        node = pending.pop()
        if node in ('accept', 'reject'):
            continue
        address[node] = 0 if node == 'start' else node[1] // width
        for symbol in alphabet:
            out = set(transitions(node, symbol))
            assert out
            for v in out - seen:
                seen.add(v)
                pending.append(v)
            arcs[node, symbol] = out
    assert len(seen) <= 3 + len(vertices)*len(bits)*m
    depth = {'accept': 0, 'reject': 0}
    for node in sorted(address, key=lambda v: m if v == 'start' else v[2]):
        depth[node] = 1 + max(depth[v] for a in alphabet for v in arcs[node, a])
    assert depth['start'] <= m + 1
    def evaluate(word):
        work = ['start']
        reached = set(work)
        while work:
            node = work.pop()
            if node in address:
                for v in arcs[node, word[address[node]]] - reached:
                    work.append(v)
                    reached.add(v)
        return 'accept' in reached
    return evaluate


def test(vertices, symbols, alphabet, width, graphs, cutoffs):
    bits = range(symbols * width)
    words = list(product(alphabet, repeat=symbols))
    count = 0
    for edges in graphs:
        results = {}
        for word in words:
            x = [(word[i // width] >> (i % width)) & 1 for i in bits]
            results[word] = distance(vertices, edges, x)
        for sink, T in product(vertices, cutoffs):
            dag = compile_program(vertices, edges, bits, alphabet, width, sink, T)
            for word in words:
                assert dag(word) == (results[word][sink] <= T)
                count += 1
    return count


def universe(V, M):
    return list(product(range(V), [None] + list(product(range(M), range(2))), range(V)))


if __name__ == '__main__':
    edges = universe(2, 1)
    graphs = ([e for i, e in enumerate(edges) if mask & (1 << i)]
              for mask in range(1 << len(edges)))
    count = test(range(2), 1, range(2), 1, graphs, range(4))
    print('Exhaustive two-vertex graphs:', 1 << len(edges), 'comparisons:', count)
    rng = Random(575)
    edges = universe(4, 4)
    graphs = (rng.sample(edges, rng.randrange(1, 19)) for _ in range(250))
    more = test(range(4), 2, range(3), 2, graphs, range(6))
    print('Seeded four-vertex graphs: 250 comparisons:', more)
    print('PASS. Number of graph / sink / input / cutoff checks:', count + more)
