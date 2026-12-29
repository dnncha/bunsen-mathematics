from collections import deque
from fractions import Fraction


def adjacency(n, edges):
    rows = [set() for _ in range(n)]
    for u, v in edges:
        if not 0 <= u < n or not 0 <= v < n or u == v or u in rows[v]:
            raise ValueError("invalid edge")
        rows[u].add(v)
        rows[v].add(u)
    return rows


def distance_girth(rows):
    n = len(rows)
    minimum = min(map(len, rows))
    total = count = 0
    girth = n + 1
    for root in range(n):
        depths = [-1] * n
        parent = [-1] * n
        depths[root] = 0
        queue = deque([root])
        while queue:
            u = queue.popleft()
            for v in rows[u]:
                if depths[v] == -1:
                    depths[v] = depths[u] + 1
                    parent[v] = u
                    queue.append(v)
                elif parent[u] != v:
                    girth = min(girth, depths[u] + depths[v] + 1)
        if -1 in depths or n < 2:
            raise ValueError("need a connected nontrivial graph")
        if len(rows[root]) == minimum:
            total += sum(depths)
            count += n - 1
    return Fraction(total, count), girth if girth <= n else None


def join(edges, size, u, v, length):
    chain = [u, *range(size, size + length - 1), v]
    edges.extend(zip(chain, chain[1:]))
    return size + length - 1
