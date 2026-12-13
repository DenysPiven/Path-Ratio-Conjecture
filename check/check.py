import os, sys, subprocess
from fractions import Fraction as F
import networkx as nx
exe = os.path.join(os.path.dirname(os.path.abspath(__file__)), "la")
def run(graphs, n):
    inp = "".join(f"{n} {g.number_of_edges()} " + " ".join(f"{u} {v}" for u, v in g.edges()) + "\n" for g in graphs)
    out = subprocess.run([exe], input=inp, capture_output=True, text=True).stdout.split()
    return [(int(out[2*i]), int(out[2*i+1])) for i in range(len(graphs))]
def is_path(g): return g.number_of_edges() == g.number_of_nodes()-1 and max(d for _, d in g.degree()) <= 2
def is_claimed_tripod(g, n):
    if g.number_of_edges() != n-1: return False
    degs = sorted((d for _, d in g.degree()), reverse=True)
    if degs[0] != 3 or degs[1] > 2: return False
    hub = [v for v, d in g.degree() if d == 3][0]
    h = g.copy(); h.remove_node(hub)
    legs = sorted(len(c) for c in nx.connected_components(h))
    if legs[0] != 1: return False
    a, b = legs[1], legs[2]
    return a + b == n-2 and (n % 2 == 1 or (a % 2 == 0 and b % 2 == 0))
def check(graphs, n, label):
    res = run(graphs, n)
    M, R = n*n//2 - 1, F(n-1, 2)
    P, Q = F(M, n-1), F(n+1, 2) - F(3, n)
    bad = 0; runners = []
    for g, (dmin, dmax) in zip(graphs, res):
        r = F(dmax, dmin)
        if g.number_of_edges() == n-1:
            L = sum(1 for _, d in g.degree() if d == 1)
            if dmin < n + L - 3 or dmax > M + (L-2)*R: bad += 1; print("LEMMA FAIL", n, L, dmin, dmax)
        if is_path(g):
            if r != P: bad += 1; print("PATH FAIL")
        else:
            if r >= P: bad += 1; print("THEOREM FAIL", n, list(g.edges()), r)
            if n >= 5:
                if r > Q: bad += 1; print("Q FAIL", n, list(g.edges()), r)
                if (r == Q) != is_claimed_tripod(g, n): bad += 1; print("TIE-SET FAIL", n, list(g.edges()), r, is_claimed_tripod(g, n))
                if r == Q: runners.append(g)
    print(f"{label} n={n:2d} count={len(graphs):6d} runners-up={len(runners)} failures={bad}", flush=True)
# all connected graphs up to 7 vertices
from networkx.generators.atlas import graph_atlas_g
atlas = [g for g in graph_atlas_g() if g.number_of_nodes() >= 3 and nx.is_connected(g)]
for n in range(3, 8):
    check([nx.convert_node_labels_to_integers(g) for g in atlas if g.number_of_nodes() == n], n, "graphs")
for n in range(3, int(sys.argv[1]) + 1):
    check(list(nx.nonisomorphic_trees(n)), n, "trees ")
