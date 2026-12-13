# Path Ratio Conjecture: a Lean 4 proof

A machine-checked proof of a conjecture of Ferrer-i-Cancho, Gómez-Rodríguez and Esteban
([arXiv:2006.14069](https://arxiv.org/abs/2006.14069), page 31, right after equation (40)).

**Write-up:** [paper/paper.pdf](paper/paper.pdf).

## The statement

Put the n vertices of a tree on the positions 1, …, n. The length of an edge is the
distance between its ends, and D is the sum of all edge lengths. Different placements
give different D; call the smallest D_min and the largest D_max.

**Conjecture.** Among all trees on n vertices, the path has the largest ratio
D_max / D_min, namely (⌊n²/2⌋ − 1)/(n − 1), and it is the only tree with that ratio.

The write-up proves this, extends it to all connected graphs, and finds the second
place: every other graph has ratio at most (n + 1)/2 − 3/n, reached exactly by a path
with one extra leaf attached next to an inner vertex (with a parity condition for even n).

## Where the proof comes from

The argument was posted on X by
[@ArjanChaudharyy](https://x.com/ArjanChaudharyy/status/2131819730927570990) on
12 December 2026, with a request for someone to check it. This repository is that check:
the proof formalized in Lean, an exhaustive computation, and a write-up.

## What Lean checks

| Claim | Lean |
|---|---|
| For every tree and every two placements π, σ: (n − 1)·D(π) ≤ (⌊n²/2⌋ − 1)·D(σ) | [`tree_ratio_le`](lean/PathRatio.lean#L341) |
| The inequality is strict if some vertex has degree ≥ 3, that is, if the tree is not a path | [`tree_ratio_lt`](lean/PathRatio.lean#L359) |
| Second place: if some vertex has degree ≥ 3, then 2n·D(π) ≤ (n² + n − 6)·D(σ), that is, D_max / D_min ≤ (n + 1)/2 − 3/n | [`tree_ratio_le_second`](lean/PathRatio.lean#L451) |
| Upper bound: every edge is at most the sum of its ends' distances from the centre | [`two_D_le`](lean/PathRatio.lean#L88), [`upper`](lean/PathRatio.lean#L265) |
| Lower bound: a leaf that is not at either end lies under some edge | [`exists_jump`](lean/PathRatio.lean#L111), [`D_ge`](lean/PathRatio.lean#L177) |

Taking π as the worst placement and σ as the best one turns the first line into
D_max / D_min ≤ (⌊n²/2⌋ − 1)/(n − 1).

Trees, degrees and edges come from Mathlib. The definitions of edge length and of D
([`len`, `D`](lean/PathRatio.lean#L11)) and the two theorem statements are ours, so those are
the lines to read if you want to judge whether this is the conjecture.
All three theorems use only the standard axioms `propext`, `Classical.choice`, `Quot.sound`.

Not formalized:

- that the path reaches the bound (equation (7) of the paper);
- that a tree with no vertex of degree ≥ 3 is a path;
- which trees reach the second-place value, and the statements about graphs with cycles
  (proved in the write-up, checked by computation, not in Lean).

## Exhaustive check

[`check/`](check) computes D_min and D_max exactly for every tree with up to 16 vertices
(32,507 trees) and every connected graph with up to 7 vertices. No counterexample; both
bounds hold for every tree; the second largest ratio is (n + 1)/2 − 3/n, reached exactly by the trees the write-up lists.

## Run it

Lean (needs [elan](https://github.com/leanprover/elan)):

```bash
lake exe cache get
```

```bash
lake build
```

Exhaustive check (needs a C compiler and Python with `networkx`):

```bash
cc -O2 -o check/la check/la.c
```

```bash
python3 check/check.py 16
```
