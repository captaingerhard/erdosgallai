# Erdős–Gallai formalization plan

The challenge uses the graph-by-graph form of Theorem 14, which implies the
stated extremal-number bound. A path is a simple walk whose vertex support has
length `k`. The inequality is written as `2 * e(G) ≤ (k - 2) * n`, so there is
no division or rounding in natural-number arithmetic.

The solution should follow Grzesik, *Introduction to Extremal Graph Theory*,
Theorem 14 and Lemma 15, p. 77.

## Current progress

`Solution.lean` now contains the complete proof, including the longest-path
lemma and induction. It builds with no `sorry`; Lean reports only `propext`,
`Classical.choice`, and `Quot.sound` as axioms of the theorem. The external
comparator has not yet been run because its executable was not found.

1. **Path infrastructure.** Establish that prefixes of a simple path are
   simple, so a path on at least `k` vertices contains one on exactly `k`
   vertices. Show that paths in induced subgraphs map to paths in the original
   graph. Set up finite maximum-length paths and the relevant support and
   neighbor-set cardinality facts.
2. **Longest-path lemma (Lemma 15).** For a finite, nonempty connected graph,
   choose a longest path `P` with endpoints `x` and `y`. Prove that all their
   neighbors lie on `P`. If `|P| ≤ 2δ`, map the neighbors of `x` to their
   immediately preceding vertices on `P`. This set and the neighbors of `y`
   both lie in `P` without its last vertex; their cardinalities force an
   intersection. Use it to construct a cycle through all vertices of `P`.
   If any vertex outside `P` has a neighbor on that cycle, break the cycle at
   that neighbor and extend to a longer simple path, a contradiction.
   Connectedness then implies `P` spans the graph. Conclude that a path has at
   least `min(n, 2δ + 1)` vertices, and use a prefix for exact length if useful.
   Handle the very short path cases separately: in particular, a two-vertex
   path with a single edge cannot itself form a simple cycle.
3. **Induction on the number of vertices.** Prove the doubled inequality for
   arbitrary finite vertex types by strong induction on their cardinality.
   For `n ≤ k - 1`, use the complete-graph edge bound. In the disconnected
   case, apply induction to each nonempty connected component, which has fewer
   than `n` vertices, and sum the vertex and edge counts. Include empty graphs
   and isolated vertices explicitly where needed.
4. **Connected induction step.** When `n ≥ k`, the longest-path lemma and the
   absence of a `k`-vertex path give a vertex `v` with
   `2 * degree(v) ≤ k - 2`. Apply induction to the graph induced by all
   vertices except `v`; it still has no `k`-vertex path. Relate its edge count
   to the original edge count by subtracting `degree(v)`, and finish the
   doubled inequality with natural-number arithmetic.
5. **Verification.** Put the eventual proof in `Solution.lean` using the
   comparator's required declarations, build it with the project toolchain,
   and run the comparator when available. Check that the solution uses no
   `sorry` or unpermitted axioms.
