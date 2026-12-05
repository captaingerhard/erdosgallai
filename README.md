# Erdos-Gallai’s theorem in Lean

[Install Lean](https://lean-lang.org/install/) and open this project folder in
VS Code with the **Lean 4** extension. Open [Challenge.lean](Challenge.lean)
and [Solution.lean](Solution.lean) from the Explorer.

- The challenge states Erdos-Gallai’s theorem. Place the cursor on
  `sorry` to show the goal and the assumptions in InfoView.
- ~~The solution proves the same `Seminar.mantel` by strong induction on the
  number of vertices. The edgeless case is immediate. In the other case,
  deleting the endpoints of an edge leaves a triangle-free graph on two
  fewer vertices. The disjoint-neighborhood bound shows that at most
  `n - 1` edges were lost, and the final calculation combines both bounds.
  The last Lean command reports the proof’s axiom dependencies.~~
- [comparator.json](comparator.json) identifies the two modules, the theorem
  name, and the permitted axioms. Comparator compares the statement and
  verifies the proof.

## Build and check in the VS Code terminal

Run these commands from the folder containing this README. Elan reads
[lean-toolchain](lean-toolchain) to select Lean 4.35.0.
[lake-manifest.json](lake-manifest.json) pins Mathlib and its dependencies.

On first setup, fetch the precompiled Mathlib modules used by the demo.

```sh
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Finite Mathlib.Tactic.Ring
```

Then build the project and check each file separately.

```sh
lake build
lake env lean Challenge.lean
lake env lean Solution.lean
```

The challenge intentionally gives a warning for `sorry`. The solution prints
its axiom dependencies.

## Run Comparator

On macOS, run the local check on the supplied demo files:

```sh
lake comparator --config comparator.json --inadvisably-no-sandbox
```

The local run displays a disabled-sandbox warning. Use the Linux command
below with Bubblewrap for sandboxed verification, especially for untrusted
submissions.

```sh
lake comparator --config comparator.json
```

A successful run ends with `Your solution is okay!`. See the
[Lean proof validation guide](https://lean-lang.org/doc/reference/latest/ValidatingProofs/).
