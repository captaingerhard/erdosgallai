module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse

namespace Seminar

/-- Erdős–Gallai's theorem on long paths. -/
public theorem erdosgallai {V  : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : Nat) (hPathLength: k >= 2) (hPathFree: (SimpleGraph.pathGraph k).Free G)  :
    2 * G.edgeFinset.card ≤ (k - 2) * Fintype.card V := by
  sorry

end Seminar
