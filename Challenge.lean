module

public import Mathlib.Combinatorics.SimpleGraph.Finite

namespace Seminar

/-- Mantel's edge bound for finite triangle-free simple graphs. -/
public theorem mantel {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTriangleFree : ∀ a b c : V,
      G.Adj a b → G.Adj b c → ¬ G.Adj a c) :
    4 * G.edgeFinset.card ≤ (Fintype.card V)^2 := by
  sorry

end Seminar
