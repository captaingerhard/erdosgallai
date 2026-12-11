import Mathlib

namespace ErdosGallaiChallenge

/-- `G` contains a simple path on exactly `k` vertices. A walk's support
lists its vertices, including both endpoints. -/
def HasPathOn {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (x y : V) (p : G.Walk x y), p.IsPath ∧ p.support.length = k

/-- Erdős–Gallai: a graph with no simple path on `k` vertices has at most
`(k - 2) * n / 2` edges. The inequality is doubled to avoid rounding. -/
theorem erdos_gallai {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (hk : 2 ≤ k) (hG : ¬ HasPathOn G k) :
    2 * G.edgeFinset.card ≤ (k - 2) * Fintype.card V := by
  sorry

end ErdosGallaiChallenge
