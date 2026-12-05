module

public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Ring

open Finset

namespace Seminar

/-- The degree sum at an edge in a triangle-free graph is at most the vertex count. -/
private theorem degree_add_le_card_of_adj {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTriangleFree : ∀ a b c : V,
      G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    {u v : V} (huv : G.Adj u v) :
    G.degree u + G.degree v ≤ Fintype.card V := by
  classical
  have hd : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
    apply Finset.disjoint_left.mpr
    intro w hwu hwv
    exact hTriangleFree u v w huv
      ((G.mem_neighborFinset v w).mp hwv)
      ((G.mem_neighborFinset u w).mp hwu)
  calc
    G.degree u + G.degree v =
        (G.neighborFinset u ∪ G.neighborFinset v).card :=
      (Finset.card_union_of_disjoint hd).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

/-- Counting incident edges by the two degrees counts uv twice. -/
private theorem card_edges_remove_adjacent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    G.edgeFinset.card + 1 =
      (G.induce ↑(univ \ {u, v} : Finset V)).edgeFinset.card +
        (G.degree u + G.degree v) := by
  let removed := G.incidenceFinset u ∪ G.incidenceFinset v
  -- The only edge incident with both vertices is uv.
  have hShared : G.incidenceFinset u ∩ G.incidenceFinset v = {s(u, v)} := by
    rw [← Finset.coe_inj, coe_inter, coe_singleton]
    simpa only [SimpleGraph.incidenceFinset, Set.coe_toFinset] using
      G.incidenceSet_inter_incidenceSet_of_adj huv
  have hRemoved : removed.card + 1 = G.degree u + G.degree v := by
    simpa [removed, hShared] using card_union_add_card_inter
      (G.incidenceFinset u) (G.incidenceFinset v)
  -- The remaining edges are precisely those with both vertices in the induced graph.
  have hRemaining : G.edgeFinset \ removed =
      G.edgeFinset.filter (fun e => e.toFinset ⊆ (univ \ {u, v} : Finset V)) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      simp [removed, G.incidenceFinset_eq_filter, Finset.subset_iff, Sym2.mem_toFinset]
      tauto
  have hPartition : (G.edgeFinset \ removed).card + removed.card = G.edgeFinset.card :=
    card_sdiff_add_card_eq_card
      (union_subset (G.incidenceFinset_subset u) (G.incidenceFinset_subset v))
  rw [hRemaining, SimpleGraph.card_filter_edgeFinset_toFinset_subset] at hPartition
  omega

/-- Mantel's edge bound for finite triangle-free simple graphs. -/
public theorem mantel {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTriangleFree : ∀ a b c : V,
      G.Adj a b → G.Adj b c → ¬ G.Adj a c) :
    4 * G.edgeFinset.card ≤ (Fintype.card V)^2 := by
  -- Generalize the vertex type so induction applies to the smaller graph.
  generalize hCard : Fintype.card V = n
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    classical
    -- An edgeless graph satisfies the bound for any vertex count.
    by_cases hEmpty : G = ⊥
    · simp [SimpleGraph.edgeFinset_eq_empty.mpr hEmpty]

    -- Delete the endpoints of an edge and keep the graph they leave behind.
    obtain ⟨u, v, huv⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hEmpty
    let remaining : Finset V := univ \ {u, v}
    let H := G.induce (↑remaining : Set V)
    have hRemainingCard : remaining.card + 2 = n := by
      have hPair : ({u, v} : Finset V).card = 2 := by simp [huv.ne]
      calc
        remaining.card + 2 = remaining.card + ({u, v} : Finset V).card := by rw [hPair]
        _ = (univ : Finset V).card := card_sdiff_add_card_eq_card (subset_univ _)
        _ = n := by simpa using hCard

    -- The smaller graph is still triangle-free, so the induction hypothesis applies.
    have hSmaller : remaining.card < n := by omega
    have hTriangleFreeH (a b c : (↑remaining : Set V)) :
        H.Adj a b → H.Adj b c → ¬ H.Adj a c :=
      hTriangleFree a b c
    have hInductive : 4 * H.edgeFinset.card ≤ remaining.card ^ 2 :=
      ih remaining.card hSmaller H hTriangleFreeH (Fintype.card_coe remaining)

    -- The lost edges are counted by the two degrees, with uv counted just once.
    have hDegreeBound := degree_add_le_card_of_adj G hTriangleFree huv
    have hEdgeCount :
        G.edgeFinset.card + 1 = H.edgeFinset.card + (G.degree u + G.degree v) :=
      card_edges_remove_adjacent G huv
    have hEdgeBound : G.edgeFinset.card ≤ H.edgeFinset.card + (n - 1) := by omega

    calc
      4 * G.edgeFinset.card ≤ 4 * H.edgeFinset.card + 4 * (n - 1) := by
        simpa only [Nat.mul_add] using Nat.mul_le_mul_left 4 hEdgeBound
      _ ≤ remaining.card ^ 2 + 4 * (n - 1) := Nat.add_le_add_right hInductive _
      _ = n ^ 2 := by
        have hPrev : n - 1 = remaining.card + 1 := by omega
        rw [hPrev, ← hRemainingCard]
        ring
end Seminar

#print axioms Seminar.mantel
