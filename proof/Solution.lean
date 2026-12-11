import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic

namespace ErdosGallaiChallenge

universe u

open scoped Classical

def HasPathOn {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (x y : V) (p : G.Walk x y), p.IsPath ∧ p.support.length = k

/-- A sufficiently long simple path contains a simple path on exactly `k`
vertices. The assumption `0 < k` excludes the empty walk support. -/
theorem hasPathOn_of_le_support_length {V : Type*} {G : SimpleGraph V}
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) {k : ℕ}
    (hk : 0 < k) (hle : k ≤ p.support.length) : HasPathOn G k := by
  refine ⟨x, p.getVert (k - 1), p.take (k - 1), hp.take _, ?_⟩
  rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.take_length]
  rw [Nat.min_eq_left (by rw [SimpleGraph.Walk.length_support] at hle; omega)]
  omega

/-- Injective graph homomorphisms preserve paths and their vertex counts. -/
theorem HasPathOn.map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) {k : ℕ} (h : HasPathOn G k) :
    HasPathOn H k := by
  obtain ⟨x, y, p, hp, hk⟩ := h
  refine ⟨f x, f y, p.map f, hp.map hf, ?_⟩
  simpa only [SimpleGraph.Walk.support_map, List.length_map] using hk

/-- An induced subgraph cannot contain a path forbidden in the original
graph. -/
theorem not_hasPathOn_induce {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : ¬ HasPathOn G k) (s : Set V) : ¬ HasPathOn (G.induce s) k := by
  intro hp
  exact h (hp.map (SimpleGraph.Embedding.induce s).toHom Subtype.val_injective)

/-- In a longest simple path, every neighbor of the initial vertex lies on
the path: otherwise that neighbor could be prepended. -/
theorem neighbors_start_mem_longest_path {V : Type*} {G : SimpleGraph V}
    {x y : V} (p : G.Walk x y) (hp : p.IsPath)
    (hmax : ∀ (u v : V) (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    {z : V} (hz : G.Adj x z) : z ∈ p.support := by
  by_contra hn
  have hq : (SimpleGraph.Walk.cons hz.symm p).IsPath := hp.cons hn
  have h := hmax z y (SimpleGraph.Walk.cons hz.symm p) hq
  simp only [SimpleGraph.Walk.length_cons] at h
  omega

/-- The analogous endpoint fact follows by appending a neighbor. -/
theorem neighbors_end_mem_longest_path {V : Type*} {G : SimpleGraph V}
    {x y : V} (p : G.Walk x y) (hp : p.IsPath)
    (hmax : ∀ (u v : V) (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    {z : V} (hz : G.Adj y z) : z ∈ p.support := by
  by_contra hn
  have hq : (p.concat hz).IsPath := hp.concat hn hz
  have h := hmax x z (p.concat hz) hq
  simp only [SimpleGraph.Walk.length_concat] at h
  omega

/-- The finite pigeonhole step used in Lemma 15: two subsets of a set
must meet when their combined sizes exceed the size of that set. -/
theorem finsets_intersect_of_card_sum_gt {α : Type*} [DecidableEq α]
    (s t u : Finset α) (hs : s ⊆ u) (ht : t ⊆ u)
    (hcard : u.card < s.card + t.card) : (s ∩ t).Nonempty := by
  by_contra h
  have hi : s ∩ t = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
  have hunion : (s ∪ t).card ≤ u.card := Finset.card_le_card (Finset.union_subset hs ht)
  have hsum := Finset.card_union_add_card_inter s t
  rw [hi, Finset.card_empty, Nat.add_zero] at hsum
  omega

/-- If a longest path has the same vertex set as a cycle, no vertex outside
the path can be adjacent to a vertex of that cycle. Break the cycle at the
neighbor and prepend the outside vertex. -/
theorem no_outside_neighbor_of_longest_cycle {V : Type*} {G : SimpleGraph V}
    {x y a : V} (p : G.Walk x y) (c : G.Walk a a) (hc : c.IsCycle)
    (hmax : ∀ (u v : V) (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (hsets : ∀ z, z ∈ c.support ↔ z ∈ p.support)
    (hlen : c.length = p.length + 1)
    {u z : V} (hu : u ∈ p.support) (hz : z ∉ p.support) (hadj : G.Adj z u) :
    False := by
  have hu' : u ∈ c.support := (hsets u).2 hu
  let r := c.rotate u hu'
  have hr : r.IsCycle := hc.rotate hu'
  have hnot : z ∉ (r.take (r.length - 1)).support := by
    intro hmem
    have hs : z ∈ r.support := by
      rw [SimpleGraph.Walk.support_take] at hmem
      exact (List.take_sublist _ _).subset hmem
    have hs' : z ∈ c.support := (SimpleGraph.Walk.mem_support_rotate_iff c u hu').1 hs
    exact hz ((hsets z).1 hs')
  have ht : (r.take (r.length - 1)).IsPath := hr.isPath_dropLast
  have hq : (SimpleGraph.Walk.cons hadj (r.take (r.length - 1))).IsPath := ht.cons hnot
  have hm := hmax z (r.getVert (r.length - 1))
    (SimpleGraph.Walk.cons hadj (r.take (r.length - 1))) hq
  have hlen' : r.length = p.length + 1 := by simpa [r] using hlen
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.take_length,
    Nat.min_eq_left (Nat.sub_le _ _)] at hm
  omega

/-- A nonempty vertex set closed under adjacency is all of a preconnected
graph. This is the connectedness step after forming the cycle. -/
theorem all_mem_of_adj_closed {V : Type*} {G : SimpleGraph V}
    (hconn : G.Preconnected) (s : Set V) (x : V) (hx : x ∈ s)
    (hclosed : ∀ ⦃u v⦄, u ∈ s → G.Adj u v → v ∈ s) : ∀ v, v ∈ s := by
  intro v
  obtain ⟨p⟩ := hconn x v
  have hwalk : ∀ {a b : V} (q : G.Walk a b), a ∈ s → b ∈ s := by
    intro a b q
    induction q with
    | nil => intro ha; exact ha
    | cons hab q ih => intro ha; exact ih (hclosed ha hab)
  exact hwalk p hx

/-- A cycle with the same vertices as a longest path must be spanning in a
preconnected graph. -/
theorem longest_cycle_spans {V : Type*} {G : SimpleGraph V}
    (hconn : G.Preconnected) {x y a : V} (p : G.Walk x y)
    (c : G.Walk a a) (hc : c.IsCycle)
    (hmax : ∀ (u v : V) (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (hsets : ∀ z, z ∈ c.support ↔ z ∈ p.support)
    (hlen : c.length = p.length + 1) : ∀ z, z ∈ p.support := by
  apply all_mem_of_adj_closed hconn {z | z ∈ p.support} x p.start_mem_support
  intro u v hu huv
  by_contra hv
  exact no_outside_neighbor_of_longest_cycle p c hc hmax hsets hlen hu hv huv.symm

/-- The overlapping-neighbor argument in indexed form. The indices `i` and
`i + 1` are consecutive vertices of the path: the former is adjacent to the
final endpoint and the latter to the initial endpoint. -/
theorem longest_path_overlap_index {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V} (p : G.Walk x y)
    (hp : p.IsPath)
    (hmax : ∀ (u v : V) (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (hshort : p.support.length ≤ 2 * G.minDegree) :
    ∃ i, i < p.length ∧ G.Adj x (p.getVert (i + 1)) ∧
      G.Adj y (p.getVert i) := by
  classical
  let s : Finset ℕ := (Finset.range p.length).filter fun i => G.Adj x (p.getVert (i + 1))
  let t : Finset ℕ := (Finset.range p.length).filter fun i => G.Adj y (p.getVert i)
  have hs_card : G.degree x ≤ s.card := by
    let f : V → ℕ := fun z => p.support.idxOf z - 1
    have hmem (z : V) (hz : z ∈ G.neighborFinset x) :
        f z ∈ s ∧ p.getVert (f z + 1) = z := by
      have hzadj : G.Adj x z := (G.mem_neighborFinset x z).mp hz
      have hzmem := neighbors_start_mem_longest_path p hp hmax hzadj
      have hidx : p.support.idxOf z < p.support.length := List.idxOf_lt_length_of_mem hzmem
      have hpos : 0 < p.support.idxOf z := by
        by_contra hn
        have heq := p.getVert_support_idxOf hzmem
        have hi : p.support.idxOf z = 0 := by omega
        simp only [hi, SimpleGraph.Walk.getVert_zero] at heq
        exact hzadj.ne heq
      have hf : f z + 1 = p.support.idxOf z := by dsimp [f]; omega
      have heq : p.getVert (f z + 1) = z := by rw [hf]; exact p.getVert_support_idxOf hzmem
      constructor
      · simp only [s, Finset.mem_filter, Finset.mem_range]
        exact ⟨by rw [SimpleGraph.Walk.length_support] at hidx; omega, by simpa [heq] using hzadj⟩
      · exact heq
    have hinj : Set.InjOn f ↑(G.neighborFinset x) := by
      intro a ha b hb hab
      have h₁ := (hmem a ha).2
      have h₂ := (hmem b hb).2
      rw [hab] at h₁
      exact h₁.symm.trans h₂
    calc
      G.degree x = (G.neighborFinset x).card := rfl
      _ = ((G.neighborFinset x).image f).card := (Finset.card_image_iff.mpr hinj).symm
      _ ≤ s.card := Finset.card_le_card (by
        intro i hi
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
        exact (hmem z hz).1)
  have ht_card : G.degree y ≤ t.card := by
    let f : V → ℕ := fun z => p.support.idxOf z
    have hmem (z : V) (hz : z ∈ G.neighborFinset y) :
        f z ∈ t ∧ p.getVert (f z) = z := by
      have hzadj : G.Adj y z := (G.mem_neighborFinset y z).mp hz
      have hzmem := neighbors_end_mem_longest_path p hp hmax hzadj
      have hidx : p.support.idxOf z ≤ p.length := by
        have h := List.idxOf_lt_length_of_mem hzmem
        rw [SimpleGraph.Walk.length_support] at h
        omega
      have heq : p.getVert (f z) = z := p.getVert_support_idxOf hzmem
      have hlt : f z < p.length := by
        by_contra hn
        have he : f z = p.length := by dsimp [f] at hn ⊢; omega
        rw [he, SimpleGraph.Walk.getVert_length] at heq
        exact hzadj.ne heq
      constructor
      · simp only [t, Finset.mem_filter, Finset.mem_range]
        exact ⟨hlt, by simpa [heq] using hzadj⟩
      · exact heq
    have hinj : Set.InjOn f ↑(G.neighborFinset y) := by
      intro a ha b hb hab
      have h₁ := (hmem a ha).2
      have h₂ := (hmem b hb).2
      rw [hab] at h₁
      exact h₁.symm.trans h₂
    calc
      G.degree y = (G.neighborFinset y).card := rfl
      _ = ((G.neighborFinset y).image f).card := (Finset.card_image_iff.mpr hinj).symm
      _ ≤ t.card := Finset.card_le_card (by
        intro i hi
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
        exact (hmem z hz).1)
  have hsum : (Finset.range p.length).card < s.card + t.card := by
    have hx := G.minDegree_le_degree x
    have hy := G.minDegree_le_degree y
    simp only [Finset.card_range, SimpleGraph.Walk.length_support] at *
    omega
  obtain ⟨i, hi⟩ := finsets_intersect_of_card_sum_gt s t (Finset.range p.length)
    (Finset.filter_subset _ _) (Finset.filter_subset _ _) hsum
  simp only [Finset.mem_inter, s, t, Finset.mem_filter, Finset.mem_range] at hi
  exact ⟨i, hi.1.1, hi.1.2, hi.2.2⟩

/-- The two pieces obtained by cutting a simple path between consecutive
vertices have disjoint supports. -/
theorem path_split_disjoint {V : Type*} {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) (hp : p.IsPath) (i : ℕ) (hi : i < p.length) :
    (p.take i).support.Disjoint (p.drop (i + 1)).support := by
  rw [SimpleGraph.Walk.support_take, SimpleGraph.Walk.drop_support_eq_support_drop_min,
    Nat.min_eq_left (by omega : i + 1 ≤ p.length)]
  exact List.disjoint_take_drop hp.support_nodup le_rfl

/-- Cutting a path at `i`, reversing the first piece, crossing to the second
piece, and following it to `y` gives a simple path on the same vertices. -/
theorem path_rearrange_at_overlap {V : Type*} {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) (hp : p.IsPath) (i : ℕ) (hi : i < p.length)
    (hx : G.Adj x (p.getVert (i + 1))) :
    ∃ q : G.Walk (p.getVert i) y, q.IsPath ∧
      (∀ z, z ∈ q.support ↔ z ∈ p.support) ∧ q.length = p.length := by
  let a := (p.take i).reverse
  let b := p.drop (i + 1)
  let q := (a.concat hx).append b
  have hd := path_split_disjoint p hp i hi
  have had : a.support.Disjoint b.support := by
    simpa only [a, b, SimpleGraph.Walk.support_reverse, List.disjoint_reverse_left] using hd
  have ha : a.IsPath := (hp.take i).reverse
  have hb : b.IsPath := hp.drop (i + 1)
  have hq : q.IsPath := by
    apply (SimpleGraph.Walk.isPath_append' (a.concat hx) b).mpr
    refine ⟨(ha.concat ?_ hx).dropLast, hb, ?_⟩
    · have hstart := b.start_mem_support
      intro hm
      exact (List.disjoint_left.mp had) hm hstart
    · simpa [SimpleGraph.Walk.support_concat] using had
  refine ⟨q, hq, ?_, ?_⟩
  · intro z
    simp only [q, SimpleGraph.Walk.mem_support_append_iff,
      SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton,
      a, SimpleGraph.Walk.support_reverse, List.mem_reverse]
    have hs : p.support.take (i + 1) ++ p.support.drop (i + 1) = p.support :=
      List.take_append_drop _ _
    have hbstart : p.getVert (i + 1) ∈ (p.drop (i + 1)).support := b.start_mem_support
    rw [SimpleGraph.Walk.support_take] at *
    rw [SimpleGraph.Walk.drop_support_eq_support_drop_min,
      Nat.min_eq_left (by omega : i + 1 ≤ p.length)] at *
    rw [← hs, List.mem_append]
    aesop
  · dsimp [q, a, b]
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_concat,
      SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.take_length,
      SimpleGraph.Walk.drop_length, Nat.min_eq_left (by omega : i ≤ p.length)]
    omega

/-- The two cross-edges found by the pigeonhole argument close the
rearranged path into a cycle. The one-edge path is excluded: it would use
the same edge twice. -/
theorem cycle_of_overlap {V : Type*} {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) (hp : p.IsPath) (i : ℕ) (hi : i < p.length)
    (hlen : 1 < p.length) (hx : G.Adj x (p.getVert (i + 1)))
    (hy : G.Adj y (p.getVert i)) :
    ∃ c : G.Walk y y, c.IsCycle ∧ (∀ z, z ∈ c.support ↔ z ∈ p.support) ∧
      c.length = p.length + 1 := by
  obtain ⟨q, hq, hsets, hq_len⟩ := path_rearrange_at_overlap p hp i hi hx
  have hnot : s(y, p.getVert i) ∉ q.edges := by
    intro hmem
    have hmem' : s(p.getVert i, y) ∈ q.edges := by simpa [Sym2.eq_swap] using hmem
    have heq := hq.length_eq_one_of_mem_edges hmem'
    omega
  let c : G.Walk y y := SimpleGraph.Walk.cons hy q
  have hc : c.IsCycle := SimpleGraph.Path.cons_isCycle ⟨q, hq⟩ hy hnot
  refine ⟨c, hc, ?_, ?_⟩
  · intro z
    simp only [c, SimpleGraph.Walk.support_cons, List.mem_cons, hsets]
    constructor
    · rintro (rfl | h)
      · exact p.end_mem_support
      · exact h
    · exact Or.inr
  · simp only [c, SimpleGraph.Walk.length_cons, hq_len]

/-- The easy range of Erdős–Gallai follows from the complete-graph bound. -/
theorem erdos_gallai_small {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (hk : 2 ≤ k)
    (hn : Fintype.card V ≤ k - 1) :
    2 * G.edgeFinset.card ≤ (k - 2) * Fintype.card V := by
  have he := G.card_edgeFinset_le_card_choose_two
  rw [Nat.choose_two_right] at he
  have hdiv : 2 * (Fintype.card V * (Fintype.card V - 1) / 2) ≤
      Fintype.card V * (Fintype.card V - 1) := by omega
  have hmul : Fintype.card V * (Fintype.card V - 1) ≤
      Fintype.card V * (k - 2) := by
    apply Nat.mul_le_mul_left
    omega
  calc
    2 * G.edgeFinset.card ≤
        2 * (Fintype.card V * (Fintype.card V - 1) / 2) := Nat.mul_le_mul_left 2 he
    _ ≤ Fintype.card V * (Fintype.card V - 1) := hdiv
    _ ≤ Fintype.card V * (k - 2) := hmul
    _ = (k - 2) * Fintype.card V := Nat.mul_comm _ _

/-- Once the longest-path lemma supplies a path of at least
`min(n, 2 * minDegree + 1)` vertices, a connected graph with `n ≥ k` and
no `k`-vertex path has a vertex of the degree needed for deletion. -/
theorem exists_low_degree_of_long_path {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hk : 2 ≤ k)
    (hn : k ≤ Fintype.card V) (hG : ¬ HasPathOn G k)
    (hlong : ∃ (x y : V) (p : G.Walk x y), p.IsPath ∧
      min (Fintype.card V) (2 * G.minDegree + 1) ≤ p.support.length) :
    ∃ v, 2 * G.degree v ≤ k - 2 := by
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  refine ⟨v, ?_⟩
  by_contra hd
  have hmin : k ≤ min (Fintype.card V) (2 * G.minDegree + 1) := by
    apply Nat.le_min.mpr
    refine ⟨hn, ?_⟩
    rw [hv]
    omega
  obtain ⟨x, y, p, hp, hlen⟩ := hlong
  exact hG (hasPathOn_of_le_support_length p hp (by omega) (hmin.trans hlen))

/-- The deletion step of the induction: adding back a vertex of sufficiently
small degree preserves the doubled edge bound. -/
theorem erdos_gallai_of_delete_low_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (v : V)
    (hdegree : 2 * G.degree v ≤ k - 2)
    (hdelete : 2 * (G.induce ({v}ᶜ : Set V)).edgeFinset.card ≤
      (k - 2) * Fintype.card ({v}ᶜ : Set V)) :
    2 * G.edgeFinset.card ≤ (k - 2) * Fintype.card V := by
  classical
  rw [G.card_edgeFinset_induce_compl_singleton,
    G.card_edgeFinset_deleteIncidenceSet] at hdelete
  have hcard : Fintype.card ({v}ᶜ : Set V) + 1 = Fintype.card V := by
    have h := Fintype.card_compl_set ({v} : Set V)
    have hv : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    simp only [Fintype.card_unique] at h
    omega
  have hd := G.degree_le_card_edgeFinset (v := v)
  have hprod : (k - 2) * Fintype.card V =
      (k - 2) * Fintype.card ({v}ᶜ : Set V) + (k - 2) := by
    rw [← hcard, Nat.mul_add, Nat.mul_one]
  omega

/-- Componentwise edge bounds add up to the bound for the whole graph. -/
theorem erdos_gallai_of_components {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hcomp : ∀ c : G.ConnectedComponent,
      2 * c.toSimpleGraph.edgeFinset.card ≤ (k - 2) * Fintype.card c) :
    2 * G.edgeFinset.card ≤ (k - 2) * Fintype.card V := by
  classical
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun c _ => hcomp c)
  simp only [← Finset.mul_sum] at hs
  have he : (∑ c : G.ConnectedComponent, c.toSimpleGraph.edgeFinset.card) =
      G.edgeFinset.card := by
    simpa only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq] using
      G.sum_connectedComponent_ncard_edgeSet
  have hv : (∑ c : G.ConnectedComponent, Fintype.card c) = Fintype.card V := by
    simpa only [← Nat.card_eq_fintype_card, SimpleGraph.ConnectedComponent.ncard_supp] using
      G.sum_connectedComponent_ncard_supp
  simpa only [he, hv] using hs

/-- In a graph which is not preconnected, every connected component omits
at least one vertex and therefore has strictly fewer vertices. -/
theorem component_card_lt_of_not_preconnected {V : Type*} [Fintype V]
    (G : SimpleGraph V) (h : ¬ G.Preconnected) (c : G.ConnectedComponent) :
    Fintype.card c < Fintype.card V := by
  classical
  have hn : ¬ Subsingleton G.ConnectedComponent := by
    simpa only [SimpleGraph.subsingleton_connectedComponent_iff] using h
  let : Nontrivial G.ConnectedComponent := not_subsingleton_iff_nontrivial.mp hn
  obtain ⟨d, hdc⟩ := exists_ne c
  have hout : d.out ∉ c := by
    intro hm
    have hm' : G.connectedComponentMk d.out = c := hm
    have hout' : G.connectedComponentMk d.out = d := d.out_eq
    apply hdc
    exact hout'.symm.trans hm'
  exact Fintype.card_subtype_lt hout

/-- Each component inherits the path prohibition. -/
theorem not_hasPathOn_component {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : ¬ HasPathOn G k) (c : G.ConnectedComponent) :
    ¬ HasPathOn c.toSimpleGraph k := by
  intro hp
  exact h (hp.map c.toSimpleGraph_hom Subtype.val_injective)

/-- Lemma 15: a connected graph has a path on at least
`min(n, 2 * minDegree + 1)` vertices. -/
theorem longest_path_min_degree {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    ∃ (x y : V) (p : G.Walk x y), p.IsPath ∧
      min (Fintype.card V) (2 * G.minDegree + 1) ≤ p.support.length := by
  classical
  let : Nonempty V := hconn.nonempty
  obtain ⟨x, y, p, hp, hmax⟩ :=
    SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length G
  refine ⟨x, y, p, hp, ?_⟩
  by_cases hlong : 2 * G.minDegree + 1 ≤ p.support.length
  · exact (Nat.min_le_right _ _).trans hlong
  have hshort : p.support.length ≤ 2 * G.minDegree := by omega
  by_cases hsmall : p.length ≤ 1
  · have hdx := G.minDegree_le_degree x
    have hneighbor : ∀ z ∈ G.neighborFinset x, z ∈ p.support.toFinset := by
      intro z hz
      simpa using neighbors_start_mem_longest_path p hp hmax
        ((G.mem_neighborFinset x z).mp hz)
    have hproper : G.neighborFinset x ⊂ p.support.toFinset := by
      apply (Finset.ssubset_iff_of_subset hneighbor).mpr
      exact ⟨x, by simp, by simp⟩
    have hcard := Finset.card_lt_card hproper
    have hdegree : G.degree x ≤ p.length := by
      have hn := hp.support_nodup
      simp only [G.card_neighborFinset_eq_degree, List.toFinset_card_of_nodup hn,
        SimpleGraph.Walk.length_support] at hcard
      omega
    have hlen : p.length = 1 := by
      rw [SimpleGraph.Walk.length_support] at hshort
      omega
    have hall : ∀ z, z ∈ p.support := by
      apply all_mem_of_adj_closed hconn.preconnected {z | z ∈ p.support} x p.start_mem_support
      intro a b ha hab
      by_contra hb
      have ha' : a = x ∨ a = y := by
        have hm := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp ha
        obtain ⟨i, hi, hil⟩ := hm
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · left; simpa using hi.symm
        · right; simpa [← hlen] using hi.symm
      rcases ha' with rfl | rfl
      · exact hb (neighbors_start_mem_longest_path p hp hmax hab)
      · exact hb (neighbors_end_mem_longest_path p hp hmax hab)
    have hcard : Fintype.card V = p.support.length := by
      have hset : p.support.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr (by simpa using hall)
      have hn := hp.support_nodup
      have := congrArg Finset.card hset
      simpa [List.toFinset_card_of_nodup hn] using this.symm
    rw [← hcard]
    exact Nat.min_le_left _ _
  · have hlen : 1 < p.length := by omega
    obtain ⟨i, hi, hx, hy⟩ := longest_path_overlap_index G p hp hmax hshort
    obtain ⟨c, hc, hsets, hc_len⟩ := cycle_of_overlap p hp i hi hlen hx hy
    have hall := longest_cycle_spans hconn.preconnected p c hc hmax hsets hc_len
    have hcard : Fintype.card V = p.support.length := by
      have hset : p.support.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr (by simpa using hall)
      have := congrArg Finset.card hset
      simpa [List.toFinset_card_of_nodup hp.support_nodup] using this.symm
    rw [← hcard]
    exact Nat.min_le_left _ _

theorem erdos_gallai {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (hk : 2 ≤ k) (hG : ¬ HasPathOn G k) :
    2 * G.edgeFinset.card ≤ (k - 2) * Fintype.card V := by
  classical
  have hind : ∀ n : ℕ, ∀ (W : Type u) [Fintype W] (H : SimpleGraph W)
      [DecidableRel H.Adj], Fintype.card W = n → ¬ HasPathOn H k →
      2 * H.edgeFinset.card ≤ (k - 2) * Fintype.card W := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W _ H _ hn hH
      by_cases hsmall : Fintype.card W ≤ k - 1
      · exact erdos_gallai_small H k hk hsmall
      have hlarge : k ≤ Fintype.card W := by omega
      by_cases hpc : H.Preconnected
      · have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
        have hconn : H.Connected := { preconnected := hpc }
        obtain ⟨v, hv⟩ := exists_low_degree_of_long_path H k hk hlarge hH
          (longest_path_min_degree H hconn)
        apply erdos_gallai_of_delete_low_degree H k v hv
        have hcard : Fintype.card ({v}ᶜ : Set W) < n := by
          rw [← hn]
          exact Fintype.card_subtype_lt (x := v) (by simp)
        exact ih _ hcard _ (H.induce ({v}ᶜ : Set W)) rfl
          (not_hasPathOn_induce hH _)
      · apply erdos_gallai_of_components H k
        intro c
        have hcard : Fintype.card c < n := by
          rw [← hn]
          exact component_card_lt_of_not_preconnected H hpc c
        exact ih _ hcard _ c.toSimpleGraph rfl (not_hasPathOn_component hH c)
  exact hind (Fintype.card V) V G rfl hG

end ErdosGallaiChallenge
