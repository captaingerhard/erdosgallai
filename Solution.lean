module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.List.Rotate
public import Mathlib.Tactic

namespace Seminar

open Finset

private noncomputable def degreeIn {V : Type*} (G : SimpleGraph V) (s : Finset V) (v : V) : ℕ :=
  by classical exact (s.filter (G.Adj v)).card

private noncomputable def weight {V : Type*} (G : SimpleGraph V) (s : Finset V) : ℕ :=
  ∑ v ∈ s, degreeIn G s v

private lemma chain_reverse {V : Type*} {G : SimpleGraph V} {l : List V}
    (h : l.IsChain G.Adj) : l.reverse.IsChain G.Adj :=
  List.isChain_reverse.mpr (h.imp fun _ _ h ↦ h.symm)

private lemma cycle_split {V : Type*} {G : SimpleGraph V} {a b : List V}
    (ha : a ≠ []) (hb : b ≠ []) (h : (a ++ b).IsChain G.Adj)
    (hc : G.Adj (b.getLast hb) (a.head ha)) :
    (b ++ a).IsChain G.Adj ∧ G.Adj (a.getLast ha) (b.head hb) := by
  constructor
  · apply List.IsChain.append h.right_of_append h.left_of_append
    simpa [List.getLast?_eq_some_getLast hb, List.head?_eq_some_head ha] using hc
  · exact h.rel_getLast_head_of_append ha hb

private lemma cycle_rehead {V : Type*} {G : SimpleGraph V} {l : List V}
    (hn : l ≠ []) (h : l.IsChain G.Adj)
    (hc : G.Adj (l.getLast hn) (l.head hn)) {v : V} (hv : v ∈ l) :
    ∃ q : List V, q.Perm l ∧ q.IsChain G.Adj ∧ q.head? = some v := by
  obtain ⟨a, b, rfl⟩ := List.mem_iff_append.mp hv
  by_cases ha : a = []
  · subst a
    exact ⟨v :: b, List.Perm.refl _, by simpa using h, rfl⟩
  have hb : v :: b ≠ [] := List.cons_ne_nil _ _
  have hc' : G.Adj ((v :: b).getLast hb) (a.head ha) := by
    simpa [List.getLast_append, List.head_append_of_ne_nil ha] using hc
  exact ⟨(v :: b) ++ a, List.perm_append_comm, (cycle_split ha hb h hc').1,
    by simp⟩

private lemma path_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hk : 2 ≤ k) (hf : (SimpleGraph.pathGraph k).Free G)
    {l : List V} (hd : l.Nodup) (hc : l.IsChain G.Adj) : l.length ≤ k - 1 := by
  classical
  by_contra! h
  have hlen : k ≤ l.length := by omega
  let q := l.take k
  have qlen : q.length = k := by simp [q, List.length_take, Nat.min_eq_left hlen]
  have qne : q ≠ [] := by intro he; simp [he] at qlen; omega
  let p := SimpleGraph.Walk.ofSupport q qne (hc.take k)
  have hp : p.IsPath := SimpleGraph.Walk.IsPath.mk' (by
    rw [SimpleGraph.Walk.support_ofSupport]
    exact hd.take)
  have plen : p.length + 1 = k := by
    simp only [p, SimpleGraph.Walk.length_ofSupport, qlen]
    omega
  apply hf
  rw [← plen]
  exact hp.isContained_pathGraph

private lemma weight_erase {V : Type*} [DecidableEq V] (G : SimpleGraph V) (s : Finset V)
    {v : V} (hv : v ∈ s) :
    weight G s = weight G (s.erase v) + 2 * degreeIn G s v := by
  classical
  have hd (u : V) :
      degreeIn G s u = degreeIn G (s.erase v) u + if G.Adj u v then 1 else 0 := by
    unfold degreeIn
    by_cases h : G.Adj u v
    · have hm : v ∈ s.filter (G.Adj u) := by simp [hv, h]
      simpa [Finset.filter_erase, h] using (Finset.card_erase_add_one hm).symm
    · simp [Finset.filter_erase, h, Finset.erase_eq_of_notMem]
  have hsum :
      (∑ u ∈ s.erase v, if G.Adj u v then 1 else 0) = degreeIn G s v := by
    simp only [G.adj_comm _ v]
    rw [← Finset.card_filter]
    unfold degreeIn
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · tauto
    · rintro ⟨hu, hadj⟩
      exact ⟨⟨hadj.ne', hu⟩, hadj⟩
  have he :
      (∑ u ∈ s.erase v, degreeIn G s u) =
      weight G (s.erase v) + degreeIn G s v := by
    calc
      _ = ∑ u ∈ s.erase v,
          (degreeIn G (s.erase v) u + if G.Adj u v then 1 else 0) :=
        Finset.sum_congr rfl (fun u _ ↦ hd u)
      _ = _ := by rw [Finset.sum_add_distrib, hsum]; rfl
  unfold weight at he ⊢
  rw [← Finset.sum_erase_add _ _ hv, he]
  omega

private lemma weight_closed {V : Type*} [DecidableEq V] (G : SimpleGraph V) {s t : Finset V}
    (ht : t ⊆ s) (hc : ∀ v ∈ t, ∀ w ∈ s, G.Adj v w → w ∈ t) :
    weight G s = weight G (s \ t) + weight G t := by
  classical
  have htdeg (v : V) (hv : v ∈ t) : degreeIn G s v = degreeIn G t v := by
    unfold degreeIn
    congr 1
    ext w
    simp only [mem_filter]
    exact ⟨fun h ↦ ⟨hc v hv w h.1 h.2, h.2⟩, fun h ↦ ⟨ht h.1, h.2⟩⟩
  have hrdeg (v : V) (hv : v ∈ s \ t) :
      degreeIn G s v = degreeIn G (s \ t) v := by
    unfold degreeIn
    congr 1
    ext w
    simp only [mem_filter, mem_sdiff]
    constructor
    · rintro ⟨hw, ha⟩
      exact ⟨⟨hw, fun hwt ↦ (mem_sdiff.mp hv).2 (hc w hwt v
        (mem_sdiff.mp hv).1 ha.symm)⟩, ha⟩
    · tauto
  unfold weight
  rw [← Finset.sum_sdiff ht]
  congr 1
  · exact Finset.sum_congr rfl hrdeg
  · exact Finset.sum_congr rfl htdeg

private lemma degreeIn_le {V : Type*} (G : SimpleGraph V) {s : Finset V}
    {v : V} (hv : v ∈ s) : degreeIn G s v ≤ s.card - 1 := by
  classical
  unfold degreeIn
  have : s.filter (G.Adj v) ⊆ s.erase v := by
    intro w hw
    obtain ⟨hw, ha⟩ := mem_filter.mp hw
    exact mem_erase.mpr ⟨ha.ne', hw⟩
  simpa [card_erase_of_mem hv] using card_le_card this

private lemma filter_pair_bound {V : Type*} (P Q : V → Prop)
    [DecidablePred P] [DecidablePred Q] (l : List V)
    (h : ∀ a b x y, l = a ++ x :: y :: b → ¬ (P y ∧ Q x)) :
    (l.tail.filter P).length + (l.dropLast.filter Q).length ≤ l.length - 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil => simp
    | cons y b =>
      have hi := ih (fun a c u v he ↦ h (x :: a) c u v (by simp [he]))
      have hn := h [] b x y rfl
      by_cases hp : P y <;> by_cases hq : Q x <;>
        simp_all <;> omega

private lemma splice_cycle {V : Type*} {G : SimpleGraph V} {l a b : List V}
    (ha : a ≠ []) (hb : b ≠ []) (he : l = a ++ b)
    (hc : l.IsChain G.Adj)
    (h₁ : G.Adj (a.getLast ha) (l.getLast (by simp [he, hb])))
    (h₂ : G.Adj (l.head (by simp [he, ha])) (b.head hb)) :
    ∃ q : List V, q.Perm l ∧ q.IsChain G.Adj ∧
      ∃ hn : q ≠ [], G.Adj (q.getLast hn) (q.head hn) := by
  subst l
  have hr : b.reverse ≠ [] := by simpa
  refine ⟨a ++ b.reverse, ?_, ?_, by simp [ha], ?_⟩
  · exact List.Perm.append_left a (List.reverse_perm b)
  · apply List.IsChain.append hc.left_of_append (chain_reverse hc.right_of_append)
    simpa [List.getLast_append, hb, List.getLast?_eq_some_getLast ha, List.head?_reverse,
      List.getLast?_eq_some_getLast hb] using h₁
  · simpa [List.getLast_append, hr, hb, List.head_append_of_ne_nil ha,
      List.getLast_reverse] using h₂.symm

private lemma longest_path_piece {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hk : 2 ≤ k) (hf : (SimpleGraph.pathGraph k).Free G)
    (s : Finset V) (hs : s.Nonempty)
    (high : ∀ v ∈ s, k - 2 < 2 * degreeIn G s v) :
    ∃ t : Finset V, t.Nonempty ∧ t ⊆ s ∧ t.card ≤ k - 1 ∧
      ∀ v ∈ t, ∀ w ∈ s, G.Adj v w → w ∈ t := by
  classical
  let lengths : Set ℕ := {n | ∃ l : List V,
    l.Nodup ∧ l.IsChain G.Adj ∧ l.toFinset ⊆ s ∧ l.length = n}
  have hfinite : lengths.Finite := (Set.finite_le_nat s.card).subset (by
    rintro n ⟨l, hd, _, hsub, rfl⟩
    simpa [List.toFinset_card_of_nodup hd] using card_le_card hsub)
  obtain ⟨v, hv⟩ := hs
  have hnon : lengths.Nonempty := ⟨1, [v], by simp [hv]⟩
  obtain ⟨m, ⟨hm, hmax⟩⟩ := hfinite.exists_maximal hnon
  obtain ⟨l, hd, hc, hsub, rfl⟩ := hm
  have maximal (q : List V) (hq : q.Nodup) (hqc : q.IsChain G.Adj)
      (hqs : q.toFinset ⊆ s) : q.length ≤ l.length := by
    have := hmax (show q.length ∈ lengths from ⟨q, hq, hqc, hqs, rfl⟩)
    omega
  have hpos : 0 < l.length := by
    have := maximal [v] (by simp) (by simp) (by simpa using hv)
    simp only [List.length_singleton] at this
    omega
  have hn : l ≠ [] := by simpa using hpos.ne'
  have hb : l.length ≤ k - 1 := path_bound G k hk hf hd hc
  have endpoint (q : List V) (hq : q.Perm l) (hqc : q.IsChain G.Adj)
      {u : V} (hu : q.head? = some u) :
      ∀ w ∈ s, G.Adj u w → w ∈ q := by
    intro w hw ha
    by_contra hnot
    have hqd : q.Nodup := hq.nodup_iff.mpr hd
    have hqsub : q.toFinset ⊆ s := by
      intro u hu
      exact hsub (List.mem_toFinset.mpr (hq.mem_iff.mp (List.mem_toFinset.mp hu)))
    have hnew : (w :: q).IsChain G.Adj := by
      apply hqc.cons
      simpa [hu] using ha.symm
    have := maximal (w :: q) (by simp [hnot, hqd]) hnew (by
      simpa using Finset.insert_subset hw hqsub)
    simp only [List.length_cons, hq.length_eq] at this
    omega
  have first := endpoint l (List.Perm.refl _) hc
    (List.head?_eq_some_head hn)
  have last := endpoint l.reverse (List.reverse_perm l) (chain_reverse hc) (u := l.getLast hn)
    (by simp [List.head?_reverse, List.getLast?_eq_some_getLast hn])
  have dfirst :
      degreeIn G s (l.head hn) = (l.tail.filter (G.Adj (l.head hn))).length := by
    unfold degreeIn
    rw [← List.toFinset_card_of_nodup (hd.tail.filter _)]
    congr 1
    ext w
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, ha⟩
      have hwmem := first w hw ha
      have : w ∈ l.tail := by
        have hm : w ∈ l.head hn :: l.tail := by rwa [List.cons_head_tail hn]
        exact (List.mem_cons.mp hm).resolve_left ha.ne'
      exact ⟨this, ha⟩
    · rintro ⟨hw, ha⟩
      exact ⟨hsub (List.mem_toFinset.mpr (List.mem_of_mem_tail hw)), ha⟩
  have dlast :
      degreeIn G s (l.getLast hn) = (l.dropLast.filter (G.Adj (l.getLast hn))).length := by
    unfold degreeIn
    rw [← List.toFinset_card_of_nodup ((hd.sublist l.dropLast_sublist).filter _)]
    congr 1
    ext w
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, ha⟩
      have hwmem : w ∈ l := by simpa using last w hw ha
      have : w ∈ l.dropLast := by
        have hm : w ∈ l.dropLast ++ [l.getLast hn] := by
          rwa [List.dropLast_append_getLast hn]
        simpa [ha.ne'] using hm
      exact ⟨this, ha⟩
    · rintro ⟨hw, ha⟩
      exact ⟨hsub (List.mem_toFinset.mpr (List.mem_of_mem_dropLast hw)), ha⟩
  have hfirst := high (l.head hn) (hsub (List.mem_toFinset.mpr (List.head_mem hn)))
  have hlast := high (l.getLast hn) (hsub (List.mem_toFinset.mpr (List.getLast_mem hn)))
  have crossing : ∃ a b x y, l = a ++ x :: y :: b ∧
      G.Adj (l.head hn) y ∧ G.Adj (l.getLast hn) x := by
    by_contra! hno
    have hcount := filter_pair_bound (G.Adj (l.head hn)) (G.Adj (l.getLast hn)) l
      (fun a b x y he ↦ by simpa [not_and] using hno a b x y he)
    rw [← dfirst, ← dlast] at hcount
    omega
  obtain ⟨a, b, x, y, he, hy, hx⟩ := crossing
  have han : a ++ [x] ≠ [] := by simp
  have hbn : y :: b ≠ [] := by simp
  have he' : l = (a ++ [x]) ++ (y :: b) := by simpa using he
  obtain ⟨q, hq, hqc, hqn, hcycle⟩ := splice_cycle han hbn he' hc
    (by simpa using hx.symm) (by simpa using hy)
  refine ⟨l.toFinset, by simpa using hn, hsub,
    by simpa [List.toFinset_card_of_nodup hd] using hb, ?_⟩
  intro u hu w hw ha
  have humem : u ∈ q := hq.mem_iff.mpr (List.mem_toFinset.mp hu)
  obtain ⟨r, hr, hrc, hhead⟩ := cycle_rehead hqn hqc hcycle humem
  have hwmem := endpoint r (hr.trans hq) hrc hhead w hw ha
  exact List.mem_toFinset.mpr ((hr.trans hq).mem_iff.mp hwmem)

private lemma weight_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hk : 2 ≤ k) (hf : (SimpleGraph.pathGraph k).Free G)
    (s : Finset V) : weight G s ≤ (k - 2) * s.card := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · by_cases low : ∃ v ∈ s, 2 * degreeIn G s v ≤ k - 2
      · obtain ⟨v, hv, hd⟩ := low
        have hi := ih (s.erase v) (Finset.erase_ssubset hv)
        rw [weight_erase G s hv]
        have hcard := Finset.card_erase_add_one hv
        nlinarith
      · have high : ∀ v ∈ s, k - 2 < 2 * degreeIn G s v := by
          simpa using low
        obtain ⟨t, htne, hts, htk, hclosed⟩ := longest_path_piece G k hk hf s hs high
        have hproper : s \ t ⊂ s := by
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨Finset.sdiff_subset, ?_⟩
          obtain ⟨v, hv⟩ := htne
          intro he
          have : v ∈ s \ t := he.symm ▸ hts hv
          exact (Finset.mem_sdiff.mp this).2 hv
        have hi := ih (s \ t) hproper
        have htweight : weight G t ≤ (k - 2) * t.card := by
          calc
            weight G t ≤ ∑ _v ∈ t, (k - 2) := by
              apply Finset.sum_le_sum
              intro v hv
              exact (degreeIn_le G hv).trans (by omega)
            _ = (k - 2) * t.card := by simp [mul_comm]
        rw [weight_closed G hts hclosed]
        have hcard := Finset.card_sdiff_add_card_eq_card hts
        nlinarith
    · have : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      simp [this, weight]

/-- Erdős–Gallai's theorem on long paths. -/
public theorem erdosgallai {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : Nat) (hPathLength : k >= 2) (hPathFree : (SimpleGraph.pathGraph k).Free G) :
    2 * G.edgeFinset.card ≤ (k - 2) * Fintype.card V := by
  classical
  have h := weight_bound G k hPathLength hPathFree Finset.univ
  have hd (v : V) : degreeIn G Finset.univ v = G.degree v := by
    unfold degreeIn
    rw [← G.card_neighborFinset_eq_degree v]
    congr 1
    ext w
    simp
  simpa only [weight, hd, Finset.card_univ, G.sum_degrees_eq_twice_card_edges] using h

end Seminar

#print axioms Seminar.erdosgallai