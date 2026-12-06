import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28285

def adj28285 : Fin 19 → Finset (Fin 19) := fun v => match v with
  | 0 => {1, 2, 3, 4} | 1 => {0, 2, 9, 10} | 2 => {0, 1, 14, 15}
  | 3 => {1, 2, 4, 5} | 4 => {1, 2, 5, 6} | 5 => {1, 2, 6, 7}
  | 6 => {1, 2, 7, 8} | 7 => {1, 2, 8} | 8 => {1, 2}
  | 9 => {0, 2, 10, 11} | 10 => {0, 2, 11, 12} | 11 => {0, 2, 12, 13}
  | 12 => {0, 2, 13} | 13 => {0, 2}
  | 14 => {0, 1, 15, 16} | 15 => {0, 1, 16, 17} | 16 => {0, 1, 17, 18}
  | 17 => {0, 1, 18} | 18 => {0, 1}
  | _ => ∅

/-- Rank witnessing that the graph with hub vertices 1, 2 removed is acyclic
(topological order 9,10,11,12,13,14,15,16,17,18,0,3,4,5,6,7,8). -/
def rank0 : Fin 19 → ℕ := fun v => match v with
  | 9 => 0 | 10 => 1 | 11 => 2 | 12 => 3 | 13 => 4
  | 14 => 5 | 15 => 6 | 16 => 7 | 17 => 8 | 18 => 9
  | 0 => 10 | 3 => 11 | 4 => 12 | 5 => 13 | 6 => 14 | 7 => 15 | 8 => 16
  | _ => 17

/-- Rank witnessing that the graph with hub vertices 0, 2 removed is acyclic
(topological order 3,4,5,6,7,8,14,15,16,17,18,1,9,10,11,12,13). -/
def rank1 : Fin 19 → ℕ := fun v => match v with
  | 3 => 0 | 4 => 1 | 5 => 2 | 6 => 3 | 7 => 4 | 8 => 5
  | 14 => 6 | 15 => 7 | 16 => 8 | 17 => 9 | 18 => 10
  | 1 => 11 | 9 => 12 | 10 => 13 | 11 => 14 | 12 => 15 | 13 => 16
  | _ => 17

/-- Rank witnessing that the graph with hub vertices 0, 1 removed is acyclic
(topological order 3,4,5,6,7,8,9,10,11,12,13,2,14,15,16,17,18). -/
def rank2 : Fin 19 → ℕ := fun v => match v with
  | 3 => 0 | 4 => 1 | 5 => 2 | 6 => 3 | 7 => 4 | 8 => 5
  | 9 => 6 | 10 => 7 | 11 => 8 | 12 => 9 | 13 => 10
  | 2 => 11 | 14 => 12 | 15 => 13 | 16 => 14 | 17 => 15 | 18 => 16
  | _ => 17

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rank0_inc : ∀ u v : Fin 19, v ∈ adj28285 u → u ≠ 1 → u ≠ 2 → v ≠ 1 → v ≠ 2 →
    rank0 u < rank0 v := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rank1_inc : ∀ u v : Fin 19, v ∈ adj28285 u → u ≠ 0 → u ≠ 2 → v ≠ 0 → v ≠ 2 →
    rank1 u < rank1 v := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rank2_inc : ∀ u v : Fin 19, v ∈ adj28285 u → u ≠ 0 → u ≠ 1 → v ≠ 0 → v ≠ 1 →
    rank2 u < rank2 v := by decide +kernel

/-- Max-rank argument: a nonempty closed set cannot be contained in the vertex set
on which `rank` strictly increases along every edge. -/
lemma closed_max_contra {rank : Fin 19 → ℕ} {P : Fin 19 → Prop}
    (hinc : ∀ u v : Fin 19, v ∈ adj28285 u → P u → P v → rank u < rank v)
    {S : Finset (Fin 19)} (hne : S.Nonempty)
    (hclosed : ∀ v ∈ S, (adj28285 v ∩ S).Nonempty)
    (hP : ∀ v ∈ S, P v) : False := by
  obtain ⟨v₀, hv₀, hmax⟩ := Finset.exists_max_image S rank hne
  obtain ⟨w, hw⟩ := hclosed v₀ hv₀
  rw [Finset.mem_inter] at hw
  have hlt : rank v₀ < rank w := hinc v₀ w hw.1 (hP v₀ hv₀) (hP w hw.2)
  have hle : rank w ≤ rank v₀ := hmax w hw.2
  omega

lemma card_two_of_pair {S : Finset (Fin 19)} {a b : Fin 19} (hab : a ≠ b)
    (ha : a ∈ S) (hb : b ∈ S) (haH : a ∈ ({0, 1, 2} : Finset (Fin 19)))
    (hbH : b ∈ ({0, 1, 2} : Finset (Fin 19))) :
    2 ≤ (({0, 1, 2} : Finset (Fin 19)) ∩ S).card := by
  have hsub : ({a, b} : Finset (Fin 19)) ⊆ (({0, 1, 2} : Finset (Fin 19)) ∩ S) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨haH, ha⟩
    · exact Finset.mem_inter.mpr ⟨hbH, hb⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact hab),
    Finset.card_singleton] at hc
  omega

/-- Every nonempty closed set contains at least two of the hub vertices 0, 1, 2. -/
lemma two_hubs {S : Finset (Fin 19)} (hne : S.Nonempty)
    (hclosed : ∀ v ∈ S, (adj28285 v ∩ S).Nonempty) :
    2 ≤ (({0, 1, 2} : Finset (Fin 19)) ∩ S).card := by
  by_contra hlt
  push Not at hlt
  by_cases h0 : (0 : Fin 19) ∈ S <;> by_cases h1 : (1 : Fin 19) ∈ S <;>
    by_cases h2 : (2 : Fin 19) ∈ S
  · have h2le := card_two_of_pair (show (0 : Fin 19) ≠ 1 by decide) h0 h1 (by decide) (by decide)
    omega
  · have h2le := card_two_of_pair (show (0 : Fin 19) ≠ 1 by decide) h0 h1 (by decide) (by decide)
    omega
  · have h2le := card_two_of_pair (show (0 : Fin 19) ≠ 2 by decide) h0 h2 (by decide) (by decide)
    omega
  · exact closed_max_contra (rank := rank0) (P := fun v => v ≠ 1 ∧ v ≠ 2)
      (fun u v huv hu hv => rank0_inc u v huv hu.1 hu.2 hv.1 hv.2) hne hclosed (by
        intro v hv
        constructor
        · intro h; subst h; exact h1 hv
        · intro h; subst h; exact h2 hv)
  · have h2le := card_two_of_pair (show (1 : Fin 19) ≠ 2 by decide) h1 h2 (by decide) (by decide)
    omega
  · exact closed_max_contra (rank := rank1) (P := fun v => v ≠ 0 ∧ v ≠ 2)
      (fun u v huv hu hv => rank1_inc u v huv hu.1 hu.2 hv.1 hv.2) hne hclosed (by
        intro v hv
        constructor
        · intro h; subst h; exact h0 hv
        · intro h; subst h; exact h2 hv)
  · exact closed_max_contra (rank := rank2) (P := fun v => v ≠ 0 ∧ v ≠ 1)
      (fun u v huv hu hv => rank2_inc u v huv hu.1 hu.2 hv.1 hv.2) hne hclosed (by
        intro v hv
        constructor
        · intro h; subst h; exact h0 hv
        · intro h; subst h; exact h1 hv)
  · exact closed_max_contra (rank := rank0) (P := fun v => v ≠ 1 ∧ v ≠ 2)
      (fun u v huv hu hv => rank0_inc u v huv hu.1 hu.2 hv.1 hv.2) hne hclosed (by
        intro v hv
        constructor
        · intro h; subst h; exact h1 hv
        · intro h; subst h; exact h2 hv)

/-- No two closed sets, one containing 10 and one containing 15, are disjoint:
each contains at least two of {0,1,2}, and two 2-subsets of a 3-set intersect. -/
lemma no_disjoint_closed : ∀ S T : Finset (Fin 19),
    (∀ v ∈ S, (adj28285 v ∩ S).Nonempty) → 10 ∈ S →
    (∀ v ∈ T, (adj28285 v ∩ T).Nonempty) → 15 ∈ T → ¬ Disjoint S T := by
  intro S T hSclosed h10S hTclosed h15T hdisj
  have hSne : S.Nonempty := ⟨10, h10S⟩
  have hTne : T.Nonempty := ⟨15, h15T⟩
  have hS2 := two_hubs hSne hSclosed
  have hT2 := two_hubs hTne hTclosed
  have hAB : Disjoint (({0, 1, 2} : Finset (Fin 19)) ∩ S)
      (({0, 1, 2} : Finset (Fin 19)) ∩ T) := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rw [Finset.mem_inter] at hxA hxB
    exact Finset.disjoint_left.mp hdisj hxA.2 hxB.2
  have hcard : (({0, 1, 2} : Finset (Fin 19)) ∩ S ∪
      (({0, 1, 2} : Finset (Fin 19)) ∩ T)).card ≥ 4 := by
    rw [Finset.card_union_of_disjoint hAB]
    omega
  have hle : (({0, 1, 2} : Finset (Fin 19)) ∩ S ∪
      (({0, 1, 2} : Finset (Fin 19)) ∩ T)).card ≤ 3 := by
    have hsub : (({0, 1, 2} : Finset (Fin 19)) ∩ S ∪
        (({0, 1, 2} : Finset (Fin 19)) ∩ T)) ⊆ ({0, 1, 2} : Finset (Fin 19)) := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_inter] at hx
      rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h
    have hc := Finset.card_le_card hsub
    rwa [show (({0, 1, 2} : Finset (Fin 19)).card) = 3 by decide] at hc
  omega

end PEqualNP.Outside.L_lib_28285

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_28285 : (
  let N : List (List ℕ) := [[1, 2, 3, 4], [0, 2, 9, 10], [0, 1, 14, 15], [1, 2, 4, 5], [1, 2, 5, 6], [1, 2, 6, 7], [1, 2, 7, 8], [1, 2, 8], [1, 2], [0, 2, 10, 11], [0, 2, 11, 12], [0, 2, 12, 13], [0, 2, 13], [0, 2], [0, 1, 15, 16], [0, 1, 16, 17], [0, 1, 17, 18], [0, 1, 18], [0, 1]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 10 ∧ q 0 = 15 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  have hNlt : ∀ v : ℕ, v < 19 → ∀ w ∈ N.getD v [], w < 19 := by decide
  have hp19 : ∀ i : ℕ, p i < 19 := by
    intro i
    induction i with
    | zero => omega
    | succ i ih => exact hNlt (p i) ih _ (hstep i).1
  have hq19 : ∀ i : ℕ, q i < 19 := by
    intro i
    induction i with
    | zero => omega
    | succ i ih => exact hNlt (q i) ih _ (hstep i).2
  have hadj : ∀ v w : Fin 19, w.val ∈ N.getD v.val [] ↔ w ∈ PEqualNP.Outside.L_lib_28285.adj28285 v := by decide
  let p' : ℕ → Fin 19 := fun i => ⟨p i, hp19 i⟩
  let q' : ℕ → Fin 19 := fun i => ⟨q i, hq19 i⟩
  have hSfin : (Set.range p').Finite := Set.Finite.subset Set.finite_univ (Set.subset_univ _)
  have hTfin : (Set.range q').Finite := Set.Finite.subset Set.finite_univ (Set.subset_univ _)
  let S : Finset (Fin 19) := hSfin.toFinset
  let T : Finset (Fin 19) := hTfin.toFinset
  have hmemS : ∀ v : Fin 19, v ∈ S ↔ v ∈ Set.range p' := fun v => Set.Finite.mem_toFinset hSfin
  have hmemT : ∀ v : Fin 19, v ∈ T ↔ v ∈ Set.range q' := fun v => Set.Finite.mem_toFinset hTfin
  have h10S : (10 : Fin 19) ∈ S := by
    rw [hmemS]
    have h0 : p' 0 = 10 := Fin.ext hp0
    rw [← h0]
    exact Set.mem_range_self 0
  have h15T : (15 : Fin 19) ∈ T := by
    rw [hmemT]
    have h0 : q' 0 = 15 := Fin.ext hq0
    rw [← h0]
    exact Set.mem_range_self 0
  have hSclosed : ∀ v ∈ S, (PEqualNP.Outside.L_lib_28285.adj28285 v ∩ S).Nonempty := by
    intro v hv
    rw [hmemS] at hv
    obtain ⟨i, hi⟩ := hv
    show ∃ x, x ∈ PEqualNP.Outside.L_lib_28285.adj28285 v ∩ S
    refine ⟨p' (i + 1), Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · rw [← hi]
      have h := (hadj (p' i) (p' (i + 1))).mp
      apply h
      exact (hstep i).1
    · rw [hmemS]
      exact Set.mem_range_self (i + 1)
  have hTclosed : ∀ v ∈ T, (PEqualNP.Outside.L_lib_28285.adj28285 v ∩ T).Nonempty := by
    intro v hv
    rw [hmemT] at hv
    obtain ⟨i, hi⟩ := hv
    show ∃ x, x ∈ PEqualNP.Outside.L_lib_28285.adj28285 v ∩ T
    refine ⟨q' (i + 1), Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · rw [← hi]
      have h := (hadj (q' i) (q' (i + 1))).mp
      apply h
      exact (hstep i).2
    · rw [hmemT]
      exact Set.mem_range_self (i + 1)
  have hdisjST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro v hvS hvT
    rw [hmemS] at hvS
    rw [hmemT] at hvT
    obtain ⟨i, hi⟩ := hvS
    obtain ⟨j, hj⟩ := hvT
    have h : p i = q j := congrArg Fin.val (hi.trans hj.symm)
    exact hdisj i j h
  exact PEqualNP.Outside.L_lib_28285.no_disjoint_closed S T hSclosed h10S hTclosed h15T hdisjST
