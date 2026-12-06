import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26689

def adj26689 : Fin 8 → Finset (Fin 8) := fun v => match v with
  | 0 => {2, 4} | 1 => {0, 4} | 2 => {3, 5} | 3 => {1, 7}
  | 4 => {5, 6} | 5 => {3, 6, 7} | 6 => {0, 3} | 7 => {0, 1, 2, 3, 4, 5, 6}

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma no_disjoint_closed : ∀ S T : Finset (Fin 8),
    (∀ v ∈ S, (adj26689 v ∩ S).Nonempty) → 1 ∈ S →
    (∀ v ∈ T, (adj26689 v ∩ T).Nonempty) → 6 ∈ T → ¬ Disjoint S T := by
  decide +kernel

end PEqualNP.Outside.L_lib_26689

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_26689 : (
  let N : List (List ℕ) := [[2, 4], [0, 4], [3, 5], [1, 7], [5, 6], [3, 6, 7], [0, 3], [0, 1, 2, 3, 4, 5, 6]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 6 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  have hNlt : ∀ v : ℕ, v < 8 → ∀ w ∈ N.getD v [], w < 8 := by decide
  have hp8 : ∀ i : ℕ, p i < 8 := by
    intro i
    induction i with
    | zero => omega
    | succ i ih => exact hNlt (p i) ih _ (hstep i).1
  have hq8 : ∀ i : ℕ, q i < 8 := by
    intro i
    induction i with
    | zero => omega
    | succ i ih => exact hNlt (q i) ih _ (hstep i).2
  have hadj : ∀ v w : Fin 8, w.val ∈ N.getD v.val [] ↔ w ∈ PEqualNP.Outside.L_lib_26689.adj26689 v := by decide
  let p' : ℕ → Fin 8 := fun i => ⟨p i, hp8 i⟩
  let q' : ℕ → Fin 8 := fun i => ⟨q i, hq8 i⟩
  have hSfin : (Set.range p').Finite := Set.Finite.subset Set.finite_univ (Set.subset_univ _)
  have hTfin : (Set.range q').Finite := Set.Finite.subset Set.finite_univ (Set.subset_univ _)
  let S : Finset (Fin 8) := hSfin.toFinset
  let T : Finset (Fin 8) := hTfin.toFinset
  have hmemS : ∀ v : Fin 8, v ∈ S ↔ v ∈ Set.range p' := fun v => Set.Finite.mem_toFinset hSfin
  have hmemT : ∀ v : Fin 8, v ∈ T ↔ v ∈ Set.range q' := fun v => Set.Finite.mem_toFinset hTfin
  have h1S : (1 : Fin 8) ∈ S := by
    rw [hmemS]
    have h0 : p' 0 = 1 := Fin.ext hp0
    rw [← h0]
    exact Set.mem_range_self 0
  have h6T : (6 : Fin 8) ∈ T := by
    rw [hmemT]
    have h0 : q' 0 = 6 := Fin.ext hq0
    rw [← h0]
    exact Set.mem_range_self 0
  have hSclosed : ∀ v ∈ S, (PEqualNP.Outside.L_lib_26689.adj26689 v ∩ S).Nonempty := by
    intro v hv
    rw [hmemS] at hv
    obtain ⟨i, hi⟩ := hv
    show ∃ x, x ∈ PEqualNP.Outside.L_lib_26689.adj26689 v ∩ S
    refine ⟨p' (i + 1), Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · rw [← hi]
      have h := (hadj (p' i) (p' (i + 1))).mp
      apply h
      exact (hstep i).1
    · rw [hmemS]
      exact Set.mem_range_self (i + 1)
  have hTclosed : ∀ v ∈ T, (PEqualNP.Outside.L_lib_26689.adj26689 v ∩ T).Nonempty := by
    intro v hv
    rw [hmemT] at hv
    obtain ⟨i, hi⟩ := hv
    show ∃ x, x ∈ PEqualNP.Outside.L_lib_26689.adj26689 v ∩ T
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
  exact PEqualNP.Outside.L_lib_26689.no_disjoint_closed S T hSclosed h1S hTclosed h6T hdisjST
