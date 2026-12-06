import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26099 :
    ∀ (k : ℕ) (M : Fin k → Fin k → ℤ) (C : Finset (Fin k)),
  let term : (Fin k → Fin k → ℤ) → Equiv.Perm (Fin k) → ℤ := fun N s =>
    ((Equiv.Perm.sign s : ℤˣ) : ℤ) * ∏ i : Fin k, N i (s i)
  let pick : (Fin k → Fin k) → Fin k → Fin k → ℤ := fun r i j =>
    if j ∈ C then (if i = r j then M i j else 0) else M i j
  (((∃ s : Equiv.Perm (Fin k), term M s ≠ 0) ∧
    (∀ s t : Equiv.Perm (Fin k), 0 ≤ term M s * term M t)) ↔
   ((∃ (r : Fin k → Fin k) (s : Equiv.Perm (Fin k)), term (pick r) s ≠ 0) ∧
    (∀ (r r' : Fin k → Fin k) (s t : Equiv.Perm (Fin k)), 0 ≤ term (pick r) s * term (pick r') t))) := by
  intro k M C term pick
  have survives (r : Fin k → Fin k) (s : Equiv.Perm (Fin k)) :
      term (pick r) s = term M s ∨ term (pick r) s = 0 := by
    by_cases h : ∀ i : Fin k, s i ∈ C → i = r (s i)
    · apply Or.inl
      unfold term
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      by_cases e : s i ∈ C
      · simp only [pick,ite_eq_left e,ite_eq_left (h i e)]
      · simp only [pick,ite_eq_right e]
    · push Not at h
      obtain ⟨i,hi,hn⟩ := h
      have vz : pick r i (s i) = 0 := by simp [pick,hi,hn]
      have z : (∏ a : Fin k, pick r a (s a)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) vz
      exact Or.inr (by simp [term,z])
  have realizes (s : Equiv.Perm (Fin k)) : term (pick s.symm) s = term M s := by
    unfold term
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    simp [pick,s.symm_apply_apply]
  constructor
  · rintro ⟨⟨s,hn⟩,hs⟩
    refine ⟨⟨s.symm,s,(realizes s).symm ▸ hn⟩,fun r r' s t => ?_⟩
    rcases survives r s with h|h <;> rcases survives r' t with h'|h' <;> simp [h,h',hs]
  · rintro ⟨⟨r,s,hn⟩,hs⟩
    constructor
    · rcases survives r s with h|h
      · exact ⟨s,h ▸ hn⟩
      · exact (hn h).elim
    · intro s t
      simpa only [realizes] using hs s.symm t.symm s t
