import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26634

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem key : ∀ A : Fin 8 → Bool, A 1 = true →
    (∀ x : Fin 8, A x = true → ∃ y : Fin 8, A y = true ∧ y.val ∈ ([[2, 5, 6], [0, 5], [3, 6], [1, 7], [0, 2, 3], [4, 6], [4, 7], [0, 1, 2, 3, 4, 5, 6]] : List (List ℕ)).getD x.val []) →
    ∀ B : Fin 8 → Bool, B 4 = true →
    (∀ x : Fin 8, B x = true → ∃ y : Fin 8, B y = true ∧ y.val ∈ ([[2, 5, 6], [0, 5], [3, 6], [1, 7], [0, 2, 3], [4, 6], [4, 7], [0, 1, 2, 3, 4, 5, 6]] : List (List ℕ)).getD x.val []) →
    ∃ x : Fin 8, A x = true ∧ B x = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_26634

theorem PEqualNP.Outside.L_lib_26634 : let N : List (List ℕ) := [[2, 5, 6], [0, 5], [3, 6], [1, 7], [0, 2, 3], [4, 6], [4, 7], [0, 1, 2, 3, 4, 5, 6]]
¬ (∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  intro N
  have key := PEqualNP.Outside.L_lib_26634.key
  rintro ⟨p, q, hp0, hq0, hstep, hdis⟩
  have hb : ∀ i, p i < 8 ∧ q i < 8 := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      obtain ⟨h1, h2⟩ := hstep i
      obtain ⟨a, b⟩ := ih
      constructor
      · interval_cases hx : p i <;> simp [N] at h1 <;> omega
      · interval_cases hx : q i <;> simp [N] at h2 <;> omega
  classical
  obtain ⟨x, hxa, hxb⟩ := key (fun x => decide (∃ i, p i = x.val))
    (by simp; exact ⟨0, hp0⟩)
    (by
      intro x hx
      simp only [decide_eq_true_eq] at hx ⊢
      obtain ⟨i, hi⟩ := hx
      refine ⟨⟨p (i+1), (hb (i+1)).1⟩, ⟨i+1, rfl⟩, ?_⟩
      simp only
      rw [← hi]; exact (hstep i).1)
    (fun x => decide (∃ j, q j = x.val))
    (by simp; exact ⟨0, hq0⟩)
    (by
      intro x hx
      simp only [decide_eq_true_eq] at hx ⊢
      obtain ⟨i, hi⟩ := hx
      refine ⟨⟨q (i+1), (hb (i+1)).2⟩, ⟨i+1, rfl⟩, ?_⟩
      simp only
      rw [← hi]; exact (hstep i).2)
  simp only [decide_eq_true_eq] at hxa hxb
  obtain ⟨i, hi⟩ := hxa
  obtain ⟨j, hj⟩ := hxb
  exact hdis i j (hi.trans hj.symm)
