import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25160_aux

private def reflC (n u : ℕ) : ℕ :=
  if u = 0 then 1 else if u = 1 then 0 else n + 1 - u

private lemma reflC_lt {n u : ℕ} (hn : 3 ≤ n) (hu : u < n) : reflC n u < n := by
  unfold reflC
  split_ifs <;> omega

private lemma reflC_adj {n u v : ℕ} (hn : 3 ≤ n) (hu : u < n) (hv : v < n)
    (h : (u + 1) % n = v ∨ (v + 1) % n = u) :
    (reflC n u + 1) % n = reflC n v ∨ (reflC n v + 1) % n = reflC n u := by
  have h1 : ∀ a b : ℕ, a < n → b < n → (a + 1) % n = b →
      (reflC n b + 1) % n = reflC n a ∨ (reflC n a + 1) % n = reflC n b := by
    intro a b ha hb hab
    by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by rw [Nat.mod_eq_of_lt (by omega)] at hab; omega
      subst hb1
      left; simp [reflC, Nat.mod_eq_of_lt (by omega : 1 < n)]
    · by_cases ha1 : a = 1
      · subst ha1
        have hb2 : b = 2 := by rw [Nat.mod_eq_of_lt (by omega)] at hab; omega
        subst hb2
        left
        have hrb : reflC n 2 = n - 1 := by unfold reflC; simp
        have hra : reflC n 1 = 0 := by unfold reflC; simp
        rw [hrb, hra, show n - 1 + 1 = n by omega, Nat.mod_self]
      · by_cases han : a + 1 = n
        · have hb0 : b = 0 := by rw [han, Nat.mod_self] at hab; omega
          subst hb0
          left
          have hra : reflC n a = 2 := by unfold reflC; simp [ha0, ha1]; omega
          have hrb : reflC n 0 = 1 := by unfold reflC; simp
          rw [hra, hrb, Nat.mod_eq_of_lt (by omega)]
        · have hba : b = a + 1 := by rw [Nat.mod_eq_of_lt (by omega)] at hab; omega
          have hb0 : b ≠ 0 := by omega
          have hb1 : b ≠ 1 := by omega
          left
          have hra : reflC n a = n + 1 - a := by unfold reflC; simp [ha0, ha1]
          have hrb : reflC n b = n + 1 - (a + 1) := by unfold reflC; rw [if_neg hb0, if_neg hb1, hba]
          rw [hra, hrb, show n + 1 - (a + 1) + 1 = n + 1 - a by omega,
              Nat.mod_eq_of_lt (by omega : n + 1 - a < n)]
  rcases h with h | h
  · rcases h1 u v hu hv h with h' | h'
    · exact Or.inr h'
    · exact Or.inl h'
  · exact h1 v u hv hu h

end PEqualNP.Outside.L_lib_25160_aux

theorem PEqualNP.Outside.L_lib_25160 : ∀ n : ℕ, 3 ≤ n →
  let M : Fin (2 * n + 1) → Fin (2 * n + 1) → Bool := fun (u v : Fin (2 * n + 1)) =>
      if (u.val < n ∧ v.val < n ∧ ((u.val + 1) % n = v.val ∨ (v.val + 1) % n = u.val)) ∨
        (u.val < n ∧ n ≤ v.val ∧ v.val < 2 * n ∧ ((u.val + 1) % n = v.val - n ∨ (v.val - n + 1) % n = u.val)) ∨
        (v.val < n ∧ n ≤ u.val ∧ u.val < 2 * n ∧ ((v.val + 1) % n = u.val - n ∨ (u.val - n + 1) % n = v.val)) ∨
        (u.val = 2 * n ∧ n ≤ v.val ∧ v.val < 2 * n) ∨ (v.val = 2 * n ∧ n ≤ u.val ∧ u.val < 2 * n) then true else false
  let F : Fin (2 * n + 1) → Fin (2 * n + 1) → Bool := fun (u v : Fin (2 * n + 1)) =>
      if u.val = n ∨ v.val = n then false
      else if (u.val = 2 * n ∧ v.val = 0) ∨ (v.val = 2 * n ∧ u.val = 0) then true else M u v
  ∃ (f2 : Fin (2 * n + 1) → Fin (2 * n + 1)) (x y : Fin (2 * n + 1)),
    F x y = true ∧ f2 x = x ∧
    (∀ u v, F u v = true → ¬ (u = x ∧ v = y) → ¬ (u = y ∧ v = x) → M u v = true ∧ M (f2 u) (f2 v) = true) ∧
    M y (f2 y) = true := by
  intro n hn
  dsimp only
  let f2 : Fin (2 * n + 1) → Fin (2 * n + 1) := fun u =>
    if hu : u.val < n then ⟨PEqualNP.Outside.L_lib_25160_aux.reflC n u.val,
      lt_trans (PEqualNP.Outside.L_lib_25160_aux.reflC_lt hn hu) (by omega)⟩
    else if hu2 : u.val < 2 * n then ⟨n + PEqualNP.Outside.L_lib_25160_aux.reflC n (u.val - n), by
      have := PEqualNP.Outside.L_lib_25160_aux.reflC_lt hn (by omega : u.val - n < n); omega⟩
    else ⟨2 * n, by omega⟩
  refine ⟨f2, ⟨2 * n, by omega⟩, ⟨0, by omega⟩, ?_, ?_, ?_, ?_⟩
  · simp [show ¬ (2 * n = n) by omega, show ¬ (0 = n) by omega]
  · ext
    simp [f2, show ¬ (2 * n < n) by omega, show ¬ (2 * n < 2 * n) by omega]
  · intro u v huv hne1 hne2
    have hun : u.val ≠ n := by intro h; simp [h] at huv
    have hvn : v.val ≠ n := by intro h; simp [h] at huv
    have hnot_xy : ¬ ((u.val = 2 * n ∧ v.val = 0) ∨ (v.val = 2 * n ∧ u.val = 0)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hne1 ⟨Fin.ext h1, Fin.ext h2⟩
      · exact hne2 ⟨Fin.ext h2, Fin.ext h1⟩
    simp only [hun, hvn, or_self, ↓reduceIte, hnot_xy] at huv
    refine ⟨huv, ?_⟩
    simp only [ite_eq_left_iff, Bool.false_eq_true, imp_false, Classical.not_not] at huv ⊢
    rcases huv with ⟨hu, hv, hadj⟩ | ⟨hu, hv1, hv2, hadj⟩ | ⟨hv, hu1, hu2, hadj⟩ | ⟨hu, hv1, hv2⟩ | ⟨hv, hu1, hu2⟩
    · left
      have hfu : (f2 u).val = PEqualNP.Outside.L_lib_25160_aux.reflC n u.val := by simp [f2, hu]
      have hfv : (f2 v).val = PEqualNP.Outside.L_lib_25160_aux.reflC n v.val := by simp [f2, hv]
      rw [hfu, hfv]
      exact ⟨PEqualNP.Outside.L_lib_25160_aux.reflC_lt hn hu,
             PEqualNP.Outside.L_lib_25160_aux.reflC_lt hn hv,
             PEqualNP.Outside.L_lib_25160_aux.reflC_adj hn hu hv hadj⟩
    · right; left
      have hfu : (f2 u).val = PEqualNP.Outside.L_lib_25160_aux.reflC n u.val := by simp [f2, hu]
      have hfv : (f2 v).val = n + PEqualNP.Outside.L_lib_25160_aux.reflC n (v.val - n) := by
        simp [f2, show ¬ (v.val < n) by omega, hv2]
      have hr := PEqualNP.Outside.L_lib_25160_aux.reflC_lt hn (by omega : v.val - n < n)
      rw [hfu, hfv, Nat.add_sub_cancel_left]
      exact ⟨PEqualNP.Outside.L_lib_25160_aux.reflC_lt hn hu, by omega, by omega,
             PEqualNP.Outside.L_lib_25160_aux.reflC_adj hn hu (by omega) hadj⟩
    · right; right; left
      have hfv : (f2 v).val = PEqualNP.Outside.L_lib_25160_aux.reflC n v.val := by simp [f2, hv]
      have hfu : (f2 u).val = n + PEqualNP.Outside.L_lib_25160_aux.reflC n (u.val - n) := by
        simp [f2, show ¬ (u.val < n) by omega, hu2]
      have hr := PEqualNP.Outside.L_lib_25160_aux.reflC_lt hn (by omega : u.val - n < n)
      rw [hfv, hfu, Nat.add_sub_cancel_left]
      exact ⟨PEqualNP.Outside.L_lib_25160_aux.reflC_lt hn hv, by omega, by omega,
             PEqualNP.Outside.L_lib_25160_aux.reflC_adj hn hv (by omega) hadj⟩
    · right; right; right; left
      have hfu : (f2 u).val = 2 * n := by simp [f2, hu, show ¬ (2 * n < n) by omega, show ¬ (2 * n < 2 * n) by omega]
      have hfv : (f2 v).val = n + PEqualNP.Outside.L_lib_25160_aux.reflC n (v.val - n) := by
        simp [f2, show ¬ (v.val < n) by omega, hv2]
      have hr := PEqualNP.Outside.L_lib_25160_aux.reflC_lt hn (by omega : v.val - n < n)
      rw [hfu, hfv]; omega
    · right; right; right; right
      have hfv : (f2 v).val = 2 * n := by simp [f2, hv, show ¬ (2 * n < n) by omega, show ¬ (2 * n < 2 * n) by omega]
      have hfu : (f2 u).val = n + PEqualNP.Outside.L_lib_25160_aux.reflC n (u.val - n) := by
        simp [f2, show ¬ (u.val < n) by omega, hu2]
      have hr := PEqualNP.Outside.L_lib_25160_aux.reflC_lt hn (by omega : u.val - n < n)
      rw [hfv, hfu]; omega
  · have hf0 : (f2 ⟨0, by omega⟩).val = 1 := by
      simp [f2, show 0 < n by omega, PEqualNP.Outside.L_lib_25160_aux.reflC]
    simp only [ite_eq_left_iff, Bool.false_eq_true, imp_false, Classical.not_not]
    left
    rw [hf0]
    exact ⟨by omega, by omega, Or.inl (Nat.mod_eq_of_lt (by omega))⟩
