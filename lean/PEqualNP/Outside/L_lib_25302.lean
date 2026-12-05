import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25302 :
  ∀ (n : ℕ) (R : ℕ → ℕ → Prop), (∀ u v : ℕ, R u v → u < n ∧ v < n) →
    ∀ (l : ℕ) (w : ℕ → ℕ), l % 2 = 1 → w 0 = w l → (∀ i : ℕ, i < l → R (w i) (w (i + 1))) →
    ∃ (l2 : ℕ) (w2 : ℕ → ℕ), l2 ≤ n ∧ l2 % 2 = 1 ∧ w2 0 = w2 l2 ∧ ∀ i : ℕ, i < l2 → R (w2 i) (w2 (i + 1)) := by
  intro n R hR l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro w hl hw hstep
    by_cases hln : l ≤ n
    · exact ⟨l, w, hln, hl, hw, hstep⟩
    · push_neg at hln
      have hlt : ∀ k, k < l → w k < n := fun k hk => (hR _ _ (hstep k hk)).1
      obtain ⟨i, j, hij, hjl, hwij⟩ : ∃ i j, i < j ∧ j < l ∧ w i = w j := by
        obtain ⟨x, y, hxy, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
          (fun k : Fin l => (⟨w k, hlt k k.isLt⟩ : Fin n)) (by simpa using hln)
        have he' : w x = w y := congrArg Fin.val he
        have hxy' : x.val ≠ y.val := fun h => hxy (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hxy' with h | h
        · exact ⟨x, y, h, y.isLt, he'⟩
        · exact ⟨y, x, h, x.isLt, he'.symm⟩
      rcases (show (j - i) % 2 = 1 ∨ (l - (j - i)) % 2 = 1 by omega) with h | h
      · refine ih (j - i) (by omega) (fun k => w (i + k)) h ?_ ?_
        · show w (i + 0) = w (i + (j - i))
          have e : i + (j - i) = j := by omega
          rw [Nat.add_zero, e]
          exact hwij
        · intro k hk
          exact hstep (i + k) (by omega)
      · refine ih (l - (j - i)) (by omega) (fun k => if k < i then w k else w (k + (j - i))) h ?_ ?_
        · show (if 0 < i then w 0 else w (0 + (j - i))) =
            (if l - (j - i) < i then w (l - (j - i)) else w (l - (j - i) + (j - i)))
          have e : l - (j - i) + (j - i) = l := by omega
          rw [if_neg (show ¬(l - (j - i) < i) by omega), e, ← hw]
          by_cases h0 : 0 < i
          · rw [if_pos h0]
          · rw [if_neg h0]
            have e0 : i = 0 := by omega
            subst e0
            rw [Nat.zero_add, Nat.sub_zero]
            exact hwij.symm
        · intro k hk
          show R (if k < i then w k else w (k + (j - i))) (if k + 1 < i then w (k + 1) else w (k + 1 + (j - i)))
          by_cases h1 : k + 1 < i
          · rw [if_pos (show k < i by omega), if_pos h1]
            exact hstep k (by omega)
          · by_cases h2 : k < i
            · rw [if_pos h2, if_neg h1]
              have e : k + 1 + (j - i) = j := by omega
              have e2 : i = k + 1 := by omega
              rw [e, ← hwij, e2]
              exact hstep k (by omega)
            · rw [if_neg h2, if_neg h1]
              have e : k + 1 + (j - i) = k + (j - i) + 1 := by omega
              rw [e]
              exact hstep _ (by omega)
