import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24684 :
  ∀ (n r : ℕ) (f : ℕ → ℕ), (∀ a : ℕ, f a < n) →
    let t : ℕ := ((List.range r).map (fun i => f (i + 1) * n ^ i)).sum;
    t < n ^ r ∧ ∀ a : ℕ, 1 ≤ a → a ≤ r → PEqualNP.UniformTemplate.dig n t a = f a := by
  intro n r f hf
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (hf 0)
  induction r with
  | zero =>
    intro t
    exact ⟨by simp [t], fun a h1 h2 => by omega⟩
  | succ r ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hsum : ((List.range (r + 1)).map (fun i => f (i + 1) * n ^ i)).sum =
        ((List.range r).map (fun i => f (i + 1) * n ^ i)).sum + f (r + 1) * n ^ r := by
      rw [List.range_succ, List.map_append, List.sum_append]
      simp
    have hp : 0 < n ^ r := pow_pos hn r
    have hfr : f (r + 1) + 1 ≤ n := hf (r + 1)
    generalize hT : ((List.range r).map (fun i => f (i + 1) * n ^ i)).sum = T at ih1 ih2 hsum
    show ((List.range (r + 1)).map (fun i => f (i + 1) * n ^ i)).sum < n ^ (r + 1) ∧
      ∀ a : ℕ, 1 ≤ a → a ≤ r + 1 →
        PEqualNP.UniformTemplate.dig n ((List.range (r + 1)).map (fun i => f (i + 1) * n ^ i)).sum a = f a
    rw [hsum]
    refine ⟨?_, ?_⟩
    · calc T + f (r + 1) * n ^ r < n ^ r + f (r + 1) * n ^ r := by omega
        _ = (f (r + 1) + 1) * n ^ r := by ring
        _ ≤ n * n ^ r := Nat.mul_le_mul_right _ hfr
        _ = n ^ (r + 1) := by ring
    · intro a ha1 ha2
      unfold PEqualNP.UniformTemplate.dig
      rcases Nat.lt_or_ge a (r + 1) with h | h
      · have hd := ih2 a ha1 (by omega)
        unfold PEqualNP.UniformTemplate.dig at hd
        have hsplit : n ^ r = n ^ (a - 1) * (n * n ^ (r - a)) := by
          rw [← pow_succ', ← pow_add]
          congr 1
          omega
        have key : f (r + 1) * n ^ r = n ^ (a - 1) * (n * (f (r + 1) * n ^ (r - a))) := by
          rw [hsplit]
          ring
        rw [key, Nat.add_mul_div_left _ _ (pow_pos hn (a - 1)), Nat.add_mul_mod_self_left]
        exact hd
      · have ha : a = r + 1 := by omega
        subst ha
        simp only [Nat.add_sub_cancel]
        rw [Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt ih1, Nat.zero_add]
        exact Nat.mod_eq_of_lt (hf (r + 1))
