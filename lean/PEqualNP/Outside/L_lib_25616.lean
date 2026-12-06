import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25616_aux

open PEqualNP.UniformTemplate

private def encN (n : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => encN n f k + f k * n ^ k

private theorem encN_lt (n : ℕ) (hn : 0 < n) (f : ℕ → ℕ) (k : ℕ) (hf : ∀ i < k, f i < n) :
    encN n f k < n ^ k := by
  induction k with
  | zero => simp [encN]
  | succ k ih =>
    simp only [encN]
    have h1 : encN n f k < n ^ k := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have h2 : f k + 1 ≤ n := hf k (Nat.lt_succ_self k)
    have h3 : (f k + 1) * n ^ k ≤ n * n ^ k := Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul, Nat.one_mul] at h3
    rw [pow_succ']
    omega

private theorem dig_encN (n : ℕ) (hn : 0 < n) (f : ℕ → ℕ) (k : ℕ) (hf : ∀ i < k, f i < n) :
    ∀ u < k, dig n (encN n f k) (u + 1) = f u := by
  induction k with
  | zero => intro u hu; omega
  | succ k ih =>
    intro u hu
    simp only [encN, dig, Nat.add_sub_cancel]
    have hprev : encN n f k < n ^ k := encN_lt n hn f k (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    by_cases huk : u = k
    · subst huk
      have hpos : 0 < n ^ u := Nat.pow_pos hn
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hprev, Nat.zero_add]
      exact Nat.mod_eq_of_lt (hf u (Nat.lt_succ_self u))
    · have hult : u < k := by omega
      have hpow : n ^ k = n ^ u * (n * n ^ (k - 1 - u)) := by
        rw [← pow_succ', ← pow_add]
        congr 1; omega
      have hpos : 0 < n ^ u := Nat.pow_pos hn
      have hmul : f k * n ^ k = (f k * n ^ (k - 1 - u) * n) * n ^ u := by
        rw [hpow]; ring
      rw [hmul, Nat.add_mul_div_right _ _ hpos, Nat.add_mul_mod_self_right]
      exact ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)) u hult

theorem main_25616 (n m : ℕ) :
    threeCol n m = true ↔
      ∃ c : ℕ → Fin 3, ∀ u v : ℕ, u < n → v < n → adj m u v = true → c u ≠ c v := by
  dsimp only [threeCol]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨k, _, hall⟩
    refine ⟨fun u => ⟨dig 3 k (u + 1), Nat.mod_lt _ (by decide)⟩, ?_⟩
    intro u v hu hv hadj heq
    have h1 := List.all_eq_true.mp hall u (List.mem_range.mpr hu)
    have h2 := List.all_eq_true.mp h1 v (List.mem_range.mpr hv)
    have hval : dig 3 k (u + 1) = dig 3 k (v + 1) := congrArg Fin.val heq
    rw [hadj, hval] at h2
    simp at h2
  · rintro ⟨c, hc⟩
    refine ⟨encN 3 (fun u => (c u).val) n, List.mem_range.mpr (encN_lt 3 (by decide) _ n (fun u _ => (c u).isLt)), ?_⟩
    rw [List.all_eq_true]
    intro u hu
    rw [List.all_eq_true]
    intro v hv
    have hu' := List.mem_range.mp hu
    have hv' := List.mem_range.mp hv
    rw [dig_encN 3 (by decide) (fun u => (c u).val) n (fun u _ => (c u).isLt) u hu',
        dig_encN 3 (by decide) (fun u => (c u).val) n (fun u _ => (c u).isLt) v hv']
    cases hadj : adj m u v
    · simp
    · simp only [Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne]
      intro hval
      exact hc u v hu' hv' hadj (Fin.ext hval)

end PEqualNP.Outside.L_lib_25616_aux

theorem PEqualNP.Outside.L_lib_25616 : ∀ (n m : ℕ),
  (PEqualNP.UniformTemplate.threeCol n m = true ↔
   (∃ c : ℕ → Fin 3, ∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = true → c u ≠ c v)) := by
  intro n m
  exact PEqualNP.Outside.L_lib_25616_aux.main_25616 n m
