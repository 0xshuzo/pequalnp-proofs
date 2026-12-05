import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24664_aux

open PEqualNP.UniformTemplate

private lemma adj_symm (m u v : ℕ) : adj m u v = adj m v u := by
  unfold adj pairIdx
  rw [Nat.min_comm, Nat.max_comm, bne_comm]

private def enc3 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => enc3 f k + f k * 3 ^ k

private lemma enc3_lt (f : ℕ → ℕ) :
    ∀ k : ℕ, (∀ u < k, f u < 3) → enc3 f k < 3 ^ k
  | 0, _ => by simp [enc3]
  | k + 1, hf => by
    have ih := enc3_lt f k (fun u hu => hf u (by omega))
    have hfk : f k < 3 := hf k (by omega)
    have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
    simp only [enc3]
    nlinarith

private lemma dig_enc3 (f : ℕ → ℕ) :
    ∀ (k u : ℕ), u < k → (∀ w < k, f w < 3) → dig 3 (enc3 f k) (u + 1) = f u
  | 0, _, hu, _ => by omega
  | k + 1, u, hu, hf => by
    by_cases heq : u = k
    · subst heq
      unfold dig
      simp only [Nat.add_sub_cancel, enc3]
      have hlt := enc3_lt f u (fun w hw => hf w (by omega))
      have hpos : 0 < 3 ^ u := Nat.pow_pos (by omega)
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add,
        Nat.mod_eq_of_lt (hf u (by omega))]
    · have huk : u < k := by omega
      have hpow : 3 ^ k = 3 ^ u * 3 ^ (k - u) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      have hge1 : 1 ≤ k - u := by omega
      have h3div : 3 ∣ 3 ^ (k - u) := dvd_pow_self 3 (by omega)
      unfold dig
      simp only [Nat.add_sub_cancel, enc3]
      have hpos : 0 < 3 ^ u := Nat.pow_pos (by omega)
      rw [show f k * 3 ^ k = (f k * 3 ^ (k - u)) * 3 ^ u by rw [hpow]; ring, Nat.add_mul_div_right _ _ hpos]
      rcases h3div with ⟨q, hq⟩
      rw [hq, show f k * (3 * q) = 3 * (f k * q) by ring, Nat.add_mul_mod_self_left]
      exact dig_enc3 f k u huk (fun w hw => hf w (by omega))

private lemma threeCol_iff (n m : ℕ) :
    threeCol n m = true ↔
      ∃ f : ℕ → ℕ, (∀ u < n, f u < 3) ∧
        ∀ u v : ℕ, u < n → v < n → adj m u v = true → f u ≠ f v := by
  unfold threeCol
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  constructor
  · rintro ⟨c, _, hc⟩
    refine ⟨fun u => dig 3 c (u + 1), fun u _ => Nat.mod_lt _ (by omega), ?_⟩
    intro u v hu hv hadj
    rcases hc u hu v hv with hno | hne
    · rw [hadj] at hno; cases hno
    · exact hne
  · rintro ⟨f, hflt, hf⟩
    refine ⟨enc3 f n, enc3_lt f n hflt, ?_⟩
    intro u hu v hv
    by_cases hadj : adj m u v = true
    · right
      rw [dig_enc3 f n u hu hflt, dig_enc3 f n v hv hflt]
      exact hf u v hu hv hadj
    · left
      exact Bool.eq_false_iff.mpr hadj

lemma main_proof :
∀ (n m : ℕ) (s : ℕ → Bool), 1 ≤ n →
  (∃ u : ℕ, u < n ∧ s u = true) → (∃ v : ℕ, v < n ∧ s v = false) →
  (∀ u v : ℕ, u < n → v < n → s u = true → s v = false → PEqualNP.UniformTemplate.adj m u v = true) →
  (PEqualNP.UniformTemplate.threeCol n m = true ↔
    ((∀ u v : ℕ, u < n → v < n → s u = true → s v = true → PEqualNP.UniformTemplate.adj m u v = false) ∧
      ∃ c : ℕ → Bool, ∀ u v : ℕ, u < n → v < n → s u = false → s v = false → PEqualNP.UniformTemplate.adj m u v = true → c u ≠ c v) ∨
    ((∀ u v : ℕ, u < n → v < n → s u = false → s v = false → PEqualNP.UniformTemplate.adj m u v = false) ∧
      ∃ c : ℕ → Bool, ∀ u v : ℕ, u < n → v < n → s u = true → s v = true → PEqualNP.UniformTemplate.adj m u v = true → c u ≠ c v)) := by
  intro n m s _ ⟨u0, hu0, hsu0⟩ ⟨v0, hv0, hsv0⟩ hjoin
  rw [threeCol_iff]
  constructor
  · rintro ⟨f, hflt, hf⟩
    have hne0 : f u0 ≠ f v0 := hf u0 v0 hu0 hv0 (hjoin u0 v0 hu0 hv0 hsu0 hsv0)
    have hfu0 : f u0 < 3 := hflt u0 hu0
    have hfv0 : f v0 < 3 := hflt v0 hv0
    by_cases hex : ∃ u1 : ℕ, u1 < n ∧ s u1 = true ∧ f u1 ≠ f u0
    · right
      rcases hex with ⟨u1, hu1, hsu1, hne1⟩
      have hfu1 : f u1 < 3 := hflt u1 hu1
      have hne1v : f u1 ≠ f v0 := hf u1 v0 hu1 hv0 (hjoin u1 v0 hu1 hv0 hsu1 hsv0)
      have hconstF : ∀ v : ℕ, v < n → s v = false → f v = f v0 := by
        intro v hv hsv
        have hvlt := hflt v hv
        have h1 : f u0 ≠ f v := hf u0 v hu0 hv (hjoin u0 v hu0 hv hsu0 hsv)
        have h2 : f u1 ≠ f v := hf u1 v hu1 hv (hjoin u1 v hu1 hv hsu1 hsv)
        omega
      refine ⟨?_, ⟨fun u => decide (f u = f u0), ?_⟩⟩
      · intro u v hu hv hsu hsv
        by_contra hadj
        have hadjt : adj m u v = true := Bool.eq_true_of_not_eq_false hadj
        have hneq := hf u v hu hv hadjt
        rw [hconstF u hu hsu, hconstF v hv hsv] at hneq
        exact hneq rfl
      · intro u v hu hv hsu hsv hadj
        have hneq := hf u v hu hv hadj
        have hu_ne : f u ≠ f v0 := hf u v0 hu hv0 (hjoin u v0 hu hv0 hsu hsv0)
        have hv_ne : f v ≠ f v0 := hf v v0 hv hv0 (hjoin v v0 hv hv0 hsv hsv0)
        have hult := hflt u hu
        have hvlt := hflt v hv
        intro heq
        by_cases h1 : f u = f u0
        · have h2 : f v = f u0 := by
            have : decide (f v = f u0) = true := by simpa [h1] using heq.symm
            exact of_decide_eq_true this
          omega
        · have h2 : f v ≠ f u0 := by
            intro h2
            have : decide (f u = f u0) = true := by simpa [h2] using heq
            exact h1 (of_decide_eq_true this)
          omega
    · left
      have hconstT : ∀ u : ℕ, u < n → s u = true → f u = f u0 := by
        intro u hu hsu
        by_contra hne
        exact hex ⟨u, hu, hsu, hne⟩
      refine ⟨?_, ⟨fun v => decide (f v = f v0), ?_⟩⟩
      · intro u v hu hv hsu hsv
        by_contra hadj
        have hadjt : adj m u v = true := Bool.eq_true_of_not_eq_false hadj
        have hneq := hf u v hu hv hadjt
        rw [hconstT u hu hsu, hconstT v hv hsv] at hneq
        exact hneq rfl
      · intro u v hu hv hsu hsv hadj
        have hneq := hf u v hu hv hadj
        have hu_ne : f u0 ≠ f u := hf u0 u hu0 hu (hjoin u0 u hu0 hu hsu0 hsu)
        have hv_ne : f u0 ≠ f v := hf u0 v hu0 hv (hjoin u0 v hu0 hv hsu0 hsv)
        have hult := hflt u hu
        have hvlt := hflt v hv
        intro heq
        by_cases h1 : f u = f v0
        · have h2 : f v = f v0 := by
            have : decide (f v = f v0) = true := by simpa [h1] using heq.symm
            exact of_decide_eq_true this
          omega
        · have h2 : f v ≠ f v0 := by
            intro h2
            have : decide (f u = f v0) = true := by simpa [h2] using heq
            exact h1 (of_decide_eq_true this)
          omega
  · rintro (⟨hnoT, c, hc⟩ | ⟨hnoF, c, hc⟩)
    · refine ⟨fun u => if s u then 0 else if c u then 1 else 2, ?_, ?_⟩
      · intro u _; dsimp only; split_ifs <;> omega
      · intro u v hu hv hadj
        dsimp only
        cases hsu : s u <;> cases hsv : s v
        · have hne := hc u v hu hv hsu hsv hadj
          cases hcu : c u <;> cases hcv : c v <;> simp_all
        · simp only [Bool.false_eq_true, ite_false, ite_true]; split_ifs <;> omega
        · simp only [Bool.false_eq_true, ite_false, ite_true]; split_ifs <;> omega
        · have hno := hnoT u v hu hv hsu hsv
          rw [hadj] at hno; cases hno
    · refine ⟨fun u => if s u then (if c u then 1 else 2) else 0, ?_, ?_⟩
      · intro u _; dsimp only; split_ifs <;> omega
      · intro u v hu hv hadj
        dsimp only
        cases hsu : s u <;> cases hsv : s v
        · have hno := hnoF u v hu hv hsu hsv
          rw [hadj] at hno; cases hno
        · simp only [Bool.false_eq_true, ite_false, ite_true]; split_ifs <;> omega
        · simp only [Bool.false_eq_true, ite_false, ite_true]; split_ifs <;> omega
        · have hne := hc u v hu hv hsu hsv hadj
          cases hcu : c u <;> cases hcv : c v <;> simp_all

end PEqualNP.Outside.L_lib_24664_aux

theorem PEqualNP.Outside.L_lib_24664 :
∀ (n m : ℕ) (s : ℕ → Bool), 1 ≤ n →
  (∃ u : ℕ, u < n ∧ s u = true) → (∃ v : ℕ, v < n ∧ s v = false) →
  (∀ u v : ℕ, u < n → v < n → s u = true → s v = false → PEqualNP.UniformTemplate.adj m u v = true) →
  (PEqualNP.UniformTemplate.threeCol n m = true ↔
    ((∀ u v : ℕ, u < n → v < n → s u = true → s v = true → PEqualNP.UniformTemplate.adj m u v = false) ∧
      ∃ c : ℕ → Bool, ∀ u v : ℕ, u < n → v < n → s u = false → s v = false → PEqualNP.UniformTemplate.adj m u v = true → c u ≠ c v) ∨
    ((∀ u v : ℕ, u < n → v < n → s u = false → s v = false → PEqualNP.UniformTemplate.adj m u v = false) ∧
      ∃ c : ℕ → Bool, ∀ u v : ℕ, u < n → v < n → s u = true → s v = true → PEqualNP.UniformTemplate.adj m u v = true → c u ≠ c v)) :=
  PEqualNP.Outside.L_lib_24664_aux.main_proof
