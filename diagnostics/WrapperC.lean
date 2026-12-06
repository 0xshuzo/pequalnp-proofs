import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_714_aux

private theorem logBudget {k : ℕ} (hk : 10000 ≤ k) :
    let T := Nat.ceil ((k : ℝ) * Real.logb 2 ((k^2 : ℕ) : ℝ)) + 2
    let a := Nat.ceil ((241 / 100 : ℝ) * (((k*k^2 : ℕ) : ℝ) *
      Real.logb 2 ((k-1 : ℕ) : ℝ) + Real.logb 2 (T : ℝ) + 1))
    T ≤ k^3 ∧ a ≤ k^5 ∧
    8 * ((k-1 : ℕ) : ℝ) * Real.log (3 * (k : ℝ) * ((k-1 : ℕ) : ℝ)) ≤ ((k^2 : ℕ) : ℝ) := by
  dsimp only
  let T := Nat.ceil ((k : ℝ) * Real.logb 2 ((k^2 : ℕ) : ℝ)) + 2
  have hK : (10000 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : (0 : ℝ) < k := by linarith
  have hkm : ((k-1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog : Real.log (k : ℝ) ≤ (k : ℝ) / 24 := by
    have hh := Real.log_le_sub_one_of_pos (div_pos hpos (by norm_num : (0:ℝ)<64))
    rw [Real.log_div (ne_of_gt hpos) (by norm_num : (64:ℝ) ≠ 0)] at hh
    have h64 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<64)
    linarith
  have hpowers (j : ℕ) (hj : j ≤ 3) : Real.logb 2 ((k:ℝ)^j) ≤ k := by
    rw [Real.logb, Real.log_pow]
    apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).2
    have hl0 := Real.log_nonneg (by linarith : (1:ℝ) ≤ k)
    have hj' : (j : ℝ) ≤ 3 := by exact_mod_cast hj
    nlinarith [mul_le_mul_of_nonneg_right hj' hl0, mul_le_mul_of_nonneg_left h2 hpos.le]
  have hT0 : 0 < T := by dsimp [T]; omega
  have hT : T ≤ k^3 := by
    have h2' := hpowers 2 (by decide)
    have hceil : Nat.ceil ((k : ℝ) * Real.logb 2 ((k^2 : ℕ) : ℝ)) ≤ k^2 := by
      apply Nat.ceil_le.mpr
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h2' hpos.le]
    dsimp [T]
    have hn : k^2 * 2 ≤ k^2*k := Nat.mul_le_mul_left _ (by omega)
    have hs : 2 ≤ k^2 := by nlinarith [Nat.mul_le_mul hk hk]
    nlinarith [hn]
  refine ⟨hT, ?_, ?_⟩
  · have ht : (T:ℝ) ≤ (k:ℝ)^3 := by exact_mod_cast hT
    have lT : Real.logb 2 (T:ℝ) ≤ (k:ℝ) := by
      apply le_trans _ (hpowers 3 (by decide))
      exact div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hT0) ht) (by linarith : 0 ≤ Real.log 2)
    have lm : Real.logb 2 ((k-1 : ℕ):ℝ) ≤ (k:ℝ) := by
      apply le_trans _ (by simpa using hpowers 1 (by decide))
      rw [hkm]
      exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by linarith)) (by linarith : 0 ≤ Real.log 2)
    apply Nat.ceil_le.mpr
    change (241 / 100 : ℝ) * (((k*k^2 : ℕ) : ℝ) * Real.logb 2 ((k-1:ℕ):ℝ) +
      Real.logb 2 (T:ℝ) + 1) ≤ ((k^5:ℕ):ℝ)
    push_cast
    have hh := mul_le_mul_of_nonneg_left lm (by positivity : 0 ≤ (k:ℝ)*(k:ℝ)^2)
    have hp : (k:ℝ) ≤ (k:ℝ)^4 := by
      simpa using (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ k) (by decide : 1 ≤ 4))
    have hm := mul_le_mul_of_nonneg_right (show (10:ℝ) ≤ k by linarith) (by positivity : 0 ≤ (k:ℝ)^4)
    nlinarith
  · rw [hkm, Nat.cast_pow]
    have hl : Real.log (3 * (k:ℝ) * ((k:ℝ)-1)) ≤ Real.log ((k:ℝ)^3) := by
      apply Real.log_le_log (mul_pos (mul_pos (by norm_num : (0:ℝ)<3) hpos) (by linarith))
      nlinarith [mul_le_mul_of_nonneg_right (show (3:ℝ) ≤ k by linarith) (by positivity : 0 ≤ (k:ℝ)^2)]
    rw [Real.log_pow] at hl
    have hu : Real.log (3 * (k:ℝ) * ((k:ℝ)-1)) ≤ (k:ℝ)/8 := by norm_num at hl; linarith
    nlinarith [mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ 8*((k:ℝ)-1) by linarith)]

private theorem errorBudget (C k t m s : ℕ) (hk : 10000 ≤ k) (hm : 2*m^2 ≤ k)
    (hs : s ≤ k^C) (ht : 8*(C+3)^2*2^t ≤ k)
    (hconst : 8*m^2*((C+3)*(C+3-1))^(C+3) ≤ k) :
    let e := (((C+3)*(C+3-1):ℕ):ℝ) / (2*((k-1:ℕ):ℝ))
    (2:ℝ)^t * e ≤ 1/8 ∧
    (s:ℝ)*(m:ℝ)^2*4^t*e^(C+3) ≤ 1/8 ∧
    ∀ a : ℕ, a ≤ k^5 → 2*(a:ℝ)*((s:ℝ)*(m:ℝ)^2*4^t/((k^2:ℕ):ℝ)^(C+3+1)) ≤ 1 := by
  let B := (C+3)*(C+3-1)
  let e := (B:ℝ) / (2*((k-1:ℕ):ℝ))
  change _ * e ≤ _ ∧ _ * e^(C+3) ≤ _ ∧ _
  have hK : (10000:ℝ) ≤ k := by exact_mod_cast hk
  have h0 : (0:ℝ) < k := by linarith
  have hden : (k:ℝ) ≤ 2*((k-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num; linarith
  have hB : B ≤ (C+3)^2 := by dsimp [B]; rw [pow_two]; exact Nat.mul_le_mul_left _ (by omega)
  have hB8 : 8*B*2^t ≤ k := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hB)).trans ht
  have h8 : (8:ℝ)*(B:ℝ)*2^t ≤ k := by exact_mod_cast hB8
  have h2n : 2^t ≤ k :=
    (show 2^t ≤ 8*(C+3)^2*2^t by
      exact Nat.le_mul_of_pos_left _ (by positivity)).trans ht
  have h2 : (2:ℝ)^t ≤ k := by exact_mod_cast h2n
  have h4 : (4:ℝ)^t ≤ (k:ℝ)^2 := by
    calc
      (4:ℝ)^t = ((2:ℝ)^t)^2 := by calc
        (4:ℝ)^t = ((2:ℝ)^2)^t := by norm_num
        _ = _ := by rw [← pow_mul, Nat.mul_comm 2 t, pow_mul]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h2 _
  have he0 : 0 ≤ e := by dsimp [e]; positivity
  have he : e ≤ (B:ℝ)/(k:ℝ) := by
    exact div_le_div_of_nonneg_left (by positivity) h0 hden
  have hsr : (s:ℝ) ≤ (k:ℝ)^C := by exact_mod_cast hs
  have hcr : (8:ℝ)*(m:ℝ)^2*(B:ℝ)^(C+3) ≤ k := by exact_mod_cast hconst
  have hm' : (2:ℝ)*(m:ℝ)^2 ≤ k := by exact_mod_cast hm
  refine ⟨?_, ?_, ?_⟩
  · calc
      (2:ℝ)^t * e ≤ (2:ℝ)^t * ((B:ℝ)/(k:ℝ)) := by gcongr
      _ ≤ _ := by rw [← mul_div_assoc]; apply (div_le_iff₀ h0).2; linarith
  · calc
      (s:ℝ)*(m:ℝ)^2*4^t*e^(C+3) ≤
          (k:ℝ)^C*(m:ℝ)^2*(k:ℝ)^2*((B:ℝ)/(k:ℝ))^(C+3) := by gcongr
      _ ≤ _ := by
        rw [div_pow, ← mul_div_assoc]
        apply (div_le_iff₀ (pow_pos h0 _)).2
        rw [pow_add (k:ℝ) C 3]
        have hh := mul_le_mul_of_nonneg_left hcr (by positivity : 0 ≤ (k:ℝ)^C*(k:ℝ)^2)
        nlinarith
  · intro a ha
    have har : (a:ℝ) ≤ (k:ℝ)^5 := by exact_mod_cast ha
    push_cast
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).2
    rw [one_mul]
    calc
      2*(a:ℝ)*((s:ℝ)*(m:ℝ)^2*4^t) ≤ 2*(k:ℝ)^5*((k:ℝ)^C*(m:ℝ)^2*(k:ℝ)^2) := by gcongr
      _ ≤ (k:ℝ)^C*(k:ℝ)^8 := by
        nlinarith [mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ (k:ℝ)^C*(k:ℝ)^7)]
      _ ≤ ((k:ℝ)^2)^(C+3+1) := by
        rw [← pow_add, ← pow_mul]
        apply pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ k)
        omega

theorem conditional (lower : ∀ C : ℕ, ∃ k₀ : ℕ, ∀ (k M l p t r d Δ : ℕ) (D : PEqualNP.CircuitLowerBounds.Circuit)
  (v : Fin t → Fin r → (Fin d → ZMod 2)) (τ : Fin t → (Fin d → ZMod 2))
  (lab : Fin t → Fin r → ℕ) (pos : Fin t → ℕ) (level : Fin t → ℕ),
  k₀ ≤ k → 2 ≤ l → l < k → 2 ≤ p → 1 ≤ t →
  PEqualNP.MetaComplexity.Monotone2 D →
  (∀ i : Fin t, level i < Δ) →
  (∀ (i : Fin t) (j : Fin r), lab i j < pos i) →
  (∀ (i : Fin t) (j : Fin r) (i' : Fin t),
    lab i j = k * M * (k * M - 1) / 2 + (i' : ℕ) → level i' < level i) →
  (∀ i : Fin t, ∀ G ∈ D.gates.take (pos i - (k * M * (k * M - 1) / 2 + t)), ∀ i' : Fin t,
    k * M * (k * M - 1) / 2 + (i' : ℕ) ∈ G.inputs → level i' < level i) →
  (∀ (P : Fin k → Fin M) (x : Fin (k * M * (k * M - 1) / 2) → Bool) (b : Fin t → Bool),
    (∀ e : Fin (k * M * (k * M - 1) / 2), x e = decide (∃ u₁ u₂ : Fin (k * M),
      (u₁ : ℕ) < (u₂ : ℕ) ∧ (u₂ : ℕ) * ((u₂ : ℕ) - 1) / 2 + (u₁ : ℕ) = (e : ℕ) ∧
      u₁ ∈ Finset.univ.image (fun i : Fin k => finProdFinEquiv (i, P i)) ∧
      u₂ ∈ Finset.univ.image (fun i : Fin k => finProdFinEquiv (i, P i)))) →
    (∀ i : Fin t, b i = true ↔ τ i ∈ Submodule.span (ZMod 2) (Set.image (v i)
      {j : Fin r | (D.wires (List.ofFn x ++ List.ofFn b)).getD (lab i j) false = true})) →
    D.eval (List.ofFn x ++ List.ofFn b) = true) →
  (∀ (χ : Fin (k * M) → Fin (k - 1)) (x : Fin (k * M * (k * M - 1) / 2) → Bool) (b : Fin t → Bool),
    (∀ e : Fin (k * M * (k * M - 1) / 2), x e = decide (∃ u₁ u₂ : Fin (k * M),
      (u₁ : ℕ) < (u₂ : ℕ) ∧ (u₂ : ℕ) * ((u₂ : ℕ) - 1) / 2 + (u₁ : ℕ) = (e : ℕ) ∧ χ u₁ ≠ χ u₂)) →
    (∀ i : Fin t, b i = true ↔ τ i ∈ Submodule.span (ZMod 2) (Set.image (v i)
      {j : Fin r | (D.wires (List.ofFn x ++ List.ofFn b)).getD (lab i j) false = true})) →
    D.eval (List.ofFn x ++ List.ofFn b) = false) →
  (2 : ℝ) ^ t * (((l * (l - 1) : ℕ) : ℝ) / (2 * ((k - 1 : ℕ) : ℝ))) ≤ 1 / 8 →
  (D.size : ℝ) * ((Nat.factorial l * (p - 1) ^ l : ℕ) : ℝ) ^ 2 * 4 ^ t *
      (((l * (l - 1) : ℕ) : ℝ) / (2 * ((k - 1 : ℕ) : ℝ))) ^ p ≤ 1 / 8 →
  2 * (Nat.ceil ((241 / 100 : ℝ) * (((k * M : ℕ) : ℝ) * Real.logb 2 ((k - 1 : ℕ) : ℝ) +
        Real.logb 2 ((Nat.ceil ((k : ℝ) * Real.logb 2 (M : ℝ)) + 2 : ℕ) : ℝ) + 1)) : ℝ) *
      ((D.size : ℝ) * ((Nat.factorial l * (p - 1) ^ l : ℕ) : ℝ) ^ 2 * 4 ^ t / (M : ℝ) ^ (l + 1)) ≤ 1 →
  8 * ((k - 1 : ℕ) : ℝ) * Real.log (3 * (k : ℝ) * ((k - 1 : ℕ) : ℝ)) ≤ (M : ℝ) →
  k ^ C < (Nat.ceil ((k : ℝ) * Real.logb 2 (M : ℝ)) + 2) *
    Nat.ceil ((241 / 100 : ℝ) * (((k * M : ℕ) : ℝ) * Real.logb 2 ((k - 1 : ℕ) : ℝ) +
      Real.logb 2 ((Nat.ceil ((k : ℝ) * Real.logb 2 (M : ℝ)) + 2 : ℕ) : ℝ) + 1)) *
    (l.choose 2 * (r * (Nat.factorial l * (p - 1) ^ l) * 2 ^ t * (t + 1)) ^ Δ)) : ∀ C Δ : ℕ, ∃ k₀ : ℕ, ∀ (k t r d : ℕ) (D : PEqualNP.CircuitLowerBounds.Circuit)
  (v : Fin t → Fin r → (Fin d → ZMod 2)) (τ : Fin t → (Fin d → ZMod 2))
  (lab : Fin t → Fin r → ℕ) (pos : Fin t → ℕ) (level : Fin t → ℕ),
  k₀ ≤ k → 1 ≤ t → 8 * (C + 3) ^ 2 * 2 ^ t ≤ k →
  PEqualNP.MetaComplexity.Monotone2 D →
  (∀ i : Fin t, level i < Δ) →
  (∀ (i : Fin t) (j : Fin r), lab i j < pos i) →
  (∀ (i : Fin t) (j : Fin r) (i' : Fin t),
    lab i j = k * k ^ 2 * (k * k ^ 2 - 1) / 2 + (i' : ℕ) → level i' < level i) →
  (∀ i : Fin t, ∀ G ∈ D.gates.take (pos i - (k * k ^ 2 * (k * k ^ 2 - 1) / 2 + t)), ∀ i' : Fin t,
    k * k ^ 2 * (k * k ^ 2 - 1) / 2 + (i' : ℕ) ∈ G.inputs → level i' < level i) →
  (∀ (P : Fin k → Fin (k ^ 2)) (x : Fin (k * k ^ 2 * (k * k ^ 2 - 1) / 2) → Bool) (b : Fin t → Bool),
    (∀ e : Fin (k * k ^ 2 * (k * k ^ 2 - 1) / 2), x e = decide (∃ u₁ u₂ : Fin (k * k ^ 2),
      (u₁ : ℕ) < (u₂ : ℕ) ∧ (u₂ : ℕ) * ((u₂ : ℕ) - 1) / 2 + (u₁ : ℕ) = (e : ℕ) ∧
      u₁ ∈ Finset.univ.image (fun i : Fin k => finProdFinEquiv (i, P i)) ∧
      u₂ ∈ Finset.univ.image (fun i : Fin k => finProdFinEquiv (i, P i)))) →
    (∀ i : Fin t, b i = true ↔ τ i ∈ Submodule.span (ZMod 2) (Set.image (v i)
      {j : Fin r | (D.wires (List.ofFn x ++ List.ofFn b)).getD (lab i j) false = true})) →
    D.eval (List.ofFn x ++ List.ofFn b) = true) →
  (∀ (χ : Fin (k * k ^ 2) → Fin (k - 1)) (x : Fin (k * k ^ 2 * (k * k ^ 2 - 1) / 2) → Bool) (b : Fin t → Bool),
    (∀ e : Fin (k * k ^ 2 * (k * k ^ 2 - 1) / 2), x e = decide (∃ u₁ u₂ : Fin (k * k ^ 2),
      (u₁ : ℕ) < (u₂ : ℕ) ∧ (u₂ : ℕ) * ((u₂ : ℕ) - 1) / 2 + (u₁ : ℕ) = (e : ℕ) ∧ χ u₁ ≠ χ u₂)) →
    (∀ i : Fin t, b i = true ↔ τ i ∈ Submodule.span (ZMod 2) (Set.image (v i)
      {j : Fin r | (D.wires (List.ofFn x ++ List.ofFn b)).getD (lab i j) false = true})) →
    D.eval (List.ofFn x ++ List.ofFn b) = false) →
  k ^ C < D.size ∨ k ^ C < r := by
  classical
  intro C Δ
  let l := C + 3
  let m := l.factorial * (l-1)^l
  let E := (C+3)*Δ + 9
  obtain ⟨kBase, hBase⟩ := lower E
  refine ⟨kBase + 10000 + 2*m^2 + 8*m^2*(l*(l-1))^l + l.choose 2 + l + m + 1, ?_⟩
  intro k t r d D v τ lab pos level hk ht hfrac hmono hlev hlab hdep hpre hpos hneg
  by_contra! contra
  obtain ⟨hs, hr⟩ := contra
  have hk0 : 10000 ≤ k := by omega
  have hkb : kBase ≤ k := by omega
  have hl : l < k := by omega
  have hm : 2*m^2 ≤ k := by omega
  have hc : 8*m^2*(l*(l-1))^l ≤ k := by omega
  have hmn : m ≤ k := by omega
  have hln : l.choose 2 ≤ k := by omega
  let T := Nat.ceil ((k : ℝ) * Real.logb 2 ((k^2 : ℕ) : ℝ)) + 2
  let a := Nat.ceil ((241 / 100 : ℝ) * (((k*k^2 : ℕ) : ℝ) *
      Real.logb 2 ((k-1 : ℕ) : ℝ) + Real.logb 2 (T : ℝ) + 1))
  obtain ⟨hT, ha, hlog⟩ := PEqualNP.Outside.L_clb_714_aux.logBudget hk0
  obtain ⟨he, hsmall, hratio⟩ := PEqualNP.Outside.L_clb_714_aux.errorBudget C k t m D.size hk0 hm hs hfrac hc
  have hbig := hBase k (k^2) l l t r d Δ D v τ lab pos level hkb
      (show 2 ≤ l by dsimp [l]; omega) hl (show 2 ≤ l by dsimp [l]; omega) ht
      hmono hlev hlab hdep hpre hpos hneg he hsmall (hratio a ha) hlog
  change k^E < T*a*(l.choose 2*(r*m*2^t*(t+1))^Δ) at hbig
  have hw : 2^t ≤ k := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 8*(C+3)^2)).trans hfrac
  have ht1 : t+1 ≤ k := le_trans (show t+1 ≤ 2^t from Nat.lt_two_pow_self) hw
  have hrow : r*m*2^t*(t+1) ≤ k^(C+3) := by
    calc
      _ ≤ k^C*k*k*k := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hr hmn) hw) ht1
      _ = _ := by rw [pow_add]; ring
  have hcost : T*a*(l.choose 2*(r*m*2^t*(t+1))^Δ) ≤ k^E := by
    calc
      _ ≤ k^3*k^5*(k*(k^(C+3))^Δ) :=
        Nat.mul_le_mul (Nat.mul_le_mul hT ha) (Nat.mul_le_mul hln (Nat.pow_le_pow_left hrow _))
      _ = _ := by
        dsimp only [E]
        rw [pow_add k ((C+3)*Δ) 9, pow_mul k (C+3) Δ]
        ring
  exact (not_lt_of_ge hcost) hbig

end PEqualNP.Outside.L_clb_714_aux
