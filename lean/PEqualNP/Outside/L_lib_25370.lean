import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_25370

namespace PEqualNP.Outside.L_lib_25370

open Finset

lemma fourier {Ω : Type*} [Fintype Ω] (T : Ω → ℝ) (t L β r : ℝ) (hL : 0 < L) (hβ : 0 < β) (hr : 0 ≤ r)
    (h : ∀ θ : ℝ, |θ| ≤ 1 / L → ‖∑ ω, Complex.exp (((θ * T ω : ℝ) : ℂ) * Complex.I)‖
      ≤ (Fintype.card Ω : ℝ) * (Real.exp (-β * θ ^ 2) + r)) :
    ((univ.filter (fun ω => |T ω - t| ≤ L)).card : ℝ)
      ≤ (Fintype.card Ω : ℝ) * (2 * Real.sqrt (Real.pi / β) * L + 2 * r) := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 / L := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have haL : a * L = 1 := by rw [ha]; field_simp
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = a / 2 := ⟨_, rfl⟩
  have hbb : -b ≤ b := by linarith
  let k : ℝ → ℝ := fun y => ∫ x in (-b)..b, ∫ z in (-b)..b, Real.cos ((x - z) * y)
  have hk0 : ∀ y, 0 ≤ k y := by
    intro y
    have e : k y = (∫ x in (-b)..b, Real.cos (x * y)) ^ 2 + (∫ x in (-b)..b, Real.sin (x * y)) ^ 2 := by
      have inner : ∀ x : ℝ, (∫ z in (-b)..b, Real.cos ((x - z) * y))
          = Real.cos (x * y) * (∫ z in (-b)..b, Real.cos (z * y))
            + Real.sin (x * y) * (∫ z in (-b)..b, Real.sin (z * y)) := by
        intro x
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add]
        · congr 1
          funext z
          rw [sub_mul, Real.cos_sub]
        · exact Continuous.intervalIntegrable (by fun_prop) _ _
        · exact Continuous.intervalIntegrable (by fun_prop) _ _
      simp only [k, inner]
      rw [intervalIntegral.integral_add, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_mul_const]
      · ring
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
    rw [e]; positivity
  have hcont : ∀ y : ℝ, Continuous (fun x : ℝ => ∫ z in (-b)..b, Real.cos ((x - z) * y)) := by
    intro y
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry
    fun_prop
  have hk1 : ∀ y, |y| ≤ L → a ^ 2 / 2 ≤ k y := by
    intro y hy
    have key : ∀ x ∈ Set.Icc (-b) b, ∀ z ∈ Set.Icc (-b) b, (1/2 : ℝ) ≤ Real.cos ((x - z) * y) := by
      intro x hx z hz
      have h1 : |x - z| ≤ a := by
        rw [abs_le]
        constructor <;> linarith [hx.1, hx.2, hz.1, hz.2]
      have h2 : |(x - z) * y| ≤ 1 := by
        rw [abs_mul, ← haL]
        exact mul_le_mul h1 hy (abs_nonneg _) ha0.le
      have h3 := Real.one_sub_sq_div_two_le_cos (x := (x - z) * y)
      have h4 : ((x - z) * y) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg ((x - z) * y)]
      linarith
    have inner : ∀ x ∈ Set.Icc (-b) b, a / 2 ≤ ∫ z in (-b)..b, Real.cos ((x - z) * y) := by
      intro x hx
      have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
        (f := fun _ => (1/2 : ℝ)) (g := fun z => Real.cos ((x - z) * y)) hbb
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) (fun z hz => key x hx z hz)
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      have e : (b - -b) * (1/2) = a / 2 := by rw [hb]; ring
      linarith
    have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      (f := fun _ => a / 2) (g := fun x => ∫ z in (-b)..b, Real.cos ((x - z) * y)) hbb
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      ((hcont y).intervalIntegrable _ _) inner
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    have e : (b - -b) * (a/2) = a ^ 2 / 2 := by rw [hb]; ring
    simp only [k]
    linarith
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (Fintype.card Ω : ℝ) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  rw [← hN]
  have hpt : ∀ x z : ℝ, x ∈ Set.Icc (-b) b → z ∈ Set.Icc (-b) b →
      ∑ ω, Real.cos ((x - z) * (T ω - t)) ≤ N * (Real.exp (-β * (x - z) ^ 2) + r) := by
    intro x z hx hz
    have h1 : |x - z| ≤ 1 / L := by
      rw [← ha, abs_le]
      constructor <;> linarith [hx.1, hx.2, hz.1, hz.2]
    have h2 := h (x - z) h1
    rw [← hN] at h2
    refine le_trans ?_ h2
    have e : ∑ ω, Real.cos ((x - z) * (T ω - t))
        = (Complex.exp (((-((x-z) * t) : ℝ) : ℂ) * Complex.I)
            * ∑ ω, Complex.exp ((((x - z) * T ω : ℝ) : ℂ) * Complex.I)).re := by
      rw [mul_sum, Complex.re_sum]
      refine sum_congr rfl (fun ω _ => ?_)
      rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.exp_ofReal_mul_I_re]
      congr 1
      ring
    rw [e]
    refine le_trans (Complex.re_le_norm _) ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hgauss : ∀ x : ℝ, (∫ z in (-b)..b, Real.exp (-β * (x - z) ^ 2)) ≤ Real.sqrt (Real.pi / β) := by
    intro x
    rw [intervalIntegral.integral_of_le hbb, ← integral_gaussian β]
    have hi : MeasureTheory.Integrable (fun z : ℝ => Real.exp (-β * (x - z) ^ 2)) :=
      (integrable_exp_neg_mul_sq hβ).comp_sub_left x
    refine le_trans (MeasureTheory.setIntegral_le_integral hi
      (Filter.Eventually.of_forall (fun z => (Real.exp_pos _).le))) ?_
    exact le_of_eq (MeasureTheory.integral_sub_left_eq_self
      (fun z : ℝ => Real.exp (-β * z ^ 2)) MeasureTheory.volume x)
  have hsum : ∑ ω, k (T ω - t) ≤ a * (N * (Real.sqrt (Real.pi / β) + r * a)) := by
    have e : ∑ ω, k (T ω - t)
        = ∫ x in (-b)..b, ∫ z in (-b)..b, ∑ ω, Real.cos ((x - z) * (T ω - t)) := by
      simp only [k]
      rw [← intervalIntegral.integral_finsetSum
        (fun ω _ => (hcont (T ω - t)).intervalIntegrable _ _)]
      congr 1
      funext x
      rw [intervalIntegral.integral_finsetSum]
      intro ω _
      exact Continuous.intervalIntegrable (by fun_prop) _ _
    rw [e]
    have inner : ∀ x ∈ Set.Icc (-b) b, (∫ z in (-b)..b, ∑ ω, Real.cos ((x - z) * (T ω - t)))
        ≤ N * (Real.sqrt (Real.pi / β) + r * a) := by
      intro x hx
      have h1 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
        (f := fun z => ∑ ω, Real.cos ((x - z) * (T ω - t)))
        (g := fun z => N * (Real.exp (-β * (x - z) ^ 2) + r)) hbb
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) (fun z hz => hpt x z hx hz)
      refine le_trans h1 ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ hN0
      have e2 : (b - -b) * r = r * a := by rw [hb]; ring
      linarith [hgauss x]
    have hc2 : Continuous (fun x : ℝ => ∫ z in (-b)..b, ∑ ω, Real.cos ((x - z) * (T ω - t))) := by
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      unfold Function.uncurry
      fun_prop
    have h1 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      (g := fun _ => N * (Real.sqrt (Real.pi / β) + r * a)) hbb
      (hc2.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) inner
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have e2 : b - -b = a := by rw [hb]; ring
    rwa [e2] at h1
  have hlow : ((univ.filter (fun ω => |T ω - t| ≤ L)).card : ℝ) * (a^2/2) ≤ ∑ ω, k (T ω - t) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum (fun ω hω => hk1 _ (mem_filter.1 hω).2)) ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun ω _ _ => hk0 _)
  have hfin := le_trans hlow hsum
  have haa : 0 < a ^ 2 / 2 := by positivity
  refine le_of_mul_le_mul_right (le_trans hfin (le_of_eq ?_)) haa
  have hLa : L = 1 / a := by rw [ha]; field_simp
  rw [hLa]
  field_simp

lemma decouple {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    ‖∑ a, ∑ b, Complex.exp ((f a b : ℂ) * Complex.I)‖ ^ 2
      ≤ (Fintype.card β : ℝ) * ∑ a, ∑ a', ‖∑ b, Complex.exp (((f a b - f a' b : ℝ) : ℂ) * Complex.I)‖ := by
  rw [sum_comm]
  have h1 : ‖∑ b, ∑ a, Complex.exp ((f a b : ℂ) * Complex.I)‖ ^ 2
      ≤ (∑ b, ‖∑ a, Complex.exp ((f a b : ℂ) * Complex.I)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
  refine le_trans h1 (le_trans sq_sum_le_card_mul_sum_sq ?_)
  rw [card_univ]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h2 : ∀ b, ((‖∑ a, Complex.exp ((f a b : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ)
      = ∑ a, ∑ a', Complex.exp (((f a b - f a' b : ℝ) : ℂ) * Complex.I) := by
    intro b
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum]
    refine sum_congr rfl (fun a _ => sum_congr rfl (fun a' _ => ?_))
    rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    push_cast
    ring
  have h3 : ((∑ b, ‖∑ a, Complex.exp ((f a b : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ)
      = ∑ a, ∑ a', ∑ b, Complex.exp (((f a b - f a' b : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_sum]
    simp only [h2]
    rw [sum_comm]
    exact sum_congr rfl (fun a _ => sum_comm)
  have h4 := congrArg norm h3
  rw [Complex.norm_real, Real.norm_of_nonneg (sum_nonneg (fun _ _ => by positivity))] at h4
  rw [h4]
  exact le_trans (norm_sum_le _ _) (sum_le_sum (fun a _ => norm_sum_le _ _))

noncomputable def val (b : Bool) : ℝ := if b then 1 else 0

noncomputable def dd (b : Bool × Bool) : ℝ := val b.1 - val b.2

lemma half_norm (x : ℝ) (hx : |x| ≤ Real.pi) :
    ‖∑ b : Bool, Complex.exp (((val b * x : ℝ) : ℂ) * Complex.I)‖ ≤ 2 * Real.exp (-(x^2 / 20)) := by
  have e : ∑ b : Bool, Complex.exp (((val b * x : ℝ) : ℂ) * Complex.I)
      = Complex.exp (((x/2 : ℝ) : ℂ) * Complex.I) * ((2 * Real.cos (x/2) : ℝ) : ℂ) := by
    have v1 : val true = 1 := rfl
    have v0 : val false = 0 := rfl
    rw [Fintype.sum_bool, v1, v0, one_mul, zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.two_cos, mul_add,
      ← Complex.exp_add, ← Complex.exp_add]
    have a1 : ((x/2 : ℝ) : ℂ) * Complex.I + ((x/2 : ℝ) : ℂ) * Complex.I = (x:ℂ) * Complex.I := by
      push_cast; ring
    have a2 : ((x/2 : ℝ) : ℂ) * Complex.I + -((x/2 : ℝ) : ℂ) * Complex.I = 0 := by ring
    rw [a1, a2, Complex.exp_zero]
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hx2 : |x/2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_two]; linarith
  have hc : 0 ≤ Real.cos (x/2) := Real.cos_nonneg_of_mem_Icc (abs_le.1 hx2)
  rw [abs_of_nonneg (by linarith)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h1 := Real.cos_le_one_sub_mul_cos_sq (x := x/2) (by linarith [Real.pi_pos])
  refine le_trans h1 (le_trans ?_ (Real.add_one_le_exp _))
  have hp : Real.pi ^ 2 ≤ 10 := by
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have h2 : (1:ℝ)/5 ≤ 2 / Real.pi ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (x/2))]

lemma linear_char {κ : Type*} [Fintype κ] [DecidableEq κ] (c0 : ℝ) (c : κ → ℝ)
    (hc : ∀ k, |c k| ≤ Real.pi) :
    ‖∑ z : κ → Bool, Complex.exp (((c0 + ∑ k, val (z k) * c k : ℝ) : ℂ) * Complex.I)‖
      ≤ (Fintype.card (κ → Bool) : ℝ) * Real.exp (-((∑ k, (c k)^2) / 20)) := by
  have e : ∑ z : κ → Bool, Complex.exp (((c0 + ∑ k, val (z k) * c k : ℝ) : ℂ) * Complex.I)
      = Complex.exp ((c0 : ℂ) * Complex.I)
        * ∏ k, ∑ b : Bool, Complex.exp (((val b * c k : ℝ) : ℂ) * Complex.I) := by
    rw [Fintype.prod_sum, mul_sum]
    refine sum_congr rfl (fun z _ => ?_)
    rw [← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    rw [Complex.ofReal_add, add_mul, Complex.ofReal_sum, sum_mul]
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_prod]
  refine le_trans (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k _ => half_norm (c k) (hc k))) ?_
  rw [prod_mul_distrib, prod_const, ← Real.exp_sum, card_univ, Fintype.card_fun, Fintype.card_bool]
  push_cast
  rw [sum_neg_distrib, sum_div]

section coins
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma card_coins : (Fintype.card (ι → Bool × Bool) : ℝ) = 4 ^ Fintype.card ι := by
  rw [Fintype.card_fun]; norm_num [Fintype.card_prod]

lemma mgf (a : ι → ℝ) (t : ℝ) :
    ∑ r : ι → Bool × Bool, Real.exp (t * ∑ i, dd (r i) * a i)
      ≤ (Fintype.card (ι → Bool × Bool) : ℝ) * Real.exp (t^2 * (∑ i, (a i)^2) / 2) := by
  have e : ∑ r : ι → Bool × Bool, Real.exp (t * ∑ i, dd (r i) * a i)
      = ∏ i, ∑ b : Bool × Bool, Real.exp (t * (dd b * a i)) := by
    rw [Fintype.prod_sum]
    refine sum_congr rfl (fun r _ => ?_)
    rw [mul_sum, Real.exp_sum]
  have h1 : ∀ i, ∑ b : Bool × Bool, Real.exp (t * (dd b * a i)) ≤ 4 * Real.exp ((t * a i)^2/2) := by
    intro i
    have e2 : ∑ b : Bool × Bool, Real.exp (t * (dd b * a i)) = 2 + 2 * Real.cosh (t * a i) := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, dd, val, ite_true, Bool.false_eq_true, ite_false, sub_self, zero_mul,
        mul_zero, Real.exp_zero, sub_zero, one_mul, zero_sub, neg_mul, mul_neg]
      rw [Real.cosh_eq]; ring
    rw [e2]
    linarith [Real.one_le_cosh (t * a i), Real.cosh_le_exp_half_sq (t * a i)]
  rw [e]
  refine le_trans (prod_le_prod₀ (fun _ _ => sum_nonneg (fun _ _ => (Real.exp_pos _).le))
    (fun i _ => h1 i)) ?_
  rw [prod_mul_distrib, prod_const, ← Real.exp_sum, card_univ, card_coins]
  refine le_of_eq ?_
  congr 2
  rw [mul_sum, sum_div]
  exact sum_congr rfl (fun i _ => by ring)

lemma one_coord (i : ι) :
    ∑ r : ι → Bool × Bool, (dd (r i))^2 = (Fintype.card (ι → Bool × Bool) : ℝ) / 2 := by
  have key : ∀ f : Bool × Bool → ℝ, ∑ r : ι → Bool × Bool, f (r i)
      = (Fintype.card ({j // j ≠ i} → Bool × Bool) : ℝ) * ∑ b, f b := by
    intro f
    rw [← Equiv.sum_comp (Equiv.funSplitAt i (Bool × Bool)).symm, Fintype.sum_prod_type]
    have : ∀ (b : Bool × Bool) (g : {j // j ≠ i} → Bool × Bool),
        f ((Equiv.funSplitAt i (Bool × Bool)).symm (b, g) i) = f b := by
      intro b g
      simp [Equiv.funSplitAt, Equiv.piSplitAt]
    simp only [this, sum_const, card_univ, nsmul_eq_mul]
    rw [mul_sum]
  have h1 := key (fun b => (dd b)^2)
  have h2 := key (fun _ => 1)
  have e1 : ∑ b : Bool × Bool, (dd b)^2 = 2 := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, dd, val, ite_true, Bool.false_eq_true, ite_false]
    norm_num
  have e2 : ∑ _b : Bool × Bool, (1:ℝ) = 4 := by
    simp [Fintype.card_prod]
  rw [e1] at h1
  rw [e2] at h2
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one] at h2
  rw [h1, h2]; ring

lemma second (a : ι → ℝ) :
    ∑ r : ι → Bool × Bool, (∑ i, dd (r i) * a i)^2
      = (Fintype.card (ι → Bool × Bool) : ℝ) / 2 * ∑ i, (a i)^2 := by
  have cross : ∀ i k : ι, i ≠ k → ∑ r : ι → Bool × Bool, dd (r i) * dd (r k) = 0 := by
    intro i k hik
    let f : (ι → Bool × Bool) → (ι → Bool × Bool) := fun r => Function.update r i (r i).swap
    have hf : Function.Involutive f := by
      intro r
      funext j
      by_cases h : j = i
      · subst h; simp [f]
      · simp [f, Function.update_of_ne h]
    have h1 := Equiv.sum_comp (hf.toPerm f) (fun r : ι → Bool × Bool => dd (r i) * dd (r k))
    have h2 : ∀ r : ι → Bool × Bool, dd (f r i) * dd (f r k) = -(dd (r i) * dd (r k)) := by
      intro r
      have e1 : f r i = (r i).swap := by simp [f]
      have e2 : f r k = r k := by simp [f, Function.update_of_ne hik.symm]
      rw [e1, e2]
      simp only [dd, Prod.fst_swap, Prod.snd_swap]
      ring
    simp only [Function.Involutive.coe_toPerm, h2, sum_neg_distrib] at h1
    linarith
  have e : ∀ r : ι → Bool × Bool, (∑ i, dd (r i) * a i)^2
      = ∑ i, ∑ k, (a i * a k) * (dd (r i) * dd (r k)) := by
    intro r
    rw [sq, sum_mul_sum]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun k _ => by ring))
  simp only [e]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [sum_comm, sum_eq_single i]
  · rw [← mul_sum]
    have := one_coord i
    simp only [sq] at this ⊢
    rw [this]; ring
  · intro k _ hk
    rw [← mul_sum, cross i k hk.symm, mul_zero]
  · intro h; exact absurd (mem_univ i) h

end coins

lemma fourth {m : ℕ} (hm : 0 < m) (a : Fin m → ℝ) (ha : ∀ i, |a i| ≤ 2) :
    ∑ r : Fin m → Bool × Bool, (∑ i, dd (r i) * a i)^4
      ≤ (Fintype.card (Fin m → Bool × Bool) : ℝ) * (384 * (m:ℝ)^2) := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / Real.sqrt m := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; have := Real.sqrt_pos.2 hmR; positivity
  have ht2 : t^2 = 1/(m:ℝ) := by rw [ht, div_pow, Real.sq_sqrt hmR.le, one_pow]
  have ht4 : t^4 = 1/(m:ℝ)^2 := by
    rw [show t^4 = (t^2)^2 by ring, ht2, div_pow, one_pow]
  have hs : ∑ i, (a i)^2 ≤ 4 * (m:ℝ) := by
    have : ∀ i ∈ (univ : Finset (Fin m)), (a i)^2 ≤ 4 := by
      intro i _
      have := abs_le.1 (ha i)
      nlinarith
    refine le_trans (sum_le_sum this) ?_
    simp [mul_comm]
  have hexp : ∀ u : ℝ, u^2 = t^2 → Real.exp (u^2 * (∑ i, (a i)^2) / 2) ≤ 8 := by
    intro u hu
    have h1 : u^2 * (∑ i, (a i)^2) / 2 ≤ 2 := by
      rw [hu, ht2]
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), div_mul_eq_mul_div, one_mul, div_le_iff₀ hmR]
      linarith
    refine le_trans (Real.exp_le_exp.2 h1) ?_
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hpt : ∀ y : ℝ, y^4 ≤ 24 * (m:ℝ)^2 * (Real.exp (t * y) + Real.exp ((-t) * y)) := by
    intro y
    have h1 := Real.pow_div_factorial_le_exp (x := |t * y|) (abs_nonneg _) 4
    have h2 : Real.exp |t * y| ≤ Real.exp (t * y) + Real.exp ((-t) * y) := by
      rw [neg_mul]
      rcases abs_cases (t * y) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · linarith [Real.exp_pos (-(t*y))]
      · linarith [Real.exp_pos (t*y)]
    have h3 : |t * y|^4 = y^4 / (m:ℝ)^2 := by
      rw [Even.pow_abs (by decide : Even 4), mul_pow, ht4]; ring
    have h4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [h3, h4] at h1
    have h5 := le_trans h1 h2
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 24), div_le_iff₀ (by positivity)] at h5
    linarith
  refine le_trans (sum_le_sum (fun r _ => hpt (∑ i, dd (r i) * a i))) ?_
  rw [← mul_sum, sum_add_distrib]
  have h1 := mgf a t
  have h2 := mgf a (-t)
  have h3 := mul_le_mul_of_nonneg_left (hexp t rfl)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (Fin m → Bool × Bool)))
  have h4 := mul_le_mul_of_nonneg_left (hexp (-t) (by ring))
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (Fin m → Bool × Bool)))
  have h5 := mul_le_mul_of_nonneg_left (add_le_add (le_trans h1 h3) (le_trans h2 h4))
    (by positivity : (0:ℝ) ≤ 24 * (m:ℝ)^2)
  refine le_trans h5 (le_of_eq ?_)
  ring

lemma tail {m : ℕ} (hm : 0 < m) (a : Fin m → ℝ) (ha : ∀ i, |a i| ≤ 2) (R : ℝ) (hR : 0 ≤ R) :
    ((univ.filter (fun r : Fin m → Bool × Bool => R < |∑ i, dd (r i) * a i|)).card : ℝ)
      ≤ (Fintype.card (Fin m → Bool × Bool) : ℝ) * (2 * Real.exp (-(R^2/(8*(m:ℝ))))) := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = R / (4 * (m:ℝ)) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have hs : ∑ i, (a i)^2 ≤ 4 * (m:ℝ) := by
    have : ∀ i ∈ (univ : Finset (Fin m)), (a i)^2 ≤ 4 := by
      intro i _
      have := abs_le.1 (ha i)
      nlinarith
    refine le_trans (sum_le_sum this) ?_
    simp [mul_comm]
  have hpt : ∀ r : Fin m → Bool × Bool, (if R < |∑ i, dd (r i) * a i| then (1:ℝ) else 0)
      ≤ Real.exp (-(t*R)) * (Real.exp (t * ∑ i, dd (r i) * a i)
          + Real.exp ((-t) * ∑ i, dd (r i) * a i)) := by
    intro r
    split_ifs with h
    · generalize (∑ i, dd (r i) * a i) = y at h ⊢
      rw [mul_add, ← Real.exp_add, ← Real.exp_add]
      rcases lt_abs.1 h with h' | h'
      · have : 1 ≤ Real.exp (-(t*R) + t * y) := Real.one_le_exp (by nlinarith)
        linarith [Real.exp_pos (-(t*R) + (-t) * y)]
      · have : 1 ≤ Real.exp (-(t*R) + (-t) * y) := Real.one_le_exp (by nlinarith)
        linarith [Real.exp_pos (-(t*R) + t * y)]
    · positivity
  have h0 := sum_le_sum (s := univ) (fun r _ => hpt r)
  rw [sum_boole, ← mul_sum, sum_add_distrib] at h0
  refine le_trans h0 ?_
  have h1 := mgf a t
  have h2 := mgf a (-t)
  rw [neg_sq] at h2
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Real.exp_pos _).le) ?_
  have h3 : Real.exp (-(t*R)) * Real.exp (t^2 * (∑ i, (a i)^2) / 2) ≤ Real.exp (-(R^2/(8*(m:ℝ)))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have h4 : t^2 * (∑ i, (a i)^2) / 2 ≤ t^2 * (4 * (m:ℝ)) / 2 := by
      have := mul_le_mul_of_nonneg_left hs (sq_nonneg t)
      linarith
    have h5 : -(t*R) + t^2 * (4 * (m:ℝ)) / 2 = -(R^2/(8*(m:ℝ))) := by
      rw [ht]; field_simp; ring
    linarith
  have h6 := mul_le_mul_of_nonneg_left h3
    (by positivity : (0:ℝ) ≤ 2 * (Fintype.card (Fin m → Bool × Bool) : ℝ))
  refine le_trans (le_of_eq (by ring)) (le_trans h6 (le_of_eq (by ring)))

lemma row_laplace {m : ℕ} (hm : 0 < m) (w : Fin m → ℝ) (a : Fin m → Fin m → ℝ)
    (hw : ∀ j, |w j| ≤ 1) (ha : ∀ j i, |a j i| ≤ 2) (c1 : ℝ) (hc1 : 0 < c1) (hc1' : c1 ≤ 1)
    (hreg : c1 * (m:ℝ)^2 ≤ ∑ j, (w j)^2 * ∑ i, (a j i)^2)
    (lam : ℝ) (hlam : 0 ≤ lam) :
    ∑ r : Fin m → Bool × Bool, Real.exp (-(lam * ∑ j, (w j * ∑ i, dd (r i) * a j i)^2))
      ≤ (Fintype.card (Fin m → Bool × Bool) : ℝ)
          * Real.exp (-(min lam (c1 / (1536 * (m:ℝ)^2)) * (c1 * (m:ℝ)^2 / 4))) := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (Fintype.card (Fin m → Bool × Bool) : ℝ) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  obtain ⟨Y, hY⟩ : ∃ Y : (Fin m → Bool × Bool) → ℝ,
      Y = fun r => ∑ j, (w j * ∑ i, dd (r i) * a j i)^2 := ⟨_, rfl⟩
  have hY' : ∀ r, ∑ j, (w j * ∑ i, dd (r i) * a j i)^2 = Y r := fun r => by rw [hY]
  simp only [hY']
  rw [← hN]
  have hY0 : ∀ r, 0 ≤ Y r := fun r => by
    rw [← hY']; exact sum_nonneg (fun _ _ => sq_nonneg _)
  have h1 : N / 2 * (c1 * (m:ℝ)^2) ≤ ∑ r, Y r := by
    have e : ∑ r, Y r = N / 2 * ∑ j, (w j)^2 * ∑ i, (a j i)^2 := by
      simp only [← hY', mul_pow]
      rw [sum_comm, mul_sum]
      refine sum_congr rfl (fun j _ => ?_)
      rw [← mul_sum, second (a j), ← hN]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hreg (by positivity)
  have h2 : ∑ r, (Y r)^2 ≤ N * (384 * (m:ℝ)^4) := by
    have hb : ∀ r, (Y r)^2 ≤ (m:ℝ) * ∑ j, (∑ i, dd (r i) * a j i)^4 := by
      intro r
      have hle : Y r ≤ ∑ j, (∑ i, dd (r i) * a j i)^2 := by
        rw [← hY']
        refine sum_le_sum (fun j _ => ?_)
        rw [mul_pow]
        have : (w j)^2 ≤ 1 := by
          have := abs_le.1 (hw j)
          nlinarith
        exact mul_le_of_le_one_left (sq_nonneg _) this
      refine le_trans (pow_le_pow_left₀ (hY0 r) hle 2) (le_trans sq_sum_le_card_mul_sum_sq ?_)
      rw [card_univ, Fintype.card_fin]
      refine le_of_eq ?_
      congr 1
      exact sum_congr rfl (fun j _ => by ring)
    refine le_trans (sum_le_sum (fun r _ => hb r)) ?_
    rw [← mul_sum, sum_comm]
    have := sum_le_sum (s := univ) (fun j (_ : j ∈ (univ : Finset (Fin m))) => fourth hm (a j) (ha j))
    refine le_trans (mul_le_mul_of_nonneg_left this hmR.le) (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← hN]; ring
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = min lam (c1 / (1536 * (m:ℝ)^2)) := ⟨_, rfl⟩
  rw [← hl]
  have hl0 : 0 ≤ l := by rw [hl]; exact le_min hlam (by positivity)
  have hl1 : l ≤ lam := by rw [hl]; exact min_le_left _ _
  have hl2 : l * (1536 * (m:ℝ)^2) ≤ c1 := by
    have : l ≤ c1 / (1536 * (m:ℝ)^2) := by rw [hl]; exact min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  have hpt : ∀ r, Real.exp (-(lam * Y r)) ≤ 1 - l * Y r + l^2/2 * (Y r)^2 := by
    intro r
    have hx : 0 ≤ l * Y r := mul_nonneg hl0 (hY0 r)
    have h3 : Real.exp (-(lam * Y r)) ≤ Real.exp (-(l * Y r)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hl1 (hY0 r)))
    refine le_trans h3 ?_
    have h4 := Real.quadratic_le_exp_of_nonneg hx
    have h5 : Real.exp (-(l * Y r)) * Real.exp (l * Y r) = 1 := by
      rw [← Real.exp_add]; simp
    obtain ⟨x, hx'⟩ : ∃ x : ℝ, x = l * Y r := ⟨_, rfl⟩
    rw [← hx'] at h4 h5 hx
    have e : 1 - l * Y r + l^2/2 * (Y r)^2 = 1 - x + x^2/2 := by rw [hx']; ring
    rw [e, ← hx']
    have h6 : 1 ≤ (1 - x + x^2/2) * (1 + x + x^2/2) := by
      nlinarith [sq_nonneg (x^2)]
    have h7 : 0 ≤ 1 - x + x^2/2 := by nlinarith [sq_nonneg (x - 1)]
    have h8 := mul_le_mul_of_nonneg_left h4 h7
    have h9 : 1 ≤ (1 - x + x^2/2) * Real.exp x := le_trans h6 h8
    have h10 := mul_le_mul_of_nonneg_left h9 (Real.exp_pos (-x)).le
    rw [mul_one] at h10
    refine le_trans h10 (le_of_eq ?_)
    rw [mul_left_comm, h5, mul_one]
  refine le_trans (sum_le_sum (fun r _ => hpt r)) ?_
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const, card_univ, nsmul_eq_mul,
    mul_one, ← hN]
  have h3 := mul_le_mul_of_nonneg_left h1 hl0
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ l^2/2)
  have h5 : l^2/2 * (N * (384 * (m:ℝ)^4)) ≤ N * (l * (c1 * (m:ℝ)^2 / 4)) := by
    have := mul_le_mul_of_nonneg_left hl2 (by positivity : (0:ℝ) ≤ N * l * (m:ℝ)^2 / 8)
    have p : 0 ≤ N * l * (m:ℝ)^2 * c1 := by positivity
    nlinarith [this, p]
  have h6 : N * (1 - l * (c1 * (m:ℝ)^2 / 4)) ≤ N * Real.exp (-(l * (c1 * (m:ℝ)^2 / 4))) :=
    mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg _) hN0
  refine le_trans ?_ h6
  nlinarith [h3, h4, h5]

lemma coin_bound {m : ℕ} (hm : 0 < m)
    (T : (Fin m × Fin m → Bool) → (Fin m × Fin m → Bool) → ℝ)
    (u w M : Fin m → Fin m → ℝ)
    (hu : ∀ x i, |u x i| ≤ 1) (hw : ∀ x j, |w x j| ≤ 1) (hM : ∀ i j, |M i j| ≤ 2)
    (D0 : (Fin m × Fin m → Bool) → (Fin m × Fin m → Bool) → ℝ)
    (hT : ∀ η η' z, T η z - T η' z = D0 η η'
        + ∑ p : Fin m × Fin m, val (z p) *
          (w p.1 p.2 * ∑ i, dd (η (p.1, i), η' (p.1, i)) * (u p.1 i * M i p.2)))
    (c1 : ℝ) (hc1 : 0 < c1) (_hc2 : c1 ≤ 1)
    (hreg : ∀ x, c1 * (m:ℝ)^2 ≤ ∑ j, (w x j)^2 * ∑ i, (u x i * M i j)^2)
    (R : ℝ) (hR : 0 ≤ R) (θ : ℝ) (hθ : |θ| * R ≤ 1) :
    ‖∑ η, ∑ z, Complex.exp (((θ * T η z : ℝ) : ℂ) * Complex.I)‖
      ≤ (Fintype.card (Fin m × Fin m → Bool) : ℝ) * (Fintype.card (Fin m × Fin m → Bool) : ℝ)
        * (Real.exp (-(c1 * (m:ℝ)^3 / 160) * θ^2)
          + (Real.sqrt ((m:ℝ)^2 * (2 * Real.exp (-(R^2/(8*(m:ℝ))))))
             + Real.exp (-(c1^2 * (m:ℝ) / 12288)))) := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (Fintype.card (Fin m × Fin m → Bool) : ℝ) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  rw [← hN]
  have ha : ∀ x j i, |u x i * M i j| ≤ 2 := by
    intro x j i
    rw [abs_mul]
    have := mul_le_mul (hu x i) (hM i j) (abs_nonneg _) zero_le_one
    linarith
  obtain ⟨S, hS⟩ : ∃ S : (Fin m → Bool × Bool) → Fin m → Fin m → ℝ,
      S = fun r x j => ∑ i, dd (r i) * (u x i * M i j) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Fin m → (Fin m → Bool × Bool) → ℝ,
      Y = fun x r => ∑ j, (w x j * S r x j)^2 := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = θ^2 / 20 := ⟨_, rfl⟩
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  let e : (Fin m × Fin m → Bool) × (Fin m × Fin m → Bool) ≃ (Fin m → Fin m → Bool × Bool) :=
    (Equiv.arrowProdEquivProdArrow (Fin m × Fin m) (fun _ => Bool) (fun _ => Bool)).symm.trans
      (Equiv.curry (Fin m) (Fin m) (Bool × Bool))
  have he : ∀ η η' x i, e (η, η') x i = (η (x, i), η' (x, i)) := fun _ _ _ _ => rfl
  obtain ⟨Bad, hBad⟩ : ∃ Bad : (Fin m → Fin m → Bool × Bool) → Prop,
      Bad = fun ξ => ∃ p : Fin m × Fin m, R < |S (ξ p.1) p.1 p.2| := ⟨_, rfl⟩
  classical
  have hpt : ∀ η η', ‖∑ z, Complex.exp (((θ * T η z - θ * T η' z : ℝ) : ℂ) * Complex.I)‖
      ≤ N * ((if Bad (e (η, η')) then 1 else 0)
          + ∏ x, Real.exp (-(lam * Y x (e (η, η') x)))) := by
    intro η η'
    split_ifs with hb
    · have h1 : ‖∑ z, Complex.exp (((θ * T η z - θ * T η' z : ℝ) : ℂ) * Complex.I)‖ ≤ N := by
        refine le_trans (norm_sum_le _ _) ?_
        simp only [Complex.norm_exp_ofReal_mul_I, sum_const, card_univ, nsmul_eq_mul, mul_one]
        exact le_of_eq hN.symm
      refine le_trans h1 (le_mul_of_one_le_right hN0 ?_)
      have : 0 ≤ ∏ x, Real.exp (-(lam * Y x (e (η, η') x))) :=
        prod_nonneg (fun _ _ => (Real.exp_pos _).le)
      linarith
    · rw [zero_add]
      have hb' : ∀ p : Fin m × Fin m, |S (e (η, η') p.1) p.1 p.2| ≤ R := by
        intro p
        rw [hBad] at hb
        exact not_lt.1 (fun h => hb ⟨p, h⟩)
      obtain ⟨c, hc⟩ : ∃ c : Fin m × Fin m → ℝ,
          c = fun p => θ * (w p.1 p.2 * S (e (η, η') p.1) p.1 p.2) := ⟨_, rfl⟩
      have e1 : ∀ z, θ * T η z - θ * T η' z = θ * D0 η η' + ∑ p, val (z p) * c p := by
        intro z
        rw [← mul_sub, hT η η' z, mul_add, mul_sum]
        congr 1
        refine sum_congr rfl (fun p _ => ?_)
        simp only [hc, hS, he]
        ring
      have hcb : ∀ p, |c p| ≤ Real.pi := by
        intro p
        have h1 : |w p.1 p.2 * S (e (η, η') p.1) p.1 p.2| ≤ R := by
          rw [abs_mul]
          have := mul_le_mul (hw p.1 p.2) (hb' p) (abs_nonneg _) zero_le_one
          linarith
        have h2 : |c p| ≤ |θ| * R := by
          simp only [hc]
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        linarith [Real.pi_gt_three]
      simp only [e1]
      refine le_trans (linear_char _ c hcb) (le_of_eq ?_)
      rw [← hN, ← Real.exp_sum]
      congr 2
      rw [sum_neg_distrib, ← mul_sum]
      congr 1
      rw [Fintype.sum_prod_type, hlam]
      simp only [hc, hY, mul_sum, sum_div]
      refine sum_congr rfl (fun x _ => sum_congr rfl (fun j _ => ?_))
      ring
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (Fintype.card (Fin m → Bool × Bool) : ℝ) := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by
    rw [hQ, card_coins]; positivity
  have hQm : (Fintype.card (Fin m → Fin m → Bool × Bool) : ℝ) = Q^m := by
    rw [Fintype.card_fun, Fintype.card_fin, hQ, Nat.cast_pow]
  have hNQ : N * N = Q^m := by
    rw [← hQm, ← Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, hN]
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (m:ℝ)^2 * (2 * Real.exp (-(R^2/(8*(m:ℝ))))) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hbadsum : ∑ ξ, (if Bad ξ then (1:ℝ) else 0) ≤ Q^m * q := by
    have h1 : ∀ ξ, (if Bad ξ then (1:ℝ) else 0)
        ≤ ∑ p : Fin m × Fin m, (if R < |S (ξ p.1) p.1 p.2| then (1:ℝ) else 0) := by
      intro ξ
      split_ifs with h
      · rw [hBad] at h
        obtain ⟨p, hp⟩ := h
        refine le_trans ?_ (single_le_sum (fun p _ => ?_) (mem_univ p))
        · rw [ite_eq_left hp]
        · split_ifs <;> norm_num
      · exact sum_nonneg (fun p _ => by split_ifs <;> norm_num)
    refine le_trans (sum_le_sum (fun ξ _ => h1 ξ)) ?_
    rw [sum_comm]
    have h2 : ∀ p : Fin m × Fin m, ∑ ξ : Fin m → Fin m → Bool × Bool,
        (if R < |S (ξ p.1) p.1 p.2| then (1:ℝ) else 0)
          ≤ Q^m * (2 * Real.exp (-(R^2/(8*(m:ℝ))))) := by
      intro p
      have key : ∀ f : (Fin m → Bool × Bool) → ℝ, ∑ ξ : Fin m → Fin m → Bool × Bool, f (ξ p.1)
          = (Fintype.card ({j // j ≠ p.1} → Fin m → Bool × Bool) : ℝ) * ∑ r, f r := by
        intro f
        rw [← Equiv.sum_comp (Equiv.funSplitAt p.1 (Fin m → Bool × Bool)).symm,
          Fintype.sum_prod_type]
        have : ∀ (b : Fin m → Bool × Bool) (g : {j // j ≠ p.1} → Fin m → Bool × Bool),
            f ((Equiv.funSplitAt p.1 (Fin m → Bool × Bool)).symm (b, g) p.1) = f b := by
          intro b g
          simp [Equiv.funSplitAt, Equiv.piSplitAt]
        simp only [this, sum_const, card_univ, nsmul_eq_mul]
        rw [mul_sum]
      have k1 := key (fun r => if R < |S r p.1 p.2| then (1:ℝ) else 0)
      have k2 := key (fun _ => 1)
      simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at k2
      rw [hQm, ← hQ] at k2
      rw [k1, k2, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [sum_boole, hQ]
      have := tail hm (fun i => u p.1 i * M i p.2) (ha p.1 p.2) R hR
      simpa only [hS] using this
    refine le_trans (sum_le_sum (fun p _ => h2 p)) (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, hq]
    push_cast; ring
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = min lam (c1 / (1536 * (m:ℝ)^2)) := ⟨_, rfl⟩
  have hprod : ∑ ξ : Fin m → Fin m → Bool × Bool, ∏ x, Real.exp (-(lam * Y x (ξ x)))
      ≤ Q^m * Real.exp (-(l * (c1 * (m:ℝ)^3 / 4))) := by
    rw [← Fintype.prod_sum (fun x r => Real.exp (-(lam * Y x r)))]
    have h1 : ∀ x, ∑ r, Real.exp (-(lam * Y x r))
        ≤ Q * Real.exp (-(l * (c1 * (m:ℝ)^2 / 4))) := by
      intro x
      have := row_laplace hm (w x) (fun j i => u x i * M i j) (hw x) (ha x) c1 hc1 _hc2
        (hreg x) lam hlam0
      rw [← hQ, ← hl] at this
      simpa only [hY, hS] using this
    refine le_trans (prod_le_prod₀ (fun x _ => sum_nonneg (fun _ _ => (Real.exp_pos _).le))
      (fun x _ => h1 x)) (le_of_eq ?_)
    rw [prod_const, card_univ, Fintype.card_fin, mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  obtain ⟨E1, hE1⟩ : ∃ E1 : ℝ, E1 = Real.exp (-(c1 * (m:ℝ)^3 / 160) * θ^2) := ⟨_, rfl⟩
  obtain ⟨E2, hE2⟩ : ∃ E2 : ℝ, E2 = Real.exp (-(c1^2 * (m:ℝ) / 12288)) := ⟨_, rfl⟩
  have hE : Real.exp (-(l * (c1 * (m:ℝ)^3 / 4))) ≤ E1^2 + E2^2 := by
    have s1 : E1^2 = Real.exp (-(lam * (c1 * (m:ℝ)^3 / 4))) := by
      rw [hE1, ← Real.exp_nat_mul, hlam]; congr 1; push_cast; ring
    have s2 : E2^2 = Real.exp (-(c1^2 * (m:ℝ) / 6144)) := by
      rw [hE2, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [s1, s2]
    rcases min_cases lam (c1 / (1536 * (m:ℝ)^2)) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [hl, h]; linarith [Real.exp_pos (-(c1^2 * (m:ℝ) / 6144))]
    · have : l * (c1 * (m:ℝ)^3 / 4) = c1^2 * (m:ℝ) / 6144 := by
        rw [hl, h]; field_simp; ring
      rw [this]; linarith [Real.exp_pos (-(lam * (c1 * (m:ℝ)^3 / 4)))]
  have hdec := decouple (fun η z => θ * T η z)
  rw [← hN] at hdec
  have htot : ∑ η, ∑ η', ‖∑ z, Complex.exp (((θ * T η z - θ * T η' z : ℝ) : ℂ) * Complex.I)‖
      ≤ N * (Q^m * (q + (E1^2 + E2^2))) := by
    refine le_trans (sum_le_sum (fun η _ => sum_le_sum (fun η' _ => hpt η η'))) ?_
    rw [← Fintype.sum_prod_type' (f := fun η η' => N * ((if Bad (e (η, η')) then 1 else 0)
          + ∏ x, Real.exp (-(lam * Y x (e (η, η') x)))))]
    rw [Equiv.sum_comp e (fun ξ => N * ((if Bad ξ then (1:ℝ) else 0)
          + ∏ x, Real.exp (-(lam * Y x (ξ x))))), ← mul_sum, sum_add_distrib]
    refine mul_le_mul_of_nonneg_left ?_ hN0
    rw [mul_add]
    exact add_le_add hbadsum (le_trans hprod (mul_le_mul_of_nonneg_left hE (by positivity)))
  have hfin := le_trans hdec (mul_le_mul_of_nonneg_left htot hN0)
  rw [← hNQ] at hfin
  rw [← hq, ← hE1, ← hE2]
  have hE10 : 0 ≤ E1 := by rw [hE1]; positivity
  have hE20 : 0 ≤ E2 := by rw [hE2]; positivity
  have hsq := Real.sq_sqrt hq0
  have hsq0 := Real.sqrt_nonneg q
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (le_trans hfin ?_)
  have key : q + (E1^2 + E2^2) ≤ (E1 + (Real.sqrt q + E2))^2 := by
    nlinarith [mul_nonneg hE10 hsq0, mul_nonneg hE10 hE20, mul_nonneg hsq0 hE20]
  refine le_trans (le_of_eq ?_) (le_trans
    (mul_le_mul_of_nonneg_left key (by positivity : (0:ℝ) ≤ (N*N)^2)) (le_of_eq ?_))
  · ring
  · ring

lemma binom_mode (n s : ℕ) (hs : 0 < s) (hsn : s < n) (p : ℝ) (hp : p = (s:ℝ)/n) :
    1 ≤ ((n:ℝ)+1) * ((n.choose s : ℝ) * (p^s * (1-p)^(n-s))) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast (lt_trans hs hsn)
  have hp0 : 0 < p := by
    rw [hp]; have : (0:ℝ) < s := by exact_mod_cast hs
    positivity
  have hp1 : p < 1 := by
    rw [hp, div_lt_one hnR]; exact_mod_cast hsn
  have hq : 0 < 1 - p := by linarith
  have hpn : p * n = s := by rw [hp]; field_simp
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun k => (n.choose k : ℝ) * (p^k * (1-p)^(n-k)) := ⟨_, rfl⟩
  have hf0 : ∀ k, 0 ≤ f k := fun k => by rw [hf]; positivity
  have hrec : ∀ k, k < n → f (k+1) * (((k:ℝ)+1) * (1-p)) = f k * (((n:ℝ)-k) * p) := by
    intro k hk
    have h1 : (n.choose (k+1) : ℝ) * ((k:ℝ)+1) = (n.choose k : ℝ) * ((n:ℝ) - k) := by
      have := Nat.choose_succ_right_eq n k
      have h2 := congrArg (fun a : ℕ => (a:ℝ)) this
      push_cast [Nat.cast_sub hk.le] at h2
      exact h2
    have h3 : n - k = (n - (k+1)) + 1 := by omega
    simp only [hf]
    rw [h3, pow_succ, pow_succ]
    linear_combination (p^k * p * (1-p)^(n-(k+1)) * (1-p)) * h1
  have hup : ∀ k, k < s → f k ≤ f (k+1) := by
    intro k hk
    have hkn : k < n := lt_trans hk hsn
    have h1 := hrec k hkn
    have hk1 : (k:ℝ) + 1 ≤ s := by exact_mod_cast hk
    have h2 : ((k:ℝ)+1) * (1-p) ≤ ((n:ℝ)-k) * p := by nlinarith
    have h3 : 0 < ((k:ℝ)+1) * (1-p) := by positivity
    refine le_of_mul_le_mul_right ?_ h3
    rw [h1]
    exact mul_le_mul_of_nonneg_left h2 (hf0 k)
  have hdown : ∀ k, s ≤ k → k < n → f (k+1) ≤ f k := by
    intro k hk hkn
    have h1 := hrec k hkn
    have hk1 : (s:ℝ) ≤ k := by exact_mod_cast hk
    have h2 : ((n:ℝ)-k) * p ≤ ((k:ℝ)+1) * (1-p) := by nlinarith
    have h3 : 0 < ((k:ℝ)+1) * (1-p) := by positivity
    refine le_of_mul_le_mul_right ?_ h3
    rw [h1]
    exact mul_le_mul_of_nonneg_left h2 (hf0 k)
  have hA : ∀ d, d ≤ s → f (s - d) ≤ f s := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      refine le_trans ?_ (ih (by omega))
      have := hup (s - (d+1)) (by omega)
      rwa [show s - (d+1) + 1 = s - d by omega] at this
  have hB : ∀ d, s + d ≤ n → f (s + d) ≤ f s := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      refine le_trans ?_ (ih (by omega))
      exact hdown (s+d) (by omega) (by omega)
  have hmax : ∀ k ∈ range (n+1), f k ≤ f s := by
    intro k hk
    rw [mem_range] at hk
    rcases le_total k s with h | h
    · have := hA (s - k) (by omega)
      rwa [show s - (s-k) = k by omega] at this
    · have := hB (k - s) (by omega)
      rwa [show s + (k-s) = k by omega] at this
  have hsum : ∑ k ∈ range (n+1), f k = 1 := by
    have := add_pow p (1-p) n
    rw [show p + (1-p) = 1 by ring, one_pow] at this
    rw [this]
    exact sum_congr rfl (fun k _ => by simp only [hf]; ring)
  have h1 := sum_le_sum hmax
  rw [hsum, sum_const, card_range, nsmul_eq_mul] at h1
  push_cast at h1
  simpa only [hf] using h1

lemma cylinder {α : Type*} [DecidableEq α] (B P Q : Finset α) (hP : P ⊆ B) (hQ : Q ⊆ B)
    (hPQ : Disjoint P Q) (p : ℝ) :
    ∑ S ∈ B.powerset, (if P ⊆ S ∧ Disjoint Q S then p^S.card * (1-p)^(B.card - S.card) else 0)
      = p^P.card * (1-p)^Q.card := by
  rw [← sum_filter]
  obtain ⟨W, hW⟩ : ∃ W : Finset α, W = B \ (P ∪ Q) := ⟨_, rfl⟩
  have hWc : W.card + (P.card + Q.card) = B.card := by
    rw [hW, ← card_union_of_disjoint hPQ]
    exact card_sdiff_add_card_eq_card (union_subset hP hQ)
  have hdisj : ∀ R ∈ W.powerset, Disjoint P R ∧ Disjoint Q R := by
    intro R hR
    rw [mem_powerset, hW] at hR
    constructor
    · rw [disjoint_left]
      intro a ha haR
      exact (mem_sdiff.1 (hR haR)).2 (mem_union_left _ ha)
    · rw [disjoint_left]
      intro a ha haR
      exact (mem_sdiff.1 (hR haR)).2 (mem_union_right _ ha)
  have e : ∑ S ∈ B.powerset.filter (fun S => P ⊆ S ∧ Disjoint Q S),
        p^S.card * (1-p)^(B.card - S.card)
      = ∑ R ∈ W.powerset, (p^P.card * (1-p)^Q.card) * (p^R.card * (1-p)^(W.card - R.card)) := by
    refine sum_nbij' (fun S => S \ P) (fun R => P ∪ R) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      rw [mem_filter, mem_powerset] at hS
      rw [mem_powerset, hW]
      intro a ha
      rw [mem_sdiff] at ha
      rw [mem_sdiff, mem_union]
      refine ⟨hS.1 ha.1, ?_⟩
      rintro (h | h)
      · exact ha.2 h
      · exact disjoint_left.1 hS.2.2 h ha.1
    · intro R hR
      have hd := hdisj R hR
      rw [mem_powerset, hW] at hR
      rw [mem_filter, mem_powerset]
      refine ⟨union_subset hP (hR.trans sdiff_subset), subset_union_left, ?_⟩
      rw [disjoint_union_right]
      exact ⟨hPQ.symm, hd.2⟩
    · intro S hS
      rw [mem_filter] at hS
      exact union_sdiff_of_subset hS.2.1
    · intro R hR
      exact union_sdiff_cancel_left (hdisj R hR).1
    · intro S hS
      rw [mem_filter, mem_powerset] at hS
      have h1 : (S \ P).card + P.card = S.card := card_sdiff_add_card_eq_card hS.2.1
      have h2 : S \ P ⊆ W := by
        intro a ha
        rw [mem_sdiff] at ha
        rw [hW, mem_sdiff, mem_union]
        refine ⟨hS.1 ha.1, ?_⟩
        rintro (h | h)
        · exact ha.2 h
        · exact disjoint_left.1 hS.2.2 h ha.1
      have h3 := card_le_card h2
      have e1 : S.card = P.card + (S \ P).card := by omega
      have e2 : B.card - S.card = Q.card + (W.card - (S \ P).card) := by omega
      rw [e2]
      conv_lhs => rw [e1]
      rw [pow_add, pow_add]; ring
  rw [e, ← mul_sum, sum_pow_mul_eq_add_pow]
  rw [show p + (1-p) = 1 by ring, one_pow, mul_one]

lemma blocks {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι] (B : Finset α)
    (Pos Neg : ι → Finset α) (a b : ℕ) (hP : ∀ i, Pos i ⊆ B) (hN : ∀ i, Neg i ⊆ B)
    (ha : ∀ i, (Pos i).card = a) (hb : ∀ i, (Neg i).card = b)
    (hPN : ∀ i, Disjoint (Pos i) (Neg i))
    (hd : ∀ i j, i ≠ j → Disjoint (Pos i ∪ Neg i) (Pos j ∪ Neg j))
    (s : ℕ) (δ : ℝ) (hδ : 0 < δ) (hs : 0 < s) (hsn : s < B.card)
    (h1 : δ ≤ (s:ℝ) / B.card) (h2 : (s:ℝ) / B.card ≤ 1 - δ) :
    (((B.powersetCard s).filter (fun S => (((univ : Finset ι).filter
        (fun i => Pos i ⊆ S ∧ Disjoint (Neg i) S)).card : ℝ)
          < δ^(a+b) / 4 * Fintype.card ι)).card : ℝ)
      ≤ ((B.card:ℝ)+1) * Real.exp (-(δ^(a+b) / 4 * Fintype.card ι)) * (B.card.choose s : ℝ) := by
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (s:ℝ) / B.card := ⟨_, rfl⟩
  rw [← hp] at h1 h2
  have hp0 : 0 < p := lt_of_lt_of_le hδ h1
  have hq0 : 0 < 1 - p := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = δ^(a+b) / 4 := ⟨_, rfl⟩
  rw [← hc]
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 1 - Real.exp (-1) := ⟨_, rfl⟩
  have hκ1 : 1/2 ≤ κ := by
    have : Real.exp (-1) ≤ 1/2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.exp_one_gt_d9])
    rw [hκ]; linarith
  have hκ2 : κ ≤ 1 := by rw [hκ]; linarith [Real.exp_pos (-1)]
  let good : Finset α → ι → Prop := fun S i => Pos i ⊆ S ∧ Disjoint (Neg i) S
  let wt : Finset α → ℝ := fun S => p^S.card * (1-p)^(B.card - S.card)
  have hwt : ∀ S, 0 ≤ wt S := fun S => by simp only [wt]; positivity
  obtain ⟨π', hπ⟩ : ∃ π' : ℝ, π' = p^a * (1-p)^b := ⟨_, rfl⟩
  have hπ0 : 0 ≤ π' := by rw [hπ]; positivity
  have hπ1 : π' ≤ 1 := by
    rw [hπ]
    exact mul_le_one₀ (pow_le_one₀ hp0.le (by linarith)) (by positivity)
      (pow_le_one₀ hq0.le (by linarith))
  have hπ2 : δ^(a+b) ≤ π' := by
    rw [hπ, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ hδ.le h1 _) (pow_le_pow_left₀ hδ.le (by linarith) _)
      (by positivity) (by positivity)
  have hexp : ∑ S ∈ B.powerset, wt S * ∏ i, (1 - κ * (if good S i then 1 else 0))
      = (1 - κ * π') ^ Fintype.card ι := by
    have e1 : ∀ S, ∏ i, (1 - κ * (if good S i then (1:ℝ) else 0))
        = ∑ J ∈ (univ : Finset ι).powerset, (-κ)^J.card * (if (∀ i ∈ J, good S i) then 1 else 0) := by
      intro S
      have : ∀ i, (1 - κ * (if good S i then (1:ℝ) else 0))
          = (-κ) * (if good S i then (1:ℝ) else 0) + 1 := fun i => by ring
      simp only [this]
      rw [prod_add]
      refine sum_congr rfl (fun J _ => ?_)
      rw [prod_const_one, mul_one, prod_mul_distrib, prod_const, prod_boole]
      congr!
    have e2 : ∀ J : Finset ι, ∑ S ∈ B.powerset, wt S * (if (∀ i ∈ J, good S i) then (1:ℝ) else 0)
        = π'^J.card := by
      intro J
      have hu : J.biUnion Pos ⊆ B := biUnion_subset.2 (fun i _ => hP i)
      have hv : J.biUnion Neg ⊆ B := biUnion_subset.2 (fun i _ => hN i)
      have huv : Disjoint (J.biUnion Pos) (J.biUnion Neg) := by
        rw [disjoint_biUnion_left]
        intro i _
        rw [disjoint_biUnion_right]
        intro j _
        by_cases h : i = j
        · subst h; exact hPN i
        · exact (hd i j h).mono subset_union_left subset_union_right
      have c1 : (J.biUnion Pos).card = J.card * a := by
        rw [card_biUnion, sum_congr rfl (fun i _ => ha i), sum_const, smul_eq_mul]
        intro i _ j _ h
        exact (hd i j h).mono subset_union_left subset_union_left
      have c2 : (J.biUnion Neg).card = J.card * b := by
        rw [card_biUnion, sum_congr rfl (fun i _ => hb i), sum_const, smul_eq_mul]
        intro i _ j _ h
        exact (hd i j h).mono subset_union_right subset_union_right
      have := cylinder B _ _ hu hv huv p
      rw [c1, c2] at this
      rw [hπ, mul_pow, ← pow_mul, ← pow_mul, mul_comm a, mul_comm b, ← this]
      refine sum_congr rfl (fun S _ => ?_)
      have hiff : (∀ i ∈ J, good S i) ↔ (J.biUnion Pos ⊆ S ∧ Disjoint (J.biUnion Neg) S) := by
        rw [biUnion_subset, disjoint_biUnion_left]
        exact ⟨fun h => ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩,
          fun h i hi => ⟨h.1 i hi, h.2 i hi⟩⟩
      by_cases h : ∀ i ∈ J, good S i
      · rw [ite_eq_left h, ite_eq_left (hiff.1 h), mul_one]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.2 h')), mul_zero]
    simp only [e1, mul_sum]
    rw [sum_comm]
    have e3 : (1 - κ * π') ^ Fintype.card ι
        = ∑ J ∈ (univ : Finset ι).powerset, (-κ)^J.card * π'^J.card := by
      rw [show 1 - κ * π' = (-κ * π') + 1 by ring, ← card_univ, ← prod_const, prod_add]
      refine sum_congr rfl (fun J _ => ?_)
      rw [prod_const_one, mul_one, prod_const, mul_pow]
    rw [e3]
    refine sum_congr rfl (fun J _ => ?_)
    rw [← e2 J, mul_sum]
    exact sum_congr rfl (fun S _ => by ring)
  have hprodexp : ∀ S, ∏ i, (1 - κ * (if good S i then (1:ℝ) else 0))
      = Real.exp (-(((univ : Finset ι).filter (fun i => good S i)).card : ℝ)) := by
    intro S
    have : ∀ i, (1 - κ * (if good S i then (1:ℝ) else 0))
        = Real.exp (-(if good S i then (1:ℝ) else 0)) := by
      intro i
      split_ifs
      · rw [hκ]; ring
      · simp
    simp only [this]
    rw [← Real.exp_sum, sum_neg_distrib, sum_boole]
  obtain ⟨Bd, hBd⟩ : ∃ Bd : Finset (Finset α), Bd = (B.powersetCard s).filter
      (fun S => (((univ : Finset ι).filter (fun i => good S i)).card : ℝ)
          < c * Fintype.card ι) := ⟨_, rfl⟩
  change (((B.powersetCard s).filter
      (fun S => (((univ : Finset ι).filter (fun i => good S i)).card : ℝ)
          < c * Fintype.card ι)).card : ℝ) ≤ _
  rw [← hBd]
  obtain ⟨ws, hws⟩ : ∃ ws : ℝ, ws = p^s * (1-p)^(B.card - s) := ⟨_, rfl⟩
  have hws0 : 0 < ws := by rw [hws]; positivity
  have hmain : (Bd.card : ℝ) * ws ≤ Real.exp (-(c * Fintype.card ι)) := by
    have h3 : (Bd.card : ℝ) * ws ≤ ∑ S ∈ B.powerset,
        Real.exp (c * Fintype.card ι) * (wt S * ∏ i, (1 - κ * (if good S i then 1 else 0))) := by
      rw [← nsmul_eq_mul, ← sum_const]
      have h4 : ∀ S ∈ Bd, ws ≤ Real.exp (c * Fintype.card ι)
          * (wt S * ∏ i, (1 - κ * (if good S i then 1 else 0))) := by
        intro S hS
        rw [hBd, mem_filter, mem_powersetCard] at hS
        have e : wt S = ws := by simp only [wt, hws, hS.1.2]
        rw [e, hprodexp, mul_left_comm, ← Real.exp_add]
        refine le_mul_of_one_le_right hws0.le (Real.one_le_exp ?_)
        linarith [hS.2]
      refine le_trans (sum_le_sum h4) (sum_le_sum_of_subset_of_nonneg ?_ ?_)
      · intro S hS
        rw [hBd, mem_filter, mem_powersetCard] at hS
        exact mem_powerset.2 hS.1.1
      · intro S _ _
        refine mul_nonneg (Real.exp_pos _).le (mul_nonneg (hwt S) ?_)
        rw [hprodexp]; positivity
    rw [← mul_sum, hexp] at h3
    refine le_trans h3 ?_
    have h5 : (1 - κ * π') ^ Fintype.card ι ≤ Real.exp (-(κ * π')) ^ Fintype.card ι := by
      refine pow_le_pow_left₀ ?_ (Real.one_sub_le_exp_neg _) _
      have := mul_le_one₀ hκ2 hπ0 hπ1
      linarith
    refine le_trans (mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le) ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have h6 : 2 * c ≤ κ * π' := by
      have := mul_le_mul hκ1 hπ2 (by positivity) (by linarith)
      rw [hc]; linarith
    have := mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
    nlinarith
  have hmode := binom_mode B.card s hs hsn p hp
  rw [← hws] at hmode
  have := mul_le_mul_of_nonneg_left hmode (Nat.cast_nonneg (α := ℝ) Bd.card)
  rw [mul_one] at this
  refine le_trans this ?_
  have h7 := mul_le_mul_of_nonneg_right hmain
    (by positivity : (0:ℝ) ≤ ((B.card:ℝ)+1) * (B.card.choose s : ℝ))
  refine le_trans (le_of_eq (by ring)) (le_trans h7 (le_of_eq (by ring)))

lemma pc2 {V : Type*} [DecidableEq V] (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : Finset V → ℝ) :
    ∏ e ∈ ({a, b, c} : Finset V).powersetCard 2, f e = f {a, b} * f {a, c} * f {b, c} := by
  have h : ({a, b, c} : Finset V).powersetCard 2 = {{a, b}, {a, c}, {b, c}} := by
    symm
    apply eq_of_subset_of_card_le
    · intro e he
      simp only [mem_insert, mem_singleton] at he
      rw [mem_powersetCard]
      rcases he with rfl | rfl | rfl
      · refine ⟨?_, card_pair hab⟩
        intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
      · refine ⟨?_, card_pair hac⟩
        intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
      · refine ⟨?_, card_pair hbc⟩
        intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
    · have h3 : ({a, b, c} : Finset V).card = 3 := card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
      rw [card_powersetCard, h3]
      refine le_of_eq (Eq.symm (card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩))
      · intro h
        have : b ∈ ({a, c} : Finset V) := h ▸ (by simp)
        simp [hab.symm, hbc] at this
      · intro h
        have : a ∈ ({b, c} : Finset V) := h ▸ (by simp)
        simp [hab, hac] at this
      · intro h
        have : a ∈ ({b, c} : Finset V) := h ▸ (by simp)
        simp [hab, hac] at this
  rw [h, prod_insert, prod_insert, prod_singleton, mul_assoc]
  · rw [mem_singleton]
    intro h
    have : a ∈ ({b, c} : Finset V) := h ▸ (by simp)
    simp [hab, hac] at this
  · rw [mem_insert, mem_singleton]
    rintro (h | h)
    · have : b ∈ ({a, c} : Finset V) := h ▸ (by simp)
      simp [hab.symm, hbc] at this
    · have : a ∈ ({b, c} : Finset V) := h ▸ (by simp)
      simp [hab, hac] at this

lemma pair_cases {V : Type*} [DecidableEq V] {a b c d : V} (h : ({a, b} : Finset V) = {c, d})
    (hac : a ≠ d) (hbc : b ≠ c) : a = c ∧ b = d := by
  have h1 : a ∈ ({c, d} : Finset V) := h ▸ (by simp)
  have h2 : b ∈ ({c, d} : Finset V) := h ▸ (by simp)
  simp only [mem_insert, mem_singleton] at h1 h2
  exact ⟨h1.resolve_right hac, h2.resolve_left hbc⟩

lemma main_graph {v m : ℕ} (hm : 0 < m) (φ : Fin 5 × Fin m → Fin v) (hφ : Function.Injective φ)
    (B H : Finset (Finset (Fin v))) (hHB : ∀ e ∈ B, e ∉ H)
    (hB : ∀ a b : Fin 5 × Fin m, a ≠ b → ({φ a, φ b} : Finset (Fin v)) ∈ B)
    (s : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1/2) (hs : 0 < s) (hsn : s < B.card)
    (h1 : δ ≤ (s:ℝ) / B.card) (h2 : (s:ℝ) / B.card ≤ 1 - δ)
    (t L R : ℝ) (hL : 0 < L) (hR : 0 ≤ R) (hRL : R ≤ L) :
    (((B.powersetCard s).filter (fun S => |(((((univ : Finset (Fin v)).powersetCard 3).filter
        (fun τ => τ.powersetCard 2 ⊆ H ∪ S)).card : ℕ) : ℝ) - t| ≤ L)).card : ℝ)
      ≤ (B.card.choose s : ℝ) *
        ((m:ℝ)^2 * (((B.card:ℝ)+1) * Real.exp (-(δ^8 / 4 * m)))
          + (2 * Real.sqrt (Real.pi / ((δ^8/4) * (m:ℝ)^3 / 160)) * L
            + 2 * (Real.sqrt ((m:ℝ)^2 * (2 * Real.exp (-(R^2/(8*(m:ℝ))))))
                 + Real.exp (-((δ^8/4)^2 * (m:ℝ) / 12288))))) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, c1 = δ^8/4 := ⟨_, rfl⟩
  have hc10 : 0 < c1 := by rw [hc1]; positivity
  have hc11 : c1 ≤ 1 := by
    have : δ^8 ≤ 1 := pow_le_one₀ hδ.le (by linarith)
    rw [hc1]; linarith
  rw [← hc1]

  let X : Fin m → Fin v := fun x => φ (0, x)
  let pv : Bool → Fin m → Fin v := fun s i => φ (cond s 2 1, i)
  let qv : Bool → Fin m → Fin v := fun s j => φ (cond s 4 3, j)
  have hXp : ∀ x s i, X x ≠ pv s i := by
    intro x s i h
    have := (Prod.ext_iff.1 (hφ h)).1
    revert this; cases s <;> simp
  have hXq : ∀ x s j, X x ≠ qv s j := by
    intro x s i h
    have := (Prod.ext_iff.1 (hφ h)).1
    revert this; cases s <;> simp <;> decide
  have hpq : ∀ s i s' j, pv s i ≠ qv s' j := by
    intro s i s' j h
    have := (Prod.ext_iff.1 (hφ h)).1
    revert this; cases s <;> cases s' <;> simp <;> decide
  have hXi : ∀ x y, X x = X y → x = y := fun x y h => (Prod.ext_iff.1 (hφ h)).2
  have hpi : ∀ s i s' i', pv s i = pv s' i' → s = s' ∧ i = i' := by
    intro s i s' i' h
    have := Prod.ext_iff.1 (hφ h)
    refine ⟨?_, this.2⟩
    have h' := this.1
    revert h'; cases s <;> cases s' <;> simp <;> decide
  have hqi : ∀ s i s' i', qv s i = qv s' i' → s = s' ∧ i = i' := by
    intro s i s' i' h
    have := Prod.ext_iff.1 (hφ h)
    refine ⟨?_, this.2⟩
    have h' := this.1
    revert h'; cases s <;> cases s' <;> simp <;> decide
  let ea : Fin m × Fin m × Bool → Finset (Fin v) := fun k => {X k.1, pv k.2.2 k.2.1}
  let eb : Fin m × Fin m × Bool → Finset (Fin v) := fun k => {X k.1, qv k.2.2 k.2.1}
  let ec : Fin m → Bool → Fin m → Bool → Finset (Fin v) := fun i s j s' => {pv s i, qv s' j}
  have heaB : ∀ k, ea k ∈ B := fun k => hB _ _ (fun h => hXp _ _ _ (congrArg φ h))
  have hebB : ∀ k, eb k ∈ B := fun k => hB _ _ (fun h => hXq _ _ _ (congrArg φ h))
  have hecB : ∀ i s j s', ec i s j s' ∈ B := fun i s j s' =>
    hB _ _ (fun h => hpq _ _ _ _ (congrArg φ h))
  have hea_inj : ∀ x i s x' i' s', ea (x, i, s) = ea (x', i', s') → x = x' ∧ i = i' ∧ s = s' := by
    intro x i s x' i' s' h
    have := pair_cases h (hXp _ _ _) (hXp _ _ _).symm
    have h' := hpi _ _ _ _ this.2
    exact ⟨hXi _ _ this.1, h'.2, h'.1⟩
  have heb_inj : ∀ x i s x' i' s', eb (x, i, s) = eb (x', i', s') → x = x' ∧ i = i' ∧ s = s' := by
    intro x i s x' i' s' h
    have := pair_cases h (hXq _ _ _) (hXq _ _ _).symm
    have h' := hqi _ _ _ _ this.2
    exact ⟨hXi _ _ this.1, h'.2, h'.1⟩
  have hec_inj : ∀ i s j s' i2 s2 j2 s2', ec i s j s' = ec i2 s2 j2 s2' →
      i = i2 ∧ s = s2 ∧ j = j2 ∧ s' = s2' := by
    intro i s j s' i2 s2 j2 s2' h
    have := pair_cases h (hpq _ _ _ _) (hpq _ _ _ _).symm
    have a := hpi _ _ _ _ this.1
    have b := hqi _ _ _ _ this.2
    exact ⟨a.2, a.1, b.2, b.1⟩
  have hab : ∀ k k', ea k ≠ eb k' := by
    intro k k' h
    have := pair_cases h (hXq _ _ _) (hXp _ _ _).symm
    exact hpq _ _ _ _ this.2
  have hXec : ∀ x i s j s', X x ∉ ec i s j s' := by
    intro x i s j s' h
    simp only [ec, mem_insert, mem_singleton] at h
    rcases h with h | h
    · exact hXp _ _ _ h
    · exact hXq _ _ _ h
  have haec : ∀ k i s j s', ea k ≠ ec i s j s' := by
    intro k i s j s' h
    exact hXec k.1 i s j s' (h ▸ (by simp [ea]))
  have hbec : ∀ k i s j s', eb k ≠ ec i s j s' := by
    intro k i s j s' h
    exact hXec k.1 i s j s' (h ▸ (by simp [eb]))
  let g : (Fin m × Fin m × Bool) ⊕ (Fin m × Fin m × Bool) → Finset (Fin v) := Sum.elim ea eb
  have hg : Function.Injective g := by
    rintro (⟨x, i, s⟩ | ⟨x, i, s⟩) (⟨x', i', s'⟩ | ⟨x', i', s'⟩) h
    · obtain ⟨a, b, c⟩ := hea_inj _ _ _ _ _ _ h
      subst a b c; rfl
    · exact absurd h (hab _ _)
    · exact absurd h.symm (hab _ _)
    · obtain ⟨a, b, c⟩ := heb_inj _ _ _ _ _ _ h
      subst a b c; rfl
  have hgB : ∀ k, g k ∈ B := by
    rintro (k | k)
    · exact heaB k
    · exact hebB k

  let fl : (Fin m × Fin m → Bool) → Fin m × Fin m × Bool → Fin m × Fin m × Bool :=
    fun η k => (k.1, k.2.1, xor k.2.2 (η (k.1, k.2.1)))
  let flp : (Fin m × Fin m → Bool) → (Fin m × Fin m → Bool) →
      Equiv.Perm ((Fin m × Fin m × Bool) ⊕ (Fin m × Fin m × Bool)) := fun η z =>
    Function.Involutive.toPerm (Sum.map (fl η) (fl z)) (by
      rintro (⟨x, i, s⟩ | ⟨x, i, s⟩) <;> simp [fl, Bool.xor_assoc])
  have hflp : ∀ η z k, flp η z (flp η z k) = k := by
    intro η z
    have happ : ∀ k, flp η z k = Sum.map (fl η) (fl z) k := fun _ => rfl
    rintro (⟨x, i, s⟩ | ⟨x, i, s⟩) <;> rw [happ, happ] <;> simp [fl, Bool.xor_assoc]
  let σ : (Fin m × Fin m → Bool) → (Fin m × Fin m → Bool) → Equiv.Perm (Finset (Fin v)) :=
    fun η z => (flp η z).extendDomain (Equiv.ofInjective g hg)
  have hσg : ∀ η z k, σ η z (g k) = g (flp η z k) := by
    intro η z k
    have := Equiv.Perm.extendDomain_apply_image (flp η z) (Equiv.ofInjective g hg) k
    simpa only [Equiv.ofInjective_apply] using this
  have hσn : ∀ η z e, e ∉ Set.range g → σ η z e = e := by
    intro η z e he
    exact Equiv.Perm.extendDomain_apply_not_subtype _ _ he
  have hσσ : ∀ η z e, σ η z (σ η z e) = e := by
    intro η z e
    by_cases he : e ∈ Set.range g
    · obtain ⟨k, rfl⟩ := he
      rw [hσg, hσg, hflp]
    · rw [hσn η z e he, hσn η z e he]
  have hσB : ∀ η z, ∀ e ∈ B, σ η z e ∈ B := by
    intro η z e he
    by_cases h : e ∈ Set.range g
    · obtain ⟨k, rfl⟩ := h
      rw [hσg]; exact hgB _
    · rwa [hσn η z e h]
  have hmem : ∀ η z (S : Finset (Finset (Fin v))) e, e ∈ S.image (σ η z) ↔ σ η z e ∈ S := by
    intro η z S e
    rw [mem_image]
    constructor
    · rintro ⟨f, hf, rfl⟩
      rwa [hσσ]
    · intro h
      exact ⟨_, h, hσσ η z e⟩
  have hΩ : ∀ η z, ∀ S ∈ B.powersetCard s, S.image (σ η z) ∈ B.powersetCard s := by
    intro η z S hS
    rw [mem_powersetCard] at hS ⊢
    refine ⟨?_, ?_⟩
    · intro e he
      obtain ⟨f, hf, rfl⟩ := mem_image.1 he
      exact hσB η z f (hS.1 hf)
    · rw [card_image_of_injective _ (σ η z).injective, hS.2]
  have himim : ∀ η z (S : Finset (Finset (Fin v))), (S.image (σ η z)).image (σ η z) = S := by
    intro η z S
    ext e
    rw [hmem, hmem, hσσ]
  have hinv : ∀ η z (F : Finset (Finset (Fin v)) → ℝ),
      ∑ S ∈ B.powersetCard s, F (S.image (σ η z)) = ∑ S ∈ B.powersetCard s, F S := by
    intro η z F
    refine sum_nbij' (fun S => S.image (σ η z)) (fun S => S.image (σ η z))
      (hΩ η z) (hΩ η z) (fun S _ => himim η z S) (fun S _ => himim η z S) (fun S _ => rfl)
  obtain ⟨Tr, hTr⟩ : ∃ Tr : Finset (Finset (Fin v)) → ℝ, Tr = fun S =>
      (((((univ : Finset (Fin v)).powersetCard 3).filter
        (fun τ => τ.powersetCard 2 ⊆ H ∪ S)).card : ℕ) : ℝ) := ⟨_, rfl⟩
  have hTr' : ∀ S : Finset (Finset (Fin v)), (((((univ : Finset (Fin v)).powersetCard 3).filter
        (fun τ => τ.powersetCard 2 ⊆ H ∪ S)).card : ℕ) : ℝ) = Tr S := fun S => by rw [hTr]
  simp only [hTr']

  let Pos : Fin m → Fin m → Fin m → Finset (Finset (Fin v)) := fun x i j =>
    {ea (x, i, false), eb (x, j, false), ec i false j false}
  let Neg : Fin m → Fin m → Fin m → Finset (Finset (Fin v)) := fun x i j =>
    {ea (x, i, true), eb (x, j, true), ec i false j true, ec i true j false, ec i true j true}
  let Good : Finset (Finset (Fin v)) → Fin m → Fin m → Fin m → Prop := fun S x i j =>
    Pos x i j ⊆ S ∧ Disjoint (Neg x i j) S
  classical
  let Irr : Finset (Finset (Fin v)) → Prop := fun S => ∃ p : Fin m × Fin m,
    (((univ : Finset (Fin m)).filter (fun i => Good S p.1 i (i + p.2))).card : ℝ) < c1 * m
  have hirr : (((B.powersetCard s).filter Irr).card : ℝ)
      ≤ (B.card.choose s : ℝ) * ((m:ℝ)^2 * (((B.card:ℝ)+1) * Real.exp (-(c1 * m)))) := by
    have hone : ∀ p : Fin m × Fin m, (((B.powersetCard s).filter (fun S =>
        (((univ : Finset (Fin m)).filter (fun i => Good S p.1 i (i + p.2))).card : ℝ)
          < c1 * m)).card : ℝ)
          ≤ ((B.card:ℝ)+1) * Real.exp (-(c1 * m)) * (B.card.choose s : ℝ) := by
      rintro ⟨x, d⟩
      have hmemP : ∀ i j e, e ∈ Pos x i j ∪ Neg x i j →
          (∃ b, e = ea (x, i, b)) ∨ (∃ b, e = eb (x, j, b)) ∨ (∃ b b', e = ec i b j b') := by
        intro i j e he
        simp only [Pos, Neg, mem_union, mem_insert, mem_singleton] at he
        rcases he with (h | h | h) | (h | h | h | h | h)
        · exact Or.inl ⟨_, h⟩
        · exact Or.inr (Or.inl ⟨_, h⟩)
        · exact Or.inr (Or.inr ⟨_, _, h⟩)
        · exact Or.inl ⟨_, h⟩
        · exact Or.inr (Or.inl ⟨_, h⟩)
        · exact Or.inr (Or.inr ⟨_, _, h⟩)
        · exact Or.inr (Or.inr ⟨_, _, h⟩)
        · exact Or.inr (Or.inr ⟨_, _, h⟩)
      have hBsub : ∀ i j, Pos x i j ∪ Neg x i j ⊆ B := by
        intro i j e he
        rcases hmemP i j e he with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, b', rfl⟩
        · exact heaB _
        · exact hebB _
        · exact hecB _ _ _ _
      have hec_ne : ∀ i j a b a' b', (a, b) ≠ (a', b') → ec i a j b ≠ ec i a' j b' := by
        intro i j a b a' b' hne h
        obtain ⟨_, h1, _, h2⟩ := hec_inj _ _ _ _ _ _ _ _ h
        exact hne (by rw [h1, h2])
      have hea_ne : ∀ i, ea (x, i, false) ≠ ea (x, i, true) := by
        intro i h
        exact Bool.false_ne_true (hea_inj _ _ _ _ _ _ h).2.2
      have heb_ne : ∀ i, eb (x, i, false) ≠ eb (x, i, true) := by
        intro i h
        exact Bool.false_ne_true (heb_inj _ _ _ _ _ _ h).2.2
      have hcardP : ∀ i j, (Pos x i j).card = 3 := by
        intro i j
        exact card_eq_three.2 ⟨_, _, _, hab _ _, haec _ _ _ _ _, hbec _ _ _ _ _, rfl⟩
      have hcardN : ∀ i j, (Neg x i j).card = 5 := by
        intro i j
        simp only [Neg]
        rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
          card_insert_of_notMem, card_singleton]
        · rw [mem_singleton]; exact hec_ne _ _ _ _ _ _ (by decide)
        · rw [mem_insert, mem_singleton, not_or]
          exact ⟨hec_ne _ _ _ _ _ _ (by decide), hec_ne _ _ _ _ _ _ (by decide)⟩
        · simp only [mem_insert, mem_singleton, not_or]
          exact ⟨hbec _ _ _ _ _, hbec _ _ _ _ _, hbec _ _ _ _ _⟩
        · simp only [mem_insert, mem_singleton, not_or]
          exact ⟨hab _ _, haec _ _ _ _ _, haec _ _ _ _ _, haec _ _ _ _ _⟩
      have hPN : ∀ i j, Disjoint (Pos x i j) (Neg x i j) := by
        intro i j
        rw [disjoint_left]
        intro e he hn
        simp only [Pos, Neg, mem_insert, mem_singleton] at he hn
        rcases he with rfl | rfl | rfl
        · rcases hn with h | h | h | h | h
          · exact hea_ne _ h
          · exact hab _ _ h
          · exact haec _ _ _ _ _ h
          · exact haec _ _ _ _ _ h
          · exact haec _ _ _ _ _ h
        · rcases hn with h | h | h | h | h
          · exact hab _ _ h.symm
          · exact heb_ne _ h
          · exact hbec _ _ _ _ _ h
          · exact hbec _ _ _ _ _ h
          · exact hbec _ _ _ _ _ h
        · rcases hn with h | h | h | h | h
          · exact haec _ _ _ _ _ h.symm
          · exact hbec _ _ _ _ _ h.symm
          · exact hec_ne _ _ _ _ _ _ (by decide) h
          · exact hec_ne _ _ _ _ _ _ (by decide) h
          · exact hec_ne _ _ _ _ _ _ (by decide) h
      have hdis : ∀ i i' : Fin m, i ≠ i' → Disjoint (Pos x i (i+d) ∪ Neg x i (i+d))
          (Pos x i' (i'+d) ∪ Neg x i' (i'+d)) := by
        intro i i' hne
        rw [disjoint_left]
        intro e he he'
        rcases hmemP _ _ e he with ⟨b, h⟩ | ⟨b, h⟩ | ⟨b, b', h⟩ <;>
          rcases hmemP _ _ e he' with ⟨c, h'⟩ | ⟨c, h'⟩ | ⟨c, c', h'⟩
        · exact hne (hea_inj _ _ _ _ _ _ (h.symm.trans h')).2.1
        · exact hab _ _ (h.symm.trans h')
        · exact haec _ _ _ _ _ (h.symm.trans h')
        · exact hab _ _ (h'.symm.trans h)
        · exact hne (add_right_cancel (heb_inj _ _ _ _ _ _ (h.symm.trans h')).2.1)
        · exact hbec _ _ _ _ _ (h.symm.trans h')
        · exact haec _ _ _ _ _ (h'.symm.trans h)
        · exact hbec _ _ _ _ _ (h'.symm.trans h)
        · exact hne (hec_inj _ _ _ _ _ _ _ _ (h.symm.trans h')).1
      have := blocks B (fun i => Pos x i (i+d)) (fun i => Neg x i (i+d)) 3 5
        (fun i => subset_union_left.trans (hBsub _ _))
        (fun i => subset_union_right.trans (hBsub _ _))
        (fun i => hcardP _ _) (fun i => hcardN _ _) (fun i => hPN _ _) hdis
        s δ hδ hs hsn h1 h2
      rw [Fintype.card_fin, show (3:ℕ) + 5 = 8 from rfl, ← hc1] at this
      exact this
    have hsub : (B.powersetCard s).filter Irr ⊆ (univ : Finset (Fin m × Fin m)).biUnion
        (fun p => (B.powersetCard s).filter (fun S =>
          (((univ : Finset (Fin m)).filter (fun i => Good S p.1 i (i + p.2))).card : ℝ)
            < c1 * m)) := by
      intro S hS
      rw [mem_filter] at hS
      obtain ⟨p, hp⟩ := hS.2
      rw [mem_biUnion]
      exact ⟨p, mem_univ _, mem_filter.2 ⟨hS.1, hp⟩⟩
    have h3 := le_trans (card_le_card hsub) card_biUnion_le
    have h4 := (Nat.cast_le (α := ℝ)).2 h3
    rw [Nat.cast_sum] at h4
    refine le_trans h4 (le_trans (sum_le_sum (fun p _ => hone p)) (le_of_eq ?_))
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring

  obtain ⟨bound, hbound⟩ : ∃ bound : ℝ, bound =
      2 * Real.sqrt (Real.pi / (c1 * (m:ℝ)^3 / 160)) * L
        + 2 * (Real.sqrt ((m:ℝ)^2 * (2 * Real.exp (-(R^2/(8*(m:ℝ))))))
             + Real.exp (-(c1^2 * (m:ℝ) / 12288))) := ⟨_, rfl⟩
  rw [← hbound]
  have hbound0 : 0 ≤ bound := by rw [hbound]; positivity
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (Fintype.card (Fin m × Fin m → Bool) : ℝ) := ⟨_, rfl⟩
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hreg : ∀ S ∈ B.powersetCard s, ¬ Irr S →
      ∑ η, ∑ z, (if |Tr (S.image (σ η z)) - t| ≤ L then (1:ℝ) else 0) ≤ N * N * bound := by
    intro S hS hS'
    rw [mem_powersetCard] at hS
    let χ0 : Finset (Fin v) → ℝ := fun e => if e ∈ H ∪ S then 1 else 0
    let χ : (Fin m × Fin m → Bool) → (Fin m × Fin m → Bool) → Finset (Fin v) → ℝ :=
      fun η z e => if e ∈ H ∪ S.image (σ η z) then 1 else 0
    have hχg : ∀ η z k, χ η z (g k) = χ0 (g (flp η z k)) := by
      intro η z k
      have a : g k ∉ H := hHB _ (hgB _)
      have b : g (flp η z k) ∉ H := hHB _ (hgB _)
      simp only [χ, χ0, mem_union, a, b, false_or, hmem, hσg]
    have hχn : ∀ η z e, e ∉ Set.range g → χ η z e = χ0 e := by
      intro η z e he
      simp only [χ, χ0, mem_union, hmem, hσn η z e he]
    have hχa : ∀ η z x i b, χ η z (ea (x, i, b)) = χ0 (ea (x, i, xor b (η (x, i)))) :=
      fun η z x i b => hχg η z (Sum.inl (x, i, b))
    have hχb : ∀ η z x j b, χ η z (eb (x, j, b)) = χ0 (eb (x, j, xor b (z (x, j)))) :=
      fun η z x j b => hχg η z (Sum.inr (x, j, b))
    have hχc : ∀ η z i b j b', χ η z (ec i b j b') = χ0 (ec i b j b') := by
      intro η z i b j b'
      apply hχn
      rintro ⟨(k | k), hk⟩
      · exact haec _ _ _ _ _ hk
      · exact hbec _ _ _ _ _ hk
    have hTsum : ∀ η z, Tr (S.image (σ η z))
        = ∑ τ ∈ (univ : Finset (Fin v)).powersetCard 3, ∏ e ∈ τ.powersetCard 2, χ η z e := by
      intro η z
      rw [← hTr', ← sum_boole]
      refine sum_congr rfl (fun τ _ => ?_)
      simp only [χ]
      rw [prod_boole]
      split_ifs with a b b
      · rfl
      · exact absurd (fun e he => a he) b
      · exact absurd (fun e he => b e he) a
      · rfl
    let tri : Fin m × Fin m × Fin m × Bool × Bool → Finset (Fin v) :=
      fun k => {X k.1, pv k.2.2.2.1 k.2.1, qv k.2.2.2.2 k.2.2.1}
    have htri_inj : Function.Injective tri := by
      rintro ⟨x, i, j, a, b⟩ ⟨x', i', j', a', b'⟩ h
      have m1 : X x ∈ tri (x', i', j', a', b') := h ▸ (by simp [tri])
      have m2 : pv a i ∈ tri (x', i', j', a', b') := h ▸ (by simp [tri])
      have m3 : qv b j ∈ tri (x', i', j', a', b') := h ▸ (by simp [tri])
      simp only [tri, mem_insert, mem_singleton] at m1 m2 m3
      have e1 := hXi _ _ ((m1.resolve_right (not_or.2 ⟨hXp _ _ _, hXq _ _ _⟩)))
      have e2 := hpi _ _ _ _ ((m2.resolve_left (hXp _ _ _).symm).resolve_right (hpq _ _ _ _))
      have e3 := hqi _ _ _ _ ((m3.resolve_left (hXq _ _ _).symm).resolve_left (hpq _ _ _ _).symm)
      obtain ⟨e2a, e2b⟩ := e2
      obtain ⟨e3a, e3b⟩ := e3
      subst e1 e2a e2b e3a e3b
      rfl
    obtain ⟨Mix, hMix⟩ : ∃ Mix : Finset (Finset (Fin v)), Mix = univ.image tri := ⟨_, rfl⟩
    have hMixsub : Mix ⊆ (univ : Finset (Fin v)).powersetCard 3 := by
      intro τ hτ
      rw [hMix, mem_image] at hτ
      obtain ⟨k, _, rfl⟩ := hτ
      rw [mem_powersetCard]
      exact ⟨subset_univ _, card_eq_three.2 ⟨_, _, _, hXp _ _ _, hXq _ _ _, hpq _ _ _ _, rfl⟩⟩
    let Rest : (Fin m × Fin m → Bool) → (Fin m × Fin m → Bool) → ℝ := fun η z =>
      ∑ τ ∈ (univ : Finset (Fin v)).powersetCard 3 \ Mix, ∏ e ∈ τ.powersetCard 2, χ η z e
    let Mx : (Fin m × Fin m → Bool) → (Fin m × Fin m → Bool) → ℝ := fun η z =>
      ∑ τ ∈ Mix, ∏ e ∈ τ.powersetCard 2, χ η z e
    have hsplit : ∀ η z, Tr (S.image (σ η z)) = Rest η z + Mx η z := by
      intro η z
      rw [hTsum]
      exact (sum_sdiff hMixsub).symm
    let z0 : Fin m × Fin m → Bool := fun _ => false
    have hRest : ∀ η η' z, Rest η z - Rest η' z = Rest η z0 - Rest η' z0 := by
      intro η η' z
      simp only [Rest]
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl (fun τ hτ => ?_)
      rw [mem_sdiff, mem_powersetCard] at hτ
      by_cases hA : ∃ k, ea k ∈ τ.powersetCard 2
      · by_cases hBB : ∃ k, eb k ∈ τ.powersetCard 2
        · exfalso
          obtain ⟨⟨x, i, a⟩, hk⟩ := hA
          obtain ⟨⟨y, j, b⟩, hk'⟩ := hBB
          rw [mem_powersetCard] at hk hk'
          have m1 : X x ∈ τ := hk.1 (by simp [ea])
          have m2 : pv a i ∈ τ := hk.1 (by simp [ea])
          have m3 : X y ∈ τ := hk'.1 (by simp [eb])
          have m4 : qv b j ∈ τ := hk'.1 (by simp [eb])
          have htri : tri (x, i, j, a, b) = τ := by
            apply eq_of_subset_of_card_le
            · intro w hw
              simp only [tri, mem_insert, mem_singleton] at hw
              rcases hw with rfl | rfl | rfl
              · exact m1
              · exact m2
              · exact m4
            · rw [hτ.1.2]
              exact le_of_eq (card_eq_three.2
                ⟨_, _, _, hXp _ _ _, hXq _ _ _, hpq _ _ _ _, rfl⟩).symm
          apply hτ.2
          rw [hMix, mem_image]
          exact ⟨_, mem_univ _, htri⟩
        · have key : ∀ η z, ∏ e ∈ τ.powersetCard 2, χ η z e = ∏ e ∈ τ.powersetCard 2, χ η z0 e := by
            intro η z
            refine prod_congr rfl (fun e he => ?_)
            by_cases h : e ∈ Set.range g
            · obtain ⟨(k | k), rfl⟩ := h
              · rw [hχg, hχg]; rfl
              · exact absurd ⟨k, he⟩ hBB
            · rw [hχn _ _ _ h, hχn _ _ _ h]
          rw [key η z, key η' z]
      · have key : ∀ z, ∏ e ∈ τ.powersetCard 2, χ η z e = ∏ e ∈ τ.powersetCard 2, χ η' z e := by
          intro z
          refine prod_congr rfl (fun e he => ?_)
          by_cases h : e ∈ Set.range g
          · obtain ⟨(k | k), rfl⟩ := h
            · exact absurd ⟨k, he⟩ hA
            · rw [hχg, hχg]; rfl
          · rw [hχn _ _ _ h, hχn _ _ _ h]
        rw [key z, key z0, sub_self, sub_self]
    let u : Fin m → Fin m → ℝ := fun x i => χ0 (ea (x, i, true)) - χ0 (ea (x, i, false))
    let w : Fin m → Fin m → ℝ := fun x j => χ0 (eb (x, j, true)) - χ0 (eb (x, j, false))
    let Mm : Fin m → Fin m → ℝ := fun i j => χ0 (ec i false j false) - χ0 (ec i false j true)
      - χ0 (ec i true j false) + χ0 (ec i true j true)
    let F : Fin m → Fin m → Fin m → Bool → Bool → ℝ := fun x i j a b =>
      ∑ s1 : Bool, ∑ s2 : Bool,
        χ0 (ea (x, i, xor s1 a)) * χ0 (eb (x, j, xor s2 b)) * χ0 (ec i s1 j s2)
    have hMx : ∀ η z, Mx η z = ∑ x, ∑ i, ∑ j, F x i j (η (x, i)) (z (x, j)) := by
      intro η z
      simp only [Mx]
      rw [hMix, sum_image (fun a _ b _ h => htri_inj h)]
      simp only [Fintype.sum_prod_type]
      refine sum_congr rfl (fun x _ => sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_)))
      simp only [F]
      refine sum_congr rfl (fun s1 _ => sum_congr rfl (fun s2 _ => ?_))
      simp only [tri]
      rw [pc2 _ _ _ (hXp _ _ _) (hXq _ _ _) (hpq _ _ _ _)]
      change χ η z (ea (x, i, s1)) * χ η z (eb (x, j, s2)) * χ η z (ec i s1 j s2) = _
      rw [hχa, hχb, hχc]
    have hF : ∀ x i j a a' b, F x i j a b - F x i j a' b = F x i j a false - F x i j a' false
        + val b * (w x j * ((val a - val a') * (u x i * Mm i j))) := by
      intro x i j a a' b
      simp only [F, u, w, Mm, val, Fintype.sum_bool]
      cases a <;> cases a' <;> cases b <;>
        simp only [Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ite_true, ite_false] <;> ring
    have hχ01 : ∀ e, 0 ≤ χ0 e ∧ χ0 e ≤ 1 := by
      intro e
      simp only [χ0]
      split_ifs <;> norm_num
    have habs : ∀ a b, |χ0 a - χ0 b| ≤ 1 := by
      intro a b
      rw [abs_le]
      constructor <;> linarith [(hχ01 a).1, (hχ01 a).2, (hχ01 b).1, (hχ01 b).2]
    have hMm : ∀ i j, |Mm i j| ≤ 2 := by
      intro i j
      simp only [Mm]
      have a := abs_le.1 (habs (ec i false j false) (ec i false j true))
      have b := abs_le.1 (habs (ec i true j true) (ec i true j false))
      rw [abs_le]
      constructor <;> linarith [a.1, a.2, b.1, b.2]
    have hdiff : ∀ η η' z, Tr (S.image (σ η z)) - Tr (S.image (σ η' z))
        = (Tr (S.image (σ η z0)) - Tr (S.image (σ η' z0)))
          + ∑ p : Fin m × Fin m, val (z p) *
            (w p.1 p.2 * ∑ i, dd (η (p.1, i), η' (p.1, i)) * (u p.1 i * Mm i p.2)) := by
      intro η η' z
      have hM : Mx η z - Mx η' z = Mx η z0 - Mx η' z0
          + ∑ p : Fin m × Fin m, val (z p) *
            (w p.1 p.2 * ∑ i, dd (η (p.1, i), η' (p.1, i)) * (u p.1 i * Mm i p.2)) := by
        rw [hMx, hMx, hMx, hMx, Fintype.sum_prod_type]
        simp only [← sum_sub_distrib]
        rw [← sum_add_distrib]
        refine sum_congr rfl (fun x _ => ?_)
        have e : ∑ j, val (z (x, j)) *
              (w x j * ∑ i, dd (η (x, i), η' (x, i)) * (u x i * Mm i j))
            = ∑ i, ∑ j, val (z (x, j)) *
              (w x j * (dd (η (x, i), η' (x, i)) * (u x i * Mm i j))) := by
          rw [sum_comm]
          simp only [mul_sum]
        rw [e, ← sum_add_distrib]
        refine sum_congr rfl (fun i _ => ?_)
        rw [← sum_add_distrib]
        refine sum_congr rfl (fun j _ => ?_)
        exact hF x i j (η (x, i)) (η' (x, i)) (z (x, j))
      rw [hsplit, hsplit, hsplit, hsplit]
      linear_combination hRest η η' z + hM
    have hregx : ∀ x, c1 * (m:ℝ)^2 ≤ ∑ j, (w x j)^2 * ∑ i, (u x i * Mm i j)^2 := by
      intro x
      have hcount : ∀ d : Fin m, c1 * m ≤ ∑ i, (if Good S x i (i+d) then (1:ℝ) else 0) := by
        intro d
        rw [sum_boole]
        exact not_lt.1 (fun h => hS' ⟨(x, d), h⟩)
      have htot : c1 * (m:ℝ)^2 ≤ ∑ i, ∑ j, (if Good S x i j then (1:ℝ) else 0) := by
        have e : ∑ i, ∑ j, (if Good S x i j then (1:ℝ) else 0)
            = ∑ d, ∑ i, (if Good S x i (i+d) then (1:ℝ) else 0) := by
          rw [sum_comm (f := fun d i => if Good S x i (i+d) then (1:ℝ) else 0)]
          refine sum_congr rfl (fun i _ => ?_)
          exact (Equiv.sum_comp (Equiv.addLeft i)
            (fun j => if Good S x i j then (1:ℝ) else 0)).symm
        rw [e]
        refine le_trans (le_of_eq ?_) (sum_le_sum (fun d _ => hcount d))
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      refine le_trans htot ?_
      rw [sum_comm]
      refine sum_le_sum (fun j _ => ?_)
      rw [mul_sum]
      refine sum_le_sum (fun i _ => ?_)
      split_ifs with hG
      · obtain ⟨hp, hn⟩ := hG
        have one : ∀ e ∈ Pos x i j, χ0 e = 1 := by
          intro e he
          simp only [χ0]
          rw [ite_eq_left (mem_union_right _ (hp he))]
        have zero : ∀ e ∈ Neg x i j, e ∈ B → χ0 e = 0 := by
          intro e he heB
          simp only [χ0]
          rw [ite_eq_right]
          rw [mem_union, not_or]
          exact ⟨hHB _ heB, disjoint_left.1 hn he⟩
        have a1 : χ0 (ea (x, i, false)) = 1 := one _ (by simp [Pos])
        have a2 : χ0 (eb (x, j, false)) = 1 := one _ (by simp [Pos])
        have a3 : χ0 (ec i false j false) = 1 := one _ (by simp [Pos])
        have b1 : χ0 (ea (x, i, true)) = 0 := zero _ (by simp [Neg]) (heaB _)
        have b2 : χ0 (eb (x, j, true)) = 0 := zero _ (by simp [Neg]) (hebB _)
        have b3 : χ0 (ec i false j true) = 0 := zero _ (by simp [Neg]) (hecB _ _ _ _)
        have b4 : χ0 (ec i true j false) = 0 := zero _ (by simp [Neg]) (hecB _ _ _ _)
        have b5 : χ0 (ec i true j true) = 0 := zero _ (by simp [Neg]) (hecB _ _ _ _)
        simp only [u, w, Mm, a1, a2, a3, b1, b2, b3, b4, b5]
        norm_num
      · positivity
    have hfour := fourier (Ω := (Fin m × Fin m → Bool) × (Fin m × Fin m → Bool))
      (fun q => Tr (S.image (σ q.1 q.2))) t L (c1 * (m:ℝ)^3 / 160)
      (Real.sqrt ((m:ℝ)^2 * (2 * Real.exp (-(R^2/(8*(m:ℝ))))))
             + Real.exp (-(c1^2 * (m:ℝ) / 12288))) hL (by positivity) (by positivity) (by
        intro θ hθ
        rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
        refine coin_bound hm (fun η z => Tr (S.image (σ η z))) u w Mm (fun x i => habs _ _)
          (fun x j => habs _ _) hMm
          (fun η η' => Tr (S.image (σ η z0)) - Tr (S.image (σ η' z0))) hdiff
          c1 hc10 hc11 hregx R hR θ ?_
        have := mul_le_mul hθ hRL hR (by positivity)
        rwa [one_div_mul_cancel hL.ne'] at this)
    rw [← hbound, Fintype.card_prod, Nat.cast_mul, ← hN] at hfour
    rw [← Fintype.sum_prod_type' (f := fun η z =>
      if |Tr (S.image (σ η z)) - t| ≤ L then (1:ℝ) else 0), sum_boole]
    exact hfour

  have havg : N * N * (((B.powersetCard s).filter (fun S => |Tr S - t| ≤ L)).card : ℝ)
      = ∑ S ∈ B.powersetCard s, ∑ η, ∑ z,
          (if |Tr (S.image (σ η z)) - t| ≤ L then (1:ℝ) else 0) := by
    have e : ∑ S ∈ B.powersetCard s, ∑ η, ∑ z,
          (if |Tr (S.image (σ η z)) - t| ≤ L then (1:ℝ) else 0)
        = ∑ _η : Fin m × Fin m → Bool, ∑ _z : Fin m × Fin m → Bool,
          (((B.powersetCard s).filter (fun S => |Tr S - t| ≤ L)).card : ℝ) := by
      rw [sum_comm]
      refine sum_congr rfl (fun η _ => ?_)
      rw [sum_comm]
      refine sum_congr rfl (fun z _ => ?_)
      rw [← sum_boole]
      exact hinv η z (fun S => if |Tr S - t| ≤ L then (1:ℝ) else 0)
    rw [e]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    rw [← hN]; ring
  have hle : ∑ S ∈ B.powersetCard s, ∑ η, ∑ z,
          (if |Tr (S.image (σ η z)) - t| ≤ L then (1:ℝ) else 0)
      ≤ ∑ S ∈ B.powersetCard s, N * N * ((if Irr S then 1 else 0) + bound) := by
    refine sum_le_sum (fun S hS => ?_)
    by_cases h : Irr S
    · rw [ite_eq_left h]
      have h5 : ∑ η, ∑ z, (if |Tr (S.image (σ η z)) - t| ≤ L then (1:ℝ) else 0) ≤ N * N := by
        refine le_trans (sum_le_sum (fun η _ => sum_le_sum (g := fun _ => (1:ℝ))
          (fun z _ => by split_ifs <;> norm_num))) ?_
        simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
        rw [← hN]
      exact le_trans h5 (le_mul_of_one_le_right (by positivity) (by linarith))
    · rw [ite_eq_right h, zero_add]
      exact hreg S hS h
  rw [← havg, ← mul_sum, sum_add_distrib, sum_boole, sum_const, card_powersetCard,
    nsmul_eq_mul] at hle
  have h6 := le_of_mul_le_mul_left hle (mul_pos hN0 hN0)
  refine le_trans h6 ?_
  rw [mul_add]
  exact add_le_add hirr le_rfl

lemma eventually_small (c : ℝ) (hc : 0 < c) (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ v : ℕ in Filter.atTop, (v:ℝ)^n * Real.exp (-(c * v)) ≤ ε := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) c hc).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h2 := h.eventually_le_const hε
  filter_upwards [h2] with v hv
  simpa only [Function.comp, Real.rpow_natCast, neg_mul] using hv

end PEqualNP.Outside.L_lib_25370
end PEqualNP.Outside.L_lib_25370

open PEqualNP.Outside.L_lib_25370 in

open PEqualNP.Outside.L_lib_25370 in
set_option maxHeartbeats 1000000 in

theorem PEqualNP.Outside.L_lib_25370 : (∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ A : ℕ, ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∃ v₀ : ℕ,
  ∀ v : ℕ, v₀ ≤ v → ∀ k : ℕ, 6 * k ≤ v →
  ∀ P : Fin 3 → Finset (Fin v), (∀ i, (P i).card = k) → (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
  let E : Finset (Finset (Fin v)) := (Finset.univ : Finset (Fin v)).powersetCard 2
  let F : Finset (Finset (Fin v)) := E.filter (fun e => ∃ i, e ⊆ P i)
  let B : Finset (Finset (Fin v)) := E \ F
  let T : Finset (Finset (Fin v)) → ℕ := fun G =>
    (((Finset.univ : Finset (Fin v)).powersetCard 3).filter (fun τ => τ.powersetCard 2 ⊆ G)).card
  ∀ H : Finset (Finset (Fin v)), H ⊆ F →
  ∀ s : ℕ, δ * (B.card : ℝ) ≤ (s : ℝ) → (s : ℝ) ≤ (1 - δ) * (B.card : ℝ) →
  ∀ t L : ℝ, K * Real.sqrt ((v : ℝ) * Real.log (v : ℝ)) ≤ L →
    (((B.powersetCard s).filter (fun S => |((T (H ∪ S) : ℕ) : ℝ) - t| ≤ L)).card : ℝ)
      ≤ (C * L / ((v : ℝ) * Real.sqrt (v : ℝ)) + C / (v : ℝ) ^ A) * ((B.card.choose s : ℕ) : ℝ)) := by
  intro δ hδ hδ1 A
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, c1 = δ^8/4 := ⟨_, rfl⟩
  have hc10 : 0 < c1 := by rw [hc1]; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * (A:ℝ) + 2 := ⟨_, rfl⟩
  have hK2 : 2 ≤ K := by
    have : (0:ℝ) ≤ A := Nat.cast_nonneg A
    rw [hK]; linarith
  have hK0 : 0 < K := by linarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 2 * Real.sqrt (Real.pi / (c1 / 1280000)) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have ev1 := eventually_small (c1/20) (by positivity) (4+A) (1/2) (by norm_num)
  have ev2 := eventually_small (c1^2/245760) (by positivity) A 1 (by norm_num)
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1 (ev1.and ev2)
  refine ⟨K, D + 7, hK0, by linarith, max N1 20, ?_⟩
  intro v hv k hk P hPc hPd E F B T H hH s hs1 hs2 t L hL
  have hv20 : 20 ≤ v := le_trans (le_max_right _ _) hv
  obtain ⟨e1, e2⟩ := hN1 v (le_trans (le_max_left _ _) hv)
  have hvR : (20:ℝ) ≤ v := by exact_mod_cast hv20
  have hv0 : (0:ℝ) < v := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = v / 10 := ⟨_, rfl⟩
  have hm0 : 0 < m := by omega
  have hmv : (m:ℝ) * 10 ≤ v := by
    have : m * 10 ≤ v := by omega
    exact_mod_cast this
  have hvm : (v:ℝ) ≤ 20 * m := by
    have : v ≤ 20 * m := by omega
    exact_mod_cast this
  have hmR : (0:ℝ) < m := by exact_mod_cast hm0

  obtain ⟨U, hU⟩ : ∃ U : Finset (Fin v), U = Finset.univ \ Finset.univ.biUnion P := ⟨_, rfl⟩
  have hUc : 5 * m ≤ U.card := by
    have h1 : (Finset.univ.biUnion P).card ≤ 3 * k := by
      refine le_trans Finset.card_biUnion_le ?_
      simp [hPc]
    have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Finset.univ.biUnion P))
    rw [← hU, Finset.card_univ, Fintype.card_fin] at h2
    omega
  have hemb : Nonempty (Fin 5 × Fin m ↪ U) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe]
    exact hUc
  obtain ⟨ψ⟩ := hemb
  obtain ⟨φ, hφdef⟩ : ∃ φ : Fin 5 × Fin m → Fin v, φ = fun a => (ψ a).1 := ⟨_, rfl⟩
  have hφ : Function.Injective φ := by
    intro a b h
    rw [hφdef] at h
    exact ψ.injective (Subtype.ext h)
  have hφU : ∀ a i, φ a ∉ P i := by
    intro a i h
    have h' : φ a ∈ U := by rw [hφdef]; exact (ψ a).2
    rw [hU, Finset.mem_sdiff] at h'
    exact h'.2 (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h⟩)
  have hHB : ∀ e ∈ B, e ∉ H := by
    intro e he h
    exact (Finset.mem_sdiff.1 he).2 (hH h)
  have hB : ∀ a b : Fin 5 × Fin m, a ≠ b → ({φ a, φ b} : Finset (Fin v)) ∈ B := by
    intro a b hab
    refine Finset.mem_sdiff.2 ⟨?_, ?_⟩
    · exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _,
        Finset.card_pair (fun h => hab (hφ h))⟩
    · intro h
      obtain ⟨i, hi⟩ := (Finset.mem_filter.1 h).2
      exact hφU a i (hi (by simp))
  have hBpos : 0 < B.card := by
    refine Finset.card_pos.2 ⟨_, hB (0, ⟨0, hm0⟩) (1, ⟨0, hm0⟩) ?_⟩
    intro h
    exact absurd (Prod.ext_iff.1 h).1 (show (0 : Fin 5) ≠ 1 by decide)
  have hBR : (0:ℝ) < B.card := by exact_mod_cast hBpos
  have hBle : (B.card:ℝ) + 1 ≤ 2 * (v:ℝ)^2 := by
    have h1 : B.card ≤ v^2 := by
      refine le_trans (Finset.card_le_card Finset.sdiff_subset) ?_
      simp only [E, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact Nat.choose_le_pow v 2
    have h2 : (B.card:ℝ) ≤ (v:ℝ)^2 := by exact_mod_cast h1
    nlinarith
  have hsR : (0:ℝ) < s := lt_of_lt_of_le (mul_pos hδ hBR) hs1
  have hs0 : 0 < s := by exact_mod_cast hsR
  have hsn : s < B.card := by
    have : (s:ℝ) < B.card := by
      have := mul_pos hδ hBR
      nlinarith
    exact_mod_cast this
  have hp1 : δ ≤ (s:ℝ) / B.card := by rwa [le_div_iff₀ hBR]
  have hp2 : (s:ℝ) / B.card ≤ 1 - δ := by rwa [div_le_iff₀ hBR]
  have hlog : 1 ≤ Real.log v := by
    rw [Real.le_log_iff_exp_le hv0]
    linarith [Real.exp_one_lt_d9]
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = K * Real.sqrt ((v : ℝ) * Real.log (v : ℝ)) := ⟨_, rfl⟩
  rw [← hR] at hL
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hL0 : 0 < L := by
    refine lt_of_lt_of_le ?_ hL
    rw [hR]
    have : 0 < (v:ℝ) * Real.log v := mul_pos hv0 (by linarith)
    have := Real.sqrt_pos.2 this
    positivity
  have hmain := main_graph hm0 φ hφ B H hHB hB s δ hδ hδ1 hs0 hsn hp1 hp2 t L R hL0 hR0 hL
  refine le_trans hmain ?_
  rw [mul_comm ((B.card.choose s : ℕ) : ℝ)]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← hc1]
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = (v:ℝ)^A := ⟨_, rfl⟩
  have hV0 : 0 < V := by rw [hV]; positivity
  rw [← hV]

  have t1 : (m:ℝ)^2 * (((B.card:ℝ)+1) * Real.exp (-(c1 * m))) ≤ 1 / V := by
    have h1 : Real.exp (-(c1 * m)) ≤ Real.exp (-(c1/20 * v)) := by
      apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_left hvm hc10.le
      linarith
    have h2 : (m:ℝ)^2 ≤ (v:ℝ)^2 := pow_le_pow_left₀ hmR.le (by linarith) 2
    have h3 : (m:ℝ)^2 * (((B.card:ℝ)+1) * Real.exp (-(c1 * m)))
        ≤ (v:ℝ)^2 * ((2 * (v:ℝ)^2) * Real.exp (-(c1/20 * v))) :=
      mul_le_mul h2 (mul_le_mul hBle h1 (Real.exp_pos _).le (by positivity))
        (by positivity) (by positivity)
    refine le_trans h3 ?_
    rw [le_div_iff₀ hV0]
    rw [pow_add, ← hV] at e1
    refine le_trans (le_of_eq (b := 2 * ((v:ℝ)^4 * V * Real.exp (-(c1/20 * v)))) (by ring)) ?_
    linarith

  have t2 : 2 * Real.sqrt (Real.pi / (c1 * (m:ℝ)^3 / 160)) * L
      ≤ D * L / ((v:ℝ) * Real.sqrt v) := by
    have h1 : c1 / 1280000 * (v:ℝ)^3 ≤ c1 * (m:ℝ)^3 / 160 := by
      have h2 : (v:ℝ)^3 ≤ (20 * (m:ℝ))^3 := pow_le_pow_left₀ hv0.le hvm 3
      have h3 := mul_le_mul_of_nonneg_left h2 hc10.le
      have : 0 ≤ c1 * (m:ℝ)^3 := by positivity
      nlinarith
    have h4 : Real.sqrt (Real.pi / (c1 * (m:ℝ)^3 / 160))
        ≤ Real.sqrt (Real.pi / (c1 / 1280000)) / ((v:ℝ) * Real.sqrt v) := by
      have h5 : Real.sqrt ((v:ℝ)^3) = (v:ℝ) * Real.sqrt v := by
        rw [show (v:ℝ)^3 = (v:ℝ)^2 * v by ring, Real.sqrt_mul (by positivity),
          Real.sqrt_sq hv0.le]
      rw [← h5, ← Real.sqrt_div (by positivity), div_div]
      apply Real.sqrt_le_sqrt
      exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) h1
    have h6 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by norm_num : (0:ℝ) ≤ 2))
      hL0.le
    refine le_trans h6 (le_of_eq ?_)
    rw [hD]; ring

  have t3 : Real.sqrt ((m:ℝ)^2 * (2 * Real.exp (-(R^2/(8*(m:ℝ)))))) ≤ 2 / V := by
    have h1 : (2 * (A:ℝ) + 2) * Real.log v ≤ R^2/(8*(m:ℝ)) := by
      have hlog0 : 0 ≤ Real.log v := by linarith
      have hR2 : R^2 = K^2 * ((v:ℝ) * Real.log v) := by
        rw [hR, mul_pow, Real.sq_sqrt (mul_nonneg hv0.le hlog0)]
      rw [le_div_iff₀ (by positivity), hR2, ← hK]
      have h2 : K * 2 ≤ K^2 := by nlinarith
      have h3 : 8 * (m:ℝ) ≤ v := by linarith
      have h4 : K * (8 * (m:ℝ)) ≤ K^2 * v := by
        refine mul_le_mul ?_ h3 (by positivity) (by positivity)
        nlinarith
      have h5 := mul_le_mul_of_nonneg_right h4 hlog0
      nlinarith
    have h2 : Real.exp (-(R^2/(8*(m:ℝ)))) ≤ 1 / (V^2 * (v:ℝ)^2) := by
      have e : Real.exp ((2 * (A:ℝ) + 2) * Real.log v) = V^2 * (v:ℝ)^2 := by
        have : (2 * (A:ℝ) + 2) = ((2*A+2 : ℕ) : ℝ) := by push_cast; ring
        rw [this, Real.exp_nat_mul, Real.exp_log hv0, hV]
        ring
      rw [Real.exp_neg, inv_eq_one_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      rw [← e]
      exact Real.exp_le_exp.2 h1
    rw [Real.sqrt_le_left (by positivity)]
    have h3 : (m:ℝ)^2 ≤ (v:ℝ)^2 := pow_le_pow_left₀ hmR.le (by linarith) 2
    have h4 := mul_le_mul h3 (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 2))
      (by positivity) (by positivity)
    refine le_trans h4 ?_
    have e : (v:ℝ)^2 * (2 * (1 / (V^2 * (v:ℝ)^2))) = 2 / V^2 := by
      field_simp
    rw [e, div_pow]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

  have t4 : Real.exp (-(c1^2 * (m:ℝ) / 12288)) ≤ 1 / V := by
    have h1 : Real.exp (-(c1^2 * (m:ℝ) / 12288)) ≤ Real.exp (-(c1^2/245760 * v)) := by
      apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_left hvm (sq_nonneg c1)
      linarith
    refine le_trans h1 ?_
    rw [le_div_iff₀ hV0, mul_comm, hV]
    exact e2
  have hX : 0 ≤ L / ((v:ℝ) * Real.sqrt v) := by positivity
  have hY : 0 ≤ 1 / V := by positivity
  have f1 : (D + 7) * L / ((v:ℝ) * Real.sqrt v)
      = D * L / ((v:ℝ) * Real.sqrt v) + 7 * (L / ((v:ℝ) * Real.sqrt v)) := by ring
  have f2 : (D + 7) / V = D * (1/V) + 7 * (1/V) := by ring
  have f3 : 2 / V = 2 * (1/V) := by ring
  have f4 := mul_nonneg hD0 hY
  rw [f1, f2]
  linarith
