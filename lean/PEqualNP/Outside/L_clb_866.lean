import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_866

namespace SR

open Finset

def ipSign (n : ℕ) (x y : Fin n → Bool) : ℤ :=
  (-1) ^ (univ.filter (fun i : Fin n => x i = true ∧ y i = true)).card

theorem ipSign_eq_prod (n : ℕ) (x y : Fin n → Bool) :
    ipSign n x y = ∏ i : Fin n, (if x i = true ∧ y i = true then (-1 : ℤ) else 1) := by
  unfold ipSign
  rw [Finset.prod_ite]
  simp

theorem ipSign_sq (n : ℕ) (x y : Fin n → Bool) : ipSign n x y * ipSign n x y = 1 := by
  unfold ipSign
  rw [← pow_add, ← two_mul, pow_mul]
  simp

theorem ipSign_orth (n : ℕ) (y y' : Fin n → Bool) :
    ∑ x : Fin n → Bool, ipSign n x y * ipSign n x y' = if y = y' then (2 : ℤ) ^ n else 0 := by
  have h1 : ∀ x : Fin n → Bool, ipSign n x y * ipSign n x y' =
      ∏ i : Fin n, ((if x i = true ∧ y i = true then (-1 : ℤ) else 1) *
        (if x i = true ∧ y' i = true then (-1 : ℤ) else 1)) := by
    intro x
    rw [ipSign_eq_prod, ipSign_eq_prod, ← Finset.prod_mul_distrib]
  simp_rw [h1]
  have h2 := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset Bool))
    (fun (i : Fin n) (b : Bool) => (if b = true ∧ y i = true then (-1 : ℤ) else 1) *
        (if b = true ∧ y' i = true then (-1 : ℤ) else 1))
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  have h3 : ∀ i : Fin n, (∑ b : Bool, (if b = true ∧ y i = true then (-1 : ℤ) else 1) *
        (if b = true ∧ y' i = true then (-1 : ℤ) else 1)) = if y i = y' i then 2 else 0 := by
    intro i
    cases y i <;> cases y' i <;> simp
  simp_rw [h3]
  rw [Finset.prod_ite_zero]
  by_cases h : y = y'
  · subst h; simp
  · have : ¬ ∀ i ∈ (univ : Finset (Fin n)), y i = y' i :=
      fun hh => h (funext fun i => hh i (mem_univ i))
    rw [if_neg this, if_neg h]

theorem lindsey (n : ℕ) (A B : Finset (Fin n → Bool)) :
    (∑ x ∈ A, ∑ y ∈ B, ipSign n x y) ^ 2 ≤ (A.card : ℤ) * (B.card : ℤ) * 2 ^ n := by
  have h1 : (∑ x ∈ A, ∑ y ∈ B, ipSign n x y) ^ 2 ≤
      (A.card : ℤ) * ∑ x ∈ A, (∑ y ∈ B, ipSign n x y) ^ 2 := sq_sum_le_card_mul_sum_sq
  have h2 : ∑ x ∈ A, (∑ y ∈ B, ipSign n x y) ^ 2 ≤
      ∑ x : Fin n → Bool, (∑ y ∈ B, ipSign n x y) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ => sq_nonneg _)
  have h3 : ∑ x : Fin n → Bool, (∑ y ∈ B, ipSign n x y) ^ 2 = (B.card : ℤ) * 2 ^ n := by
    simp_rw [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    have : ∀ y ∈ B, ∑ x : Fin n → Bool, ∑ y' ∈ B, ipSign n x y * ipSign n x y' = 2 ^ n := by
      intro y hy
      rw [Finset.sum_comm]
      simp_rw [ipSign_orth]
      simp [hy]
    rw [Finset.sum_congr rfl this]
    simp
  calc (∑ x ∈ A, ∑ y ∈ B, ipSign n x y) ^ 2
      ≤ (A.card : ℤ) * ∑ x ∈ A, (∑ y ∈ B, ipSign n x y) ^ 2 := h1
    _ ≤ (A.card : ℤ) * ((B.card : ℤ) * 2 ^ n) := by
        apply mul_le_mul_of_nonneg_left (h2.trans h3.le) (by positivity)
    _ = (A.card : ℤ) * (B.card : ℤ) * 2 ^ n := by ring

end SR

namespace SR

open Finset Module

section Onb

variable {X : Type*} [Fintype X]

theorem exists_onb (V : Submodule ℝ (X → ℝ)) :
    ∃ (k : ℕ) (e : Fin k → (X → ℝ)), k = finrank ℝ V ∧ (∀ i, e i ∈ V) ∧
      (∀ i j, ∑ x, e i x * e j x = if i = j then 1 else 0) ∧
      (∀ q ∈ V, ∀ x, q x = ∑ i, (∑ z, e i z * q z) * e i x) := by
  classical
  let L : (X → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ X := (WithLp.linearEquiv 2 ℝ (X → ℝ)).symm
  let V' : Submodule ℝ (EuclideanSpace ℝ X) := V.map (L : (X → ℝ) →ₗ[ℝ] EuclideanSpace ℝ X)
  have hfin : finrank ℝ V' = finrank ℝ V := LinearEquiv.finrank_map_eq L V
  let b := stdOrthonormalBasis ℝ V'
  have hin : ∀ (u v : EuclideanSpace ℝ X), inner ℝ u v = ∑ x, u.ofLp x * v.ofLp x := by
    intro u v
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro x _
    exact mul_comm _ _
  refine ⟨finrank ℝ V', fun i => ((b i : V') : EuclideanSpace ℝ X).ofLp, hfin, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨q, hq, hq2⟩ := (b i).2
    have : ((b i : V') : EuclideanSpace ℝ X).ofLp = q := by rw [← hq2]; rfl
    show ((b i : V') : EuclideanSpace ℝ X).ofLp ∈ V
    rw [this]
    exact hq
  · intro i j
    have h := (orthonormal_iff_ite.mp b.orthonormal) i j
    rw [Submodule.coe_inner, hin] at h
    exact h
  · intro q hq x
    have hq' : L q ∈ V' := ⟨q, hq, rfl⟩
    have h := b.sum_repr' ⟨L q, hq'⟩
    have h2 := congrArg (fun v : V' => (v : EuclideanSpace ℝ X).ofLp x) h
    simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_inner, hin] at h2
    exact h2.symm

theorem exists_onb' (V : Submodule ℝ (X → ℝ)) :
    ∃ (k : ℕ) (e : Fin k → (X → ℝ)), k = finrank ℝ V ∧ (∀ i, e i ∈ V) ∧
      (∀ i j, ∑ x, e i x * e j x = if i = j then 1 else 0) ∧
      (∀ q ∈ V, ∀ x, q x = ∑ i, (∑ z, e i z * q z) * e i x) ∧
      (∀ q ∈ V, ∑ i, (∑ z, e i z * q z) ^ 2 = ∑ z, q z ^ 2) := by
  obtain ⟨k, e, hk, he, ho, hx⟩ := exists_onb V
  refine ⟨k, e, hk, he, ho, hx, ?_⟩
  intro q hq
  calc ∑ i, (∑ z, e i z * q z) ^ 2
      = ∑ i, ∑ x, (∑ z, e i z * q z) * e i x * q x := by
        apply sum_congr rfl
        intro i _
        rw [sq, mul_sum]
        apply sum_congr rfl
        intros
        ring
    _ = ∑ x, (∑ i, (∑ z, e i z * q z) * e i x) * q x := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        rw [sum_mul]
    _ = ∑ x, q x ^ 2 := by
        apply sum_congr rfl
        intro x _
        rw [← hx q hq x, sq]

theorem lev_exists (V : Submodule ℝ (X → ℝ)) :
    ∃ s : X → ℝ, (∀ x, 0 ≤ s x) ∧ (∀ q ∈ V, ∀ x, q x ^ 2 ≤ s x * ∑ z, q z ^ 2) ∧
      (∀ x, ∃ q ∈ V, q x = s x ∧ ∑ z, q z ^ 2 = s x) ∧ ∑ x, s x = finrank ℝ V := by
  classical
  obtain ⟨k, e, hk, he, ho, hx, hpars⟩ := exists_onb' V
  refine ⟨fun x => ∑ i, e i x ^ 2, fun x => sum_nonneg fun i _ => sq_nonneg _, ?_, ?_, ?_⟩
  · intro q hq x
    rw [hx q hq x, ← hpars q hq, mul_comm]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  · intro x
    have hmem : (∑ i, e i x • e i) ∈ V :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (he i)
    have hcoef : ∀ i, ∑ z, e i z * (∑ j, e j x • e j) z = e i x := by
      intro i
      have : ∀ z, e i z * (∑ j, e j x • e j) z = ∑ j, e j x * (e i z * e j z) := by
        intro z
        rw [Finset.sum_apply, mul_sum]
        apply sum_congr rfl
        intro j _
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      simp_rw [this]
      rw [sum_comm]
      simp_rw [← mul_sum, ho]
      simp
    refine ⟨∑ i, e i x • e i, hmem, ?_, ?_⟩
    · rw [Finset.sum_apply]
      apply sum_congr rfl
      intro i _
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · rw [← hpars _ hmem]
      simp_rw [hcoef]
  · rw [sum_comm]
    have : ∀ i, ∑ x, e i x ^ 2 = 1 := by
      intro i
      have := ho i i
      simp only [ite_true] at this
      rw [← this]
      apply sum_congr rfl
      intros
      ring
    simp_rw [this]
    simp [hk]

theorem final_ineq {Y : Type*} [Fintype Y] [Nonempty Y] [DecidableEq X] (A : X → Y → ℝ)
    (hA : ∀ x y, A x y = 1 ∨ A x y = -1)
    (hO : ∀ x x', ∑ y, A x y * A x' y = if x = x' then (Fintype.card Y : ℝ) else 0)
    (V : Submodule ℝ (X → ℝ)) (q : Y → X → ℝ) (hq : ∀ y, q y ∈ V)
    (hne : ∀ y, 0 < ∑ z, q y z ^ 2) (hsign : ∀ y x, 0 ≤ A x y * q y x)
    (c : ℝ) (hc : ∀ p ∈ V, ∀ x, p x ^ 2 ≤ c * ∑ z, p z ^ 2) :
    1 ≤ c * finrank ℝ V := by
  obtain ⟨k, e, hk, he, ho, hx, hpars⟩ := exists_onb' V
  have hN : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hy : ∀ y, 1 ≤ c * ∑ i, (∑ x, A x y * e i x) ^ 2 := by
    intro y
    set n2 := ∑ z, q y z ^ 2 with hn2
    have hn2pos : 0 < n2 := hne y
    set S := ∑ x, A x y * q y x with hS
    have hSabs : S = ∑ x, |q y x| := by
      apply sum_congr rfl
      intro x _
      have h1 := hsign y x
      rcases hA x y with h | h
      · rw [h, one_mul] at h1 ⊢
        exact (abs_of_nonneg h1).symm
      · rw [h] at h1 ⊢
        rw [abs_of_nonpos (by linarith)]
        ring
    have hcn : 0 ≤ c * n2 := by
      by_contra hneg
      replace hneg := not_le.mp hneg
      have : n2 ≤ ∑ x : X, c * n2 := sum_le_sum fun x _ => hc (q y) (hq y) x
      have h2 : ∑ x : X, c * n2 ≤ 0 := sum_nonpos fun x _ => hneg.le
      linarith
    have hmu : ∀ x, |q y x| ≤ Real.sqrt (c * n2) := fun x =>
      Real.abs_le_sqrt (hc (q y) (hq y) x)
    have h1 : n2 ≤ Real.sqrt (c * n2) * S := by
      rw [hSabs, mul_sum]
      apply sum_le_sum
      intro x _
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_right (hmu x) (abs_nonneg _)
    have hS0 : 0 ≤ S := by rw [hSabs]; exact sum_nonneg fun x _ => abs_nonneg _
    have h2 : S = ∑ i, (∑ z, e i z * q y z) * (∑ x, A x y * e i x) := by
      rw [hS]
      have : ∀ x, A x y * q y x = ∑ i, (∑ z, e i z * q y z) * (A x y * e i x) := by
        intro x
        rw [hx (q y) (hq y) x, mul_sum]
        apply sum_congr rfl
        intros
        ring
      simp_rw [this]
      rw [sum_comm]
      simp_rw [← mul_sum]
    have h3 : S ^ 2 ≤ n2 * ∑ i, (∑ x, A x y * e i x) ^ 2 := by
      rw [h2, hn2, ← hpars (q y) (hq y)]
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have h4 : n2 ^ 2 ≤ c * n2 * S ^ 2 := by
      have := mul_self_le_mul_self hn2pos.le h1
      have hsq : Real.sqrt (c * n2) * Real.sqrt (c * n2) = c * n2 := Real.mul_self_sqrt hcn
      calc n2 ^ 2 = n2 * n2 := sq n2
        _ ≤ Real.sqrt (c * n2) * S * (Real.sqrt (c * n2) * S) := this
        _ = (Real.sqrt (c * n2) * Real.sqrt (c * n2)) * S ^ 2 := by ring
        _ = c * n2 * S ^ 2 := by rw [hsq]
    have h5 : n2 ^ 2 * 1 ≤ n2 ^ 2 * (c * ∑ i, (∑ x, A x y * e i x) ^ 2) := by
      calc n2 ^ 2 * 1 ≤ c * n2 * S ^ 2 := by linarith
        _ ≤ c * n2 * (n2 * ∑ i, (∑ x, A x y * e i x) ^ 2) :=
            mul_le_mul_of_nonneg_left h3 hcn
        _ = _ := by ring
    exact le_of_mul_le_mul_left h5 (by positivity)
  have hcol : ∀ i, ∑ y, (∑ x, A x y * e i x) ^ 2 = Fintype.card Y := by
    intro i
    have : ∀ y, (∑ x, A x y * e i x) ^ 2 =
        ∑ x, ∑ x', e i x * e i x' * (A x y * A x' y) := by
      intro y
      rw [sq, sum_mul_sum]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intros
      ring
    simp_rw [this]
    rw [sum_comm]
    have h2 : ∀ x, ∑ y, ∑ x', e i x * e i x' * (A x y * A x' y) =
        e i x * e i x * Fintype.card Y := by
      intro x
      rw [sum_comm]
      simp_rw [← mul_sum, hO]
      simp
    simp_rw [h2]
    rw [← sum_mul, ho i i]
    simp
  have hsum : ∑ _y : Y, (1 : ℝ) ≤ ∑ y, c * ∑ i, (∑ x, A x y * e i x) ^ 2 :=
    sum_le_sum fun y _ => hy y
  rw [← mul_sum, sum_comm] at hsum
  simp_rw [hcol] at hsum
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_fin] at hsum
  rw [← hk]
  have : (Fintype.card Y : ℝ) * 1 ≤ Fintype.card Y * (c * k) := by linarith
  exact le_of_mul_le_mul_left this hN

end Onb

section Weighted

variable {X : Type*} [Fintype X] [DecidableEq X]

def dmap (d : X → ℝ) : (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun p := fun x => d x * p x
  map_add' p q := by funext x; simp [mul_add]
  map_smul' c p := by funext x; simp [mul_left_comm]

omit [Fintype X] [DecidableEq X] in
@[simp] theorem dmap_apply (d : X → ℝ) (p : X → ℝ) (x : X) : dmap d p x = d x * p x := rfl

noncomputable def rk (W : Submodule ℝ (X → ℝ)) (T : Finset X) : ℕ :=
  finrank ℝ (W.map (dmap (fun x => if x ∈ T then 1 else 0)))

theorem finrank_scaled (W : Submodule ℝ (X → ℝ)) (T : Finset X) (d : X → ℝ)
    (hd : ∀ x ∈ T, d x ≠ 0) :
    finrank ℝ (W.map (dmap (fun x => if x ∈ T then d x else 0))) = rk W T := by
  let d' : X → ℝ := fun x => if x ∈ T then d x else 1
  have hd' : ∀ x, d' x ≠ 0 := by
    intro x
    by_cases hx : x ∈ T
    · simp only [d', hx, ↓reduceIte]; exact hd x hx
    · simp only [d', hx, ↓reduceIte]; exact one_ne_zero
  let E : (X → ℝ) ≃ₗ[ℝ] (X → ℝ) := LinearEquiv.ofLinearMap (dmap d') (dmap (fun x => (d' x)⁻¹))
    (by ext p x; simp [hd' x]) (by ext p x; simp [hd' x])
  have hcomp : dmap (fun x => if x ∈ T then d x else 0) =
      (E : (X → ℝ) →ₗ[ℝ] (X → ℝ)) ∘ₗ dmap (fun x => if x ∈ T then 1 else 0) := by
    ext p x
    by_cases hx : x ∈ T <;> simp [E, d', hx]
  rw [hcomp, Submodule.map_comp]
  exact LinearEquiv.finrank_map_eq E _

theorem rk_mono (W : Submodule ℝ (X → ℝ)) {T' T : Finset X} (h : T' ⊆ T) :
    rk W T' ≤ rk W T := by
  have hcomp : dmap (fun x => if x ∈ T' then (1 : ℝ) else 0) =
      dmap (fun x => if x ∈ T' then (1 : ℝ) else 0) ∘ₗ dmap (fun x => if x ∈ T then 1 else 0) := by
    ext p x
    by_cases hx : x ∈ T'
    · simp [hx, h hx]
    · simp [hx]
  unfold rk
  rw [hcomp, Submodule.map_comp]
  exact Submodule.finrank_map_le _ _

theorem rk_le (W : Submodule ℝ (X → ℝ)) (T : Finset X) : rk W T ≤ finrank ℝ W :=
  Submodule.finrank_map_le _ _

theorem sum_scaled_sq (T : Finset X) (w : X → ℝ) (hw : ∀ x ∈ T, 0 < w x) (p : X → ℝ) :
    ∑ z, (dmap (fun x => if x ∈ T then Real.sqrt (w x) else 0) p) z ^ 2 =
      ∑ z ∈ T, w z * p z ^ 2 := by
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun z => z ∈ T)]
  have h1 : ∑ z ∈ univ.filter (fun z => ¬ z ∈ T),
      (dmap (fun x => if x ∈ T then Real.sqrt (w x) else 0) p) z ^ 2 = 0 := by
    apply sum_eq_zero
    intro z hz
    simp [(mem_filter.mp hz).2]
  have h2 : univ.filter (fun z => z ∈ T) = T := by ext z; simp
  rw [h1, add_zero, h2]
  apply sum_congr rfl
  intro z hz
  simp only [dmap_apply, hz, ↓reduceIte, mul_pow, Real.sq_sqrt (hw z hz).le]

theorem lev_T (W : Submodule ℝ (X → ℝ)) (T : Finset X) (w : X → ℝ) (hw : ∀ x ∈ T, 0 < w x) :
    ∃ s : X → ℝ, (∀ x, 0 ≤ s x) ∧
      (∀ p ∈ W, ∀ x ∈ T, w x * p x ^ 2 ≤ s x * ∑ z ∈ T, w z * p z ^ 2) ∧
      (∀ x ∈ T, (∃ p ∈ W, p x ≠ 0) →
        ∃ p ∈ W, p x ≠ 0 ∧ w x * p x ^ 2 = s x * ∑ z ∈ T, w z * p z ^ 2) ∧
      ∑ x ∈ T, s x = rk W T := by
  set d : X → ℝ := fun x => if x ∈ T then Real.sqrt (w x) else 0 with hd
  obtain ⟨s, hs0, hsa, hsb, hsc⟩ := lev_exists (W.map (dmap d))
  have hda : ∀ p ∈ W, ∀ x ∈ T, w x * p x ^ 2 ≤ s x * ∑ z ∈ T, w z * p z ^ 2 := by
    intro p hp x hx
    have h := hsa (dmap d p) ⟨p, hp, rfl⟩ x
    rw [sum_scaled_sq T w hw p] at h
    simpa only [dmap_apply, hd, hx, ↓reduceIte, mul_pow, Real.sq_sqrt (hw x hx).le] using h
  refine ⟨s, hs0, hda, ?_, ?_⟩
  · intro x hx ⟨p0, hp0, hp0x⟩
    obtain ⟨q, ⟨p, hp, rfl⟩, hq1, hq2⟩ := hsb x
    have hspos : s x ≠ 0 := by
      intro h0
      have h := hda p0 hp0 x hx
      rw [h0, zero_mul] at h
      have : 0 < w x * p0 x ^ 2 := mul_pos (hw x hx) (by positivity)
      linarith
    have hq1' : Real.sqrt (w x) * p x = s x := by
      simpa only [dmap_apply, hd, hx, ↓reduceIte] using hq1
    refine ⟨p, hp, ?_, ?_⟩
    · intro h0
      rw [h0, mul_zero] at hq1'
      exact hspos hq1'.symm
    · rw [sum_scaled_sq T w hw p] at hq2
      rw [hq2, ← hq1']
      have h := Real.mul_self_sqrt (hw x hx).le
      linear_combination (-(p x) ^ 2) * h
  · have hoff : ∀ x, x ∉ T → s x = 0 := by
      intro x hx
      obtain ⟨q, ⟨p, hp, rfl⟩, hq1, hq2⟩ := hsb x
      simpa only [dmap_apply, hd, hx, ↓reduceIte, zero_mul, eq_comm] using hq1
    have : ∑ x ∈ T, s x = ∑ x, s x := by
      apply sum_subset (subset_univ T)
      intro x _ hx
      exact hoff x hx
    rw [this, hsc]
    norm_cast
    exact finrank_scaled W T (fun x => Real.sqrt (w x))
      (fun x hx => (Real.sqrt_pos.mpr (hw x hx)).ne')

theorem final_T {Y : Type*} [Fintype Y] [Nonempty Y] (A : X → Y → ℝ)
    (hA : ∀ x y, A x y = 1 ∨ A x y = -1)
    (hO : ∀ x x', ∑ y, A x y * A x' y = if x = x' then (Fintype.card Y : ℝ) else 0)
    (W : Submodule ℝ (X → ℝ)) (P : Y → X → ℝ) (hP : ∀ y, P y ∈ W)
    (T : Finset X) (hT : T.Nonempty) (hs : ∀ y, ∀ x ∈ T, 0 < A x y * P y x)
    (w : X → ℝ) (hw : ∀ x ∈ T, 0 < w x) (c : ℝ)
    (hc : ∀ p ∈ W, ∀ x ∈ T, w x * p x ^ 2 ≤ c * ∑ z ∈ T, w z * p z ^ 2) :
    1 ≤ c * rk W T := by
  set d : X → ℝ := fun x => if x ∈ T then Real.sqrt (w x) else 0 with hd
  have hfr := finrank_scaled W T (fun x => Real.sqrt (w x))
      (fun x hx => (Real.sqrt_pos.mpr (hw x hx)).ne')
  rw [← hfr]
  obtain ⟨x0, hx0⟩ := hT
  refine final_ineq A hA hO (W.map (dmap d)) (fun y => dmap d (P y)) (fun y => ⟨P y, hP y, rfl⟩)
    ?_ ?_ c ?_
  · intro y
    rw [sum_scaled_sq T w hw]
    apply sum_pos
    · intro z hz
      have : P y z ≠ 0 := by
        intro h0
        have := hs y z hz
        rw [h0, mul_zero] at this
        exact lt_irrefl _ this
      exact mul_pos (hw z hz) (by positivity)
    · exact ⟨x0, hx0⟩
  · intro y x
    by_cases hx : x ∈ T
    · simp only [dmap_apply, hd, hx, ↓reduceIte]
      have := (hs y x hx).le
      have h2 := Real.sqrt_nonneg (w x)
      calc (0 : ℝ) ≤ Real.sqrt (w x) * (A x y * P y x) := mul_nonneg h2 this
        _ = _ := by ring
    · simp [hd, hx]
  · rintro q ⟨p, hp, rfl⟩ x
    rw [sum_scaled_sq T w hw]
    by_cases hx : x ∈ T
    · simpa only [dmap_apply, hd, hx, ↓reduceIte, mul_pow, Real.sq_sqrt (hw x hx).le] using hc p hp x hx
    · have h0 := hc p hp x0 hx0
      have : 0 ≤ w x0 * p x0 ^ 2 := mul_nonneg (hw x0 hx0).le (sq_nonneg _)
      simp only [dmap_apply, hd, hx, ↓reduceIte, zero_mul]
      rw [zero_pow two_ne_zero]
      linarith

theorem lift_bound (W : Submodule ℝ (X → ℝ)) (T : Finset X) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p ∈ W, ∃ p' ∈ W, (∀ x ∈ T, p' x = p x) ∧
      ∑ z, p' z ^ 2 ≤ K * ∑ z ∈ T, p z ^ 2 := by
  let f : W →ₗ[ℝ] (X → ℝ) := (dmap (fun x => if x ∈ T then 1 else 0)).comp W.subtype
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let G : LinearMap.range f →L[ℝ] W := LinearMap.toContinuousLinearMap g
  refine ⟨Fintype.card X * ‖G‖ ^ 2, by positivity, ?_⟩
  intro p hp
  let r : LinearMap.range f := ⟨f ⟨p, hp⟩, LinearMap.mem_range_self _ _⟩
  have hQ : 0 ≤ ∑ z ∈ T, p z ^ 2 := sum_nonneg fun z _ => sq_nonneg _
  refine ⟨(g r : W), (g r).2, ?_, ?_⟩
  · intro x hx
    have h1 : f.rangeRestrict (g r) = r := by
      exact LinearMap.congr_fun hg r
    have h2 : f (g r) = f ⟨p, hp⟩ := congrArg Subtype.val h1
    have h3 := congrFun h2 x
    simpa [f, hx] using h3
  · have hb : ‖g r‖ ≤ ‖G‖ * ‖r‖ := G.le_opNorm r
    have hr : ‖r‖ ≤ Real.sqrt (∑ z ∈ T, p z ^ 2) := by
      show ‖(f ⟨p, hp⟩ : X → ℝ)‖ ≤ _
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro z
      rw [Real.norm_eq_abs]
      apply Real.abs_le_sqrt
      by_cases hz : z ∈ T
      · simp only [f, LinearMap.comp_apply, Submodule.subtype_apply, dmap_apply, hz, ↓reduceIte,
          one_mul]
        exact single_le_sum (f := fun z => p z ^ 2) (fun i _ => sq_nonneg _) hz
      · simp only [f, LinearMap.comp_apply, Submodule.subtype_apply, dmap_apply, hz, ↓reduceIte,
          zero_mul]
        rw [zero_pow two_ne_zero]
        exact hQ
    have hgr : ‖g r‖ ^ 2 ≤ ‖G‖ ^ 2 * ∑ z ∈ T, p z ^ 2 := by
      have h1 : ‖g r‖ ≤ ‖G‖ * Real.sqrt (∑ z ∈ T, p z ^ 2) :=
        hb.trans (mul_le_mul_of_nonneg_left hr (by positivity))
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rwa [mul_pow, Real.sq_sqrt hQ] at h2
    have hz : ∀ z, ((g r : W) : X → ℝ) z ^ 2 ≤ ‖G‖ ^ 2 * ∑ z ∈ T, p z ^ 2 := by
      intro z
      have h1 : ‖((g r : W) : X → ℝ) z‖ ≤ ‖((g r : W) : X → ℝ)‖ := norm_le_pi_norm _ z
      have h2 : ‖((g r : W) : X → ℝ)‖ = ‖g r‖ := rfl
      rw [h2, Real.norm_eq_abs] at h1
      calc ((g r : W) : X → ℝ) z ^ 2 = |((g r : W) : X → ℝ) z| ^ 2 := (sq_abs _).symm
        _ ≤ ‖g r‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ ≤ _ := hgr
    calc ∑ z, ((g r : W) : X → ℝ) z ^ 2 ≤ ∑ _z : X, ‖G‖ ^ 2 * ∑ z ∈ T, p z ^ 2 :=
          sum_le_sum fun z _ => hz z
      _ = Fintype.card X * ‖G‖ ^ 2 * ∑ z ∈ T, p z ^ 2 := by
          simp only [sum_const, card_univ, nsmul_eq_mul]
          ring

theorem balanced_fp (W : Submodule ℝ (X → ℝ)) (T : Finset X) (hT : T.Nonempty)
    (hne : ∀ x ∈ T, ∃ p ∈ W, p x ≠ 0) (m : ℕ) :
    0 < rk W T ∧ ∃ θ : X → ℝ, (∀ x ∈ T, 0 < θ x) ∧ ∑ x ∈ T, θ x = T.card ∧
      ∀ p ∈ W, ∀ x ∈ T, ((θ x)⁻¹) ^ m * p x ^ 2 ≤
        (rk W T / T.card) * θ x * ∑ z ∈ T, ((θ z)⁻¹) ^ m * p z ^ 2 := by
  have hlev := fun (w : {w : X → ℝ // ∀ x ∈ T, 0 < w x}) => lev_T W T w.1 w.2
  choose S hS0 hSa hSb hSc using hlev
  have hQpos : ∀ (w : {w : X → ℝ // ∀ x ∈ T, 0 < w x}) (p : X → ℝ) (x : X), x ∈ T → p x ≠ 0 →
      0 < w.1 x * p x ^ 2 ∧ w.1 x * p x ^ 2 ≤ ∑ z ∈ T, w.1 z * p z ^ 2 := by
    intro w p x hx hpx
    exact ⟨mul_pos (w.2 x hx) (by positivity),
      single_le_sum (f := fun z => w.1 z * p z ^ 2)
        (fun z hz => mul_nonneg (w.2 z hz).le (sq_nonneg _)) hx⟩
  have hSpos : ∀ w, ∀ x ∈ T, 0 < S w x := by
    intro w x hx
    obtain ⟨p, hp, hpx, heq⟩ := hSb w x hx (hne x hx)
    obtain ⟨h1, h2⟩ := hQpos w p x hx hpx
    rcases (hS0 w x).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at heq
      linarith
  have hSle : ∀ w, ∀ x ∈ T, S w x ≤ 1 := by
    intro w x hx
    obtain ⟨p, hp, hpx, heq⟩ := hSb w x hx (hne x hx)
    obtain ⟨h1, h2⟩ := hQpos w p x hx hpx
    by_contra hgt
    replace hgt := not_le.mp hgt
    have hQ : 0 < ∑ z ∈ T, w.1 z * p z ^ 2 := lt_of_lt_of_le h1 h2
    have : (∑ z ∈ T, w.1 z * p z ^ 2) < S w x * ∑ z ∈ T, w.1 z * p z ^ 2 := by
      nlinarith
    linarith
  have hrk : (0 : ℝ) < rk W T := by
    let w1 : {w : X → ℝ // ∀ x ∈ T, 0 < w x} := ⟨fun _ => 1, fun _ _ => one_pos⟩
    rw [← hSc w1]
    exact sum_pos (fun x hx => hSpos w1 x hx) hT
  have hmono : ∀ w w' : {w : X → ℝ // ∀ x ∈ T, 0 < w x}, (∀ x ∈ T, w.1 x ≤ w'.1 x) →
      ∀ x ∈ T, w.1 x / S w x ≤ w'.1 x / S w' x := by
    intro w w' hww x hx
    obtain ⟨p, hp, hpx, heq⟩ := hSb w' x hx (hne x hx)
    have h1 := hSa w p hp x hx
    have hQQ : ∑ z ∈ T, w.1 z * p z ^ 2 ≤ ∑ z ∈ T, w'.1 z * p z ^ 2 :=
      sum_le_sum fun z hz => mul_le_mul_of_nonneg_right (hww z hz) (sq_nonneg _)
    have h2 : w.1 x * p x ^ 2 ≤ S w x * ∑ z ∈ T, w'.1 z * p z ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_left hQQ (hS0 w x))
    rw [div_le_div_iff₀ (hSpos w x hx) (hSpos w' x hx)]
    have hp2 : 0 < p x ^ 2 := by positivity
    apply le_of_mul_le_mul_right _ hp2
    calc w.1 x * S w' x * p x ^ 2 = (w.1 x * p x ^ 2) * S w' x := by ring
      _ ≤ (S w x * ∑ z ∈ T, w'.1 z * p z ^ 2) * S w' x :=
          mul_le_mul_of_nonneg_right h2 (hS0 w' x)
      _ = S w x * (S w' x * ∑ z ∈ T, w'.1 z * p z ^ 2) := by ring
      _ = S w x * (w'.1 x * p x ^ 2) := by rw [heq]
      _ = w'.1 x * S w x * p x ^ 2 := by ring
  have hσ : ∃ σ : ℝ, 0 < σ ∧ ∀ (b : ℝ) (hb : 0 < b), ∀ x ∈ T,
      σ ≤ S ⟨fun _ => b, fun _ _ => hb⟩ x := by
    choose! p0 hp0W hp0x using hne
    let σf : X → ℝ := fun x => p0 x x ^ 2 / ∑ z ∈ T, p0 x z ^ 2
    obtain ⟨x0, hx0, hmin⟩ := T.exists_min_image σf hT
    have hpos : ∀ x ∈ T, 0 < ∑ z ∈ T, p0 x z ^ 2 := fun x hx =>
      lt_of_lt_of_le (by have := hp0x x hx; positivity)
        (single_le_sum (f := fun z => p0 x z ^ 2) (fun z _ => sq_nonneg _) hx)
    refine ⟨σf x0, div_pos (by have := hp0x x0 hx0; positivity) (hpos x0 hx0), ?_⟩
    intro b hb x hx
    refine (hmin x hx).trans ?_
    have h := hSa ⟨fun _ => b, fun _ _ => hb⟩ (p0 x) (hp0W x hx) x hx
    simp only at h
    rw [← mul_sum] at h
    show p0 x x ^ 2 / ∑ z ∈ T, p0 x z ^ 2 ≤ _
    rw [div_le_iff₀ (hpos x hx)]
    have h' : b * p0 x x ^ 2 ≤ b * (S ⟨fun _ => b, fun _ _ => hb⟩ x * ∑ z ∈ T, p0 x z ^ 2) := by
      linarith [h]
    exact le_of_mul_le_mul_left h' hb
  obtain ⟨σ, hσpos, hσ⟩ := hσ
  have hcard : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = rk W T / T.card := ⟨_, rfl⟩
  rw [← hκ]
  have hκpos : 0 < κ := by rw [hκ]; exact div_pos hrk hcard
  have hκcard : κ * (T.card : ℝ) = rk W T := by rw [hκ]; field_simp
  have he : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hσ1 : σ ≤ 1 := by
    obtain ⟨x, hx⟩ := hT
    exact (hσ 1 one_pos x hx).trans (hSle _ x hx)
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = κ / σ := ⟨_, rfl⟩
  have hbσ : κ = b * σ := by rw [hbdef]; field_simp
  have hab : κ ≤ b := by
    rw [hbdef, le_div_iff₀ hσpos]
    nlinarith
  have hbpos : 0 < b := hκpos.trans_le hab
  let Sf : (X → ℝ) → X → ℝ := fun v x =>
    if h : ∀ x ∈ T, 0 < v x ^ m then S ⟨fun x => v x ^ m, h⟩ x else 1
  let Γ : (X → ℝ) → X → ℝ := fun v x => (κ * v x ^ m / Sf v x) ^ (((m + 1 : ℕ) : ℝ)⁻¹)
  have hbox : ∀ v : X → ℝ, (∀ x, κ ≤ v x) → ∀ x ∈ T, 0 < v x ^ m :=
    fun v hv x _ => pow_pos (hκpos.trans_le (hv x)) m
  have hSf : ∀ v (hv : ∀ x, κ ≤ v x), Sf v = S ⟨fun x => v x ^ m, hbox v hv⟩ := by
    intro v hv
    funext x
    simp only [Sf]
    rw [dite_eq_left_of_eq_true (eq_true (hbox v hv))]
  have hΓmono : ∀ v v' : X → ℝ, (∀ x, κ ≤ v x) → (∀ x, v x ≤ v' x) →
      ∀ x ∈ T, Γ v x ≤ Γ v' x := by
    intro v v' hv hvv x hx
    have hv' : ∀ x, κ ≤ v' x := fun x => (hv x).trans (hvv x)
    simp only [Γ]
    rw [hSf v hv, hSf v' hv']
    apply Real.rpow_le_rpow
    · exact div_nonneg (mul_nonneg hκpos.le (pow_nonneg (hκpos.le.trans (hv x)) m)) (hS0 _ x)
    · have := hmono ⟨fun x => v x ^ m, hbox v hv⟩ ⟨fun x => v' x ^ m, hbox v' hv'⟩
        (fun z _ => pow_le_pow_left₀ (hκpos.le.trans (hv z)) (hvv z) m) x hx
      simp only at this
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left this hκpos.le
    · exact he
  have hΓa : ∀ x ∈ T, κ ≤ Γ (fun _ => κ) x := by
    intro x hx
    have hv : ∀ x : X, κ ≤ (fun _ : X => κ) x := fun _ => le_rfl
    simp only [Γ]
    rw [hSf _ hv]
    have h1 : κ ^ (m + 1) ≤
        κ * κ ^ m / S ⟨fun x => (fun _ : X => κ) x ^ m, hbox _ hv⟩ x := by
      rw [le_div_iff₀ (hSpos _ x hx)]
      have := hSle ⟨fun x => (fun _ : X => κ) x ^ m, hbox _ hv⟩ x hx
      have hpw : 0 ≤ κ ^ (m + 1) := pow_nonneg hκpos.le _
      calc κ ^ (m + 1) * S ⟨fun x => (fun _ : X => κ) x ^ m, hbox _ hv⟩ x
          ≤ κ ^ (m + 1) * 1 := mul_le_mul_of_nonneg_left this hpw
        _ = κ * κ ^ m := by rw [pow_succ]; ring
    calc κ = (κ ^ (m + 1)) ^ (((m + 1 : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast hκpos.le (Nat.succ_ne_zero m)).symm
      _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hκpos.le _) h1 he
  have hΓb : ∀ x ∈ T, Γ (fun _ => b) x ≤ b := by
    intro x hx
    have hv : ∀ x : X, κ ≤ (fun _ : X => b) x := fun _ => hab
    simp only [Γ]
    rw [hSf _ hv]
    have hs : σ ≤ S ⟨fun x => (fun _ : X => b) x ^ m, hbox _ hv⟩ x :=
      hσ (b ^ m) (pow_pos hbpos m) x hx
    have h1 : κ * b ^ m / S ⟨fun x => (fun _ : X => b) x ^ m, hbox _ hv⟩ x ≤ b ^ (m + 1) := by
      rw [div_le_iff₀ (hSpos _ x hx)]
      calc κ * b ^ m = b ^ (m + 1) * σ := by rw [hbσ, pow_succ]; ring
        _ ≤ b ^ (m + 1) * S ⟨fun x => (fun _ : X => b) x ^ m, hbox _ hv⟩ x :=
            mul_le_mul_of_nonneg_left hs (pow_nonneg hbpos.le _)
    calc _ ≤ (b ^ (m + 1)) ^ (((m + 1 : ℕ) : ℝ)⁻¹) :=
          Real.rpow_le_rpow (div_nonneg (mul_nonneg hκpos.le (pow_nonneg hbpos.le _)) (hS0 _ x))
            h1 he
      _ = b := Real.pow_rpow_inv_natCast hbpos.le (Nat.succ_ne_zero m)
  let 𝒜 : Set (X → ℝ) := {v | (∀ x, κ ≤ v x ∧ v x ≤ b) ∧ ∀ x ∈ T, v x ≤ Γ v x}
  have hconst : (fun _ : X => κ) ∈ 𝒜 := ⟨fun _ => ⟨le_rfl, hab⟩, hΓa⟩
  let vs : X → ℝ := fun x => sSup ((fun v : X → ℝ => v x) '' 𝒜)
  have hbdd : ∀ x, BddAbove ((fun v : X → ℝ => v x) '' 𝒜) := fun x =>
    ⟨b, by rintro _ ⟨v, hv, rfl⟩; exact (hv.1 x).2⟩
  have hnen : ∀ x, ((fun v : X → ℝ => v x) '' 𝒜).Nonempty := fun x => ⟨κ, _, hconst, rfl⟩
  have hle : ∀ v ∈ 𝒜, ∀ x, v x ≤ vs x := fun v hv x => le_csSup (hbdd x) ⟨v, hv, rfl⟩
  have hvs1 : ∀ x, κ ≤ vs x := fun x => hle _ hconst x
  have hvs2 : ∀ x, vs x ≤ b := fun x =>
    csSup_le (hnen x) (by rintro _ ⟨v, hv, rfl⟩; exact (hv.1 x).2)
  have hΓbox : ∀ v : X → ℝ, (∀ x, κ ≤ v x ∧ v x ≤ b) → ∀ x ∈ T, κ ≤ Γ v x ∧ Γ v x ≤ b := by
    intro v hv x hx
    exact ⟨(hΓa x hx).trans (hΓmono _ v (fun _ => le_rfl) (fun z => (hv z).1) x hx),
      (hΓmono v _ (fun z => (hv z).1) (fun z => (hv z).2) x hx).trans (hΓb x hx)⟩
  have hpost : ∀ x ∈ T, vs x ≤ Γ vs x := by
    intro x hx
    show sSup ((fun v : X → ℝ => v x) '' 𝒜) ≤ _
    apply csSup_le (hnen x)
    rintro _ ⟨v, hv, rfl⟩
    exact (hv.2 x hx).trans (hΓmono v vs (fun z => (hv.1 z).1) (hle v hv) x hx)
  let v1 : X → ℝ := fun x => if x ∈ T then Γ vs x else vs x
  have hv1T : ∀ x ∈ T, v1 x = Γ vs x := fun x hx => by simp only [v1, hx, ↓reduceIte]
  have hv1ge : ∀ x, vs x ≤ v1 x := by
    intro x
    by_cases hx : x ∈ T
    · rw [hv1T x hx]; exact hpost x hx
    · simp only [v1, hx, ↓reduceIte, le_refl]
  have hv1box : ∀ x, κ ≤ v1 x ∧ v1 x ≤ b := by
    intro x
    by_cases hx : x ∈ T
    · rw [hv1T x hx]; exact hΓbox vs (fun z => ⟨hvs1 z, hvs2 z⟩) x hx
    · simp only [v1, hx, ↓reduceIte]; exact ⟨hvs1 x, hvs2 x⟩
  have hv1A : v1 ∈ 𝒜 := by
    refine ⟨hv1box, ?_⟩
    intro x hx
    rw [hv1T x hx]
    exact hΓmono vs v1 hvs1 hv1ge x hx
  have hfix : ∀ x ∈ T, Γ vs x = vs x := by
    intro x hx
    refine le_antisymm ?_ (hpost x hx)
    rw [← hv1T x hx]
    exact hle v1 hv1A x
  have hSeq : ∀ x ∈ T, S ⟨fun x => vs x ^ m, hbox vs hvs1⟩ x = κ / vs x := by
    intro x hx
    have h := hfix x hx
    simp only [Γ] at h
    rw [hSf vs hvs1] at h
    have hvpos : 0 < vs x := hκpos.trans_le (hvs1 x)
    have hS := hSpos ⟨fun x => vs x ^ m, hbox vs hvs1⟩ x hx
    have hpm : 0 < vs x ^ m := pow_pos hvpos m
    have h2 : ((κ * vs x ^ m / S ⟨fun x => vs x ^ m, hbox vs hvs1⟩ x) ^
        (((m + 1 : ℕ) : ℝ)⁻¹)) ^ (m + 1) = vs x ^ (m + 1) := by rw [h]
    rw [Real.rpow_inv_natCast_pow (div_nonneg (mul_nonneg hκpos.le hpm.le) hS.le)
      (Nat.succ_ne_zero m)] at h2
    rw [div_eq_iff hS.ne'] at h2
    rw [eq_div_iff hvpos.ne']
    apply mul_left_cancel₀ hpm.ne'
    rw [pow_succ] at h2
    linear_combination -h2
  refine ⟨by exact_mod_cast hrk, fun x => (vs x)⁻¹, ?_, ?_, ?_⟩
  · intro x _
    exact inv_pos.mpr (hκpos.trans_le (hvs1 x))
  · have h := hSc ⟨fun x => vs x ^ m, hbox vs hvs1⟩
    rw [sum_congr rfl hSeq] at h
    have hdiv : ∀ x ∈ T, κ / vs x = κ * (vs x)⁻¹ := fun _ _ => div_eq_mul_inv _ _
    rw [sum_congr rfl hdiv, ← mul_sum] at h
    have h2 := hκcard
    apply mul_left_cancel₀ hκpos.ne'
    rw [h, h2]
  · intro p hp x hx
    have h := hSa ⟨fun x => vs x ^ m, hbox vs hvs1⟩ p hp x hx
    rw [hSeq x hx, div_eq_mul_inv] at h
    simp only [inv_inv]
    exact h

theorem signrank_core {Y : Type*} [Fintype Y] [Nonempty Y] (A : X → Y → ℝ)
    (hA : ∀ x y, A x y = 1 ∨ A x y = -1)
    (hO : ∀ x x', ∑ y, A x y * A x' y = if x = x' then (Fintype.card Y : ℝ) else 0)
    (W : Submodule ℝ (X → ℝ)) (P : Y → X → ℝ) (hP : ∀ y, P y ∈ W)
    (hs : ∀ y x, 0 < A x y * P y x) (T : Finset X) : T.card ≤ rk W T ^ 2 := by
  induction T using Finset.strongInduction with
  | H T ih =>
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  have y0 : Y := Classical.arbitrary Y
  have hPne : ∀ y x, P y x ≠ 0 := by
    intro y x h0
    have := hs y x
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this
  have hne : ∀ S : Finset X, ∀ x ∈ S, ∃ p ∈ W, p x ≠ 0 :=
    fun S x _ => ⟨P y0, hP y0, hPne y0 x⟩
  choose Kf hKf0 hKf using fun T' : Finset X => lift_bound W T'
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = ∑ T' ∈ T.powerset, Kf T' := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hKdef]; exact sum_nonneg fun T' _ => hKf0 T'
  have hKle : ∀ T', T' ⊆ T → Kf T' ≤ K := by
    intro T' h
    rw [hKdef]
    exact single_le_sum (f := Kf) (fun i _ => hKf0 i) (mem_powerset.mpr h)
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = T.card := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = rk W T := ⟨_, rfl⟩
  have hn1 : 1 ≤ n := by rw [hn]; exact_mod_cast hT.card_pos
  have hk1 : 1 ≤ k := by rw [hk]; exact_mod_cast (balanced_fp W T hT (hne T) 0).1
  have hnpos : 0 < n := by linarith
  have hkpos : 0 < k := by linarith
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / (2 * n * k ^ 2) := ⟨_, rfl⟩
  have hηpos : 0 < η := by rw [hη]; positivity
  have hηeq : η * (2 * n * k ^ 2) = 1 := by rw [hη]; field_simp
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (1 + n * η) / (1 + n * η + η) := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hρ1 : ρ < 1 := by rw [hρ, div_lt_one (by positivity)]; linarith
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = η / (2 * n) := ⟨_, rfl⟩
  have hμpos : 0 < μ := by rw [hμ]; positivity
  have hμη : μ * (2 * n) = η := by rw [hμ]; field_simp
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hμpos (by linarith : (0 : ℝ) < K + 1)) hρ1
  have hKρ : K * ρ ^ m ≤ μ := by
    have h1 : ρ ^ m * (K + 1) < μ := (lt_div_iff₀ (by linarith)).mp hm
    have h2 : 0 ≤ ρ ^ m := pow_nonneg hρ0 m
    nlinarith
  obtain ⟨-, θ, hθpos, hθsum, hθ⟩ := balanced_fp W T hT (hne T) m
  rw [← hn, ← hk] at hθ
  rw [← hn] at hθsum
  obtain ⟨xmin, hxmin, hmin⟩ := T.exists_min_image θ hT
  have hθmin1 : θ xmin ≤ 1 := by
    have h1 : ∑ _x ∈ T, θ xmin ≤ ∑ x ∈ T, θ x := sum_le_sum fun x hx => hmin x hx
    rw [sum_const, nsmul_eq_mul, hθsum, ← hn] at h1
    have : n * θ xmin ≤ n * 1 := by linarith
    exact le_of_mul_le_mul_left this hnpos
  have hwpos : ∀ x ∈ T, 0 < ((θ x)⁻¹) ^ m := fun x hx => pow_pos (inv_pos.mpr (hθpos x hx)) m
  have hQ0 : ∀ (S : Finset X) (p : X → ℝ), S ⊆ T → 0 ≤ ∑ z ∈ S, ((θ z)⁻¹) ^ m * p z ^ 2 :=
    fun S p hS => sum_nonneg fun z hz => mul_nonneg (hwpos z (hS hz)).le (sq_nonneg _)
  have hfinish : n ≤ k ^ 2 + 1 / 2 → T.card ≤ rk W T ^ 2 := by
    intro h
    by_contra hcon
    have h2 : rk W T ^ 2 + 1 ≤ T.card := by omega
    have h3 : k ^ 2 + 1 ≤ n := by rw [hn, hk]; exact_mod_cast h2
    linarith
  by_cases hcase : ∀ x ∈ T, θ x < θ xmin + n * η
  · apply hfinish
    have hfin := final_T A hA hO W P hP T hT (fun y x _ => hs y x) (fun x => ((θ x)⁻¹) ^ m) hwpos
      (k / n * (1 + n * η)) (by
        intro p hp x hx
        refine (hθ p hp x hx).trans ?_
        apply mul_le_mul_of_nonneg_right _ (hQ0 T p subset_rfl)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := hcase x hx
        linarith)
    rw [← hk] at hfin
    have h1 : n ≤ k ^ 2 * (1 + n * η) := by
      have : n * 1 ≤ n * (k / n * (1 + n * η) * k) := mul_le_mul_of_nonneg_left hfin hnpos.le
      calc n = n * 1 := (mul_one n).symm
        _ ≤ n * (k / n * (1 + n * η) * k) := this
        _ = k ^ 2 * (1 + n * η) := by field_simp
    have h2 : k ^ 2 * (n * η) = 1 / 2 := by linear_combination (1 / 2) * hηeq
    linarith
  · simp only [not_forall, not_lt] at hcase
    obtain ⟨xmax, hxmax, hmax⟩ := hcase
    let Tj : ℕ → Finset X := fun j => T.filter (fun x => θ x < θ xmin + j * η)
    have hTjmem : ∀ j x, x ∈ Tj j ↔ x ∈ T ∧ θ x < θ xmin + j * η := fun j x => mem_filter
    have hTjmono : ∀ j, Tj j ⊆ Tj (j + 1) := by
      intro j x hx
      rw [hTjmem] at hx ⊢
      refine ⟨hx.1, hx.2.trans_le ?_⟩
      push_cast
      linarith
    have hgap : ∃ j : ℕ, 1 ≤ j ∧ j < T.card ∧ Tj j = Tj (j + 1) := by
      by_contra hno
      have hno' : ∀ j : ℕ, 1 ≤ j → j < T.card → Tj j ≠ Tj (j + 1) :=
        fun j h1 h2 h3 => hno ⟨j, h1, h2, h3⟩
      have hcardj : ∀ j : ℕ, 1 ≤ j → j ≤ T.card → j ≤ (Tj j).card := by
        intro j hj
        induction j, hj using Nat.le_induction with
        | base =>
          intro _
          apply Finset.card_pos.mpr
          refine ⟨xmin, (hTjmem 1 xmin).mpr ⟨hxmin, ?_⟩⟩
          push_cast
          linarith
        | succ j hj ihj =>
          intro hle
          have h1 := ihj (by omega)
          have h2 : (Tj j).card < (Tj (j + 1)).card :=
            Finset.card_lt_card ((hTjmono j).ssubset_of_ne (hno' j hj (by omega)))
          omega
      have h1 := hcardj T.card hT.card_pos le_rfl
      have h2 : Tj T.card ⊆ T.erase xmax := by
        intro x hx
        rw [hTjmem] at hx
        rw [mem_erase]
        refine ⟨?_, hx.1⟩
        rintro rfl
        rw [← hn] at hx
        linarith [hx.2]
      have h3 := Finset.card_le_card h2
      rw [Finset.card_erase_of_mem hxmax] at h3
      have := hT.card_pos
      omega
    obtain ⟨j, hj1, hjn, hjeq⟩ := hgap
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hjn' : (j : ℝ) + 1 ≤ n := by rw [hn]; exact_mod_cast hjn
    have hjη : (j : ℝ) * η ≤ n * η := mul_le_mul_of_nonneg_right (by linarith) hηpos.le
    have hjη1 : η ≤ (j : ℝ) * η := by
      have := mul_le_mul_of_nonneg_right hj1' hηpos.le
      linarith
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = θ xmin + j * η := ⟨_, rfl⟩
    obtain ⟨T', hT'⟩ : ∃ T' : Finset X, T' = Tj j := ⟨_, rfl⟩
    have hT'sub : T' ⊆ T := by rw [hT']; exact filter_subset _ _
    have hin : ∀ x ∈ T', θ x < a := by
      intro x hx
      rw [hT', hTjmem] at hx
      rw [ha]
      exact hx.2
    have hout : ∀ x ∈ T, x ∉ T' → a + η ≤ θ x := by
      intro x hx hx'
      rw [hT', hjeq, hTjmem] at hx'
      have h1 : ¬ θ x < θ xmin + ((j + 1 : ℕ) : ℝ) * η := fun h => hx' ⟨hx, h⟩
      push_cast at h1
      rw [ha]
      linarith [not_lt.mp h1]
    have hxminT' : xmin ∈ T' := by
      rw [hT', hTjmem]
      exact ⟨hxmin, by linarith⟩
    have hxmaxT' : xmax ∉ T' := fun h => by
      have := hin xmax h
      rw [ha] at this
      linarith
    have hss : T' ⊂ T := hT'sub.ssubset_of_ne (fun h => hxmaxT' (h ▸ hxmax))
    have hapos : 0 < a := by
      have := hθpos xmin hxmin
      rw [ha]
      linarith
    have ha1 : a ≤ 1 + n * η := by rw [ha]; linarith
    have hih := ih T' hss
    obtain ⟨n', hn'⟩ : ∃ n' : ℝ, n' = T'.card := ⟨_, rfl⟩
    obtain ⟨j', hj'⟩ : ∃ j' : ℝ, j' = rk W T' := ⟨_, rfl⟩
    have hn'1 : 1 ≤ n' := by
      rw [hn']
      exact_mod_cast Finset.card_pos.mpr ⟨xmin, hxminT'⟩
    have hn'n : n' + 1 ≤ n := by
      rw [hn', hn]
      exact_mod_cast Finset.card_lt_card hss
    have hih' : n' ≤ j' ^ 2 := by rw [hn', hj']; exact_mod_cast hih
    have hj'k : j' ≤ k := by rw [hj', hk]; exact_mod_cast rk_mono W hT'sub
    have hj'0 : 0 ≤ j' := by rw [hj']; exact Nat.cast_nonneg _
    have hj'pos : 0 < j' := by
      rcases hj'0.lt_or_eq with h | h
      · exact h
      · rw [← h] at hih'
        norm_num at hih'
        linarith
    have hwin : ∀ x ∈ T', (a⁻¹) ^ m ≤ ((θ x)⁻¹) ^ m := fun x hx =>
      pow_le_pow_left₀ (inv_nonneg.mpr hapos.le)
        (inv_anti₀ (hθpos x (hT'sub hx)) (hin x hx).le) m
    have hwout : ∀ x ∈ T \ T', ((θ x)⁻¹) ^ m ≤ ((a + η)⁻¹) ^ m := by
      intro x hx
      rw [mem_sdiff] at hx
      exact pow_le_pow_left₀ (inv_nonneg.mpr (hθpos x hx.1).le)
        (inv_anti₀ (by linarith) (hout x hx.1 hx.2)) m
    have hratio : ((a + η)⁻¹) ^ m * a ^ m ≤ ρ ^ m := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      rw [hρ, inv_mul_eq_div, div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith
    have hdom : ∀ p ∈ W, ∀ x ∈ T', ((θ x)⁻¹) ^ m * p x ^ 2 ≤
        k / n * θ x * (1 + K * ρ ^ m) * ∑ z ∈ T', ((θ z)⁻¹) ^ m * p z ^ 2 := by
      intro p hp x hx
      obtain ⟨p', hp', hpeq, hpb⟩ := hKf T' p hp
      have h1 := hθ p' hp' x (hT'sub hx)
      rw [hpeq x hx] at h1
      have hsplit : ∑ z ∈ T, ((θ z)⁻¹) ^ m * p' z ^ 2 =
          ∑ z ∈ T \ T', ((θ z)⁻¹) ^ m * p' z ^ 2 + ∑ z ∈ T', ((θ z)⁻¹) ^ m * p z ^ 2 := by
        rw [← sum_sdiff hT'sub]
        congr 1
        exact sum_congr rfl fun z hz => by rw [hpeq z hz]
      have hQ' := hQ0 T' p hT'sub
      have hamp : 0 < a ^ m := pow_pos hapos m
      have hP2 : ∑ z ∈ T', p z ^ 2 ≤ a ^ m * ∑ z ∈ T', ((θ z)⁻¹) ^ m * p z ^ 2 := by
        rw [mul_sum]
        apply sum_le_sum
        intro z hz
        have := hwin z hz
        calc p z ^ 2 = a ^ m * ((a⁻¹) ^ m * p z ^ 2) := by
              rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hapos.ne', one_pow, one_mul]
          _ ≤ a ^ m * (((θ z)⁻¹) ^ m * p z ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (sq_nonneg _)) hamp.le
      have hc0 : 0 ≤ ((a + η)⁻¹) ^ m := pow_nonneg (inv_nonneg.mpr (by linarith)) m
      have hout2 : ∑ z ∈ T \ T', ((θ z)⁻¹) ^ m * p' z ^ 2 ≤
          K * ρ ^ m * ∑ z ∈ T', ((θ z)⁻¹) ^ m * p z ^ 2 := by
        calc ∑ z ∈ T \ T', ((θ z)⁻¹) ^ m * p' z ^ 2
            ≤ ∑ z ∈ T \ T', ((a + η)⁻¹) ^ m * p' z ^ 2 :=
              sum_le_sum fun z hz => mul_le_mul_of_nonneg_right (hwout z hz) (sq_nonneg _)
          _ = ((a + η)⁻¹) ^ m * ∑ z ∈ T \ T', p' z ^ 2 := by rw [mul_sum]
          _ ≤ ((a + η)⁻¹) ^ m * ∑ z, p' z ^ 2 :=
              mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
                fun _ _ _ => sq_nonneg _) hc0
          _ ≤ ((a + η)⁻¹) ^ m * (K * ∑ z ∈ T', p z ^ 2) :=
              mul_le_mul_of_nonneg_left (hpb.trans (mul_le_mul_of_nonneg_right (hKle T' hT'sub)
                (sum_nonneg fun _ _ => sq_nonneg _))) hc0
          _ ≤ ((a + η)⁻¹) ^ m * (K * (a ^ m * ∑ z ∈ T', ((θ z)⁻¹) ^ m * p z ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP2 hK0) hc0
          _ = K * (((a + η)⁻¹) ^ m * a ^ m) * ∑ z ∈ T', ((θ z)⁻¹) ^ m * p z ^ 2 := by ring
          _ ≤ K * ρ ^ m * ∑ z ∈ T', ((θ z)⁻¹) ^ m * p z ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hK0) hQ'
      rw [hsplit] at h1
      have hcoef : 0 ≤ k / n * θ x := mul_nonneg (by positivity) (hθpos x (hT'sub hx)).le
      calc ((θ x)⁻¹) ^ m * p x ^ 2
          ≤ k / n * θ x * (∑ z ∈ T \ T', ((θ z)⁻¹) ^ m * p' z ^ 2 +
              ∑ z ∈ T', ((θ z)⁻¹) ^ m * p z ^ 2) := h1
        _ ≤ k / n * θ x * (K * ρ ^ m * ∑ z ∈ T', ((θ z)⁻¹) ^ m * p z ^ 2 +
              ∑ z ∈ T', ((θ z)⁻¹) ^ m * p z ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) hcoef
        _ = _ := by ring
    obtain ⟨s, hs0, -, hsb, hsc⟩ := lev_T W T' (fun x => ((θ x)⁻¹) ^ m)
      (fun x hx => hwpos x (hT'sub hx))
    have hsle : ∀ x ∈ T', s x ≤ k / n * θ x * (1 + K * ρ ^ m) := by
      intro x hx
      obtain ⟨p, hp, hpx, heq⟩ := hsb x hx (hne T' x hx)
      have hd := hdom p hp x hx
      rw [heq] at hd
      have hQpos : 0 < ∑ z ∈ T', ((θ z)⁻¹) ^ m * p z ^ 2 :=
        lt_of_lt_of_le (mul_pos (hwpos x (hT'sub hx)) (by positivity))
          (single_le_sum (f := fun z => ((θ z)⁻¹) ^ m * p z ^ 2)
            (fun z hz => mul_nonneg (hwpos z (hT'sub hz)).le (sq_nonneg _)) hx)
      exact le_of_mul_le_mul_right hd hQpos
    have hrk' : j' ≤ k / n * (1 + K * ρ ^ m) * ∑ x ∈ T', θ x := by
      rw [hj', ← hsc, mul_sum]
      exact sum_le_sum fun x hx => (hsle x hx).trans_eq (by ring)
    have hsumsplit : ∑ x ∈ T \ T', θ x + ∑ x ∈ T', θ x = n := by
      rw [sum_sdiff hT'sub, hθsum]
    have hcardsplit : ((T \ T').card : ℝ) + n' = n := by
      rw [hn', hn]
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hT'sub
    have hmargin : ∑ x ∈ T', θ x ≤ n' * (1 - μ) := by
      have hμ1 : n' * μ ≤ η / 2 := by
        have : n' * μ ≤ n * μ := mul_le_mul_of_nonneg_right (by linarith) hμpos.le
        linarith
      by_cases hcs : a + η / 2 ≤ 1
      · have h1 : ∑ x ∈ T', θ x ≤ ∑ _x ∈ T', a := sum_le_sum fun x hx => (hin x hx).le
        rw [sum_const, nsmul_eq_mul, ← hn'] at h1
        have h2 : n' * a ≤ n' * (1 - η / 2) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have h3 : η / 2 ≤ n' * (η / 2) := by
          have := mul_le_mul_of_nonneg_right hn'1 (by linarith : (0 : ℝ) ≤ η / 2)
          linarith
        linarith
      · replace hcs := not_le.mp hcs
        have h1 : ∑ _x ∈ T \ T', (a + η) ≤ ∑ x ∈ T \ T', θ x :=
          sum_le_sum fun x hx => hout x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
        rw [sum_const, nsmul_eq_mul] at h1
        have hc1 : (1 : ℝ) ≤ ((T \ T').card : ℝ) := by linarith
        have h2 : ((T \ T').card : ℝ) * (1 + η / 2) ≤ ((T \ T').card : ℝ) * (a + η) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have h3 : η / 2 ≤ ((T \ T').card : ℝ) * (η / 2) := by
          have := mul_le_mul_of_nonneg_right hc1 (by linarith : (0 : ℝ) ≤ η / 2)
          linarith
        linarith
    have hkey : j' * n ≤ k * n' := by
      have h1 : j' ≤ k / n * (1 + μ) * (n' * (1 - μ)) :=
        hrk'.trans (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hmargin
          (sum_nonneg fun x hx => (hθpos x (hT'sub hx)).le) (by positivity))
      have h2 : k / n * (1 + μ) * (n' * (1 - μ)) ≤ k / n * n' := by
        have hc : 0 ≤ k / n * n' := by positivity
        have : k / n * (1 + μ) * (n' * (1 - μ)) = k / n * n' - k / n * n' * μ ^ 2 := by ring
        rw [this]
        have : 0 ≤ k / n * n' * μ ^ 2 := by positivity
        linarith
      have h3 : j' * n ≤ k / n * n' * n := mul_le_mul_of_nonneg_right (h1.trans h2) hnpos.le
      calc j' * n ≤ k / n * n' * n := h3
        _ = k * n' := by field_simp
    apply hfinish
    have h1 : j' * n ≤ j' * (k * j') := by
      have : k * n' ≤ k * j' ^ 2 := mul_le_mul_of_nonneg_left hih' hkpos.le
      calc j' * n ≤ k * n' := hkey
        _ ≤ k * j' ^ 2 := this
        _ = j' * (k * j') := by ring
    have h2 : n ≤ k * j' := le_of_mul_le_mul_left h1 hj'pos
    have h3 : k * j' ≤ k * k := mul_le_mul_of_nonneg_left hj'k hkpos.le
    have h4 : k * k = k ^ 2 := by ring
    linarith

end Weighted

section Top

theorem ipSign_comm (n : ℕ) (x y : Fin n → Bool) : ipSign n x y = ipSign n y x := by
  unfold ipSign
  congr 2
  ext i
  simp only [mem_filter, mem_univ, true_and]
  exact and_comm

theorem ipSign_eq_ite (n : ℕ) (x y : Fin n → Bool) :
    ipSign n x y =
      if (univ.filter (fun i : Fin n => x i = true ∧ y i = true)).card % 2 = 1 then -1 else 1 := by
  unfold ipSign
  split_ifs with h
  · exact Odd.neg_one_pow (Nat.odd_iff.mpr h)
  · exact Even.neg_one_pow (Nat.even_iff.mpr (by omega))

theorem signrank_ip (n m V : ℕ) (c : Fin m → ℤ) (t0 : ℤ) (a b : Fin m → (Fin n → Bool) → ℤ)
    (t : Fin m → ℤ) (hV : ∀ j : Fin m, (Finset.univ.image (a j)).card ≤ V)
    (h : ∀ x y : Fin n → Bool,
      (t0 ≤ ∑ j : Fin m, c j * (if t j ≤ a j x + b j y then 1 else 0)) ↔
        (Finset.univ.filter (fun i : Fin n => x i = true ∧ y i = true)).card % 2 = 1) :
    2 ^ n ≤ (m * V + 1) ^ 2 := by
  classical
  let X := Fin n → Bool
  let ι := Option (Σ j : Fin m, {v : ℤ // v ∈ Finset.univ.image (a j)})
  let F : ι → (X → ℝ) := fun o => match o with
    | none => fun _ => 1
    | some ⟨j, v⟩ => fun x => if a j x = v.1 then 1 else 0
  let W : Submodule ℝ (X → ℝ) := Submodule.span ℝ (Set.range F)
  let A : X → X → ℝ := fun x y => (ipSign n x y : ℝ)
  let P : X → X → ℝ := fun y x =>
    (2 * (t0 : ℝ) - 1) - 2 * ∑ j : Fin m, (c j : ℝ) * (if t j ≤ a j x + b j y then 1 else 0)
  have hA : ∀ x y, A x y = 1 ∨ A x y = -1 := by
    intro x y
    simp only [A, ipSign_eq_ite]
    split_ifs
    · right; norm_num
    · left; norm_num
  have hO : ∀ x x', ∑ y, A x y * A x' y = if x = x' then (Fintype.card X : ℝ) else 0 := by
    intro x x'
    have h1 := ipSign_orth n x x'
    have h2 : ∑ y, A x y * A x' y = ((∑ y : Fin n → Bool, ipSign n y x * ipSign n y x' : ℤ) : ℝ) := by
      push_cast
      apply sum_congr rfl
      intro y _
      simp only [A]
      rw [ipSign_comm n x y, ipSign_comm n x' y]
    rw [h2, h1]
    have hc : (Fintype.card X : ℝ) = 2 ^ n := by simp [X]
    rw [hc]
    split_ifs <;> simp
  have hP : ∀ y, P y ∈ W := by
    intro y
    have hG : ∀ j : Fin m, (fun x : X => (if t j ≤ a j x + b j y then (1 : ℝ) else 0)) ∈ W := by
      intro j
      have heq : (fun x : X => (if t j ≤ a j x + b j y then (1 : ℝ) else 0)) =
          ∑ v : {v : ℤ // v ∈ Finset.univ.image (a j)},
            (if t j ≤ v.1 + b j y then (1 : ℝ) else 0) • F (some ⟨j, v⟩) := by
        funext x
        rw [Finset.sum_apply]
        rw [Finset.sum_eq_single ⟨a j x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩]
        · simp [F]
        · intro v _ hv
          have : ¬ a j x = v.1 := fun h => hv (Subtype.ext h.symm)
          simp [F, this]
        · intro hx
          exact absurd (Finset.mem_univ _) hx
      rw [heq]
      exact Submodule.sum_mem _ fun v _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨some ⟨j, v⟩, rfl⟩)
    have h1 : (fun _ : X => (1 : ℝ)) ∈ W := Submodule.subset_span ⟨none, rfl⟩
    have heq : P y = (2 * (t0 : ℝ) - 1) • (fun _ : X => (1 : ℝ)) -
        (2 : ℝ) • ∑ j : Fin m, (c j : ℝ) •
          (fun x : X => (if t j ≤ a j x + b j y then (1 : ℝ) else 0)) := by
      funext x
      simp only [P, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_one]
    rw [heq]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ h1)
      (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hG j)))
  have hs : ∀ y x, 0 < A x y * P y x := by
    intro y x
    have hcast : (∑ j : Fin m, (c j : ℝ) * (if t j ≤ a j x + b j y then 1 else 0)) =
        ((∑ j : Fin m, c j * (if t j ≤ a j x + b j y then 1 else 0) : ℤ) : ℝ) := by
      push_cast
      rfl
    simp only [A, P]
    rw [hcast, ipSign_eq_ite]
    have hxy := h x y
    split_ifs with hodd
    · have h1 : t0 ≤ ∑ j : Fin m, c j * (if t j ≤ a j x + b j y then 1 else 0) := hxy.mpr hodd
      have h2 : (t0 : ℝ) ≤ ((∑ j : Fin m, c j * (if t j ≤ a j x + b j y then 1 else 0) : ℤ) : ℝ) := by
        exact_mod_cast h1
      push_cast at h2 ⊢
      linarith
    · have h1 : ∑ j : Fin m, c j * (if t j ≤ a j x + b j y then 1 else 0) + 1 ≤ t0 := by
        have := mt hxy.mp hodd
        omega
      have h2 : ((∑ j : Fin m, c j * (if t j ≤ a j x + b j y then 1 else 0) : ℤ) : ℝ) + 1 ≤ t0 := by
        exact_mod_cast h1
      push_cast at h2 ⊢
      linarith
  have hcore := signrank_core A hA hO W P hP hs Finset.univ
  have hcardX : (Finset.univ : Finset X).card = 2 ^ n := by simp [X]
  have hfr : finrank ℝ W ≤ m * V + 1 := by
    have h1 : finrank ℝ W ≤ Fintype.card ι := finrank_range_le_card F
    have h2 : Fintype.card ι = (∑ j : Fin m, (Finset.univ.image (a j)).card) + 1 := by
      simp [ι]
    have h3 : ∑ j : Fin m, (Finset.univ.image (a j)).card ≤ m * V := by
      have := Finset.sum_le_card_nsmul Finset.univ (fun j : Fin m => (Finset.univ.image (a j)).card) V
        (fun j _ => hV j)
      simpa using this
    omega
  rw [hcardX] at hcore
  calc 2 ^ n ≤ rk W Finset.univ ^ 2 := hcore
    _ ≤ (m * V + 1) ^ 2 := Nat.pow_le_pow_left ((rk_le W _).trans hfr) 2

end Top

end SR

namespace E833

abbrev Q (b c : ℕ) := Fin b × Bool × (Fin c → Bool)
abbrev V (b c : ℕ) := Bool ⊕ Q b c

def par {c : ℕ} (u v : Fin c → Bool) : Bool :=
  decide (Odd (Finset.univ.filter (fun t => u t = true ∧ v t = true)).card)

def blk {b c : ℕ} (x : Fin (b * c) → Bool) (i : Fin b) : Fin c → Bool :=
  fun t => x (finProdFinEquiv (i, t))

def aok {b c : ℕ} (x : Fin (b * c) → Bool) (q : Q b c) : Prop :=
  blk x q.1 = q.2.2 ∧ (q.1.val = 0 → q.2.1 = false)

def eok {b c : ℕ} (y : Fin (b * c) → Bool) (q : Q b c) : Prop :=
  q.1.val + 1 = b → xor q.2.1 (par q.2.2 (blk y q.1)) = true

def link {b c : ℕ} (y : Fin (b * c) → Bool) (q r : Q b c) : Prop :=
  (r.1.val = q.1.val + 1 ∧ r.2.1 = xor q.2.1 (par q.2.2 (blk y q.1))) ∨
  (q.1.val = r.1.val + 1 ∧ q.2.1 = xor r.2.1 (par r.2.2 (blk y r.1))) ∨
  q.1.val + 2 ≤ r.1.val ∨ r.1.val + 2 ≤ q.1.val

def Adj {b c : ℕ} (x y : Fin (b * c) → Bool) : V b c → V b c → Prop
  | .inl a, .inl a' => a ≠ a'
  | .inl false, .inr q => aok x q
  | .inr q, .inl false => aok x q
  | .inl true, .inr q => eok y q
  | .inr q, .inl true => eok y q
  | .inr q, .inr r => link y q r

lemma adj_symm {b c : ℕ} (x y : Fin (b * c) → Bool) (v w : V b c) :
    Adj x y v w → Adj x y w v := by
  rcases v with (_ | _) | q <;> rcases w with (_ | _) | r <;> simp only [Adj] <;> intro h <;>
    first
    | exact h
    | exact Ne.symm h
    | (unfold link at *; tauto)

lemma adj_indep {b c : ℕ} (v w : V b c) :
    (∀ x x' y : Fin (b * c) → Bool, Adj x y v w ↔ Adj x' y v w) ∨
    (∀ x y y' : Fin (b * c) → Bool, Adj x y v w ↔ Adj x y' v w) := by
  rcases v with (_ | _) | q <;> rcases w with (_ | _) | r <;>
    first
    | (left; intros; exact Iff.rfl)
    | (right; intros; exact Iff.rfl)

lemma tri_mono {a b : ℕ} (h : a ≤ b) : a * (a - 1) / 2 ≤ b * (b - 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

lemma tri_lt {i j M : ℕ} (h : i < j) (hM : j < M) :
    j * (j - 1) / 2 + i < M * (M - 1) / 2 := by
  have h1 := Nat.triangle_succ j
  have h2 := tri_mono (show j + 1 ≤ M by omega)
  omega

lemma tri_inj {i j i' j' : ℕ} (h : i < j) (h' : i' < j')
    (he : j * (j - 1) / 2 + i = j' * (j' - 1) / 2 + i') : j = j' ∧ i = i' := by
  rcases Nat.lt_trichotomy j j' with hl | hl | hl
  · have h1 := Nat.triangle_succ j
    have h2 := tri_mono (show j + 1 ≤ j' by omega)
    omega
  · subst hl; omega
  · have h1 := Nat.triangle_succ j'
    have h2 := tri_mono (show j' + 1 ≤ j by omega)
    omega

noncomputable def enc {b c N : ℕ} (σ : Fin N ≃ V b c) (x y : Fin (b * c) → Bool) :
    List Bool := by
  classical exact (List.ofFn (fun p : Fin (N.choose 2) => decide (∃ i j : Fin N,
    (i : ℕ) < (j : ℕ) ∧ (j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ) = p.val ∧ Adj x y (σ i) (σ j))))

lemma enc_length {b c N : ℕ} (σ : Fin N ≃ V b c) (x y : Fin (b * c) → Bool) :
    (enc σ x y).length = N.choose 2 := by simp [enc]

lemma enc_getD_lt {b c N : ℕ} (σ : Fin N ≃ V b c) (x y : Fin (b * c) → Bool) (p : ℕ)
    (hp : p < N.choose 2) : (enc σ x y).getD p false = true ↔
      ∃ i j : Fin N, (i : ℕ) < (j : ℕ) ∧
        (j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ) = p ∧ Adj x y (σ i) (σ j) := by
  simp [enc, List.getD_eq_getElem?_getD, hp]

lemma enc_getD {b c N : ℕ} (σ : Fin N ≃ V b c) (x y : Fin (b * c) → Bool) (i j : Fin N)
    (h : (i : ℕ) < (j : ℕ)) :
    (enc σ x y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true ↔
      Adj x y (σ i) (σ j) := by
  rw [enc_getD_lt σ x y _ (by rw [Nat.choose_two_right]; exact tri_lt h j.isLt)]
  constructor
  · rintro ⟨i', j', h', he, ha⟩
    obtain ⟨hj, hi⟩ := tri_inj h' h he
    rw [Fin.ext hj, Fin.ext hi] at ha
    exact ha
  · intro ha
    exact ⟨i, j, h, rfl, ha⟩

lemma enc_indep {b c N : ℕ} (σ : Fin N ≃ V b c) (p : ℕ) :
    (∀ x x' y : Fin (b * c) → Bool, (enc σ x y).getD p false = (enc σ x' y).getD p false) ∨
    (∀ x y y' : Fin (b * c) → Bool, (enc σ x y).getD p false = (enc σ x y').getD p false) := by
  by_cases hp : p < N.choose 2
  · by_cases hex : ∃ i j : Fin N, (i : ℕ) < (j : ℕ) ∧
        (j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ) = p
    · obtain ⟨i, j, hij, rfl⟩ := hex
      rcases adj_indep (σ i) (σ j) with h | h
      · left; intro x x' y
        apply Bool.eq_iff_iff.2
        rw [enc_getD σ _ _ _ _ hij, enc_getD σ _ _ _ _ hij]
        exact h x x' y
      · right; intro x y y'
        apply Bool.eq_iff_iff.2
        rw [enc_getD σ _ _ _ _ hij, enc_getD σ _ _ _ _ hij]
        exact h x y y'
    · left; intro x x' y
      apply Bool.eq_iff_iff.2
      rw [enc_getD_lt σ _ _ _ hp, enc_getD_lt σ _ _ _ hp]
      constructor <;> rintro ⟨i, j, h1, h2, -⟩ <;> exact absurd ⟨i, j, h1, h2⟩ hex
  · left; intro x x' y
    rw [List.getD_eq_default _ _ (by rw [enc_length]; omega),
      List.getD_eq_default _ _ (by rw [enc_length]; omega)]

lemma clique_transfer {b c N : ℕ} (σ : Fin N ≃ V b c) (x y : Fin (b * c) → Bool) (k : ℕ) :
    (∃ S : Finset (Fin N), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        (enc σ x y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ↔
    (∃ T : Finset (V b c), T.card = k ∧ ∀ p ∈ T, ∀ q ∈ T, p ≠ q → Adj x y p q) := by
  constructor
  · rintro ⟨S, hS, hadj⟩
    refine ⟨S.map σ.toEmbedding, by simp [hS], ?_⟩
    intro p hp q hq hpq
    rw [Finset.mem_map_equiv] at hp hq
    have hne : σ.symm p ≠ σ.symm q := fun h => hpq (σ.symm.injective h)
    rcases lt_or_gt_of_ne hne with h | h
    · have := hadj _ hp _ hq h
      rw [enc_getD σ x y _ _ h] at this; simpa using this
    · have := hadj _ hq _ hp h
      rw [enc_getD σ x y _ _ h] at this; simp at this; exact adj_symm _ _ _ _ this
  · rintro ⟨T, hT, hadj⟩
    refine ⟨T.map σ.symm.toEmbedding, by simp [hT], ?_⟩
    intro u hu v hv huv
    rw [Finset.mem_map_equiv] at hu hv
    simp only [Equiv.symm_symm] at hu hv
    rw [enc_getD σ x y _ _ huv]
    exact hadj _ hu _ hv (fun h => (Fin.ne_of_lt huv) (σ.injective h))

lemma card_V (b c : ℕ) : Fintype.card (V b c) = 2 + b * 2 ^ (c + 1) := by
  simp only [V, Q, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, pow_succ]
  ring

section core
variable {b c : ℕ} (x y : Fin (b * c) → Bool)

def nb (i : Fin b) : ℕ := (Finset.univ.filter (fun t => blk x i t = true ∧ blk y i t = true)).card

def nb' (k : ℕ) : ℕ := if h : k < b then nb x y ⟨k, h⟩ else 0

def P (k : ℕ) : Bool := decide (Odd (∑ k' ∈ Finset.range k, nb' x y k'))

lemma total_eq : (Finset.univ.filter (fun k : Fin (b * c) => x k = true ∧ y k = true)).card =
    ∑ k ∈ Finset.range b, nb' x y k := by
  rw [← Fin.sum_univ_eq_sum_range, Finset.card_filter, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [nb', i.isLt, ↓reduceDIte, Fin.eta, nb]
  rw [Finset.card_filter]
  rfl

lemma P_zero : P x y 0 = false := by simp [P]

lemma P_succ (i : Fin b) :
    P x y (i.val + 1) = xor (P x y i.val) (par (blk x i) (blk y i)) := by
  unfold P
  have hj : nb' x y i.val = nb x y i := by
    simp only [nb', i.isLt, ↓reduceDIte, Fin.eta]
  have hp : par (blk x i) (blk y i) = decide (Odd (nb x y i)) := rfl
  rw [hp, Finset.sum_range_succ, hj]
  by_cases h1 : Odd (∑ k ∈ Finset.range i.val, nb' x y k) <;>
    by_cases h2 : Odd (nb x y i) <;> simp [h1, h2, Nat.odd_add, ← Nat.not_odd_iff_even]

lemma P_last : P x y b =
    decide (Odd (Finset.univ.filter (fun k : Fin (b * c) => x k = true ∧ y k = true)).card) := by
  unfold P; rw [total_eq]

lemma core (hb : 0 < b) :
    (∃ T : Finset (V b c), T.card = b + 2 ∧ ∀ p ∈ T, ∀ q ∈ T, p ≠ q → Adj x y p q) ↔
    Odd (Finset.univ.filter (fun k : Fin (b * c) => x k = true ∧ y k = true)).card := by
  constructor
  · rintro ⟨T, hT, hadj⟩
    have hsum := Finset.card_toLeft_add_card_toRight (u := T)
    have hL : T.toLeft.card ≤ 2 := by simpa using Finset.card_le_univ T.toLeft
    have hinj : Set.InjOn (fun q : Q b c => q.1) T.toRight := by
      intro q hq r hr hqr
      by_contra hne
      rw [Finset.mem_coe, Finset.mem_toRight] at hq hr
      have := hadj _ hq _ hr (fun h => hne (Sum.inr_injective h))
      simp only [Adj, link] at this
      have : q.1.val = r.1.val := congrArg Fin.val hqr
      omega
    have hR : T.toRight.card ≤ b := by
      simpa using Finset.card_le_card_of_injOn (fun q : Q b c => q.1)
        (t := (Finset.univ : Finset (Fin b))) (fun _ _ => Finset.mem_univ _) hinj
    have hL2 : T.toLeft = Finset.univ := Finset.eq_univ_of_card _ (by simp; omega)
    have hR2 : T.toRight.image (fun q : Q b c => q.1) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hinj]; simp; omega)
    have hA : Sum.inl false ∈ T := by
      rw [← Finset.mem_toLeft, hL2]; exact Finset.mem_univ _
    have hB : Sum.inl true ∈ T := by
      rw [← Finset.mem_toLeft, hL2]; exact Finset.mem_univ _
    have hg : ∀ i : Fin b, ∃ q : Q b c, Sum.inr q ∈ T ∧ q.1 = i := by
      intro i
      have : i ∈ T.toRight.image (fun q : Q b c => q.1) := by rw [hR2]; exact Finset.mem_univ _
      obtain ⟨q, hq, hqi⟩ := Finset.mem_image.1 this
      exact ⟨q, Finset.mem_toRight.1 hq, hqi⟩
    choose g hgT hgi using hg
    have hgA : ∀ i, blk x i = (g i).2.2 ∧ (i.val = 0 → (g i).2.1 = false) := by
      intro i
      have := hadj _ hA _ (hgT i) (by simp)
      simp only [Adj, aok] at this
      rw [hgi] at this; exact this
    have hgB : ∀ i, (i.val + 1 = b → xor (g i).2.1 (par (g i).2.2 (blk y i)) = true) := by
      intro i
      have := hadj _ hB _ (hgT i) (by simp)
      simp only [Adj, eok] at this
      rw [hgi] at this; exact this
    have hs : ∀ k (hk : k < b), (g ⟨k, hk⟩).2.1 = P x y k := by
      intro k
      induction k with
      | zero =>
        intro hk
        rw [P_zero]
        exact (hgA _).2 rfl
      | succ k ih =>
        intro hk
        have hl := hadj _ (hgT ⟨k, by omega⟩) _ (hgT ⟨k + 1, hk⟩) (by
          intro h; have := congrArg (fun q => Fin.val q.1) (Sum.inr_injective h)
          simp only [hgi] at this; omega)
        simp only [Adj, link, hgi] at hl
        rcases hl with ⟨-, hl⟩ | ⟨h, -⟩ | h | h
        · rw [hl, ih, ← (hgA _).1]
          exact (P_succ x y ⟨k, by omega⟩).symm
        · omega
        · omega
        · omega
    have hlast := hgB ⟨b - 1, by omega⟩ (by simp; omega)
    have hps := P_succ x y ⟨b - 1, by omega⟩
    change P x y (b - 1 + 1) = _ at hps
    have e : b - 1 + 1 = b := by omega
    rw [e] at hps
    rw [hs, ← (hgA _).1, ← hps, P_last] at hlast
    simpa using hlast
  · intro hodd
    let f : Fin b → Q b c := fun i => (i, P x y i.val, blk x i)
    have finj : Function.Injective f := fun i j h => congrArg Prod.fst h
    refine ⟨(Finset.univ : Finset Bool).disjSum (Finset.univ.map ⟨f, finj⟩), ?_, ?_⟩
    · rw [Finset.card_disjSum]; simp; omega
    · have hA : ∀ i, aok x (f i) := by
        intro i
        refine ⟨rfl, fun h0 => ?_⟩
        show P x y i.val = false
        rw [h0, P_zero]
      have hE : ∀ i, eok y (f i) := by
        intro i hl
        show xor (P x y i.val) (par (blk x i) (blk y i)) = true
        rw [← P_succ, hl, P_last]; simpa using hodd
      intro p hp q hq hpq
      rcases p with a | p <;> rcases q with a' | q
      · exact fun h => hpq (congrArg _ h)
      · rw [Finset.inr_mem_disjSum, Finset.mem_map] at hq
        obtain ⟨i, -, rfl⟩ := hq
        cases a
        · exact hA i
        · exact hE i
      · rw [Finset.inr_mem_disjSum, Finset.mem_map] at hp
        obtain ⟨i, -, rfl⟩ := hp
        cases a'
        · exact hA i
        · exact hE i
      · rw [Finset.inr_mem_disjSum, Finset.mem_map] at hp hq
        obtain ⟨i, -, rfl⟩ := hp
        obtain ⟨j, -, rfl⟩ := hq
        have hij : i.val ≠ j.val := fun h => hpq (by rw [Fin.ext h])
        show link y (f i) (f j)
        unfold link
        simp only [f]
        rcases Nat.lt_trichotomy (j.val) (i.val + 1) with h | h | h
        · rcases Nat.lt_trichotomy (i.val) (j.val + 1) with h' | h' | h'
          · omega
          · refine Or.inr (Or.inl ⟨h', ?_⟩)
            rw [h']; exact P_succ x y j
          · omega
        · refine Or.inl ⟨h, ?_⟩
          rw [h]; exact P_succ x y i
        · omega

end core

end E833

open PEqualNP.Outside.L_clb_866.E833 in
theorem E833.main : (
  ∀ b c : ℕ, 1 ≤ b → 1 ≤ c → ∃ e : (Fin (b * c) → Bool) → (Fin (b * c) → Bool) → List Bool,
    (∀ (x y : Fin (b * c) → Bool), (e x y).length = Nat.choose (2 + b * 2 ^ (c + 1)) 2) ∧
    (∀ p : ℕ, (∀ (x x' y : Fin (b * c) → Bool), (e x y).getD p false = (e x' y).getD p false) ∨
      (∀ (x y y' : Fin (b * c) → Bool), (e x y).getD p false = (e x y').getD p false)) ∧
    ∀ (x y : Fin (b * c) → Bool),
      ((∃ S : Finset (Fin (2 + b * 2 ^ (c + 1))), S.card = b + 2 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          (e x y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ↔
        Odd (Finset.univ.filter (fun i : Fin (b * c) => x i = true ∧ y i = true)).card)
  ) := by
  intro b c hb _
  let σ : Fin (2 + b * 2 ^ (c + 1)) ≃ V b c := (Fintype.equivFinOfCardEq (card_V b c)).symm
  refine ⟨enc σ, fun x y => enc_length σ x y, enc_indep σ, fun x y => ?_⟩
  rw [clique_transfer σ x y (b + 2)]
  exact core x y (by omega)

namespace Aux

def r (n : ℕ) : ℕ := n * (n - 1) / 2

theorem r_succ (n : ℕ) : r (n + 1) = r n + n := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold r
    rw [show n.succ + 1 - 1 = n.succ by omega, Nat.succ_sub_one]
    change ((n + 1 + 1) * (n + 1)) / 2 = ((n + 1) * n) / 2 + (n + 1)
    rw [show (n + 1 + 1) * (n + 1) = (n + 1) * n + 2 * (n + 1) by ring]
    omega

theorem r_mono {a b : ℕ} (h : a ≤ b) : r a ≤ r b :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

theorem idx_lt {i j M : ℕ} (hij : i < j) (hjM : j < M) : r j + i < r M := by
  have := r_mono (show j + 1 ≤ M by omega)
  rw [r_succ] at this
  omega

theorem idx_ge {i j M : ℕ} (hjM : M ≤ j) : r M ≤ r j + i := by
  have := r_mono hjM
  omega

def CQ (g : ℕ → Bool) (N k : ℕ) : Prop :=
  ∃ S : Finset ℕ, (∀ i ∈ S, i < N) ∧ S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, i < j → g (r j + i) = true

theorem cq_iff (L : List Bool) (N k : ℕ) :
    (∃ S : Finset (Fin N), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
      L.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ↔
    CQ (fun p => L.getD p false) N k := by
  constructor
  · rintro ⟨S, hS, h⟩
    refine ⟨S.map Fin.valEmbedding, ?_, by simp [hS], ?_⟩
    · intro i hi; simp only [Finset.mem_map, Fin.valEmbedding_apply] at hi
      obtain ⟨a, _, rfl⟩ := hi; exact a.2
    · intro i hi j hj hij
      simp only [Finset.mem_map, Fin.valEmbedding_apply] at hi hj
      obtain ⟨a, ha, rfl⟩ := hi
      obtain ⟨b, hb, rfl⟩ := hj
      exact h a ha b hb hij
  · rintro ⟨S, hlt, hS, h⟩
    classical
    let S' := (Finset.univ : Finset (Fin N)).filter (fun i => i.val ∈ S)
    have hmap : S'.map Fin.valEmbedding = S := by
      ext a
      simp only [S', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
      constructor
      · rintro ⟨b, hb, rfl⟩; exact hb
      · intro ha; exact ⟨⟨a, hlt a ha⟩, ha, rfl⟩
    refine ⟨S', ?_, ?_⟩
    · rw [← hS, ← hmap, Finset.card_map]
    · intro i hi j hj hij
      simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact h i hi j hj hij

theorem cq_congr (g1 g2 : ℕ → Bool) (N k : ℕ)
    (h : ∀ i j, i < j → j < N → g1 (r j + i) = g2 (r j + i)) : CQ g1 N k ↔ CQ g2 N k := by
  constructor
  · rintro ⟨S, hlt, hS, hc⟩
    exact ⟨S, hlt, hS, fun i hi j hj hij => (h i j hij (hlt j hj)) ▸ hc i hi j hj hij⟩
  · rintro ⟨S, hlt, hS, hc⟩
    exact ⟨S, hlt, hS, fun i hi j hj hij => (h i j hij (hlt j hj)).symm ▸ hc i hi j hj hij⟩

theorem pad (g0 : ℕ → Bool) (N0 u n k : ℕ) (hk : 2 ≤ k) (hn : N0 + u ≤ n) :
    CQ (fun p => if p < r N0 then g0 p else decide (p < r (N0 + u))) n (k + u) ↔ CQ g0 N0 k := by
  classical
  constructor
  · rintro ⟨S, hlt, hS, hc⟩
    have hbig : ∀ j ∈ S, j < N0 + u := by
      intro j hj
      by_contra hc'
      push Not at hc'
      have h2 : 1 < S.card := by omega
      obtain ⟨i, hi, hne⟩ := Finset.exists_mem_ne h2 j
      rcases lt_or_gt_of_ne hne with h | h
      · have := hc i hi j hj h
        have h1 := idx_ge (i := i) hc'
        have h0 := r_mono (show N0 ≤ N0 + u by omega)
        simp only [show ¬ (r j + i < r N0) by omega, if_false, decide_eq_true_eq] at this
        omega
      · have := hc j hj i hi h
        have h1 := idx_ge (i := j) (show N0 + u ≤ i by omega)
        have h0 := r_mono (show N0 ≤ N0 + u by omega)
        simp only [show ¬ (r i + j < r N0) by omega, if_false, decide_eq_true_eq] at this
        omega
    let T := S.filter (fun i => i < N0)
    have hsub : S ⊆ T ∪ Finset.Ico N0 (N0 + u) := by
      intro z hz
      simp only [T, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
      have := hbig z hz
      by_cases h : z < N0
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨by omega, this⟩
    have hT : k ≤ T.card := by
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      simp only [Nat.card_Ico] at this
      omega
    obtain ⟨T', hT'T, hT'⟩ := Finset.exists_subset_card_eq hT
    refine ⟨T', fun i hi => (Finset.mem_filter.1 (hT'T hi)).2, hT', ?_⟩
    intro i hi j hj hij
    have hi' := Finset.mem_filter.1 (hT'T hi)
    have hj' := Finset.mem_filter.1 (hT'T hj)
    have := hc i hi'.1 j hj'.1 hij
    have hl := idx_lt hij hj'.2
    simpa only [hl, if_true] using this
  · rintro ⟨S, hlt, hS, hc⟩
    refine ⟨S ∪ Finset.Ico N0 (N0 + u), ?_, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_union.1 hi with h | h
      · have := hlt i h; omega
      · have := Finset.mem_Ico.1 h; omega
    · rw [Finset.card_union_of_disjoint, hS, Nat.card_Ico]
      · omega
      · rw [Finset.disjoint_left]
        intro z hz hz'
        have := hlt z hz
        have := Finset.mem_Ico.1 hz'
        omega
    · intro i hi j hj hij
      by_cases hjN : j < N0
      · have hjS : j ∈ S := by
          rcases Finset.mem_union.1 hj with h | h
          · exact h
          · have := Finset.mem_Ico.1 h; omega
        have hiS : i ∈ S := by
          rcases Finset.mem_union.1 hi with h | h
          · exact h
          · have := Finset.mem_Ico.1 h; omega
        have hl := idx_lt hij hjN
        simp only [hl, if_true]
        exact hc i hiS j hjS hij
      · have hju : j < N0 + u := by
          rcases Finset.mem_union.1 hj with h | h
          · have := hlt j h; omega
          · exact (Finset.mem_Ico.1 h).2
        have h1 := idx_ge (i := i) (show N0 ≤ j by omega)
        have h2 := idx_lt hij hju
        simp only [show ¬ (r j + i < r N0) by omega, if_false, decide_eq_true_eq]
        exact h2

theorem term_bounds (d : Prop) [Decidable d] (w : ℤ) (β : Bool) :
    (if d then min 0 w else 0) ≤ (if d then w * (if β = true then 1 else 0) else 0) ∧
    (if d then w * (if β = true then 1 else 0) else 0) ≤ (if d then min 0 w else 0) + |w| := by
  rcases le_total 0 w with h | h
  · rw [min_eq_left h, abs_of_nonneg h]
    split_ifs <;> cases β <;> simp <;> omega
  · rw [min_eq_right h, abs_of_nonpos h]
    split_ifs <;> cases β <;> simp <;> omega

end Aux

end PEqualNP.Outside.L_clb_866

open PEqualNP.Outside.L_clb_866.Aux in
theorem PEqualNP.Outside.L_clb_866 : (
  ∀ (b c u n s W : ℕ) (w : Fin s → Fin (n.choose 2) → ℤ) (t : Fin s → ℤ) (top : Fin s → ℤ) (t0 : ℤ),
    1 ≤ b → 1 ≤ c → 2 + b * 2 ^ (c + 1) + u ≤ n →
    (∀ l : Fin s, ∑ e : Fin (n.choose 2), |w l e| ≤ (W : ℤ)) →
    (∀ x : Fin (n.choose 2) → Bool,
      ((∃ S : Finset (Fin n), S.card = b + 2 + u ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ↔
        t0 ≤ ∑ l : Fin s, top l *
          (if t l ≤ ∑ e : Fin (n.choose 2), w l e * (if x e = true then 1 else 0) then 1 else 0))) →
    2 ^ (b * c) ≤ (s * (W + 1) + 1) ^ 2
  ) := by
  classical
  intro b c u n s W w t top t0 hb hc hn hW hX
  obtain ⟨e, _hlen, hind, hcl⟩ := PEqualNP.Outside.L_clb_866.E833.main b c hb hc
  let N0 := 2 + b * 2 ^ (c + 1)
  let g : (Fin (b * c) → Bool) → (Fin (b * c) → Bool) → ℕ → Bool := fun x y p =>
    if p < r N0 then (e x y).getD p false else decide (p < r (N0 + u))
  let X : (Fin (b * c) → Bool) → (Fin (b * c) → Bool) → Fin (n.choose 2) → Bool :=
    fun x y p => g x y p.val
  have hrn : n.choose 2 = r n := Nat.choose_two_right n
  have hclique : ∀ x y, (∃ S : Finset (Fin n), S.card = b + 2 + u ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
      (List.ofFn (X x y)).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ↔
      Odd (Finset.univ.filter (fun i : Fin (b * c) => x i = true ∧ y i = true)).card := by
    intro x y
    rw [cq_iff, cq_congr _ (g x y)]
    · rw [← hcl x y, cq_iff]
      exact pad (fun p => (e x y).getD p false) N0 u n (b + 2) (by omega) hn
    · intro i j hij hjn
      have hl : r j + i < (List.ofFn (X x y)).length := by
        rw [List.length_ofFn, hrn]; exact idx_lt hij hjn
      rw [List.getD_eq_getElem _ _ hl, List.getElem_ofFn]
  let dep : ℕ → Prop := fun p => ¬ ∀ x x' y, (e x y).getD p false = (e x' y).getD p false
  let x0 : Fin (b * c) → Bool := fun _ => false
  let A : Fin s → (Fin (b * c) → Bool) → ℤ := fun l x =>
    ∑ p : Fin (n.choose 2), if dep p.val then w l p * (if X x x0 p = true then 1 else 0) else 0
  let Bf : Fin s → (Fin (b * c) → Bool) → ℤ := fun l y =>
    ∑ p : Fin (n.choose 2), if dep p.val then 0 else w l p * (if X x0 y p = true then 1 else 0)
  have hsplit : ∀ l x y, A l x + Bf l y =
      ∑ p : Fin (n.choose 2), w l p * (if X x y p = true then 1 else 0) := by
    intro l x y
    simp only [A, Bf]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hd : dep p.val
    · have hy : ∀ x y y', (e x y).getD p.val false = (e x y').getD p.val false :=
        (hind p.val).resolve_left hd
      have : X x y p = X x x0 p := by
        simp only [X, g]; split_ifs
        · exact hy x y x0
        · rfl
      rw [if_pos hd, if_pos hd, this, add_zero]
    · have hx : ∀ x x' y, (e x y).getD p.val false = (e x' y).getD p.val false := by
        by_contra h'; exact hd h'
      have : X x y p = X x0 y p := by
        simp only [X, g]; split_ifs
        · exact hx x x0 y
        · rfl
      rw [if_neg hd, if_neg hd, this, zero_add]
  have hV : ∀ l : Fin s, (Finset.univ.image (A l)).card ≤ W + 1 := by
    intro l
    let Lo : ℤ := ∑ p : Fin (n.choose 2), if dep p.val then min 0 (w l p) else 0
    have hsub : Finset.univ.image (A l) ⊆ Finset.Icc Lo (Lo + W) := by
      intro v hv
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hv
      rw [Finset.mem_Icc]
      constructor
      · exact Finset.sum_le_sum (fun p _ => (term_bounds _ _ _).1)
      · calc A l x ≤ ∑ p : Fin (n.choose 2), ((if dep p.val then min 0 (w l p) else 0) + |w l p|) :=
              Finset.sum_le_sum (fun p _ => (term_bounds _ _ _).2)
          _ = Lo + ∑ p : Fin (n.choose 2), |w l p| := by rw [Finset.sum_add_distrib]
          _ ≤ Lo + W := by have := hW l; omega
    have := Finset.card_le_card hsub
    rw [Int.card_Icc] at this
    omega
  apply PEqualNP.Outside.L_clb_866.SR.signrank_ip (b * c) s (W + 1) top t0 A Bf t hV
  intro x y
  simp only [hsplit]
  exact ((hX (X x y)).symm.trans (hclique x y)).trans Nat.odd_iff
