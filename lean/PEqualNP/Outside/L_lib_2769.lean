import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_2769

open PEqualNP.CircuitLowerBounds Finset

abbrev V (n : ℕ) := Fin n → ZMod 2 × ZMod 2

def sg (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

lemma sg_add (a b : ZMod 2) : sg (a+b) = sg a * sg b := by revert a b; decide
lemma sg_zero : sg 0 = 1 := rfl
lemma two0 (a : ZMod 2) : a + a = 0 := by revert a; decide
lemma zne (a : ZMod 2) (h : a ≠ 0) : a = 1 := by revert a; decide

def B {n} (x y : V n) : ZMod 2 := ∑ j, ((x j).1 * (y j).2 + (x j).2 * (y j).1)
def Q {n} (x : V n) : ZMod 2 := ∑ j, (x j).1 * (x j).2
def P {n} (p : ℕ) (x : V n) : V n := fun j => if j.val < p then x j else 0
def sw {n} (x : V n) : V n := fun j => (x j).swap

lemma vadd {n} (x : V n) : x + x = 0 := by
  funext j; exact Prod.ext (two0 _) (two0 _)

lemma B_add_left {n} (x y z : V n) : B (x+y) z = B x z + B y z := by
  unfold B; rw [← sum_add_distrib]; refine sum_congr rfl (fun j _ => ?_)
  simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]; ring
lemma B_comm {n} (x y : V n) : B x y = B y x := by
  unfold B; refine sum_congr rfl (fun j _ => ?_); ring
lemma B_add_right {n} (x y z : V n) : B x (y+z) = B x y + B x z := by
  rw [B_comm, B_add_left, B_comm y, B_comm z]
lemma B_self {n} (x : V n) : B x x = 0 := by
  unfold B; refine sum_eq_zero (fun j _ => ?_)
  rw [mul_comm (x j).2]; exact two0 _
lemma B_zero_left {n} (y : V n) : B 0 y = 0 := by simp [B]
lemma B_zero_right {n} (y : V n) : B y 0 = 0 := by simp [B]
lemma B_smul_left {n} (c : ZMod 2) (x y : V n) : B (c • x) y = c * B x y := by
  unfold B; rw [mul_sum]; refine sum_congr rfl (fun j _ => ?_)
  simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
lemma B_smul_right {n} (c : ZMod 2) (x y : V n) : B x (c • y) = c * B x y := by
  rw [B_comm, B_smul_left, B_comm]
lemma B_sum_left {n} {ι} (s : Finset ι) (f : ι → V n) (y : V n) :
    B (∑ i ∈ s, f i) y = ∑ i ∈ s, B (f i) y := by
  classical
  induction s using Finset.induction with
  | empty => simp [B_zero_left]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, B_add_left, ih]
lemma B_sum_right {n} {ι} (s : Finset ι) (f : ι → V n) (y : V n) :
    B y (∑ i ∈ s, f i) = ∑ i ∈ s, B y (f i) := by
  rw [B_comm, B_sum_left]; exact sum_congr rfl (fun _ _ => B_comm _ _)
lemma Q_add {n} (x y : V n) : Q (x+y) = Q x + Q y + B x y := by
  unfold Q B; rw [← sum_add_distrib, ← sum_add_distrib]; refine sum_congr rfl (fun j _ => ?_)
  simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]; ring
lemma Q_zero {n} : Q (0 : V n) = 0 := by simp [Q]
lemma P_add {n} (p) (x y : V n) : P p (x+y) = P p x + P p y := by
  funext j; unfold P; simp only [Pi.add_apply]; split <;> simp
lemma P_P {n} (p) (x : V n) : P p (P p x) = P p x := by
  funext j; unfold P; split <;> simp
lemma P_zero {n} (p) : P p (0 : V n) = 0 := by funext j; simp [P]
lemma B_P {n} (p) (x y : V n) : B (P p x) y = B x (P p y) := by
  unfold B P; refine sum_congr rfl (fun j _ => ?_); split <;> simp
lemma B_PP {n} (p) (x y : V n) : B (P p x) (P p y) = B (P p x) y := by
  rw [B_P p x, P_P, ← B_P]
lemma Q_P_add {n} (p) (x y : V n) : Q (P p (x+y)) = Q (P p x) + Q (P p y) + B (P p x) (P p y) := by
  rw [P_add, Q_add]

lemma rep {n} (φ : V n →ₗ[ZMod 2] ZMod 2) : ∃ c : V n, ∀ x, φ x = B x c := by
  refine ⟨fun j => (φ (Pi.single j (0,1)), φ (Pi.single j (1,0))), fun x => ?_⟩
  conv_lhs => rw [← univ_sum_single x]
  rw [map_sum]; unfold B; refine sum_congr rfl (fun j _ => ?_)
  have : (Pi.single j (x j) : V n) = (x j).1 • (Pi.single j ((1,0) : ZMod 2 × ZMod 2) : V n)
      + (x j).2 • (Pi.single j ((0,1) : ZMod 2 × ZMod 2) : V n) := by
    rw [← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add]
    congr 1; ext <;> simp
  rw [this, map_add, map_smul, map_smul]; simp

lemma nondeg {n} (y : V n) (h : ∀ x, B x y = 0) : y = 0 := by
  have key : ∀ (j : Fin n) (a : ZMod 2 × ZMod 2), a.1 * (y j).2 + a.2 * (y j).1 = 0 := by
    intro j a
    have := h (Pi.single j a)
    unfold B at this
    rw [sum_eq_single j] at this
    · simpa using this
    · intro i _ hi; simp [hi]
    · simp
  funext j
  have h1 := key j (1,0)
  have h2 := key j (0,1)
  simp at h1 h2
  exact Prod.ext h2 h1

lemma cardV (n : ℕ) : Fintype.card (V n) = 4^n := by
  simp [V]

lemma sum_shift {n} (f : V n → ℤ) (a : V n) : ∑ x, f (x + a) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.addRight a) f

lemma char_sum {n} (y : V n → ZMod 2) (hy : ∀ a b, y (a+b) = y a + y b) (x0 : V n) (h : y x0 ≠ 0) :
    ∑ x, sg (y x) = 0 := by
  have h1 := sum_shift (fun x => sg (y x)) x0
  have h2 : ∀ x, sg (y (x + x0)) = - sg (y x) := by
    intro x; rw [hy, sg_add, zne _ h]; simp [sg]
  simp only [h2, sum_neg_distrib] at h1
  omega

lemma quad_bound {n} (f : V n → ZMod 2) (β : V n → V n → ZMod 2)
    (hf : ∀ x y, f (x+y) = f x + f y + β x y)
    (hβ : ∀ a b y, β (a+b) y = β a y + β b y)
    (R : Finset (V n)) (hR : ∀ y, (∀ x, β x y = 0) → y ∈ R) :
    (∑ x, sg (f x))^2 ≤ 4^n * (R.card : ℤ) := by
  classical
  have h1 : (∑ x, sg (f x))^2 = ∑ y, sg (f y) * ∑ x, sg (β x y) := by
    rw [sq, sum_mul_sum]
    have : ∀ x, ∑ z, sg (f x) * sg (f z) = ∑ y, sg (f y) * sg (β x y) := by
      intro x
      rw [← sum_shift (fun z => sg (f x) * sg (f z)) x]
      refine sum_congr rfl (fun y _ => ?_)
      rw [← sg_add, ← sg_add, add_comm y x, hf]
      congr 1
      linear_combination two0 (f x)
    simp only [this]
    rw [sum_comm]
    exact sum_congr rfl (fun y _ => (mul_sum _ _ _).symm)
  have h2 : ∀ y, sg (f y) * ∑ x, sg (β x y) ≤ if y ∈ R then (4:ℤ)^n else 0 := by
    intro y
    by_cases h : ∀ x, β x y = 0
    · rw [if_pos (hR y h)]
      simp only [h, sg_zero, sum_const, card_univ, cardV]
      unfold sg; split <;> simp
    · push Not at h
      obtain ⟨x0, hx0⟩ := h
      rw [char_sum (fun x => β x y) (fun a b => hβ a b y) x0 hx0, mul_zero]
      split <;> positivity
  rw [h1]
  refine (sum_le_sum (fun y _ => h2 y)).trans (le_of_eq ?_)
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_comm]

lemma four_count {n} (f g : V n → ZMod 2) :
    4 * ((univ.filter (fun x => f x = 0 ∧ g x = 0)).card : ℤ)
      = 4^n + ∑ x, sg (f x) + ∑ x, sg (g x) + ∑ x, sg (f x + g x) := by
  have h : ∀ x, (if f x = 0 ∧ g x = 0 then (4:ℤ) else 0)
      = 1 + sg (f x) + sg (g x) + sg (f x + g x) := by
    intro x
    generalize f x = a; generalize g x = b; revert a b; decide
  have := sum_congr (s₁ := (univ : Finset (V n))) rfl (fun x _ => h x)
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul] at this
  rw [mul_comm, this]
  simp only [sum_add_distrib, sum_const, card_univ, cardV]
  simp

lemma le_of_sq {a b : ℤ} (h : a^2 ≤ b^2) (hb : 0 ≤ b) : a ≤ b :=
  (le_abs_self a).trans (abs_le_of_sq_le_sq h hb)

def ext0 {n : ℕ} (p : ℕ) (z : V p) : V n := fun j => if h : j.val < p then z ⟨j.val, h⟩ else 0

lemma P_ext0 {n p} (z : V p) : P p (ext0 p z : V n) = ext0 p z := by
  funext j; unfold P ext0; by_cases h : j.val < p <;> simp [h]

lemma ext0_inj {p q} : Function.Injective (ext0 p : V p → V (p+q)) := by
  intro a b h
  funext j
  have := congrFun h (Fin.castAdd q j)
  simpa [ext0] using this

lemma card_low_le {p q} (S : Finset (V (p+q))) (f : V (p+q) → V (p+q))
    (hf : ∀ a ∈ S, ∀ b ∈ S, P p (f a) = P p (f b) → a = b) : S.card ≤ 4^p := by
  have : S.card ≤ (univ : Finset (V p)).card := by
    refine card_le_card_of_injOn (fun a j => f a (Fin.castAdd q j)) (by simp) ?_
    intro a ha b hb h
    refine hf a ha b hb ?_
    funext j
    unfold P
    split
    · rename_i hj
      exact congrFun h ⟨j.val, hj⟩
    · rfl
  simpa [cardV] using this

lemma card_ker_le {p q} (T : V (p+q) → V (p+q)) (hT : ∀ a b, T (a+b) = T a + T b)
    (hs : ∀ z, ∃ x, P p (T x) = P p z) (S : Finset (V (p+q)))
    (hS : ∀ y ∈ S, P p (T y) = 0) : S.card ≤ 4^q := by
  choose s hs using hs
  have h : (S ×ˢ (univ : Finset (V p))).card ≤ (univ : Finset (V (p+q))).card := by
    refine card_le_card_of_injOn (fun a => a.1 + s (ext0 p a.2)) (by simp) ?_
    rintro ⟨y, z⟩ h1 ⟨y', z'⟩ h2 h
    simp only [coe_product, Set.mem_prod, mem_coe] at h1 h2 h
    have h3 := congrArg (fun v => P p (T v)) h
    simp only [hT, P_add, hS y h1.1, hS y' h2.1, zero_add, hs, P_ext0] at h3
    have := ext0_inj h3
    subst this
    rw [add_right_cancel h]
  rw [card_product, card_univ, card_univ, cardV, cardV, pow_add, mul_comm (4^p)] at h
  exact Nat.le_of_mul_le_mul_right h (by positivity)

lemma sym_sum {ι} (s : Finset ι) (f : ι → ι → ZMod 2) (hf : ∀ u v, f u v = f v u) :
    ∑ u ∈ s, ∑ v ∈ s, f u v = ∑ u ∈ s, f u u := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [sum_insert ha, sum_add_distrib, ih]
    have : ∑ x ∈ s, f x a = ∑ x ∈ s, f a x := sum_congr rfl (fun _ _ => hf _ _)
    rw [this]
    linear_combination two0 (∑ x ∈ s, f a x)

def Z (m : ℕ) : ℕ := (4^m+2^m)/2

lemma Z_two (m : ℕ) (h : 0 < m) : 2 * Z m = 4^m+2^m := by
  unfold Z
  have h1 : 2 ∣ 4^m := dvd_pow (by norm_num) (by omega)
  have h2 : 2 ∣ 2^m := dvd_pow_self 2 (by omega)
  omega

lemma Z_prod (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    4 * ((Z p * Z q : ℕ) : ℤ) = (((2:ℤ)^p)^2 + 2^p) * (((2:ℤ)^q)^2 + 2^q) := by
  have e : ∀ m, 0 < m → 2 * (Z m : ℤ) = ((2:ℤ)^m)^2 + 2^m := by
    intro m hm
    have := congrArg (fun t : ℕ => (t:ℤ)) (Z_two m hm)
    push_cast at this
    rw [this, ← pow_mul, mul_comm m, pow_mul]; norm_num
  rw [← e p hp, ← e q hq]; push_cast; ring

lemma pow4 (m : ℕ) : (4:ℤ)^m = ((2:ℤ)^m)^2 := by
  rw [← pow_mul, mul_comm m, pow_mul]; norm_num

lemma alg {p q : ℕ} (hq : 0 < q) (hqp : q ≤ p) {ι} [Fintype ι] (i0 : ι)
    (a b : ι → V (p+q)) (ha : Function.Injective a) (hb : Function.Injective b)
    (H : ι → ι → ZMod 2)
    (hH : ∀ u v, H u v = Q (a u) + Q (P p (b v)) + B (a u) (b v))
    (hsym : ∀ u v, H u v = H v u) (hdiag : ∀ u, H u u = H i0 u) :
    Fintype.card ι ≤ Z p * Z q := by
  classical
  have hp : 0 < p := by omega
  set α : ι → V (p+q) := fun u => a u + a i0 with hα
  set β : ι → V (p+q) := fun u => b u + b i0 with hβ
  have αinj : Function.Injective α := fun u v h => ha (add_right_cancel h)
  have βinj : Function.Injective β := fun u v h => hb (add_right_cancel h)
  have four : ∀ u v, B (α u) (β v) = H u v + H u i0 + H i0 v + H i0 i0 := by
    intro u v
    simp only [hH, hα, hβ, B_add_left, B_add_right]
    linear_combination (-1 : ZMod 2) * two0 (Q (a u)) - two0 (Q (a i0))
      - two0 (Q (P p (b v))) - two0 (Q (P p (b i0)))
  have iso : ∀ u v, B (α u) (β v) = B (α v) (β u) := by
    intro u v
    rw [four, four, hsym u v, hsym u i0, hsym i0 v]; ring
  set D : ι → ZMod 2 := fun u => B (α u) (β u) with hD
  have D1 : ∀ u, D u = Q (α u) + B (α u) (a i0 + b i0) := by
    intro u
    have : D u = H u i0 + H i0 i0 := by
      simp only [hD]
      rw [four, hdiag u, hsym u i0]
      linear_combination two0 (H i0 u)
    rw [this, hH, hH]
    simp only [hα, Q_add, B_add_left, B_add_right, B_self]
    linear_combination two0 (Q (P p (b i0))) - two0 (B (a u) (a i0))
  have D2 : ∀ u, D u = Q (P p (β u)) + B (β u) (P p (b i0) + a i0) := by
    intro u
    have : D u = H i0 u + H i0 i0 := by
      simp only [hD]
      rw [four, hdiag u, hsym u i0]
      linear_combination two0 (H i0 u)
    rw [this, hH, hH]
    simp only [hβ, Q_P_add, B_add_left, B_add_right]
    have h0 : B (b i0) (P p (b i0)) = 0 := by rw [B_comm, ← B_PP, B_self]
    rw [B_PP p (b u), B_P p (b u) (b i0), B_comm (b u) (a i0), B_comm (b i0) (a i0)]
    linear_combination two0 (Q (a i0)) - two0 (B (b u) (P p (b i0))) - h0
  set La := Fintype.linearCombination (ZMod 2) α with hLa
  set Lb := Fintype.linearCombination (ZMod 2) β with hLb
  set LD := Fintype.linearCombination (ZMod 2) D with hLD
  have expand : ∀ c d : ι → ZMod 2, B (La c) (Lb d)
      = ∑ u, ∑ v, c u * d v * B (α u) (β v) := by
    intro c d
    simp only [hLa, hLb, Fintype.linearCombination_apply, B_sum_left]
    refine sum_congr rfl (fun u _ => ?_)
    rw [B_sum_right]
    refine sum_congr rfl (fun v _ => ?_)
    rw [B_smul_left, B_smul_right]; ring
  have adj : ∀ c d, B (La c) (Lb d) = B (La d) (Lb c) := by
    intro c d
    rw [expand, expand, sum_comm]
    refine sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => ?_))
    rw [iso]; ring
  have diag : ∀ c, B (La c) (Lb c) = LD c := by
    intro c
    rw [expand, sym_sum _ _ (fun u v => by rw [iso]; ring), hLD,
      Fintype.linearCombination_apply]
    refine sum_congr rfl (fun u _ => ?_)
    have : ∀ t : ZMod 2, t * t = t := by decide
    rw [this]; rfl
  have lift : ∀ {M : Type} [AddCommGroup M] [Module (ZMod 2) M]
      (f : (ι → ZMod 2) →ₗ[ZMod 2] V (p+q)) (g : (ι → ZMod 2) →ₗ[ZMod 2] M),
      LinearMap.ker f ≤ LinearMap.ker g → ∃ T : V (p+q) →ₗ[ZMod 2] M, ∀ c, T (f c) = g c := by
    intro M _ _ f g h
    obtain ⟨T, hT⟩ := LinearMap.exists_extend
      (((LinearMap.ker f).liftQ g h).comp f.quotKerEquivRange.symm.toLinearMap)
    refine ⟨T, fun c => ?_⟩
    have := LinearMap.congr_fun hT ⟨f c, LinearMap.mem_range_self f c⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe] at this
    rw [this, LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have single : ∀ {M : Type} [AddCommGroup M] [Module (ZMod 2) M] (f : ι → M) (u : ι),
      Fintype.linearCombination (ZMod 2) f (Pi.single u 1) = f u := by
    intro M _ _ f u
    rw [Fintype.linearCombination_apply_single, one_smul]
  obtain ⟨c1, hc1⟩ : ∃ c1, ∀ u, D u = B (α u) c1 := by
    obtain ⟨φ, hφ⟩ := lift La LD (fun c hc => by
      rw [LinearMap.mem_ker] at hc ⊢
      rw [← diag, hc, B_zero_left])
    obtain ⟨c, hc⟩ := rep φ
    refine ⟨c, fun u => ?_⟩
    rw [← hc, ← single α u, ← hLa, hφ, hLD, single]
  obtain ⟨c2, hc2⟩ : ∃ c2, ∀ u, D u = B (β u) c2 := by
    obtain ⟨φ, hφ⟩ := lift Lb LD (fun c hc => by
      rw [LinearMap.mem_ker] at hc ⊢
      rw [← diag, hc, B_zero_right])
    obtain ⟨c, hc⟩ := rep φ
    refine ⟨c, fun u => ?_⟩
    rw [← hc, ← single β u, ← hLb, hφ, hLD, single]
  have E1 : ∀ u, Q (α u) + B (α u) (a i0 + b i0 + c1) = 0 := by
    intro u
    rw [B_add_right, ← add_assoc, ← D1, ← hc1]; exact two0 _
  have E2 : ∀ u, Q (P p (β u)) + B (β u) (P p (b i0) + a i0 + c2) = 0 := by
    intro u
    rw [B_add_right, ← add_assoc, ← D2, ← hc2]; exact two0 _
  have goalZ : 4 * (Fintype.card ι : ℤ) ≤ (((2:ℤ)^p)^2 + 2^p) * (((2:ℤ)^q)^2 + 2^q) →
      Fintype.card ι ≤ Z p * Z q := by
    intro h
    rw [← Z_prod p q hp hq] at h
    omega
  apply goalZ
  have count : ∀ (γ : ι → V (p+q)), Function.Injective γ → ∀ f g : V (p+q) → ZMod 2,
      (∀ u, f (γ u) = 0) → (∀ u, g (γ u) = 0) →
      4 * (Fintype.card ι : ℤ) ≤ 4^(p+q) + ∑ x, sg (f x) + ∑ x, sg (g x)
        + ∑ x, sg (f x + g x) := by
    intro γ hγ f g hf hg
    rw [← four_count]
    have : (univ : Finset ι).card ≤ (univ.filter (fun x => f x = 0 ∧ g x = 0)).card :=
      card_le_card_of_injOn γ (fun u _ => by simp [hf, hg]) hγ.injOn
    rw [card_univ] at this
    omega
  have hx : (0:ℤ) < 2^p := by positivity
  have hy : (0:ℤ) < 2^q := by positivity
  have hyx : (2:ℤ)^q ≤ 2^p := pow_le_pow_right₀ (by norm_num) hqp
  have hN : (4:ℤ)^(p+q) = ((2:ℤ)^p)^2 * ((2:ℤ)^q)^2 := by rw [pow_add, pow4, pow4]
  have Qbound : ∀ e : V (p+q), ∑ x, sg (Q x + B x e) ≤ 2^p * 2^q := by
    intro e
    have h := quad_bound (fun x => Q x + B x e) B
      (fun x y => by simp only [Q_add, B_add_left]; ring) B_add_left {0}
      (fun y h => by rw [mem_singleton]; exact nondeg y h)
    refine le_of_sq (h.trans (le_of_eq ?_)) (by positivity)
    rw [hN]; simp; ring
  have Pbound : ∀ (T : V (p+q) → V (p+q)), (∀ a b, T (a+b) = T a + T b) →
      (∀ z, ∃ x, P p (T x) = P p z) → ∀ f : V (p+q) → ZMod 2,
      (∀ x y, f (x+y) = f x + f y + B (P p (T x)) (P p (T y))) →
      ∑ x, sg (f x) ≤ 2^p * ((2:ℤ)^q)^2 := by
    intro T hT hs f hf
    have h := quad_bound f (fun x y => B (P p (T x)) (P p (T y))) hf
      (fun a b y => by rw [hT, P_add, B_add_left])
      (univ.filter (fun y => P p (T y) = 0)) (fun y h => by
        rw [mem_filter]
        refine ⟨mem_univ _, nondeg _ (fun z => ?_)⟩
        obtain ⟨x, hx⟩ := hs z
        have := h x
        rwa [hx, B_P, P_P] at this)
    have hk := card_ker_le T hT hs (univ.filter (fun y => P p (T y) = 0)) (by simp)
    have hk' : ((univ.filter (fun y => P p (T y) = 0)).card : ℤ) ≤ ((2:ℤ)^q)^2 := by
      rw [← pow4]; exact_mod_cast hk
    refine le_of_sq (h.trans ?_) (by positivity)
    rw [hN]
    refine (mul_le_mul_of_nonneg_left hk' (by positivity)).trans (le_of_eq ?_)
    ring
  by_cases c1case : ∃ k : V (p+q), k ≠ 0 ∧ ∀ u, B (α u) k = 0
  · obtain ⟨k, hk, hk0⟩ := c1case
    have h := count α αinj (fun x => Q x + B x (a i0 + b i0 + c1)) (fun x => B x k) E1 hk0
    have hz : ∑ x, sg (B x k) = 0 := by
      have : ∃ x0, B x0 k ≠ 0 := by
        by_contra h
        push Not at h
        exact hk (nondeg k h)
      obtain ⟨x0, hx0⟩ := this
      exact char_sum (fun x => B x k) (fun a b => B_add_left a b k) x0 hx0
    have h3 : ∑ x, sg (Q x + B x (a i0 + b i0 + c1) + B x k) ≤ 2^p * 2^q := by
      have := Qbound (a i0 + b i0 + c1 + k)
      simpa only [B_add_right _ (a i0 + b i0 + c1) k, ← add_assoc] using this
    have h1 := Qbound (a i0 + b i0 + c1)
    rw [hz, hN] at h
    have : (2:ℤ)^p * 2^q ≤ ((2:ℤ)^p)^2 * 2^q + 2^p * ((2:ℤ)^q)^2 := by
      have : (1:ℤ) ≤ 2^p := one_le_pow₀ (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_right this (mul_pos hx hy).le,
        mul_pos hx (pow_pos hy 2)]
    nlinarith
  by_cases c2case : ∃ k : V (p+q), k ≠ 0 ∧ P p k = k ∧ ∀ u, B (β u) k = 0
  · obtain ⟨k, hk, hPk, hk0⟩ := c2case
    have h := count β βinj (fun x => Q (P p x) + B x (P p (b i0) + a i0 + c2))
      (fun x => B x k) E2 hk0
    have hz : ∑ x, sg (B x k) = 0 := by
      have : ∃ x0, B x0 k ≠ 0 := by
        by_contra h
        push Not at h
        exact hk (nondeg k h)
      obtain ⟨x0, hx0⟩ := this
      exact char_sum (fun x => B x k) (fun a b => B_add_left a b k) x0 hx0
    have h1 := Pbound id (fun _ _ => rfl) (fun z => ⟨z, rfl⟩)
      (fun x => Q (P p x) + B x (P p (b i0) + a i0 + c2))
      (fun x y => by simp only [Q_P_add, B_add_left, id]; ring)
    have h3 := Pbound id (fun _ _ => rfl) (fun z => ⟨z, rfl⟩)
      (fun x => Q (P p x) + B x (P p (b i0) + a i0 + c2) + B x k)
      (fun x y => by simp only [Q_P_add, B_add_left, id]; ring)
    rw [hz, hN] at h
    have : (2:ℤ)^p * ((2:ℤ)^q)^2 ≤ ((2:ℤ)^p)^2 * 2^q := by
      have := mul_le_mul_of_nonneg_left hyx (mul_pos hx hy).le
      nlinarith
    nlinarith [mul_pos hx hy]
  · have surj : Function.Surjective La := by
      rw [← LinearMap.range_eq_top]
      by_contra h
      obtain ⟨x, hx⟩ : ∃ x, x ∉ LinearMap.range La := by
        by_contra h'
        push Not at h'
        exact h (eq_top_iff.2 (fun x _ => h' x))
      obtain ⟨φ, hφ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
      obtain ⟨k, hk⟩ := rep φ
      refine c1case ⟨k, ?_, fun u => ?_⟩
      · rintro rfl
        exact hφ (by rw [hk, B_zero_right])
      · have : φ (α u) ∈ Submodule.map φ (LinearMap.range La) :=
          Submodule.mem_map_of_mem ⟨Pi.single u 1, single α u⟩
        rw [hmap, Submodule.mem_bot, hk] at this
        exact this
    have kerle : LinearMap.ker La ≤ LinearMap.ker Lb := by
      intro c hc
      rw [LinearMap.mem_ker] at hc ⊢
      by_contra h
      refine c1case ⟨Lb c, h, fun u => ?_⟩
      rw [← single α u, ← hLa, adj, hc, B_zero_left]
    obtain ⟨T, hT⟩ := lift La Lb kerle
    have Tα : ∀ u, T (α u) = β u := by
      intro u
      rw [← single α u, ← hLa, hT, hLb, single]
    have sa : ∀ x y, B (T x) y = B x (T y) := by
      intro x y
      obtain ⟨c, rfl⟩ := surj x
      obtain ⟨d, rfl⟩ := surj y
      rw [hT, hT, B_comm, adj]
    have hs : ∀ z, ∃ x, P p (T x) = P p z := by
      intro z
      by_contra h
      have hz : P p z ∉ LinearMap.range
          (({ toFun := P p, map_add' := P_add p, map_smul' := fun c x => by
                funext j; simp only [P, Pi.smul_apply, RingHom.id_apply]; split <;> simp } :
              V (p+q) →ₗ[ZMod 2] V (p+q)).comp T) := by
        rintro ⟨x, hx⟩
        exact h ⟨x, hx⟩
      obtain ⟨φ, hφ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hz inferInstance
      obtain ⟨k, hk⟩ := rep φ
      refine c2case ⟨P p k, ?_, P_P p k, fun u => ?_⟩
      · intro h0
        apply hφ
        rw [hk, B_P, h0, B_zero_right]
      · have : φ (P p (T (α u))) ∈ Submodule.map φ (LinearMap.range
            (({ toFun := P p, map_add' := P_add p, map_smul' := fun c x => by
                  funext j; simp only [P, Pi.smul_apply, RingHom.id_apply]; split <;> simp } :
                V (p+q) →ₗ[ZMod 2] V (p+q)).comp T)) :=
          Submodule.mem_map_of_mem ⟨α u, rfl⟩
        rw [hmap, Submodule.mem_bot, hk, B_P, Tα] at this
        exact this
    set f1 : V (p+q) → ZMod 2 := fun x => Q x + B x (a i0 + b i0 + c1) with hf1
    set f2 : V (p+q) → ZMod 2 := fun x => Q (P p (T x)) + B (T x) (P p (b i0) + a i0 + c2) with hf2
    have h := count α αinj f1 f2 E1 (fun u => by simp only [hf2, Tα]; exact E2 u)
    have f2add : ∀ x y, f2 (x+y) = f2 x + f2 y + B (P p (T x)) (P p (T y)) := by
      intro x y
      simp only [hf2, map_add, Q_P_add, B_add_left]; ring
    have h1 : ∑ x, sg (f1 x) ≤ 2^p * 2^q := Qbound _
    have h2 := Pbound T (map_add T) hs f2 f2add
    have h3 : ∑ x, sg (f1 x + f2 x) ≤ 2^q * ((2:ℤ)^p)^2 := by
      have hb := quad_bound (fun x => f1 x + f2 x)
        (fun x y => B x y + B (P p (T x)) (P p (T y)))
        (fun x y => by
          simp only [f2add]
          simp only [hf1, Q_add, B_add_left]; ring)
        (fun a b y => by simp only [map_add, P_add, B_add_left]; ring)
        (univ.filter (fun y => y = T (P p (T y)))) (fun y hy => by
          rw [mem_filter]
          refine ⟨mem_univ _, ?_⟩
          have : y + T (P p (T y)) = 0 := by
            apply nondeg
            intro x
            have e : B (T x) (P p (T y)) = B (P p (T x)) (P p (T y)) := by
              rw [B_P p (T x), P_P]
            rw [B_add_right, ← sa x, e]
            exact hy x
          have h4 := congrArg (fun v => v + T (P p (T y))) this
          simpa only [add_assoc, vadd, add_zero, zero_add] using h4)
      have hk := card_low_le (univ.filter (fun y => y = T (P p (T y)))) (fun y => T y)
        (fun a ha b hb h => by
          rw [mem_filter] at ha hb
          rw [ha.2, hb.2, h])
      have hk' : ((univ.filter (fun y => y = T (P p (T y)))).card : ℤ) ≤ ((2:ℤ)^p)^2 := by
        rw [← pow4]; exact_mod_cast hk
      refine le_of_sq (hb.trans ?_) (by positivity)
      rw [hN]
      refine (mul_le_mul_of_nonneg_left hk' (by positivity)).trans (le_of_eq ?_)
      ring
    rw [hN] at h
    nlinarith

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl step x := rfl

lemma fold_prefix (gs : List Gate) (w : List Bool) :
    ∃ t, gs.foldl step w = w ++ t ∧ t.length = gs.length := by
  induction gs generalizing w with
  | nil => exact ⟨[], by simp⟩
  | cons g gs ih =>
    obtain ⟨t, ht, hl⟩ := ih (step w g)
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    rw [List.foldl_cons, ht]
    simp [step]

lemma fold_getD (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (gs.foldl step w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := fold_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

lemma gate_val (C : Circuit) (x : List Bool) (l : ℕ) (hl : l < C.gates.length)
    (hin : ∀ i ∈ (C.gates[l]).inputs, i < x.length + l) :
    (C.wires x).getD (x.length + l) false
      = (C.gates[l]).op.eval ((C.gates[l]).inputs.map fun i => (C.wires x).getD i false) := by
  have hsplit : C.gates = C.gates.take l ++ C.gates[l] :: C.gates.drop (l+1) := by
    rw [← List.drop_eq_getElem_cons hl, List.take_append_drop]
  obtain ⟨t, ht, htl⟩ := fold_prefix (C.gates.take l) x
  set w := (C.gates.take l).foldl step x with hw
  have hlen : w.length = x.length + l := by
    rw [ht, List.length_append, htl, List.length_take]; omega
  have hW : C.wires x = (C.gates.drop (l+1)).foldl step (step w C.gates[l]) := by
    rw [wires_eq]
    conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_cons, ← hw]
  have hmap : (C.gates[l]).inputs.map (fun i => (C.wires x).getD i false)
      = (C.gates[l]).inputs.map (fun i => w.getD i false) := by
    refine List.map_congr_left (fun i hi => ?_)
    have : i < w.length := by rw [hlen]; exact hin i hi
    rw [hW, fold_getD _ _ _ (by simp [step]; omega)]
    unfold step
    rw [List.getD_append _ _ _ _ this]
  rw [hmap, hW, fold_getD _ _ _ (by simp [step, hlen])]
  unfold step
  rw [List.getD_append_right _ _ _ _ (by omega), hlen]
  simp

def inp (m : ℕ) (X : Finset ℕ) : List Bool := List.ofFn (fun s : Fin m => decide (s.val ∈ X))

def val (C : Circuit) (m : ℕ) (X : Finset ℕ) (w : ℕ) : Bool := (C.wires (inp m X)).getD w false

def par (C : Circuit) (m : ℕ) (a b : ℕ) : Prop :=
  ∃ l, ∃ h : l < C.gates.length, b = m + l ∧ a ∈ (C.gates[l]).inputs

abbrev Reach (C : Circuit) (m : ℕ) := Relation.ReflTransGen (par C m)

lemma val_src (C : Circuit) (m : ℕ) (X : Finset ℕ) (w : ℕ) (h : w < m) :
    val C m X w = decide (w ∈ X) := by
  unfold val
  rw [wires_eq, fold_getD _ _ _ (by simpa [inp] using h)]
  simp [inp, h]

lemma val_gate (C : Circuit) (m : ℕ) (hrb : PEqualNP.MetaComplexity.NestedCover.ReadsBack m C)
    (X : Finset ℕ) (l : ℕ) (hl : l < C.gates.length) :
    val C m X (m + l) = (C.gates[l]).op.eval ((C.gates[l]).inputs.map (val C m X)) := by
  have hlen : (inp m X).length = m := by simp [inp]
  have := gate_val C (inp m X) l hl (fun i hi => by
    rw [hlen]
    refine hrb l hl i ?_
    simpa [PEqualNP.MetaComplexity.NestedCover.gateAt, hl] using hi)
  rw [hlen] at this
  exact this

lemma par_lt (C : Circuit) (m : ℕ) (hrb : PEqualNP.MetaComplexity.NestedCover.ReadsBack m C)
    {a b : ℕ} (h : par C m a b) : a < b := by
  obtain ⟨l, hl, rfl, ha⟩ := h
  refine hrb l hl a ?_
  simpa [PEqualNP.MetaComplexity.NestedCover.gateAt, hl] using ha

lemma reach_le (C : Circuit) (m : ℕ) (hrb : PEqualNP.MetaComplexity.NestedCover.ReadsBack m C)
    {a b : ℕ} (h : Reach C m a b) : a ≤ b := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans (par_lt C m hrb h).le

structure Forest (C : Circuit) (m : ℕ) : Prop where
  rb : PEqualNP.MetaComplexity.NestedCover.ReadsBack m C
  two : ∀ l, ∀ h : l < C.gates.length, ∃ a b, (C.gates[l]).inputs = [a, b] ∧ a ≠ b ∧
    ((C.gates[l]).op = GateOp.and ∨ (C.gates[l]).op = GateOp.or)
  uniq : ∀ a b c, par C m a b → par C m a c → b = c

lemma forest_gate {C m} (F : Forest C m) (l : ℕ) (hl : l < C.gates.length) :
    ∃ a b, a ≠ b ∧ par C m a (m+l) ∧ par C m b (m+l) ∧
      ((∀ X, val C m X (m+l) = (val C m X a && val C m X b)) ∨
       (∀ X, val C m X (m+l) = (val C m X a || val C m X b))) := by
  obtain ⟨a, b, hab, hne, hop⟩ := F.two l hl
  refine ⟨a, b, hne, ⟨l, hl, rfl, by simp [hab]⟩, ⟨l, hl, rfl, by simp [hab]⟩, ?_⟩
  rcases hop with h | h
  · left; intro X
    rw [val_gate C m F.rb X l hl, hab, h]; simp [GateOp.eval]
  · right; intro X
    rw [val_gate C m F.rb X l hl, hab, h]; simp [GateOp.eval]

lemma val_local {C m} (F : Forest C m) (X Y : Finset ℕ) (w : ℕ) (hw : w < m + C.gates.length)
    (h : ∀ v, v < m → Reach C m v w → (v ∈ X ↔ v ∈ Y)) : val C m X w = val C m Y w := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    by_cases hm : w < m
    · rw [val_src C m X w hm, val_src C m Y w hm]
      simp only [h w hm .refl]
    · obtain ⟨l, rfl⟩ : ∃ l, w = m + l := ⟨w - m, by omega⟩
      obtain ⟨a, b, _, pa, pb, hv⟩ := forest_gate F l (by omega)
      have key : ∀ c, par C m c (m+l) → val C m X c = val C m Y c := by
        intro c pc
        have := par_lt C m F.rb pc
        exact ih c this (by omega) (fun v hv r => h v hv (r.tail pc))
      rcases hv with hv | hv <;> rw [hv X, hv Y, key a pa, key b pb]

lemma val_empty {C m} (F : Forest C m) (w : ℕ) (hw : w < m + C.gates.length) :
    val C m ∅ w = false := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    by_cases hm : w < m
    · rw [val_src C m _ w hm]; simp
    · obtain ⟨l, rfl⟩ : ∃ l, w = m + l := ⟨w - m, by omega⟩
      obtain ⟨a, b, _, pa, pb, hv⟩ := forest_gate F l (by omega)
      have key : ∀ c, par C m c (m+l) → val C m ∅ c = false := by
        intro c pc
        have := par_lt C m F.rb pc
        exact ih c this (by omega)
      rcases hv with hv | hv <;> rw [hv, key a pa, key b pb] <;> rfl

lemma val_mono {C m} (F : Forest C m) (X Y : Finset ℕ) (hXY : X ⊆ Y) (w : ℕ)
    (hw : w < m + C.gates.length) (h : val C m X w = true) : val C m Y w = true := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    by_cases hm : w < m
    · rw [val_src C m _ w hm] at h ⊢
      rw [decide_eq_true_eq] at h ⊢
      exact hXY h
    · obtain ⟨l, rfl⟩ : ∃ l, w = m + l := ⟨w - m, by omega⟩
      obtain ⟨a, b, _, pa, pb, hv⟩ := forest_gate F l (by omega)
      have key : ∀ c, par C m c (m+l) → val C m X c = true → val C m Y c = true := by
        intro c pc
        have := par_lt C m F.rb pc
        exact ih c this (by omega)
      rcases hv with hv | hv
      · rw [hv, Bool.and_eq_true] at h ⊢
        exact ⟨key a pa h.1, key b pb h.2⟩
      · rw [hv, Bool.or_eq_true] at h ⊢
        exact h.imp (key a pa) (key b pb)

lemma drop_one {C m} (F : Forest C m) (s t w : ℕ) (hw : w < m + C.gates.length)
    (h : ¬ Reach C m t w) : val C m {s, t} w = val C m {s} w := by
  refine val_local F _ _ w hw (fun v _ r => ?_)
  have : v ≠ t := fun e => h (e ▸ r)
  simp [this]

lemma drop_all {C m} (F : Forest C m) (s w : ℕ) (hw : w < m + C.gates.length)
    (h : ¬ Reach C m s w) : val C m {s} w = false := by
  rw [← val_empty F w hw]
  refine val_local F _ _ w hw (fun v _ r => ?_)
  have : v ≠ s := fun e => h (e ▸ r)
  simp [this]

lemma disj {C m} (F : Forest C m) (a b w v : ℕ) (hab : a ≠ b) (pa : par C m a w)
    (pb : par C m b w) (ra : Reach C m v a) (rb : Reach C m v b) : False := by
  have key : ∀ a b, a ≠ b → par C m a w → par C m b w → Reach C m a b → False := by
    intro a b hab pa pb r
    rcases r.cases_head with h | ⟨c, hac, hcb⟩
    · exact hab h
    · have := F.uniq _ _ _ hac pa
      subst this
      have h1 := reach_le C m F.rb hcb
      have h2 := par_lt C m F.rb pb
      omega
  rcases Relation.ReflTransGen.total_of_right_unique
      (fun a b c h1 h2 => F.uniq a b c h1 h2) ra rb with r | r
  · exact key a b hab pa pb r
  · exact key b a hab.symm pb pa r

lemma pair_swap (s t : ℕ) : ({s, t} : Finset ℕ) = {t, s} := pair_comm s t

lemma tree {C m} (F : Forest C m) (u u' j : ℕ) (w : ℕ) (hw : w < m + C.gates.length)
    (h1 : val C m {u} w = false) (h2 : val C m {u'} w = false) (h3 : val C m {j} w = false)
    (h4 : val C m {u, j} w = true) (h5 : val C m {u', j} w = true)
    (z : ℕ) : val C m {u, z} w = val C m {u', z} w := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    by_cases hm : w < m
    · rw [val_src C m _ w hm] at h1 h3 h4
      simp only [decide_eq_false_iff_not, mem_singleton] at h1 h3
      simp [h1, h3] at h4
    · obtain ⟨l, rfl⟩ : ∃ l, w = m + l := ⟨w - m, by omega⟩
      obtain ⟨a, b, hne, pa, pb, hv⟩ := forest_gate F l (by omega)
      have la := par_lt C m F.rb pa
      have lb := par_lt C m F.rb pb
      have wa : a < m + C.gates.length := by omega
      have wb : b < m + C.gates.length := by omega
      rcases hv with hv | hv
      · have main : ∀ a b, a ≠ b → par C m a (m+l) → par C m b (m+l) →
            a < m + C.gates.length → b < m + C.gates.length →
            (∀ X, val C m X (m+l) = (val C m X a && val C m X b)) → Reach C m u a →
            val C m {u, z} (m+l) = val C m {u', z} (m+l) := by
          intro a b hne pa pb wa wb hv ru
          have nub : ¬ Reach C m u b := fun r => disj F a b _ u hne pa pb ru r
          rw [hv, Bool.and_eq_true] at h4 h5
          have jb : val C m {j} b = true := by
            have := h4.2
            rwa [pair_swap, drop_one F j u b wb nub] at this
          have rj : Reach C m j b := by
            by_contra h
            rw [drop_all F j b wb h] at jb
            exact Bool.false_ne_true jb
          have nja : ¬ Reach C m j a := fun r => disj F a b _ j hne pa pb r rj
          have ua : val C m {u} a = true := by
            have := h4.1
            rwa [drop_one F u j a wa nja] at this
          have u'a : val C m {u'} a = true := by
            have := h5.1
            rwa [drop_one F u' j a wa nja] at this
          have ru' : Reach C m u' a := by
            by_contra h
            rw [drop_all F u' a wa h] at u'a
            exact Bool.false_ne_true u'a
          have nu'b : ¬ Reach C m u' b := fun r => disj F a b _ u' hne pa pb ru' r
          rw [hv, hv, val_mono F {u} {u,z} (by simp) a wa ua,
            val_mono F {u'} {u',z} (by simp) a wa u'a, pair_swap u z, pair_swap u' z,
            drop_one F z u b wb nub, drop_one F z u' b wb nu'b]
        by_cases ru : Reach C m u a
        · exact main a b hne pa pb wa wb hv ru
        by_cases ru2 : Reach C m u b
        · exact main b a hne.symm pb pa wb wa (fun X => by rw [hv, Bool.and_comm]) ru2
        exfalso
        rw [hv, pair_swap, drop_one F j u a wa ru, drop_one F j u b wb ru2, ← hv, h3] at h4
        exact Bool.false_ne_true h4
      · have main : ∀ a b, a ≠ b → par C m a (m+l) → par C m b (m+l) → a < m+l →
            a < m + C.gates.length → b < m + C.gates.length →
            (∀ X, val C m X (m+l) = (val C m X a || val C m X b)) → val C m {u, j} a = true →
            val C m {u, z} (m+l) = val C m {u', z} (m+l) := by
          intro a b hne pa pb la wa wb hv uja
          rw [hv, Bool.or_eq_false_iff] at h1 h2 h3
          have ru : Reach C m u a := by
            by_contra h
            rw [pair_swap, drop_one F j u a wa h, h3.1] at uja
            exact Bool.false_ne_true uja
          have rj : Reach C m j a := by
            by_contra h
            rw [drop_one F u j a wa h, h1.1] at uja
            exact Bool.false_ne_true uja
          have nub : ¬ Reach C m u b := fun r => disj F a b _ u hne pa pb ru r
          have njb : ¬ Reach C m j b := fun r => disj F a b _ j hne pa pb rj r
          have u'ja : val C m {u', j} a = true := by
            rw [hv, drop_one F u' j b wb njb, h2.2, Bool.or_false] at h5
            exact h5
          have ru' : Reach C m u' a := by
            by_contra h
            rw [pair_swap, drop_one F j u' a wa h, h3.1] at u'ja
            exact Bool.false_ne_true u'ja
          have nu'b : ¬ Reach C m u' b := fun r => disj F a b _ u' hne pa pb ru' r
          have hrec := ih a la wa h1.1 h2.1 h3.1 uja u'ja
          rw [hv, hv, hrec, pair_swap u z, pair_swap u' z,
            drop_one F z u b wb nub, drop_one F z u' b wb nu'b]
        rw [hv, Bool.or_eq_true] at h4
        rcases h4 with h4 | h4
        · exact main a b hne pa pb la wa wb hv h4
        · exact main b a hne.symm pb pa lb wb wa (fun X => by rw [hv, Bool.or_comm]) h4

structure Sys (C : Circuit) (m N : ℕ) (T : Finset ℕ) (tp : Finset ℕ)
    (x y : Fin N → ℕ) (M : Fin N → Fin N → ZMod 2) : Prop where
  F : Forest C m
  Tlt : ∀ t ∈ T, t < C.gates.length
  root : ∀ t ∈ T, ∀ b, ¬ par C m (m+t) b
  xlt : ∀ i, x i < m
  ylt : ∀ j, y j < m
  xinj : Function.Injective x
  yinj : Function.Injective y
  xy : ∀ i j, x i ≠ y j
  untx : ∀ i, ∀ t ∈ T, Reach C m (x i) (m+t) → x i ∉ tp
  unty : ∀ j, ∀ t ∈ T, Reach C m (y j) (m+t) → y j ∉ tp
  sep : ∀ i j i' j', (∀ w ∈ tp, w < m → ((w = x i ∨ w = y j) ↔ (w = x i' ∨ w = y j'))) →
    (∀ t ∈ T, val C m {x i, y j} (m+t) = val C m {x i', y j'} (m+t)) → M i j = M i' j'
  orow : ∀ i i', i ≠ i' → ∑ j, sg (M i j + M i' j) = 0
  ocol : ∀ j j', j ≠ j' → ∑ i, sg (M i j + M i j') = 0

lemma Sys.symm {C m N T tp x y M} (S : Sys C m N T tp x y M) :
    Sys C m N T tp y x (fun j i => M i j) where
  F := S.F
  Tlt := S.Tlt
  root := S.root
  xlt := S.ylt
  ylt := S.xlt
  xinj := S.yinj
  yinj := S.xinj
  xy := fun i j => (S.xy j i).symm
  untx := S.unty
  unty := S.untx
  sep := fun i j i' j' h1 h2 => by
    refine S.sep j i j' i' (fun w hw hm => ?_) (fun t ht => ?_)
    · rw [or_comm, h1 w hw hm, or_comm]
    · rw [pair_swap, h2 t ht, pair_swap]
  orow := S.ocol
  ocol := S.orow

lemma root_uniq {C m N T tp x y M} (S : Sys C m N T tp x y M) {v t t' : ℕ} (ht : t ∈ T)
    (ht' : t' ∈ T) (r : Reach C m v (m+t)) (r' : Reach C m v (m+t')) : t = t' := by
  have key : ∀ t ∈ T, ∀ t', Reach C m (m+t) (m+t') → t = t' := by
    intro t ht t' r
    rcases r.cases_head with h | ⟨c, hac, _⟩
    · omega
    · exact absurd hac (S.root t ht c)
  rcases Relation.ReflTransGen.total_of_right_unique
      (fun a b c h1 h2 => S.F.uniq a b c h1 h2) r r' with h | h
  · exact key t ht t' h
  · exact (key t' ht' t h).symm

lemma one_uniq {C m N T tp x y M} (S : Sys C m N T tp x y M) {i i' : Fin N} {t : ℕ}
    (ht : t ∈ T) (hi : x i ∉ tp) (hi' : x i' ∉ tp) (h : val C m {x i} (m+t) = true)
    (h' : val C m {x i'} (m+t) = true) : i = i' := by
  by_contra hne
  have wlt : ∀ s ∈ T, m + s < m + C.gates.length := fun s hs => by
    have := S.Tlt s hs; omega
  have reach : ∀ i : Fin N, val C m {x i} (m+t) = true → Reach C m (x i) (m+t) := by
    intro i h
    by_contra hc
    rw [drop_all S.F _ _ (wlt t ht) hc] at h
    exact Bool.false_ne_true h
  have heq : ∀ j, M i j = M i' j := by
    intro j
    refine S.sep i j i' j (fun w hw _ => ?_) (fun s hs => ?_)
    · have h1 : w ≠ x i := fun e => hi (e ▸ hw)
      have h2 : w ≠ x i' := fun e => hi' (e ▸ hw)
      simp [h1, h2]
    · by_cases hst : s = t
      · subst hst
        rw [val_mono S.F {x i} {x i, y j} (by simp) _ (wlt s hs) h,
          val_mono S.F {x i'} {x i', y j} (by simp) _ (wlt s hs) h']
      · have n1 : ¬ Reach C m (x i) (m+s) := fun r =>
          hst (root_uniq S hs ht r (reach i h))
        have n2 : ¬ Reach C m (x i') (m+s) := fun r =>
          hst (root_uniq S hs ht r (reach i' h'))
        rw [pair_swap, drop_one S.F _ _ _ (wlt s hs) n1, pair_swap (x i'),
          drop_one S.F _ _ _ (wlt s hs) n2]
  have := S.orow i i' hne
  simp only [heq, two0, sg_zero, sum_const, card_univ, Fintype.card_fin] at this
  have : N = 0 := by simpa using this
  subst this
  exact i.elim0

lemma non_agree {C m N T tp x y M} (S : Sys C m N T tp x y M) {i i' : Fin N}
    (hi : x i ∉ tp) (hi' : x i' ∉ tp) (h : ∀ t ∈ T, val C m {x i} (m+t) = false)
    (h' : ∀ t ∈ T, val C m {x i'} (m+t) = false) (j : Fin N)
    (hj : ∀ t ∈ T, (Reach C m (x i) (m+t) ∨ Reach C m (x i') (m+t)) → ¬ Reach C m (y j) (m+t)) :
    M i j = M i' j := by
  classical
  refine S.sep i j i' j (fun w hw _ => ?_) (fun t ht => ?_)
  · have h1 : w ≠ x i := fun e => hi (e ▸ hw)
    have h2 : w ≠ x i' := fun e => hi' (e ▸ hw)
    simp [h1, h2]
  · have wlt : m + t < m + C.gates.length := by
      have := S.Tlt t ht; omega
    have key : ∀ i : Fin N, val C m {x i} (m+t) = false →
        (Reach C m (x i) (m+t) → ¬ Reach C m (y j) (m+t)) →
        (¬ Reach C m (x i) (m+t) → Reach C m (y j) (m+t) → True) →
        val C m {x i, y j} (m+t) =
          if Reach C m (y j) (m+t) then val C m {y j} (m+t) else false := by
      intro i hf hn _
      split
      · rename_i ry
        have : ¬ Reach C m (x i) (m+t) := fun r => hn r ry
        rw [pair_swap, drop_one S.F _ _ _ wlt this]
      · rename_i ny
        rw [drop_one S.F _ _ _ wlt ny, hf]
    rw [key i (h t ht) (fun r => hj t ht (Or.inl r)) (fun _ _ => trivial),
      key i' (h' t ht) (fun r => hj t ht (Or.inr r)) (fun _ _ => trivial)]

lemma lindsey {N : ℕ} (M : Fin N → Fin N → ZMod 2)
    (orow : ∀ i i', i ≠ i' → ∑ j, sg (M i j + M i' j) = 0)
    (X E : Finset (Fin N)) (h : ∀ i ∈ X, ∀ i' ∈ X, ∀ j ∈ E, M i j = M i' j) :
    X.card * E.card ≤ N := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨i0, hi0⟩
  · simp
  have h1 : ∑ j, (∑ i ∈ X, sg (M i j))^2 = (X.card : ℤ) * N := by
    simp only [sq, sum_mul_sum]
    rw [sum_comm]
    have : ∀ i ∈ X, ∑ j, ∑ i' ∈ X, sg (M i j) * sg (M i' j) = (N:ℤ) := by
      intro i hi
      rw [sum_comm, sum_eq_single i]
      · simp only [← sg_add, two0, sg_zero, sum_const, card_univ, Fintype.card_fin]
        simp
      · intro i' _ hne
        simp only [← sg_add]
        exact orow i i' hne.symm
      · exact fun h => absurd hi h
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
  have h2 : ∑ j ∈ E, (∑ i ∈ X, sg (M i j))^2 = (E.card : ℤ) * (X.card:ℤ)^2 := by
    have : ∀ j ∈ E, (∑ i ∈ X, sg (M i j))^2 = (X.card:ℤ)^2 := by
      intro j hj
      have : ∑ i ∈ X, sg (M i j) = (X.card:ℤ) * sg (M i0 j) := by
        rw [sum_congr rfl (fun i hi => by rw [h i hi i0 hi0 j hj]), sum_const, nsmul_eq_mul]
      rw [this]
      unfold sg; split <;> ring
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
  have h3 : ∑ j ∈ E, (∑ i ∈ X, sg (M i j))^2 ≤ ∑ j, (∑ i ∈ X, sg (M i j))^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [h1, h2] at h3
  have hX : 0 < X.card := card_pos.2 ⟨i0, hi0⟩
  have : (X.card:ℤ) * ((X.card:ℤ) * E.card) ≤ (X.card:ℤ) * N := by
    refine le_trans (le_of_eq ?_) h3; ring
  have := le_of_mul_le_mul_left this (by exact_mod_cast hX)
  exact_mod_cast this

lemma half {N : ℕ} (f g : Fin N → ZMod 2) (h : ∑ j, sg (f j + g j) = 0) :
    2 * (univ.filter (fun j => f j ≠ g j)).card = N := by
  have e : ∀ j, sg (f j + g j) = 1 - 2 * (if f j ≠ g j then (1:ℤ) else 0) := by
    intro j
    generalize f j = a; generalize g j = b; revert a b; decide
  simp only [e, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  omega

lemma big {C m N T tp x y M} (S : Sys C m N T tp x y M) (hN : 16 ≤ N) (i i' : Fin N)
    (hne : i ≠ i') (hi : x i ∉ tp) (hi' : x i' ∉ tp) (h : ∀ t ∈ T, val C m {x i} (m+t) = false)
    (h' : ∀ t ∈ T, val C m {x i'} (m+t) = false) : False := by
  classical
  have wlt : ∀ s ∈ T, m + s < m + C.gates.length := fun s hs => by
    have := S.Tlt s hs; omega

  have step1 : ∃ t ∈ T, N ≤ 4 * (univ.filter (fun j => Reach C m (y j) (m+t))).card := by
    set Δ := univ.filter (fun j => M i j ≠ M i' j) with hΔ
    have hD : 2 * Δ.card = N := half _ _ (S.orow i i' hne)
    set A1 := univ.filter (fun j => ∃ t ∈ T, Reach C m (x i) (m+t) ∧ Reach C m (y j) (m+t))
      with hA1
    set A2 := univ.filter (fun j => ∃ t ∈ T, Reach C m (x i') (m+t) ∧ Reach C m (y j) (m+t))
      with hA2
    have sub : Δ ⊆ A1 ∪ A2 := by
      intro j hj
      rw [hΔ, mem_filter] at hj
      by_contra hc
      rw [mem_union, not_or, hA1, hA2, mem_filter, mem_filter] at hc
      refine hj.2 (non_agree S hi hi' h h' j (fun t ht r ry => ?_))
      rcases r with r | r
      · exact hc.1 ⟨mem_univ _, t, ht, r, ry⟩
      · exact hc.2 ⟨mem_univ _, t, ht, r, ry⟩
    have hc := (card_le_card sub).trans (card_union_le _ _)
    have key : ∀ i : Fin N,
        N ≤ 4 * (univ.filter (fun j => ∃ t ∈ T, Reach C m (x i) (m+t) ∧
          Reach C m (y j) (m+t))).card →
        ∃ t ∈ T, N ≤ 4 * (univ.filter (fun j => Reach C m (y j) (m+t))).card := by
      intro i hb
      obtain ⟨j0, hj0⟩ : (univ.filter (fun j => ∃ t ∈ T, Reach C m (x i) (m+t) ∧
          Reach C m (y j) (m+t))).Nonempty := card_pos.1 (by omega)
      obtain ⟨_, t, ht, rx, _⟩ := mem_filter.1 hj0
      refine ⟨t, ht, hb.trans (Nat.mul_le_mul_left 4 (card_le_card (fun j hj => ?_)))⟩
      obtain ⟨_, s, hs, rx', ry⟩ := mem_filter.1 hj
      have := root_uniq S hs ht rx' rx
      subst this
      exact mem_filter.2 ⟨mem_univ _, ry⟩
    by_cases hb : N ≤ 4 * A1.card
    · exact key i hb
    · exact key i' (show N ≤ 4 * A2.card by omega)
  obtain ⟨t, ht, hCt⟩ := step1
  set Ct := univ.filter (fun j => Reach C m (y j) (m+t)) with hCtd
  set Rt := univ.filter (fun i => Reach C m (x i) (m+t)) with hRtd
  have memC : ∀ j, j ∈ Ct ↔ Reach C m (y j) (m+t) := fun j => by simp [hCtd]
  have memR : ∀ i, i ∈ Rt ↔ Reach C m (x i) (m+t) := fun i => by simp [hRtd]
  set X := Rt.filter (fun i => val C m {x i} (m+t) = false) with hX
  set Y := Ct.filter (fun j => val C m {y j} (m+t) = false) with hY
  have Xcard : Rt.card ≤ X.card + 1 := by
    have h1 : (Rt.filter (fun i => ¬ val C m {x i} (m+t) = false)).card ≤ 1 := by
      refine card_le_one.2 (fun a ha b hb => ?_)
      rw [mem_filter, memR, Bool.not_eq_false] at ha hb
      exact one_uniq S ht (S.untx a t ht ha.1) (S.untx b t ht hb.1) ha.2 hb.2
    have := card_filter_add_card_filter_not (s := Rt) (fun i => val C m {x i} (m+t) = false)
    rw [← hX] at this
    omega
  have Ycard : Ct.card ≤ Y.card + 1 := by
    have h1 : (Ct.filter (fun j => ¬ val C m {y j} (m+t) = false)).card ≤ 1 := by
      refine card_le_one.2 (fun a ha b hb => ?_)
      rw [mem_filter, memC, Bool.not_eq_false] at ha hb
      exact one_uniq S.symm ht (S.unty a t ht ha.1) (S.unty b t ht hb.1) ha.2 hb.2
    have := card_filter_add_card_filter_not (s := Ct) (fun j => val C m {y j} (m+t) = false)
    rw [← hY] at this
    omega
  have allfalse : ∀ (v : ℕ), Reach C m v (m+t) → val C m {v} (m+t) = false →
      ∀ s ∈ T, val C m {v} (m+s) = false := by
    intro v r hv s hs
    by_cases hst : s = t
    · rw [hst]; exact hv
    · exact drop_all S.F _ _ (wlt s hs) (fun r' => hst (root_uniq S hs ht r' r))
  have Xmem : ∀ a ∈ X, Reach C m (x a) (m+t) ∧ x a ∉ tp ∧ (∀ s ∈ T, val C m {x a} (m+s) = false)
      ∧ val C m {x a} (m+t) = false := by
    intro a ha
    rw [hX, mem_filter, memR] at ha
    exact ⟨ha.1, S.untx a t ht ha.1, allfalse _ ha.1 ha.2, ha.2⟩
  have Ymem : ∀ a ∈ Y, Reach C m (y a) (m+t) ∧ y a ∉ tp ∧ (∀ s ∈ T, val C m {y a} (m+s) = false)
      ∧ val C m {y a} (m+t) = false := by
    intro a ha
    rw [hY, mem_filter, memC] at ha
    exact ⟨ha.1, S.unty a t ht ha.1, allfalse _ ha.1 ha.2, ha.2⟩

  have step2 : N ≤ 2 * Rt.card := by
    have : 1 < Y.card := by omega
    obtain ⟨j, hj, j', hj', hjj⟩ := one_lt_card.1 this
    have hD := half _ _ (S.ocol j j' hjj)
    refine le_of_eq_of_le hD.symm ?_
    refine Nat.mul_le_mul_left 2 (card_le_card (fun a ha => ?_))
    rw [mem_filter] at ha
    rw [memR]
    by_contra hc
    refine ha.2 (non_agree S.symm (Ymem j hj).2.1 (Ymem j' hj').2.1 (Ymem j hj).2.2.1
      (Ymem j' hj').2.2.1 a (fun s hs r ra => ?_))
    have : s = t := by
      rcases r with r | r
      · exact root_uniq S hs ht r (Ymem j hj).1
      · exact root_uniq S hs ht r (Ymem j' hj').1
    subst this
    exact hc ra

  have step3 : N ≤ Ct.card + 3 := by
    have hL := lindsey M S.orow X Ctᶜ (fun a ha b hb j hj => by
      rw [mem_compl, memC] at hj
      refine non_agree S (Xmem a ha).2.1 (Xmem b hb).2.1 (Xmem a ha).2.2.1
        (Xmem b hb).2.2.1 j (fun s hs r ry => ?_)
      have : s = t := by
        rcases r with r | r
        · exact root_uniq S hs ht r (Xmem a ha).1
        · exact root_uniq S hs ht r (Xmem b hb).1
      subst this
      exact hj ry)
    rw [card_compl, Fintype.card_fin] at hL
    by_contra hc
    have h4 : 4 ≤ N - Ct.card := by omega
    have := (Nat.mul_le_mul_left X.card h4).trans hL
    omega
  have step4 : N ≤ Rt.card + 1 := by
    have hL := lindsey (fun j i => M i j) S.ocol Y Rtᶜ (fun a ha b hb i hi => by
      rw [mem_compl, memR] at hi
      refine non_agree S.symm (Ymem a ha).2.1 (Ymem b hb).2.1 (Ymem a ha).2.2.1
        (Ymem b hb).2.2.1 i (fun s hs r ry => ?_)
      have : s = t := by
        rcases r with r | r
        · exact root_uniq S hs ht r (Ymem a ha).1
        · exact root_uniq S hs ht r (Ymem b hb).1
      subst this
      exact hi ry)
    rw [card_compl, Fintype.card_fin] at hL
    by_contra hc
    have h4 : 2 ≤ N - Rt.card := by omega
    have := (Nat.mul_le_mul_left Y.card h4).trans hL
    omega

  have : 1 < Y.card := by omega
  obtain ⟨j, hj, j', hj', hjj⟩ := one_lt_card.1 this
  have atmost : ∀ j ∈ Y, (X.filter (fun a => val C m {x a, y j} (m+t) = true)).card ≤ 1 := by
    intro j hj
    refine card_le_one.2 (fun a ha b hb => ?_)
    rw [mem_filter] at ha hb
    by_contra hab
    have heq : ∀ z, M a z = M b z := by
      intro z
      refine S.sep a z b z (fun w hw _ => ?_) (fun s hs => ?_)
      · have h1 : w ≠ x a := fun e => (Xmem a ha.1).2.1 (e ▸ hw)
        have h2 : w ≠ x b := fun e => (Xmem b hb.1).2.1 (e ▸ hw)
        simp [h1, h2]
      · by_cases hst : s = t
        · subst hst
          exact tree S.F (x a) (x b) (y j) _ (wlt s hs) (Xmem a ha.1).2.2.2
            (Xmem b hb.1).2.2.2 (Ymem j hj).2.2.2 ha.2 hb.2 (y z)
        · have n1 : ¬ Reach C m (x a) (m+s) := fun r =>
            hst (root_uniq S hs ht r (Xmem a ha.1).1)
          have n2 : ¬ Reach C m (x b) (m+s) := fun r =>
            hst (root_uniq S hs ht r (Xmem b hb.1).1)
          rw [pair_swap, drop_one S.F _ _ _ (wlt s hs) n1, pair_swap (x b),
            drop_one S.F _ _ _ (wlt s hs) n2]
    have := S.orow a b hab
    simp only [heq, two0, sg_zero, sum_const, card_univ, Fintype.card_fin] at this
    simp at this
    omega
  set E1 := X.filter (fun a => val C m {x a, y j} (m+t) = true) with hE1
  set E2 := X.filter (fun a => val C m {x a, y j'} (m+t) = true) with hE2
  have c1 : E1.card ≤ 1 := atmost j hj
  have c2 : E2.card ≤ 1 := atmost j' hj'
  have sub : univ.filter (fun a => M a j ≠ M a j') ⊆ Xᶜ ∪ (E1 ∪ E2) := by
    intro a ha
    rw [mem_filter] at ha
    by_contra hc
    simp only [mem_union, mem_compl, not_or, not_not] at hc
    obtain ⟨haX, h1, h2⟩ := hc
    rw [hE1, mem_filter, not_and, Bool.not_eq_true] at h1
    rw [hE2, mem_filter, not_and, Bool.not_eq_true] at h2
    refine ha.2 (S.sep a j a j' (fun w hw _ => ?_) (fun s hs => ?_))
    · have e1 : w ≠ y j := fun e => (Ymem j hj).2.1 (e ▸ hw)
      have e2 : w ≠ y j' := fun e => (Ymem j' hj').2.1 (e ▸ hw)
      simp [e1, e2]
    · by_cases hst : s = t
      · subst hst
        rw [h1 haX, h2 haX]
      · have n1 : ¬ Reach C m (y j) (m+s) := fun r =>
          hst (root_uniq S hs ht r (Ymem j hj).1)
        have n2 : ¬ Reach C m (y j') (m+s) := fun r =>
          hst (root_uniq S hs ht r (Ymem j' hj').1)
        rw [drop_one S.F _ _ _ (wlt s hs) n1, drop_one S.F _ _ _ (wlt s hs) n2]
  have hD := half _ _ (S.ocol j j' hjj)
  have hc := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  rw [card_compl, Fintype.card_fin] at hc
  omega

def bit (x t : ℕ) : ZMod 2 := if x.testBit t then 1 else 0

def enc (n : ℕ) (i : Fin (2^(2*n))) : V n := fun k => (bit i.val (2*k.val), bit i.val (2*k.val+1))

lemma bit_inj (x y t : ℕ) (h : bit x t = bit y t) : x.testBit t = y.testBit t := by
  unfold bit at h
  revert h
  cases x.testBit t <;> cases y.testBit t <;> simp

lemma enc_bij (n : ℕ) : Function.Bijective (enc n) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun i j h => ?_, by rw [cardV, Fintype.card_fin, pow_mul]; norm_num⟩
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < 2*n
  · have hk : t/2 < n := by omega
    have := congrFun h ⟨t/2, hk⟩
    simp only [enc, Prod.mk.injEq] at this
    rcases Nat.mod_two_eq_zero_or_one t with h2 | h2
    · have e : 2*(t/2) = t := by omega
      have := bit_inj _ _ _ this.1
      rwa [e] at this
    · have e : 2*(t/2)+1 = t := by omega
      have := bit_inj _ _ _ this.2
      rwa [e] at this
  · have hle : 2^(2*n) ≤ 2^t := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (i.isLt.trans_le hle),
      Nat.testBit_lt_two_pow (j.isLt.trans_le hle)]

def MM (p q : ℕ) (i j : Fin (2^(2*(p+q)))) : ZMod 2 :=
  Q (enc (p+q) i) + Q (P p (sw (enc (p+q) j))) + B (enc (p+q) i) (sw (enc (p+q) j))

lemma sw_sw {n} (x : V n) : sw (sw x) = x := by funext j; simp [sw]

lemma sw_bij (p q : ℕ) : Function.Bijective (fun j => sw (enc (p+q) j)) := by
  have : Function.Bijective (sw : V (p+q) → V (p+q)) :=
    Function.Involutive.bijective sw_sw
  exact this.comp (enc_bij _)

lemma char0 {n} (a b : V n) (h : a ≠ b) : ∑ y, sg (B (a+b) y) = 0 := by
  have : ∃ x0, B (a+b) x0 ≠ 0 := by
    by_contra hc
    push Not at hc
    have h0 : a + b = 0 := nondeg _ (fun x => by rw [B_comm]; exact hc x)
    have := congrArg (fun v => v + b) h0
    simp only [add_assoc, vadd, add_zero, zero_add] at this
    exact h this
  obtain ⟨x0, hx0⟩ := this
  exact char_sum (fun y => B (a+b) y) (fun u v => B_add_right _ u v) x0 hx0

lemma MM_row (p q : ℕ) (i i' : Fin (2^(2*(p+q)))) (h : i ≠ i') :
    ∑ j, sg (MM p q i j + MM p q i' j) = 0 := by
  have e : ∀ j, sg (MM p q i j + MM p q i' j)
      = sg (Q (enc _ i) + Q (enc _ i')) * sg (B (enc _ i + enc _ i') (sw (enc (p+q) j))) := by
    intro j
    rw [← sg_add]; congr 1
    unfold MM; rw [B_add_left]
    linear_combination two0 (Q (P p (sw (enc (p+q) j))))
  simp only [e, ← mul_sum]
  rw [(sw_bij p q).sum_comp (fun y => sg (B (enc _ i + enc _ i') y)),
    char0 _ _ (fun hc => h ((enc_bij _).1 hc)), mul_zero]

lemma MM_col (p q : ℕ) (j j' : Fin (2^(2*(p+q)))) (h : j ≠ j') :
    ∑ i, sg (MM p q i j + MM p q i j') = 0 := by
  set b := sw (enc (p+q) j) with hb
  set b' := sw (enc (p+q) j') with hb'
  have e : ∀ i, sg (MM p q i j + MM p q i j')
      = sg (Q (P p b) + Q (P p b')) * sg (B (b+b') (enc (p+q) i)) := by
    intro i
    rw [← sg_add]; congr 1
    unfold MM; rw [← hb, ← hb', B_comm (b+b'), B_add_right]
    linear_combination two0 (Q (enc (p+q) i))
  simp only [e, ← mul_sum]
  rw [(enc_bij _).sum_comp (fun y => sg (B (b+b') y)),
    char0 _ _ (fun hc => h ((sw_bij p q).1 hc)), mul_zero]

lemma oneEach_eq (N : ℕ) (i j : Fin N) :
    PEqualNP.Represents.oneEach i j = inp (N+N) {i.val, N + j.val} := by
  unfold PEqualNP.Represents.oneEach inp
  rw [List.ofFn_add]
  congr 1
  · congr 1; funext s
    have : s.val ≠ N + j.val := by omega
    simp [Fin.ext_iff, this]
  · congr 1; funext s
    have h1 : N + s.val ≠ i.val := by omega
    have h2 : s.val + N ≠ i.val := by omega
    have h3 : (s.val + N = N + j.val) ↔ s.val = j.val := by omega
    have h4 : (N + s.val = N + j.val) ↔ s.val = j.val := by omega
    simp [Fin.ext_iff, h1, h2, h3, h4]

lemma lower (p q : ℕ) (hq : 0 < q) (hqp : q ≤ p) (N : ℕ) (hNd : N = 2^(2*(p+q)))
    (M : Fin N → Fin N → ZMod 2) (a b : Fin N → V (p+q))
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hM : ∀ i j, M i j = Q (a i) + Q (P p (b j)) + B (a i) (b j))
    (orow : ∀ i i', i ≠ i' → ∑ j, sg (M i j + M i' j) = 0)
    (ocol : ∀ j j', j ≠ j' → ∑ i, sg (M i j + M i j') = 0)
    (g k : ℕ) (hgk : g + k + 2 = 2*N) (C : Circuit) (tap : Fin k → ℕ)
    (L : (Fin k → Bool) → Bool) (hsize : C.gates.length ≤ g)
    (hmono : PEqualNP.MetaComplexity.Monotone2 C)
    (hrb : PEqualNP.MetaComplexity.NestedCover.ReadsBack (N+N) C)
    (hL : ∀ i j, L (fun z => val C (N+N) {i.val, N + j.val} (tap z)) = decide (M i j = 1)) :
    g < Z p * Z q := by
  classical
  have hN : 16 ≤ N := by
    rw [hNd]
    calc 16 = 2^4 := by norm_num
    _ ≤ 2^(2*(p+q)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  set m := N+N with hm
  set c := C.gates.length with hc
  set tp := univ.image tap with htp
  set x : Fin N → ℕ := fun i => i.val with hx
  set y : Fin N → ℕ := fun j => N + j.val with hy
  have xlt : ∀ i, x i < m := fun i => by simp only [hx, hm]; omega
  have ylt : ∀ i, y i < m := fun i => by simp only [hy, hm]; omega
  have xinj : Function.Injective x := fun i j h => Fin.ext h
  have yinj : Function.Injective y := fun i j h => by
    simp only [hy] at h; exact Fin.ext (by omega)
  have xy : ∀ i j, x i ≠ y j := fun i j => by simp only [hx, hy]; omega
  have sep0 : ∀ i j i' j', (∀ w ∈ tp, val C m {x i, y j} w = val C m {x i', y j'} w) →
      M i j = M i' j' := by
    intro i j i' j' h
    have e : (fun z => val C m {x i, y j} (tap z)) = (fun z => val C m {x i', y j'} (tap z)) := by
      funext z
      exact h _ (mem_image_of_mem _ (mem_univ _))
    have h1 := hL i j
    have h2 := hL i' j'
    rw [e] at h1
    have h3 := h1.symm.trans h2
    have : ∀ u v : ZMod 2, decide (u = 1) = decide (v = 1) → u = v := by decide
    exact this _ _ h3
  let I : ℕ → Finset ℕ := fun l =>
    (PEqualNP.MetaComplexity.NestedCover.gateAt C l).inputs.toFinset
  have gAt : ∀ l (h : l < c), PEqualNP.MetaComplexity.NestedCover.gateAt C l = C.gates[l] := by
    intro l h
    unfold PEqualNP.MetaComplexity.NestedCover.gateAt
    exact List.getD_eq_getElem _ _ h
  have memI : ∀ l (h : l < c) a, a ∈ I l ↔ a ∈ (C.gates[l]).inputs := by
    intro l h a
    simp only [I, List.mem_toFinset, gAt l h]
  have len2 : ∀ l (h : l < c), (C.gates[l]).inputs.length ≤ 2 := fun l h =>
    (hmono _ (List.getElem_mem h)).2
  have I2 : ∀ l, l < c → (I l).card ≤ 2 := by
    intro l h
    refine (List.toFinset_card_le _).trans ?_
    rw [gAt l h]; exact len2 l h
  set T := (range c).filter (fun l => m + l ∈ tp) with hT
  set K := (range c).filter (fun l => ∃ t ∈ T, Reach C m (m+l) (m+t)) with hK
  set U := (range m).filter (fun v => ∃ l ∈ K, v ∈ I l) with hU
  have Tlt : ∀ t ∈ T, t < c := fun t ht => mem_range.1 (mem_filter.1 ht).1
  have Klt : ∀ t ∈ K, t < c := fun t ht => mem_range.1 (mem_filter.1 ht).1
  have TK : T ⊆ K := fun t ht => mem_filter.2 ⟨(mem_filter.1 ht).1, t, ht, .refl⟩
  have cone : ∀ X Y : Finset ℕ, (∀ v ∈ U, (v ∈ X ↔ v ∈ Y)) → ∀ l ∈ K,
      val C m X (m+l) = val C m Y (m+l) := by
    intro X Y hXY l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
      intro hl
      have hlc := Klt l hl
      rw [val_gate C m hrb X l hlc, val_gate C m hrb Y l hlc]
      congr 1
      refine List.map_congr_left (fun w hw => ?_)
      have pw : par C m w (m+l) := ⟨l, hlc, rfl, hw⟩
      have wl := par_lt C m hrb pw
      by_cases hwm : w < m
      · rw [val_src C m X w hwm, val_src C m Y w hwm]
        have : w ∈ U := mem_filter.2 ⟨mem_range.2 hwm, l, hl, (memI l hlc w).2 hw⟩
        simp only [hXY w this]
      · obtain ⟨l', rfl⟩ : ∃ l', w = m + l' := ⟨w - m, by omega⟩
        have hl' : l' < l := by omega
        refine ih l' hl' (mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩)
        obtain ⟨_, t, ht, r⟩ := mem_filter.1 hl
        exact ⟨t, ht, r.head pw⟩
  set R := univ.filter (fun i => x i ∉ tp) with hR
  set S := univ.filter (fun j => y j ∉ tp) with hS
  set R1 := R.filter (fun i => x i ∈ U) with hR1
  set S1 := S.filter (fun j => y j ∈ U) with hS1
  have unreached : ∀ (x' y' : Fin N → ℕ) (M' : Fin N → Fin N → ZMod 2),
      (∀ i, x' i < m) →
      (∀ i j i' j', (∀ w ∈ tp, val C m {x' i, y' j} w = val C m {x' i', y' j'} w) →
        M' i j = M' i' j') →
      (∀ i j, x' i ≠ y' j) →
      (∀ i i', i ≠ i' → ∑ j, sg (M' i j + M' i' j) = 0) →
      (∀ w ∈ tp, w < m + c) →
      ∀ i i', x' i ∉ tp → x' i ∉ U → x' i' ∉ tp → x' i' ∉ U → i = i' := by
    intro x' y' M' xlt' sep' _ orow' tplt i i' h1 h2 h3 h4
    by_contra hne
    have heq : ∀ j, M' i j = M' i' j := by
      intro j
      refine sep' i j i' j (fun w hw => ?_)
      by_cases hwm : w < m
      · rw [val_src C m _ w hwm, val_src C m _ w hwm]
        have e1 : w ≠ x' i := fun e => h1 (e ▸ hw)
        have e2 : w ≠ x' i' := fun e => h3 (e ▸ hw)
        simp [e1, e2]
      · obtain ⟨l, rfl⟩ : ∃ l, w = m + l := ⟨w - m, by omega⟩
        have hlc : l < c := by have := tplt _ hw; omega
        refine cone _ _ (fun v hv => ?_) l (TK (mem_filter.2 ⟨mem_range.2 hlc, hw⟩))
        have e1 : v ≠ x' i := fun e => h2 (e ▸ hv)
        have e2 : v ≠ x' i' := fun e => h4 (e ▸ hv)
        simp [e1, e2]
    have := orow' i i' hne
    simp only [heq, two0, sg_zero, sum_const, card_univ, Fintype.card_fin] at this
    simp at this
    omega

  have tpin : ∀ w ∈ tp, ¬ w < m + c → ∀ X, val C m X w = false := by
    intro w _ hw X
    unfold val
    obtain ⟨t, ht, htl⟩ := fold_prefix C.gates (inp m X)
    rw [wires_eq, ht, List.getD_eq_default]
    simp [inp, htl]; omega
  have unreached' : ∀ (x' y' : Fin N → ℕ) (M' : Fin N → Fin N → ZMod 2),
      (∀ i, x' i < m) →
      (∀ i j i' j', (∀ w ∈ tp, val C m {x' i, y' j} w = val C m {x' i', y' j'} w) →
        M' i j = M' i' j') →
      (∀ i i', i ≠ i' → ∑ j, sg (M' i j + M' i' j) = 0) →
      ((R' : Finset (Fin N)) → (∀ i ∈ R', x' i ∉ tp) →
        R'.card ≤ (R'.filter (fun i => x' i ∈ U)).card + 1) := by
    intro x' y' M' xlt' sep' orow' R' hR'
    have h1 : (R'.filter (fun i => ¬ x' i ∈ U)).card ≤ 1 := by
      refine card_le_one.2 (fun i hi i' hi' => ?_)
      rw [mem_filter] at hi hi'
      by_contra hne
      have heq : ∀ j, M' i j = M' i' j := by
        intro j
        refine sep' i j i' j (fun w hw => ?_)
        by_cases hwm : w < m
        · rw [val_src C m _ w hwm, val_src C m _ w hwm]
          have e1 : w ≠ x' i := fun e => hR' i hi.1 (e ▸ hw)
          have e2 : w ≠ x' i' := fun e => hR' i' hi'.1 (e ▸ hw)
          simp [e1, e2]
        · by_cases hwc : w < m + c
          · obtain ⟨l, rfl⟩ : ∃ l, w = m + l := ⟨w - m, by omega⟩
            have hlc : l < c := by omega
            refine cone _ _ (fun v hv => ?_) l (TK (mem_filter.2 ⟨mem_range.2 hlc, hw⟩))
            have e1 : v ≠ x' i := fun e => hi.2 (e ▸ hv)
            have e2 : v ≠ x' i' := fun e => hi'.2 (e ▸ hv)
            simp [e1, e2]
          · rw [tpin w hw hwc, tpin w hw hwc]
      have := orow' i i' hne
      simp only [heq, two0, sg_zero, sum_const, card_univ, Fintype.card_fin] at this
      simp at this
      omega
    have := card_filter_add_card_filter_not (s := R') (fun i => x' i ∈ U)
    omega
  have sep1 : ∀ i j i' j', (∀ w ∈ tp, val C m {y i, x j} w = val C m {y i', x j'} w) →
      M j i = M j' i' := by
    intro i j i' j' h
    refine sep0 j i j' i' (fun w hw => ?_)
    rw [pair_swap, h w hw, pair_swap]
  have cR : R.card ≤ R1.card + 1 :=
    unreached' x y M xlt sep0 orow R (fun i hi => (mem_filter.1 hi).2)
  have cS : S.card ≤ S1.card + 1 :=
    unreached' y x (fun j i => M i j) ylt sep1 ocol S (fun i hi => (mem_filter.1 hi).2)
  have disjxy : Disjoint (R1.image x) (S1.image y) := by
    rw [disjoint_left]
    intro w h1 h2
    obtain ⟨i, _, rfl⟩ := mem_image.1 h1
    obtain ⟨j, _, h⟩ := mem_image.1 h2
    exact xy i j h.symm
  have subU : R1.image x ∪ S1.image y ⊆ U := by
    intro w hw
    rcases mem_union.1 hw with h | h <;> obtain ⟨i, hi, rfl⟩ := mem_image.1 h <;>
      exact (mem_filter.1 hi).2
  have cardsub : (R1.image x ∪ S1.image y).card = R1.card + S1.card := by
    rw [card_union_of_disjoint disjxy, card_image_of_injective _ xinj,
      card_image_of_injective _ yinj]
  have lowU : R1.card + S1.card ≤ U.card := cardsub ▸ card_le_card subU
  have taps : (N - R.card) + (N - S.card) + T.card ≤ k := by
    have e1 : (Rᶜ.image x ∪ Sᶜ.image y ∪ T.image (fun t => m + t)) ⊆ tp := by
      intro w hw
      rcases mem_union.1 hw with h | h
      · rcases mem_union.1 h with h | h
        · obtain ⟨i, hi, rfl⟩ := mem_image.1 h
          rw [mem_compl, hR, mem_filter] at hi
          by_contra hc; exact hi ⟨mem_univ _, hc⟩
        · obtain ⟨i, hi, rfl⟩ := mem_image.1 h
          rw [mem_compl, hS, mem_filter] at hi
          by_contra hc; exact hi ⟨mem_univ _, hc⟩
      · obtain ⟨t, ht, rfl⟩ := mem_image.1 h
        exact (mem_filter.1 ht).2
    have d1 : Disjoint (Rᶜ.image x) (Sᶜ.image y) := by
      rw [disjoint_left]
      intro w h1 h2
      obtain ⟨i, _, rfl⟩ := mem_image.1 h1
      obtain ⟨j, _, h⟩ := mem_image.1 h2
      exact xy i j h.symm
    have d2 : Disjoint (Rᶜ.image x ∪ Sᶜ.image y) (T.image (fun t => m + t)) := by
      rw [disjoint_left]
      intro w h1 h2
      obtain ⟨t, _, rfl⟩ := mem_image.1 h2
      rcases mem_union.1 h1 with h | h
      · obtain ⟨i, _, h⟩ := mem_image.1 h
        have := xlt i; omega
      · obtain ⟨i, _, h⟩ := mem_image.1 h
        have := ylt i; omega
    have := card_le_card e1
    rw [card_union_of_disjoint d2, card_union_of_disjoint d1, card_image_of_injective _ xinj,
      card_image_of_injective _ yinj, card_image_of_injective _ (add_right_injective m),
      card_compl, card_compl, Fintype.card_fin] at this
    refine this.trans ?_
    exact card_image_le.trans (by simp)
  set E := K.biUnion I with hE
  set G := (K \ T).image (fun t => m + t) with hG
  have subE : U ∪ G ⊆ E := by
    intro w hw
    rcases mem_union.1 hw with h | h
    · exact mem_biUnion.2 (mem_filter.1 h).2
    · obtain ⟨l, hl, rfl⟩ := mem_image.1 h
      rw [mem_sdiff] at hl
      obtain ⟨_, t, ht, r⟩ := mem_filter.1 hl.1
      rcases r.cases_head with h | ⟨b, hab, hbt⟩
      · have : l = t := by omega
        exact absurd (this ▸ ht) hl.2
      · have hab' := hab
        obtain ⟨l', hl', rfl, hin⟩ := hab'
        exact mem_biUnion.2 ⟨l', mem_filter.2 ⟨mem_range.2 hl', t, ht, hbt⟩,
          (memI l' hl' _).2 hin⟩
  have dUG : Disjoint U G := by
    rw [disjoint_left]
    intro w h1 h2
    obtain ⟨t, _, rfl⟩ := mem_image.1 h2
    have := mem_range.1 (mem_filter.1 h1).1
    omega
  have cG : G.card + T.card = K.card := by
    rw [hG, card_image_of_injective _ (add_right_injective m), card_sdiff_of_subset TK]
    have := card_le_card TK
    omega
  have h1 : U.card + G.card ≤ E.card := by
    rw [← card_union_of_disjoint dUG]; exact card_le_card subE
  have h2 : E.card ≤ ∑ l ∈ K, (I l).card := card_biUnion_le
  have h3 : ∑ l ∈ K, (I l).card ≤ ∑ l ∈ K, 2 := sum_le_sum (fun l hl => I2 l (Klt l hl))
  rw [sum_const, smul_eq_mul] at h3
  have Kc : K.card ≤ c := (card_filter_le _ _).trans (by simp)
  have Rle : R.card ≤ N := (card_le_univ _).trans (by simp)
  have Sle : S.card ≤ N := (card_le_univ _).trans (by simp)
  have eK : K.card = c := by omega
  have ecg : c = g := by omega
  have eU : U.card = R1.card + S1.card := by omega
  have eRS : R.card + S.card = c + T.card + 2 := by omega
  have eE : E.card = U.card + G.card := by omega
  have eSum : ∑ l ∈ K, (I l).card = 2 * c := by omega
  have eEsum : E.card = ∑ l ∈ K, (I l).card := by omega
  have KR : K = range c :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [card_range]; omega)
  have EUG : U ∪ G = E :=
    eq_of_subset_of_card_le subE (by rw [card_union_of_disjoint dUG]; omega)
  have UU : R1.image x ∪ S1.image y = U :=
    eq_of_subset_of_card_le subU (by omega)
  have Ieq : ∀ l ∈ K, (I l).card = 2 := by
    intro l hl
    by_contra hne
    have hlt : (I l).card < 2 := lt_of_le_of_ne (I2 l (Klt l hl)) hne
    have : ∑ l ∈ K, (I l).card < ∑ l ∈ K, 2 :=
      sum_lt_sum (fun l hl => I2 l (Klt l hl)) ⟨l, hl, hlt⟩
    rw [sum_const, smul_eq_mul] at this
    omega
  have Idisj : ∀ l ∈ K, ∀ l' ∈ K, ∀ a, a ∈ I l → a ∈ I l' → l = l' := by
    intro l hl l' hl' a h h'
    by_contra hne
    have sub : E ⊆ (K.erase l').biUnion I ∪ (I l').erase a := by
      intro w hw
      obtain ⟨s, hs, hws⟩ := mem_biUnion.1 hw
      by_cases hsl : s = l'
      · by_cases hwa : w = a
        · exact mem_union_left _ (mem_biUnion.2 ⟨l, mem_erase.2 ⟨hne, hl⟩, hwa ▸ h⟩)
        · exact mem_union_right _ (mem_erase.2 ⟨hwa, hsl ▸ hws⟩)
      · exact mem_union_left _ (mem_biUnion.2 ⟨s, mem_erase.2 ⟨hsl, hs⟩, hws⟩)
    have := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right card_biUnion_le _))
    rw [card_erase_of_mem h'] at this
    have hs := sum_erase_add K (fun l => (I l).card) hl'
    have : 0 < (I l').card := card_pos.2 ⟨a, h'⟩
    omega
  have F : Forest C m := by
    refine ⟨hrb, fun l hl => ?_, fun a b b' p1 p2 => ?_⟩
    · have hlK : l ∈ K := by rw [KR]; exact mem_range.2 hl
      have h2 := Ieq l hlK
      have hl2 := len2 l hl
      have hop := (hmono _ (List.getElem_mem hl)).1
      simp only [I, gAt l hl] at h2
      have : (C.gates[l]).inputs.length = 2 := by
        have := List.toFinset_card_le (C.gates[l]).inputs
        omega
      obtain ⟨a, b, hab⟩ := List.length_eq_two.1 this
      refine ⟨a, b, hab, fun e => ?_, by simpa using hop⟩
      rw [hab, e] at h2
      simp at h2
    · obtain ⟨l, hl, rfl, h⟩ := p1
      obtain ⟨l', hl', rfl, h'⟩ := p2
      rw [Idisj l (by rw [KR]; exact mem_range.2 hl) l' (by rw [KR]; exact mem_range.2 hl') a
        ((memI l hl a).2 h) ((memI l' hl' a).2 h')]
  have parE : ∀ a b, par C m a b → a ∈ E := by
    rintro a b ⟨l, hl, _, h⟩
    exact mem_biUnion.2 ⟨l, by rw [KR]; exact mem_range.2 hl, (memI l hl a).2 h⟩
  have root : ∀ t ∈ T, ∀ b, ¬ par C m (m+t) b := by
    intro t ht b p
    have := parE _ _ p
    rw [← EUG, mem_union] at this
    rcases this with h | h
    · have := mem_range.1 (mem_filter.1 h).1
      omega
    · obtain ⟨t', ht', e⟩ := mem_image.1 h
      have : t' = t := by omega
      exact (mem_sdiff.1 ht').2 (this ▸ ht)
  have leafU : ∀ v, v < m → ∀ t, Reach C m v (m+t) → v ∈ U := by
    intro v hv t r
    rcases r.cases_head with h | ⟨b, hab, _⟩
    · omega
    · have := parE _ _ hab
      rw [← EUG, mem_union] at this
      rcases this with h | h
      · exact h
      · obtain ⟨t', _, e⟩ := mem_image.1 h
        omega
  have Uunt : ∀ v ∈ U, v ∉ tp := by
    intro v hv
    rw [← UU] at hv
    rcases mem_union.1 hv with h | h <;> obtain ⟨i, hi, rfl⟩ := mem_image.1 h
    · exact (mem_filter.1 (mem_filter.1 hi).1).2
    · exact (mem_filter.1 (mem_filter.1 hi).1).2
  have sys : Sys C m N T tp x y M := by
    refine ⟨F, Tlt, root, xlt, ylt, xinj, yinj, xy,
      fun i t _ r => Uunt _ (leafU _ (xlt i) t r), fun i t _ r => Uunt _ (leafU _ (ylt i) t r),
      ?_, orow, ocol⟩
    intro i j i' j' hsrc hgate
    refine sep0 i j i' j' (fun w hw => ?_)
    by_cases hwm : w < m
    · rw [val_src C m _ w hwm, val_src C m _ w hwm]
      simp only [mem_insert, mem_singleton, hsrc w hw hwm]
    · by_cases hwc : w < m + c
      · obtain ⟨l, rfl⟩ : ∃ l, w = m + l := ⟨w - m, by omega⟩
        exact hgate l (mem_filter.2 ⟨mem_range.2 (by omega), hw⟩)
      · rw [tpin w hw hwc, tpin w hw hwc]
  let non : (Fin N → ℕ) → Fin N → Prop := fun z i =>
    z i ∉ tp ∧ ∀ t ∈ T, val C m {z i} (m+t) = false
  by_cases twoR : ∃ i i', i ≠ i' ∧ non x i ∧ non x i'
  · obtain ⟨i, i', hne, a1, a2⟩ := twoR
    exact (big sys hN i i' hne a1.1 a2.1 a1.2 a2.2).elim
  by_cases twoS : ∃ i i', i ≠ i' ∧ non y i ∧ non y i'
  · obtain ⟨i, i', hne, a1, a2⟩ := twoS
    exact (big sys.symm hN i i' hne a1.1 a2.1 a1.2 a2.2).elim
  have side' : ∀ (z w : Fin N → ℕ) (M' : Fin N → Fin N → ZMod 2), Sys C m N T tp z w M' →
      (¬ ∃ i i', i ≠ i' ∧ non z i ∧ non z i') → ∀ Rz : Finset (Fin N),
      (∀ i ∈ Rz, z i ∉ tp) →
      Rz.card ≤ T.card + 1 ∧ (Rz.card = T.card + 1 → ∃ i0, non z i0 ∧
        ∀ t ∈ T, ∃ i, z i ∉ tp ∧ val C m {z i} (m+t) = true) := by
    intro z w M' sy hno Rz hRz
    set A0 := Rz.filter (fun i => ∀ t ∈ T, val C m {z i} (m+t) = false) with hA0
    set A1 := Rz.filter (fun i => ¬ ∀ t ∈ T, val C m {z i} (m+t) = false) with hA1
    have hsum : A0.card + A1.card = Rz.card := card_filter_add_card_filter_not _
    have c0 : A0.card ≤ 1 := by
      refine card_le_one.2 (fun i hi i' hi' => ?_)
      rw [hA0, mem_filter] at hi hi'
      by_contra hne
      exact hno ⟨i, i', hne, ⟨hRz i hi.1, hi.2⟩, ⟨hRz i' hi'.1, hi'.2⟩⟩
    have ex : ∀ i ∈ A1, ∃ t ∈ T, val C m {z i} (m+t) = true := by
      intro i hi
      have := (mem_filter.1 hi).2
      push Not at this
      obtain ⟨t, ht, h⟩ := this
      exact ⟨t, ht, by simpa using h⟩
    choose! f hf using ex
    have finj : Set.InjOn f A1 := by
      intro i hi i' hi' e
      have h1 := hf i hi
      have h2 := hf i' hi'
      rw [← e] at h2
      exact one_uniq sy h1.1 (hRz i (mem_filter.1 hi).1) (hRz i' (mem_filter.1 hi').1) h1.2 h2.2
    have sub : A1.image f ⊆ T := by
      intro t ht
      obtain ⟨i, hi, rfl⟩ := mem_image.1 ht
      exact (hf i hi).1
    have c1 : A1.card ≤ T.card := (card_image_of_injOn finj) ▸ card_le_card sub
    refine ⟨by omega, fun he => ?_⟩
    obtain ⟨i0, hi0⟩ : A0.Nonempty := card_pos.1 (by omega)
    rw [hA0, mem_filter] at hi0
    refine ⟨i0, ⟨hRz i0 hi0.1, hi0.2⟩, fun t ht => ?_⟩
    have : A1.image f = T :=
      eq_of_subset_of_card_le sub (by rw [card_image_of_injOn finj]; omega)
    rw [← this] at ht
    obtain ⟨i, hi, rfl⟩ := mem_image.1 ht
    exact ⟨i, hRz i (mem_filter.1 hi).1, (hf i hi).2⟩
  have sR := side' x y M sys twoR R (fun i hi => (mem_filter.1 hi).2)
  have sS := side' y x _ sys.symm twoS S (fun i hi => (mem_filter.1 hi).2)
  have Tc : T.card ≤ c := (card_filter_le _ _).trans (by simp)
  have eT : T.card = c := by omega
  obtain ⟨a0, na0, fa⟩ := sR.2 (by omega)
  obtain ⟨c0, nc0, fc⟩ := sS.2 (by omega)
  have TR : T = range c :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [card_range]; omega)
  have memT : ∀ l : Fin g, l.val ∈ T := fun l => by
    rw [TR, mem_range]; omega
  choose ra hra using fun l : Fin g => fa l.val (memT l)
  choose rc hrc using fun l : Fin g => fc l.val (memT l)
  have wlt : ∀ l : Fin g, m + l.val < m + C.gates.length := fun l => by
    have := l.isLt; omega
  have reachOf : ∀ (v : ℕ) (l : Fin g), val C m {v} (m+l.val) = true →
      Reach C m v (m+l.val) := by
    intro v l h
    by_contra hc
    rw [drop_all F _ _ (wlt l) hc] at h
    exact Bool.false_ne_true h
  let au : Fin (g+1) → Fin N := Fin.cases a0 ra
  let cu : Fin (g+1) → Fin N := Fin.cases c0 rc
  have inj_of : ∀ (z : Fin N → ℕ) (i0 : Fin N) (r : Fin g → Fin N),
      (∀ t ∈ T, val C m {z i0} (m+t) = false) →
      (∀ l : Fin g, val C m {z (r l)} (m+l.val) = true) →
      Function.Injective (Fin.cases i0 r : Fin (g+1) → Fin N) := by
    intro z i0 r h0 hr
    have ne0 : ∀ l, r l ≠ i0 := by
      intro l e
      have := hr l
      rw [e, h0 _ (memT l)] at this
      exact Bool.false_ne_true this
    have rinj : Function.Injective r := by
      intro l l' e
      have h1 := reachOf _ l (hr l)
      have h2 := reachOf _ l' (hr l')
      rw [← e] at h2
      exact Fin.ext (root_uniq sys (memT l) (memT l') h1 h2)
    intro u v e
    induction u using Fin.cases with
    | zero =>
      induction v using Fin.cases with
      | zero => rfl
      | succ v => exact absurd (by simpa using e.symm) (ne0 v)
    | succ u =>
      induction v using Fin.cases with
      | zero => exact absurd (by simpa using e) (ne0 u)
      | succ v => rw [rinj (by simpa using e : r u = r v)]
  have auinj : Function.Injective au := inj_of x a0 ra na0.2 (fun l => (hra l).2)
  have cuinj : Function.Injective cu := inj_of y c0 rc nc0.2 (fun l => (hrc l).2)
  have auun : ∀ u, x (au u) ∉ tp := by
    intro u
    induction u using Fin.cases with
    | zero => exact na0.1
    | succ u => exact (hra u).1
  have cuun : ∀ u, y (cu u) ∉ tp := by
    intro u
    induction u using Fin.cases with
    | zero => exact nc0.1
    | succ u => exact (hrc u).1
  have gv : ∀ (u v : Fin (g+1)) (l : Fin g),
      val C m {x (au u), y (cu v)} (m+l.val) = decide (u = l.succ ∨ v = l.succ) := by
    intro u v l
    have side2 : ∀ (z : Fin N → ℕ) (i0 : Fin N) (r : Fin g → Fin N),
        (∀ t ∈ T, val C m {z i0} (m+t) = false) →
        (∀ l : Fin g, val C m {z (r l)} (m+l.val) = true) → ∀ u : Fin (g+1),
        val C m {z ((Fin.cases i0 r : Fin (g+1) → Fin N) u)} (m+l.val) = decide (u = l.succ) ∧
        (u ≠ l.succ → ¬ Reach C m (z ((Fin.cases i0 r : Fin (g+1) → Fin N) u)) (m+l.val)
          ∨ u = 0) := by
      intro z i0 r h0 hr u
      induction u using Fin.cases with
      | zero =>
        refine ⟨?_, fun _ => Or.inr rfl⟩
        simp only [Fin.cases_zero]
        rw [h0 _ (memT l)]
        simp [(Fin.succ_ne_zero l).symm]
      | succ u =>
        simp only [Fin.cases_succ, Fin.succ_inj]
        by_cases e : u = l
        · subst e
          exact ⟨by rw [hr]; simp, fun h => absurd rfl h⟩
        · have nr : ¬ Reach C m (z (r u)) (m+l.val) := fun h =>
            e (Fin.ext (root_uniq sys (memT u) (memT l) (reachOf _ u (hr u)) h))
          refine ⟨?_, fun _ => Or.inl nr⟩
          rw [drop_all F _ _ (wlt l) nr]; simp [e]
    have sx := (side2 x a0 ra na0.2 (fun l => (hra l).2) u).1
    have sy' := (side2 y c0 rc nc0.2 (fun l => (hrc l).2) v).1
    change val C m {x (au u)} (m+l.val) = _ at sx
    change val C m {y (cu v)} (m+l.val) = _ at sy'

    have hlc : l.val < c := by have := l.isLt; omega
    obtain ⟨p1, p2, hne, pa, pb, hv⟩ := forest_gate F l.val hlc
    have srcp : ∀ w, par C m w (m+l.val) → w < m := by
      intro w pw
      by_contra hc'
      have := par_lt C m hrb pw
      obtain ⟨t, rfl⟩ : ∃ t, w = m + t := ⟨w - m, by omega⟩
      have htT : t ∈ T := by rw [TR, mem_range]; omega
      exact root t htT _ pw
    have h1 := srcp _ pa
    have h2 := srcp _ pb
    have isparent : ∀ (w : ℕ), w < m → Reach C m w (m+l.val) → w = p1 ∨ w = p2 := by
      intro w hw r
      rcases r.cases_tail with h | ⟨d, rd, pd⟩
      · omega
      · have hd := srcp d pd
        have : w = d := by
          rcases rd.cases_tail with h | ⟨e, _, pe⟩
          · exact h.symm
          · obtain ⟨s, _, hs, _⟩ := pe
            omega
        subst this
        obtain ⟨s, hs, es, hin⟩ := pd
        have : s = l.val := by omega
        subst this
        obtain ⟨a', b', hab, _, _⟩ := F.two l.val hlc
        have m1 : p1 = a' ∨ p1 = b' := by
          obtain ⟨s', _, es', h'⟩ := pa
          have : s' = l.val := by omega
          subst this
          simpa [hab] using h'
        have m2 : p2 = a' ∨ p2 = b' := by
          obtain ⟨s', _, es', h'⟩ := pb
          have : s' = l.val := by omega
          subst this
          simpa [hab] using h'
        have m3 : w = a' ∨ w = b' := by simpa [hab] using hin
        omega
    have X1 := (hra l).2
    have Y1 := (hrc l).2
    have px := isparent _ (xlt _) (reachOf _ l X1)
    have py := isparent _ (ylt _) (reachOf _ l Y1)
    have hxy := xy (ra l) (rc l)
    have orgate : ∀ X, val C m X (m+l.val) = (val C m X p1 || val C m X p2) := by
      rcases hv with hv | hv
      · exfalso
        rw [hv, val_src C m _ _ h1, val_src C m _ _ h2] at X1
        simp only [Bool.and_eq_true, decide_eq_true_eq, mem_singleton] at X1
        exact hne (X1.1.trans X1.2.symm)
      · exact hv
    have e12 : ∀ X, val C m X (m+l.val) = decide (x (ra l) ∈ X ∨ y (rc l) ∈ X) := by
      intro X
      rw [orgate, val_src C m _ _ h1, val_src C m _ _ h2, Bool.decide_or]
      rcases px with e1 | e1 <;> rcases py with e2 | e2
      · exact absurd (e1.trans e2.symm) hxy
      · rw [e1, e2]
      · rw [e1, e2, Bool.or_comm]
      · exact absurd (e1.trans e2.symm) hxy
    rw [e12]
    rw [e12] at sx sy'
    have n1 : y (rc l) ≠ x (au u) := (xy _ _).symm
    have n2 : x (ra l) ≠ y (cu v) := xy _ _
    simp only [mem_singleton, n1, or_false] at sx
    simp only [mem_singleton, n2, false_or] at sy'
    rw [decide_eq_decide] at sx sy' ⊢
    simp only [mem_insert, mem_singleton, n1, n2, or_false, false_or]
    rw [sx, sy']
  have same : ∀ u v u' v' : Fin (g+1),
      (∀ l : Fin g, (u = l.succ ∨ v = l.succ) ↔ (u' = l.succ ∨ v' = l.succ)) →
      M (au u) (cu v) = M (au u') (cu v') := by
    intro u v u' v' h
    refine sys.sep _ _ _ _ (fun w hw _ => ?_) (fun t ht => ?_)
    · have e1 : w ≠ x (au u) := fun e => auun u (e ▸ hw)
      have e2 : w ≠ x (au u') := fun e => auun u' (e ▸ hw)
      have e3 : w ≠ y (cu v) := fun e => cuun v (e ▸ hw)
      have e4 : w ≠ y (cu v') := fun e => cuun v' (e ▸ hw)
      simp [e1, e2, e3, e4]
    · have htc := Tlt t ht
      have e := gv u v ⟨t, by omega⟩
      have e' := gv u' v' ⟨t, by omega⟩
      simp only at e e'
      rw [e, e', decide_eq_decide]
      exact h _
  have final := alg hq hqp (ι := Fin (g+1)) 0 (fun u => a (au u)) (fun u => b (cu u))
    (ha.comp auinj) (hb.comp cuinj) (fun u v => M (au u) (cu v)) (fun u v => hM _ _)
    (fun u v => same u v v u (fun l => or_comm))
    (fun u => same u u 0 u (fun l => by
      have : (0 : Fin (g+1)) ≠ l.succ := (Fin.succ_ne_zero l).symm
      simp [this]))
  rw [Fintype.card_fin] at final
  omega

lemma fold_flat (gs : List Gate) (w : List Bool) (h : ∀ g ∈ gs, ∀ i ∈ g.inputs, i < w.length) :
    ∀ l (hl : l < gs.length), (gs.foldl step w).getD (w.length + l) false
      = (gs[l]).op.eval ((gs[l]).inputs.map fun i => w.getD i false) := by
  intro l hl
  have h1 : ∀ i ∈ (gs[l]).inputs, i < w.length := h _ (List.getElem_mem hl)
  have := gate_val ⟨gs, 0⟩ w l hl (fun i hi => by have := h1 i hi; omega)
  rw [wires_eq] at this
  rw [this]
  congr 1
  exact List.map_congr_left (fun i hi => fold_getD _ _ _ (h1 i hi))

lemma card_good (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    Z p * Z q ≤ (univ.filter (fun v : V (p+q) => Q v = 0 ∧ Q (P p v) = 0)).card := by
  have prodsum : ∀ c : Fin (p+q) → ZMod 2,
      ∑ x : V (p+q), sg (∑ j, c j * ((x j).1 * (x j).2))
        = ∏ j, (if c j = 0 then (4:ℤ) else 2) := by
    intro c
    have sgsum : ∀ (s : Finset (Fin (p+q))) (f : Fin (p+q) → ZMod 2),
        sg (∑ j ∈ s, f j) = ∏ j ∈ s, sg (f j) := by
      intro s f
      induction s using Finset.induction with
      | empty => simp [sg_zero]
      | insert a s ha ih => rw [sum_insert ha, prod_insert ha, sg_add, ih]
    simp only [sgsum]
    rw [← Fintype.prod_sum (fun j (a : ZMod 2 × ZMod 2) => sg (c j * (a.1 * a.2)))]
    refine prod_congr rfl (fun j _ => ?_)
    generalize c j = t
    revert t; decide
  have h := four_count (n := p+q) Q (fun v => Q (P p v))
  have e1 : ∑ x : V (p+q), sg (Q x) = 2^p * 2^q := by
    have := prodsum (fun _ => 1)
    simp only [one_mul, one_ne_zero, if_false, prod_const, card_univ, Fintype.card_fin,
      pow_add] at this
    exact this
  have e2 : ∑ x : V (p+q), sg (Q (P p x)) = 2^p * 4^q := by
    have := prodsum (fun j => if j.val < p then 1 else 0)
    have a : ∀ x : V (p+q), (∑ j, (if j.val < p then (1:ZMod 2) else 0) * ((x j).1 * (x j).2))
        = Q (P p x) := by
      intro x
      refine sum_congr rfl (fun j _ => ?_)
      unfold P; split <;> simp
    simp only [a] at this
    rw [this, Fin.prod_univ_add]
    simp
  have e3 : ∑ x : V (p+q), sg (Q x + Q (P p x)) = 4^p * 2^q := by
    have := prodsum (fun j => if j.val < p then 0 else 1)
    have a : ∀ x : V (p+q), (∑ j, (if j.val < p then (0:ZMod 2) else 1) * ((x j).1 * (x j).2))
        = Q x + Q (P p x) := by
      intro x
      unfold Q
      rw [← sum_add_distrib]
      refine sum_congr rfl (fun j _ => ?_)
      unfold P; split
      · rw [zero_mul]; exact (two0 _).symm
      · simp
    simp only [a] at this
    rw [this, Fin.prod_univ_add]
    simp
  rw [e1, e2, e3, pow_add, pow4, pow4] at h
  have hz := Z_prod p q hp hq
  have : ((Z p * Z q : ℕ) : ℤ) ≤
      ((univ.filter (fun v : V (p+q) => Q v = 0 ∧ Q (P p v) = 0)).card : ℤ) := by
    have e : (((2:ℤ)^p)^2 + 2^p) * (((2:ℤ)^q)^2 + 2^q)
        = ((2:ℤ)^p)^2 * ((2:ℤ)^q)^2 + 2^p * 2^q + 2^p * ((2:ℤ)^q)^2 + ((2:ℤ)^p)^2 * 2^q := by
      ring
    omega
  exact_mod_cast this

lemma upper (p q : ℕ) (hq : 0 < q) (hqp : q ≤ p) (N : ℕ)
    (M : Fin N → Fin N → ZMod 2) (a b : Fin N → V (p+q))
    (ha : Function.Bijective a) (hb : Function.Bijective b)
    (hM : ∀ i j, M i j = Q (a i) + Q (P p (b j)) + B (a i) (b j))
    (g k : ℕ) (hgk : g + k + 2 = 2*N) (hg : g < Z p * Z q) :
    ∃ (C : Circuit) (tap : Fin k → ℕ) (L : (Fin k → Bool) → Bool),
      C.gates.length ≤ g ∧ PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (N+N) C ∧
      (∀ i, tap i < N+N+C.gates.length) ∧
      ∀ i j, L (fun z => val C (N+N) {i.val, N + j.val} (tap z)) = decide (M i j = 1) := by
  classical
  have hp : 0 < p := by omega
  set Ω := univ.filter (fun v : V (p+q) => Q v = 0 ∧ Q (P p v) = 0) with hΩ
  have h0 : (0 : V (p+q)) ∈ Ω := by simp [hΩ, Q_zero, P_zero]
  have hcard : g ≤ (Ω.erase 0).card := by
    rw [card_erase_of_mem h0]
    have := card_good p q hp hq
    rw [← hΩ] at this
    omega
  obtain ⟨W, hW, hWc⟩ := exists_subset_card_eq hcard
  let e : Fin g ≃ W := (finCongr hWc.symm).trans W.equivFin.symm
  let f : Fin (g+1) → V (p+q) := Fin.cases 0 (fun l => (e l).val)
  have finj : Function.Injective f := by
    have ne0 : ∀ l, (e l).val ≠ 0 := fun l => (mem_erase.1 (hW (e l).2)).1
    intro u v h
    induction u using Fin.cases with
    | zero =>
      induction v using Fin.cases with
      | zero => rfl
      | succ v => exact absurd (by simpa [f] using h.symm) (ne0 v)
    | succ u =>
      induction v using Fin.cases with
      | zero => exact absurd (by simpa [f] using h) (ne0 u)
      | succ v =>
        have : e u = e v := Subtype.ext (by simpa [f] using h)
        rw [e.injective this]
  have fΩ : ∀ u, Q (f u) = 0 ∧ Q (P p (f u)) = 0 := by
    intro u
    have : f u ∈ Ω := by
      induction u using Fin.cases with
      | zero => exact h0
      | succ u => exact (mem_erase.1 (hW (e u).2)).2
    exact (mem_filter.1 this).2
  choose au hau using fun u => ha.2 (f u)
  choose cu hcu using fun u => hb.2 (f u)
  have auinj : Function.Injective au := fun u v h => finj (by rw [← hau u, ← hau v, h])
  have cuinj : Function.Injective cu := fun u v h => finj (by rw [← hcu u, ← hcu v, h])
  have Mf : ∀ u v, M (au u) (cu v) = B (f u) (f v) := by
    intro u v
    rw [hM, hau, hcu, (fΩ u).1, (fΩ v).2]; simp
  have f0 : f 0 = 0 := rfl
  set gs : List Gate := List.ofFn (fun l : Fin g =>
    ⟨GateOp.or, [(au l.succ).val, N + (cu l.succ).val]⟩) with hgs
  set C : Circuit := ⟨gs, 0⟩ with hC
  have glen : C.gates.length = g := by simp [hC, hgs]
  have gin : ∀ gt ∈ gs, ∀ i ∈ gt.inputs, i < N+N := by
    intro gt hgt i hi
    rw [hgs, List.mem_ofFn] at hgt
    obtain ⟨l, rfl⟩ := hgt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    have := (au l.succ).isLt
    have := (cu l.succ).isLt
    omega
  have gval : ∀ (i j : Fin N) (l : Fin g), val C (N+N) {i.val, N + j.val} (N+N+l.val)
      = decide (au l.succ = i ∨ cu l.succ = j) := by
    intro i j l
    have hlen : (inp (N+N) {i.val, N + j.val}).length = N+N := by simp [inp]
    have := fold_flat gs (inp (N+N) {i.val, N + j.val}) (by rw [hlen]; exact gin) l.val
      (by simp [hgs])
    rw [hlen] at this
    unfold val
    rw [wires_eq]
    change (gs.foldl step _).getD _ _ = _
    rw [this]
    have src : ∀ w, w < N+N → (inp (N+N) {i.val, N + j.val}).getD w false
        = decide (w ∈ ({i.val, N + j.val} : Finset ℕ)) := by
      intro w hw
      simp [inp, hw]
    have h1 := (au l.succ).isLt
    have h2 := (cu l.succ).isLt
    have h3 := i.isLt
    simp only [hgs, List.getElem_ofFn, List.map_cons, List.map_nil, GateOp.eval,
      List.any_cons, List.any_nil, id, Bool.or_false, Fin.eta]
    rw [src _ (by omega), src _ (by omega), ← Bool.decide_or, decide_eq_decide]
    simp only [mem_insert, mem_singleton, Fin.ext_iff]
    omega
  set I := univ.image au with hI
  set J := univ.image cu with hJ
  set S : Finset ℕ := (Iᶜ.image (fun i => i.val) ∪ Jᶜ.image (fun j => N + j.val))
    ∪ (range g).image (fun l => N+N+l) with hS
  have Scard : S.card = k := by
    have d1 : Disjoint (Iᶜ.image (fun i => i.val)) (Jᶜ.image (fun j => N + j.val)) := by
      rw [disjoint_left]
      intro w h1 h2
      obtain ⟨i, _, rfl⟩ := mem_image.1 h1
      obtain ⟨j, _, h⟩ := mem_image.1 h2
      have := i.isLt; omega
    have d2 : Disjoint (Iᶜ.image (fun i => i.val) ∪ Jᶜ.image (fun j => N + j.val))
        ((range g).image (fun l => N+N+l)) := by
      rw [disjoint_left]
      intro w h1 h2
      obtain ⟨l, _, rfl⟩ := mem_image.1 h2
      rcases mem_union.1 h1 with h | h <;> obtain ⟨i, _, h⟩ := mem_image.1 h <;>
        have := i.isLt <;> omega
    rw [hS, card_union_of_disjoint d2, card_union_of_disjoint d1,
      card_image_of_injective _ Fin.val_injective,
      card_image_of_injective _ (fun x y h => Fin.ext (by simpa using h)),
      card_image_of_injective _ (add_right_injective (N+N)), card_range,
      card_compl, card_compl, hI, hJ, card_image_of_injective _ auinj,
      card_image_of_injective _ cuinj, card_univ, Fintype.card_fin, Fintype.card_fin]
    have : g + 1 ≤ N := by
      have := Fintype.card_le_of_injective _ auinj
      simpa using this
    omega
  let tap : Fin k → ℕ := fun z => (S.equivFin.symm (finCongr Scard.symm z)).val
  have tapS : ∀ z, tap z ∈ S := fun z => (S.equivFin.symm (finCongr Scard.symm z)).2
  have tapsurj : ∀ w ∈ S, ∃ z, tap z = w := by
    intro w hw
    refine ⟨finCongr Scard (S.equivFin ⟨w, hw⟩), ?_⟩
    simp [tap]
  let sig : Fin N → Fin N → (Fin k → Bool) := fun i j z =>
    val C (N+N) {i.val, N + j.val} (tap z)
  have key : ∀ i j i' j', sig i j = sig i' j' → M i j = M i' j' := by
    intro i j i' j' h
    have hw : ∀ w ∈ S, val C (N+N) {i.val, N + j.val} w = val C (N+N) {i'.val, N + j'.val} w := by
      intro w hw
      obtain ⟨z, rfl⟩ := tapsurj w hw
      exact congrFun h z
    have rowt : ∀ r : Fin N, r ∉ I → (r = i ↔ r = i') := by
      intro r hr
      have := hw r.val (mem_union_left _ (mem_union_left _
        (mem_image_of_mem _ (mem_compl.2 hr))))
      have hr' : r.val < N+N := by have := r.isLt; omega
      rw [val_src C (N+N) {i.val, N + j.val} r.val hr',
        val_src C (N+N) {i'.val, N + j'.val} r.val hr', decide_eq_decide] at this
      have b1 := r.isLt
      simp only [mem_insert, mem_singleton, Fin.ext_iff] at this ⊢
      omega
    have colt : ∀ s : Fin N, s ∉ J → (s = j ↔ s = j') := by
      intro s hs
      have := hw (N + s.val) (mem_union_left _ (mem_union_right _
        (mem_image_of_mem (fun j : Fin N => N + j.val) (mem_compl.2 hs))))
      have hs' : N + s.val < N+N := by have := s.isLt; omega
      rw [val_src C (N+N) {i.val, N + j.val} _ hs',
        val_src C (N+N) {i'.val, N + j'.val} _ hs', decide_eq_decide] at this
      have b1 := s.isLt
      have b2 := i.isLt
      have b3 := i'.isLt
      simp only [mem_insert, mem_singleton, Fin.ext_iff] at this ⊢
      omega
    have gt : ∀ l : Fin g, (au l.succ = i ∨ cu l.succ = j) ↔ (au l.succ = i' ∨ cu l.succ = j') := by
      intro l
      have := hw (N+N+l.val) (mem_union_right _ (mem_image_of_mem _ (mem_range.2 l.isLt)))
      rwa [gval, gval, decide_eq_decide] at this
    have rows : (i = i' ∧ i ∉ I) ∨ (∃ u u', au u = i ∧ au u' = i') := by
      by_cases hi : i ∈ I
      · by_cases hi' : i' ∈ I
        · obtain ⟨u, _, hu⟩ := mem_image.1 hi
          obtain ⟨u', _, hu'⟩ := mem_image.1 hi'
          exact Or.inr ⟨u, u', hu, hu'⟩
        · have := (rowt i' hi').2 rfl
          exact absurd (this ▸ hi) hi'
      · exact Or.inl ⟨((rowt i hi).1 rfl), hi⟩
    have cols : (j = j' ∧ j ∉ J) ∨ (∃ v v', cu v = j ∧ cu v' = j') := by
      by_cases hj : j ∈ J
      · by_cases hj' : j' ∈ J
        · obtain ⟨v, _, hv⟩ := mem_image.1 hj
          obtain ⟨v', _, hv'⟩ := mem_image.1 hj'
          exact Or.inr ⟨v, v', hv, hv'⟩
        · have := (colt j' hj').2 rfl
          exact absurd (this ▸ hj) hj'
      · exact Or.inl ⟨((colt j hj).1 rfl), hj⟩
    have single : ∀ v v' : Fin (g+1), (∀ l : Fin g, v = l.succ ↔ v' = l.succ) → v = v' := by
      intro v v' h
      induction v using Fin.cases with
      | zero =>
        induction v' using Fin.cases with
        | zero => rfl
        | succ v' => exact absurd ((h v').2 rfl).symm (Fin.succ_ne_zero _)
      | succ v => exact ((h v).1 rfl).symm
    rcases rows with ⟨ei, hi⟩ | ⟨u, u', hu, hu'⟩ <;> rcases cols with ⟨ej, hj⟩ | ⟨v, v', hv, hv'⟩
    · rw [ei, ej]
    · subst ei hv hv'
      have : v = v' := single v v' (fun l => by
        have n : au l.succ ≠ i := fun h => hi (h ▸ mem_image_of_mem _ (mem_univ _))
        have := gt l
        simp only [n, false_or, cuinj.eq_iff] at this
        rw [eq_comm, this, eq_comm])
      rw [this]
    · subst ej hu hu'
      have : u = u' := single u u' (fun l => by
        have n : cu l.succ ≠ j := fun h => hj (h ▸ mem_image_of_mem _ (mem_univ _))
        have := gt l
        simp only [n, or_false, auinj.eq_iff] at this
        rw [eq_comm, this, eq_comm])
      rw [this]
    · subst hu hu' hv hv'
      simp only [auinj.eq_iff, cuinj.eq_iff] at gt
      have gt' : ∀ w : Fin (g+1), w ≠ 0 → ((w = u ∨ w = v) ↔ (w = u' ∨ w = v')) := by
        intro w hw
        obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hw
        have := gt l
        simp only [eq_comm] at this ⊢
        exact this
      have zero_of : ∀ u v u' v' : Fin (g+1),
          (∀ w : Fin (g+1), w ≠ 0 → ((w = u ∨ w = v) ↔ (w = u' ∨ w = v'))) →
          (u = v ∨ u = 0 ∨ v = 0) → B (f u') (f v') = 0 := by
        intro u v u' v' h hd
        by_cases h1 : u' = 0
        · rw [h1, f0, B_zero_left]
        by_cases h2 : v' = 0
        · rw [h2, f0, B_zero_right]
        have a := (h u' h1).2 (Or.inl rfl)
        have b := (h v' h2).2 (Or.inr rfl)
        have : u' = v' := by
          rcases hd with hd | hd | hd
          · rw [← hd, or_self] at a b; rw [a, b]
          · rw [hd] at a b
            rw [a.resolve_left h1, b.resolve_left h2]
          · rw [hd] at a b
            rw [a.resolve_right h1, b.resolve_right h2]
        rw [this, B_self]
      have zz : ∀ u v : Fin (g+1), (u = v ∨ u = 0 ∨ v = 0) → B (f u) (f v) = 0 := by
        intro u v h
        exact zero_of u v u v (fun _ _ => Iff.rfl) h
      rw [Mf, Mf]
      by_cases hd : u = v ∨ u = 0 ∨ v = 0
      · rw [zz u v hd, zero_of u v u' v' gt' hd]
      by_cases hd' : u' = v' ∨ u' = 0 ∨ v' = 0
      · rw [zz u' v' hd', zero_of u' v' u v (fun w hw => (gt' w hw).symm) hd']
      push Not at hd hd'
      obtain ⟨n1, n2, n3⟩ := hd
      have a := (gt' u n2).1 (Or.inl rfl)
      have b := (gt' v n3).1 (Or.inr rfl)
      rcases a with a | a <;> rcases b with b | b
      · exact absurd (a.trans b.symm) n1
      · rw [a, b]
      · rw [a, b, B_comm]
      · exact absurd (a.trans b.symm) n1
  refine ⟨C, tap, fun z => decide (∃ i j, sig i j = z ∧ M i j = 1), le_of_eq glen, ?_, ?_, ?_, ?_⟩
  · intro gt hgt
    change gt ∈ gs at hgt
    rw [hgs, List.mem_ofFn] at hgt
    obtain ⟨l, rfl⟩ := hgt
    simp
  · intro l hl i hi
    have hl' : l < gs.length := hl
    have e : PEqualNP.MetaComplexity.NestedCover.gateAt C l = gs[l] :=
      List.getD_eq_getElem _ _ hl'
    rw [e] at hi
    have := gin _ (List.getElem_mem hl') i hi
    omega
  · intro z
    rw [glen]
    rcases mem_union.1 (tapS z) with h | h
    · rcases mem_union.1 h with h | h <;> obtain ⟨i, _, h⟩ := mem_image.1 h <;>
        have := i.isLt <;> omega
    · obtain ⟨l, hl, h⟩ := mem_image.1 h
      rw [mem_range] at hl
      omega
  · intro i j
    change decide (∃ i' j', sig i' j' = sig i j ∧ M i' j' = 1) = decide (M i j = 1)
    rw [decide_eq_decide]
    constructor
    · rintro ⟨i', j', h, hm⟩
      rwa [key _ _ _ _ h] at hm
    · exact fun h => ⟨i, j, rfl, h⟩

def xg : List (ℕ × ℕ) → ℕ → ℕ → List Gate
  | [], _, _ => []
  | t :: T, base, acc =>
    [⟨GateOp.and, [t.1, t.2]⟩, ⟨GateOp.or, [acc, base]⟩, ⟨GateOp.and, [acc, base]⟩,
      ⟨GateOp.not, [base+2]⟩, ⟨GateOp.and, [base+1, base+3]⟩] ++ xg T (base+5) (base+4)

def xo : List (ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | _ :: T, base, _ => xo T (base+5) (base+4)

lemma xg_len (T : List (ℕ × ℕ)) (base acc : ℕ) : (xg T base acc).length = 5 * T.length := by
  induction T generalizing base acc with
  | nil => rfl
  | cons t T ih => simp [xg, ih]; omega

lemma xg_fan (T : List (ℕ × ℕ)) (base acc : ℕ) : ∀ g ∈ xg T base acc,
    g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  induction T generalizing base acc with
  | nil => simp [xg]
  | cons t T ih =>
    intro g hg
    rw [xg, List.mem_append] at hg
    rcases hg with hg | hg
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
    · exact ih _ _ g hg

lemma step_len (w : List Bool) (g : Gate) : (step w g).length = w.length + 1 := by simp [step]
lemma step_old (w : List Bool) (g : Gate) (i : ℕ) (h : i < w.length) :
    (step w g).getD i false = w.getD i false := by
  unfold step; rw [List.getD_append _ _ _ _ h]
lemma step_new (w : List Bool) (g : Gate) (i : ℕ) (h : i = w.length) :
    (step w g).getD i false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  unfold step; rw [h, List.getD_append_right _ _ _ _ le_rfl]; simp

lemma xg_val (x0 : ℕ → Bool) (D : ℕ) (T : List (ℕ × ℕ)) (w : List Bool) (acc : ℕ) (v : Bool)
    (hacc : acc < w.length) (hv : w.getD acc false = v)
    (hT : ∀ t ∈ T, t.1 < D ∧ t.2 < D) (hD : D ≤ w.length)
    (hx : ∀ i < D, w.getD i false = x0 i) :
    ((xg T w.length acc).foldl step w).getD (xo T w.length acc) false
      = T.foldl (fun v t => xor v (x0 t.1 && x0 t.2)) v := by
  induction T generalizing w acc v with
  | nil => simpa [xg, xo] using hv
  | cons t T ih =>
    have ht := hT t (by simp)
    have h1 : t.1 < w.length := by omega
    have h2 : t.2 < w.length := by omega
    set w1 := step w ⟨GateOp.and, [t.1, t.2]⟩ with hw1
    set w2 := step w1 ⟨GateOp.or, [acc, w.length]⟩ with hw2
    set w3 := step w2 ⟨GateOp.and, [acc, w.length]⟩ with hw3
    set w4 := step w3 ⟨GateOp.not, [w.length+2]⟩ with hw4
    set w5 := step w4 ⟨GateOp.and, [w.length+1, w.length+3]⟩ with hw5
    have l1 : w1.length = w.length + 1 := step_len _ _
    have l2 : w2.length = w.length + 2 := by rw [hw2, step_len, l1]
    have l3 : w3.length = w.length + 3 := by rw [hw3, step_len, l2]
    have l4 : w4.length = w.length + 4 := by rw [hw4, step_len, l3]
    have l5 : w5.length = w.length + 5 := by rw [hw5, step_len, l4]
    have old : ∀ i < w.length, w5.getD i false = w.getD i false := by
      intro i hi
      rw [hw5, step_old _ _ _ (by omega), hw4, step_old _ _ _ (by omega), hw3,
        step_old _ _ _ (by omega), hw2, step_old _ _ _ (by omega), hw1, step_old _ _ _ hi]
    have a1 : w1.getD w.length false = (x0 t.1 && x0 t.2) := by
      rw [hw1, step_new _ _ _ rfl]
      simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id,
        Bool.and_true]
      rw [hx _ ht.1, hx _ ht.2]
    have a1acc : w1.getD acc false = v := by rw [hw1, step_old _ _ _ hacc, hv]
    have a2 : w2.getD (w.length+1) false = (v || (x0 t.1 && x0 t.2)) := by
      rw [hw2, step_new _ _ _ l1.symm]
      simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id,
        Bool.or_false]
      rw [a1, a1acc]
    have a3 : w3.getD (w.length+2) false = (v && (x0 t.1 && x0 t.2)) := by
      rw [hw3, step_new _ _ _ l2.symm]
      simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id,
        Bool.and_true]
      have e1 : w2.getD acc false = v := by rw [hw2, step_old w1 _ acc (by omega), a1acc]
      have e2 : w2.getD w.length false = (x0 t.1 && x0 t.2) := by
        rw [hw2, step_old w1 _ w.length (by omega), a1]
      rw [e1, e2]
    have a4 : w4.getD (w.length+3) false = !(v && (x0 t.1 && x0 t.2)) := by
      rw [hw4, step_new _ _ _ l3.symm]
      simp only [List.map_cons, List.map_nil, GateOp.eval, List.headD_cons]
      rw [a3]
    have a5 : w5.getD (w.length+4) false = xor v (x0 t.1 && x0 t.2) := by
      rw [hw5, step_new _ _ _ l4.symm]
      simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id,
        Bool.and_true]
      rw [a4, hw4, step_old _ _ _ (by omega), hw3, step_old _ _ _ (by omega), a2]
      cases v <;> cases (x0 t.1 && x0 t.2) <;> rfl
    have e : (xg (t :: T) w.length acc).foldl step w
        = (xg T w5.length (w.length+4)).foldl step w5 := by
      rw [xg, List.foldl_append, l5]
      rfl
    have e' : xo (t :: T) w.length acc = xo T w5.length (w.length+4) := by rw [xo, l5]
    rw [e, e', List.foldl_cons]
    exact ih w5 (w.length+4) _ (by omega) a5 (fun s hs => hT s (by simp [hs])) (by omega)
      (fun i hi => by rw [old i (by omega), hx i hi])

lemma xor_fold {α} (f : α → Bool) (l : List α) (v : Bool) :
    l.foldl (fun v t => xor v (f t)) v = xor v (decide (l.countP f % 2 = 1)) := by
  induction l generalizing v with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, List.countP_cons]
    cases h : f a
    · simp
    · have : decide ((l.countP f + 1) % 2 = 1) = !decide (l.countP f % 2 = 1) := by
        rcases Nat.mod_two_eq_zero_or_one (l.countP f) with h | h
        · have : (l.countP f + 1) % 2 = 1 := by omega
          simp [h, this]
        · have : (l.countP f + 1) % 2 = 0 := by omega
          simp [h, this]
      simp only [if_true, this]
      cases v <;> cases decide (l.countP f % 2 = 1) <;> rfl

lemma circ (n : ℕ) (T : List (ℕ × ℕ)) (hT : ∀ t ∈ T, t.1 < n ∧ t.2 < n) (hne : 0 < T.length)
    (f : (Fin n → Bool) → Bool)
    (hf : ∀ x : Fin n → Bool, f x = decide (T.countP
      (fun t => (List.ofFn x).getD t.1 false && (List.ofFn x).getD t.2 false) % 2 = 1)) :
    PEqualNP.MetaComplexity.HasCircuitSize n f (5 * T.length - 4) := by
  obtain ⟨h, tl, rfl⟩ := List.exists_cons_of_length_pos hne
  refine ⟨⟨⟨GateOp.and, [h.1, h.2]⟩ :: xg tl (n+1) n, xo tl (n+1) n⟩, ?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · simp
    · exact xg_fan _ _ _ g hg
  · simp [Circuit.size, xg_len]; omega
  · intro x
    have hh := hT h (by simp)
    set w := step (List.ofFn x) ⟨GateOp.and, [h.1, h.2]⟩ with hw
    have lw : w.length = n+1 := by rw [hw, step_len, List.length_ofFn]
    set x0 : ℕ → Bool := fun i => (List.ofFn x).getD i false with hx0
    have a0 : w.getD n false = (x0 h.1 && x0 h.2) := by
      rw [hw, step_new _ _ _ List.length_ofFn.symm]
      simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id,
        Bool.and_true, hx0]
    have key := xg_val x0 n tl w n _ (by omega) a0 (fun t ht => hT t (by simp [ht])) (by omega)
      (fun i hi => by rw [hw, step_old _ _ _ (by simpa using hi)])
    rw [lw] at key
    change ((xg tl (n+1) n).foldl step w).getD (xo tl (n+1) n) false = f x
    rw [key, hf]
    have := xor_fold (fun t : ℕ × ℕ => x0 t.1 && x0 t.2) (h :: tl) false
    rw [List.foldl_cons, Bool.false_xor, Bool.false_xor] at this
    exact this

lemma tbit {n : ℕ} (x : Fin n → Bool) :
    PEqualNP.MetaComplexity.tableIndex x < 2^n ∧
    ∀ i : Fin n, (PEqualNP.MetaComplexity.tableIndex x).testBit i.val = x i := by
  have e : PEqualNP.MetaComplexity.tableIndex x = Nat.ofBits x := by
    unfold PEqualNP.MetaComplexity.tableIndex
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_succ, Nat.ofBits_succ]
      have := ih (x ∘ Fin.succ)
      rw [← this, mul_sum]
      have h2 : ∀ i : Fin n, (if x i.succ = true then 2^(i.succ : ℕ) else 0)
          = 2 * (if (x ∘ Fin.succ) i = true then 2^(i:ℕ) else 0) := by
        intro i
        simp only [Function.comp, Fin.val_succ, pow_succ]
        split <;> ring
      simp only [h2]
      rw [add_comm]
      congr 1
      cases x 0 <;> simp
  rw [e]
  refine ⟨Nat.ofBits_lt_two_pow x, fun i => ?_⟩
  rw [Nat.testBit_ofBits]
  simp

lemma parity (m : ℕ) (f : ℕ → Bool) :
    (((List.range m).countP f : ℕ) : ZMod 2) = ∑ j ∈ range m, if f j then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.countP_append, Nat.cast_add, ih, sum_range_succ]
    congr 1
    cases h : f m <;> simp [h]

lemma dec_par (c : ℕ) : decide (c % 2 = 1) = decide ((c : ZMod 2) = 1) := by
  rw [decide_eq_decide, ← Nat.odd_iff, ZMod.natCast_eq_one_iff_odd]

lemma bit_and (x y s t : ℕ) : (if (x.testBit s && y.testBit t) then (1:ZMod 2) else 0)
    = bit x s * bit y t := by
  unfold bit
  cases x.testBit s <;> cases y.testBit t <;> simp

lemma sum_two (n : ℕ) (f : ℕ → ZMod 2) :
    ∑ j ∈ range (2*n), f j = ∑ j ∈ range n, (f (2*j) + f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih, add_assoc]

lemma A_eq (p q : ℕ) (i j : Fin (2^(2*(p+q)))) :
    xor (decide (((List.range (2*(p+q))).countP
          (fun t => i.val.testBit t && j.val.testBit t)) % 2 = 1))
      (xor (decide (((List.range (p+q)).countP
          (fun t => i.val.testBit (2*t) && i.val.testBit (2*t+1))) % 2 = 1))
        (decide (((List.range p).countP
          (fun t => j.val.testBit (2*t) && j.val.testBit (2*t+1))) % 2 = 1)))
      = decide (MM p q i j = 1) := by
  have h1 : (((List.range (2*(p+q))).countP
      (fun t => i.val.testBit t && j.val.testBit t) : ℕ) : ZMod 2)
      = B (enc (p+q) i) (sw (enc (p+q) j)) := by
    rw [parity, sum_two]
    unfold B
    rw [Finset.sum_range]
    refine sum_congr rfl (fun t _ => ?_)
    simp only [bit_and, enc, sw, Prod.swap_prod_mk]
  have h2 : (((List.range (p+q)).countP
      (fun t => i.val.testBit (2*t) && i.val.testBit (2*t+1)) : ℕ) : ZMod 2)
      = Q (enc (p+q) i) := by
    rw [parity]
    unfold Q
    rw [Finset.sum_range]
    refine sum_congr rfl (fun t _ => ?_)
    simp only [bit_and, enc]
  have h3 : (((List.range p).countP
      (fun t => j.val.testBit (2*t) && j.val.testBit (2*t+1)) : ℕ) : ZMod 2)
      = Q (P p (sw (enc (p+q) j))) := by
    rw [parity]
    unfold Q
    rw [Finset.sum_range, Fin.sum_univ_add]
    have z : ∀ t : Fin q, (P p (sw (enc (p+q) j)) (Fin.natAdd p t)) = 0 := by
      intro t; simp [P]
    have z' : ∑ t : Fin q, (P p (sw (enc (p+q) j)) (Fin.natAdd p t)).1
        * (P p (sw (enc (p+q) j)) (Fin.natAdd p t)).2 = 0 :=
      sum_eq_zero (fun t _ => by rw [z t]; exact mul_zero _)
    rw [z', add_zero]
    refine Fintype.sum_congr _ _ (fun t => ?_)
    have e : P p (sw (enc (p+q) j)) (Fin.castAdd q t)
        = (bit j.val (2*t.val+1), bit j.val (2*t.val)) := by
      simp [P, sw, enc, t.isLt]
    rw [e, bit_and]
    exact mul_comm _ _
  rw [dec_par, dec_par, dec_par, h1, h2, h3]
  unfold MM
  generalize B (enc (p+q) i) (sw (enc (p+q) j)) = u
  generalize Q (enc (p+q) i) = v
  generalize Q (P p (sw (enc (p+q) j))) = w
  revert u v w; decide

end PEqualNP.Outside.L_lib_2769

open PEqualNP.Outside.L_lib_2769 in
set_option maxHeartbeats 1000000 in

theorem PEqualNP.Outside.L_lib_2769 : (
  ∀ p q : ℕ, 0 < q → q ≤ p →
    let d := 2*(p+q)
    let N := 2^d
    let Z := fun (m : ℕ) => (4^m+2^m)/2
    let quad := fun (m x : ℕ) => decide (
      ((List.range m).countP (fun j => x.testBit (2*j) && x.testBit (2*j+1))) % 2 = 1)
    let dot := fun (x y : ℕ) => decide (
      ((List.range d).countP (fun j => x.testBit j && y.testBit j)) % 2 = 1)
    let A := fun (i j : Fin N) => xor (dot i.val j.val) (xor (quad (p+q) i.val) (quad p j.val))
    PEqualNP.MetaComplexity.HasCircuitSize (d+d) (PEqualNP.Represents.adjFun A)
      (5*(4*p+3*q)-4) ∧
    ∀ g k : ℕ, 0 < k → g+k+2 = 2*N →
      ((∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin k → ℕ)
          (L : (Fin k → Bool) → Bool),
        C.size ≤ g ∧ PEqualNP.MetaComplexity.Monotone2 C ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (N+N) C ∧
        (∀ i, tap i < N+N+C.size) ∧
        ∀ i j, L (fun z => (C.wires (PEqualNP.Represents.oneEach i j)).getD (tap z) false) = A i j)
        ↔ g < Z p * Z q)
  ) := by
  intro p q hq hqp d N Zf quad dot A
  have hA : ∀ i j : Fin N, A i j = decide (MM p q i j = 1) := fun i j => A_eq p q i j
  constructor
  · set T : List (ℕ × ℕ) := (List.range d).map (fun t => (t, d+t))
      ++ ((List.range (p+q)).map (fun t => (2*t, 2*t+1))
      ++ (List.range p).map (fun t => (d+2*t, d+2*t+1))) with hT
    have hlen : T.length = 4*p+3*q := by
      simp [hT, d]; omega
    rw [← hlen]
    refine circ (d+d) T ?_ (by omega) _ ?_
    · intro t ht
      simp only [hT, List.mem_append, List.mem_map, List.mem_range] at ht
      rcases ht with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;>
        constructor <;> simp only [d] at * <;> omega
    · intro x
      set x0 : ℕ → Bool := fun i => (List.ofFn x).getD i false with hx0
      have t1 := tbit (fun i : Fin d => x (Fin.castAdd d i))
      have t2 := tbit (fun i : Fin d => x (Fin.natAdd d i))
      unfold PEqualNP.Represents.adjFun
      set a := PEqualNP.MetaComplexity.tableIndex (fun i : Fin d => x (Fin.castAdd d i)) with ha
      set b := PEqualNP.MetaComplexity.tableIndex (fun i : Fin d => x (Fin.natAdd d i)) with hb
      have va : (Fin.ofNat (2^d) a).val = a := by
        rw [Fin.val_ofNat, Nat.mod_eq_of_lt t1.1]
      have vb : (Fin.ofNat (2^d) b).val = b := by
        rw [Fin.val_ofNat, Nat.mod_eq_of_lt t2.1]
      have ba : ∀ t < d, a.testBit t = x0 t := by
        intro t ht
        rw [t1.2 ⟨t, ht⟩]
        have : t < d + d := by omega
        simp [hx0, this, Fin.castAdd, Fin.castLE]
      have bb : ∀ t < d, b.testBit t = x0 (d+t) := by
        intro t ht
        rw [t2.2 ⟨t, ht⟩]
        have : d + t < d + d := by omega
        simp [hx0, this, Fin.natAdd]
      simp only [A, dot, quad, va, vb]
      have c1 : (List.range d).countP (fun t => a.testBit t && b.testBit t)
          = ((List.range d).map (fun t => (t, d+t))).countP (fun t => x0 t.1 && x0 t.2) := by
        rw [List.countP_map]
        refine List.countP_congr (fun t ht => ?_)
        rw [List.mem_range] at ht
        simp only [Function.comp, ba t ht, bb t ht]
      have c2 : (List.range (p+q)).countP (fun t => a.testBit (2*t) && a.testBit (2*t+1))
          = ((List.range (p+q)).map (fun t => (2*t, 2*t+1))).countP
              (fun t => x0 t.1 && x0 t.2) := by
        rw [List.countP_map]
        refine List.countP_congr (fun t ht => ?_)
        rw [List.mem_range] at ht
        simp only [Function.comp, ba (2*t) (by simp only [d]; omega),
          ba (2*t+1) (by simp only [d]; omega)]
      have c3 : (List.range p).countP (fun t => b.testBit (2*t) && b.testBit (2*t+1))
          = ((List.range p).map (fun t => (d+2*t, d+2*t+1))).countP
              (fun t => x0 t.1 && x0 t.2) := by
        rw [List.countP_map]
        refine List.countP_congr (fun t ht => ?_)
        rw [List.mem_range] at ht
        simp only [Function.comp, bb (2*t) (by simp only [d]; omega),
          bb (2*t+1) (by simp only [d]; omega), add_assoc]
      rw [c1, c2, c3]
      have e := xor_fold (fun t : ℕ × ℕ => x0 t.1 && x0 t.2) T false
      rw [Bool.false_xor] at e
      change _ = decide (T.countP (fun t => x0 t.1 && x0 t.2) % 2 = 1)
      rw [← e, hT, List.foldl_append, List.foldl_append, xor_fold, xor_fold, xor_fold,
        Bool.false_xor, Bool.xor_assoc]
  · intro g k hk hgk
    have hM : ∀ i j : Fin N, MM p q i j = Q (enc (p+q) i) + Q (P p (sw (enc (p+q) j)))
        + B (enc (p+q) i) (sw (enc (p+q) j)) := fun _ _ => rfl
    constructor
    · rintro ⟨C, tap, L, h1, h2, h3, _, h5⟩
      refine lower p q hq hqp N rfl (MM p q) (enc (p+q)) (fun j => sw (enc (p+q) j))
        (enc_bij _).1 (sw_bij p q).1 hM (MM_row p q) (MM_col p q) g k hgk C tap L h1 h2 h3 ?_
      intro i j
      rw [← hA, ← h5 i j, oneEach_eq]
      rfl
    · intro hg
      obtain ⟨C, tap, L, h1, h2, h3, h4, h5⟩ := upper p q hq hqp N (MM p q) (enc (p+q))
        (fun j => sw (enc (p+q) j)) (enc_bij _) (sw_bij p q) hM g k hgk hg
      refine ⟨C, tap, L, h1, h2, h3, h4, fun i j => ?_⟩
      rw [hA, ← h5 i j, oneEach_eq]
      rfl
