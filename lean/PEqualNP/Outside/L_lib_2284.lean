import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2284_aux

open Finset

def sign (b : Bool) : ℤ := if b then -1 else 1

theorem sign_ne (b : Bool) : sign b ≠ 0 := by cases b <;> decide
theorem sign_mul (a b : Bool) : sign (Bool.xor a b) = sign a * sign b := by cases a <;> cases b <;> decide
theorem sign_square (b : Bool) : sign b ^ 2 = 1 := by cases b <;> decide
theorem sign_neg (b : Bool) : sign (!b) = -sign b := by cases b <;> decide
theorem sign_inj : Function.Injective sign := by
  intro a b h
  cases a <;> cases b <;> simp_all [sign]

theorem term_ne (a b : Bool) : sign a * sign b = (1 : ℤ) - 2 * (if a≠b then 1 else 0) := by
  cases a <;> cases b <;> decide

theorem term_eq (a b : Bool) : sign a * sign b = 2 * (if a=b then (1 : ℤ) else 0) - 1 := by
  cases a <;> cases b <;> decide

abbrev Bank (N t : Nat) := (Fin N → Fin t × Bool) × (Fin t → Fin N → Bool)

def bit {N t : Nat} (P : Bank N t) (i c : Fin N) := Bool.xor (P.2 (P.1 c).1 i) (P.1 c).2

def Sharp {N t : Nat} (H : Fin N → Fin N → Bool) (s : Nat) (P : Bank N t) : Prop :=
  2*(univ.sum (fun c : Fin N => (univ.filter (fun i : Fin N => bit P i c = H i c)).card)) =
    N*(N+t*s)

def OrthCols {N : Nat} (H : Fin N → Fin N → Bool) : Prop :=
  ∀ c k, c ≠ k → 2*(univ.filter (fun i : Fin N => H i c ≠ H i k)).card = N
def OrthRows {N : Nat} (H : Fin N → Fin N → Bool) : Prop :=
  OrthCols (fun c i => H i c)

def group {N t : Nat} (P : Bank N t) (j : Fin t) : Finset (Fin N) :=
  univ.filter (fun c => (P.1 c).1=j)

def coeff {N t : Nat} (P : Bank N t) (j : Fin t) (c : Fin N) : ℤ :=
  if (P.1 c).1=j then sign (P.1 c).2 else 0

def aggregate {N t : Nat} (H : Fin N → Fin N → Bool) (P : Bank N t) (j : Fin t) (i : Fin N) : ℤ :=
  ∑ c ∈ group P j, sign (P.1 c).2 * sign (H i c)

def corr {N t : Nat} (H : Fin N → Fin N → Bool) (P : Bank N t) (c : Fin N) : ℤ :=
  ∑ i, sign (bit P i c) * sign (H i c)

theorem col_dot {N : Nat} (H : Fin N → Fin N → Bool)
    (hH : ∀ c k, c ≠ k → 2*(univ.filter (fun i : Fin N => H i c ≠ H i k)).card = N)
    (a b : Fin N) :
    (∑ i : Fin N, sign (H i a)*sign (H i b)) = if a=b then (N : ℤ) else 0 := by
  by_cases h : a=b
  · subst b
    simp only [ite_eq_left rfl]
    calc
      _ = ∑ _ : Fin N, (1 : ℤ) := sum_congr rfl fun i _ => by rw [← pow_two,sign_square]
      _ = _ := by simp
  · rw [ite_eq_right h]
    simp only [term_ne, sum_sub_distrib, ← mul_sum]
    have hc : (∑ i : Fin N, (if H i a ≠ H i b then (1 : ℤ) else 0)) =
        ((univ.filter (fun i : Fin N => H i a ≠ H i b)).card : ℤ) := by
      rw [←sum_filter]
      simp
    rw [hc]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul, mul_one]
    exact sub_eq_zero.mpr (by exact_mod_cast (hH a b h).symm)

theorem row_dot {N : Nat} (H : Fin N → Fin N → Bool)
    (hH : ∀ a b, a ≠ b → 2*(univ.filter (fun c : Fin N => H a c ≠ H b c)).card = N)
    (a b : Fin N) :
    (∑ c : Fin N, sign (H a c)*sign (H b c)) = if a=b then (N : ℤ) else 0 :=
  col_dot (fun c a => H a c) hH a b

theorem parseval_cols {N : Nat} (H : Fin N → Fin N → Bool)
    (hH : ∀ c k, c ≠ k → 2*(univ.filter (fun i : Fin N => H i c ≠ H i k)).card = N)
    (w : Fin N → ℤ) :
    (∑ i, (∑ c, w c * sign (H i c))^2) = (N : ℤ) * ∑ c, (w c)^2 := by
  calc
    _ = ∑ i : Fin N, ∑ c : Fin N, ∑ d : Fin N,
        (w c * w d) * (sign (H i c) * sign (H i d)) := by
      apply sum_congr rfl
      intro i _
      rw [pow_two,sum_mul]
      apply sum_congr rfl
      intro c _
      rw [mul_sum]
      exact sum_congr rfl (fun d _ => by ring)
    _ = ∑ c : Fin N, ∑ d : Fin N, (w c * w d) *
        (if c=d then (N : ℤ) else 0) := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro c _
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro d _
      rw [←mul_sum,col_dot H hH]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro c _
      rw [sum_eq_single c]
      · simp [pow_two,mul_comm]
      · intro d _ h
        simp [Ne.symm h]
      · simp

theorem parseval_rows {N : Nat} (H : Fin N → Fin N → Bool)
    (hH : ∀ a b, a ≠ b → 2*(univ.filter (fun c : Fin N => H a c ≠ H b c)).card = N)
    (w : Fin N → ℤ) :
    (∑ c, (∑ i, w i * sign (H i c))^2) = (N : ℤ) * ∑ i, (w i)^2 :=
  parseval_cols (fun c i => H i c) hH w

theorem groups_sum {N t : Nat} (P : Bank N t) :
    (∑ j, (group P j).card) = N := by
  calc
    _ = ∑ j : Fin t, ∑ c : Fin N, if (P.1 c).1=j then (1 : Nat) else 0 := by
      apply sum_congr rfl
      intro j _
      rw [←sum_filter]
      simp [group]
    _ = N := by
      rw [Finset.sum_comm]
      have he (c : Fin N) : (∑ j : Fin t, if (P.1 c).1=j then (1 : Nat) else 0) = 1 := by
        exact (sum_eq_single (P.1 c).1 (fun j _ hj => by simp [Ne.symm hj]) (by simp)).trans (by simp)
      simp [he]

theorem aggregate_sq {N t : Nat} (H : Fin N → Fin N → Bool)
    (hH : ∀ c k, c ≠ k → 2*(univ.filter (fun i : Fin N => H i c ≠ H i k)).card = N)
    (P : Bank N t) (j : Fin t) :
    (∑ i, (aggregate H P j i)^2) = (N : ℤ)*(group P j).card := by
  let w (c : Fin N) := if c ∈ group P j then sign (P.1 c).2 else 0
  have hw (i : Fin N) : (∑ c, w c * sign (H i c)) = aggregate H P j i := by
    unfold aggregate group
    rw [sum_filter]
    apply sum_congr rfl
    intro c _
    by_cases hc : (P.1 c).1 = j <;> simp [w,group,hc]
  have hsq : (∑ c : Fin N, (w c)^2) = ((group P j).card : ℤ) := by
    calc
      _ = ∑ c : Fin N, if c ∈ group P j then (1 : ℤ) else 0 := by
        apply sum_congr rfl
        intro c _
        by_cases hc : c ∈ group P j <;> simp [w,hc,sign_square]
      _ = _ := by rw [←sum_filter]; simp
  simpa only [hw,hsq] using parseval_cols H hH w

theorem corr_group {N t : Nat} (H : Fin N → Fin N → Bool) (P : Bank N t) :
    (∑ c, corr H P c) = ∑ j : Fin t, ∑ i : Fin N, sign (P.2 j i)*aggregate H P j i := by
  unfold corr aggregate group
  rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := (univ : Finset (Fin t)))]
  apply sum_congr rfl
  intro i _
  simp only [mul_sum,sum_filter]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro c _
  rw [sum_eq_single (P.1 c).1]
  · simp [bit, sign_mul, mul_assoc]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem sharp_corr {N t : Nat} {H : Fin N → Fin N → Bool} {s : Nat} {P : Bank N t}
    (h : Sharp H s P) : (∑ c, corr H P c) = (N : ℤ)*(t*s) := by
  have hh : (2 : ℤ)*(∑ c : Fin N, ((univ.filter (fun i : Fin N => bit P i c = H i c)).card : ℤ)) =
      (N : ℤ)*(N+(t : ℤ)*s) := by exact_mod_cast h
  have h₁ (c : Fin N) : corr H P c =
      2*((univ.filter (fun i : Fin N => bit P i c = H i c)).card : ℤ) - N := by
    unfold corr
    simp only [term_eq,sum_sub_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    rw [←sum_filter]
    simp
  simp only [h₁,sum_sub_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hh]
  ring

def Shape {N t : Nat} (H : Fin N → Fin N → Bool) (s : Nat) (P : Bank N t) : Prop :=
  (∀ j, (group P j).card=s^2) ∧ ∀ j i, aggregate H P j i = (s : ℤ)*sign (P.2 j i)

theorem sharp_shape {t s N : Nat} (hs : 0<s) (ht : 0<t) (hEq : N = t*s^2)
    (H : Fin N → Fin N → Bool) (hH : OrthCols H)
    (P : Bank N t) (hP : Sharp H s P) : Shape H s P := by
  have hm : N = t*s^2 := hEq
  have hNE : (N : ℤ) = (t : ℤ)*(s : ℤ)^2 := by exact_mod_cast hEq
  have hn : 0 < N := hEq.symm ▸ Nat.mul_pos ht (Nat.pow_pos hs)
  have hA (j : Fin t) (i : Fin N) :
      (aggregate H P j i - (s : ℤ)*sign (P.2 j i))^2 =
        (aggregate H P j i)^2 - 2*(s : ℤ)*(sign (P.2 j i)*aggregate H P j i) + (s : ℤ)^2 := by
    cases h : P.2 j i <;> simp [h,sign] <;> ring
  have hC := sharp_corr hP
  rw [corr_group] at hC
  have hg : (∑ j : Fin t, ((group P j).card : ℤ)) = N := by
    exact_mod_cast groups_sum P
  have hsum : (∑ j : Fin t, ∑ i : Fin N, (aggregate H P j i - (s : ℤ)*sign (P.2 j i))^2) = 0 := by
    simp only [hA,sum_add_distrib,sum_sub_distrib,←mul_sum,aggregate_sq H hH,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hC,hg]
    change ((N : ℤ)*N - 2*(s : ℤ)*((N : ℤ)*((t : ℤ)*s)) + (N : ℤ)*((t : ℤ)*(s : ℤ)^2)) = 0
    rw [hNE]
    ring
  have verify (j : Fin t) (i : Fin N) : aggregate H P j i = (s : ℤ)*sign (P.2 j i) := by
    have hu : (aggregate H P j i - (s : ℤ)*sign (P.2 j i))^2 ≤ 0 := by
      let v (j : Fin t) (i : Fin N) := (aggregate H P j i - (s : ℤ)*sign (P.2 j i))^2
      have h₁ : v j i ≤ ∑ x : Fin N, v j x :=
        single_le_sum (f := v j) (fun x _ => sq_nonneg _) (mem_univ i)
      have h₂ : (∑ x : Fin N, v j x) ≤ ∑ y : Fin t, ∑ x : Fin N, v y x :=
        single_le_sum (f := fun y => ∑ x : Fin N, v y x)
          (fun y _ => sum_nonneg (fun x _ => sq_nonneg _)) (mem_univ j)
      exact h₁.trans (h₂.trans_eq hsum)
    have hzero : (aggregate H P j i - (s : ℤ)*sign (P.2 j i))^2 = 0 :=
      le_antisymm hu (sq_nonneg _)
    rw [pow_two] at hzero
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).elim id id)
  refine ⟨fun j => ?_,verify⟩
  have hsq (i : Fin N) : (aggregate H P j i)^2=(s : ℤ)^2 := by rw [verify,mul_pow,sign_square,mul_one]
  have h := aggregate_sq H hH P j
  simp only [hsq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have hN : (N : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : (s : ℤ)^2 = (group P j).card := mul_left_cancel₀ hN h
  exact_mod_cast he.symm

theorem aggregate_eq {N t : Nat} (H : Fin N → Fin N → Bool) (P : Bank N t) (j : Fin t) (i : Fin N) :
    aggregate H P j i = ∑ c, coeff P j c * sign (H i c) := by
  classical
  unfold aggregate group coeff
  rw [sum_filter]
  apply sum_congr rfl
  intro c _
  by_cases hc : (P.1 c).1=j <;> simp [hc]

theorem coeff_dot {N t : Nat} {s : Nat} {H : Fin N → Fin N → Bool}
    (hH : OrthCols H) (P : Bank N t) (hP : Shape H s P) (j : Fin t) (c : Fin N) :
    (s : ℤ) * (∑ i, sign (P.2 j i)*sign (H i c)) = (N : ℤ)*coeff P j c := by
  calc
    _ = ∑ i, aggregate H P j i * sign (H i c) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [hP.2]; ring
    _ = ∑ d : Fin N, coeff P j d * (if d=c then (N : ℤ) else 0) := by
      simp only [aggregate_eq, sum_mul]
      rw [Finset.sum_comm]
      exact sum_congr rfl (fun d _ => by
        rw [← col_dot H hH d c, mul_sum]
        exact sum_congr rfl fun i _ => by ring)
    _ = _ := by
      rw [sum_eq_single c]
      · simp [mul_comm]
      · intro d _ hd
        simp [hd]
      · simp

theorem converse {N t s : Nat} {H : Fin N → Fin N → Bool}
    (P : Bank N t) (hP : ∀ j i, aggregate H P j i = (s : ℤ)*sign (P.2 j i))
    (hN : N=t*s^2) : Sharp H s P := by
  have hc : (∑ c, corr H P c) = (N : ℤ)*(t*s) := by
    rw [corr_group]
    simp only [hP]
    have he (j : Fin t) (i : Fin N) : sign (P.2 j i) * ((s : ℤ)*sign (P.2 j i)) = s := by
      cases h : P.2 j i <;> simp [h, sign]
    simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have hco (c : Fin N) : corr H P c =
      2*((univ.filter (fun i : Fin N => bit P i c = H i c)).card : ℤ) - N := by
    unfold corr
    simp only [term_eq,sum_sub_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    rw [←sum_filter]
    simp
  simp only [hco,sum_sub_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hc
  have he : (2 : ℤ)*(∑ c : Fin N, ((univ.filter (fun i : Fin N => bit P i c = H i c)).card : ℤ)) =
      (N : ℤ)*(N+(t : ℤ)*s) := by linarith
  exact_mod_cast he

def agrees {N t : Nat} (P Q : Bank N t) (E D : Finset (Fin N)) : Prop :=
  (∀ j i, i ∉ E → Q.2 j i = P.2 j i) ∧ (∀ c, c ∉ D → Q.1 c = P.1 c)

def rowChange {N t : Nat} (P Q : Bank N t) (j : Fin t) (i : Fin N) : ℤ :=
  (sign (P.2 j i) - sign (Q.2 j i))/2

def colChange {N t : Nat} (P Q : Bank N t) (j : Fin t) (c : Fin N) : ℤ :=
  (coeff P j c - coeff Q j c)/2

def impact {N t : Nat} {P Q : Bank N t} (j : Fin t) : Finset (Fin N) :=
  univ.filter (fun i => P.2 j i ≠ Q.2 j i)

def colSupport {N t : Nat} (P Q : Bank N t) (j : Fin t) : Finset (Fin N) :=
  univ.filter (fun c => coeff P j c ≠ coeff Q j c)

def scaled {N : Nat} (H : Fin N → Fin N → Bool) (x : Fin N → ℤ) (c : Fin N) : ℤ :=
  ∑ i, x i * sign (H i c)

theorem rowChange_val {N t : Nat} (P Q : Bank N t) (j : Fin t) (i : Fin N) :
    rowChange P Q j i = if P.2 j i = Q.2 j i then 0 else sign (P.2 j i) := by
  cases hp : P.2 j i <;> cases hq : Q.2 j i <;> simp [rowChange,hp,hq,sign]

theorem rowChange_double {N t : Nat} (P Q : Bank N t) (j : Fin t) (i : Fin N) :
    2*rowChange P Q j i = sign (P.2 j i) - sign (Q.2 j i) := by
  cases hp : P.2 j i <;> cases hq : Q.2 j i <;> simp [rowChange,hp,hq,sign]

theorem two_scaled {N t s : Nat} {H : Fin N → Fin N → Bool}
    (hH : OrthCols H) {P Q : Bank N t} (hP : Shape H s P) (hQ : Shape H s Q)
    (hEq : N=t*s^2) (hs : 0 < s) (j : Fin t) (c : Fin N) :
    2 * scaled H (rowChange P Q j) c = ((t*s : Nat) : ℤ) * (coeff P j c - coeff Q j c) := by
  have hN : (N : ℤ) = (s : ℤ) * ((t*s : Nat) : ℤ) := by
    rw [hEq]
    push_cast
    ring
  have hz : (s : ℤ) ≠ 0 := by exact_mod_cast hs.ne'
  apply mul_left_cancel₀ hz
  calc
    _ = (s : ℤ) * ∑ i, (sign (P.2 j i)-sign (Q.2 j i))*sign (H i c) := by
      congr 1
      unfold scaled
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [←mul_assoc,rowChange_double]
    _ = (N : ℤ) * (coeff P j c-coeff Q j c) := by
      simp only [sub_mul,sum_sub_distrib,mul_sub,coeff_dot hH P hP j c,coeff_dot hH Q hQ j c]
    _ = _ := by rw [hN,mul_assoc]

theorem row_support_sq {N t : Nat} (P Q : Bank N t) (j : Fin t) :
    (∑ i, rowChange P Q j i ^ 2) =
      ((univ.filter (fun i : Fin N => P.2 j i ≠ Q.2 j i)).card : ℤ) := by
  classical
  have h (i : Fin N) : rowChange P Q j i ^ 2 = if P.2 j i ≠ Q.2 j i then (1 : ℤ) else 0 := by
    by_cases h' : P.2 j i = Q.2 j i <;> simp [rowChange_val,h',sign_square]
  rw [sum_congr rfl (fun i _ => h i),←sum_filter]
  simp

theorem point_bound {N t : Nat} (H : Fin N → Fin N → Bool) (P Q : Bank N t)
    (j : Fin t) (c : Fin N) :
    let S := (univ.filter (fun i : Fin N => P.2 j i ≠ Q.2 j i))
    (-(S.card : ℤ)) ≤ scaled H (rowChange P Q j) c ∧
      scaled H (rowChange P Q j) c ≤ S.card := by
  intro S
  have hv : scaled H (rowChange P Q j) c = ∑ i ∈ S, sign (P.2 j i)*sign (H i c) := by
    dsimp only [scaled,S]
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases he : P.2 j i=Q.2 j i <;> simp [rowChange_val,he]
  rw [hv]
  constructor
  · calc
      _ = ∑ _ ∈ S, (-1 : ℤ) := by simp [nsmul_eq_mul]
      _ ≤ _ := sum_le_sum (fun i _ => by cases P.2 j i <;> cases H i c <;> decide)
  · calc
      _ ≤ ∑ _ ∈ S, (1 : ℤ) := sum_le_sum (fun i _ => by cases P.2 j i <;> cases H i c <;> decide)
      _ = _ := by simp

structure Saturates {N t : Nat} (H : Fin N → Fin N → Bool) (P Q : Bank N t)
    (E D : Finset (Fin N)) (j : Fin t) : Prop where
  rows : (univ.filter (fun i : Fin N => P.2 j i ≠ Q.2 j i)) = E
  cols : colSupport P Q j = D
  extremal : ∀ c ∈ D, scaled H (rowChange P Q j) c = (E.card : ℤ) ∨
    scaled H (rowChange P Q j) c = -(E.card : ℤ)

theorem uncertainty {N t s : Nat} (H : Fin N → Fin N → Bool) (hc : OrthCols H) (hr : OrthRows H)
    {P Q : Bank N t} (hP : Shape H s P) (hQ : Shape H s Q)
    (hN : N=t*s^2) (ht : 0<t) (hs : 0<s) (E D : Finset (Fin N)) (hg : agrees P Q E D)
    (leArea : E.card*D.card ≤ N) (j : Fin t) (hn : ∃ i, P.2 j i ≠ Q.2 j i) :
    E.card*D.card = N ∧ Saturates H P Q E D j := by
  let A := (univ.filter (fun i : Fin N => P.2 j i ≠ Q.2 j i))
  let C := colSupport P Q j
  let v := scaled H (rowChange P Q j)
  have hT : ∀ c, c ∈ C ↔ v c ≠ 0 := by
    intro c
    have h := two_scaled hc hP hQ hN hs j c
    have hp : ((t*s : Nat) : ℤ) ≠ 0 := by exact_mod_cast (Nat.mul_pos ht hs).ne'
    change 2*v c = _ at h
    simp only [C,colSupport,mem_filter,mem_univ,true_and]
    constructor
    · intro hdiff hz
      rw [hz,mul_zero] at h
      have hzero := (mul_eq_zero.mp h.symm).resolve_left hp
      exact hdiff (sub_eq_zero.mp hzero)
    · intro hz he
      rw [he,sub_self,mul_zero] at h
      exact hz ((mul_eq_zero.mp h).resolve_left (by decide))
  have ha : A ⊆ E := by
    intro i hi
    by_contra hn
    exact (mem_filter.mp hi).2 (hg.1 j i hn).symm
  have hc' : C ⊆ D := by
    intro c h
    by_contra hn
    have he := hg.2 c hn
    exact (mem_filter.mp h).2 (by simp [coeff,he])
  have aPos : 0 < A.card := card_pos.mpr (by
    obtain ⟨i,hi⟩ := hn
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
  have hParse : (∑ c : Fin N, (v c)^2) = (N : ℤ)*(A.card : ℤ) := by
    rw [←row_support_sq P Q j]
    exact parseval_rows H hr (rowChange P Q j)
  have hCut : (∑ c ∈ C, (v c)^2) = (N : ℤ)*(A.card : ℤ) := by
    rw [←hParse]
    unfold C colSupport
    rw [sum_filter]
    apply sum_congr rfl
    intro c _
    by_cases hc₁ : coeff P j c = coeff Q j c
    · have hzero : v c = 0 := Classical.not_not.mp (fun hn =>
        (mem_filter.mp ((hT c).mpr hn)).2 hc₁)
      simp [hc₁,hzero]
    · simp [hc₁]
  have hle (c : Fin N) : (v c)^2 ≤ (A.card : ℤ)^2 := by
    have h := point_bound H P Q j c
    change -(A.card : ℤ) ≤ v c ∧ v c ≤ (A.card : ℤ) at h
    nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (show 0 ≤ (A.card : ℤ) + v c by linarith)]
  have hsum : (N : ℤ)*(A.card : ℤ) ≤ (C.card : ℤ)*(A.card : ℤ)^2 := by
    rw [← hCut]
    calc
      _ ≤ ∑ _ ∈ C, (A.card : ℤ)^2 := sum_le_sum (fun c _ => hle c)
      _ = _ := by simp [nsmul_eq_mul]
  have haZ : 0 < (A.card : ℤ) := by exact_mod_cast aPos
  have hAc : N ≤ C.card*A.card := by
    have he : (N : ℤ) ≤ (C.card : ℤ)*(A.card : ℤ) := by
      apply le_of_mul_le_mul_right _ haZ
      exact hsum.trans (by ring_nf; exact le_rfl)
    exact_mod_cast he
  have haC := card_le_card ha
  have hcC := card_le_card hc'
  have hCD : C.card*A.card ≤ D.card*E.card := Nat.mul_le_mul hcC haC
  have full : C.card*A.card = N := le_antisymm
    (hCD.trans (by rwa [Nat.mul_comm])) hAc
  have hArea : E.card*D.card = N := le_antisymm leArea (by
    rw [Nat.mul_comm]
    exact hAc.trans hCD)
  have nPos : 0 < N := hN.symm ▸ Nat.mul_pos ht (Nat.pow_pos hs)
  have cPos : 0 < C.card := by
    by_contra h
    have hz : C.card = 0 := by omega
    rw [hz,zero_mul] at full
    exact Nat.ne_of_gt nPos full.symm
  have hA : A.card = E.card := by
    by_contra h
    have hh := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne haC h) cPos
    have h' := Nat.mul_le_mul_right E.card hcC
    rw [full] at hh
    rw [Nat.mul_comm D.card E.card,hArea] at h'
    exact (Nat.not_le_of_gt hh) h'
  have hC : C.card = D.card := by
    by_contra h
    have hh := Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hcC h) aPos
    rw [full,hA,Nat.mul_comm D.card E.card,hArea] at hh
    exact (Nat.lt_irrefl _) hh
  have hAE : A = E := eq_of_subset_of_card_le ha hA.ge
  have hCDE : C = D := eq_of_subset_of_card_le hc' hC.ge
  have heqSum : (∑ c ∈ C, (v c)^2) = ∑ _ ∈ C, (A.card : ℤ)^2 := by
    rw [hCut]
    simp only [sum_const,nsmul_eq_mul]
    have h : (C.card : ℤ)*(A.card : ℤ)=N := by exact_mod_cast full
    calc
      _ = ((C.card : ℤ)*(A.card : ℤ))*(A.card : ℤ) := by rw [h]
      _ = _ := by ring
  refine ⟨hArea, hAE, hCDE,fun c hc => ?_⟩
  have hc' := hCDE.symm ▸ hc
  have hsq : (v c)^2 = (A.card : ℤ)^2 := by
    by_contra h
    have hlt := lt_of_le_of_ne (hle c) h
    exact (ne_of_lt (sum_lt_sum (fun c _ => hle c) ⟨c,hc',hlt⟩)) heqSum
  have hv : (v c - (A.card : ℤ))*(v c + (A.card : ℤ)) = 0 := by nlinarith
  rcases mul_eq_zero.mp hv with h | h
  · exact Or.inl (by rw [←hAE]; linarith)
  · exact Or.inr (by rw [←hAE]; linarith)

theorem coeff_eq {N t : Nat} {P Q : Bank N t} {c : Fin N}
    (he : ∀ j, coeff P j c = coeff Q j c) : P.1 c = Q.1 c := by
  have hh := he (P.1 c).1
  have hOwner : (Q.1 c).1 = (P.1 c).1 := by
    by_contra hn
    simp only [coeff,ite_eq_left rfl,ite_eq_right hn] at hh
    exact sign_ne _ hh
  have hSign : (P.1 c).2 = (Q.1 c).2 := by
    apply sign_inj
    simpa [coeff,hOwner] using hh
  exact Prod.ext hOwner.symm hSign

theorem bank_flips {N t s : Nat} {H : Fin N → Fin N → Bool} (hc : OrthCols H)
    {P Q : Bank N t} (hp : Shape H s P) (hq : Shape H s Q) (hN : N=t*s^2)
    (ht : 0<t) (hs : 0<s) (hne : Q ≠ P) :
    ∃ j i, P.2 j i ≠ Q.2 j i := by
  by_contra hn
  push_neg at hn
  have hb : ∀ c, P.1 c = Q.1 c := by
    intro c
    apply coeff_eq
    intro j
    have h := two_scaled hc hp hq hN hs j c
    have hz (i : Fin N) : rowChange P Q j i = 0 := by simp [rowChange_val,hn j i]
    simp only [scaled,hz,zero_mul,sum_const_zero,mul_zero] at h
    have hpos : ((t*s : Nat) : ℤ) ≠ 0 := by exact_mod_cast (Nat.mul_pos ht hs).ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hpos)
  exact hne (Prod.ext (funext fun c => (hb c).symm) (funext fun j => funext fun i => (hn j i).symm))

def diffVal {N t : Nat} (P Q : Bank N t) (j : Fin t) (c : Fin N) : ℤ :=
  coeff P j c - coeff Q j c

theorem coeff_vals {N t : Nat} (P : Bank N t) (j : Fin t) (c : Fin N) :
    coeff P j c = 0 ∨ coeff P j c = 1 ∨ coeff P j c = -1 := by
  by_cases h : (P.1 c).1=j
  · cases h' : (P.1 c).2 <;> simp [coeff,h,h',sign]
  · simp [coeff,h]

theorem absorbs {N t s : Nat} (H : Fin N → Fin N → Bool) (hc : OrthCols H)
    {P Q : Bank N t} (hp : Shape H s P) (hq : Shape H s Q) (hN : N=t*s^2)
    (ht : 0<t) (hs : 0<s) {E D : Finset (Fin N)} {j : Fin t}
    (sat : Saturates H P Q E D j) (c : Fin N) (hcD : c ∈ D) :
    (2*(E.card : ℤ) = (t*s : Nat) ∧ (diffVal P Q j c = 1 ∨ diffVal P Q j c = -1)) ∨
    ((E.card : ℤ) = (t*s : Nat) ∧ (diffVal P Q j c = 2 ∨ diffVal P Q j c = -2)) := by
  have h := two_scaled hc hp hq hN hs j c
  change 2 * scaled H (rowChange P Q j) c = ((t*s : Nat) : ℤ) * diffVal P Q j c at h
  have hn : diffVal P Q j c ≠ 0 := by
    intro h'
    have he := (mem_filter.mp (sat.cols.symm ▸ hcD)).2
    exact he (sub_eq_zero.mp h')
  have hpos : 0 < ((t*s : Nat) : ℤ) := by exact_mod_cast Nat.mul_pos ht hs
  have hePos : 0 < (E.card : ℤ) := by
    by_contra hneg
    have hs' : (E.card : ℤ) = 0 := by omega
    rcases sat.extremal c hcD with he | he <;> rw [he,hs'] at h
    · exact hn ((mul_eq_zero.mp (by simpa using h.symm)).resolve_left (ne_of_gt hpos))
    · exact hn ((mul_eq_zero.mp (by simpa using h.symm)).resolve_left (ne_of_gt hpos))
  have casesDiff : diffVal P Q j c = 1 ∨ diffVal P Q j c = -1 ∨
      diffVal P Q j c = 2 ∨ diffVal P Q j c = -2 := by
    unfold diffVal at *
    rcases coeff_vals P j c with a | a | a <;> rcases coeff_vals Q j c with b | b | b <;> omega
  rcases sat.extremal c hcD with hf | hf <;> rw [hf] at h <;>
    rcases casesDiff with hd | hd | hd | hd <;> rw [hd] at h <;> omega

theorem same_when_no_flip {N t s : Nat} {H : Fin N → Fin N → Bool} (hc : OrthCols H)
    {P Q : Bank N t} (hp : Shape H s P) (hq : Shape H s Q) (hN : N=t*s^2)
    (ht : 0<t) (hs : 0<s) (j : Fin t) (h : ∀ i, Q.2 j i = P.2 j i) :
    ∀ c, coeff P j c = coeff Q j c := by
  intro c
  have he := two_scaled hc hp hq hN hs j c
  have hz (i : Fin N) : rowChange P Q j i = 0 := by simp [rowChange_val,h i]
  simp only [scaled,hz,zero_mul,sum_const_zero,mul_zero] at he
  have hpos : ((t*s : Nat) : ℤ) ≠ 0 := by exact_mod_cast (Nat.mul_pos ht hs).ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left hpos)

theorem agrees_perfect {N t : Nat} {H : Fin N → Fin N → Bool} {P Q : Bank N t}
    {E D : Finset (Fin N)} {j : Fin t} (sat : Saturates H P Q E D j)
    (i : Fin N) (hi : i ∈ E) (c : Fin N) (hd : c ∈ D)
    (owns : (P.1 c).1=j) (hk : 0 < sign (P.1 c).2 * scaled H (rowChange P Q j) c) :
    bit P i c = H i c := by
  have hv : scaled H (rowChange P Q j) c =
      ∑ v ∈ E, sign (P.2 j v)*sign (H v c) := by
    unfold scaled
    rw [←sat.rows,sum_filter]
    apply sum_congr rfl
    intro v _
    by_cases he : P.2 j v = Q.2 j v <;> simp [he,rowChange_val]
  have hs : ∑ v ∈ E, sign (P.1 c).2 * (sign (P.2 j v)*sign (H v c)) = (E.card : ℤ) := by
    rw [←mul_sum,←hv]
    rcases sat.extremal c hd with h | h <;> rw [h] at hk ⊢ <;>
      cases ht : (P.1 c).2 <;> simp [sign,ht] at hk ⊢ <;> omega
  have le1 (v : Fin N) :
      sign (P.1 c).2 * (sign (P.2 j v)*sign (H v c)) ≤ 1 := by
    cases (P.1 c).2 <;> cases P.2 j v <;> cases H v c <;> decide
  have he : sign (P.1 c).2 * (sign (P.2 j i)*sign (H i c)) = 1 := by
    by_contra hn
    have hh := sum_lt_sum (fun v _ => le1 v) ⟨i,hi,lt_of_le_of_ne (le1 i) hn⟩
    rw [hs] at hh
    simpa using hh
  have he' : sign (bit P i c) * sign (H i c) = 1 := by
    unfold bit
    rw [owns,sign_mul]
    calc
      _ = sign (P.1 c).2 * (sign (P.2 j i)*sign (H i c)) := by ring
      _ = _ := he
  cases hb : bit P i c <;> cases hH : H i c <;> simp [sign,hb,hH] at he' ⊢

def UnitDiff {N t : Nat} (P Q : Bank N t) (j : Fin t) (c : Fin N) : Prop :=
  diffVal P Q j c = 1 ∨ diffVal P Q j c = -1

def DoubleDiff {N t : Nat} (P Q : Bank N t) (j : Fin t) (c : Fin N) : Prop :=
  diffVal P Q j c = 2 ∨ diffVal P Q j c = -2

theorem unit_owners {N t : Nat} {P Q : Bank N t} {j : Fin t} {c : Fin N}
    (h : UnitDiff P Q j c) :
    ((P.1 c).1=j ∧ (Q.1 c).1≠j) ∨ ((P.1 c).1≠j ∧ (Q.1 c).1=j) := by
  unfold UnitDiff diffVal coeff at h
  by_cases a : (P.1 c).1=j <;> by_cases b : (Q.1 c).1=j <;>
    cases ha : (P.1 c).2 <;> cases hb : (Q.1 c).2 <;> simp_all [sign]

theorem double_owners {N t : Nat} {P Q : Bank N t} {j : Fin t} {c : Fin N}
    (h : DoubleDiff P Q j c) :
    (P.1 c).1=j ∧ (Q.1 c).1=j ∧ (Q.1 c).2 = !(P.1 c).2 := by
  unfold DoubleDiff diffVal coeff at h
  by_cases a : (P.1 c).1=j <;> by_cases b : (Q.1 c).1=j <;>
    cases ha : (P.1 c).2 <;> cases hb : (Q.1 c).2 <;> simp_all [sign]

theorem positivity {N t s : Nat} {H : Fin N → Fin N → Bool} (hc : OrthCols H)
    {P Q : Bank N t} (hp : Shape H s P) (hq : Shape H s Q) (hN : N=t*s^2)
    (ht : 0<t) (hs : 0<s) {j : Fin t} {c : Fin N}
    (hOld : (P.1 c).1=j) (hne : diffVal P Q j c ≠ 0) :
      0 < sign (P.1 c).2 * scaled H (rowChange P Q j) c := by
  have he := two_scaled hc hp hq hN hs j c
  have hpos : 0 < ((t*s : Nat) : ℤ) := by exact_mod_cast Nat.mul_pos ht hs
  have hd : 0 < sign (P.1 c).2 * diffVal P Q j c := by
    unfold diffVal coeff at hne ⊢
    by_cases hNew : (Q.1 c).1=j <;> cases ha : (P.1 c).2 <;> cases hb : (Q.1 c).2 <;>
      simp_all [sign]
  change 2 * scaled H (rowChange P Q j) c = ((t*s : Nat) : ℤ) * diffVal P Q j c at he
  have he' : 2*(sign (P.1 c).2 * scaled H (rowChange P Q j) c) =
      ((t*s : Nat) : ℤ) * (sign (P.1 c).2 * diffVal P Q j c) := by
    calc
      _ = sign (P.1 c).2 * (2 * scaled H (rowChange P Q j) c) := by ring
      _ = _ := by rw [he]; ring
  have h' := mul_pos hpos hd
  linarith

def Other {N t s : Nat} (H : Fin N → Fin N → Bool) (P : Bank N t) (E D : Finset (Fin N))
    (Q : Bank N t) : Prop := Sharp H s Q ∧ Q ≠ P ∧ agrees P Q E D

def OneType {N t s : Nat} (P : Bank N t) (E D : Finset (Fin N)) : Prop :=
  E.card = t*s ∧ D.card = s ∧ ∃ j, ∀ c ∈ D, (P.1 c).1 = j

def TwoType {N t s : Nat} (P : Bank N t) (E D : Finset (Fin N)) : Prop :=
  2*E.card = t*s ∧ D.card = 2*s ∧ ∃ j k : Fin t, j ≠ k ∧
    (D.filter (fun c => (P.1 c).1 = j)).card = s ∧
    (D.filter (fun c => (P.1 c).1 = k)).card = s ∧
    ∃ b : Bool, ∀ i ∈ E, Bool.xor (P.2 j i) (P.2 k i) = b

def exactPatch {N t : Nat} (H : Fin N → Fin N → Bool) (P : Bank N t)
    (E D : Finset (Fin N)) : Prop := ∀ i ∈ E, ∀ c ∈ D, bit P i c = H i c

theorem area_split {N t s : Nat} (hN : N=t*s^2) (ht : 0<t) (hs : 0<s)
    (E D : Finset (Fin N)) (he : E.card*D.card=N) :
    (E.card=t*s → D.card=s) ∧ (2*E.card=t*s → D.card=2*s) := by
  constructor
  · intro hr
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ht hs)
    calc
      _ = N := by rwa [←hr]
      _ = _ := by rw [hN]; ring
  · intro hr
    have ep : 0 < E.card := by
      by_contra h
      have e : E.card=0 := by omega
      have hh := Nat.mul_pos ht hs
      rw [e,mul_zero] at hr
      exact hh.ne' hr.symm
    apply Nat.eq_of_mul_eq_mul_left ep
    calc
      _ = N := he
      _ = (t*s)*s := by rw [hN]; ring
      _ = _ := by rw [←hr]; ring

set_option maxHeartbeats 2000000 in
theorem changed_rows {N t s : Nat} {H : Fin N → Fin N → Bool} (hc : OrthCols H) (hr : OrthRows H)
    {P Q : Bank N t} (hP : Shape H s P) (hN : N=t*s^2) (ht : 0<t) (hs : 0<s)
    {E D : Finset (Fin N)} (hArea : E.card*D.card ≤ N)
    (hQ : Other (s := s) H P E D Q) :
    E.card*D.card = N ∧ exactPatch H P E D ∧
      ((OneType (s := s) P E D ∧
        ∃ j, (∀ c ∈ D, (P.1 c).1 = j) ∧
          ∀ l i, i ∈ E → ((P.2 l i ≠ Q.2 l i) ↔ l=j)) ∨
      (TwoType (s := s) P E D ∧
        ∃ j k, j≠k ∧ (D.filter (fun d => (P.1 d).1=j)).card=s ∧
          (D.filter (fun d => (P.1 d).1=k)).card=s ∧
          (∀ c ∈ D, ((P.1 c).1=j ∧ (Q.1 c).1=k) ∨
          ((P.1 c).1=k ∧ (Q.1 c).1=j)) ∧
          ∀ l i, i ∈ E → ((P.2 l i ≠ Q.2 l i) ↔ l=j ∨ l=k))) := by
  obtain ⟨hsharp,hne,hagree⟩ := hQ
  have hshape := sharp_shape hs ht hN H hc Q hsharp
  obtain ⟨j,i,hflip⟩ := bank_flips hc hP hshape hN ht hs hne
  have Cert (l : Fin t) (he : ∃ i, P.2 l i ≠ Q.2 l i) : Saturates H P Q E D l :=
    (uncertainty H hc hr hP hshape hN ht hs E D hagree hArea l he).2
  have h := uncertainty H hc hr hP hshape hN ht hs E D hagree hArea j ⟨i,hflip⟩
  obtain ⟨eqArea,sj⟩ := h
  have areaPos : 0 < N := hN.symm ▸ Nat.mul_pos ht (Nat.pow_pos hs)
  have ePos : 0 < E.card := by
    by_contra hz
    have hz' : E.card=0 := by omega
    rw [hz', zero_mul] at eqArea
    exact areaPos.ne' eqArea.symm
  have dPos : 0 < D.card := by
    by_contra hz
    have hz' : D.card=0 := by omega
    rw [hz', mul_zero] at eqArea
    exact areaPos.ne' eqArea.symm
  obtain ⟨c,hcD⟩ := card_pos.mp dPos
  have coeffSite (l : Fin t) {c : Fin N} (hd : c ∈ D) (sat : Saturates H P Q E D l) :
      diffVal P Q l c ≠ 0 := by
    have he := (mem_filter.mp (sat.cols.symm ▸ hd)).2
    exact fun e => he (sub_eq_zero.mp e)
  have patch (l : Fin t) (sat : Saturates H P Q E D l) (i : Fin N) (hi : i ∈ E)
      (d : Fin N) (hd : d ∈ D) (own : (P.1 d).1=l) : bit P i d = H i d := by
    have hpos := positivity hc hP hshape hN ht hs own (coeffSite l hd sat)
    exact agrees_perfect sat i hi d hd own hpos
  have flipAt (l : Fin t) {i : Fin N} (hi : i ∈ E) (sat : Saturates H P Q E D l) :
      P.2 l i ≠ Q.2 l i := by
    have hm : i ∈ (univ.filter (fun i : Fin N => P.2 l i ≠ Q.2 l i)) :=
      sat.rows.symm ▸ hi
    exact (mem_filter.mp hm).2
  have fromDiff (l : Fin t) (d : Fin N) (h : diffVal P Q l d ≠ 0) :
      ∃ i, P.2 l i ≠ Q.2 l i := by
    by_contra h'
    push_neg at h'
    exact h (sub_eq_zero.mpr (same_when_no_flip hc hP hshape hN ht hs l (fun i => (h' i).symm) d))
  have dichotomy (l : Fin t) (d : Fin N) (hd : d ∈ D) (hSat : Saturates H P Q E D l) :
      (2*E.card=t*s ∧ UnitDiff P Q l d) ∨ (E.card=t*s ∧ DoubleDiff P Q l d) := by
    rcases absorbs H hc hP hshape hN ht hs hSat d hd with h | h
    · exact .inl ⟨by exact_mod_cast h.1,h.2⟩
    · exact .inr ⟨by exact_mod_cast h.1,h.2⟩
  rcases dichotomy j c hcD sj with ⟨hHalf,_⟩ | ⟨hWhole,_⟩
  · have hh (l : Fin t) (d : Fin N) (hd : d ∈ D) (hSat : Saturates H P Q E D l) :
        UnitDiff P Q l d := by
      rcases dichotomy l d hd hSat with h | h
      · exact h.2
      · have he := h.1
        omega
    obtain ⟨k,hjk,hkSig⟩ :
        ∃ k, j≠k ∧ (((P.1 c).1=j ∧ (Q.1 c).1=k) ∨ ((P.1 c).1=k ∧ (Q.1 c).1=j)) := by
      rcases unit_owners (hh j c hcD sj) with h | h
      · exact ⟨(Q.1 c).1,Ne.symm h.2,.inl ⟨h.1,rfl⟩⟩
      · exact ⟨(P.1 c).1,Ne.symm h.1,.inr ⟨rfl,h.2⟩⟩
    have hdK : diffVal P Q k c ≠ 0 := by
      rcases hkSig with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · have he : (P.1 c).1 ≠ k := fun e => hjk (h₁.symm.trans e)
        simp only [diffVal,coeff,ite_eq_right he,ite_eq_left h₂,zero_sub,neg_ne_zero]
        exact sign_ne _
      · have he : (Q.1 c).1 ≠ k := fun e => hjk (h₂.symm.trans e)
        simp only [diffVal,coeff,ite_eq_right he,ite_eq_left h₁,sub_zero]
        exact sign_ne _
    have sk := Cert k (fromDiff k c hdK)
    have pairs (d : Fin N) (hd : d ∈ D) :
        ((P.1 d).1=j ∧ (Q.1 d).1=k) ∨ ((P.1 d).1=k ∧ (Q.1 d).1=j) := by
      rcases unit_owners (hh j d hd sj) with HJ | HJ <;>
        rcases unit_owners (hh k d hd sk) with HK | HK
      · exact (hjk (HJ.1.symm.trans HK.1)).elim
      · exact .inl ⟨HJ.1,HK.2⟩
      · exact .inr ⟨HK.1,HJ.2⟩
      · exact (hjk (HJ.2.symm.trans HK.2)).elim
    have noOthers (l : Fin t) (hlj : l≠j) (hlk : l≠k) (i : Fin N) : P.2 l i = Q.2 l i := by
      by_contra hn
      have hsl := Cert l ⟨i,hn⟩
      rcases unit_owners (hh l c hcD hsl) with h | h <;>
        rcases pairs c hcD with hp | hp
      · exact hlj (h.1.symm.trans hp.1)
      · exact hlk (h.1.symm.trans hp.1)
      · exact hlk (h.2.symm.trans hp.2)
      · exact hlj (h.2.symm.trans hp.2)
    have hpj : (D.filter (fun d => (P.1 d).1=j)).card = (D.filter (fun d => (P.1 d).1=k)).card := by
      let A := D.filter (fun d => (P.1 d).1=j)
      let B := D.filter (fun d => (Q.1 d).1=j)
      have absent : group P j \ D = group Q j \ D := by
        ext d
        simp only [group,mem_sdiff,mem_filter,mem_univ,true_and]
        exact ⟨fun h => ⟨by rw [hagree.2 d h.2]; exact h.1,h.2⟩,
          fun h => ⟨by rw [←hagree.2 d h.2]; exact h.1,h.2⟩⟩
      have aEq : (group P j).card = (group P j \ D).card + A.card := by
        have h := card_sdiff_add_card_inter (group P j) D
        have he : group P j ∩ D = A := by ext d; simp [group,A,and_comm]
        rw [he] at h
        exact h.symm
      have bEq : (group Q j).card = (group Q j \ D).card + B.card := by
        have h := card_sdiff_add_card_inter (group Q j) D
        have he : group Q j ∩ D = B := by ext d; simp [group,B,and_comm]
        rw [he] at h
        exact h.symm
      have same : B = D.filter (fun d => (P.1 d).1=k) := by
        ext d
        simp only [B,mem_filter]
        constructor <;> rintro ⟨hd,hO⟩
        · rcases pairs d hd with h | h
          · exact (hjk (hO.symm.trans h.2)).elim
          · exact ⟨hd,h.1⟩
        · rcases pairs d hd with h | h
          · exact (hjk (h.1.symm.trans hO)).elim
          · exact ⟨hd,h.2⟩
      change A.card = _
      rw [←same]
      rw [hP.1, absent] at aEq
      rw [hshape.1] at bEq
      omega
    have hD := (area_split hN ht hs E D eqArea).2 hHalf
    have hUnion : (D.filter (fun d => (P.1 d).1=j)) ∪
        (D.filter (fun d => (P.1 d).1=k)) = D := by
      ext d
      constructor
      · intro h
        rcases mem_union.mp h with h | h <;> exact (mem_filter.mp h).1
      · intro hd
        rcases pairs d hd with h | h
        · exact mem_union_left _ (mem_filter.mpr ⟨hd,h.1⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hd,h.1⟩)
    have hdj : Disjoint (D.filter (fun d => (P.1 d).1=j)) (D.filter (fun d => (P.1 d).1=k)) := by
      rw [Finset.disjoint_left]
      intro d h₁ h₂
      exact hjk ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
    have hcount := card_union_of_disjoint hdj
    rw [hUnion,hD] at hcount
    -- A column of the first group connects the two sign rows on the erased rows.
    have hpick : 0 < (D.filter (fun d => (P.1 d).1=j)).card := by omega
    obtain ⟨d,hd'⟩ := card_pos.mp hpick
    have hd := (mem_filter.mp hd').1
    have hOld := (mem_filter.mp hd').2
    have hNew : (Q.1 d).1=k := by
      rcases pairs d hd with h | h
      · exact h.2
      · exact (hjk (hOld.symm.trans h.1)).elim
    have xorBit (a b c d : Bool) : Bool.xor a b = Bool.xor c d → Bool.xor a c = Bool.xor b d := by
      cases a <;> cases b <;> cases c <;> cases d <;> decide
    have xconstant : ∃ b : Bool, ∀ i ∈ E, Bool.xor (P.2 j i) (P.2 k i) = b := by
      refine ⟨!(Bool.xor (P.1 d).2 (Q.1 d).2),fun i hi => ?_⟩
      have p := patch j sj i hi d hd hOld
      have satQ : Saturates H Q P E D k := by
        refine (uncertainty H hc hr hshape hP hN ht hs E D
          ⟨fun l i hi => (hagree.1 l i hi).symm,fun c hc => (hagree.2 c hc).symm⟩
          hArea k ⟨i,Ne.symm (flipAt k hi sk)⟩).2
      have hdQ : diffVal Q P k d ≠ 0 := by
        intro h
        exact coeffSite k hd sk (sub_eq_zero.mpr (sub_eq_zero.mp h).symm)
      have q := agrees_perfect satQ i hi d hd hNew (positivity hc hshape hP hN ht hs hNew hdQ)
      have hflipQ : Q.2 k i = !(P.2 k i) := by
        have h := flipAt k hi sk
        cases hA : P.2 k i <;> cases hB : Q.2 k i <;> simp_all
      have xx := xorBit _ _ _ _ (p.trans q.symm)
      have hxor (a b c d : Bool) :
          Bool.xor a (!b) = Bool.xor c d → Bool.xor a b = !(Bool.xor c d) := by
        cases a <;> cases b <;> cases c <;> cases d <;> decide
      exact hxor _ _ _ _ (by simpa only [bit,hOld,hNew,hflipQ] using xx)
    have hcj : (D.filter (fun d => (P.1 d).1=j)).card=s := by omega
    have hck : (D.filter (fun d => (P.1 d).1=k)).card=s := by omega
    refine ⟨eqArea,?_,.inr ⟨⟨hHalf,hD,j,k,hjk,hcj,hck,xconstant⟩,j,k,hjk,hcj,hck,pairs,?_⟩⟩
    · intro i hi d hd
      rcases pairs d hd with h | h
      · exact patch j sj i hi d hd h.1
      · exact patch k sk i hi d hd h.1
    · intro l i hi
      constructor
      · intro h
        by_cases hj : l=j
        · exact .inl hj
        · exact .inr (Classical.not_not.mp (fun hk => h (noOthers l hj hk i)))
      · rintro (e | e)
        · rw [e]; exact flipAt j hi sj
        · rw [e]; exact flipAt k hi sk
  · have hh (l : Fin t) (d : Fin N) (hd : d ∈ D) (hSat : Saturates H P Q E D l) :
        DoubleDiff P Q l d := by
      rcases dichotomy l d hd hSat with h | h
      · have he := h.1
        omega
      · exact h.2
    have hOwner (d : Fin N) (hd : d ∈ D) : (P.1 d).1=j := (double_owners (hh j d hd sj)).1
    have hD := (area_split hN ht hs E D eqArea).1 hWhole
    refine ⟨eqArea,fun i hi d hd => patch j sj i hi d hd (hOwner d hd),
      .inl ⟨⟨hWhole,hD,j,hOwner⟩,j,hOwner,?_⟩⟩
    intro l i hi
    constructor
    · intro h
      exact (double_owners (hh l c hcD (Cert l ⟨i,h⟩))).1.symm.trans (hOwner c hcD)
    · intro e
      rw [e]
      exact flipAt j hi sj

theorem sum_only {α : Type} [Fintype α] (S : Finset α) (f : α → ℤ)
    (h : ∀ x, x ∉ S → f x = 0) : (∑ x, f x) = ∑ x ∈ S, f x := by
  exact (sum_subset (subset_univ S) (fun x _ h' => h x h')).symm

theorem saturated_transform {N : Nat} (H : Fin N → Fin N → Bool) (hc : OrthCols H)
    (E D : Finset (Fin N)) (hArea : E.card*D.card=N) (w : Fin N → ℤ) (a : ℤ)
    (z : Fin N → Bool) (h0 : ∀ c, c ∉ D → w c = 0)
    (hsq : ∀ c ∈ D, w c ^ 2 = a ^ 2)
    (hE : ∀ i ∈ E, ∀ c ∈ D, w c * sign (H i c) = a * sign (z i)) :
    ∀ i, (∑ c, w c * sign (H i c)) = if i ∈ E then (D.card : ℤ)*a*sign (z i) else 0 := by
  let v (i : Fin N) := ∑ c, w c * sign (H i c)
  have h' (i : Fin N) (hi : i ∈ E) : v i = (D.card : ℤ)*a*sign (z i) := by
    unfold v
    rw [sum_only D _ (fun c hn => by simp [h0 c hn])]
    calc
      _ = ∑ _ ∈ D, a * sign (z i) := sum_congr rfl (hE i hi)
      _ = _ := by simp [nsmul_eq_mul,mul_assoc]
  have hw : (∑ c : Fin N, (w c)^2) = (D.card : ℤ)*a^2 := by
    rw [sum_only D _ (fun c hn => by simp [h0 c hn])]
    calc
      _ = ∑ _ ∈ D, a^2 := sum_congr rfl hsq
      _ = _ := by simp [nsmul_eq_mul]
  have hl : (∑ i, (v i)^2) = (N : ℤ)*((D.card : ℤ)*a^2) :=
    (parseval_cols H hc w).trans (congrArg ((N : ℤ)*·) hw)
  have he : (∑ i ∈ E, (v i)^2) = (N : ℤ)*((D.card : ℤ)*a^2) := by
    have hArea' : (E.card : ℤ)*(D.card : ℤ)=N := by exact_mod_cast hArea
    calc
      _ = ∑ _ ∈ E, ((D.card : ℤ)*a)^2 := by
        apply sum_congr rfl
        intro i hi
        rw [h' i hi,mul_pow,sign_square,mul_one]
      _ = _ := by simp only [sum_const,nsmul_eq_mul]; rw [←hArea']; ring
  intro i
  by_cases hi : i∈E
  · rw [ite_eq_left hi]
    exact h' i hi
  · rw [ite_eq_right hi]
    have hs : (∑ j ∈ univ \ E, (v j)^2) = 0 := by
      have hh := sum_sdiff (subset_univ E) (f := fun j => (v j)^2)
      rw [hl,he] at hh
      linarith
    have hz : (v i)^2 ≤ 0 := by
      rw [←hs]
      exact single_le_sum (fun j _ => sq_nonneg _) (mem_sdiff.mpr ⟨mem_univ _,hi⟩)
    have hh : v i * v i = 0 := by
      rw [←pow_two]
      exact le_antisymm hz (sq_nonneg _)
    exact (mul_eq_zero.mp hh).elim id id

theorem change_fits {N t s : Nat} (H : Fin N → Fin N → Bool) (hc : OrthCols H)
    {P Q : Bank N t} (hp : Shape H s P) (E D : Finset (Fin N)) (hArea : E.card*D.card=N)
    (hN : N=t*s^2) (flags : Fin t → Prop) [DecidablePred flags] (a : ℤ)
    (hRow : ∀ j i, Q.2 j i = if flags j ∧ i∈E then !(P.2 j i) else P.2 j i)
    (hCol : ∀ j c, c∉D → coeff P j c = coeff Q j c)
    (hStay : ∀ j, ¬ flags j → ∀ c, coeff P j c = coeff Q j c)
    (hMag : ∀ j, flags j → ∀ c∈D, (diffVal P Q j c)^2 = a^2)
    (hMatch : ∀ j, flags j → ∀ i∈E, ∀ c∈D,
      diffVal P Q j c * sign (H i c) = a * sign (P.2 j i))
    (hAmount : (D.card : ℤ)*a = 2*(s : ℤ)) : Sharp H s Q := by
  apply converse Q _ hN
  intro j i
  have hD : aggregate H P j i - aggregate H Q j i =
      ∑ c, diffVal P Q j c * sign (H i c) := by
    simp only [aggregate_eq,diffVal,sub_mul,sum_sub_distrib]
  by_cases hj : flags j
  · have hT := saturated_transform H hc E D hArea (diffVal P Q j) a (P.2 j)
      (fun c hc => sub_eq_zero.mpr (hCol j c hc)) (hMag j hj) (hMatch j hj) i
    rw [←hD,hAmount] at hT
    rw [hRow]
    by_cases hi : i∈E
    · rw [ite_eq_left hi] at hT
      rw [ite_eq_left ⟨hj,hi⟩,sign_neg]
      have hEq := hp.2 j i
      linarith
    · rw [ite_eq_right hi] at hT
      rw [ite_eq_right (fun h => hi h.2)]
      have hEq := hp.2 j i
      linarith
  · rw [hRow,ite_eq_right (fun h => hj h.1)]
    have hz (c : Fin N) : diffVal P Q j c = 0 := sub_eq_zero.mpr (hStay j hj c)
    simp only [hz,zero_mul,sum_const_zero] at hD
    exact (sub_eq_zero.mp hD).symm.trans (hp.2 j i)

theorem product_match (a b c : Bool) (h : Bool.xor a b = c) : sign b * sign c = sign a := by
  cases a <;> cases b <;> cases c <;> simp_all [sign]

theorem not_bit (a : Bool) : (!a) ≠ a := by cases a <;> decide

noncomputable def remake1 {N t : Nat} (P : Bank N t) (E D : Finset (Fin N)) (j : Fin t) :
    Bank N t := by
  classical
  exact ⟨fun c => if c∈D then ((P.1 c).1, !(P.1 c).2) else P.1 c,
    fun l i => if l=j ∧ i∈E then !(P.2 l i) else P.2 l i⟩

theorem remake1_spec {N t s : Nat} {H : Fin N → Fin N → Bool} (hc : OrthCols H)
    {P : Bank N t} (hp : Shape H s P) (hN : N=t*s^2)
    {E D : Finset (Fin N)} (hArea : E.card*D.card=N) (hE : 0 < E.card) (hD : D.card=s)
    (j : Fin t) (hOwn : ∀ c∈D, (P.1 c).1=j) (hPatch : exactPatch H P E D) :
    Other (s := s) H P E D (remake1 P E D j) := by
  classical
  let Q := remake1 P E D j
  have hCol (c : Fin N) (hc : c∉D) : Q.1 c = P.1 c := by simp [Q,remake1,hc]
  have rowSpec (l : Fin t) (i : Fin N) :
      Q.2 l i = if l=j ∧ i∈E then !(P.2 l i) else P.2 l i := by rfl
  obtain ⟨i,hi⟩ := card_pos.mp hE
  have hNe : Q ≠ P := by
    intro h
    have he := congrArg (fun Q : Bank N t => Q.2 j i) h
    rw [rowSpec,ite_eq_left ⟨rfl,hi⟩] at he
    exact not_bit _ he
  refine ⟨?_,hNe,⟨fun l i hi => by rw [rowSpec,ite_eq_right (fun h => hi h.2)],hCol⟩⟩
  have dval (c : Fin N) (hcD : c∈D) : diffVal P Q j c = 2*sign (P.1 c).2 := by
    simp only [diffVal,coeff,hOwn c hcD,ite_eq_left rfl,Q,remake1,ite_eq_left hcD,sign_neg]
    have h := hOwn c hcD
    simp [h]
    ring
  apply change_fits H hc hp E D hArea hN (· = j) 2 rowSpec
  · intro l c h
    simp [coeff,hCol c h]
  · intro l hl c
    by_cases he : c∈D
    · have h' : (P.1 c).1 ≠ l := fun h => hl (h.symm.trans (hOwn c he))
      have hq : (Q.1 c).1 ≠ l := by simpa [Q,remake1,he] using h'
      simp [coeff,h',hq]
    · simp [coeff,hCol c he]
  · rintro l rfl c he
    rw [dval c he,mul_pow,sign_square,mul_one]
  · rintro l rfl i hi c he
    have hm := hPatch i hi c he
    unfold bit at hm
    rw [hOwn c he] at hm
    rw [dval c he,mul_assoc,product_match _ _ _ hm]
  · rw [hD]
    ring

def switchSign (p z : Bool) := !(Bool.xor p z)

theorem switch_match (a b p z : Bool) (he : Bool.xor a b = z) :
    Bool.xor (!b) (switchSign p z) = Bool.xor a p := by
  cases a <;> cases b <;> cases p <;> cases z <;> simp_all [switchSign]

theorem switch_match_sym (a b p z : Bool) (he : Bool.xor a b = z) :
    Bool.xor (!a) (switchSign p z) = Bool.xor b p := by
  cases a <;> cases b <;> cases p <;> cases z <;> simp_all [switchSign]

theorem product_opposite (a b c : Bool) (he : Bool.xor (!a) b = c) :
    (-sign b) * sign c = sign a := by
  cases a <;> cases b <;> cases c <;> simp_all [sign]

noncomputable def remake2 {N t : Nat} (P : Bank N t) (E D : Finset (Fin N))
    (j k : Fin t) (z : Bool) : Bank N t := by
  classical
  exact ⟨fun c => if c∈D then
    (if (P.1 c).1 = j then k else j,switchSign (P.1 c).2 z) else P.1 c,
    fun l i => if (l=j ∨ l=k) ∧ i∈E then !(P.2 l i) else P.2 l i⟩

set_option maxHeartbeats 2000000 in
theorem remake2_spec {N t s : Nat} {H : Fin N → Fin N → Bool} (hc : OrthCols H)
    {P : Bank N t} (hp : Shape H s P) (hN : N=t*s^2)
    {E D : Finset (Fin N)} (hArea : E.card*D.card=N) (hE : 0 < E.card) (hs : 0<s) (hD : D.card=2*s)
    (j k : Fin t) (hjk : j≠k) (hJ : (D.filter (fun d => (P.1 d).1=j)).card=s)
    (hK : (D.filter (fun d => (P.1 d).1=k)).card=s)
    (z : Bool) (hz : ∀ i∈E, Bool.xor (P.2 j i) (P.2 k i) = z)
    (hPatch : exactPatch H P E D) : Other (s := s) H P E D (remake2 P E D j k z) := by
  classical
  let Q := remake2 P E D j k z
  have hKeep (c : Fin N) (hc : c∉D) : Q.1 c = P.1 c := by simp [Q,remake2,hc]
  have rowSpec (l : Fin t) (i : Fin N) :
      Q.2 l i = if (l=j ∨ l=k) ∧ i∈E then !(P.2 l i) else P.2 l i := by rfl
  have hParents (c : Fin N) (hcD : c∈D) : (P.1 c).1=j ∨ (P.1 c).1=k := by
    let A := D.filter (fun d => (P.1 d).1=j)
    let B := D.filter (fun d => (P.1 d).1=k)
    have hsub : A∪B ⊆ D := union_subset (filter_subset _ _) (filter_subset _ _)
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro d hA hB
      exact hjk ((mem_filter.mp hA).2.symm.trans (mem_filter.mp hB).2)
    have hCard := card_union_of_disjoint hdisj
    change A.card = s at hJ
    change B.card = s at hK
    have hh : A∪B=D := eq_of_subset_of_card_le hsub (by omega)
    have hd' := mem_union.mp (hh.symm ▸ hcD)
    exact hd'.elim (fun h => .inl (mem_filter.mp h).2) (fun h => .inr (mem_filter.mp h).2)
  have owners (c : Fin N) (hc : c∈D) :
      ((P.1 c).1=j ∧ (Q.1 c).1=k) ∨ ((P.1 c).1=k ∧ (Q.1 c).1=j) := by
    rcases hParents c hc with h | h
    · exact .inl ⟨h,by simp [Q,remake2,hc,h]⟩
    · exact .inr ⟨h,by simp [Q,remake2,hc,h,hjk.symm]⟩
  have colBit (c : Fin N) (hd : c∈D) : (Q.1 c).2 = switchSign (P.1 c).2 z := by simp [Q,remake2,hd]
  obtain ⟨i,hi⟩ := card_pos.mp hE
  have hdiff : Q ≠ P := by
    intro h
    have he := congrArg (fun Q : Bank N t => Q.2 j i) h
    rw [rowSpec,ite_eq_left ⟨.inl rfl,hi⟩] at he
    exact not_bit _ he
  refine ⟨?_,hdiff,⟨fun l i hi => by rw [rowSpec,ite_eq_right (fun h => hi h.2)],hKeep⟩⟩
  have dOld {l : Fin t} {c : Fin N} (hp : (P.1 c).1=l) (hq : (Q.1 c).1≠l) :
      diffVal P Q l c = sign (P.1 c).2 := by simp [diffVal,coeff,hp,hq]
  have dNew {l : Fin t} {c : Fin N} (hp : (P.1 c).1≠l) (hq : (Q.1 c).1=l) :
      diffVal P Q l c = -sign (Q.1 c).2 := by simp [diffVal,coeff,hp,hq]
  apply change_fits H hc hp E D hArea hN (fun l => l=j ∨ l=k) 1 rowSpec
  · intro l c h
    simp [coeff,hKeep c h]
  · intro l hl c
    by_cases he : c∈D
    · have h₁ : j ≠ l := fun e => hl (.inl e.symm)
      have h₂ : k ≠ l := fun e => hl (.inr e.symm)
      rcases owners c he with h | h <;> simp [coeff,h.1,h.2,h₁,h₂]
    · simp [coeff,hKeep c he]
  · intro l hl c he
    rcases hl with rfl | rfl <;> rcases owners c he with h | h
    · rw [dOld h.1 (h.2 ▸ hjk.symm),sign_square,one_pow]
    · rw [dNew (h.1 ▸ hjk.symm) h.2,neg_sq,sign_square,one_pow]
    · rw [dNew (h.1 ▸ hjk) h.2,neg_sq,sign_square,one_pow]
    · rw [dOld h.1 (h.2 ▸ hjk),sign_square,one_pow]
  · intro l hl i hi c hd
    have agree := hPatch i hi c hd
    have rightPred (hOld : (P.1 c).1=j) (hNew : (Q.1 c).1=k) :
        Bool.xor (!(P.2 k i)) (Q.1 c).2 = H i c := by
      rw [colBit c hd,switch_match _ _ _ _ (hz i hi)]
      simpa only [bit,hOld] using agree
    have leftPred (hOld : (P.1 c).1=k) (hNew : (Q.1 c).1=j) :
        Bool.xor (!(P.2 j i)) (Q.1 c).2 = H i c := by
      rw [colBit c hd,switch_match_sym _ _ _ _ (hz i hi)]
      simpa only [bit,hOld] using agree
    rcases hl with rfl | rfl <;> rcases owners c hd with h | h
    · rw [dOld h.1 (h.2 ▸ hjk.symm),one_mul]
      exact product_match _ _ _ (by simpa only [bit,h.1] using agree)
    · rw [dNew (h.1 ▸ hjk.symm) h.2,one_mul]
      exact product_opposite _ _ _ (leftPred h.1 h.2)
    · rw [dNew (h.1 ▸ hjk) h.2,one_mul]
      exact product_opposite _ _ _ (rightPred h.1 h.2)
    · rw [dOld h.1 (h.2 ▸ hjk),one_mul]
      exact product_match _ _ _ (by simpa only [bit,h.1] using agree)
  · rw [hD]
    push_cast
    ring

theorem both_flip_iff {N t s : Nat} {H : Fin N → Fin N → Bool}
    (hc : OrthCols H) (hr : OrthRows H) (P Q S : Bank N t) (hP : Shape H s P)
    (hN : N=t*s^2) (ht : 0<t) (hs : 0<s) (E D : Finset (Fin N))
    (hArea : E.card*D.card=N) (hQ : Other (s := s) H P E D Q)
    (hS : Other (s := s) H P E D S) :
    ∀ j i, (P.2 j i ≠ Q.2 j i) ↔ (P.2 j i ≠ S.2 j i) := by
  have aPos : 0 < N := hN.symm ▸ Nat.mul_pos ht (Nat.pow_pos hs)
  have ePos : 0 < E.card := by
    have h : E.card ≠ 0 := by
      intro he
      rw [he,zero_mul] at hArea
      exact aPos.ne' hArea.symm
    exact Nat.pos_of_ne_zero h
  have dPos : 0 < D.card := by
    have h : D.card ≠ 0 := by
      intro he
      rw [he,mul_zero] at hArea
      exact aPos.ne' hArea.symm
    exact Nat.pos_of_ne_zero h
  obtain ⟨c,hcD⟩ := card_pos.mp dPos
  obtain ⟨_,_,hq⟩ := changed_rows hc hr hP hN ht hs hArea.le hQ
  obtain ⟨_,_,hs'⟩ := changed_rows hc hr hP hN ht hs hArea.le hS
  intro l i
  by_cases hi : i ∈ E
  · rcases hq with ⟨hOne,j,hj,hfq⟩ | ⟨hTwo,j,k,hjk,hjC,hkC,hjQ,hfq⟩ <;>
      rcases hs' with ⟨hOne',v,hv,hfs⟩ | ⟨hTwo',v,w,hvw,hvC,hwC,hvS,hfs⟩
    · rw [hfq l i hi,hfs l i hi,(hj c hcD).symm.trans (hv c hcD)]
    · have ea := hOne.1
      have eb := hTwo'.1
      omega
    · have ea := hOne'.1
      have eb := hTwo.1
      omega
    · have owners {T : Bank N t} (a b : Fin t)
          (ha : (D.filter (fun d => (P.1 d).1=a)).card=s)
          (hb : (D.filter (fun d => (P.1 d).1=b)).card=s)
          (he : ∀ c ∈ D, ((P.1 c).1=a ∧ (T.1 c).1=b) ∨
            ((P.1 c).1=b ∧ (T.1 c).1=a)) :
          (l=a ∨ l=b) ↔ ∃ c ∈ D, (P.1 c).1=l := by
        constructor
        · rintro (h | h)
          · rw [h]
            obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (D.filter (fun d => (P.1 d).1=a)).card by rwa [ha])
            exact ⟨d, (mem_filter.mp hd).1, (mem_filter.mp hd).2⟩
          · rw [h]
            obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (D.filter (fun d => (P.1 d).1=b)).card by rwa [hb])
            exact ⟨d, (mem_filter.mp hd).1, (mem_filter.mp hd).2⟩
        · rintro ⟨d,hd,heq⟩
          exact (he d hd).elim (fun h => .inl (heq.symm.trans h.1))
            (fun h => .inr (heq.symm.trans h.1))
      rw [hfq l i hi,hfs l i hi,owners j k hjC hkC hjQ,owners v w hvC hwC hvS]
  · have hq' := hQ.2.2.1 l i hi
    have hs' := hS.2.2.1 l i hi
    rw [hq',hs']

theorem characterization {N t s : Nat} (ht : 0<t) (hs : 0<s) (hN : N=t*s^2)
    (H : Fin N → Fin N → Bool) (hc : OrthCols H) (hr : OrthRows H)
    (P : Bank N t) (E D : Finset (Fin N)) (hp : Sharp H s P) :
    (E.card*D.card < N → ¬ ∃ Q, Other (s := s) H P E D Q) ∧
    (E.card*D.card = N →
      ((∃ Q, Other (s := s) H P E D Q) ↔
        exactPatch H P E D ∧ (OneType (s := s) P E D ∨ TwoType (s := s) P E D)) ∧
      ∀ Q S, Other (s := s) H P E D Q → Other (s := s) H P E D S → Q = S) := by
  have shapeP := sharp_shape hs ht hN H hc P hp
  constructor
  · rintro hlt ⟨Q,hQ⟩
    exact (Nat.ne_of_lt hlt) (changed_rows hc hr shapeP hN ht hs hlt.le hQ).1
  · intro hArea
    have hE : 0 < E.card := by
      exact Finset.card_pos.mpr (by
        by_contra h
        have h0 := Finset.not_nonempty_iff_eq_empty.mp h
        rw [h0,card_empty,zero_mul,hN] at hArea
        exact (Nat.mul_pos ht (Nat.pow_pos hs)).ne' hArea.symm)
    constructor
    · constructor
      · rintro ⟨Q,hQ⟩
        obtain ⟨_,hPatch,hCase⟩ := changed_rows hc hr shapeP hN ht hs hArea.le hQ
        exact ⟨hPatch,hCase.elim (fun h => .inl h.1) (fun h => .inr h.1)⟩
      · rintro ⟨hPatch,hOne | hTwo⟩
        · obtain ⟨_,hD,j,hOwn⟩ := hOne
          exact ⟨remake1 P E D j,remake1_spec hc shapeP hN hArea hE hD j hOwn hPatch⟩
        · obtain ⟨_,hD,j,k,hjk,hj,hk,z,hz⟩ := hTwo
          exact ⟨remake2 P E D j k z,
            remake2_spec hc shapeP hN hArea hE hs hD j k hjk hj hk z hz hPatch⟩
    · intro Q S hQ hS
      have he := both_flip_iff hc hr P Q S shapeP hN ht hs E D hArea hQ hS
      have hRows (j : Fin t) (i : Fin N) : S.2 j i = Q.2 j i := by
        have h := he j i
        cases hb : P.2 j i <;> cases hq : Q.2 j i <;> cases hs' : S.2 j i <;> simp_all
      have hqc := sharp_shape hs ht hN H hc Q hQ.1
      have hsc := sharp_shape hs ht hN H hc S hS.1
      apply Prod.ext
      · funext c
        apply coeff_eq
        intro j
        exact same_when_no_flip hc hqc hsc hN ht hs j (hRows j) c
      · exact funext fun j => funext fun i => (hRows j i).symm

end PEqualNP.Outside.L_lib_2284_aux

set_option maxHeartbeats 2500000 in
theorem PEqualNP.Outside.L_lib_2284 :
    ∀ (t s : ℕ), 0 < t → 0 < s →
  let N := t*s^2
  ∀ H : Fin N → Fin N → Bool,
  (∀ c k, c ≠ k → 2*(Finset.univ.filter (fun i : Fin N => H i c ≠ H i k)).card = N) →
  (∀ i j, i ≠ j → 2*(Finset.univ.filter (fun c : Fin N => H i c ≠ H j c)).card = N) →
  let Bank := (Fin N → Fin t × Bool) × (Fin t → Fin N → Bool)
  let bit := fun (P : Bank) (i c : Fin N) => Bool.xor (P.2 (P.1 c).1 i) (P.1 c).2
  let sharp := fun P : Bank => 2*(Finset.univ.sum (fun c : Fin N =>
    (Finset.univ.filter (fun i : Fin N => bit P i c = H i c)).card)) = N*(N+t*s)
  ∀ (P : Bank) (E D : Finset (Fin N)), sharp P →
  let other := fun Q : Bank => sharp Q ∧ Q ≠ P ∧
    (∀ j, ∀ i : Fin N, i ∉ E → Q.2 j i = P.2 j i) ∧
    (∀ c : Fin N, c ∉ D → Q.1 c = P.1 c)
  let one := E.card = t*s ∧ D.card = s ∧ ∃ j, ∀ c ∈ D, (P.1 c).1 = j
  let two := 2*E.card = t*s ∧ D.card = 2*s ∧ ∃ j k : Fin t, j ≠ k ∧
    (D.filter (fun c => (P.1 c).1 = j)).card = s ∧
    (D.filter (fun c => (P.1 c).1 = k)).card = s ∧
    ∃ b : Bool, ∀ i ∈ E, Bool.xor (P.2 j i) (P.2 k i) = b
  (E.card*D.card < N → ¬ ∃ Q, other Q) ∧
    (E.card*D.card = N →
      ((∃ Q, other Q) ↔ (∀ i ∈ E, ∀ c ∈ D, bit P i c = H i c) ∧ (one ∨ two)) ∧
      ∀ Q S, other Q → other S → Q = S) := by
  intro t s ht hs
  dsimp only
  intro H hc hr P E D hp
  exact PEqualNP.Outside.L_lib_2284_aux.characterization ht hs rfl H hc hr P E D hp
