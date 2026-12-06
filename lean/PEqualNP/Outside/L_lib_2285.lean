import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2285_aux

open Finset

private def sg (b : Bool) : ℤ := if b then -1 else 1
private theorem sg_sq : ∀ b, (sg b)^2 = 1 := by decide +kernel
private theorem sg_mul_self : ∀ b, sg b * sg b = 1 := by decide +kernel
private theorem sg_ne_zero : ∀ b, sg b ≠ 0 := by decide +kernel
private theorem sg_xor : ∀ a b, sg (Bool.xor a b) = sg a * sg b := by decide +kernel
private theorem sg_inj : Function.Injective sg := by decide +kernel

private def dot (h x y : ℕ) : Bool :=
  decide (((Finset.range h).filter (fun l => x.testBit l = true ∧ y.testBit l = true)).card % 2 = 1)

private def chi (h x y : ℕ) : ℤ := sg (dot h x y)

private theorem chi_prod (h x y : ℕ) :
    chi h x y = ∏ i ∈ range h, sg (x.testBit i && y.testBit i) := by
  let d := ((range h).filter (fun i => x.testBit i = true ∧ y.testBit i = true)).card
  have he (i : ℕ) : sg (x.testBit i && y.testBit i) =
      if x.testBit i = true ∧ y.testBit i = true then (-1 : ℤ) else 1 := by
    cases x.testBit i <;> cases y.testBit i <;> rfl
  simp_rw [he]
  rw [← prod_filter,prod_const]
  change sg (decide (d % 2 = 1)) = (-1 : ℤ)^d
  conv => rhs; rw [← Nat.mod_add_div d 2,pow_add,pow_mul]
  have h' : (d % 2 = 0) ∨ (d % 2 = 1) := by omega
  rcases h' with h' | h' <;> norm_num [h',sg]

private theorem dot_sym (h x y : ℕ) : dot h x y = dot h y x := by
  unfold dot
  simp only [and_comm]

private theorem chi_sym (h x y : ℕ) : chi h x y = chi h y x := congrArg sg (dot_sym _ _ _)

private theorem chi_zero (h x : ℕ) : chi h 0 x = 1 := by
  rw [chi_prod]
  simp [sg]

private theorem chi_xor_l (h x y z : ℕ) :
    chi h (x ^^^ y) z = chi h x z * chi h y z := by
  rw [chi_prod,chi_prod,chi_prod,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp only [Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> cases z.testBit i <;> decide +kernel

private theorem chi_xor_r (h x y z : ℕ) :
    chi h x (y ^^^ z) = chi h x y * chi h x z := by
  rw [chi_sym h x _,chi_xor_l]
  rw [chi_sym h y x,chi_sym h z x]

private theorem chi_single {h j : ℕ} (hj : j < h) (x : ℕ) :
    chi h (2^j) x = sg (x.testBit j) := by
  rw [chi_prod,prod_eq_single j]
  · simp
  · intro i _ hi
    simp [Nat.testBit_two_pow_of_ne hi.symm,sg]
  · simp [hj]

private def toggle {h j : ℕ} (hj : j < h) : Equiv.Perm (Fin (2^h)) :=
  let f (x : Fin (2^h)) : Fin (2^h) := ⟨x.val ^^^ 2^j,Nat.xor_lt_two_pow x.isLt
    (Nat.pow_lt_pow_right (by decide : 1 < 2) hj)⟩
  ⟨f,f,fun x => Fin.ext (by simp [f,Nat.xor_assoc]),fun x => Fin.ext (by simp [f,Nat.xor_assoc])⟩

private theorem ortho (h : ℕ) (u v : Fin (2^h)) :
    (∑ x : Fin (2^h), chi h x.val u.val * chi h x.val v.val) = if u=v then (2:ℤ)^h else 0 := by
  by_cases H : u=v
  · subst v
    simp [chi,sg_mul_self]
  · have hh : ∃ j < h, (u.val ^^^ v.val).testBit j = true := by
      by_contra hz
      push Not at hz
      apply H
      apply Fin.ext
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases hj : j < h
      · have hh := hz j hj
        rw [Nat.testBit_xor] at hh
        cases hu : u.val.testBit j <;> cases hv : v.val.testBit j <;> simp_all
      · have hu : u.val < 2^j := u.isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hj))
        have hv : v.val < 2^j := v.isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hj))
        rw [Nat.testBit_lt_two_pow hu,Nat.testBit_lt_two_pow hv]
    obtain ⟨j,hj,hj'⟩ := hh
    simp_rw [← chi_xor_r]
    simp only [H,ite_false]
    let f (x : Fin (2^h)) := chi h x.val (u.val ^^^ v.val)
    have he (x : Fin (2^h)) : f (toggle hj x) = - f x := by
      change chi h (x.val ^^^ 2^j) (u.val ^^^ v.val) = _
      rw [chi_xor_l,chi_single hj,hj']
      simp [f,sg]
    have hS := Fintype.sum_equiv (toggle hj) (fun x => f (toggle hj x)) f (fun _ => rfl)
    simp_rw [he,sum_neg_distrib] at hS
    change (∑ x, f x)=0
    linarith

private theorem fourier (h : ℕ) (g : Fin (2^h) → ℤ) (v : Fin (2^h)) :
    (∑ x : Fin (2^h), (∑ u : Fin (2^h), g u * chi h x.val u.val) * chi h x.val v.val) =
      (2:ℤ)^h * g v := by
  simp_rw [sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum,ortho,mul_ite,mul_zero]
  simp [mul_comm]

private abbrev F (h : ℕ) := Fin (2^h)
private abbrev Sheet (a b : ℕ) := F a × (F b × F b)
private abbrev Bank (a b : ℕ) := (Sheet a b → F a × Bool) × (F a → Sheet a b → Bool)

private def size (a b : ℕ) := 2^a*(2^b)^2
private theorem size_card (a b : ℕ) : Fintype.card (Sheet a b) = size a b := by
  simp [Sheet,F,size,pow_two]

private def table {a b : ℕ} (i c : Sheet a b) : Bool :=
  Bool.xor (dot a i.1.val c.1.val)
    (Bool.xor (dot b i.2.1.val c.2.1.val) (dot b i.2.2.val c.2.2.val))

private def row0 {a b : ℕ} (u : F a) (i : Sheet a b) : Bool :=
  Bool.xor (dot a u.val i.1.val) (dot b i.2.1.val i.2.2.val)

private def col0 {a b : ℕ} (c : Sheet a b) : F a × Bool := (c.1,dot b c.2.1.val c.2.2.val)

private theorem table_sg {a b : ℕ} (i c : Sheet a b) :
    sg (table i c) = chi a i.1.val c.1.val * (chi b i.2.1.val c.2.1.val * chi b i.2.2.val c.2.2.val) := by
  simp only [table,sg_xor,chi]

private theorem sum3 {a b : ℕ} (f : Sheet a b → ℤ) :
    (∑ x, f x) = ∑ i : F a, ∑ j : F b, ∑ k : F b, f (i,j,k) := by rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]

private theorem known_order {a b : ℕ} (u v : Sheet a b) :
    (∑ x : Sheet a b, sg (table x u) * sg (table x v)) =
      if u=v then (size a b : ℤ) else 0 := by
  rw [sum3]
  simp_rw [table_sg]
  have h (x y z u v w : ℤ) : (x*(y*z))*(u*(v*w)) = (x*u)*((y*v)*(z*w)) := by ring
  simp_rw [h,← mul_sum,← sum_mul,ortho]
  by_cases h₁ : u.1 = v.1 <;> by_cases h₂ : u.2.1 = v.2.1 <;> by_cases h₃ : u.2.2 = v.2.2 <;>
    simp [Prod.ext_iff,h₁,h₂,h₃,size,pow_two,mul_assoc]

private def coeff {a b : ℕ} (g : Sheet a b → F a × Bool) (u : F a) (c : Sheet a b) : ℤ :=
  if (g c).1=u then sg (g c).2 else 0

private def wave {a b : ℕ} (g : Sheet a b → F a × Bool) (u : F a) (i : Sheet a b) : ℤ :=
  ∑ c, coeff g u c * sg (table i c)

private def colFiber {a b : ℕ} (g : Sheet a b → F a × Bool) (u : F a) :=
  Finset.univ.filter (fun c => (g c).1=u)

private theorem energy {a b : ℕ} (g : Sheet a b → F a × Bool) (u : F a) :
    (∑ x, (wave g u x)^2) = (size a b : ℤ) * (colFiber g u).card := by
  classical
  have line (x : Sheet a b) : (wave g u x)^2 =
      ∑ c : Sheet a b, ∑ d : Sheet a b, (coeff g u c * coeff g u d) *
        (sg (table x c)*sg (table x d)) := by unfold wave; rw [pow_two,sum_mul]; simp_rw [mul_sum]; 
                                                    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
  have help (c : Sheet a b) : coeff g u c * coeff g u c =
      if (g c).1=u then 1 else 0 := by
    by_cases h : (g c).1=u <;> simp [coeff,h,sg_mul_self]
  have h (u : F a) : (∑ c : Sheet a b, (if (g c).1=u then (1:ℤ) else 0)) = (colFiber g u).card := by
    rw [← sum_filter]
    simp [colFiber]
  let f (x c d : Sheet a b) := (coeff g u c * coeff g u d)*(sg (table x c)*sg (table x d))
  calc
    _ = ∑ x, ∑ c, ∑ d, f x c d := sum_congr rfl (fun _ _ => line _)
    _ = ∑ c, ∑ d, ∑ x, f x c d := by
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ = ∑ c, ∑ d, (coeff g u c * coeff g u d) * (if c=d then (size a b : ℤ) else 0) := by
      simp_rw [f,← mul_sum,known_order]
    _ = _ := by
      simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true,help]
      simp_rw [mul_comm _ (size a b : ℤ),← mul_sum,h]

private theorem count_total {a b : ℕ} (g : Sheet a b → F a × Bool) :
    (∑ u, (colFiber g u).card) = size a b := by
  have h := (card_eq_sum_card_fiberwise (s := (univ : Finset (Sheet a b))) (t := (univ : Finset (F a)))
    (f := fun c => (g c).1) (fun c _ => mem_univ (g c).1)).symm
  simpa only [size_card,colFiber,card_univ] using h

private theorem sg_agree : ∀ a b : Bool, (2:ℤ)*(if a=b then 1 else 0) = 1 + sg a * sg b := by
  decide +kernel

private def Score {a b : ℕ} (P : Bank a b) : ℕ :=
  ∑ c : Sheet a b, (univ.filter (fun i : Sheet a b =>
      Bool.xor (P.2 (P.1 c).1 i) (P.1 c).2 = table i c)).card

private def Sharp {a b : ℕ} (P : Bank a b) : Prop :=
  2 * Score P = size a b * (size a b+2^a*2^b)

private theorem score_wave {a b : ℕ} (P : Bank a b) :
    2*(Score P : ℤ) = (size a b : ℤ)^2 +
      ∑ u : F a, ∑ i : Sheet a b, sg (P.2 u i) * wave P.1 u i := by
  classical
  have h1 (c : Sheet a b) :
      (2 : ℤ)*(((univ.filter (fun i : Sheet a b => Bool.xor (P.2 (P.1 c).1 i) (P.1 c).2 = table i c)).card : ℕ) : ℤ) =
        (size a b : ℤ) + ∑ i, sg (P.2 (P.1 c).1 i) * (sg (P.1 c).2 * sg (table i c)) := by
    simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_sum]
    simp_rw [sg_agree,sg_xor,mul_assoc]
    rw [sum_add_distrib]
    simp only [sum_const,card_univ,size_card,nsmul_eq_mul,mul_one]
  unfold Score
  rw [Nat.cast_sum,mul_sum]
  simp_rw [h1]
  rw [sum_add_distrib]
  simp only [sum_const,card_univ,size_card,nsmul_eq_mul,Nat.cast_id,pow_two]
  congr 1
  unfold wave
  simp_rw [mul_sum]
  rw [sum_comm (f := fun c i => sg (P.2 (P.1 c).1 i) * (sg (P.1 c).2 * sg (table i c)))]
  rw [sum_comm (f := fun u i => ∑ c, sg (P.2 u i) * (coeff P.1 u c * sg (table i c)))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  simp only [coeff,ite_mul,zero_mul,mul_ite,mul_zero]
  rw [sum_ite_eq]
  simp

private def WaveLaw {a b : ℕ} (P : Bank a b) : Prop := ∀ u i,
  wave P.1 u i = (2:ℤ)^b * sg (P.2 u i)

set_option maxHeartbeats 650000 in
private theorem sharp_wave {a b : ℕ} (P : Bank a b) : Sharp P ↔ WaveLaw P := by
  classical
  set S : ℤ := 2^b
  set N : ℤ := (size a b : ℤ)
  set T : ℤ := 2^a
  have hs : 0 < S := by dsimp [S]; positivity
  have hn : N = T*S^2 := by simp [N,T,S,size]
  let G := ∑ u : F a, ∑ i : Sheet a b, sg (P.2 u i) * wave P.1 u i
  have score : Sharp P ↔ G = N*T*S := by
    unfold Sharp
    constructor <;> intro h
    · have h' : (2:ℤ)*(Score P : ℤ) = N*(N+T*S) := by
        dsimp only [N,T,S]
        exact_mod_cast h
      have hw := score_wave P
      change (2:ℤ)*(Score P : ℤ)=N^2+G at hw
      linarith only [h',hw,show N*(N+T*S)=N^2+N*T*S by ring]
    · have hw := score_wave P
      change (2:ℤ)*(Score P : ℤ)=N^2+G at hw
      have h' : (2:ℤ)*(Score P : ℤ) = N*(N+T*S) := by rw [hw,h]; ring
      dsimp only [N,T,S] at h'
      exact_mod_cast h'
  let residual (u : F a) (i : Sheet a b) := (wave P.1 u i - S*sg (P.2 u i))^2
  have hsum : (∑ u, ∑ i, residual u i) = 2*S*(N*T*S-G) := by
    have hl (u : F a) (i : Sheet a b) :
        residual u i = (wave P.1 u i)^2 - 2*S*(sg (P.2 u i)*wave P.1 u i)+S^2 := by
      unfold residual
      calc
        _ = (wave P.1 u i)^2 - 2*S*(sg (P.2 u i)*wave P.1 u i)+S^2*(sg (P.2 u i))^2 := by ring
        _ = _ := by simp only [sg_sq,mul_one]
    have allE : (∑ u : F a, ∑ i, (wave P.1 u i)^2) = N*N := by
      simp_rw [energy,← mul_sum,← Nat.cast_sum,count_total]
      rfl
    have allC : (∑ u : F a, ∑ _i : Sheet a b, S^2) = T*(N*S^2) := by
      simp only [sum_const,card_univ,nsmul_eq_mul,size_card,F,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,N,T]
    have allG : (∑ u : F a, ∑ i : Sheet a b, 2*S*(sg (P.2 u i)*wave P.1 u i)) = 2*S*G := by
      simp only [G,mul_sum]
    simp_rw [hl,sum_add_distrib,sum_sub_distrib]
    rw [allE,allG,allC]
    rw [hn]
    ring
  rw [score]
  constructor
  · intro h u i
    have hr : (∑ u, ∑ i, residual u i) = 0 := by rw [hsum,h,sub_self,mul_zero]
    have hle : residual u i ≤ 0 := by
      have h₁ := single_le_sum (f := residual u) (fun _ _ => sq_nonneg _) (mem_univ i)
      have h₂ := single_le_sum (f := fun u : F a => ∑ i, residual u i)
        (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)) (mem_univ u)
      exact h₁.trans (h₂.trans hr.le)
    change wave P.1 u i = S * sg (P.2 u i)
    dsimp only [residual] at hle
    nlinarith
  · intro h
    have h0 (u : F a) (i : Sheet a b) : residual u i = 0 := by
      unfold residual
      rw [h u i]
      simp [S]
    have hr : (∑ u, ∑ i, residual u i) = 0 := by simp [h0]
    rw [hsum] at hr
    rcases mul_eq_zero.mp hr with e | e
    · exact ((mul_ne_zero (by norm_num) hs.ne') e).elim
    · omega

private theorem fiber_sharp {a b : ℕ} {P : Bank a b} (h : WaveLaw P) (u : F a) :
    (colFiber P.1 u).card = (2^b)^2 := by
  have e := energy P.1 u
  have hh : ∀ i, wave P.1 u i = (2:ℤ)^b * sg (P.2 u i) := h u
  simp_rw [hh,mul_pow,sg_sq,mul_one,sum_const,card_univ,size_card,nsmul_eq_mul] at e
  have hn : (0 : ℤ) < size a b := by unfold size; positivity
  have e' : ((2:ℤ)^b) ^ (2 : ℕ) = ((colFiber P.1 u).card : ℤ) := by
    apply mul_left_cancel₀ hn.ne'
    exact e
  exact_mod_cast e'.symm

private def baseShape {a b : ℕ} (z : F b) (P : Bank a b) : Prop :=
  ∀ c : Sheet a b, c.2.2 ≠ z → P.1 c = col0 c

private def dCoeff {a b : ℕ} (z : F b) (g : Sheet a b → F a × Bool) (u v : F a) (k : F b) : ℤ :=
  coeff g u (v,k,z) - coeff col0 u (v,k,z)

private theorem char_orth_sym (h : ℕ) (u v : F h) :
    (∑ x : F h, chi h u.val x.val * chi h v.val x.val) = if u=v then (2:ℤ)^h else 0 := by
  convert ortho h u v using 1
  apply sum_congr rfl
  intro x _
  rw [chi_sym h u.val x.val,chi_sym h v.val x.val]

private theorem low_shape (b : ℕ) (y z : F b) :
    (∑ k : F b, chi b k.val z.val * chi b y.val k.val) = if y=z then (2:ℤ)^b else 0 := by
  simp_rw [chi_sym b y.val,mul_comm]
  exact ortho b y z

private theorem base_wave {a b : ℕ} (u : F a) (x : F a) (y l : F b) :
    wave (a := a) (b := b) col0 u (x,y,l) = (2:ℤ)^b * sg (row0 u (x,y,l)) := by
  rw [wave,sum3]
  have H (v : F a) (k z : F b) :
      coeff col0 u (v,k,z) * sg (table (x,y,l) (v,k,z)) =
        if v=u then (chi a x.val u.val * chi b l.val z.val) *
          (chi b k.val z.val * chi b y.val k.val) else 0 := by
    by_cases hv : v=u
    · subst v
      simp only [coeff,col0,ite_true,table_sg,chi]
      ring
    · simp [coeff,col0,hv]
  simp_rw [H]
  have Hv (v : F a) : (∑ k : F b, ∑ z : F b,
      if v=u then (chi a x.val u.val * chi b l.val z.val) *
        (chi b k.val z.val * chi b y.val k.val) else 0) =
      if v=u then (2:ℤ)^b * sg (row0 u (x,y,l)) else 0 := by
    by_cases hv : v=u
    · simp only [hv,ite_true]
      rw [sum_comm]
      simp_rw [← mul_sum,low_shape,mul_ite,mul_zero]
      simp only [sum_ite_eq,mem_univ,ite_true,row0,sg_xor]
      change (chi a x.val u.val * chi b l.val y.val) * (2:ℤ)^b =
        (2:ℤ)^b * (chi a u.val x.val * chi b y.val l.val)
      rw [chi_sym a x.val u.val,chi_sym b l.val y.val]
      ring
    · simp [hv]
  simp_rw [Hv]
  simp

private theorem diff_wave {a b : ℕ} {z : F b} {P : Bank a b} (hP : baseShape z P)
    (u x : F a) (y l : F b) :
    wave P.1 u (x,y,l) - wave col0 u (x,y,l) =
      chi b l.val z.val *
        ∑ v : F a, chi a x.val v.val * ∑ k : F b, dCoeff z P.1 u v k * chi b y.val k.val := by
  unfold wave
  rw [← sum_sub_distrib,sum3]
  have H (v : F a) (k w : F b) :
      coeff P.1 u (v,k,w) * sg (table (x,y,l) (v,k,w)) -
        coeff col0 u (v,k,w) * sg (table (x,y,l) (v,k,w)) =
      if w=z then chi b l.val z.val *
        (chi a x.val v.val * (dCoeff z P.1 u v k * chi b y.val k.val)) else 0 := by
    by_cases hw : w=z
    · subst w
      simp only [ite_true,table_sg,dCoeff]
      ring
    · have h := hP (v,k,w) hw
      simp only [hw,ite_false,coeff,h,sub_self]
  simp_rw [H,sum_ite_eq',mem_univ,ite_true,← mul_sum]

private def revealRow {a b : ℕ} (z : F b) (X : Finset (F a)) (P : Bank a b) : Prop :=
  ∀ u i, i.2.1 ≠ z ∨ i.1 ∈ X → P.2 u i = row0 u i

private def revealCol {a b : ℕ} (z : F b) (U : Finset (F a)) (P : Bank a b) : Prop :=
  ∀ c, c.2.2 ≠ z ∨ c.1 ∉ U → P.1 c = col0 c

private def Fits {a b : ℕ} (z : F b) (X U : Finset (F a)) (P : Bank a b) : Prop :=
  Sharp P ∧ revealRow z X P ∧ revealCol z U P

private theorem dCoeff_grade {a b : ℕ} {z : F b} {X U : Finset (F a)} {P : Bank a b}
    (hP : Fits z X U P) (u v : F a) (k : F b) :
    dCoeff z P.1 u v k = chi b k.val z.val * dCoeff z P.1 u v 0 := by
  classical
  let H (v : F a) (y : F b) := ∑ k : F b, dCoeff z P.1 u v k * chi b y.val k.val
  have hz (y : F b) (hy : y ≠ z) (x : F a) :
      (∑ v : F a, H v y * chi a x.val v.val) = 0 := by
    have h := diff_wave (fun c hc => hP.2.2 c (Or.inl hc)) u x y 0
    rw [(sharp_wave P).mp hP.1, hP.2.1 u (x,y,0) (Or.inl hy), base_wave,sub_self] at h
    change 0 = chi b 0 z.val * ∑ v : F a, chi a x.val v.val * H v y at h
    rw [chi_zero,one_mul] at h
    simpa only [mul_comm] using h.symm
  have HH (y : F b) (hy : y ≠ z) : H v y = 0 := by
    have h := fourier a (fun v => H v y) v
    simp_rw [hz y hy,zero_mul,sum_const_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by positivity)
  have hS : (2:ℤ)^b ≠ 0 := by positivity
  have D (k : F b) : H v z * chi b z.val k.val = (2:ℤ)^b * dCoeff z P.1 u v k := by
    have h := fourier b (dCoeff z P.1 u v) k
    change (∑ x : F b, H v x * chi b x.val k.val) = _ at h
    rw [sum_eq_single z] at h
    · exact h
    · intro y _ hy
      rw [HH y hy,zero_mul]
    · simp
  have D0 := D 0
  change H v z * chi b z.val 0 = _ at D0
  rw [chi_sym b z.val 0,chi_zero,mul_one] at D0
  have Dk := D k
  rw [D0,chi_sym b z.val k.val] at Dk
  apply mul_left_cancel₀ hS
  linear_combination -Dk

private theorem coeff_base {a b : ℕ} (u v : F a) (k z : F b) :
    coeff (a := a) (b := b) col0 u (v,k,z) =
      chi b k.val z.val * coeff (a := a) (b := b) col0 u (v,0,z) := by
  by_cases H : v = u
  · change (if v=u then chi b k.val z.val else 0) =
      chi b k.val z.val * (if v=u then chi b 0 z.val else 0)
    rw [ite_eq_left H,ite_eq_left H,chi_zero,mul_one]
  · simp [coeff,col0,H]

private theorem erased_col {a b : ℕ} {z : F b} {X U : Finset (F a)} {P : Bank a b}
    (hP : Fits z X U P) (v : F a) (k : F b) :
    P.1 (v,k,z) = ((P.1 (v,0,z)).1,Bool.xor (P.1 (v,0,z)).2 (dot b k.val z.val)) := by
  let u := (P.1 (v,0,z)).1
  have hh := dCoeff_grade hP u v k
  unfold dCoeff at hh
  rw [coeff_base] at hh
  have he : coeff P.1 u (v,k,z) = chi b k.val z.val * sg (P.1 (v,0,z)).2 := by
    have h0 : coeff P.1 u (v,0,z) = sg (P.1 (v,0,z)).2 := by simp [coeff,u]
    rw [h0] at hh
    linear_combination hh
  have hlabel : (P.1 (v,k,z)).1 = u := by
    by_contra h
    have H := mul_ne_zero (sg_ne_zero (dot b k.val z.val)) (sg_ne_zero (P.1 (v,0,z)).2)
    exact H (by simpa only [chi,coeff,h,ite_false] using he.symm)
  apply Prod.ext
  · exact hlabel
  change (P.1 (v,k,z)).2 = Bool.xor (P.1 (v,0,z)).2 (dot b k.val z.val)
  apply sg_inj
  simp only [coeff,hlabel,ite_true] at he
  rw [he,sg_xor,mul_comm]
  rfl

private theorem dot_zero (h x : ℕ) : dot h 0 x = false :=
  sg_inj (chi_zero _ _)

private noncomputable def AfterCol {a b : ℕ} (z : F b) (f : F a → F a) (h : F a → Bool)
    (c : Sheet a b) : F a × Bool :=
  if c.2.2 = z then (f c.1,Bool.xor (h c.1) (dot b c.2.1.val z.val)) else col0 c

private theorem afterCol_card {a b : ℕ} (z : F b) (f : F a → F a) (h : F a → Bool) (u : F a) :
    (colFiber (AfterCol z f h) u).card =
      2^b * (((univ : Finset (F a)).filter (fun v => f v=u)).card + (2^b-1)) := by
  classical
  let I := (univ : Finset (F a)).filter (fun v => f v=u)
  let J := (univ : Finset (F b)).erase z
  let G := I ×ˢ ((univ : Finset (F b)) ×ˢ {z})
  let H := ({u} : Finset (F a)) ×ˢ ((univ : Finset (F b)) ×ˢ J)
  have hG : colFiber (AfterCol z f h) u = G ∪ H := by
    ext ⟨v,k,l⟩
    simp only [colFiber,mem_filter,mem_univ,true_and,G,H,mem_union,mem_product,
      mem_singleton,mem_erase,I,J]
    by_cases hl : l=z <;> simp [AfterCol,col0,hl]
  have hD : Disjoint G H := by
    apply disjoint_left.mpr
    rintro ⟨v,k,l⟩ hG hH
    have hz : l=z := (mem_singleton.mp (mem_product.mp (mem_product.mp hG).2).2)
    exact (mem_erase.mp (mem_product.mp (mem_product.mp hH).2).2).1 hz
  rw [hG,card_union_of_disjoint hD]
  have hJ : J.card = 2^b-1 := by simp [J,F,card_erase_of_mem]
  simp only [G,H,card_product,card_singleton,card_univ,Fintype.card_fin,mul_one,hJ,one_mul,F]
  change I.card * 2^b + 2^b * (2^b-1) = _
  rw [Nat.mul_add,Nat.mul_comm I.card]

private theorem labels_bij {a b : ℕ} {z : F b} {X U : Finset (F a)} {P : Bank a b}
    (hP : Fits z X U P) :
    Function.Bijective (fun v : F a => (P.1 (v,0,z)).1) := by
  classical
  let f (v : F a) := (P.1 (v,0,z)).1
  let h (v : F a) := (P.1 (v,0,z)).2
  have he : P.1 = AfterCol z f h := by
    funext c
    obtain ⟨v,k,l⟩ := c
    by_cases hl : l=z
    · subst l
      simpa only [AfterCol,ite_true] using erased_col hP v k
    · rw [hP.2.2 _ (Or.inl hl)]
      simp [AfterCol,hl]
  have hsize (u : F a) : ((univ : Finset (F a)).filter (fun v => f v=u)).card = 1 := by
    have h := fiber_sharp ((sharp_wave P).mp hP.1) u
    rw [he,afterCol_card] at h
    have hp : 0 < 2^b := by positivity
    rw [pow_two] at h
    have H : (((univ : Finset (F a)).filter (fun v => f v=u)).card + (2^b-1)) = 2^b :=
      Nat.eq_of_mul_eq_mul_left hp h
    omega
  have suf (u : F a) : ∃ v, (univ : Finset (F a)).filter (fun v => f v=u) = {v} :=
    card_eq_one.mp (hsize u)
  refine ⟨?_,?_⟩
  · intro u v h
    change f u = f v at h
    obtain ⟨x,hx⟩ := suf (f u)
    have hu : u ∈ ((univ : Finset (F a)).filter (fun y => f y=f u)) := by simp
    have hv : v ∈ ((univ : Finset (F a)).filter (fun y => f y=f u)) := by simp [h]
    rw [hx,mem_singleton] at hu hv
    exact hu.trans hv.symm
  · intro u
    obtain ⟨x,hx⟩ := suf u
    have hx' : x ∈ (univ : Finset (F a)).filter (fun y => f y=u) := hx.symm ▸ mem_singleton_self x
    exact ⟨x,(mem_filter.mp hx').2⟩

private noncomputable def AfterRow {a b : ℕ} (z : F b) (f : Equiv.Perm (F a)) (h : F a → Bool)
    (u : F a) (i : Sheet a b) : Bool :=
  if i.2.1 = z then Bool.xor (Bool.xor (h (f.symm u)) (dot a (f.symm u).val i.1.val))
    (dot b z.val i.2.2.val) else row0 u i

private theorem programmed_wave {a b : ℕ} (z : F b) (f : Equiv.Perm (F a)) (h : F a → Bool) :
    WaveLaw ((AfterCol z f h),(AfterRow z f h)) := by
  classical
  intro u i
  obtain ⟨x,y,l⟩ := i
  let col : Sheet a b → F a × Bool := AfterCol z f h
  have ds : baseShape z (col,(AfterRow z f h)) := by
    intro c hc
    change AfterCol z f h c = col0 c
    simp [AfterCol,hc]
  have H (v : F a) (k : F b) :
      dCoeff z col u v k =
        (if f v=u then sg (h v) else 0)*chi b k.val z.val -
          (if v=u then 1 else 0)*chi b k.val z.val := by
    dsimp only [dCoeff,col]
    rw [coeff, coeff]
    have hc : AfterCol z f h (v,k,z) = (f v,Bool.xor (h v) (dot b k.val z.val)) := by
      simp [AfterCol]
    rw [hc]
    change (if f v=u then sg (Bool.xor (h v) (dot b k.val z.val)) else 0) -
      (if v=u then chi b k.val z.val else 0) = _
    by_cases h₁ : f v=u <;> by_cases h₂ : v=u <;> simp [h₁,h₂,sg_xor,chi]
  have hsum (v : F a) :
      (∑ k : F b, dCoeff z col u v k * chi b y.val k.val) =
        ((if f v=u then sg (h v) else 0) - (if v=u then 1 else 0)) *
          (if y=z then (2:ℤ)^b else 0) := by
    simp_rw [H, ← sub_mul, mul_assoc, ← mul_sum, low_shape]
  have hdiff := diff_wave (P := (col,AfterRow z f h)) ds u x y l
  change wave col u (x,y,l) - wave col0 u (x,y,l) = _ at hdiff
  simp_rw [hsum] at hdiff
  rw [base_wave] at hdiff
  change wave col u (x,y,l) = _
  by_cases hy : y=z
  · subst y
    simp only [ite_true] at hdiff
    have hS (v : F a) : f v=u ↔ v=f.symm u :=
      ⟨fun h => f.injective (h.trans (f.apply_symm_apply u).symm),
        fun he => he.symm ▸ f.apply_symm_apply u⟩
    simp_rw [hS,sub_mul,mul_sub, sum_sub_distrib,ite_mul,mul_ite,zero_mul,mul_zero] at hdiff
    simp only [sum_ite_eq',mem_univ,ite_true] at hdiff
    simp only [AfterRow,ite_true,row0,sg_xor] at hdiff ⊢
    change wave col u (x,z,l) - (2:ℤ)^b*(chi a u.val x.val * chi b z.val l.val) =
      chi b l.val z.val * (chi a x.val (f.symm u).val * (sg (h (f.symm u))*(2:ℤ)^b) -
        chi a x.val u.val * (1*(2:ℤ)^b)) at hdiff
    change _ = (2:ℤ)^b*((sg (h (f.symm u))*chi a (f.symm u).val x.val)*chi b z.val l.val)
    rw [chi_sym b l.val z.val,chi_sym a x.val (f.symm u).val,chi_sym a x.val u.val] at hdiff
    linear_combination hdiff
  · simp [hy] at hdiff
    simpa [AfterRow,hy] using sub_eq_zero.mp hdiff

private theorem row_unique {a b : ℕ} {f : Sheet a b → F a × Bool}
    {x y : F a → Sheet a b → Bool} (hx : WaveLaw (f,x)) (hy : WaveLaw (f,y)) : x = y := by
  funext u i
  apply sg_inj
  exact mul_left_cancel₀ (show (2:ℤ)^b ≠ 0 by positivity) ((hx u i).symm.trans (hy u i))

private def Stays {a : ℕ} (U : Finset (F a)) (f : Equiv.Perm (F a)) (h : F a → Bool) : Prop :=
  ∀ v, v ∉ U → f v=v ∧ h v=false

private def Agrees {a : ℕ} (X : Finset (F a)) (f : Equiv.Perm (F a)) (h : F a → Bool) : Prop :=
  ∀ v x, x ∈ X → Bool.xor (h v) (dot a v.val x.val) = dot a (f v).val x.val

private theorem programmed_stays {a b : ℕ} (z : F b) (U : Finset (F a))
    (f : Equiv.Perm (F a)) (h : F a → Bool) :
    revealCol z U ((AfterCol z f h),(AfterRow z f h)) ↔ Stays U f h := by
  constructor
  · intro hp v hv
    have H := hp (v,0,z) (Or.inr hv)
    change AfterCol z f h (v,0,z)=col0 (v,0,z) at H
    simpa [AfterCol,col0,dot_zero] using H
  · intro hP c hc
    obtain ⟨v,k,w⟩ := c
    change (w ≠ z ∨ v ∉ U) at hc
    by_cases hw : w=z
    · subst w
      have hp := hP v (hc.resolve_left (by simp))
      simp [AfterCol,col0,hp.1,hp.2]
    · simp [AfterCol,hw]

private theorem xor_cancel_r : ∀ a b c : Bool, Bool.xor a c = Bool.xor b c ↔ a=b := by decide +kernel

private theorem programmed_agrees {a b : ℕ} (z : F b) (X : Finset (F a))
    (f : Equiv.Perm (F a)) (h : F a → Bool) :
    revealRow z X ((AfterCol z f h),(AfterRow z f h)) ↔ Agrees X f h := by
  constructor
  · intro he v x hx
    have q := he (f v) (x,z,0) (Or.inr hx)
    change AfterRow z f h (f v) (x,z,0) = row0 (f v) (x,z,0) at q
    simp only [AfterRow,ite_true,row0,f.symm_apply_apply] at q
    exact (xor_cancel_r _ _ _).mp q
  · intro hs u i hi
    obtain ⟨x,y,l⟩ := i
    change (y ≠ z ∨ x ∈ X) at hi
    by_cases hy : y=z
    · subst y
      have h' := hs (f.symm u) x (hi.resolve_left (by simp))
      rw [f.apply_symm_apply] at h'
      change AfterRow z f h u (x,z,l) = row0 u (x,z,l)
      simp [AfterRow,row0,h']
    · simp [AfterRow,hy]

private abbrev DataFit {a : ℕ} (X U : Finset (F a)) :=
  {p : Equiv.Perm (F a) × (F a → Bool) // Stays U p.1 p.2 ∧ Agrees X p.1 p.2}

private theorem parametrized {a b : ℕ} (z : F b) (X U : Finset (F a)) :
    Nat.card {P // Fits z X U P} = Nat.card (DataFit X U) := by
  classical
  let go (c : DataFit X U) : {P // Fits z X U P} :=
    ⟨(AfterCol z c.val.1 c.val.2,AfterRow z c.val.1 c.val.2),
      ⟨(sharp_wave _).mpr (programmed_wave z c.val.1 c.val.2),
       (programmed_agrees z X _ _).mpr c.property.2,
       (programmed_stays z U _ _).mpr c.property.1⟩⟩
  symm
  apply Nat.card_congr (Equiv.ofBijective go ⟨?_,?_⟩)
  · intro c d he
    apply Subtype.ext
    have h (v : F a) : (c.val.1 v,c.val.2 v) = (d.val.1 v,d.val.2 v) := by
      have H := congrArg (fun p : {P // Fits z X U P} => p.val.1 (v,0,z)) he
      simpa [go,AfterCol,dot_zero] using H
    exact Prod.ext (Equiv.ext (fun v => congrArg Prod.fst (h v))) (funext fun v => congrArg Prod.snd (h v))
  · intro c
    let f := Equiv.ofBijective (fun v => (c.val.1 (v,0,z)).1) (labels_bij c.property)
    let h (v : F a) := (c.val.1 (v,0,z)).2
    have hf : c.val.1 = AfterCol z f h := by
      funext i
      obtain ⟨v,k,l⟩ := i
      by_cases hl : l=z
      · subst l
        have H := erased_col c.property v k
        simpa [AfterCol,f,h] using H
      · simp only [AfterCol,hl,ite_false]
        exact c.property.2.2 _ (Or.inl hl)
    have hr : c.val.2 = AfterRow z f h := by
      have hP := (sharp_wave _).mp c.property.1
      have hw : WaveLaw (AfterCol z f h,c.val.2) := by
        simpa only [← hf,Prod.eta] using hP
      exact row_unique hw (programmed_wave z f h)
    have he : c.val = (AfterCol z f h,AfterRow z f h) := Prod.ext hf hr
    have hC := c.property
    rw [he] at hC
    exact ⟨⟨(f,h),⟨(programmed_stays z U _ _).mp hC.2.2,(programmed_agrees z X _ _).mp hC.2.1⟩⟩,Subtype.ext he.symm⟩

private def sig {a : ℕ} (X : Finset (F a)) (u : F a) : Finset (F a × F a) :=
  (X.product X).filter (fun xy => dot a u.val xy.1.val ≠ dot a u.val xy.2.val)

private theorem differences : ∀ a b c d : Bool,
    ((a ≠ b ↔ c ≠ d) ↔ Bool.xor a c = Bool.xor b d) := by decide +kernel

private theorem solve_flip : ∀ s a b : Bool, Bool.xor s a = b ↔ s = Bool.xor a b := by decide +kernel

private theorem sig_iff {a : ℕ} (X : Finset (F a)) (u v : F a) :
    sig X u = sig X v ↔ ∀ x ∈ X, ∀ y ∈ X,
      Bool.xor (dot a u.val x.val) (dot a v.val x.val) =
        Bool.xor (dot a u.val y.val) (dot a v.val y.val) := by
  constructor
  · intro he x hx y hy
    have h := congrArg (fun U : Finset _ => (x,y) ∈ U) he
    have h' := Iff.of_eq h
    have H : (x,y) ∈ X.product X := mem_product.mpr ⟨hx,hy⟩
    simp only [sig,mem_filter,H,true_and] at h'
    exact (differences _ _ _ _).mp h'
  · intro h
    ext ⟨x,y⟩
    by_cases hx : x ∈ X <;> by_cases hy : y ∈ X <;> simp [sig,hx,hy]
    exact (differences _ _ _ _).mpr (h x hx y hy)

private noncomputable def color {a : ℕ} (X U : Finset (F a)) (u : F a) :
    Finset (F a × F a) ⊕ F a := if u ∈ U then .inl (sig X u) else .inr u

private abbrev Paint {A C : Type} (g : A → C) := {p : Equiv.Perm A // ∀ x, g (p x) = g x}

private theorem color_stays {a : ℕ} (X U : Finset (F a)) (f : Equiv.Perm (F a)) :
    (∀ v, color X U (f v) = color X U v) ↔
      (∀ v, v ∉ U → f v=v) ∧ ∀ v, sig X (f v) = sig X v := by
  constructor
  · intro h
    have h' (v : F a) (hv : v ∉ U) : f v=v := by
      have hh := h v
      by_cases H : f v ∈ U <;> simp [color,hv,H] at hh
      exact hh
    refine ⟨h',?_⟩
    intro v
    by_cases hv : v ∈ U
    · have hh := h v
      by_cases H : f v ∈ U <;> simp [color,hv,H] at hh
      exact hh
    · rw [h' v hv]
  · rintro ⟨h,hh⟩ v
    by_cases hv : v ∈ U
    · have hp : f v ∈ U := by
        by_contra hn
        have e : f v = v := f.injective (h _ hn)
        exact hn (e.symm ▸ hv)
      simp [color,hv,hp,hh]
    · rw [h _ hv]

private theorem paint_count {A C : Type} [Fintype A] [Fintype C] (g : A → C) :
    Nat.card (Paint g) = ∏ c : C, (Nat.card {x // g x=c}).factorial := by
  classical
  let h (p : Paint g) (c : C) : Equiv.Perm {x // g x=c} :=
    { toFun := fun x => ⟨p.val x.val,(p.property _).trans x.property⟩
      invFun := fun x => ⟨p.val.symm x.val,by
        rw [← p.property (p.val.symm x.val),p.val.apply_symm_apply]
        exact x.property⟩
      left_inv := fun _ => Subtype.ext (p.val.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (p.val.apply_symm_apply _) }
  have H : Function.Bijective h := by
    constructor
    · intro p q he
      apply Subtype.ext
      apply Equiv.ext
      intro x
      exact congrArg (fun f : (c : C) → Equiv.Perm {x // g x=c} => (f (g x) ⟨x,rfl⟩).val) he
    · intro u
      let e := Equiv.sigmaFiberEquiv g
      let p := e.symm.trans ((Equiv.sigmaCongrRight u).trans e)
      have hp : ∀ x, g (p x) = g x := by
        intro x
        exact (u (g x) ⟨x,rfl⟩).property
      refine ⟨⟨p,hp⟩,?_⟩
      funext c
      apply Equiv.ext
      intro x
      apply Subtype.ext
      obtain ⟨x,hx⟩ := x
      subst c
      rfl
  rw [Nat.card_congr (Equiv.ofBijective h H),Nat.card_eq_fintype_card,Fintype.card_pi]
  simp only [Fintype.card_perm,Nat.card_eq_fintype_card]

private theorem count_paint {a : ℕ} (X U : Finset (F a)) :
    Nat.card (Paint (color X U)) =
      (U.image (sig X)).prod (fun v => ((U.filter (fun u => sig X u = v)).card).factorial) := by
  classical
  rw [paint_count,Fintype.prod_sum_type]
  have hR (v : F a) : (Nat.card {x // color X U x = Sum.inr v}).factorial = 1 := by
    by_cases hv : v ∈ U
    · have : IsEmpty {x // color X U x = Sum.inr v} := ⟨fun ⟨x,hx⟩ => by
        by_cases h : x ∈ U <;> simp [color,h] at hx
        exact h (hx.symm ▸ hv)⟩
      simp
    · let e : {x // color X U x = Sum.inr v} ≃ Unit :=
        ⟨fun _ => (),fun _ => ⟨v,by simp [color,hv]⟩,
          fun ⟨x,hx⟩ => Subtype.ext (by by_cases h : x ∈ U <;> simp [color,h] at hx; exact hx.symm),
          fun x => Subsingleton.elim _ _⟩
      rw [Nat.card_congr e]
      simp
  have hL (v : Finset (F a × F a)) :
      Nat.card {x // color X U x = Sum.inl v} = (U.filter fun u => sig X u=v).card := by
    rw [Nat.card_eq_fintype_card]
    apply Fintype.card_of_subtype
    intro x
    by_cases h : x ∈ U <;> simp [color,h]
  simp_rw [hL,hR,prod_const_one,mul_one]
  have H (v : Finset (F a × F a)) (_ : v ∈ (univ : Finset (Finset (F a × F a))))
      (h : ((U.filter (fun u => sig X u=v)).card).factorial ≠ 1) : v ∈ U.image (sig X) := by
    by_contra hn
    have he : U.filter (fun u => sig X u=v) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      exact hn (mem_image.mpr ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
    simp [he] at h
  have hh := prod_filter_of_ne (p := fun v => v ∈ U.image (sig X)) H
  simpa only [filter_mem_eq_inter,univ_inter] using hh.symm

private noncomputable def extendSign {a : ℕ} (U : Finset (F a)) (f : ↥U → Bool) (u : F a) :=
  if hu : u ∈ U then f ⟨u,hu⟩ else false

private theorem data_count {a : ℕ} (X U : Finset (F a)) :
    Nat.card (DataFit X U) = (if X = ∅ then 2^U.card else 1) * Nat.card (Paint (color X U)) := by
  classical
  by_cases he : X = ∅
  · subst X
    have h₀ (f : Equiv.Perm (F a)) (hh : ∀ v, v ∉ U → f v=v) :
        ∀ v, color ∅ U (f v)=color ∅ U v := (color_stays _ _ _).mpr ⟨hh,by simp [sig]⟩
    let go (p : DataFit ∅ U) : Paint (color ∅ U) × (↥U → Bool) :=
      (⟨p.val.1,h₀ _ (fun v h => (p.property.1 v h).1)⟩,fun u => p.val.2 u.val)
    have hgo : Function.Bijective go := by
      constructor
      · intro p q he
        apply Subtype.ext
        apply Prod.ext
        · exact congrArg (fun a : Paint (color ∅ U) × (↥U → Bool) => a.1.val) he
        · funext u
          by_cases hu : u ∈ U
          · exact congrArg (fun a : Paint (color ∅ U) × (↥U → Bool) => a.2 ⟨u,hu⟩) he
          · exact ((p.property.1 _ hu).2).trans ((q.property.1 _ hu).2).symm
      · rintro ⟨p,s⟩
        refine ⟨⟨(p.val,extendSign U s),⟨fun v h => ⟨((color_stays _ _ _).mp p.property).1 v h,
          by simp [extendSign,h]⟩,by simp [Agrees]⟩⟩,?_⟩
        exact Prod.ext (Subtype.ext rfl) (funext fun u => by simp [go,extendSign,u.property])
    rw [Nat.card_congr (Equiv.ofBijective go hgo),Nat.card_prod,Nat.card_fun]
    simp [Nat.card_eq_fintype_card,Nat.mul_comm]
  · obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr he
    let go (p : DataFit X U) : Paint (color X U) :=
      ⟨p.val.1,(color_stays _ _ _).mpr ⟨fun v h => (p.property.1 v h).1,fun v => Eq.symm ((sig_iff X v (p.val.1 v)).mpr
        (fun x hx y hy => ((solve_flip _ _ _).mp (p.property.2 v x hx)).symm.trans
          ((solve_flip _ _ _).mp (p.property.2 v y hy))))⟩⟩
    have hgo : Function.Bijective go := by
      constructor
      · intro p q e
        have hf : p.val.1=q.val.1 := congrArg Subtype.val e
        apply Subtype.ext
        apply Prod.ext hf
        funext u
        rw [(solve_flip _ _ _).mp (p.property.2 u x hx),(solve_flip _ _ _).mp (q.property.2 u x hx),hf]
      · intro p
        obtain ⟨h,hm⟩ := (color_stays X U p.val).mp p.property
        let s (u : F a) := Bool.xor (dot a u.val x.val) (dot a (p.val u).val x.val)
        refine ⟨⟨(p.val,s),⟨fun u hu => ⟨h u hu,?_⟩,?_⟩⟩,Subtype.ext rfl⟩
        · simp [s,h _ hu]
        · intro u y hy
          exact (solve_flip _ _ _).mpr ((sig_iff _ _ _).mp (hm u).symm x hx y hy)
    rw [Nat.card_congr (Equiv.ofBijective go hgo),ite_eq_right he,one_mul]

private theorem certificate {a b : ℕ} (z : F b) (X U : Finset (F a)) :
    ({P : Bank a b | Fits z X U P} : Set (Bank a b)).ncard =
      (if X = ∅ then 2^U.card else 1) *
      (U.image (sig X)).prod (fun v => ((U.filter (fun u => sig X u=v)).card).factorial) := by
  rw [Set.ncard_ofPred,parametrized,data_count,count_paint]

end PEqualNP.Outside.L_lib_2285_aux

theorem PEqualNP.Outside.L_lib_2285 :
    ∀ (a b : ℕ),
  let t := 2^a
  let s := 2^b
  let N := t*s^2
  let I := Fin t × (Fin s × Fin s)
  let Bank := (I → Fin t × Bool) × (Fin t → I → Bool)
  let dot := fun (h x y : ℕ) => decide (((Finset.range h).filter (fun l =>
    x.testBit l = true ∧ y.testBit l = true)).card % 2 = 1)
  let H := fun (i c : I) => Bool.xor (dot a i.1.val c.1.val)
    (Bool.xor (dot b i.2.1.val c.2.1.val) (dot b i.2.2.val c.2.2.val))
  let row := fun (u : Fin t) (i : I) =>
    Bool.xor (dot a u.val i.1.val) (dot b i.2.1.val i.2.2.val)
  let col := fun (c : I) => (c.1, dot b c.2.1.val c.2.2.val)
  ∀ (z : Fin s) (X U : Finset (Fin t)),
  let fits := fun (P : Bank) =>
    (2*(Finset.univ.sum (fun c : I => (Finset.univ.filter (fun i : I =>
      Bool.xor (P.2 (P.1 c).1 i) (P.1 c).2 = H i c)).card)) = N*(N+t*s)) ∧
    (∀ u i, i.2.1 ≠ z ∨ i.1 ∈ X → P.2 u i = row u i) ∧
    (∀ c, c.2.2 ≠ z ∨ c.1 ∉ U → P.1 c = col c)
  let sig := fun u : Fin t => (X.product X).filter (fun xy =>
    dot a u.val xy.1.val ≠ dot a u.val xy.2.val)
  ({P : Bank | fits P} : Set Bank).ncard =
    (if X = ∅ then 2^U.card else 1) *
      (U.image sig).prod (fun v => ((U.filter (fun u => sig u = v)).card).factorial) := by
  intro a b t s N I Bank dot H row col z X U
  exact L_lib_2285_aux.certificate z X U
