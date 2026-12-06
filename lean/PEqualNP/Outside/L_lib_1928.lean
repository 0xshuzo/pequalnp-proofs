import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1928_aux

noncomputable section

open Finset

abbrev Mat := Fin 4 → Fin 5 → ℂ

abbrev Fourier := Fin 4 → Fin 5 → ℂ

def aa (w : ℂ) : Fin 4→ℂ := ![0,1,w,w^2]

def bb (w : ℂ) : Fin 4→ℂ := ![0,1,w^2,w]

def cc : Fin 4→ℂ := ![-3,1,1,1]

def coef (w A B C D : ℂ) : Fourier :=
  fun i => ![0,A*aa w i,C*bb w i,D*bb w i,B*aa w i]

def fft (z : ℂ) (F : Fourier) : Mat :=
  fun i j => ∑ m : Fin 5, F i m * z^(m.val*j.val)

def PermVal (R : Mat) : ℂ :=
  by
    classical
    exact ∑ f ∈ (Finset.univ : Finset (Fin 4→Fin 5)).filter Function.Injective,
      ∏ i : Fin 4, (1+R i (f i))

def sum4 (f : Fin 5→Fin 5→Fin 5→Fin 5→ℂ) : ℂ :=
  ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, f a b c d

def dot2 (F : Fourier) (i j : Fin 4) : ℂ :=
  ∑ a : Fin 5, ∑ b : Fin 5, if (a.val+b.val)%5=0 then F i a*F j b else 0

def dot3 (F : Fourier) (i j k : Fin 4) : ℂ :=
  ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5,
    if (a.val+b.val+c.val)%5=0 then F i a*F j b*F k c else 0

def dot4 (F : Fourier) : ℂ :=
  ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
    if (a.val+b.val+c.val+d.val)%5=0 then F 0 a*F 1 b*F 2 c*F 3 d else 0

def G2 (F : Fourier) : ℂ :=
  dot2 F 0 1+dot2 F 0 2+dot2 F 0 3+dot2 F 1 2+dot2 F 1 3+dot2 F 2 3

def G3 (F : Fourier) : ℂ :=
  dot3 F 0 1 2+dot3 F 0 1 3+dot3 F 0 2 3+dot3 F 1 2 3

def G4 (F : Fourier) : ℂ :=
  25*(dot2 F 0 1*dot2 F 2 3+dot2 F 0 2*dot2 F 1 3+dot2 F 0 3*dot2 F 1 2)-30*dot4 F

theorem roots (z : ℂ) (hz : IsPrimitiveRoot z 5) (k : ℕ) :
    (∑ j : Fin 5, z^(k*j.val)) = if k % 5=0 then 5 else 0 := by
  have hc : (z^k)^5=1 := by rw [←pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]
  have he : z^k=1 ↔ k % 5=0 := (hz.pow_eq_one_iff_dvd k).trans Nat.dvd_iff_mod_eq_zero
  simp_rw [pow_mul]
  by_cases hk : k % 5=0
  · simp [hk,he.mpr hk]
  · rw [ite_eq_right hk]
    let h := geom_sum_mul (z^k) 5
    have hh : ((∑ j∈Finset.range 5,(z^k)^j)*((z^k)-1))=0 := by
      simpa only [hc,sub_self] using h
    rw [Fin.sum_univ_eq_sum_range]
    exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr (fun hn => hk (he.mp hn)))

theorem rootNonzero (z : ℂ) (hz : IsPrimitiveRoot z 5) : z≠0 := by
  intro h
  have hh := hz.pow_eq_one
  rw [h,zero_pow (by decide : (5:ℕ)≠0)] at hh
  exact zero_ne_one hh

def inner (R : Mat) (i j : Fin 4) : ℂ := ∑ a : Fin 5, R i a * R j a

def third (R : Mat) (i j k : Fin 4) : ℂ := ∑ a : Fin 5, R i a * R j a * R k a

def fourth (R : Mat) : ℂ := ∑ a : Fin 5, R 0 a * R 1 a * R 2 a * R 3 a

theorem ing2 (z : ℂ) (hz : IsPrimitiveRoot z 5) (F : Fourier) (i j : Fin 4) :
    inner (fft z F) i j = 5*dot2 F i j := by
  calc
    _ = ∑ a : Fin 5, ∑ b : Fin 5, ∑ x : Fin 5,
        (F i a*F j b)*z^((a.val+b.val)*x.val) := by
      unfold inner fft
      simp_rw [sum_mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro x _
      rw [add_mul,pow_add]
      ring
    _ = _ := by
      simp_rw [←mul_sum,roots z hz,dot2,mul_sum]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      split_ifs <;> ring

theorem ing3 (z : ℂ) (hz : IsPrimitiveRoot z 5) (F : Fourier) (i j k : Fin 4) :
    third (fft z F) i j k = 5*dot3 F i j k := by
  calc
    _ = ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ x : Fin 5,
        (F i a*F j b*F k c)*z^((a.val+b.val+c.val)*x.val) := by
      unfold third fft
      calc
        _ = ∑ x : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5,
            (F i a*F j b*F k c)*z^((a.val+b.val+c.val)*x.val) := by
          apply sum_congr rfl; intro x _
          rw [sum_mul_sum, sum_mul]
          apply sum_congr rfl; intro a _
          rw [sum_mul]
          apply sum_congr rfl; intro b _
          rw [mul_sum]
          apply sum_congr rfl; intro c _
          simp only [add_mul,pow_add]
          ring
        _ = _ := by
          rw [sum_comm]
          apply sum_congr rfl; intro a _
          rw [sum_comm]
          apply sum_congr rfl; intro b _
          rw [sum_comm]
    _ = _ := by
      simp_rw [←mul_sum,roots z hz,dot3,mul_sum]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro c _
      split_ifs <;> ring

theorem ing4 (z : ℂ) (hz : IsPrimitiveRoot z 5) (F : Fourier) :
    fourth (fft z F) = 5*dot4 F := by
  calc
    _ = ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, ∑ x : Fin 5,
        (F 0 a*F 1 b*F 2 c*F 3 d)*z^((a.val+b.val+c.val+d.val)*x.val) := by
      unfold fourth fft
      calc
        _ = ∑ x : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
            (F 0 a*F 1 b*F 2 c*F 3 d)*z^((a.val+b.val+c.val+d.val)*x.val) := by
          apply sum_congr rfl; intro x _
          let f (a : Fin 5) := F 0 a*z^(a.val*x.val)
          let g (b : Fin 5) := F 1 b*z^(b.val*x.val)
          let h (c : Fin 5) := F 2 c*z^(c.val*x.val)
          let q (d : Fin 5) := F 3 d*z^(d.val*x.val)
          change (∑ a,f a)*(∑ b,g b)*(∑ c,h c)*(∑ d,q d)=_
          calc
            _ = ∑ a : Fin 5, (f a*(∑ b,g b)*(∑ c,h c)*(∑ d,q d)) := by
              simp only [sum_mul]
            _ = _ := by
              apply sum_congr rfl; intro a _
              calc
                _ = ∑ b : Fin 5, f a*g b*(∑ c,h c)*(∑ d,q d) := by
                  rw [show f a*(∑ b,g b)=∑ b,f a*g b from mul_sum _ _ _]
                  simp only [sum_mul]
                _ = _ := by
                  apply sum_congr rfl; intro b _
                  calc
                    _ = ∑ c : Fin 5, f a*g b*h c*(∑ d,q d) := by
                      rw [show f a*g b*(∑ c,h c)=∑ c,f a*g b*h c from mul_sum _ _ _]
                      rw [sum_mul]
                    _ = _ := by
                      apply sum_congr rfl; intro c _
                      rw [mul_sum]
                      apply sum_congr rfl; intro d _
                      simp only [f,g,h,q,add_mul,pow_add]
                      ring
        _ = _ := by
          rw [sum_comm]
          apply sum_congr rfl; intro a _
          rw [sum_comm]
          apply sum_congr rfl; intro b _
          rw [sum_comm]
          apply sum_congr rfl; intro c _
          rw [sum_comm]
    _ = _ := by
      simp_rw [←mul_sum,roots z hz,dot4,mul_sum]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro c _
      apply sum_congr rfl
      intro d _
      split_ifs <;> ring

def rsum (F : Mat) (i : Fin 4) : ℂ := ∑ j : Fin 5, F i j

def co (z : ℂ) (M : Mat) : Fourier :=
  fun i k => (∑ j : Fin 5, M i j*((z^j.val)⁻¹)^k.val)/5

theorem co0 (z : ℂ) (M : Mat) (h : ∀ i, rsum M i=0) (i : Fin 4) :
    co z M i 0 = 0 := by simp [co,rsum] at h ⊢; rw [h i]

theorem coColumn (z : ℂ) (M : Mat) (h : ∀ j, ∑ i : Fin 4, M i j=0) (k : Fin 5) :
    ∑ i : Fin 4, co z M i k=0 := by
  unfold co
  rw [←sum_div,sum_comm]
  simp_rw [←sum_mul,h,zero_mul,sum_const_zero,zero_div]

theorem fft0 (z : ℂ) (hz : IsPrimitiveRoot z 5) (F : Fourier) (h : ∀ i, F i 0=0) (i : Fin 4) :
    rsum (fft z F) i=0 := by
  unfold rsum fft
  rw [sum_comm]
  simp_rw [←mul_sum,roots z hz]
  have h5 (k : Fin 5) : k.val % 5=0 ↔ k=0 := by
    rw [Nat.mod_eq_of_lt k.isLt]
    exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  simp_rw [h5,mul_ite,mul_zero]
  simp [h]

set_option maxHeartbeats 800000 in
theorem invert (z : ℂ) (hz : IsPrimitiveRoot z 5) (M : Mat) : fft z (co z M)=M := by
  let hz0 := rootNonzero z hz
  funext i j
  unfold fft co
  have ht (k : Fin 5) :
      (∑ a : Fin 5, M i a*((z^a.val)⁻¹)^k.val)/5*z^(k.val*j.val)=
        ∑ a : Fin 5, M i a*((z^a.val)⁻¹)^k.val*z^(k.val*j.val)/5 := by
    rw [div_mul_eq_mul_div,sum_mul,sum_div]
  simp only [ht]
  rw [sum_comm]
  have hm (a : Fin 5) : ((z^a.val)⁻¹*z^j.val)^5=1 := by
    rw [mul_pow,inv_pow]
    have h1 (b : Fin 5) : (z^b.val)^5=1 := by
      rw [← pow_mul, Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow]
    rw [h1 j,h1 a,inv_one,mul_one]
  have heq (a : Fin 5) : (z^a.val)⁻¹*z^j.val=1 ↔ a=j := by
    rw [mul_comm,←div_eq_mul_inv,div_eq_iff (pow_ne_zero _ hz0),one_mul]
    exact ⟨fun h => Fin.ext (hz.pow_inj a.isLt j.isLt h.symm),fun h => by rw [h]⟩
  have hs (a : Fin 5) :
      (∑ k : Fin 5, ((z^a.val)⁻¹*z^j.val)^k.val) = if a=j then (5:ℂ) else 0 := by
    by_cases ha : a=j
    · have e := (heq a).mpr ha
      rw [ite_eq_left ha]
      simp only [e,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
      norm_num
    · rw [ite_eq_right ha,Fin.sum_univ_eq_sum_range]
      have hh := geom_sum_mul ((z^a.val)⁻¹*z^j.val) 5
      rw [hm,sub_self] at hh
      exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr (fun h => ha ((heq a).mp h)))
  have hc (a : Fin 5) : (∑ k : Fin 5, M i a * ((z^a.val)⁻¹)^k.val * (z^j.val)^k.val)/5 =
      (if a=j then M i a else 0) := by
    have hs' : (∑ k : Fin 5, M i a * ((z^a.val)⁻¹)^k.val * (z^j.val)^k.val) =
        M i a*∑ k : Fin 5, ((z^a.val)⁻¹*z^j.val)^k.val := by
      rw [mul_sum]
      apply sum_congr rfl; intro k _
      rw [mul_pow]; ring
    rw [hs',hs]
    split_ifs <;> ring
  have hh (a : Fin 5) :
      (∑ k : Fin 5, M i a*((z^a.val)⁻¹)^k.val*z^(k.val*j.val)/5)=
        (if a=j then M i a else 0) := by
    rw [← hc]
    simp only [sum_div]
    apply sum_congr rfl; intro k _
    rw [Nat.mul_comm k.val j.val,pow_mul]
  calc
    _ = ∑ a : Fin 5, if a=j then M i a else 0 := by
      apply sum_congr rfl; intro a _
      exact hh a
    _ = _ := by simp

theorem basisVec (w : ℂ) (hw : w^2+w+1=0) (f : Fin 4→ℂ) (hf : ∑ i,f i=0) :
    ∃ A B C : ℂ, ∀ i, f i=A*aa w i+B*bb w i+C*cc i := by
  have hd : w^2-w≠0 := by
    intro he
    have h' : w*(w-1)=0 := by linear_combination he
    rcases mul_eq_zero.mp h' with h'|h'
    · rw [h'] at hw
      norm_num at hw
    · have h'' := sub_eq_zero.mp h'
      rw [h''] at hw
      norm_num at hw
  let C := -f 0/3
  let B := (f 2-C-w*(f 1-C))/(w^2-w)
  let A := f 1-C-B
  have hB : (w^2-w)*B = f 2-C-w*(f 1-C) := by
    dsimp only [B]
    rw [mul_comm,div_mul_cancel₀ _ hd]
  have hsum : f 0+f 1+f 2+f 3=0 := by
    simpa [Fin.sum_univ_succ,add_assoc] using hf
  refine ⟨A,B,C,?_⟩
  intro i
  fin_cases i <;> change _ = _
  · change f 0 = A*0+B*0+C*(-3); dsimp only [C]; ring
  · change f 1 = A*1+B*1+C*1; dsimp only [A]; ring
  · change f 2 = A*w+B*(w^2)+C*1
    dsimp only [A]
    linear_combination -hB
  · change f 3 = A*(w^2)+B*w+C*1
    have hC : 3*C = -f 0 := by dsimp only [C]; ring
    have h2 : (A+B)*(w^2+w+1)=0 := by rw [hw,mul_zero]
    dsimp only [A] at *
    linear_combination -h2 + hB - hC + hsum

def δ {n : ℕ} (u v : Fin n) : ℂ := if u=v then 1 else 0

abbrev Dist (a b c d : Fin 5) : Prop :=
  a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d

theorem δsum (a : Fin 5) : ∑ b : Fin 5, δ a b=1 := by
  simp [δ,eq_comm]

theorem δpick (f : Fin 5→ℂ) (a : Fin 5) :
    ∑ b : Fin 5, δ a b * f b=f a := by
  simp [δ,eq_comm,ite_mul]

theorem distIndicator (a b c d : Fin 5) :
  (if Dist a b c d then (1:ℂ) else 0) =
    1 - (δ a b + δ a c + δ a d + δ b c + δ b d + δ c d)
      + ((δ a b)*(δ a c)+(δ a b)*(δ a d)+(δ a c)*(δ a d)+(δ b c)*(δ b d))*2
      + (δ a b)*(δ c d)+(δ a c)*(δ b d)+(δ a d)*(δ b c)
      - 6*(δ a b)*(δ a c)*(δ a d) := by
  classical
  by_cases h1 : a=b <;> by_cases h2 : a=c <;> by_cases h3 : a=d <;>
    by_cases h4 : b=c <;> by_cases h5 : b=d <;> by_cases h6 : c=d <;>
    simp_all [δ,Dist] <;> norm_num

def cells : (Fin 4→Fin 5) ≃ Fin 5 × Fin 5 × Fin 5 × Fin 5 where
  toFun f := (f 0,f 1,f 2,f 3)
  invFun p := ![p.1,p.2.1,p.2.2.1,p.2.2.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a,b,c,d⟩; rfl

theorem injCells (a b c d : Fin 5) :
    Function.Injective ![a,b,c,d] ↔ Dist a b c d := by
  constructor
  · intro h
    unfold Dist
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
      intro h' <;>
      first
      | exact (by decide : (0:Fin 4)≠1) (h h')
      | exact (by decide : (0:Fin 4)≠2) (h h')
      | exact (by decide : (0:Fin 4)≠3) (h h')
      | exact (by decide : (1:Fin 4)≠2) (h h')
      | exact (by decide : (1:Fin 4)≠3) (h h')
      | exact (by decide : (2:Fin 4)≠3) (h h')
  · rintro ⟨h1,h2,h3,h4,h5,h6⟩ i j hij
    fin_cases i <;> fin_cases j <;> simp_all

theorem permFour (M : Mat) :
    PermVal M = ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      (if Dist a b c d then (1+M 0 a)*(1+M 1 b)*(1+M 2 c)*(1+M 3 d) else 0) := by
  classical
  unfold PermVal
  rw [sum_filter]
  have H := Equiv.sum_comp cells.symm
    (fun f : Fin 4→Fin 5 => if Function.Injective f then ∏ i : Fin 4, (1+M i (f i)) else 0)
  rw [← H,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro d _
  change (if Function.Injective ![a,b,c,d] then ∏ i : Fin 4, (1+M i (![a,b,c,d] i)) else 0)=_
  simp [injCells,Fin.prod_univ_succ,mul_assoc]

def Weight (F : Mat) (a b c d : Fin 5) := F 0 a*F 1 b*F 2 c*F 3 d

def PairTerm (F : Mat) (a b c d : Fin 5) : ℂ :=
  (δ a b + δ a c + δ a d + δ b c + δ b d + δ c d)*Weight F a b c d

def TripleTerm (F : Mat) (a b c d : Fin 5) : ℂ :=
  ((δ a b)*(δ a c)+(δ a b)*(δ a d)+(δ a c)*(δ a d)+(δ b c)*(δ b d))*2*Weight F a b c d

def PairPairTerm (F : Mat) (a b c d : Fin 5) : ℂ :=
  ((δ a b)*(δ c d)+(δ a c)*(δ b d)+(δ a d)*(δ b c))*Weight F a b c d

def AllTerm (F : Mat) (a b c d : Fin 5) : ℂ :=
  6*(δ a b)*(δ a c)*(δ a d)*Weight F a b c d

theorem rsums (M : Mat) (h : ∀ i, rsum M i=0) (F : Mat) (hF : F=fun i j => 1+M i j) :
    ∀ i, rsum F i=5 := by
  intro i
  simp only [hF,rsum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  rw [show ∑ j : Fin 5,M i j=0 from h i,add_zero]
  norm_num

theorem δdrop (f : Fin 5→ℂ) (a : Fin 5) :
    ∑ b : Fin 5, (if a=b then f b else 0)=f a := by
  simp [eq_comm]

theorem δdrop' (f : Fin 5→ℂ) (a : Fin 5) :
    ∑ b : Fin 5, (if b=a then f b else 0)=f a := by simp

theorem prod4Sums (F : Mat) :
    (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, Weight F a b c d) =
      rsum F 0*rsum F 1*rsum F 2*rsum F 3 := by
  unfold Weight rsum
  have H (x : Fin 5) :
      (∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, F 0 x * F 1 b * F 2 c * F 3 d) =
      F 0 x*(∑ b, F 1 b)*(∑ c, F 2 c)*(∑ d,F 3 d) := by
    simp only [←mul_sum]
    have hh (b : Fin 5) :
        (∑ c : Fin 5, (F 0 x*F 1 b*F 2 c)*(∑ d : Fin 5,F 3 d)) =
        (F 0 x*F 1 b*(∑ c : Fin 5,F 2 c))*(∑ d : Fin 5,F 3 d) := by
      rw [←sum_mul,←mul_sum]
    simp only [hh,←sum_mul,←mul_sum]
  simp only [H,sum_mul]

def val (F : Mat) (a b c d : Fin 5) :=
  let a1 := F 0 a
  let b1 := F 1 b
  let c1 := F 2 c
  let d1 := F 3 d
  a1*b1*c1*d1

theorem weightedPick (F : Mat) (i j k l : Fin 4) (h : ∀ a, rsum F a=5) :
    (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5,
      F i a*F j a*F k b*F l c) = 25*inner F i j := by
  unfold inner rsum at *
  simp_rw [←mul_sum,h]
  rw [show (∑ x : Fin 5, ∑ y : Fin 5, F i x*F j x*F k y*5) =
    ∑ x : Fin 5, (F i x*F j x*5)*∑ y : Fin 5, F k y by
    apply sum_congr rfl; intro x _; rw [mul_sum]; apply sum_congr rfl; intro y _; ring]
  simp only [h,mul_sum]
  apply sum_congr rfl; intro x _; ring

theorem weightedPick3 (F : Mat) (i j k l : Fin 4) (h : ∀ a, rsum F a=5) :
    (∑ a : Fin 5, ∑ b : Fin 5, F i a*F j a*F k a*F l b) = 5*third F i j k := by
  unfold third rsum at *
  simp_rw [←mul_sum,h]
  rw [mul_sum]
  try (apply sum_congr rfl; intro a _; ring)

theorem weightedPick4 (F : Mat) (i j k l : Fin 4) :
    (∑ a : Fin 5, ∑ b : Fin 5, F i a*F j a*(F k b*F l b)) =
      inner F i j*inner F k l := by
  unfold inner
  simp_rw [←mul_sum, sum_mul]

theorem swapAB (f : Fin 5→Fin 5→Fin 5→Fin 5→ℂ) :
    sum4 (fun a b c d => f b a c d)=sum4 f := by
  unfold sum4
  rw [sum_comm]

theorem swapBC (f : Fin 5→Fin 5→Fin 5→Fin 5→ℂ) :
    sum4 (fun a b c d => f a c b d)=sum4 f := by
  unfold sum4
  apply sum_congr rfl
  intro a _
  rw [sum_comm]

theorem swapCD (f : Fin 5→Fin 5→Fin 5→Fin 5→ℂ) :
    sum4 (fun a b c d => f a b d c)=sum4 f := by
  unfold sum4
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [sum_comm]

theorem sum4Add (f g : Fin 5→Fin 5→Fin 5→Fin 5→ℂ) :
    sum4 (fun a b c d => f a b c d+g a b c d)=sum4 f+sum4 g := by
  simp only [sum4,sum_add_distrib]

theorem sum4Sub (f g : Fin 5→Fin 5→Fin 5→Fin 5→ℂ) :
    sum4 (fun a b c d => f a b c d-g a b c d)=sum4 f-sum4 g := by
  simp only [sum4,sum_sub_distrib]

theorem sum4Mul (f : Fin 5→Fin 5→Fin 5→Fin 5→ℂ) (c : ℂ) :
    sum4 (fun a b d e => c*f a b d e)=c*sum4 f := by
  simp only [sum4,mul_sum]

theorem dropColumn (f : Fin 5→Fin 5→Fin 5→Fin 5→ℂ) :
    sum4 (fun a b c d => δ a d*f a b c d) =
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, f a b c a := by
  simp_rw [sum4,δ,ite_mul,one_mul,zero_mul,δdrop]

theorem dropBB (f : Fin 5→Fin 5→Fin 5→Fin 5→ℂ) :
    sum4 (fun a b c d => δ a b*f a b c d) =
      ∑ a : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, f a a c d := by
  rw [← swapBC (fun a b c d => δ a b*f a b c d)]
  rw [← swapCD (fun a b c d => δ a c*f a c b d)]
  exact dropColumn (fun a b c d => f a d b c)

theorem dropCC (f : Fin 5→Fin 5→Fin 5→Fin 5→ℂ) :
    sum4 (fun a b c d => δ a c*f a b c d) =
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ d : Fin 5, f a b a d := by
  rw [← swapCD (fun a b c d => δ a c*f a b c d)]
  exact dropColumn (fun a b d c => f a b c d)

theorem dropBC (f : Fin 5→Fin 5→Fin 5→Fin 5→ℂ) :
    sum4 (fun a b c d => δ b c*f a b c d) =
      ∑ b : Fin 5, ∑ a : Fin 5, ∑ d : Fin 5, f a b b d := by
  rw [← swapAB (fun a b c d => δ b c*f a b c d)]
  exact dropCC (fun a b c d => f b a c d)

theorem dropBD (f : Fin 5→Fin 5→Fin 5→Fin 5→ℂ) :
    sum4 (fun a b c d => δ b d*f a b c d) =
      ∑ b : Fin 5, ∑ a : Fin 5, ∑ c : Fin 5, f a b c b := by
  rw [← swapAB (fun a b c d => δ b d*f a b c d)]
  exact dropColumn (fun b a c d => f a b c d)

theorem dropCD (f : Fin 5→Fin 5→Fin 5→Fin 5→ℂ) :
    sum4 (fun a b c d => δ c d*f a b c d) =
      ∑ c : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5, f a b c c := by
  rw [← swapBC (fun a b c d => δ c d*f a b c d)]
  rw [← swapAB (fun a b c d => δ b d*f a c b d)]
  exact dropColumn (fun c a b d => f a b c d)

theorem δchain (F : Mat) : sum4 (AllTerm F)=6*fourth F := by
  have h (a b c d : Fin 5) : AllTerm F a b c d =
    δ a d*(δ a c*(δ a b*(6*Weight F a b c d))) := by unfold AllTerm; ring
  unfold sum4
  simp only [h]
  change sum4 (fun a b c d => δ a d*(δ a c*(δ a b*(6*Weight F a b c d))))=_
  rw [dropColumn]
  have hl (a b : Fin 5) : (∑ c : Fin 5, δ a c*(δ a b*(6*Weight F a b c a))) =
      δ a b*(6*Weight F a b a a) := δpick (fun c => δ a b*(6*Weight F a b c a)) a
  simp_rw [hl,δpick,Weight,fourth,mul_sum]

theorem pairTerms (F : Mat) (h : ∀ i, rsum F i=5) :
    sum4 (PairTerm F) =
      25*(inner F 0 1+inner F 0 2+inner F 0 3+inner F 1 2+inner F 1 3+inner F 2 3) := by
  unfold PairTerm
  simp_rw [add_mul,sum4Add]
  rw [dropBB,dropCC,dropColumn,dropBC,dropBD,dropCD]
  have hF (i : Fin 4) : (∑ a : Fin 5,F i a)=5 := h i
  unfold Weight
  rw [weightedPick F 0 1 2 3 h]
  have h02 : (∑ a : Fin 5, ∑ b : Fin 5, ∑ d : Fin 5,
      F 0 a * F 1 b * F 2 a * F 3 d) = 25*inner F 0 2 := by
    rw [← weightedPick F 0 2 1 3 h]
    apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _
    apply sum_congr rfl; intro d _; ring
  have h03 : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5,
      F 0 a * F 1 b * F 2 c * F 3 a) = 25*inner F 0 3 := by
    rw [← weightedPick F 0 3 1 2 h]
    apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _
    apply sum_congr rfl; intro c _; ring
  have h12 : (∑ b : Fin 5, ∑ a : Fin 5, ∑ d : Fin 5,
      F 0 a * F 1 b * F 2 b * F 3 d) = 25*inner F 1 2 := by
    rw [← weightedPick F 1 2 0 3 h]
    apply sum_congr rfl; intro b _; apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro d _; ring
  have h13 : (∑ b : Fin 5, ∑ a : Fin 5, ∑ c : Fin 5,
      F 0 a * F 1 b * F 2 c * F 3 b) = 25*inner F 1 3 := by
    rw [← weightedPick F 1 3 0 2 h]
    apply sum_congr rfl; intro b _; apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro c _; ring
  have h23 : (∑ c : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5,
      F 0 a * F 1 b * F 2 c * F 3 c) = 25*inner F 2 3 := by
    rw [← weightedPick F 2 3 0 1 h]
    apply sum_congr rfl; intro c _; apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro b _; ring
  rw [h02,h03,h12,h13,h23]
  ring

theorem tripleTerms (F : Mat) (h : ∀ i, rsum F i=5) :
    sum4 (TripleTerm F) =
      10*(third F 0 1 2+third F 0 1 3+third F 0 2 3+third F 1 2 3) := by
  unfold TripleTerm
  simp_rw [add_mul,sum4Add,mul_assoc]
  rw [dropBB,dropBB,dropCC,dropBC]
  simp_rw [δ,ite_mul,one_mul,zero_mul]
  have h1 : (∑ a : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      if a=c then 2*Weight F a a c d else 0) = 10*third F 0 1 2 := by
    have he (a : Fin 5) : (∑ c : Fin 5, ∑ d : Fin 5, if a=c then 2*Weight F a a c d else 0) =
        ∑ d : Fin 5, 2*Weight F a a a d := by
      rw [sum_comm]
      simp_rw [δdrop]
    simp_rw [he]
    unfold Weight
    rw [show (10:ℂ)=2*5 by norm_num,mul_assoc,←weightedPick3 F 0 1 2 3 h]
    simp_rw [mul_sum]
    try (apply sum_congr rfl; intro a _; apply sum_congr rfl; intro d _; ring)
  rw [h1]
  have h2 : (∑ a : Fin 5, ∑ c : Fin 5, 2*Weight F a a c a)=10*third F 0 1 3 := by
    rw [show (10:ℂ)=2*5 by norm_num,mul_assoc,←weightedPick3 F 0 1 3 2 h]
    simp_rw [mul_sum]
    apply sum_congr rfl; intro a _; apply sum_congr rfl; intro c _; unfold Weight; ring
  have h3 : (∑ a : Fin 5, ∑ b : Fin 5, 2*Weight F a b a a)=10*third F 0 2 3 := by
    rw [show (10:ℂ)=2*5 by norm_num,mul_assoc,←weightedPick3 F 0 2 3 1 h]
    simp_rw [mul_sum]
    apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _; unfold Weight; ring
  have h4 : (∑ b : Fin 5, ∑ a : Fin 5, 2*Weight F a b b b)=10*third F 1 2 3 := by
    rw [show (10:ℂ)=2*5 by norm_num,mul_assoc,←weightedPick3 F 1 2 3 0 h]
    simp_rw [mul_sum]
    apply sum_congr rfl; intro b _; apply sum_congr rfl; intro a _; unfold Weight; ring
  have hcollapse (a : Fin 5) :
      (∑ c : Fin 5, ∑ d : Fin 5, if a=d then 2*Weight F a a c d else 0) =
        ∑ c : Fin 5, 2*Weight F a a c a := by simp_rw [δdrop]
  simp only [hcollapse,δdrop,δdrop']
  rw [h2,h3,h4]
  ring

theorem pairPairTerms (F : Mat) :
    sum4 (PairPairTerm F) =
      inner F 0 1*inner F 2 3+inner F 0 2*inner F 1 3+inner F 0 3*inner F 1 2 := by
  unfold PairPairTerm
  simp_rw [add_mul,sum4Add,mul_assoc]
  rw [dropBB,dropCC,dropColumn]
  simp_rw [δ,ite_mul,one_mul,zero_mul,δdrop]
  congr 1
  · congr 1
    · rw [←weightedPick4]
      apply sum_congr rfl; intro a _; apply sum_congr rfl; intro c _; unfold Weight; ring
    · rw [←weightedPick4]
      apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _; unfold Weight; ring
  · rw [←weightedPick4]
    apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _; unfold Weight; ring

def shifts (M : Mat) : Mat := fun i j => 1+M i j

theorem simple2 (M : Mat) (h : ∀ i, rsum M i=0) (i j : Fin 4) :
      inner (shifts M) i j = 5+inner M i j := by
    unfold inner shifts rsum at *
    simp only [add_mul,mul_add,one_mul,mul_one,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,h]
    ring

theorem simple3 (M : Mat) (h : ∀ i, rsum M i=0) (i j k : Fin 4) :
      third (shifts M) i j k = 5+inner M i j+inner M i k+inner M j k+third M i j k := by
    unfold third inner shifts rsum at *
    simp only [add_mul,mul_add,one_mul,mul_one,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,h]
    ring

theorem simple4 (M : Mat) (h : ∀ i, rsum M i=0) :
      fourth (shifts M) = 5+inner M 0 1+inner M 0 2+inner M 0 3+inner M 1 2+inner M 1 3+inner M 2 3+
        third M 0 1 2+third M 0 1 3+third M 0 2 3+third M 1 2 3+fourth M := by
    unfold fourth third inner shifts rsum at *
    simp only [add_mul,mul_add,one_mul,mul_one,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,h]
    ring

theorem permFormula (M : Mat) (h : ∀ i, rsum M i=0) :
      PermVal M =
        120-6*(inner M 0 1+inner M 0 2+inner M 0 3+inner M 1 2+inner M 1 3+inner M 2 3)+
        4*(third M 0 1 2+third M 0 1 3+third M 0 2 3+third M 1 2 3)+
        (inner M 0 1*inner M 2 3+inner M 0 2*inner M 1 3+inner M 0 3*inner M 1 2)-6*fourth M := by
    rw [permFour]
    let F := shifts M
    have hF : ∀ i, rsum F i=5 := rsums M h F rfl
    have he (a b c d : Fin 5) :
        (if Dist a b c d then (1+M 0 a)*(1+M 1 b)*(1+M 2 c)*(1+M 3 d) else 0) =
        Weight F a b c d - PairTerm F a b c d + TripleTerm F a b c d +
          PairPairTerm F a b c d - AllTerm F a b c d := by
      have H := congrArg (fun x : ℂ => x*Weight F a b c d) (distIndicator a b c d)
      simp only [ite_mul,one_mul,zero_mul] at H
      change (if Dist a b c d then Weight F a b c d else 0)=_
      rw [H]
      unfold PairTerm TripleTerm PairPairTerm AllTerm
      ring
    simp_rw [he]
    change sum4 (fun a b c d => Weight F a b c d - PairTerm F a b c d + TripleTerm F a b c d +
      PairPairTerm F a b c d - AllTerm F a b c d)=_
    simp only [sum4Add,sum4Sub,pairTerms F hF,tripleTerms F hF,pairPairTerms]
    have hp : sum4 (Weight F)=625 := by
      unfold sum4
      rw [prod4Sums,hF,hF,hF,hF]
      norm_num
    have ha : sum4 (AllTerm F)=6*fourth F := δchain F
    rw [hp,ha]
    simp only [F,simple2 M h,simple3 M h,simple4 M h]
    ring

theorem permFFT (z : ℂ) (hz : IsPrimitiveRoot z 5) (F : Fourier) (h : ∀ i, F i 0=0) :
      PermVal (fft z F)=120-30*G2 F+20*G3 F+G4 F := by
    rw [permFormula _ (fft0 z hz F h)]
    simp only [ing2 z hz,ing3 z hz,ing4 z hz,G2,G3,G4]
    ring

def add (F U : Fourier) : Fourier := fun i j => F i j+U i j

def sc (s : ℂ) (F : Fourier) : Fourier := fun i j => s*F i j

theorem fftAdd (z : ℂ) (F U : Fourier) : fft z (add F U)=add (fft z F) (fft z U) := by
    funext i j
    simp only [fft,add,add_mul,sum_add_distrib]

theorem fftSc (z s : ℂ) (F : Fourier) : fft z (sc s F)=sc s (fft z F) := by
    funext i j
    simp only [fft,sc,mul_assoc,mul_sum]

theorem d2Scale (F : Fourier) (s : ℂ) (i j : Fin 4) : dot2 (sc s F) i j=s^2*dot2 F i j := by
    unfold dot2
    simp only [mul_sum]
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro b _
    simp only [sc]; split_ifs <;> ring

theorem d3Scale (F : Fourier) (s : ℂ) (i j k : Fin 4) : dot3 (sc s F) i j k=s^3*dot3 F i j k := by
    unfold dot3
    simp only [mul_sum]
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro b _
    apply sum_congr rfl; intro c _
    simp only [sc]; split_ifs <;> ring

theorem d4Scale (F : Fourier) (s : ℂ) : dot4 (sc s F)=s^4*dot4 F := by
    unfold dot4
    simp only [mul_sum]
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro b _
    apply sum_congr rfl; intro c _
    apply sum_congr rfl; intro d _
    simp only [sc]; split_ifs <;> ring

theorem sepDegrees (z : ℂ) (hz : IsPrimitiveRoot z 5) (F : Fourier) (h : ∀ i, F i 0=0)
      (H : ∀ s : ℂ, PermVal (fft z (sc s F))=120) :
      G2 F=0 ∧ G3 F=0 ∧ G4 F=0 := by
    have hh (s : ℂ) := H s
    have hw (s : ℂ) : -30*s^2*G2 F+20*s^3*G3 F+s^4*G4 F=0 := by
      have e := H s
      rw [permFFT z hz _ (by intro i; simp [sc,h i])] at e
      unfold G2 G3 G4 at *
      simp only [d2Scale,d3Scale,d4Scale] at e
      linear_combination e
    have h1 := hw 1
    have h2 := hw (-1)
    have h3 := hw 2
    constructor
    · linear_combination (-1/30)*h1+(-1/90)*h2+(1/360)*h3
    constructor
    · linear_combination (1/40)*h1-(1/40)*h2
    · linear_combination (-1/2)*h1+(1/6)*h2+(1/12)*h3

def fm (w : ℂ) (A B C : Fin 5→ℂ) : Fourier :=
    fun i j => A j*aa w i+B j*bb w i+C j*cc i

theorem basisMat (w : ℂ) (hw : w^2+w+1=0) (U : Fourier)
      (h : ∀ k, ∑ i : Fin 4,U i k=0) :
      ∃ A B C : Fin 5→ℂ, U=fm w A B C := by
    choose A B C hA using fun k => basisVec w hw (fun i => U i k) (h k)
    exact ⟨A,B,C,funext (fun i => funext (fun k => hA k i))⟩

def nonzeroModes (U : Fourier) : Fourier := fun i j => if j=0 then 0 else U i j

theorem nonzeroEq (U : Fourier) (h : ∀ i, U i 0=0) : nonzeroModes U=U := by
    funext i j
    by_cases he : j=0 <;> simp [nonzeroModes,he,h]

def pencil (w s t : ℂ) : Fourier := coef w s t (s+t) (s-t)

def mix (w : ℂ) (A B C : Fin 5→ℂ) (s t u : ℂ) : Fourier :=
    add (pencil w s t) (sc u (nonzeroModes (fm w A B C)))

def evalD (g : ℂ→ℂ) (l : Fin 4) : ℂ :=
    match l.val with
    | 0 => g 0
    | 1 => (g (-2)-8*g (-1)+8*g 1-g 2)/12
    | 2 => (g 1+g (-1)-2*g 0)/2
    | _ => (g 2-g (-2)-2*g 1+2*g (-1))/12

def lin (g : ℂ→ℂ) := evalD g 1

def c2 (A B : Fin 5→ℂ) (s t : ℂ) :=
    -3*A 2*s+3*A 2*t-3*A 3*s-3*A 3*t-3*B 1*t-3*B 4*s

def c3 (A B C : Fin 5→ℂ) (s t : ℂ) :=
    3*A 2*t^2+3*A 3*s^2+3*B 1*s^2+6*B 1*s*t+3*B 1*t^2+
    3*B 4*s^2-6*B 4*s*t+3*B 4*t^2+6*C 1*s^2-6*C 1*s*t+
    6*C 2*s^2+6*C 2*s*t+6*C 3*s*t-6*C 3*t^2+6*C 4*s*t+6*C 4*t^2

def c4 (C : Fin 5→ℂ) (s t : ℂ) :=
    90*((C 1-C 2-2*C 3+C 4)*s^3+(-3*C 1+2*C 2-2*C 3+C 4)*s^2*t+
      (C 1+2*C 2+2*C 3+3*C 4)*s*t^2+(-C 1-2*C 2+3*C 3+C 4)*t^3)

theorem w3 (w : ℂ) (h : w^2+w+1=0) : w^3=1 := by
    linear_combination (w-1)*h

theorem w2 (w : ℂ) (h : w^2+w+1=0) : w^2= -w-1 := by
    linear_combination h

theorem mode2 (F : Fourier) (i j : Fin 4) (h : ∀ i,F i 0=0) :
      dot2 F i j=F i 1*F j 4+F i 2*F j 3+F i 3*F j 2+F i 4*F j 1 := by
    norm_num [dot2,Fin.sum_univ_succ,h]
    ring

theorem norm3 (F : Fourier) (i j k : Fin 4) (h : ∀ i,F i 0=0) :
      dot3 F i j k =
      F i 1*F j 1*F k 3+F i 1*F j 2*F k 2+F i 1*F j 3*F k 1+
      F i 2*F j 1*F k 2+F i 2*F j 2*F k 1+F i 2*F j 4*F k 4+
      F i 3*F j 1*F k 1+F i 3*F j 3*F k 4+F i 3*F j 4*F k 3+
      F i 4*F j 2*F k 4+F i 4*F j 3*F k 3+F i 4*F j 4*F k 2 := by
    norm_num [dot3,Fin.sum_univ_succ,h]
    ring

theorem mixedZero (w : ℂ) (A B C : Fin 5→ℂ) (s t u : ℂ) (i : Fin 4) :
      mix w A B C s t u i 0=0 := by
    simp [mix,add,sc,pencil,coef,nonzeroModes]

theorem coefZero (w A B C D : ℂ) (i : Fin 4) : coef w A B C D i 0=0 := rfl

set_option maxHeartbeats 2500000 in
theorem linearTwoThree (w : ℂ) (hw : w^2+w+1=0)
      (A B C : Fin 5→ℂ) (s t : ℂ) :
      lin (fun u => G2 (mix w A B C s t u))=c2 A B s t ∧
      lin (fun u => G3 (mix w A B C s t u))=c3 A B C s t := by
    constructor
    · simp only [lin,evalD,G2]
      simp_rw [mode2 _ _ _ (mixedZero w A B C s t _)]
      norm_num [mix,add,sc,pencil,coef,nonzeroModes,fm,aa,bb,cc,c2,Fin.isValue,w2 w hw]
      ring_nf
      simp only [w2 w hw]
      ring
    · simp only [lin,evalD,G3]
      simp_rw [norm3 _ _ _ _ (mixedZero w A B C s t _)]
      norm_num [mix,add,sc,pencil,coef,nonzeroModes,fm,aa,bb,cc,c3,Fin.isValue,w2 w hw]
      ring_nf
      simp only [w2 w hw,w3 w hw]
      ring

theorem firstRow (F : Fourier) (h : ∀ j,F 0 j=0) :
      G4 F=0 := by
    unfold G4 dot2 dot4
    simp [h]

set_option maxHeartbeats 2000000 in
theorem familyZero (w : ℂ) (hw : w^2+w+1=0) (A B C D : ℂ) :
      G2 (coef w A B C D)=0 ∧ G3 (coef w A B C D)=0 ∧ G4 (coef w A B C D)=0 := by
    constructor
    · simp only [G2]
      simp_rw [mode2 _ _ _ (coefZero w A B C D)]
      norm_num [coef,aa,bb,w2 w hw]
      ring_nf
      simp only [w2 w hw]
      ring
    · constructor
      · simp only [G3]
        simp_rw [norm3 _ _ _ _ (coefZero w A B C D)]
        norm_num [coef,aa,bb,w2 w hw]
        ring_nf
        simp only [w2 w hw,w3 w hw]
        ring
      · apply firstRow
        intro j
        fin_cases j <;> change _ = _ <;> simp [coef,aa,bb]

theorem linZero (f : ℂ→ℂ) (h : ∀ u, f u=0) : lin f=0 := by
    norm_num [lin,evalD,h]

theorem cFalse (d : ℕ) : d+1≠0 := by omega

theorem linAffine (a b c d e : ℂ) :
      lin (fun u=>a+b*u+c*u^2+d*u^3+e*u^4)=b := by norm_num [lin,evalD]; ring

def flipProj (F : Fourier) (a : Fin 5) : ℂ :=
    ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      if (a.val+b.val+c.val+d.val) % 5=0 then F 1 b*F 2 c*F 3 d else 0

theorem norm4 (F : Fourier) : dot4 F=∑ a : Fin 5,F 0 a*flipProj F a := by
    unfold dot4 flipProj
    simp only [mul_sum,mul_ite,mul_zero]
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro b _
    apply sum_congr rfl; intro c _
    apply sum_congr rfl; intro d _
    split_ifs <;> ring

def linPair (E Z : Fourier) (i j : Fin 4) :=
    ∑ a : Fin 5, ∑ b : Fin 5,
      if (a.val+b.val) % 5=0 then E i a*Z j b+Z i a*E j b else 0

theorem linAdd (f g : ℂ→ℂ) :
      lin (fun u=>f u+g u)=lin f+lin g := by norm_num [lin,evalD]; ring

theorem linMul (x : ℂ) (f : ℂ→ℂ) :
      lin (fun u=>x*f u)=x*lin f := by norm_num [lin,evalD]; ring

theorem linSum {ι : Type} (l : Finset ι) (f : ι→ℂ→ℂ) :
      lin (fun u => ∑ i∈l,f i u)=∑ i∈l,lin (f i) := by
    classical
    induction l using Finset.induction_on with
    | empty => simp [lin,evalD]
    | insert a l ha ih => simp [Finset.sum_insert ha,linAdd,ih]

theorem linPair2 (E Z : Fourier) (i j k l : Fin 4) :
      lin (fun u=>dot2 (add E (sc u Z)) i j*dot2 (add E (sc u Z)) k l)=
        linPair E Z i j*dot2 E k l+dot2 E i j*linPair E Z k l := by
    have dd (i j : Fin 4) (u : ℂ) :
        dot2 (add E (sc u Z)) i j=dot2 E i j+u*linPair E Z i j+u^2*dot2 Z i j := by
      unfold dot2 linPair
      simp only [mul_sum,←sum_add_distrib]
      apply sum_congr rfl; intro a _
      apply sum_congr rfl; intro b _
      simp only [add,sc]; split_ifs <;> ring
    simp_rw [dd]
    norm_num [lin,evalD]
    ring

def lin4 (E Z : Fourier) :=
    ∑ a : Fin 5, Z 0 a*flipProj E a

theorem linFourth (E Z : Fourier) (h : ∀ j,E 0 j=0) :
      lin (fun u => dot4 (add E (sc u Z)))=lin4 E Z := by
    unfold dot4 lin4 flipProj
    simp only [linSum]
    simp only [mul_sum]
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro b _
    apply sum_congr rfl; intro c _
    apply sum_congr rfl; intro d _
    by_cases he : (a.val+b.val+c.val+d.val) % 5=0
    · simp only [he,ite_true,add,sc,h,zero_add]
      norm_num [lin,evalD]
      ring
    · simp only [he,ite_false,mul_zero]
      norm_num [lin,evalD]

theorem pencilRow (w s t : ℂ) (j : Fin 5) : pencil w s t 0 j=0 := by
    fin_cases j <;> simp [pencil,coef,aa,bb]

theorem linPencilFour (w : ℂ) (A B C : Fin 5→ℂ) (s t : ℂ) :
      lin (fun u=>G4 (mix w A B C s t u)) =
        25*(linPair (pencil w s t) (nonzeroModes (fm w A B C)) 0 1*dot2 (pencil w s t) 2 3+
          linPair (pencil w s t) (nonzeroModes (fm w A B C)) 0 2*dot2 (pencil w s t) 1 3+
          linPair (pencil w s t) (nonzeroModes (fm w A B C)) 0 3*dot2 (pencil w s t) 1 2)-
        30*lin4 (pencil w s t) (nonzeroModes (fm w A B C)) := by
    have h0 (f g : ℂ→ℂ) : lin (fun u=>f u-g u)=lin f-lin g := by norm_num [lin,evalD]; ring
    simp only [G4,mix,h0,linMul,linAdd,linPair2,linFourth _ _ (pencilRow _ _ _)]
    have H (j : Fin 4) : dot2 (pencil w s t) 0 j=0 := by unfold dot2; simp [pencilRow]
    simp [H]

theorem reducedPair (w : ℂ) (A B C : Fin 5→ℂ) (s t : ℂ) (j : Fin 4) :
    linPair (pencil w s t) (nonzeroModes (fm w A B C)) 0 j =
    -3*(C 1*t*aa w j+C 2*(s-t)*bb w j+C 3*(s+t)*bb w j+C 4*s*aa w j) := by
  norm_num [linPair,pencil,coef,nonzeroModes,fm,aa,bb,cc,Fin.sum_univ_succ]
  ring

theorem pencilDot (w : ℂ) (s t : ℂ) (i j : Fin 4) :
    dot2 (pencil w s t) i j =
      (s*t)*(aa w i*aa w j+aa w i*aa w j)+
      ((s+t)*(s-t))*(bb w i*bb w j+bb w i*bb w j) := by
  have h0 : ∀ i, pencil w s t i 0=0 := coefZero _ _ _ _ _
  rw [mode2 _ _ _ h0]
  norm_num [pencil,coef]
  ring

set_option maxHeartbeats 1200000 in
theorem pencilProj (w : ℂ) (hw : w^2+w+1=0) (s t : ℂ) :
    flipProj (pencil w s t) 1 = s^3-3*s^2*t+6*s*t^2-t^3 ∧
    flipProj (pencil w s t) 2 = 4*s^3-3*s^2*t-3*s*t^2+3*t^3 ∧
    flipProj (pencil w s t) 3 = 3*s^3+3*s^2*t-3*s*t^2-2*t^3 ∧
    flipProj (pencil w s t) 4 = s^3+6*s^2*t+3*s*t^2+t^3 := by
  have hw4 : w^4=w := by linear_combination w*(w3 w hw)
  have hw5 : w^5=w^2 := by linear_combination w^2*(w3 w hw)
  have hw6 : w^6=1 := by rw [show (6:ℕ)=3*2 by decide,pow_mul,w3 w hw,one_pow]
  refine ⟨?_,?_,?_,?_⟩ <;>
    norm_num [flipProj,pencil,coef,aa,bb,Fin.sum_univ_succ] <;>
    ring_nf <;> simp only [hw4,hw5,hw6,w3 w hw,w2 w hw] <;> ring

set_option maxHeartbeats 2000000 in
theorem linearFour (w : ℂ) (hw : w^2+w+1=0)
      (A B C : Fin 5→ℂ) (s t : ℂ) :
      lin (fun u=>G4 (mix w A B C s t u))=c4 C s t := by
    rw [linPencilFour]
    simp only [pencilDot,reducedPair]
    obtain ⟨hp1,hp2,hp3,hp4⟩ := pencilProj w hw s t
    norm_num [lin4,nonzeroModes,fm,aa,bb,cc,c4,Fin.sum_univ_succ,hp1,hp2,hp3,hp4,w2 w hw]
    ring_nf
    simp only [w2 w hw,w3 w hw,show w^4=w by linear_combination w*(w3 w hw)]
    ring
theorem rigid (w : ℂ) (hw : w^2+w+1=0) (A B C : Fin 5→ℂ)
    (h : ∀ s t u : ℂ, G2 (mix w A B C s t u)=0 ∧
      G3 (mix w A B C s t u)=0 ∧ G4 (mix w A B C s t u)=0) :
    nonzeroModes (fm w A B C)=coef w (A 1) (A 4) (B 2) (B 3) := by
  have L₂ (s t : ℂ) : c2 A B s t=0 := (linearTwoThree w hw A B C s t).1.symm.trans
    (linZero _ (fun u => (h s t u).1))
  have L₃ (s t : ℂ) : c3 A B C s t=0 := (linearTwoThree w hw A B C s t).2.symm.trans
    (linZero _ (fun u => (h s t u).2.1))
  have L₄ (s t : ℂ) : c4 C s t=0 := (linearFour w hw A B C s t).symm.trans
    (linZero _ (fun u => (h s t u).2.2))
  have e₁ := L₄ 1 0
  have e₂ := L₄ 0 1
  have e₃ := L₄ 1 1
  have e₄ := L₄ 1 (-1)
  simp only [c4] at e₁ e₂ e₃ e₄
  have f₁ : C 1-C 2-2*C 3+C 4=0 := by linear_combination (1/90)*e₁
  have f₂ : -3*C 1+2*C 2-2*C 3+C 4=0 := by
    linear_combination (1/180)*e₃-(1/180)*e₄-(1/90)*e₂
  have f₃ : C 1+2*C 2+2*C 3+3*C 4=0 := by
    linear_combination (1/180)*e₃+(1/180)*e₄-(1/90)*e₁
  have f₄ : -C 1-2*C 2+3*C 3+C 4=0 := by linear_combination (1/90)*e₂
  have c₁ : C 1=0 := by linear_combination (2/25)*f₁-(11/50)*f₂+(1/10)*f₃-(4/25)*f₄
  have c₂ : C 2=0 := by linear_combination -(17/75)*f₁+(1/25)*f₂+(2/15)*f₃-(16/75)*f₄
  have c₃ : C 3=0 := by linear_combination -(16/75)*f₁-(2/25)*f₂+(1/15)*f₃+(7/75)*f₄
  have c₄ : C 4=0 := by linear_combination (4/15)*f₁+(1/10)*f₂+(1/6)*f₃+(2/15)*f₄
  have q₁ := L₂ 1 0
  have q₂ := L₂ 0 1
  have q₃ := L₃ 1 0
  have q₄ := L₃ 0 1
  have q₅ := L₃ 1 1
  simp only [c2,c3,c₁,c₂,c₃,c₄] at q₁ q₂ q₃ q₄ q₅
  have v₁ : A 2=0 := by linear_combination -(1/3)*q₁-(1/3)*q₂-(2/3)*q₃+(1/3)*q₄
  have v₂ : A 3=0 := by linear_combination -(1/3)*q₁-(1/3)*q₂-(1/3)*q₃
  have v₃ : B 1=0 := by linear_combination -(1/3)*q₂-(1/3)*q₃+(1/3)*q₄
  have v₄ : B 4=0 := by linear_combination -(1/3)*q₁-v₁-v₂
  funext i j
  fin_cases j <;> simp [nonzeroModes,fm,coef,c₁,c₂,c₃,c₄,v₁,v₂,v₃,v₄]

def family (w z A B C D : ℂ) : Mat :=
  fun i j => A*(aa w i*z^(1*j.val))+B*(aa w i*z^(4*j.val))+
    C*(bb w i*z^(2*j.val))+D*(bb w i*z^(3*j.val))

theorem familyFFT (w z A B C D : ℂ) : fft z (coef w A B C D)=family w z A B C D := by
  funext i j
  norm_num [fft,coef,family,Fin.sum_univ_succ]
  ring

theorem forward (w z : ℂ) (hw : w^2+w+1=0) (hz : IsPrimitiveRoot z 5) (M : Mat)
    (hR : ∀ i, rsum M i=0) (hC : ∀ j, ∑ i : Fin 4,M i j=0)
    (h : ∀ s t u : ℂ, PermVal (fun i j =>
      s*family w z 1 0 1 1 i j+t*family w z 0 1 1 (-1) i j+u*M i j)=120) :
    ∃ A B C D : ℂ, M=family w z A B C D := by
  obtain ⟨A,B,C,hF⟩ := basisMat w hw (co z M) (coColumn z M hC)
  have H : nonzeroModes (fm w A B C)=co z M := by
    rw [← hF,nonzeroEq _ (co0 z M hR)]
  have R (s t u : ℂ) : fft z (mix w A B C s t u)=
      fun i j => s*family w z 1 0 1 1 i j+t*family w z 0 1 1 (-1) i j+u*M i j := by
    rw [mix,fftAdd,fftSc,H,invert z hz,pencil,familyFFT]
    funext i j
    unfold add sc family
    ring
  have G (s t u : ℂ) : G2 (mix w A B C s t u)=0 ∧
      G3 (mix w A B C s t u)=0 ∧ G4 (mix w A B C s t u)=0 := by
    apply sepDegrees z hz _ (mixedZero _ _ _ _ _ _ _)
    intro v
    rw [fftSc,R]
    have he := h (v*s) (v*t) (v*u)
    convert he using 2
    funext i j
    unfold sc
    ring
  have hf := rigid w hw A B C G
  refine ⟨A 1,A 4,B 2,B 3,?_⟩
  rw [← familyFFT,← hf,H,invert z hz]

theorem backward (w z : ℂ) (hw : w^2+w+1=0) (hz : IsPrimitiveRoot z 5)
    (A B C D s t u : ℂ) :
    PermVal (fun i j =>
      s*family w z 1 0 1 1 i j+t*family w z 0 1 1 (-1) i j+
      u*family w z A B C D i j) = 120 := by
  let H := coef w (s+u*A) (t+u*B) (s+t+u*C) (s-t+u*D)
  have E : fft z H = fun i j =>
      s*family w z 1 0 1 1 i j+t*family w z 0 1 1 (-1) i j+
      u*family w z A B C D i j := by
    change fft z (coef w _ _ _ _) = _
    rw [familyFFT]
    funext i j
    unfold family
    ring
  rw [← E,permFFT _ hz _ (coefZero _ _ _ _ _)]
  obtain ⟨ha,hb,hc⟩ := familyZero w hw (s+u*A) (t+u*B) (s+t+u*C) (s-t+u*D)
  simp [H,ha,hb,hc]

end

end PEqualNP.Outside.L_lib_1928_aux

set_option maxHeartbeats 700000 in
theorem PEqualNP.Outside.L_lib_1928 :
    ∀ (ω ζ : ℂ), ω^2 + ω + 1 = 0 → IsPrimitiveRoot ζ 5 →
  let V := Fin 4 → Fin 5 → ℂ
  let a : Fin 4 → ℂ := ![0,1,ω,ω^2]
  let b : Fin 4 → ℂ := ![0,1,ω^2,ω]
  let mode := fun (v : Fin 4 → ℂ) (k : ℕ) (i : Fin 4) (j : Fin 5) =>
    v i * ζ^(k*j.val)
  let family := fun (A B C D : ℂ) (i : Fin 4) (j : Fin 5) =>
    A*mode a 1 i j + B*mode a 4 i j + C*mode b 2 i j + D*mode b 3 i j
  let X : V := family 1 0 1 1
  let Y : V := family 0 1 1 (-1)
  let level := fun (W : V) =>
    (∑ f ∈ (Finset.univ : Finset (Fin 4 → Fin 5)).filter Function.Injective,
      ∏ i : Fin 4, (1 + W i (f i))) = 120
  ∀ Z : V, (∀ i, ∑ j, Z i j = 0) → (∀ j, ∑ i, Z i j = 0) →
    ((∀ s t u : ℂ, level (fun i j => s*X i j + t*Y i j + u*Z i j)) ↔
      ∃ A B C D : ℂ, Z = family A B C D) := by
  intro w z hw hz
  dsimp only
  intro Z hR hC
  constructor
  · intro h
    apply L_lib_1928_aux.forward w z hw hz Z hR hC
    intro s t u
    have H := h s t u
    simpa only [L_lib_1928_aux.PermVal,L_lib_1928_aux.family,L_lib_1928_aux.aa,L_lib_1928_aux.bb] using H
  · rintro ⟨A,B,C,D,rfl⟩ s t u
    have H := L_lib_1928_aux.backward w z hw hz A B C D s t u
    simpa only [L_lib_1928_aux.PermVal,L_lib_1928_aux.family,L_lib_1928_aux.aa,L_lib_1928_aux.bb] using H
