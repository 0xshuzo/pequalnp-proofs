import Mathlib

namespace MatchingRectangleFloor.UniformSamples
open Finset

theorem balance {P D : Type} [Fintype P] [Fintype D] [DecidableEq D]
    (f : P → D)
    (move : ∀ b c : D, ∃ e : Equiv.Perm P, ∀ p, f p=b ↔ f (e p)=c)
    (h : D → ℚ) :
    (Fintype.card D : ℚ) * ∑ p, h (f p) = (Fintype.card P : ℚ) * ∑ d,h d := by
  classical
  let cnt := fun d : D => ∑ p : P, if f p=d then (1:ℚ) else 0
  have equal (b c : D) : cnt b=cnt c := by
    obtain ⟨e,transport⟩ := move b c
    change (∑ p : P,if f p=b then (1:ℚ) else 0)=_
    calc
      _ = ∑ p : P, if f (e p)=c then (1:ℚ) else 0 := by
        apply sum_congr rfl
        intro p _
        simp only [transport]
      _ = _ := Equiv.sum_comp e (fun p => if f p=c then (1:ℚ) else 0)
  have decompose (g : D → ℚ) : (∑ p : P,g (f p))=∑ d : D,cnt d*g d := by
    simp only [cnt,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    simp [ite_mul]
  have total := decompose (fun _ => 1)
  simp at total
  rw [decompose]
  simp only [mul_sum,sum_mul]
  apply sum_congr rfl
  intro d _
  have eq : (Fintype.card D : ℚ)*cnt d=Fintype.card P := by
    rw [total]
    simp only [equal _ d,sum_const,card_univ,nsmul_eq_mul]
  rw [← mul_assoc,eq]

def post {V : Type} (s : Equiv.Perm V) : Equiv.Perm (Equiv.Perm V) where
  toFun p := p.trans s
  invFun p := p.trans s.symm
  left_inv := by intro p; ext x; simp
  right_inv := by intro p; ext x; simp

theorem one {V : Type} [Fintype V] [DecidableEq V] (a : V) (h : V → ℚ) :
    (Fintype.card V : ℚ) * ∑ p : Equiv.Perm V,h (p a) =
      (Fintype.card (Equiv.Perm V) : ℚ) * ∑ d,h d := by
  apply balance (fun p : Equiv.Perm V => p a) _ h
  intro b c
  let s := Equiv.swap b c
  refine ⟨post s,?_⟩
  intro p
  change p a=b ↔ s (p a)=c
  rw [← show s b=c from Equiv.swap_apply_left b c,s.injective.eq_iff]

theorem two_points {V : Type} [DecidableEq V] {a b x y : V} (hab : a≠b) (hxy : x≠y) :
    ∃ p : Equiv.Perm V,p a=x ∧ p b=y := by
  let s := Equiv.swap a x
  have h : s a=x := Equiv.swap_apply_left a x
  have ne : x≠s b := fun e => hab (s.injective (h.trans e))
  refine ⟨s.trans (Equiv.swap (s b) y),?_,Equiv.swap_apply_left _ _⟩
  change Equiv.swap (s b) y (s a)=x
  rw [h,Equiv.swap_apply_of_ne_of_ne ne hxy]

abbrev Distinct (V : Type) := {p : V × V // p.1≠p.2}

theorem two {V : Type} [Fintype V] [DecidableEq V] (a b : V) (ab : a≠b)
    (h : Distinct V → ℚ) :
    (Fintype.card (Distinct V) : ℚ) *
      ∑ p : Equiv.Perm V,h ⟨(p a,p b),fun eq => ab (p.injective eq)⟩ =
      (Fintype.card (Equiv.Perm V) : ℚ) * ∑ d,h d := by
  let f (p : Equiv.Perm V) : Distinct V := ⟨(p a,p b),fun eq => ab (p.injective eq)⟩
  apply balance f _ h
  intro u v
  obtain ⟨s,s₁,s₂⟩ := two_points u.property v.property
  refine ⟨post s,?_⟩
  intro p
  constructor
  · intro eq
    apply Subtype.ext
    exact Prod.ext ((congrArg s (congrArg (fun z : Distinct V => z.val.1) eq)).trans s₁)
      ((congrArg s (congrArg (fun z : Distinct V => z.val.2) eq)).trans s₂)
  · intro eq
    apply Subtype.ext
    exact Prod.ext (s.injective ((congrArg (fun z : Distinct V => z.val.1) eq).trans s₁.symm))
      (s.injective ((congrArg (fun z : Distinct V => z.val.2) eq).trans s₂.symm))

end MatchingRectangleFloor.UniformSamples

namespace MatchingRectangleFloor.UniformSamples
open Finset

def diagonalEquiv (V : Type) [DecidableEq V] : V ⊕ Distinct V ≃ V × V where
  toFun
    | .inl x => (x,x)
    | .inr q => q.val
  invFun q := if h : q.1=q.2 then .inl q.1 else .inr ⟨q,h⟩
  left_inv := by rintro (x|q); · simp
                 · simp [q.property]
  right_inv := by rintro ⟨a,b⟩; by_cases h : a=b <;> simp [h]

theorem distinct_size (V : Type) [Fintype V] [DecidableEq V] :
    (Fintype.card (Distinct V) : ℚ) = (Fintype.card V : ℚ)*((Fintype.card V : ℚ)-1) := by
  have q := Fintype.card_congr (diagonalEquiv V)
  rw [Fintype.card_sum,Fintype.card_prod] at q
  have q' : (Fintype.card V : ℚ) + Fintype.card (Distinct V) =
      (Fintype.card V : ℚ) * Fintype.card V := by exact_mod_cast q
  linarith

theorem off_sum {V : Type} [Fintype V] [DecidableEq V] (a b : V → ℚ)
    (ha : ∑ x,a x=0) :
    (∑ q : Distinct V,a q.val.1*b q.val.2) = -∑ x,a x*b x := by
  let f := fun q : V × V => a q.1*b q.2
  have e := Equiv.sum_comp (diagonalEquiv V) f
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type] at e
  change (∑ x,a x*b x) + (∑ q : Distinct V,a q.val.1*b q.val.2) = ∑ i,∑ j,a i*b j at e
  simp only [←mul_sum,←sum_mul,ha,zero_mul] at e
  linarith

theorem permutation_variance {V : Type} [Fintype V] [DecidableEq V]
    (B : V → V → ℚ) (hcard : 0 < Fintype.card V)
    (rows : ∀ i,∑ x,B i x=0) (cols : ∀ x,∑ i,B i x=0) :
    ((Fintype.card V : ℚ)-1) * ∑ p : Equiv.Perm V,(∑ i,B i (p i))^2 =
      (Fintype.card (Equiv.Perm V) : ℚ) * ∑ i,∑ x,(B i x)^2 := by
  let k := (Fintype.card V : ℚ)
  let n := (Fintype.card (Equiv.Perm V) : ℚ)
  let cross := fun i j : V => ∑ x,B i x*B j x
  let prod := fun (p : Equiv.Perm V) (i j : V) => B i (p i)*B j (p j)
  have term (i j : V) : k*(k-1)*(∑ p,prod p i j)=
      n*((if i=j then k*cross i j else 0)-cross i j) := by
    by_cases e : i=j
    · subst j
      simp only [ite_true]
      have a := one i (fun x => B i x*B i x)
      change k*(∑ p,prod p i i)=n*cross i i at a
      ring_nf at a ⊢
      nlinarith [congrArg (fun t : ℚ => t*k) a]
    · have a := two i j e (fun q => B i q.val.1*B j q.val.2)
      rw [distinct_size,off_sum _ _ (rows i)] at a
      simpa [k,n,cross,prod,e] using a
  have all := Finset.sum_congr rfl (s₁ := (univ : Finset V))
    (fun i _ => Finset.sum_congr rfl (s₁ := (univ : Finset V)) (fun j _ => term i j))
  have rearrange : (∑ i,∑ j,∑ p,prod p i j)=∑ p : Equiv.Perm V,(∑ i,B i (p i))^2 := by
    calc
      _ = ∑ i,∑ p,∑ j,prod p i j := by apply sum_congr rfl;intro i _;rw [sum_comm]
      _ = ∑ p,∑ i,∑ j,prod p i j := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro p _
        simp only [prod,←mul_sum,←sum_mul,pow_two]
  have cancel : (∑ i,∑ j,cross i j)=0 := by
    unfold cross
    calc
      _ = ∑ i,∑ x,∑ j,B i x*B j x := by apply sum_congr rfl;intro i _;rw [sum_comm]
      _ = 0 := by simp [←mul_sum,cols]
  simp only [←mul_sum] at all
  rw [rearrange] at all
  have centered : (∑ i : V,∑ j : V,((if i=j then k*cross i j else 0)-cross i j)) =
      k * ∑ i,∑ x,B i x^2 := by
    simp only [sum_sub_distrib,cancel,sub_zero]
    simp [cross,←mul_sum,pow_two]
  rw [centered] at all
  have hk : 0<k := by dsimp only [k]; exact_mod_cast hcard
  change (k-1)*_ = n*_
  apply (mul_left_cancel₀ (ne_of_gt hk))
  linear_combination all

end MatchingRectangleFloor.UniformSamples

namespace MatchingRectangleFloor.UniformSamples
open Finset

theorem signed_cauchy {P : Type} [Fintype P] [DecidableEq P] (h : P → ℚ)
    (hn : 0 < Fintype.card P) (zero : ∑ p,h p=0) (U : Finset P) :
    (2 * ∑ p∈U,h p)^2 ≤ (Fintype.card P : ℚ) * ∑ p,h p^2 := by
  let t (p : P) := if p∈U then h p else -h p
  let s := ∑ p,t p
  let n := (Fintype.card P : ℚ)
  have ss : s=2*∑ p∈U,h p := by
    have form (p : P) : t p=2*(if p∈U then h p else 0) - h p := by
      by_cases a : p∈U <;> simp [a,t] <;> ring
    simp [s,form,sum_sub_distrib,←mul_sum,zero]
  have ts (p : P) : t p^2=h p^2 := by unfold t; split <;> ring
  have nonneg : 0 ≤ ∑ p,(n*t p-s)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have form (p : P) : (n*t p-s)^2 = n^2*h p^2 - (2*n*s)*t p+s^2 := by rw [←ts];ring
  simp only [form,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul] at nonneg
  change 0 ≤ n^2 * (∑ p,h p^2) - (2*n*s)*s + n*s^2 at nonneg
  have pos : 0<n := by dsimp [n];exact_mod_cast hn
  rw [←ss]
  apply (mul_le_mul_iff_right₀ pos).mp
  nlinarith

theorem energy {V : Type} [Fintype V] (B : V → V → ℚ) (u v : V → ℚ)
    (row : ∀ i,∑ x,B i x=0) (col : ∀ x,∑ i,B i x=0)
    (binary : ∀ i x,(B i x+u i+v x)^2=1/4) :
    4*(∑ i,∑ x,B i x^2) ≤ (Fintype.card V : ℚ)^2 := by
  have a : (∑ i,∑ x,u i*B i x)=0 := by simp [←mul_sum,row]
  have b : (∑ i,∑ x,v x*B i x)=0 := by rw [sum_comm];simp [←mul_sum,col]
  have cross (i x : V) : (B i x+u i+v x)^2 =
      B i x^2 + (u i+v x)^2 + 2*(u i*B i x) + 2*(v x*B i x) := by ring
  have t : (∑ i,∑ x,(B i x+u i+v x)^2) =
      (∑ i,∑ x,B i x^2) + ∑ i,∑ x,(u i+v x)^2 := by
    simp only [cross,sum_add_distrib,←mul_sum,a,b,row,mul_zero,add_zero,sum_const_zero]
  have pos : 0 ≤ ∑ i,∑ x,(u i+v x)^2 := sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
  simp only [binary,sum_const,card_univ,nsmul_eq_mul] at t
  nlinarith

theorem centered_sum {V : Type} [Fintype V] [DecidableEq V] (B : V → V → ℚ)
    (hc : 0 < Fintype.card V) (rows : ∀ i,∑ x,B i x=0) :
    (∑ p : Equiv.Perm V,∑ i,B i (p i))=0 := by
  have zero (i : V) : (∑ p : Equiv.Perm V,B i (p i))=0 := by
    have a := one i (B i)
    rw [rows i,mul_zero] at a
    exact (mul_eq_zero.mp a).resolve_left (by exact_mod_cast (Nat.ne_of_gt hc))
  rw [sum_comm]
  simp [zero]

theorem deviation {V : Type} [Fintype V] [DecidableEq V] (B : V → V → ℚ) (u v : V → ℚ)
    (hc : 1 < Fintype.card V) (row : ∀ i,∑ x,B i x=0) (col : ∀ x,∑ i,B i x=0)
    (binary : ∀ i x,(B i x+u i+v x)^2=1/4)
    (U : Finset (Equiv.Perm V)) :
    16*((Fintype.card V : ℚ)-1) * (∑ p∈U,∑ i,B i (p i))^2 ≤
      (Fintype.card (Equiv.Perm V) : ℚ)^2*(Fintype.card V : ℚ)^2 := by
  let k := (Fintype.card V : ℚ)
  let n := (Fintype.card (Equiv.Perm V) : ℚ)
  let S := (∑ p∈U,∑ i,B i (p i))
  let sq := ∑ p : Equiv.Perm V,(∑ i,B i (p i))^2
  let E := ∑ i,∑ x,B i x^2
  have hk := Nat.zero_lt_of_lt hc
  have H := signed_cauchy (fun (p : Equiv.Perm V) => ∑ i,B i (p i))
    Fintype.card_pos (centered_sum B hk row) U
  change (2*S)^2≤n*sq at H
  have Q := permutation_variance B hk row col
  change (k-1)*sq=n*E at Q
  have L := energy B u v row col binary
  change 4*E ≤ k^2 at L
  have hk' : 1≤k := by dsimp [k];exact_mod_cast (Nat.le_of_lt hc)
  have hh := mul_le_mul_of_nonneg_left H (show 0≤4*(k-1) by linarith)
  have ee := mul_le_mul_of_nonneg_left L (sq_nonneg n)
  change 16*(k-1)*S^2 ≤ n^2*k^2
  nlinarith [congrArg (fun z : ℚ => 4*n*z) Q]

end MatchingRectangleFloor.UniformSamples
namespace MatchingRectangleFloor.UniformSamples
open Finset

theorem binary_decomposition {V : Type} [Fintype V] [DecidableEq V] (A : V → V → ℚ)
    (bit : ∀ i j,A i j=0 ∨ A i j=1) (hc : 1 < Fintype.card V) :
    ∃ (B : V → V → ℚ) (u v : V → ℚ),
      (∀ i,∑ j,B i j=0) ∧ (∀ j,∑ i,B i j=0) ∧
      (∀ i j,(B i j+u i+v j)^2=1/4) ∧
      ∀ p : Equiv.Perm V,(Fintype.card V : ℚ)*(∑ i,B i (p i)) =
        Fintype.card V * (∑ i,A i (p i)) - ∑ i,∑ j,A i j := by
  let k := (Fintype.card V : ℚ)
  let M := ∑ i,∑ j,A i j
  let row := fun i => (∑ j,A i j)/k
  let col := fun j => (∑ i,A i j)/k
  let g := M / k^2
  let B := fun i j => A i j-row i-col j+g
  have kn : k≠0 := by dsimp [k];exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt hc))
  have rsum : (∑ i,row i)=M/k := by simp only [row,←sum_div,M]
  have csum : (∑ j,col j)=M/k := by simp only [col,←sum_div];rw [sum_comm] <;> rfl
  have scale : k*g=M/k := by dsimp [g];field_simp <;> ring
  refine ⟨B,fun i=>row i-1/2,fun j=>col j-g,?_,?_,?_,?_⟩
  · intro i
    simp only [B,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,csum]
    change (∑ j,A i j) - k*row i - M/k + k*g=0
    rw [scale]
    dsimp [row];field_simp <;> ring
  · intro j
    simp only [B,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,rsum]
    change (∑ i,A i j) - M/k - k*col j + k*g=0
    rw [scale]
    dsimp [col];field_simp <;> ring
  · intro i j
    rcases bit i j with e|e <;> dsimp [B] <;> rw [e] <;> ring
  · intro p
    have same := Equiv.sum_comp p col
    simp only [B,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,same,rsum,csum]
    change k*((∑ i,A i (p i)) - M/k - M/k + k*g)=k*(∑ i,A i (p i))-M
    rw [scale];field_simp <;> ring

end MatchingRectangleFloor.UniformSamples

namespace MatchingRectangleFloor.UniformSamples
open Finset

/-- For every binary square matrix and every subset of permutations,
the sum of the centered selected assignment weights obeys the sharp
variance-based bound used for singleton-image matching rectangles. -/
theorem binary_deviation {V : Type} [Fintype V] [DecidableEq V] (A : V → V → ℚ)
    (bit : ∀ i j,A i j=0 ∨ A i j=1) (hc : 1 < Fintype.card V)
    (U : Finset (Equiv.Perm V)) :
    16*((Fintype.card V : ℚ)-1) *
        (∑ p∈U, ((Fintype.card V : ℚ)*(∑ i,A i (p i))-(∑ i,∑ j,A i j)))^2
      ≤ (Fintype.card (Equiv.Perm V) : ℚ)^2*(Fintype.card V : ℚ)^4 := by
  obtain ⟨B,u,v,row,col,bin,e⟩ := binary_decomposition A bit hc
  have bound := deviation B u v hc row col bin U
  simp only [←e,←mul_sum]
  have scaled := mul_le_mul_of_nonneg_left bound (sq_nonneg (Fintype.card V : ℚ))
  nlinarith
end MatchingRectangleFloor.UniformSamples


namespace MatchingRectangleFloor.PermFiber

abbrev Rest {V : Type} (j : V) := {x : V // x≠j}
abbrev Fiber {V : Type} (j w : V) := {p : Equiv.Perm V // p j=w}

def fixEval {V : Type} [DecidableEq V] (j : V) (p : Equiv.Perm (Rest j)) (x : V) : V :=
  if h : x=j then j else (p ⟨x,h⟩).val

theorem fix_rest {V : Type} [DecidableEq V] (j : V) (p : Equiv.Perm (Rest j))
    (x : Rest j) : fixEval j p x = (p x).val := by simp [fixEval,x.property]

def extend {V : Type} [DecidableEq V] (j : V) (p : Equiv.Perm (Rest j)) : Fiber j j :=
  ⟨{ toFun := fixEval j p
     invFun := fixEval j p.symm
     left_inv := by
       intro x
       by_cases h : x=j
       · simp [h,fixEval]
       · let z : Rest j := ⟨x,h⟩
         change fixEval j p.symm (fixEval j p z) = z.val
         rw [fix_rest,fix_rest,p.symm_apply_apply]
     right_inv := by
       intro x
       by_cases h : x=j
       · simp [h,fixEval]
       · let z : Rest j := ⟨x,h⟩
         change fixEval j p (fixEval j p.symm z) = z.val
         rw [fix_rest,fix_rest,p.apply_symm_apply] },by simp [fixEval]⟩

def restrict {V : Type} (j : V) (p : Fiber j j) : Equiv.Perm (Rest j) where
  toFun x := ⟨p.val x,fun e => x.property (p.val.injective (e.trans p.property.symm))⟩
  invFun x := ⟨p.val.symm x,by
    intro h
    apply x.property
    exact (p.val.apply_symm_apply x.val).symm.trans ((congrArg p.val h).trans p.property)⟩
  left_inv x := Subtype.ext (p.val.symm_apply_apply x)
  right_inv x := Subtype.ext (p.val.apply_symm_apply x)

def fixedEquiv {V : Type} [DecidableEq V] (j : V) :
    Fiber j j ≃ Equiv.Perm (Rest j) where
  toFun := restrict j
  invFun := extend j
  left_inv p := by
    apply Subtype.ext
    ext x
    change fixEval j (restrict j p) x = p.val x
    by_cases h : x=j
    · simpa [fixEval,h] using p.property.symm
    · simp [fixEval,h,restrict]
  right_inv p := by
    ext x
    change fixEval j p x = (p x).val
    exact fix_rest j p x

def move {V : Type} (j w z : V) (s : Equiv.Perm V) (hs : s w=z) : Fiber j w ≃ Fiber j z where
  toFun p := ⟨p.val.trans s,by change s (p.val j)=z;rw [p.property,hs]⟩
  invFun p := ⟨p.val.trans s.symm,by change s.symm (p.val j)=w;rw [p.property,←hs,s.symm_apply_apply]⟩
  left_inv p := by apply Subtype.ext;ext x;simp
  right_inv p := by apply Subtype.ext;ext x;simp

def chart {V : Type} [DecidableEq V] (j w : V) : Fiber j w ≃ Equiv.Perm (Rest j) :=
  (move j w j (Equiv.swap w j) (Equiv.swap_apply_left w j)).trans (fixedEquiv j)

theorem coord {V : Type} [DecidableEq V] (j w : V) (p : Fiber j w) (d : Rest j) :
    ((chart j w p) d).val=Equiv.swap w j (p.val d) := rfl

theorem marked {V : Type} [DecidableEq V] (j w : V) (p : Fiber j w) (d u : Rest j) :
    p.val d ∈ ({w,Equiv.swap w j u} : Finset V) ↔ (chart j w p) d=u := by
  have new : p.val d ≠ w := fun e => d.property (p.val.injective (e.trans p.property.symm))
  simp only [Finset.mem_insert,Finset.mem_singleton,new,false_or]
  rw [←Subtype.val_inj,coord]
  constructor
  · intro h
    rw [h,Equiv.swap_apply_self]
  · intro h
    exact (Equiv.swap w j).injective (by rw [h,Equiv.swap_apply_self])

theorem card {V : Type} [Fintype V] [DecidableEq V] (j : V) :
    Fintype.card (Equiv.Perm V)=Fintype.card V*Fintype.card (Equiv.Perm (Rest j)) := by
  classical
  have e := Fintype.card_congr (Equiv.sigmaFiberEquiv (fun p : Equiv.Perm V => p j))
  have each (w : V) : Fintype.card (Fiber j w)=Fintype.card (Equiv.Perm (Rest j)) :=
    Fintype.card_congr (chart j w)
  rw [Fintype.card_sigma] at e
  change (∑ w : V,Fintype.card (Fiber j w))=Fintype.card (Equiv.Perm V) at e
  simpa [each] using e.symm

end MatchingRectangleFloor.PermFiber

namespace MatchingRectangleFloor.PermFiber
open Finset

theorem matrix_chart {K : Type} [Fintype K] [DecidableEq K]
    (T : Finset (K × K)) (p : Equiv.Perm K) :
    (∑ x∈T, if p x.1=x.2 then (Fintype.card K : ℚ)-1 else -1) =
    (Fintype.card K : ℚ) * (∑ i,if (i,p i)∈T then (1:ℚ) else 0) -
    (∑ i : K,∑ j : K,if (i,j)∈T then (1:ℚ) else 0) := by
  let v := fun (x : K × K) => if x∈T then (1:ℚ) else 0
  let k := (Fintype.card K : ℚ)
  calc
    _ = ∑ x : K × K, ((if p x.1=x.2 then k*v x else 0) - v x) := by
      have e : (∑ x∈T, if p x.1=x.2 then k-1 else -1) =
          ∑ x : K × K,if x∈T then (if p x.1=x.2 then k-1 else -1) else 0 := by simp
      rw [e]
      apply sum_congr rfl
      intro x _
      by_cases a : x∈T <;> by_cases b : p x.1=x.2 <;> simp [a,b,v]
    _ = _ := by
      simp only [sum_sub_distrib,Fintype.sum_prod_type]
      congr 1
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      simp [v,k]

theorem single_image_box {V : Type} [Fintype V] [DecidableEq V] (j w : V)
    (hk : 1 < Fintype.card (Rest j)) (S : Finset (Fiber j w)) (T : Finset (Rest j × Rest j)) :
    16*((Fintype.card (Rest j) : ℚ)-1) *
       (∑ p∈S,∑ c∈T, if p.val c.1∈({w,Equiv.swap w j c.2} : Finset V)
         then (Fintype.card (Rest j) : ℚ)-1 else -1)^2 ≤
      (Fintype.card (Equiv.Perm (Rest j)) : ℚ)^2 * (Fintype.card (Rest j) : ℚ)^4 := by
  let A := fun i k : Rest j => if (i,k)∈T then (1:ℚ) else 0
  have bin : ∀ i k,A i k=0 ∨ A i k=1 := by intro i k;by_cases e : (i,k)∈T <;> simp [A,e]
  have cap := MatchingRectangleFloor.UniformSamples.binary_deviation A bin hk (S.image (chart j w))
  rw [sum_image (fun _ _ _ _ e => (chart j w).injective e)] at cap
  have step (p : Fiber j w) :
      (∑ c∈T, if p.val c.1∈({w,Equiv.swap w j c.2} : Finset V)
         then (Fintype.card (Rest j) : ℚ)-1 else -1) =
      (Fintype.card (Rest j) : ℚ)*(∑ i,A i (chart j w p i)) - ∑ i,∑ k,A i k := by
    simp only [marked]
    exact matrix_chart T _
  simp only [step]
  exact cap

end MatchingRectangleFloor.PermFiber

namespace MatchingRectangleFloor.UniformSamples
open Finset

/-- Each of the two possible images of a rectangle output contributes at most
one quarter of the permutation count times the number of remaining vertices. -/
theorem one_partner {K : Type} [Fintype K] [DecidableEq K]
    (a : K) (D : Finset K) (U : Finset (Equiv.Perm K)) :
    4*(∑ p∈U, if p a∈D then (Fintype.card K : ℚ)-D.card else -(D.card : ℚ))
      ≤ (Fintype.card (Equiv.Perm K) : ℚ)*Fintype.card K := by
  classical
  let t := (D.card : ℚ)
  let k := (Fintype.card K : ℚ)
  let N := (Fintype.card (Equiv.Perm K) : ℚ)
  let I := fun x : K => if x∈D then (1:ℚ) else 0
  have tk : t ≤ k := by dsimp [t,k];exact_mod_cast D.card_le_univ
  have hk : 0 < k := by
    have hn : Nonempty K := ⟨a⟩
    dsimp [k];exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hn : 0 ≤ N := by dsimp [N];positivity
  have ht : 0 ≤ t := by dsimp [t];positivity
  have partition : (∑ x : K,I x)=t := by simp [I,t]
  have hit : k*(∑ p : Equiv.Perm K,I (p a))=N*t := by
    simpa only [partition] using one a I
  have score : (∑ p∈U, if p a∈D then k-t else -t) ≤
      (∑ p : Equiv.Perm K,I (p a))*(k-t) := by
    rw [sum_mul]
    calc
      _ ≤ ∑ p∈U,I (p a)*(k-t) := by
        apply sum_le_sum
        intro p _
        by_cases e : p a∈D <;> simp [I,e,ht]
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg (subset_univ U)
        intro p _ _
        exact mul_nonneg (by dsimp [I];split <;> norm_num) (sub_nonneg.mpr tk)
  have middle : 4*t*(k-t) ≤ k^2 := by nlinarith [sq_nonneg (k-2*t)]
  have product := mul_le_mul_of_nonneg_left middle hn
  have bound : k*(4*((∑ p : Equiv.Perm K,I (p a))*(k-t))) ≤ k*(N*k) := by
    calc
      _ = (k*(∑ p : Equiv.Perm K,I (p a)))*(4*(k-t)) := by ring
      _ = N*(4*t*(k-t)) := by rw [hit];ring
      _ ≤ N*k^2 := product
      _ = _ := by ring
  have e := (le_of_mul_le_mul_left bound hk)
  change 4*(∑ p∈U,if p a∈D then k-t else -t) ≤ N*k
  linarith

end MatchingRectangleFloor.UniformSamples

namespace MatchingRectangleFloor.PermFiber
open Finset
theorem parameterize {I K : Type} [Fintype I] [DecidableEq K]
    (f : I → K) (T : Finset K) (hit : ∀ x∈T,∃ i,f i=x) :
    ∃ B : Finset I, B.image f=T := by
  classical
  refine ⟨univ.filter (fun i => f i∈T),?_⟩
  ext x
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hi).2
  · intro h
    obtain ⟨i,rfl⟩ := hit x h
    exact mem_image.mpr ⟨i,by simp [h],rfl⟩


def rawColumn {V : Type} [DecidableEq V] (j w : V) (p : Rest j × Rest j) : V × Finset V :=
  (p.1.val, {w,Equiv.swap w j p.2.val})

theorem rawColumn_inj {V : Type} [DecidableEq V] (j w : V) :
    Function.Injective (rawColumn j w) := by
  intro x y e
  have ed := congrArg Prod.fst e
  have eq := congrArg Prod.snd e
  change ({w,Equiv.swap w j x.2.val} : Finset V) = {w,Equiv.swap w j y.2.val} at eq
  have h (u : Rest j) : Equiv.swap w j u.val ≠ w := by
    intro h
    apply u.property
    apply (Equiv.swap w j).injective
    exact h.trans (Equiv.swap_apply_right w j).symm
  have mem : Equiv.swap w j x.2.val∈({w,Equiv.swap w j y.2.val} : Finset V) := by rw [←eq];simp
  exact Prod.ext (Subtype.ext ed) (Subtype.ext ((Equiv.swap w j).injective (by simpa [h] using mem)))

theorem rawColumn_exists {V : Type} [DecidableEq V] (j w : V) (d : V) (Q : Finset V)
    (hd : d≠j) (hq : Q.card=2) (hw : w∈Q) :
    ∃ x : Rest j × Rest j, rawColumn j w x=(d,Q) := by
  have elem : ∃ v : V, v≠w ∧ Q={w,v} := by
    obtain ⟨a,b,ab,hs⟩ := Finset.card_eq_two.mp hq
    rw [hs] at hw
    rcases (by simpa using hw : w=a ∨ w=b) with ha | hb
    · subst w; exact ⟨b,Ne.symm ab,hs⟩
    · subst w; exact ⟨a,ab,by simpa [Finset.pair_comm] using hs⟩
  obtain ⟨v,vw,hv⟩ := elem
  have vj : Equiv.swap w j v≠j := by
    intro e
    exact vw ((Equiv.swap w j).injective (e.trans (Equiv.swap_apply_left w j).symm))
  refine ⟨(⟨d,hd⟩,⟨Equiv.swap w j v,vj⟩),?_⟩
  simp [rawColumn,Equiv.swap_apply_self,hv]

theorem fixed_image {V : Type} [Fintype V] [DecidableEq V] (j w : V)
    (hk : 1 < Fintype.card (Rest j)) (U : Finset (Equiv.Perm V)) (T : Finset (V × Finset V))
    (hu : ∀ p∈U,p j=w)
    (ht : ∀ c∈T,c.1≠j ∧ c.2.card=2 ∧ w∈c.2) :
    16*((Fintype.card (Rest j) : ℚ)-1) *
       (∑ p∈U,∑ c∈T, if p c.1∈c.2 then (Fintype.card (Rest j) : ℚ)-1 else -1)^2 ≤
      (Fintype.card (Equiv.Perm (Rest j)) : ℚ)^2 * (Fintype.card (Rest j) : ℚ)^4 := by
  obtain ⟨S,rfl⟩ := parameterize (fun p : Fiber j w => p.val) U (by
    intro p hp
    exact ⟨⟨p,hu p hp⟩,rfl⟩)
  obtain ⟨C,rfl⟩ := parameterize (rawColumn j w) T (by
    intro c hc
    exact rawColumn_exists j w c.1 c.2 (ht c hc).1 (ht c hc).2.1 (ht c hc).2.2)
  rw [sum_image (fun _ _ _ _ e => Subtype.ext e)]
  simp only [sum_image (fun _ _ _ _ e => rawColumn_inj j w e)]
  exact single_image_box j w hk S C

end MatchingRectangleFloor.PermFiber

namespace MatchingRectangleFloor.PermFiber
open Finset

theorem partner_sum {K : Type} [Fintype K] [DecidableEq K] (a : K)
    (D : Finset K) (p : Equiv.Perm K) :
    (∑ d∈D, if p d=a then (Fintype.card K : ℚ)-1 else -1) =
      if p.symm a∈D then (Fintype.card K : ℚ)-D.card else -(D.card : ℚ) := by
  have term (d : K) : (if p d=a then (Fintype.card K : ℚ)-1 else -1) =
      (if d=p.symm a then (Fintype.card K : ℚ) else 0)-1 := by
    by_cases h : d=p.symm a
    · simp [h]
    · have ne : p d≠a := fun eq => h ((p.symm_apply_apply d).symm.trans (congrArg p.symm eq))
      simp [h,ne]
  simp only [term,sum_sub_distrib]
  by_cases h : p.symm a∈D <;> simp [h]

theorem partner_fiber {V : Type} [Fintype V] [DecidableEq V] (j w : V) (a : Rest j)
    (S : Finset (Fiber j w)) (D : Finset (Rest j)) :
    4*(∑ p∈S,∑ d∈D, if p.val d∈({w,Equiv.swap w j a.val} : Finset V)
      then (Fintype.card (Rest j) : ℚ)-1 else -1) ≤
      (Fintype.card (Equiv.Perm (Rest j)) : ℚ)*Fintype.card (Rest j) := by
  let f := fun p : Fiber j w => (chart j w p).symm
  have inj : Function.Injective f := by
    intro p q h
    apply (chart j w).injective
    have eq := congrArg (fun σ : Equiv.Perm (Rest j) => σ.symm) h
    simpa [f] using eq
  have cap := MatchingRectangleFloor.UniformSamples.one_partner a D (S.image f)
  rw [sum_image (fun _ _ _ _ e => inj e)] at cap
  simp only [marked,partner_sum]
  exact cap

theorem partner_actual {V : Type} [Fintype V] [DecidableEq V] (j w v : V) (vw : v≠w)
    (U : Finset (Equiv.Perm V)) (D : Finset V)
    (hu : ∀ p∈U,p j=w) (hd : ∀ d∈D,d≠j) :
    4*(∑ p∈U,∑ d∈D, if p d∈({w,v} : Finset V)
      then (Fintype.card (Rest j) : ℚ)-1 else -1) ≤
      (Fintype.card (Equiv.Perm (Rest j)) : ℚ)*Fintype.card (Rest j) := by
  obtain ⟨S,rfl⟩ := parameterize (fun p : Fiber j w => p.val) U (by
    intro p hp;exact ⟨⟨p,hu p hp⟩,rfl⟩)
  obtain ⟨T,rfl⟩ := parameterize (fun p : Rest j => p.val) D (by
    intro d he;exact ⟨⟨d,hd d he⟩,rfl⟩)
  have hne : Equiv.swap w j v≠j := fun e => vw ((Equiv.swap w j).injective
    (e.trans (Equiv.swap_apply_left w j).symm))
  let a : Rest j := ⟨Equiv.swap w j v,hne⟩
  have cap := partner_fiber j w a S T
  simp only [a,Equiv.swap_apply_self] at cap
  simp only [sum_image (fun _ _ _ _ e => Subtype.ext e)]
  exact cap

theorem both_images {V : Type} [Fintype V] [DecidableEq V] (j w v : V) (vw : v≠w)
    (U : Finset (Equiv.Perm V)) (D : Finset V)
    (hu : ∀ p∈U,p j∈({w,v} : Finset V)) (hd : ∀ d∈D,d≠j) :
    2*(∑ p∈U,∑ d∈D, if p d∈({w,v} : Finset V)
      then (Fintype.card (Rest j) : ℚ)-1 else -1) ≤
      (Fintype.card (Equiv.Perm (Rest j)) : ℚ)*Fintype.card (Rest j) := by
  classical
  let A := U.filter fun p => p j=w
  let B := U.filter fun p => p j≠w
  have wa := partner_actual j w v vw A D (fun p hp => (mem_filter.mp hp).2) hd
  have vb := partner_actual j v w (Ne.symm vw) B D (by
    intro p hp
    exact (by simpa using hu p (mem_filter.mp hp).1 : p j=w ∨ p j=v).resolve_left (mem_filter.mp hp).2) hd
  rw [Finset.pair_comm v w] at vb
  let f := fun (p : Equiv.Perm V) => ∑ d∈D, if p d∈({w,v} : Finset V)
      then (Fintype.card (Rest j) : ℚ)-1 else -1
  have part : (∑ p∈A,f p) + (∑ p∈B,f p) = ∑ p∈U,f p := by
    dsimp only [A,B]
    rw [sum_filter,sum_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro p _
    by_cases h : p j=w <;> simp [h]
  change 2*(∑ p∈U,f p) ≤ _
  rw [←part]
  change 4*(∑ p∈A,f p) ≤ _ at wa
  change 4*(∑ p∈B,f p) ≤ _ at vb
  linarith

end MatchingRectangleFloor.PermFiber

namespace MatchingRectangleFloor.PermFiber
open Finset

def board (V : Type) [Fintype V] [DecidableEq V] : Finset (V × Finset V) :=
  univ ×ˢ (univ : Finset V).powersetCard 2

def weight {V : Type} [Fintype V] [DecidableEq V] (p : Equiv.Perm V) (c : V × Finset V) : ℚ :=
  if p c.1∈c.2 then (Fintype.card V : ℚ)-2 else -1

theorem board_mass {V : Type} [Fintype V] [DecidableEq V] :
    (∑ p : Equiv.Perm V,∑ c∈board V,weight p c) =
    (Fintype.card (Equiv.Perm V) : ℚ)*(Fintype.card V).choose 2*((Fintype.card V : ℚ)-2) := by
  classical
  have weight_id (p : Equiv.Perm V) (c : V × Finset V) :
      weight p c = (if p c.1∈c.2 then (Fintype.card V : ℚ)-1 else 0)-1 := by
    by_cases e : p c.1∈c.2 <;> simp [weight,e] <;> ring
  have per (p : Equiv.Perm V) (Q : Finset V) (h : Q.card=2) :
      (∑ d : V, weight p (d,Q)) = (Fintype.card V : ℚ)-2 := by
    have rename := Equiv.sum_comp p (fun x : V => if x∈Q then (Fintype.card V : ℚ)-1 else 0)
    simp only [weight_id,sum_sub_distrib]
    rw [rename]
    simp [h]
    <;> ring
  have row (p : Equiv.Perm V) : (∑ c∈board V,weight p c) =
      ((Fintype.card V).choose 2 : ℚ)*((Fintype.card V : ℚ)-2) := by
    rw [board,Finset.sum_product,Finset.sum_comm]
    calc
      _ = ∑ _q∈(univ : Finset V).powersetCard 2,((Fintype.card V : ℚ)-2) := by
        apply sum_congr rfl
        intro Q h
        exact per p Q (mem_powersetCard.mp h).2
      _ = _ := by simp [nsmul_eq_mul] <;> ring
  simp only [row,sum_const,card_univ,nsmul_eq_mul]
  ring

end MatchingRectangleFloor.PermFiber

namespace MatchingRectangleFloor.PermFiber
open Finset

theorem rest_card {V : Type} [Fintype V] [DecidableEq V] (j : V) :
    Fintype.card (Rest j)+1=Fintype.card V := by
  classical
  have hn : Nonempty V := ⟨j⟩
  have pos : 0 < Fintype.card V := Fintype.card_pos
  simp [Rest,Fintype.card_subtype_compl]
  <;> omega

/-- Cases for an actual legal rectangle. The square bound is only needed when
its signed mass is nonnegative. -/
theorem box_cases {V : Type} [Fintype V] [DecidableEq V] (j : V)
    (hm : 3 ≤ Fintype.card V)
    (U : Finset (Equiv.Perm V)) (T : Finset (V × Finset V))
    (ht : ∀ c∈T,c.2.card=2)
    (safe : ∀ p∈U,∀ c∈T,c.1≠j ∧ p j∈c.2)
    (nonneg : 0 ≤ ∑ p∈U,∑ c∈T,weight p c) :
    16*((Fintype.card V : ℚ)-2) *
       ((Fintype.card V : ℚ)*(∑ p∈U,∑ c∈T,weight p c))^2 ≤
      (Fintype.card (Equiv.Perm V) : ℚ)^2 * ((Fintype.card V : ℚ)-1)^4 := by
  classical
  let k := (Fintype.card (Rest j) : ℚ)
  let m := (Fintype.card V : ℚ)
  let N := (Fintype.card (Equiv.Perm (Rest j)) : ℚ)
  let P := (Fintype.card (Equiv.Perm V) : ℚ)
  let x := ∑ p∈U,∑ c∈T,weight p c
  have kr : k+1=m := by dsimp [k,m];exact_mod_cast rest_card j
  have pk : P=m*N := by dsimp [P,m,N];exact_mod_cast card j
  have kr' : k-1=m-2 := by linarith
  have kh : 1 < Fintype.card (Rest j) := by have h := rest_card j;omega
  have NN : 0 ≤ N := by dsimp [N];positivity
  have kk : 0 ≤ k := by dsimp [k];positivity
  have kw : ∀ (p : Equiv.Perm V) (c : V × Finset V), (if p c.1∈c.2 then (Fintype.card (Rest j) : ℚ)-1 else -1) =
      weight p c := by intro p c;unfold weight;change (if _ then k-1 else -1)=(if _ then m-2 else -1);rw [kr']
  have bound : 16*(k-1)*x^2 ≤ N^2*k^4 := by
    by_cases row : U.Nonempty
    · obtain ⟨p,hp⟩ := row
      by_cases same : ∀ r∈U,r j=p j
      · have q := fixed_image j (p j) kh U T same (fun c hc =>
          ⟨(safe p hp c hc).1,ht c hc,(safe p hp c hc).2⟩)
        simpa only [kw] using q
      · push_neg at same
        obtain ⟨s,hs,sn⟩ := same
        let w := p j
        let v := s j
        have vw : v≠w := sn
        have eqQ (c : V × Finset V) (hc : c∈T) : c.2={w,v} := by
          symm
          apply eq_of_subset_of_card_le
          · intro a ha
            rcases (by simpa using ha : a=w ∨ a=v) with rfl|rfl
            · exact (safe p hp c hc).2
            · exact (safe s hs c hc).2
          · rw [ht c hc]
            simp [Ne.symm vw]
        by_cases col : T.Nonempty
        · obtain ⟨c,hc⟩ := col
          have pair (r : Equiv.Perm V) (hr : r∈U) : r j∈({w,v}:Finset V) :=
            eqQ c hc ▸ (safe r hr c hc).2
          obtain ⟨D,hd⟩ := parameterize (fun d : V => (d,({w,v}:Finset V))) T
            (fun z hz => ⟨z.1,Prod.ext rfl (eqQ z hz).symm⟩)
          have dd (d : V) (he : d∈D) : d≠j := (safe p hp (d,({w,v}:Finset V))
            (hd ▸ mem_image_of_mem _ he)).1
          have cap := both_images j w v vw U D pair dd
          have xe : x=∑ r∈U,∑ d∈D,weight r (d,({w,v}:Finset V)) := by
            dsimp only [x]
            rw [←hd]
            have inj : Function.Injective (fun d : V => (d,({w,v}:Finset V))) :=
              fun _ _ e => congrArg Prod.fst e
            apply sum_congr rfl
            intro r _
            exact sum_image (fun _ _ _ _ e => inj e)
          have cap' : 2*x ≤ N*k := by
            rw [xe]
            simpa only [←kw] using cap
          have x0 : 0 ≤ x := nonneg
          have sqcap : (2*x)^2 ≤ (N*k)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr cap') (by positivity : 0 ≤ N*k+2*x)]
          have k1 : 0 ≤ k-1 := by
            have e : 1 ≤ k := by dsimp [k];exact_mod_cast (by omega : 1 ≤ Fintype.card (Rest j))
            linarith
          have prod := mul_le_mul_of_nonneg_left sqcap (show 0 ≤ 4*(k-1) by positivity)
          nlinarith [mul_nonneg (sq_nonneg (N*k)) (sq_nonneg (k-2))]
        · have empty := not_nonempty_iff_eq_empty.mp col
          simp [x,empty] <;> positivity
    · have empty := not_nonempty_iff_eq_empty.mp row
      simp [x,empty] <;> positivity
  change 16*(m-2)*(m*x)^2 ≤ P^2*(m-1)^4
  have scaled := mul_le_mul_of_nonneg_left bound (sq_nonneg m)
  rw [pk,←kr]
  rw [←kr] at scaled
  ring_nf at scaled ⊢
  exact scaled

end MatchingRectangleFloor.PermFiber

namespace MatchingRectangleFloor.PermFiber
open Finset

theorem bound_sum {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    (hm : 3 ≤ Fintype.card V)
    (ell : Equiv.Perm V → (V × Finset V) → L) (out : L → V)
    (rect : ∀ p r,∀ c∈board V,∀ d∈board V,ell p c=ell r d → ell p d=ell p c)
    (ok : ∀ p,∀ c∈board V, c.1≠out (ell p c) ∧ p (out (ell p c))∈c.2) :
    16*((Fintype.card V : ℚ)-2) *
      ((Fintype.card V : ℚ)*((Fintype.card (Equiv.Perm V) : ℚ)*(Fintype.card V).choose 2*
      ((Fintype.card V : ℚ)-2)))^2 ≤ (Fintype.card L : ℚ)^2 *
      (Fintype.card (Equiv.Perm V) : ℚ)^2*((Fintype.card V : ℚ)-1)^4 := by
  classical
  let U := fun l => (univ : Finset (Equiv.Perm V)).filter fun p => ∃ c∈board V,ell p c=l
  let T := fun l => (board V).filter fun c => ∃ p,ell p c=l
  let M := fun l => ∑ p∈U l,∑ c∈T l,weight p c
  let m := (Fintype.card V : ℚ)
  let N := (Fintype.card (Equiv.Perm V) : ℚ)
  let l := (Fintype.card L : ℚ)
  let tot := N*(Fintype.card V).choose 2*(m-2)
  have h3 : 3 ≤ m := by dsimp [m];exact_mod_cast hm
  have mm : 0 ≤ m := by linarith
  have ll : 0 ≤ l := by dsimp [l];positivity
  have t0 : 0 ≤ tot := by
    dsimp [tot,N]
    have e : 0 ≤ m-2 := by linarith
    positivity
  have active (a : L) (p : Equiv.Perm V) (c : V × Finset V) (hp : p∈U a) (hc : c∈T a) :
      ell p c=a := by
    obtain ⟨d,hd,ep⟩ := (mem_filter.mp hp).2
    obtain ⟨q,eq⟩ := (mem_filter.mp hc).2
    exact (rect p q d hd c (mem_filter.mp hc).1 (ep.trans eq.symm)).trans ep
  have expand (a : L) : M a=∑ p : Equiv.Perm V,∑ c∈board V,
      if ell p c=a then weight p c else 0 := by
    unfold M U T
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases seen : ∃ c∈board V,ell p c=a
    · rw [if_pos seen,sum_filter]
      apply sum_congr rfl
      intro c hc
      by_cases e : ell p c=a
      · simp [e,show ∃ q,ell q c=a from ⟨p,e⟩]
      · have nil : ¬∃ q,ell q c=a := fun q => e (active a p c (mem_filter.mpr ⟨mem_univ _,seen⟩)
            (mem_filter.mpr ⟨hc,q⟩))
        simp [nil,e]
    · rw [if_neg seen]
      symm
      apply sum_eq_zero
      intro c hc
      exact if_neg (fun e => seen ⟨c,hc,e⟩)
  have total : (∑ a,M a)=tot := by
    simp only [expand]
    rw [sum_comm]
    have collapse (p : Equiv.Perm V) :
        (∑ a : L,∑ c∈board V,if ell p c=a then weight p c else 0)=∑ c∈board V,weight p c := by
      rw [sum_comm]
      simp
    simp only [collapse]
    exact board_mass
  have existsV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let v := Classical.choice existsV
  obtain ⟨b,_,best⟩ := (univ : Finset L).exists_max_image M (univ_nonempty_iff.mpr ⟨ell 1 (v,∅)⟩)
  have tb : tot ≤ l*M b := by
    rw [←total]
    simpa [l,nsmul_eq_mul] using sum_le_sum (fun a (h : a∈(univ : Finset L)) => best a h)
  have bn : 0 ≤ M b := by
    by_contra! h
    have lid : 0 < l := by
      have : Nonempty L := ⟨ell 1 (v,∅)⟩
      dsimp [l];exact_mod_cast (Fintype.card_pos : 0 < Fintype.card L)
    linarith [mul_neg_of_pos_of_neg lid h]
  have bx := box_cases (out b) hm (U b) (T b) (fun c hc =>
    (mem_powersetCard.mp (mem_product.mp (mem_filter.mp hc).1).2).2)
    (fun p hp c hc => by simpa [active b p c hp hc] using ok p c (mem_filter.mp hc).1) bn
  change 16*(m-2)*(m*(M b))^2 ≤ N^2*(m-1)^4 at bx
  change 16*(m-2)*(m*tot)^2 ≤ l^2*N^2*(m-1)^4
  have w : 0 ≤ 16*(m-2)*m^2 := by
    have e : 0 ≤ m-2 := by linarith
    positivity
  have sq : tot^2 ≤ (l*M b)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr tb) (by positivity : 0 ≤ l*M b+tot)]
  have small := mul_le_mul_of_nonneg_left sq w
  have large := mul_le_mul_of_nonneg_left bx (sq_nonneg l)
  nlinarith only [small,large]

end MatchingRectangleFloor.PermFiber

namespace MatchingRectangleFloor.PermFiber
theorem choose_two_rat (n : ℕ) : 2*(n.choose 2 : ℚ)=(n : ℚ)*((n : ℚ)-1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.choose_succ_succ]
    simp only [Nat.choose_one_right,Nat.cast_add,Nat.cast_succ]
    nlinarith only [ih]
end MatchingRectangleFloor.PermFiber

namespace MatchingRectangleFloor.PairProfiles
open Finset
abbrev V (m : ℕ) := Fin m
abbrev Col (m : ℕ) := Finset (V m) × Finset (V m)
abbrev Legal {m : ℕ} (p : Col m) := p.1.card+p.2.card = m+1
structure Game (m : ℕ) (L : Type) where
  leaf : Equiv.Perm (V m) → Col m → L
  ans : L → V m
  rect : ∀ π σ p q, Legal p → Legal q → leaf π p=leaf σ q → leaf π q=leaf π p
  correct : ∀ π p, Legal p → ans (leaf π p) ∈ p.1 ∧ π (ans (leaf π p))∈p.2

theorem Game.omitted_weight {m : ℕ} {L : Type} [Fintype L] [DecidableEq L]
    (G : Game m L) (hm : 3 ≤ m) :
    4*(m : ℚ)^4*((m : ℚ)-2)^3 ≤ (Fintype.card L : ℚ)^2*((m : ℚ)-1)^2 := by
  classical
  let col := fun c : V m × Finset (V m) => ((univ.erase c.1),c.2)
  have legal (c) (hc : c∈PermFiber.board (V m)) : Legal (col c) := by
    have eq : c.2.card=2 := (mem_powersetCard.mp (mem_product.mp hc).2).2
    simp [Legal,col,eq,V] <;> omega
  have hm' : 3 ≤ Fintype.card (V m) := by simpa [V]
  have h := PermFiber.bound_sum hm' (fun p c => G.leaf p (col c)) G.ans
    (fun p r c hc d hd e => G.rect p r _ _ (legal c hc) (legal d hd) e)
    (fun p c hc => by
      have z := G.correct p (col c) (legal c hc)
      exact ⟨Ne.symm (mem_erase.mp z.1).1,z.2⟩)
  simp only [V,Fintype.card_fin] at h
  let N := (Fintype.card (Equiv.Perm (Fin m)) : ℚ)
  have choice := PermFiber.choose_two_rat m
  have ch : (m.choose 2 : ℚ)=(m : ℚ)*((m : ℚ)-1)/2 := by linarith
  rw [ch] at h
  have mn : 3 ≤ (m : ℚ) := by exact_mod_cast hm
  have npos : 0 < N := by dsimp [N];exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Equiv.Perm (Fin m)))
  have factor : 0 < N^2*((m : ℚ)-1)^2 := by
    have e : 0 < (m : ℚ)-1 := by linarith
    positivity
  have scaled : (N^2*((m : ℚ)-1)^2)*(4*(m : ℚ)^4*((m : ℚ)-2)^3) ≤
      (N^2*((m : ℚ)-1)^2)*((Fintype.card L : ℚ)^2*((m : ℚ)-1)^2) := by
    dsimp only [N]
    nlinarith only [h]
  exact le_of_mul_le_mul_left scaled factor

end MatchingRectangleFloor.PairProfiles
