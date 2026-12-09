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
