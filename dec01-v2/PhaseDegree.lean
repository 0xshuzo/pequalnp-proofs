import Mathlib
namespace MatchingRectangleFloor.Alternating
abbrev Cube : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × Cube n

instance instCube : ∀ n, Fintype (Cube n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => @instFintypeProd Bool (Cube n) _ (instCube n)

end MatchingRectangleFloor.Alternating
namespace MatchingRectangleFloor.Rademacher
open Finset Alternating

def poly : (n : ℕ) → (Cube n→ℚ) → Cube n → ℚ
  | 0,f,_ => f ()
  | n+1,f,x => poly n (fun a => f (false,a)) x.2+
      (if x.1 then -1 else 1)*poly n (fun a => f (true,a)) x.2
def cost : (n : ℕ) → (Cube n→ℚ) → ℚ
  | 0,f => (f ())^2
  | n+1,f => cost n (fun a => f (false,a))+3*cost n (fun a => f (true,a))
def weight : (n : ℕ) → Cube n → ℕ
  | 0,_ => 0
  | n+1,a => weight n a.2 + if a.1 then 1 else 0

theorem cost_sum (n : ℕ) (f : Cube n→ℚ) : cost n f=∑a : Cube n,(3:ℚ)^weight n a*(f a)^2 := by
  induction n with
  | zero => simp [Cube,cost,weight]
  | succ n ih =>
    change cost n _+3*cost n _=∑a : Bool × Cube n,(3:ℚ)^weight (n+1) a*(f a)^2
    rw [Fintype.sum_prod_type,Fintype.sum_bool,ih,ih]
    simp only [weight,Bool.false_eq_true,if_true,if_false,add_zero,show ∀ w : ℕ,(3:ℚ)^(w+1)=3^w*3 by intro w;exact pow_succ _ _,mul_sum]
    have term (a : Cube n) : 3*((3:ℚ)^weight n a*(f (true,a))^2)=(3:ℚ)^weight n a*3*(f (true,a))^2 := by ring
    simp only [term,add_comm]

theorem cost_pos (n : ℕ) (f : Cube n→ℚ) : 0≤cost n f := by rw [cost_sum];positivity

theorem cs {I : Type} [Fintype I] (a b : I→ℚ) :
    (∑i,a i*b i)^2≤(∑i,(a i)^2)*(∑i,(b i)^2) := by
  first
  | exact Finset.sum_mul_sq_le_sq_mul_sq univ a b
  | exact Finset.sum_mul_sq_le_sq_mul_sq a b univ
  | exact?

theorem fourth (n : ℕ) (f : Cube n→ℚ) :
    (∑x : Cube n,(poly n f x)^4) ≤ 2^n*(cost n f)^2 := by
  induction n with
  | zero => simp [Cube,poly,cost];ring_nf;exact le_rfl
  | succ n ih =>
    let A := poly n (fun a => f (false,a))
    let B := poly n (fun a => f (true,a))
    let X := cost n (fun a => f (false,a))
    let Y := cost n (fun a => f (true,a))
    let N := (2:ℚ)^n
    have px : 0≤X := cost_pos _ _
    have py : 0≤Y := cost_pos _ _
    have pn : 0≤N := by dsimp [N];positivity
    have x : (∑u,(A u)^4)≤N*X^2 := ih _
    have y : (∑u,(B u)^4)≤N*Y^2 := ih _
    have mixed := cs (fun u => (A u)^2) (fun u => (B u)^2)
    have p (a : ℚ) : (a^2)^2=a^4 := by ring
    simp only [p] at mixed
    have xy := mixed.trans (mul_le_mul x y (by positivity) (by positivity))
    have m : (∑u,(A u)^2*(B u)^2) ≤ N*X*Y := by
      have sq : (∑u,(A u)^2*(B u)^2)^2≤(N*X*Y)^2 := by nlinarith only [xy]
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp sq
    change (∑x : Bool × Cube n,(poly (n+1) f x)^4) ≤ 2^(n+1)*(X+3*Y)^2
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [poly,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul]
    change (∑u,(A u+ -B u)^4)+(∑u,(A u+B u)^4)≤_
    rw [←sum_add_distrib]
    have exp (u) : (A u+ -B u)^4+(A u+B u)^4=2*(A u)^4+12*((A u)^2*(B u)^2)+2*(B u)^4 := by ring
    rw [sum_congr rfl (fun u _ => exp u),pow_succ (2:ℚ) n]
    simp only [sum_add_distrib,←mul_sum]
    change _ ≤ (N*2)*(X+3*Y)^2
    nlinarith only [x,y,m,mul_nonneg pn (sq_nonneg Y)]

theorem degree_price (n h : ℕ) (f : Cube n→ℚ) (low : ∀a,h<weight n a → f a=0) :
    (∑x : Cube n,(poly n f x)^4) ≤ 2^n*((3:ℚ)^h*(∑a,(f a)^2))^2 := by
  have c : cost n f ≤ 3^h*(∑a,(f a)^2) := by
    rw [cost_sum,mul_sum]
    apply sum_le_sum
    intro a _
    by_cases hit : weight n a≤h
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hit) (sq_nonneg _)
    · simp [low a (by omega)]
  exact (fourth n f).trans (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (cost_pos n f) (by positivity)).mpr c) (by positivity))
end MatchingRectangleFloor.Rademacher
namespace MatchingRectangleFloor.Rademacher
open Finset Alternating
def phase : (n : ℕ) → Cube n→Cube n→ℚ
  | 0,_,_ => 1
  | n+1,a,x => (if a.1 && x.1 then -1 else 1)*phase n a.2 x.2
def complement : (n : ℕ) → Cube n ≃ Cube n
  | 0 => Equiv.refl _
  | n+1 => (Equiv.ofInvolutive Bool.not Bool.not_not).prodCongr (complement n)
def markAll : (n : ℕ) → Cube n
  | 0 => ()
  | n+1 => (true,markAll n)
theorem expansion (n : ℕ) (f : Cube n→ℚ) (x : Cube n) :
    poly n f x=∑a,phase n a x*f a := by
  induction n with
  | zero => simp [Cube,poly,phase]
  | succ n ih =>
    change poly n _ x.2+_=(∑a : Bool × Cube n,phase (n+1) a x*f a)
    rw [Fintype.sum_prod_type,Fintype.sum_bool,ih,ih,mul_sum]
    simp only [phase,Bool.false_and,Bool.true_and,Bool.false_eq_true,if_false,one_mul]
    rw [add_comm]
    congr 1 <;> apply sum_congr rfl <;> intro a _ <;> ring

theorem parity_shift (n : ℕ) (a x : Cube n) :
    phase n a x*phase n (markAll n) x=phase n (complement n a) x := by
  induction n with
  | zero => simp [Cube,phase,markAll,complement]
  | succ n ih =>
    have z := ih a.2 x.2
    rcases a with ⟨m,a⟩;rcases x with ⟨b,x⟩
    cases m <;> cases b <;> simp_all [phase,markAll,complement]

theorem phase_unit (n : ℕ) (a x : Cube n) : (phase n a x)^4=1 := by
  induction n with
  | zero => simp [phase]
  | succ n ih =>
    rcases a with ⟨m,a⟩;rcases x with ⟨b,x⟩
    cases m <;> cases b <;> simp [phase,mul_pow,ih]
theorem flip_twice (n : ℕ) (a : Cube n) : complement n (complement n a)=a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases a with ⟨b,a⟩;simp [complement,ih]
theorem flip_norm (n : ℕ) (f : Cube n→ℚ) :
    (∑a,(f (complement n a))^2)=∑a,(f a)^2 :=
  Fintype.sum_equiv (complement n) _ _ (fun _ => rfl)

/-- A phase sum supported on masks with at most h unmarked coordinates has the
low-degree fourth-moment price, even when every nonzero mask is almost full. -/
theorem high_support_fourth (n h : ℕ) (f : Cube n→ℚ)
    (few : ∀a,h<weight n (complement n a) → f a=0) :
    (∑x,(∑a,phase n a x*f a)^4)≤2^n*((3:ℚ)^h*(∑a,(f a)^2))^2 := by
  let g := fun a => f (complement n a)
  have low (a) (ha : h<weight n a) : g a=0 := few _ (by simpa only [flip_twice] using ha)
  have q := degree_price n h g low
  have transfer (x) : poly n g x=(∑a,phase n a x*f a)*phase n (markAll n) x := by
    rw [expansion,sum_mul]
    calc
      _ = ∑a,phase n (complement n a) x*g (complement n a) :=
        (Fintype.sum_equiv (complement n) _ _ (fun _ => rfl)).symm
      _ = _ := by apply sum_congr rfl;intro a _;rw [←parity_shift];simp only [g,flip_twice];ring
  simp only [transfer,mul_pow,phase_unit,mul_one] at q
  simpa only [g,flip_norm] using q
end MatchingRectangleFloor.Rademacher
