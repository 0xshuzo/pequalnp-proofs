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
def spill (K b : ℚ) : ℚ := if K < |b| then b else 0

theorem point_spill (K b : ℚ) (p : 0≤K) : K^2*(spill K b)^2≤b^4 := by
  by_cases h : K < |b|
  · rw [spill,if_pos h]
    have sq := (sq_le_sq₀ p (abs_nonneg b)).mpr h.le
    rw [sq_abs] at sq
    have s := mul_le_mul_of_nonneg_right sq (sq_nonneg b)
    nlinarith only [s]
  · simp [spill,h];positivity

/-- Tail on an arbitrary event, with a different low-degree polynomial and weight
on each base row. The normalization uses the uniform sign cube. -/
theorem spill_event {I : Type} [Fintype I] (n h : ℕ) (K : ℚ) (p : 0≤K)
    (w : I→ℚ) (c : I→Cube n→ℚ)
    (low : ∀i a,h<weight n a → c i a=0) (unit : ∀i,(∑a,(c i a)^2)≤1)
    (A : Finset (I×Cube n)) :
    K^2*(∑v∈A,w v.1*spill K (poly n (c v.1) v.2))^2 ≤
      (A.card:ℚ)*(2^n*((3:ℚ)^h)^2*(∑i,(w i)^2)) := by
  classical
  let F := fun v : I×Cube n => w v.1*spill K (poly n (c v.1) v.2)
  have per (i) : (∑u,K^2*(F (i,u))^2)≤(w i)^2*(2^n*((3:ℚ)^h)^2) := by
    have point (u) : K^2*(F (i,u))^2 ≤ (w i)^2*(poly n (c i) u)^4 := by
      have t := mul_le_mul_of_nonneg_left (point_spill K (poly n (c i) u) p) (sq_nonneg (w i))
      dsimp [F];nlinarith only [t]
    have cost := degree_price n h (c i) (low i)
    have right : (3:ℚ)^h*(∑a,(c i a)^2)≤3^h := by simpa using mul_le_mul_of_nonneg_left (unit i) (by positivity : (0:ℚ)≤3^h)
    have sq := (sq_le_sq₀ (by positivity) (by positivity)).mpr right
    have cut := cost.trans (mul_le_mul_of_nonneg_left sq (by positivity))
    exact (sum_le_sum (s:=univ) (fun u _ => point u)).trans (by rw [←mul_sum];exact mul_le_mul_of_nonneg_left cut (sq_nonneg _))
  have total : K^2*(∑v : I×Cube n,(F v)^2)≤ 2^n*((3:ℚ)^h)^2*(∑i,(w i)^2) := by
    rw [mul_sum,Fintype.sum_prod_type]
    have z := sum_le_sum (s:=univ) (fun i _ => per i)
    rwa [←sum_mul,mul_comm (∑i,(w i)^2)] at z
  have onlyA : (∑v∈A,(F v)^2)≤∑v,(F v)^2 := sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ => sq_nonneg _)
  have cs := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℚ)) F
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  calc
    K^2*(∑v∈A,F v)^2 ≤ K^2*((A.card:ℚ)*(∑v∈A,(F v)^2)) := mul_le_mul_of_nonneg_left cs (sq_nonneg K)
    _ = (A.card:ℚ)*(K^2*(∑v∈A,(F v)^2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left onlyA (sq_nonneg K)).trans total) (by positivity)
end MatchingRectangleFloor.Rademacher
