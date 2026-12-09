import Mathlib

namespace DyadicEnvelope

abbrev Poly := List ℤ

def eval : Poly → ℝ → ℝ
  | [], _ => 0
  | c::cs, x => c+x*eval cs x

def plus : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::plus p q

def times (c : ℤ) (p : Poly) : Poly := p.map (c*·)
def line (a b : ℤ) (p : Poly) := plus (times a p) (0::times b p)

theorem eval_plus (p q : Poly) (x : ℝ) : eval (plus p q) x=eval p x+eval q x := by
  induction p generalizing q with
  | nil => simp [plus,eval]
  | cons c p ih => cases q with
    | nil => simp [plus,eval]
    | cons d q => simp only [plus,eval,ih,Int.cast_add]; ring

theorem eval_times (a : ℤ) (p : Poly) (x : ℝ) : eval (times a p) x=a*eval p x := by
  induction p with
  | nil => simp [times,eval]
  | cons c p ih => change (↑(a*c) : ℝ)+x*eval (times a p) x = a*(c+x*eval p x)
                   rw [ih,Int.cast_mul]; ring

theorem eval_line (a b : ℤ) (p : Poly) (x : ℝ) :
    eval (line a b p) x=((a:ℝ)+b*x)*eval p x := by
  simp only [line,eval_plus,eval_times,eval,Int.cast_zero,zero_add]
  ring

/-- Scale and translate an interval using only exact integer arithmetic. -/
def shift (a b d : ℤ) : Poly → Poly
  | [] => []
  | c::p => plus [c*d^(p.length+1)] (line a b (shift a b d p))

theorem eval_shift (a b d : ℤ) (p : Poly) (x t : ℝ) (h : (a:ℝ)+b*x=d*t) :
    eval (shift a b d p) x=(d:ℝ)^p.length*eval p t := by
  induction p with
  | nil => simp [shift,eval]
  | cons c p ih =>
    simp only [shift,eval_plus,eval_line,h,ih,List.length_cons,eval,Int.cast_mul,Int.cast_pow,
      zero_mul,mul_zero,add_zero]
    rw [pow_succ]
    ring

def lower : Poly → ℤ
  | [] => 0
  | c::p => c+min 0 (lower p)

theorem lower_sound (p : Poly) (x : ℝ) (x0 : 0≤x) (x1 : x≤1) : (lower p:ℝ)≤eval p x := by
  induction p with
  | nil => simp [lower,eval]
  | cons c p ih =>
    simp only [lower,eval,Int.cast_add,add_le_add_iff_left]
    by_cases z : 0≤lower p
    · rw [min_eq_left z,Int.cast_zero]
      exact mul_nonneg x0 ((by exact_mod_cast z : (0:ℝ)≤lower p).trans ih)
    · rw [min_eq_right (by omega : lower p≤0)]
      have a : (lower p:ℝ)≤0 := by exact_mod_cast (show lower p≤0 by omega)
      nlinarith only [mul_nonneg x0 (sub_nonneg.mpr ih),mul_nonneg (sub_nonneg.mpr x1) (neg_nonneg.mpr a)]

inductive Cover where
  | leaf
  | fork (left right : Cover)
deriving Repr

def check (p : Poly) (start denom : ℕ) : Cover → Bool
  | .leaf => decide (0≤lower (shift (6*start) 6 denom p))
  | .fork l r => check p (2*start) (2*denom) l && check p (2*start+1) (2*denom) r

theorem check_sound (p : Poly) (c : Cover) (a d : ℕ) (d0 : 0<d) (checked : check p a d c=true)
    (t x : ℝ) (x0 : 0≤x) (x1 : x≤1) (location : 6*(a:ℝ)+6*x=d*t) : 0≤eval p t := by
  induction c generalizing a d x with
  | leaf =>
    have pos : 0≤lower (shift (6*a) 6 d p) := of_decide_eq_true checked
    have zero : (0:ℝ)≤(lower (shift (6*a) 6 d p):ℝ) := by exact_mod_cast pos
    have res := zero.trans (lower_sound _ x x0 x1)
    rw [eval_shift _ _ _ p x t (by push_cast; exact location)] at res
    exact nonneg_of_mul_nonneg_right res (pow_pos (by exact_mod_cast d0 : (0:ℝ)<d) _)
  | fork l r il ir =>
    obtain ⟨cl,cr⟩ := Bool.and_eq_true_iff.mp checked
    by_cases h : 2*x≤1
    · exact il (2*a) (2*d) (by omega) cl (2*x) (by linarith) h (by push_cast; linarith only [location])
    · exact ir (2*a+1) (2*d) (by omega) cr (2*x-1) (by linarith) (by linarith) (by push_cast; linarith only [location])

theorem interval (p : Poly) (tree : Cover) (ok : check p 0 1 tree=true)
    (t : ℝ) (lo : 0≤t) (hi : t≤6) : 0≤eval p t := by
  exact check_sound p tree 0 1 (by decide) ok t (t/6) (by linarith) (by linarith) (by push_cast; ring)

def diff : Poly → Poly
  | [] => []
  | _::p => List.zipWith (fun k v => (k:ℤ)*v) (List.range' 1 p.length) p

end DyadicEnvelope
