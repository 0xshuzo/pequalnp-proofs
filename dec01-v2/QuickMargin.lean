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

def linearPass (a b : ℤ) (carry : ℤ) : Poly → Poly
  | [] => [carry]
  | x::p => (a*x+carry)::linearPass a b (b*x) p

def shiftFast (a b d : ℤ) : Poly → Poly
  | [] => []
  | c::p => linearPass a b (c*d^(p.length+1)) (shiftFast a b d p)

private theorem eval_linearPass (a b : ℤ) (carry : ℤ) (p : Poly) (t : ℝ) :
    eval (linearPass a b carry p) t=carry+((a:ℝ)+b*t)*eval p t := by
  induction p generalizing carry with
  | nil => simp [linearPass,eval]
  | cons c p ih =>
    simp only [linearPass,eval,ih,Int.cast_add,Int.cast_mul]
    ring
private theorem eval_shiftFast (a b d : ℤ) (p : Poly) (x t : ℝ) (h : (a:ℝ)+b*x=d*t) :
    eval (shiftFast a b d p) x=(d:ℝ)^p.length*eval p t := by
  induction p with
  | nil => simp [shiftFast,eval]
  | cons c p ih =>
    simp only [shiftFast,eval_linearPass,h,ih,List.length_cons,eval,Int.cast_mul,Int.cast_pow,pow_succ]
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
  | .leaf => decide (0≤lower (shiftFast (6*start) 6 denom p))
  | .fork l r => check p (2*start) (2*denom) l && check p (2*start+1) (2*denom) r

theorem check_sound (p : Poly) (c : Cover) (a d : ℕ) (d0 : 0<d) (checked : check p a d c=true)
    (t x : ℝ) (x0 : 0≤x) (x1 : x≤1) (location : 6*(a:ℝ)+6*x=d*t) : 0≤eval p t := by
  induction c generalizing a d x with
  | leaf =>
    have pos : 0≤lower (shiftFast (6*a) 6 d p) := of_decide_eq_true checked
    have zero : (0:ℝ)≤(lower (shiftFast (6*a) 6 d p):ℝ) := by exact_mod_cast pos
    have res := zero.trans (lower_sound _ x x0 x1)
    rw [eval_shiftFast _ _ _ p x t (by push_cast; exact location)] at res
    exact nonneg_of_mul_nonneg_right res (pow_pos (by exact_mod_cast d0 : (0:ℝ)<d) _)
  | fork l r il ir =>
    obtain ⟨cl,cr⟩ := Bool.and_eq_true_iff.mp checked
    by_cases h : 2*x≤1
    · exact il (2*a) (2*d) (by omega) cl (2*x) (by linarith) h (by push_cast; linarith only [location])
    · exact ir (2*a+1) (2*d) (by omega) cr (2*x-1) (by linarith) (by linarith) (by push_cast; linarith only [location])

theorem interval (p : Poly) (tree : Cover) (ok : check p 0 1 tree=true)
    (t : ℝ) (lo : 0≤t) (hi : t≤6) : 0≤eval p t := by
  exact check_sound p tree 0 1 (by decide) ok t (t/6) (by linarith) (by linarith) (by push_cast; ring)

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def formalDiff : Poly → Poly
  | [] => []
  | c::p => plus p (0::formalDiff p)

def prod : Poly → Poly → Poly
  | [], _ => []
  | c::p, q => plus (times c q) (0::prod p q)

def dyadPrice : Array ℕ := #[0,1,4,10,16,28,40,52,64,88,112,136,160,184,208,232,256,304,352,400,448,496,544,592,640,688,736,784,832,880,928,976,1024,1120,1216,1312,1408,1504,1600,1696,1792,1888,1984]
def gap (k : ℕ) : ℤ := 9*(k:ℤ)^2-8*(dyadPrice[k]! : ℤ)
def fact : ℤ := 1405006117752879898543142606244511569936384000000000
def coeff (j : ℕ) : ℤ := fact/(Nat.factorial j:ℤ)
def taylor : Poly := (List.range 42).map (fun j => (-1:ℤ)^j*coeff j)
def gaps (k : ℕ) : Poly := (List.range (43-k)).map (fun i => coeff i*gap (k+i))
def scale : ℤ := 8*fact^2
def base (k : ℕ) : Poly := [9*(fact:ℤ)^2*k^2,9*fact^2*(2*k+1),9*fact^2]
def pot (k : ℕ) := if k<43 then plus (base k) (times (-1) (prod taylor (gaps k))) else base k
def curve (k : ℕ) := formalDiff (formalDiff (pot k))
def forward (k : ℕ) := plus (formalDiff (pot k)) (plus (pot k) (times (-1) (pot (k+1))))
def margin : Poly := plus [1285304631*scale,0,1285304631*scale] (times (-1000000000) (pot 0))
def cvTree (k : ℕ) : Cover :=
  match k with
  | 0 => (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)
  | 1 => (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)
  | 2 => (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)
  | 3 => (.fork (.fork (.fork .leaf .leaf) .leaf) (.fork .leaf .leaf))
  | 4 => (.fork (.fork (.fork .leaf .leaf) .leaf) (.fork .leaf .leaf))
  | 5 => (.fork (.fork (.fork .leaf .leaf) .leaf) (.fork .leaf .leaf))
  | 6 => (.fork (.fork (.fork .leaf .leaf) .leaf) (.fork .leaf .leaf))
  | 7 => (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork .leaf .leaf))
  | 8 => (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)
  | 9 => (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)
  | 10 => (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)
  | 11 => (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)
  | 12 => (.fork (.fork (.fork .leaf .leaf) .leaf) (.fork .leaf .leaf))
  | 13 => (.fork (.fork (.fork .leaf .leaf) .leaf) (.fork .leaf .leaf))
  | 14 => (.fork (.fork (.fork .leaf .leaf) .leaf) (.fork .leaf (.fork .leaf .leaf)))
  | 15 => (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)))
  | 16 => (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)
  | 17 => (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)
  | 18 => (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)
  | 19 => (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)
  | 20 => (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)
  | 21 => (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)
  | 22 => (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)
  | 23 => (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)
  | 24 => (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)
  | 25 => (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)
  | 26 => (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)
  | 27 => (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)
  | 28 => (.fork (.fork (.fork .leaf .leaf) .leaf) (.fork .leaf .leaf))
  | 29 => (.fork (.fork (.fork .leaf .leaf) .leaf) (.fork .leaf .leaf))
  | 30 => (.fork (.fork (.fork .leaf .leaf) .leaf) (.fork .leaf (.fork .leaf .leaf)))
  | 31 => (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)))
  | 32 => (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)
  | 33 => (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)
  | 34 => (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)
  | 35 => (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)
  | 36 => (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)
  | 37 => (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)
  | 38 => (.fork (.fork .leaf .leaf) .leaf)
  | 39 => (.fork (.fork .leaf .leaf) .leaf)
  | 40 => (.fork (.fork .leaf .leaf) .leaf)
  | 41 => (.fork (.fork .leaf .leaf) .leaf)
  | 42 => (.fork .leaf .leaf)
  | _ => .leaf
def fwTree (k : ℕ) : Cover :=
  match k with
  | 0 => .leaf
  | 1 => .leaf
  | 2 => .leaf
  | 3 => .leaf
  | 4 => .leaf
  | 5 => .leaf
  | 6 => .leaf
  | 7 => .leaf
  | 8 => .leaf
  | 9 => .leaf
  | 10 => .leaf
  | 11 => .leaf
  | 12 => .leaf
  | 13 => .leaf
  | 14 => .leaf
  | 15 => .leaf
  | 16 => .leaf
  | 17 => .leaf
  | 18 => .leaf
  | 19 => .leaf
  | 20 => .leaf
  | 21 => .leaf
  | 22 => .leaf
  | 23 => .leaf
  | 24 => .leaf
  | 25 => .leaf
  | 26 => .leaf
  | 27 => .leaf
  | 28 => .leaf
  | 29 => .leaf
  | 30 => .leaf
  | 31 => .leaf
  | 32 => .leaf
  | 33 => .leaf
  | 34 => .leaf
  | 35 => .leaf
  | 36 => .leaf
  | 37 => .leaf
  | 38 => .leaf
  | 39 => .leaf
  | 40 => .leaf
  | 41 => .leaf
  | 42 => .leaf
  | _ => .leaf
def marginTree : Cover := (.fork (.fork (.fork .leaf .leaf) (.fork (.fork .leaf .leaf) (.fork (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) (.fork (.fork .leaf (.fork .leaf .leaf)) (.fork (.fork (.fork .leaf (.fork .leaf .leaf)) (.fork (.fork .leaf .leaf) .leaf)) .leaf))) .leaf) .leaf) .leaf) .leaf) .leaf)))) .leaf)
theorem marginChecked : check margin 0 1 marginTree=true := by decide +kernel
end DyadicEnvelope
