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

def shift (a b d : ℤ) : Poly → Poly
  | [] => []
  | c::p => plus [c*d^(p.length+1)] (line a b (shift a b d p))

def lower : Poly → ℤ
  | [] => 0
  | c::p => c+min 0 (lower p)

inductive Cover where
  | leaf
  | fork (left right : Cover)
deriving Repr

def check (p : Poly) (start denom : ℕ) : Cover → Bool
  | .leaf => decide (0≤lower (shift (6*start) 6 denom p))
  | .fork l r => check p (2*start) (2*denom) l && check p (2*start+1) (2*denom) r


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

end DyadicEnvelope
namespace DyadicEnvelope

private theorem polyDeriv (v : Poly) (t : ℝ) : HasDerivAt (eval v) (eval (formalDiff v) t) t := by
  induction v with
  | nil => simpa only [eval,formalDiff] using hasDerivAt_const t (0:ℝ)
  | cons c p ih =>
    have h := (hasDerivAt_const t (c:ℝ)).add ((hasDerivAt_id t).mul ih)
    convert h using 1
    · rfl
    · simp only [formalDiff,eval_plus,eval,Int.cast_zero,zero_add,id_eq,one_mul]
      ring

private theorem polyCont (p : Poly) : Continuous (eval p) :=
  continuous_iff_continuousAt.mpr (fun t => (polyDeriv p t).continuousAt)

theorem poly_step (P Q : Poly) (a b z : ℝ) (a0 : 0≤a) (ab : a≤b) (b6 : b≤6)
    (curve : ∀ t∈Set.Icc (0:ℝ) 6, 0≤eval (formalDiff (formalDiff P)) t)
    (forward : z+eval Q a-eval P a ≤ eval (formalDiff P) a) :
    eval P a + (b-a)*(z+eval Q a-eval P a) ≤ eval P b := by
  have mon : MonotoneOn (eval (formalDiff P)) (Set.Icc (0:ℝ) 6) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (polyCont _).continuousOn
    intro t ht
    rw [(polyDeriv _ t).deriv]
    exact curve t (interior_subset ht)
  let d := z+eval Q a-eval P a
  have mono : MonotoneOn (fun t : ℝ => eval P t - t*d) (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) ((polyCont P).sub (continuous_id.mul continuous_const)).continuousOn
    intro t ht
    have mem := interior_subset ht
    have ed := (polyDeriv P t).sub ((hasDerivAt_id t).mul_const d)
    rw [show deriv (fun x : ℝ => eval P x - x*d) t = eval (formalDiff P) t-1*d from ed.deriv]
    have h := mon (show a∈Set.Icc (0:ℝ) 6 from ⟨a0,ab.trans b6⟩)
      (show t∈Set.Icc (0:ℝ) 6 from ⟨a0.trans mem.1,mem.2.trans b6⟩) mem.1
    dsimp [d]
    linarith
  have atEnd := mono (Set.left_mem_Icc.mpr ab) (Set.right_mem_Icc.mpr ab) ab
  dsimp [d] at atEnd
  linarith

end DyadicEnvelope
