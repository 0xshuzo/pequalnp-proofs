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
namespace DyadicEnvelope

theorem tail_value (k : ℕ) (hk : 43≤k) (t : ℝ) :
    eval (pot k) t=9*(fact:ℝ)^2*(((k:ℝ)+t)^2+t) := by
  rw [pot,if_neg (by omega : ¬k<43)]
  simp [base,eval]; ring

theorem tail_curve (k : ℕ) (hk : 43≤k) (t : ℝ) : 0≤eval (curve k) t := by
  have g : eval (curve k) t=18*(fact:ℝ)^2 := by
    simp [curve,pot,if_neg (by omega : ¬k<43),base,formalDiff,plus,eval]
    ring
  rw [g]; positivity

theorem tail_forward (k : ℕ) (hk : 43≤k) (t : ℝ) : eval (forward k) t=0 := by
  have a : ¬k<43 := by omega
  have b : ¬k+1<43 := by omega
  simp [forward,pot,a,b,base,formalDiff,plus,times,eval]
  ring

theorem continuous_step
    (hc : ∀ k : Fin 43, check (curve k.val) 0 1 (cvTree k.val)=true)
    (hf : ∀ k : Fin 43, check (forward k.val) 0 1 (fwTree k.val)=true)
    (k : ℕ) (t p : ℝ) (t0 : 0≤t) (p0 : 0≤p) (s6 : t+p≤6) :
    (1-p)*eval (pot k) t +p*eval (pot (k+1)) t ≤ eval (pot k) (t+p) := by
  have cur (x : ℝ) (hx : x∈Set.Icc (0:ℝ) 6) : 0≤eval (curve k) x := by
    by_cases small : k<43
    · exact interval _ _ (hc ⟨k,small⟩) x hx.1 hx.2
    · exact tail_curve _ (by omega) x
  have forw : 0≤eval (forward k) t := by
    by_cases small : k<43
    · exact interval _ _ (hf ⟨k,small⟩) t t0 (by linarith)
    · rw [tail_forward _ (by omega)]; rfl
  rw [forward,eval_plus,eval_plus,eval_times] at forw
  have usable := poly_step (pot k) (pot (k+1)) t (t+p) 0 t0 (by linarith) s6 cur (by push_cast at forw; linarith)
  linarith

private theorem scaled_zero : ∀ k : Fin 43,
    eval (pot k.val) 0=(fact:ℝ)^2*(8*dyadPrice[k.val]!) := by
  intro k
  have h : ∀ j : Fin 43, (pot j.val).head! = fact^2*(8*(dyadPrice[j.val]! : ℤ)) := by decide +kernel
  have nz : ∀ j : Fin 43, (pot j.val).isEmpty=false := by decide +kernel
  have hd : ∀ v : Poly, v.isEmpty=false → eval v 0=(v.head! : ℝ) := by
    intro v hv
    cases v <;> simp_all [eval]
  rw [hd _ (nz k),h]
  push_cast; ring

theorem pot_at_zero (k : ℕ) :
    eval (pot k) 0=(fact:ℝ)^2*(if k<43 then 8*(dyadPrice[k]! : ℝ) else 9*(k:ℝ)^2) := by
  by_cases s : k<43
  · simpa only [if_pos s] using scaled_zero ⟨k,s⟩
  · rw [if_neg s,tail_value _ (by omega)]
    ring

theorem margin_cost (h : check margin 0 1 marginTree=true) (t : ℝ) (t0 : 0≤t) (t6 : t≤6) :
    eval (pot 0) t ≤ (1285304631/1000000000:ℝ)*(scale:ℝ)*(1+t^2) := by
  have f := interval _ _ h t t0 t6
  simp only [margin,eval_plus,eval,eval_times] at f
  push_cast at f
  nlinarith only [f]
end DyadicEnvelope
