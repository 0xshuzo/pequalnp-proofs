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
theorem sampledCurve : check (curve 0) 0 1 (cvTree 0)=true := by decide +kernel
theorem sampledForward : check (forward 0) 0 1 (fwTree 0)=true := by decide +kernel
end DyadicEnvelope
