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


def linearPass (a b : ℤ) (carry : ℤ) : Poly → Poly
  | [] => [carry]
  | x::p => (a*x+carry)::linearPass a b (b*x) p

def shiftFast (a b d : ℤ) : Poly → Poly
  | [] => []
  | c::p => linearPass a b (c*d^(p.length+1)) (shiftFast a b d p)
def lower : Poly → ℤ
  | [] => 0
  | c::p => c+min 0 (lower p)

inductive Cover where
  | leaf
  | fork (left right : Cover)
deriving Repr

def check (p : Poly) (start denom : ℕ) : Cover → Bool
  | .leaf => decide (0≤lower (shiftFast (6*start) 6 denom p))
  | .fork l r => check p (2*start) (2*denom) l && check p (2*start+1) (2*denom) r

end DyadicEnvelope
namespace DyadicEnvelope

def evalZ : Poly → ℤ → ℤ
  | [], _ => 0
  | c::p, x => c+x*evalZ p x

def mag : Poly → ℤ
  | [] => 0
  | c::p => |c|+mag p

def digits (base bound value : ℤ) : ℕ → Bool
  | 0 => true
  | n+1 => decide (value%base≤bound) && digits base bound (value/base) n

end DyadicEnvelope
namespace DyadicEnvelope
def homogeneous (x y : ℤ) : Poly → ℤ
  | [] => 0
  | c::p => c*x^(p.length+1)+y*homogeneous x y p

def packedCell (p : Poly) (a b d : ℤ) : Bool :=
  let N := p.length
  let H := (a+b+2*d+1)^N*mag p
  let B := 2*H+1
  decide (0≤homogeneous d b p) && digits B H (homogeneous (d+d*B) (a+b*B) p) (N+1)

def packed (p : Poly) (a d : ℕ) : Cover → Bool
  | .leaf => packedCell p (6*a) (6*(a+1)) d
  | .fork l r => packed p (2*a) (2*d) l && packed p (2*a+1) (2*d) r
end DyadicEnvelope
namespace DyadicEnvelope
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def formalDiff : Poly → Poly
  | [] => []
  | c::p => plus p (0::formalDiff p)

def prod : Poly → Poly → Poly
  | [], _ => []
  | c::p, q => plus (times c q) (0::prod p q)

def dyadPrice : Array ℕ := #[0,1,4,10,16,28,40,52,64,88,112,136,160,184,208,232,256,304,352,400,448,496,544,592,640,688,736,784,832,880,928,976,1024,1120,1216,1312,1408,1504,1600,1696,1792,1888,1984]
def gap (k : ℕ) : ℤ := 9*(k:ℤ)^2-8*(dyadPrice[k]! : ℤ)
def fact : ℤ := 2432902008176640000
def coeff (j : ℕ) : ℤ := fact/(Nat.factorial j:ℤ)
def taylor : Poly := (List.range 20).map (fun j => (-1:ℤ)^j*coeff j)
def gaps (k : ℕ) : Poly := (List.range (21-k)).map (fun i => coeff i*gap (k+i))
def scale : ℤ := 8*fact^2
def base (k : ℕ) : Poly := [9*(fact:ℤ)^2*k^2,9*fact^2*(2*k+1),9*fact^2]
def pot (k : ℕ) := if k<21 then plus (base k) (times (-1) (prod taylor (gaps k))) else base k
def curve (k : ℕ) := formalDiff (formalDiff (pot k))
def forward (k : ℕ) := plus (formalDiff (pot k)) (plus (pot k) (times (-1) (pot (k+1))))
def margin : Poly := plus [1285304631*scale,0,1285304631*scale] (times (-1000000000) (pot 0))
def cvTree (_k : ℕ) : Cover := .leaf
def fwTree (_k : ℕ) : Cover := .leaf
def marginTree : Cover := (.fork (.fork .leaf (.fork .leaf (.fork .leaf (.fork (.fork (.fork (.fork (.fork (.fork .leaf (.fork .leaf (.fork .leaf .leaf))) .leaf) .leaf) .leaf) .leaf) .leaf)))) .leaf)
theorem sample : packed (curve 0) 0 1 (cvTree 0)=true := by decide +kernel
theorem fullWindow : packed margin 0 1 marginTree=true := by decide +kernel
end DyadicEnvelope
