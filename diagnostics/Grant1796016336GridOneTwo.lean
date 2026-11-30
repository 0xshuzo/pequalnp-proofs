import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_10025.GridSearch
def incl (x y : Nat) := (x &&& y)==x
def apart (x y m : Nat) := !(incl x (y ||| m)) && !(incl y (x ||| m))
def future (b x : Nat) (l : List Nat) :=
  l.filter fun y => decide (x<y) && apart x y b
def compatible (b x : Nat) (prev pool : List Nat) :=
  pool.filter fun y => apart b y x && prev.all (fun w => apart x w y)
def check (b : Nat) : Nat → List Nat → List Nat → List Nat → Bool
  | 0,_,_,pool => decide (pool.length<4)
  | n+1,prev,tail,pool =>
    decide (pool.length<4) || decide (tail.length<n+1) ||
    tail.all fun x => check b n (x::prev) (future b x tail) (compatible b x prev pool)

def weight (x : Nat) := ((List.range 7).filter x.testBit).length
def possible (b x : Nat) : Bool := decide (0<x ∧ weight x ≤ weight b)
def trial (b : Nat) : Bool :=
  let raw:=(List.range 128).filter (possible b)
  let pre:=raw.filter (fun a => !(incl a b))
  let pool:=raw.filter (fun y => y != b)
  check b 5 [] pre pool
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem anchoredOne : trial 64=true := by decide +kernel
theorem anchoredTwo : trial 96=true := by decide +kernel
end PEqualNP.Outside.L_meta_10025.GridSearch
