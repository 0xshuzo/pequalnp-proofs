import PEqualNP.Defs
namespace ClampLocal

structure W where
  pos : Nat
  neg : Nat
  cube : Nat
deriving DecidableEq, BEq

def raws : List W := [⟨511,74898,226854911280625642308916404954512140970⟩, ⟨32263,37449,272225893536750770770699685945414569164⟩, ⟨56,187245,320265757102059730318470218759311257840⟩, ⟨448,187245,338958311018522360492699998064329424640⟩, ⟨3584,224694,340277174703306882242637262502835978240⟩, ⟨28672,224694,340282366841710300967557013907638845440⟩, ⟨229376,0,340282366920938463444927863358058659840⟩]
def full : Nat := 262143
def goal : Nat := 340282366920938463462144261534977403560
def face : Nat := 22685491128062564230891640495451214097
def armA : Nat := 22680298751974657944732132223422042384
def armB : Nat := 22685491128062483637066782458420199424

def join (a b : W) : W := ⟨a.pos ||| b.pos, a.neg ||| b.neg, a.cube ||| b.cube⟩
def meet (a b : W) : W := ⟨a.pos &&& b.pos, a.neg &&& b.neg, a.cube &&& b.cube⟩
def viable (bs : List W) : Bool :=
  bs.foldl (fun acc w => acc ||| (w.pos &&& (full ^^^ w.neg))) 0 == full
def flagOf (z : W) : Nat :=
  let s := z.cube &&& face
  if s == armA then 1 else if s == armB then 2
  else if raws.any (fun v => (v.cube &&& face) == s) then 0 else 4

abbrev Choice := W × W × List W
def withFirst (a : W) : List W → List Choice
  | [] => []
  | b :: tail => (a,b,tail) :: (withFirst a tail).map (fun p => (p.1,p.2.1,b :: p.2.2))
def pairs : List W → List Choice
  | [] => []
  | a :: tail => withFirst a tail ++ (pairs tail).map (fun p => (p.1,p.2.1,a :: p.2.2))

def audit (allow : Bool) : Nat → List W → Nat → Bool
  | 0, bs, flags => match bs with
      | [w] => (w.cube != goal) || (allow && flags == 3)
      | _ => true
  | k+1, bs, flags =>
    if !viable bs then true
    else match bs with
    | [w] => (w.cube != goal) || (allow && flags == 3)
    | _ => (pairs bs).all fun p =>
        [meet p.1 p.2.1, join p.1 p.2.1].all fun z =>
          if bs.contains z || z.cube == 0 || z.cube == 2^128-1 then true
          else
            let next := z :: p.2.2
            let flags' := flags ||| flagOf z
            audit allow k next flags' &&
              (decide (k+1 < bs.length) ||
                (audit allow k (p.1 :: next) flags' && audit allow k (p.2.1 :: next) flags'))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 64000 in
theorem noSix : audit false 6 raws 0 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 64000 in
theorem allSeven : audit true 7 raws 0 = true := by decide +kernel

end ClampLocal
