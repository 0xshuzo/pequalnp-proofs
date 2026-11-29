import PEqualNP.Defs
namespace MixedCorners
abbrev Byte := BitVec 8
def lib : Bool → Bool → List Byte
 | false, false => [0,15,240,255]
 | true, false => [0,5,10,15,80,85,95,160,170,175,240,245,250,255]
 | false, true => [0,3,12,15,48,51,63,192,204,207,240,243,252,255]
 | true, true => [0,1,2,3,4,5,7,8,10,11,12,13,14,15,16,17,19,21,31,32,34,35,42,47,48,49,50,51,53,55,58,59,63,64,68,69,76,79,80,81,83,84,85,87,92,93,95,112,115,117,119,127,128,136,138,140,143,160,162,163,168,170,171,172,174,175,176,179,186,187,191,192,196,197,200,202,204,205,206,207,208,213,220,221,223,224,234,236,238,239,240,241,242,243,244,245,247,248,250,251,252,253,254,255]
def op (isOr : Bool) (a b : Byte) := if isOr then a ||| b else a &&& b
def lic (a b c d : Bool) : Bool := !(a && c) && !(b && d)
def joinCheck (a b c d t : Bool) : Bool :=
  (lib a b).all (fun x => (lib c d).all (fun y => (lib (a||c) (b||d)).contains (op t x y)))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem joinTable : ∀ a b c d t : Bool, lic a b c d = true → joinCheck a b c d t=true := by decide +kernel
theorem negTable : ∀ a b, (lib a b).all (fun x => (lib a b).contains (~~~x))=true := by decide +kernel

inductive Tree
  | ctx (x y : Bool)
  | first | second
  | neg (t : Tree)
  | fork (isOr : Bool) (s t : Tree)
def blocks (x y : Bool) : Byte := (if x then 15 else 0) ||| (if y then 240 else 0)
def ev : Tree → Byte
  | .ctx x y => blocks x y
  | .first => 170
  | .second => 204
  | .neg t => ~~~(ev t)
  | .fork b s t => op b (ev s) (ev t)
def uses (a : Bool) : Tree → Bool
  | .ctx _ _ => false
  | .first => !a
  | .second => a
  | .neg t => uses a t
  | .fork _ s t => uses a s || uses a t
def single : Tree → Prop
  | .ctx _ _ | .first | .second => True
  | .neg t => single t
  | .fork _ s t => single s ∧ single t ∧ lic (uses false s) (uses true s) (uses false t) (uses true t)=true
theorem invariant (t : Tree) (h : single t) : ev t ∈ lib (uses false t) (uses true t) := by
  induction t with
  | ctx x y => cases x <;> cases y <;> decide
  | first => decide
  | second => decide
  | neg t ih =>
    have e := List.all_eq_true.mp (negTable (uses false t) (uses true t)) (ev t) (ih h)
    simpa only [List.contains_eq_mem,decide_eq_true_eq,ev,uses] using e
  | fork typ s t ih jh =>
    obtain ⟨hs,ht,split⟩ := h
    have j := joinTable _ _ _ _ typ split
    have e := List.all_eq_true.mp (List.all_eq_true.mp j (ev s) (ih hs)) (ev t) (jh ht)
    simpa only [List.contains_eq_mem,decide_eq_true_eq,ev,uses] using e

def low (x : Byte) := ((List.range 4).filter (fun i => x.getLsbD i)).length
def high (x : Byte) := ((List.range 4).filter (fun i => x.getLsbD (4+i))).length
theorem noMixed : ∀ a b, (lib a b).all (fun x => decide (¬(low x=1 ∧ high x=3)))=true := by decide +kernel
theorem exclude (t : Tree) (h : single t) : ¬(low (ev t)=1 ∧ high (ev t)=3) := by
  have e := List.all_eq_true.mp (noMixed _ _) _ (invariant t h)
  simpa only [decide_eq_true_eq] using e
end MixedCorners
