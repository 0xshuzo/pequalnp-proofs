import PEqualNP.Outside.L_meta_9752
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
    simpa only [List.contains_eq_mem,decide_eq_true_eq] using e
  | fork typ s t ih jh =>
    obtain ⟨hs,ht,split⟩ := h
    have j := joinTable _ _ _ _ typ split
    have e := List.all_eq_true.mp (List.all_eq_true.mp j (ev s) (ih hs)) (ev t) (jh ht)
    simpa only [List.contains_eq_mem,decide_eq_true_eq] using e

def low (x : Byte) := ((List.range 4).filter (fun i => x.getLsbD i)).length
def high (x : Byte) := ((List.range 4).filter (fun i => x.getLsbD (4+i))).length
theorem noMixed : ∀ a b, (lib a b).all (fun x => decide (¬(low x=1 ∧ high x=3)))=true := by decide +kernel
theorem exclude (t : Tree) (h : single t) : ¬(low (ev t)=1 ∧ high (ev t)=3) := by
  have e := List.all_eq_true.mp (noMixed _ _) _ (invariant t h)
  simpa only [decide_eq_true_eq] using e
end MixedCorners

namespace PhysicalCorners
open PEqualNP.Outside.L_meta_9752.Engine
abbrev Byte := BitVec 8
def good (x : Byte) := (114774081696673466689171526354112774266714143337909902877027194397099826085311 : Nat).testBit x.toNat
def da (x : Byte) : Bool := (x &&& 85) != ((x >>> 1) &&& 85)
def db (x : Byte) : Bool := (x &&& 51) != ((x >>> 2) &&& 51)
def bn (b : Bool) : Nat := if b then 1 else 0
def gate (d : Nat) (a b : Byte) : Byte := if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def cks (a b : Byte) (d : Nat) : Bool :=
  let z := gate d a b
  decide (good z=true ∧ bn (da z) ≤ bn (da a)+bn (da b) ∧ bn (db z) ≤ bn (db a)+bn (db b))
def validTable (x : Byte) : Bool :=
  (MixedCorners.lib true true).all (fun y =>
    (da x && da y) || (db x && db y) || (List.range 4).all (cks x y))
theorem member8 : ∀ x : Byte, good x = true ↔ x ∈ MixedCorners.lib true true := by decide +kernel
def chunk0 : List Byte := [0,1,2,3,4,5,7,8]
set_option maxHeartbeats 800000 in
theorem ok0 : chunk0.all validTable = true := by decide +kernel
def chunk1 : List Byte := [10,11,12,13,14,15,16,17]
set_option maxHeartbeats 800000 in
theorem ok1 : chunk1.all validTable = true := by decide +kernel
def chunk2 : List Byte := [19,21,31,32,34,35,42,47]
set_option maxHeartbeats 800000 in
theorem ok2 : chunk2.all validTable = true := by decide +kernel
def chunk3 : List Byte := [48,49,50,51,53,55,58,59]
set_option maxHeartbeats 800000 in
theorem ok3 : chunk3.all validTable = true := by decide +kernel
def chunk4 : List Byte := [63,64,68,69,76,79,80,81]
set_option maxHeartbeats 800000 in
theorem ok4 : chunk4.all validTable = true := by decide +kernel
def chunk5 : List Byte := [83,84,85,87,92,93,95,112]
set_option maxHeartbeats 800000 in
theorem ok5 : chunk5.all validTable = true := by decide +kernel
def chunk6 : List Byte := [115,117,119,127,128,136,138,140]
set_option maxHeartbeats 800000 in
theorem ok6 : chunk6.all validTable = true := by decide +kernel
def chunk7 : List Byte := [143,160,162,163,168,170,171,172]
set_option maxHeartbeats 800000 in
theorem ok7 : chunk7.all validTable = true := by decide +kernel
def chunk8 : List Byte := [174,175,176,179,186,187,191,192]
set_option maxHeartbeats 800000 in
theorem ok8 : chunk8.all validTable = true := by decide +kernel
def chunk9 : List Byte := [196,197,200,202,204,205,206,207]
set_option maxHeartbeats 800000 in
theorem ok9 : chunk9.all validTable = true := by decide +kernel
def chunk10 : List Byte := [208,213,220,221,223,224,234,236]
set_option maxHeartbeats 800000 in
theorem ok10 : chunk10.all validTable = true := by decide +kernel
def chunk11 : List Byte := [238,239,240,241,242,243,244,245]
set_option maxHeartbeats 800000 in
theorem ok11 : chunk11.all validTable = true := by decide +kernel
def chunk12 : List Byte := [247,248,250,251,252,253,254,255]
set_option maxHeartbeats 800000 in
theorem ok12 : chunk12.all validTable = true := by decide +kernel
theorem covered : (MixedCorners.lib true true).all validTable=true := by
  change (chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7 ++ chunk8 ++ chunk9 ++ chunk10 ++ chunk11 ++ chunk12).all validTable=true
  simp only [List.all_append,ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,ok8,ok9,ok10,ok11,ok12,Bool.and_self]
theorem stepCost {x y : Byte} (hx : good x=true) (hy : good y=true)
    (a : bn (da x)+bn (da y) ≤ 1) (b : bn (db x)+bn (db y) ≤ 1)
    {d : Nat} (hd : d<4) :
    good (gate d x y)=true ∧ bn (da (gate d x y)) ≤ bn (da x)+bn (da y) ∧
      bn (db (gate d x y)) ≤ bn (db x)+bn (db y) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp covered x ((member8 x).mp hx)) y ((member8 y).mp hy)
  have na : (da x && da y)=false := by cases e : da x <;> cases f : da y <;> simp_all [bn]
  have nb : (db x && db y)=false := by cases e : db x <;> cases f : db y <;> simp_all [bn]
  simp only [na,nb,Bool.false_or] at h
  have v := List.all_eq_true.mp h d (List.mem_range.mpr hd)
  exact of_decide_eq_true v
end PhysicalCorners
