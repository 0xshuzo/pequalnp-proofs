import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9752.Engine
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs

def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
end PEqualNP.Outside.L_meta_9752.Engine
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
namespace PhysicalCorners
open PEqualNP.Outside.L_meta_9752.Engine

theorem width {R u} {target : Wire R} {k ws} (h : Run u target k ws) :
    ws.length ≤ k+1 := by
  induction h using Run.ind with
  | stop => simp
  | perm p _ ih => rwa [←p.length_eq]
  | two d hd ka kb h ih =>
    cases ka <;> cases kb <;> simp [kept] at ih ⊢ <;> omega

def fee {R} (f : Wire R → Byte) (dep : Byte → Bool) (ws : List (Wire R)) : Nat :=
  (ws.map (fun w => bn (dep (f w)))).sum
theorem fee_cons {R} (f : Wire R → Byte) (dep w rest) :
    fee f dep (w::rest) = bn (dep (f w)) + fee f dep rest := by simp [fee]
theorem fee_perm {R} (f : Wire R → Byte) (dep) {xs zs} (p : List.Perm xs zs) :
    fee f dep xs = fee f dep zs := (p.map _).sum_eq

theorem tight {R} (f : Wire R → Byte)
    (hom : ∀ (d : Nat), d<4 → ∀ a b, f (comb d a b) = gate d (f a) (f b))
    {target : Wire R} {k ws} (h : Run true target k ws) :
    ws.length = k+1 → (∀ w ∈ ws, good (f w)=true) →
      fee f da ws ≤ 1 → fee f db ws ≤ 1 → good (f target)=true := by
  induction h using Run.ind with
  | stop =>
    intro _ all _ _
    exact all _ (by simp)
  | perm p _ ih =>
    intro eq all ca cb
    exact ih (p.length_eq.trans eq) (fun w hw => all w (p.mem_iff.mp hw))
      (by rwa [fee_perm _ _ p]) (by rwa [fee_perm _ _ p])
  | @two k a b rest d hd ka kb h ih =>
    intro eq all ca cb
    have wid := width h
    simp only [List.length_cons] at eq
    have pay : ka=false ∧ kb=false := by
      cases ka <;> cases kb <;> simp_all [kept] <;> omega
    obtain ⟨rfl,rfl⟩ := pay
    simp only [kept,ite_false,Bool.false_eq_true] at ih
    simp only [fee_cons] at ca cb
    have hd' : d<4 := hd.elim (fun ha => by omega) (fun ha => ha.2)
    have ⟨ok,pa,pb⟩ := stepCost (all a (by simp)) (all b (by simp))
      (by omega) (by omega) hd'
    specialize ih (by simp only [List.length_cons]; omega)
    apply ih
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · rwa [hom d hd']
      · exact all w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
    · rw [fee_cons,hom d hd']; omega
    · rw [fee_cons,hom d hd']; omega

def tag {R} (s : Fin 8 → R) (w : Wire R) : Byte :=
  (BitVec.ofBoolListLE (List.ofFn (fun i => w (s i)))).cast List.length_ofFn
theorem tag_bit {R} (s : Fin 8 → R) (w : Wire R) (j : Nat) (hj : j<8) :
    (tag s w).getLsbD j = w (s ⟨j,hj⟩) := by
  simp only [tag,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [hj]
theorem tag_hom {R} (s : Fin 8 → R) (d : Nat) (hd : d<4) (a b : Wire R) :
    tag s (comb d a b) = gate d (tag s a) (tag s b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have atbit (w : Wire R) : (tag s w)[j] = w (s ⟨j,hj⟩) := tag_bit s w j hj
  interval_cases d <;>
    simp [comb,combine,inv,gate,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,hj,tag_bit,atbit]
theorem reject {R} (s : Fin 8 → R) {target : Wire R} {k ws}
    (eq : ws.length=k+1) (ok : ws.all (fun w => good (tag s w))=true)
    (rates : fee (tag s) da ws ≤ 1 ∧ fee (tag s) db ws ≤ 1)
    (bad : good (tag s target)=false) : ¬Run true target k ws := by
  intro run
  have impossible := tight (tag s) (tag_hom s) run eq (List.all_eq_true.mp ok) rates.1 rates.2
  rw [bad] at impossible
  contradiction
end PhysicalCorners
namespace ActualCorner
open PhysicalCorners PEqualNP.Outside.L_meta_9752.Engine
abbrev X := Fin 12 → Bool
def row (r : Nat) : X := fun i => r.testBit i.val
def sample (rs : List Nat) (i : Fin 8) : X := row (rs.getD i.val 0)
def goal (x : X) : Bool :=
  (x 1 && x 6) || (x 5 && x 6) || (x 0 && x 7) || (x 4 && x 7) || (x 5 && x 7) || (x 3 && x 8) || (x 4 && x 8) || (x 2 && x 9) || (x 3 && x 9) || (x 5 && x 9) || (x 1 && x 10) || (x 2 && x 10) || (x 4 && x 10) || (x 0 && x 11) || (x 1 && x 11) || (x 3 && x 11)
def w0 (x : X) : Bool := (x 0)
def w1 (x : X) : Bool := (x 1)
def w2 (x : X) : Bool := (x 2)
def w3 (x : X) : Bool := (x 3)
def w4 (x : X) : Bool := (x 4)
def w5 (x : X) : Bool := (x 5)
def w6 (x : X) : Bool := (x 6)
def w7 (x : X) : Bool := (x 7)
def w8 (x : X) : Bool := (x 8)
def w9 (x : X) : Bool := (x 9)
def w10 (x : X) : Bool := (x 10)
def w11 (x : X) : Bool := (x 11)
def w12 (x : X) : Bool := ((x 7) || (x 9))
def w13 (x : X) : Bool := ((x 9) || (x 11))
def w14 (x : X) : Bool := ((x 5) || (x 11))
def w15 (x : X) : Bool := ((x 10) || (x 11))
def w18 (x : X) : Bool := ((x 5) || (x 9))
def w22 (x : X) : Bool := ((x 9) || (x 10))
def w23 (x : X) : Bool := ((x 1) || (x 11))
def w24 (x : X) : Bool := ((x 5) || (x 7))
def w25 (x : X) : Bool := ((x 4) || (x 7))
def w26 (x : X) : Bool := ((x 3) || (x 11))
def w31 (x : X) : Bool := ((x 4) || (x 10))
def w33 (x : X) : Bool := ((x 7) || (x 11))
def w37 (x : X) : Bool := ((x 1) || (x 10))
def w38 (x : X) : Bool := ((x 3) || (x 9))
def w47 (x : X) : Bool := ((x 3) || (x 4))
def w48 (x : X) : Bool := (!(x 8) && ((x 3) || (x 4)))
def w51 (x : X) : Bool := ((x 1) || (x 5))
def w56 (x : X) : Bool := (!(x 7) && ((x 4) || (x 5)))
def w67 (x : X) : Bool := (!(x 1) && ((x 10) || (x 11)))
def w78 (x : X) : Bool := (!(x 5) && ((x 7) || (x 9)))
def w95 (x : X) : Bool := ((x 1) || (x 5) || (x 7))
def w135 (x : X) : Bool := (!(x 2) && ((x 9) || (x 10)))
def w138 (x : X) : Bool := ((x 5) || (x 7) || (x 11))
def bank52 : List (Wire X) := [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w12,w15,w23,w47]
theorem cut52 : ¬ Run true goal 14 bank52 := by
  apply reject (sample [1856, 1857, 1984, 1985, 2576, 2577, 2704, 2705]) <;> decide +kernel
def bank53 : List (Wire X) := [w0,w1,w2,w3,w4,w5,w6,w7,w9,w10,w12,w15,w23,w48]
theorem cut53 : ¬ Run true goal 13 bank53 := by
  apply reject (sample [1600, 1601, 1728, 1729, 2576, 2577, 2704, 2705]) <;> decide +kernel
def bank60 : List (Wire X) := [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w13,w26,w31,w51]
theorem cut60 : ¬ Run true goal 14 bank60 := by
  apply reject (sample [1856, 1857, 1984, 1985, 2064, 2065, 2192, 2193]) <;> decide +kernel
def bank61 : List (Wire X) := [w0,w1,w2,w3,w4,w5,w6,w7,w9,w10,w15,w18,w23,w48]
theorem cut61 : ¬ Run true goal 13 bank61 := by
  apply reject (sample [1600, 1601, 1728, 1729, 2064, 2065, 2192, 2193]) <;> decide +kernel
def bank70 : List (Wire X) := [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w13,w24,w26,w37]
theorem cut70 : ¬ Run true goal 14 bank70 := by
  apply reject (sample [592, 593, 2640, 2641, 642, 643, 2690, 2691]) <;> decide +kernel
def bank74 : List (Wire X) := [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w13,w25,w26,w51]
theorem cut74 : ¬ Run true goal 14 bank74 := by
  apply reject (sample [592, 593, 2640, 2641, 642, 643, 2690, 2691]) <;> decide +kernel
def bank75 : List (Wire X) := [w0,w1,w2,w3,w4,w5,w6,w7,w9,w10,w15,w23,w24,w48]
theorem cut75 : ¬ Run true goal 13 bank75 := by
  apply reject (sample [1088, 1089, 3136, 3137, 1160, 1161, 3208, 3209]) <;> decide +kernel
def bank104 : List (Wire X) := [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w47,w67]
theorem cut104 : ¬ Run true goal 14 bank104 := by
  apply reject (sample [1856, 1857, 1984, 1985, 2576, 2577, 2704, 2705]) <;> decide +kernel
def bank105 : List (Wire X) := [w0,w1,w2,w3,w4,w5,w6,w7,w9,w10,w11,w12,w48,w67]
theorem cut105 : ¬ Run true goal 13 bank105 := by
  apply reject (sample [1600, 1601, 1728, 1729, 2576, 2577, 2704, 2705]) <;> decide +kernel
def bank130 : List (Wire X) := [w0,w1,w2,w3,w4,w5,w6,w7,w9,w10,w11,w23,w48,w78]
theorem cut130 : ¬ Run true goal 13 bank130 := by
  apply reject (sample [1600, 1601, 1728, 1729, 2080, 2081, 2208, 2209]) <;> decide +kernel
def bank131 : List (Wire X) := [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w22,w26,w56]
theorem cut131 : ¬ Run true goal 14 bank131 := by
  apply reject (sample [896, 898, 960, 962, 1056, 1058, 1120, 1122]) <;> decide +kernel
def bank174 : List (Wire X) := [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w26,w31,w78]
theorem cut174 : ¬ Run true goal 14 bank174 := by
  apply reject (sample [1856, 1857, 1984, 1985, 2080, 2081, 2208, 2209]) <;> decide +kernel
def bank273 : List (Wire X) := [w0,w1,w2,w3,w4,w6,w7,w9,w10,w11,w14,w22,w48,w51]
theorem cut273 : ¬ Run true goal 13 bank273 := by
  apply reject (sample [1600, 1601, 1728, 1729, 2064, 2065, 2192, 2193]) <;> decide +kernel
def bank274 : List (Wire X) := [w0,w1,w3,w4,w5,w6,w7,w9,w10,w14,w33,w48,w135]
theorem cut274 : ¬ Run true goal 12 bank274 := by
  apply reject (sample [640, 642, 704, 706, 1056, 1058, 1120, 1122]) <;> decide +kernel
def bank275 : List (Wire X) := [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w14,w22,w33,w47]
theorem cut275 : ¬ Run true goal 14 bank275 := by
  apply reject (sample [896, 898, 960, 962, 1056, 1058, 1120, 1122]) <;> decide +kernel
def bank276 : List (Wire X) := [w0,w1,w2,w3,w4,w5,w6,w7,w9,w10,w14,w22,w33,w48]
theorem cut276 : ¬ Run true goal 13 bank276 := by
  apply reject (sample [640, 642, 704, 706, 1056, 1058, 1120, 1122]) <;> decide +kernel
def bank280 : List (Wire X) := [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w14,w31,w33,w38]
theorem cut280 : ¬ Run true goal 14 bank280 := by
  apply reject (sample [896, 898, 960, 962, 1056, 1058, 1120, 1122]) <;> decide +kernel
def bank301 : List (Wire X) := [w0,w1,w3,w4,w5,w6,w7,w9,w10,w11,w48,w135,w138]
theorem cut301 : ¬ Run true goal 12 bank301 := by
  apply reject (sample [48, 49, 2096, 2097, 130, 131, 2178, 2179]) <;> decide +kernel
def bank303 : List (Wire X) := [w0,w1,w2,w3,w4,w5,w6,w7,w9,w10,w11,w22,w48,w95]
theorem cut303 : ¬ Run true goal 13 bank303 := by
  apply reject (sample [514, 515, 642, 643, 2080, 2081, 2208, 2209]) <;> decide +kernel
def bank308 : List (Wire X) := [w0,w1,w2,w3,w4,w5,w6,w7,w9,w10,w11,w22,w48,w138]
theorem cut308 : ¬ Run true goal 13 bank308 := by
  apply reject (sample [52, 53, 2100, 2101, 130, 131, 2178, 2179]) <;> decide +kernel
def bank309 : List (Wire X) := [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w22,w47,w138]
theorem cut309 : ¬ Run true goal 14 bank309 := by
  apply reject (sample [52, 53, 2100, 2101, 130, 131, 2178, 2179]) <;> decide +kernel
end ActualCorner
