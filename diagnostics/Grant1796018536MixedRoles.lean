import PEqualNP.Defs

namespace Research9755.EdBits
abbrev W := BitVec 8
abbrev M := BitVec 2
def bank (s : M) : List W :=
  match s.toNat with
  | 0 => [0,15,240,255]
  | 1 => [0,5,10,15,80,85,95,160,170,175,240,245,250,255]
  | 2 => [0,3,12,15,48,51,63,192,204,207,240,243,252,255]
  | _ => [0,1,2,3,4,5,7,8,10,11,12,13,14,15,16,17,19,21,31,32,34,35,42,47,48,49,50,51,53,55,58,59,63,64,68,69,76,79,80,81,83,84,85,87,92,93,95,112,115,117,119,127,128,136,138,140,143,160,162,163,168,170,171,172,174,175,176,179,186,187,191,192,196,197,200,202,204,205,206,207,208,213,220,221,223,224,234,236,238,239,240,241,242,243,244,245,247,248,250,251,252,253,254,255]

def merge (s t : M) : Bool := s &&& t != 0 ||
  (bank s).all (fun x => (bank t).all (fun y =>
    (bank (s ||| t)).contains (x &&& y) && (bank (s ||| t)).contains (x ||| y)))
def inv (s : M) : Bool := (bank s).all fun x => (bank s).contains (~~~x)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem allMerge : ∀s t : M, merge s t=true := by decide +kernel
set_option maxRecDepth 12000 in
theorem allInv : ∀s : M, inv s=true := by decide +kernel

inductive Tree : M → W → Prop where
| context (x : W) (ok : x ∈ ([0,15,240,255] : List W)) : Tree 0 x
| first : Tree 1 170
| second : Tree 2 204
| neg {s x} (term : Tree s x) : Tree s (~~~x)
| conj {s t x y} (a : Tree s x) (b : Tree t y) (disj : s &&& t=0) :
    Tree (s ||| t) (x &&& y)
| disj {s t x y} (a : Tree s x) (b : Tree t y) (clean : s &&& t=0) :
    Tree (s ||| t) (x ||| y)

theorem member {s x} (h : Tree s x) : x∈bank s := by
  induction h with
  | context x h => exact h
  | first => decide
  | second => decide
  | neg h ih =>
    exact List.contains_iff_mem.mp (List.all_eq_true.mp (allInv _) _ ih)
  | conj a b hd ia ib =>
    rename_i s t x y
    have h := allMerge s t
    simp only [merge,hd,bne_self_eq_false,Bool.false_or,List.all_eq_true] at h
    exact List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (h x ia y ib)).1
  | disj a b hd ia ib =>
    rename_i s t x y
    have h := allMerge s t
    simp only [merge,hd,bne_self_eq_false,Bool.false_or,List.all_eq_true] at h
    exact List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (h x ia y ib)).2

end Research9755.EdBits
namespace Research9755.TightPair
abbrev X := Fin 8 → Bool
abbrev Ctrl := Fin 2 → Bool
abbrev Input := X × Ctrl
abbrev W := Input → Bool
def raw (i : Fin 2) : W := fun x => x.2 i
def ctxt (f : W) := ∀ z : X,∀ t : Ctrl, f (z,t)=f (z,fun _ => false)
def base (f : W) := (∃i,f=raw i) ∨ ctxt f
abbrev KMap := Fin 10 → Sum (Fin 2) (Fin 8)
variable (kind : KMap)
def pins (a : Input) (i : Fin 10) : Bool :=
  match kind i with
  | .inl j => a.2 j
  | .inr j => a.1 j
def graph (x : Fin 10 → Bool) := (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 2) || (x 1 && x 6) || (x 2 && x 3) || (x 2 && x 7) || (x 3 && x 4) || (x 3 && x 8) || (x 4 && x 9) || (x 5 && x 7) || (x 5 && x 8) || (x 6 && x 8) || (x 6 && x 9) || (x 7 && x 9)
def wanted (a : Input) := graph (pins kind a)
variable (witness : Fin 5 → X)
variable (differs : ∀ i j : Fin 5,i≠j → ∃ t : Ctrl,wanted kind (witness i,t)≠wanted kind (witness j,t))
variable (depends : ∀i : Fin 2, ∃ z : X,∃ t : Ctrl,
  wanted kind (z,t) ≠ wanted kind (z,Function.update t i (!t i)))
inductive Linear : Finset (Fin 2) → W → Prop where
 | context (f : W) (indep : ctxt f) : Linear ∅ f
 | input (i : Fin 2) : Linear {i} (raw i)
 | flip {s f} (a : Linear s f) : Linear s (fun x => !(f x))
 | prod {s t f g} (a : Linear s f) (b : Linear t g) (sep : Disjoint s t) :
     Linear (s∪t) (fun x => f x && g x)
 | join {s t f g} (a : Linear s f) (b : Linear t g) (sep : Disjoint s t) :
     Linear (s∪t) (fun x => f x || g x)

def maps : Fin 14 → Fin 10 → Nat := ![![8, 0, 1, 2, 9, 3, 4, 5, 6, 7], ![8, 0, 1, 2, 3, 9, 4, 5, 6, 7], ![0, 8, 9, 1, 2, 3, 4, 5, 6, 7], ![0, 8, 1, 2, 3, 4, 9, 5, 6, 7], ![0, 1, 8, 9, 2, 3, 4, 5, 6, 7], ![0, 1, 8, 2, 3, 4, 5, 9, 6, 7], ![0, 1, 2, 8, 9, 3, 4, 5, 6, 7], ![0, 1, 2, 8, 3, 4, 5, 6, 9, 7], ![0, 1, 2, 3, 8, 4, 5, 6, 7, 9], ![0, 1, 2, 3, 4, 8, 5, 9, 6, 7], ![0, 1, 2, 3, 4, 8, 5, 6, 9, 7], ![0, 1, 2, 3, 4, 5, 8, 6, 9, 7], ![0, 1, 2, 3, 4, 5, 8, 6, 7, 9], ![0, 1, 2, 3, 4, 5, 6, 8, 7, 9]]
def wits : Fin 14 → Fin 5 → Nat := ![![0, 8, 4, 12, 3], ![0, 8, 32, 40, 3], ![0, 16, 2, 18, 5], ![0, 2, 64, 66, 6], ![0, 2, 4, 6, 5], ![0, 2, 16, 18, 9], ![0, 4, 1, 5, 6], ![0, 4, 16, 20, 6], ![0, 1, 32, 33, 6], ![0, 1, 4, 5, 6], ![0, 1, 8, 9, 6], ![0, 2, 8, 10, 6], ![0, 2, 16, 18, 6], ![0, 4, 16, 20, 6]]


def cuts (e : Fin 14) (i : Fin 10) : Sum (Fin 2) (Fin 8) :=
 let j := maps e i
 if h : j<8 then .inr ⟨j,h⟩ else .inl ⟨(j-8)%2,Nat.mod_lt _ (by decide)⟩
def fiber (e : Fin 14) (j : Fin 5) : X := fun k=>(wits e j).testBit k.val
def point (e : Fin 14) (i : Fin 8) : Input :=
 (fiber e (if i.val.testBit 2 then 3 else 0),fun k=>i.val.testBit k.val)
def mark (s : Finset (Fin 2)) : BitVec 2 :=
 (if 0∈s then 1 else 0) ||| (if 1∈s then 2 else 0)
theorem markUnion : ∀ s t : Finset (Fin 2), mark (s∪t)=mark s ||| mark t := by decide +kernel
theorem markSep : ∀ s t : Finset (Fin 2),Disjoint s t → mark s &&& mark t=0 := by decide +kernel
def contextWord (a b : Bool) : BitVec 8 :=
 (if a then 15 else 0) ||| (if b then 240 else 0)
theorem contextBits : ∀ a b : Bool, ∀ i : Fin 8, (contextWord a b).getLsbD i.val =
 (if i.val.testBit 2 then b else a) := by decide +kernel
theorem contextForm (a b : Bool) : EdBits.Tree 0 (contextWord a b) := by
 apply EdBits.Tree.context
 cases a <;> cases b <;> decide
theorem plot (e : Fin 14) {s : Finset (Fin 2)} {f : W} (term : Linear s f) :
 ∃ w : BitVec 8,EdBits.Tree (mark s) w ∧ ∀ i : Fin 8, f (point e i)=w.getLsbD i.val := by
 induction term with
 | context f co =>
   let a:=f (fiber e 0,fun _=>false)
   let b:=f (fiber e 3,fun _=>false)
   refine ⟨contextWord a b,?_,?_⟩
   · exact contextForm a b
   · intro i
     rw [contextBits]
     by_cases h : i.val.testBit 2
     · simpa [point,h,b] using co (fiber e 3) (fun k=>i.val.testBit k.val)
     · simpa [point,h,a] using co (fiber e 0) (fun k=>i.val.testBit k.val)
 | input j =>
   fin_cases j
   · refine ⟨170,EdBits.Tree.first,?_⟩
     intro i; fin_cases i <;> decide
   · refine ⟨204,EdBits.Tree.second,?_⟩
     intro i; fin_cases i <;> decide
 | flip _ ih =>
   obtain ⟨w,h,r⟩:=ih
   refine ⟨~~~w,EdBits.Tree.neg h,?_⟩
   intro i
   simp [r i,BitVec.getLsbD_not,i.isLt]
 | prod _ _ dis ia ib =>
   obtain ⟨a,h,wa⟩:=ia
   obtain ⟨b,j,wb⟩:=ib
   refine ⟨a &&& b,?_,?_⟩
   · rw [markUnion];exact EdBits.Tree.conj h j (markSep _ _ dis)
   · intro i; simp [wa i,wb i,BitVec.getLsbD_and]
 | join _ _ dis ia ib =>
   obtain ⟨a,h,wa⟩:=ia
   obtain ⟨b,j,wb⟩:=ib
   refine ⟨a ||| b,?_,?_⟩
   · rw [markUnion];exact EdBits.Tree.disj h j (markSep _ _ dis)
   · intro i; simp [wa i,wb i,BitVec.getLsbD_or]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
theorem wantedBits : ∀ e : Fin 14, ∀ i : Fin 8,
 wanted (cuts e) (point e i)=(232 : BitVec 8).getLsbD i.val := by decide +kernel
theorem noLinear (e : Fin 14) (s : Finset (Fin 2)) : ¬ Linear s (wanted (cuts e)) := by
 intro h
 obtain ⟨w,t,rep⟩:=plot e h
 have eq : w=(232 : BitVec 8) := BitVec.eq_of_getLsbD_eq fun i hi =>
   (rep ⟨i,hi⟩).symm.trans (wantedBits e ⟨i,hi⟩)
 rw [eq] at t
 exact (by decide +kernel : ∀ m : BitVec 2,(232 : BitVec 8)∉EdBits.bank m) _ (EdBits.member t)
set_option maxRecDepth 15000 in
set_option maxHeartbeats 8000000 in
theorem different : ∀ e : Fin 14, ∀ i j : Fin 5,i≠j → ∃ t : Ctrl,
 wanted (cuts e) (fiber e i,t) ≠ wanted (cuts e) (fiber e j,t) := by decide +kernel
theorem essential (e : Fin 14) (i : Fin 2) : ∃ x : X, ∃ t : Ctrl,
 wanted (cuts e) (x,t) ≠ wanted (cuts e) (x,Function.update t i (!t i)) := by
 refine ⟨fun _=>false,fun _=>true,?_⟩
 have all : ∀ e : Fin 14, ∀ i : Fin 2,
  wanted (cuts e) ((fun _=>false),(fun _=>true)) ≠
   wanted (cuts e) ((fun _=>false),Function.update (fun _=>true) i false) := by decide +kernel
 exact all e i
end Research9755.TightPair
