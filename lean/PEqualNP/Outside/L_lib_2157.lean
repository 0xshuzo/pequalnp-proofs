import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bits
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2157_aux

namespace Stock757

open PEqualNP.CircuitLowerBounds

def run {α : Type} (value : List α → Gate → α) (gs : List Gate) (w : List α) :=
  gs.foldl (fun w g => w ++ [value w g]) w

theorem runLen {α : Type} (value : List α → Gate → α) (gs : List Gate) (w : List α) :
    (run value gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    change (run value gs (w ++ [value w g])).length = _
    rw [ih]
    simp
    omega

theorem runPrefix {α : Type} (value : List α → Gate → α) (gs : List Gate) (w : List α)
    (i : Nat) (a : α) (inside : i < w.length) :
    (run value gs w).getD i a = w.getD i a := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (run value gs (w ++ [value w g])).getD i a = _
    rw [ih _ (by simp; omega),List.getD_append _ _ _ _ inside]

def val (w : List Bool) (g : Gate) := g.op.eval (g.inputs.map fun i => w.getD i false)
end Stock757

namespace Four2157

abbrev Point := Bool × Bool

def value (t alpha beta cross : Bool) (p : Point) : Bool :=
  Bool.xor (Bool.xor (Bool.xor t (p.1 && alpha)) (p.2 && beta)) ((p.1 && p.2) && cross)

def bad (alpha beta cross : Bool) : Bool :=
  if cross then alpha != beta else alpha && beta

def keep (alpha beta cross : Bool) (p : Point) : Bool :=
  !(bad alpha beta cross && p.1 && p.2)

abbrev before (x y : Point) : Prop :=
  x.1 ≤ y.1 ∧ x.2 ≤ y.2

def lookup (t alpha beta cross : Bool) (p : Point) : Bool :=
  [ (false,false), (false,true), (true,false), (true,true) ].any fun q =>
    (decide (before p q)) && keep alpha beta cross q &&
      (value t alpha beta cross p != value t alpha beta cross q)

theorem directedBound :
    ∀ t alpha beta cross : Bool, bad alpha beta cross = true →
      ∃ mid : Point,
        before (false,false) mid ∧ before mid (true,true) ∧
        value t alpha beta cross (false,false) ≠ value t alpha beta cross mid ∧
        value t alpha beta cross mid ≠ value t alpha beta cross (true,true) := by decide

theorem lookupAgrees (t alpha beta cross : Bool) (p q : Point) :
      keep alpha beta cross p = true → keep alpha beta cross q = true →
      before p q → value t alpha beta cross p ≠ value t alpha beta cross q →
      lookup t alpha beta cross p = true ∧ lookup t alpha beta cross q = false := by
  rcases p with ⟨i,j⟩
  rcases q with ⟨r,s⟩
  cases t <;> cases alpha <;> cases beta <;> cases cross <;>
    cases i <;> cases j <;> cases r <;> cases s <;> decide

theorem onlyTopDropped :
    ∀ (alpha beta cross : Bool) (p : Point),
      keep alpha beta cross p = false ↔ bad alpha beta cross = true ∧ p = (true,true) := by decide

def wrong (f g target : Point → Bool) (p : Point) : Prop :=
  f p ≠ target p ∨ g p ≠ !(target p)

theorem lower (t alpha beta cross : Bool) (L f g : Point → Bool)
    (mon : ∀ p q, before p q → L p ≤ L q → f p ≤ f q ∧ g p ≤ g q)
    (badCase : bad alpha beta cross = true) :
    ∃ p, wrong f g (value t alpha beta cross) p := by
  classical
  by_contra h
  have correct (p : Point) : f p = value t alpha beta cross p ∧ g p = !(value t alpha beta cross p) := by
    constructor
    · by_contra ne
      exact h ⟨p,Or.inl ne⟩
    · by_contra ne
      exact h ⟨p,Or.inr ne⟩
  have force (p q : Point) (ord : before p q) (ne : value t alpha beta cross p ≠ value t alpha beta cross q) :
      L p = true ∧ L q = false := by
    obtain ⟨a,b⟩ := correct p
    obtain ⟨c,d⟩ := correct q
    have noin (ordL : L p ≤ L q) : False := by
      have m := mon p q ord ordL
      rw [a,b,c,d] at m
      cases x : value t alpha beta cross p <;> cases y : value t alpha beta cross q
      · exact ne (x.trans y.symm)
      · exact (by decide : ¬ true ≤ false) (by simpa [x,y] using m.2)
      · exact (by decide : ¬ true ≤ false) (by simpa [x,y] using m.1)
      · exact ne (x.trans y.symm)
    cases ep : L p <;> cases eq : L q
    · exact (noin (by simp [ep,eq])).elim
    · exact (noin (by simp [ep,eq])).elim
    · exact ⟨rfl,rfl⟩
    · exact (noin (by simp [ep,eq])).elim
  obtain ⟨mid,low,high,diffLow,diffHigh⟩ := directedBound t alpha beta cross badCase
  have a := (force (false,false) mid low diffLow).2
  have b := (force mid (true,true) high diffHigh).1
  rw [a] at b
  contradiction

end Four2157

namespace Dot2157

abbrev V (k : Nat) := Fin k → Bool

def dotS {k : Nat} (s : Finset (Fin k)) (x y : V k) : Bool :=
  (s.filter fun i => x i = true ∧ y i = true).card.bodd

def dot {k : Nat} (x y : V k) : Bool := dotS Finset.univ x y

def shift {k : Nat} (a x : V k) : V k := fun i => Bool.xor (x i) (a i)

def selects {k : Nat} (a : V k) (lo : V k → Bool) : Prop :=
  ∀ x, lo (shift a x) = !(lo x)

theorem boddIsDecide (n : Nat) : n.bodd = decide (n % 2 = 1) := by
  unfold Nat.bodd
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

theorem dotForm {k : Nat} (x y : V k) :
    dot x y = decide (((Finset.univ.filter fun i : Fin k => x i = true ∧ y i = true).card % 2) = 1) :=
  boddIsDecide _

theorem shiftTwice {k : Nat} (a x : V k) : shift a (shift a x) = x := by
  funext i
  unfold shift
  cases x i <;> cases a i <;> rfl

theorem dotSymm {k : Nat} (x y : V k) : dot x y = dot y x := by
  unfold dot dotS
  congr 2
  ext i
  simp [and_comm]

theorem dotInsert {k : Nat} (s : Finset (Fin k)) (i : Fin k) (outside : i ∉ s) (x y : V k) :
    dotS (insert i s) x y = Bool.xor (x i && y i) (dotS s x y) := by
  unfold dotS
  have ho : i ∉ s.filter (fun j => x j = true ∧ y j = true) := fun h => outside (Finset.mem_filter.mp h).1
  cases hx : x i <;> cases hy : y i <;> simp [Finset.filter_insert,hx,hy,Finset.card_insert_of_notMem ho]

theorem rearrange : ∀ x a y u v : Bool,
    Bool.xor ((Bool.xor x a) && y) (Bool.xor u v) =
      Bool.xor (Bool.xor (x && y) u) (Bool.xor (a && y) v) := by decide

theorem dotShiftLeft {k : Nat} (a x y : V k) :
    dot (shift a x) y = Bool.xor (dot x y) (dot a y) := by
  unfold dot
  generalize (Finset.univ : Finset (Fin k)) = s
  induction s using Finset.induction_on
  · simp [dotS]
  · rename_i r S outside ih
    rw [dotInsert S r outside, dotInsert S r outside,dotInsert S r outside,ih]
    exact rearrange _ _ _ _ _

theorem dotShiftRight {k : Nat} (b x y : V k) :
    dot x (shift b y) = Bool.xor (dot x y) (dot x b) := by
  rw [dotSymm x (shift b y),dotShiftLeft,dotSymm y x,dotSymm b x]

def phase {k : Nat} (a : V k) (p : Bool) (x : V k) : V k := if p then shift a x else x

theorem table {k : Nat} (a b x y : V k) (p q : Bool) :
    dot (phase a p x) (phase b q y) =
      Four2157.value (dot x y) (dot a y) (dot x b) (dot a b) (p,q) := by
  cases p <;> cases q <;> simp [phase,Four2157.value,dotShiftLeft,dotShiftRight]

def evec {k : Nat} (i : Fin k) : V k := fun j => decide (i = j)

theorem dotBasis {k : Nat} (i : Fin k) (x : V k) (h : x i = true) :
    dot (evec i) x = true := by
  unfold dot dotS
  have one : (Finset.univ.filter fun j => evec i j = true ∧ x j = true) = {i} := by
    ext j
    by_cases e : i = j
    · subst j; simp [evec,h]
    · simp [evec,e,Ne.symm e]
  simp [one]

end Dot2157

namespace Pairs2157

open Dot2157

abbrev Low {k : Nat} (s : V k → Bool) := {x : V k // s x = true}

def root {k : Nat} (a : V k) (s : V k → Bool) (x : V k) : V k :=
  if s x then x else shift a x

theorem rootOk {k : Nat} (a : V k) (s : V k → Bool) (h : selects a s) (x : V k) :
    s (root a s x) = true := by
  cases eq : s x
  · simpa [root,eq] using h x
  · simp [root,eq]

theorem rootPhase {k : Nat} (a : V k) (s : V k → Bool) (h : selects a s) (x : Low s) (b : Bool) :
    root a s (phase a b x.val) = x.val := by
  have eq := x.property
  have opp := h x.val
  cases b <;> simp [root,phase,eq,opp,shiftTwice]

theorem flagPhase {k : Nat} (a : V k) (s : V k → Bool) (h : selects a s) (x : Low s) (b : Bool) :
    (!(s (phase a b x.val))) = b := by
  have eq := x.property
  have opp := h x.val
  cases b <;> simp [phase,eq,opp]

theorem phaseRoot {k : Nat} (a : V k) (s : V k → Bool) (x : V k) :
    phase a (!(s x)) (root a s x) = x := by
  cases eq : s x <;> simp [phase,root,eq,shiftTwice]

def pairEquiv {k : Nat} (a : V k) (s : V k → Bool) (h : selects a s) : V k ≃ Low s × Bool where
  toFun x := (⟨root a s x,rootOk a s h x⟩,!(s x))
  invFun p := phase a p.2 p.1.val
  left_inv := phaseRoot a s
  right_inv p := Prod.ext (Subtype.ext (rootPhase a s h p.1 p.2)) (flagPhase a s h p.1 p.2)

theorem wholeCard (k : Nat) : Fintype.card (V k) = 2^k := by
  simp [Fintype.card_bool]

theorem lowCard {k : Nat} (positive : 1 ≤ k) (a : V k) (s : V k → Bool) (h : selects a s) :
    Fintype.card (Low s) = 2^(k-1) := by
  have card := Fintype.card_congr (pairEquiv a s h)
  have pow : 2^k = 2^(k-1)*2 := by conv_lhs => rw [← Nat.sub_add_cancel positive,pow_succ]
  rw [wholeCard,Fintype.card_prod,Fintype.card_bool,pow] at card
  omega

abbrev Both {k : Nat} (s t : V k → Bool) := {x : V k // s x = true ∧ t x = true}

def restrict {k : Nat} (a : V k) (s t : V k → Bool) (h : selects a s)
    (inv : ∀ x, t (shift a x) = t x) : Low t ≃ Both s t × Bool where
  toFun x := (⟨root a s x.val,rootOk a s h x.val,by
    cases eq : s x.val <;> simpa [root,eq,inv] using x.property⟩,!(s x.val))
  invFun r := ⟨phase a r.2 r.1.val,by cases eq : r.2 <;> simpa [phase,eq,inv] using r.1.property.2⟩
  left_inv x := Subtype.ext (phaseRoot a s x.val)
  right_inv r := Prod.ext (Subtype.ext (rootPhase a s h ⟨r.1.val,r.1.property.1⟩ r.2))
    (flagPhase a s h ⟨r.1.val,r.1.property.1⟩ r.2)

theorem splitCount {k : Nat} (positive : 1 ≤ k) (a b : V k) (s : V k → Bool) (hs : selects a s)
    (hb : ∃ i, b i = true) (perp : dot a b = false) :
    Fintype.card (Both s (fun x => dot x b))*2 = 2^(k-1) := by
  obtain ⟨i,hi⟩ := hb
  have alt : selects (evec i) (fun x => dot x b) := by
    intro x
    change dot (shift (evec i) x) b = !(dot x b)
    rw [dotShiftLeft,dotBasis i b hi]
    cases dot x b <;> rfl
  have inv (x : V k) : dot (shift a x) b = dot x b := by simp [dotShiftLeft,perp]
  have counts := Fintype.card_congr (restrict a s (fun x => dot x b) hs inv)
  rw [lowCard positive (evec i) _ alt,Fintype.card_prod,Fintype.card_bool] at counts
  exact counts.symm

theorem nonOrthogonal {k : Nat} (a b : V k) (h : dot a b = true) :
    selects a (fun x => !(dot x b)) ∧ selects b (fun y => !(dot a y)) := by
  constructor
  · intro x
    simp only [dotShiftLeft,h]
    cases dot x b <;> rfl
  · intro y
    simp only [dotShiftRight,h]
    cases dot a y <;> rfl

end Pairs2157

namespace Wire2157

open PEqualNP.CircuitLowerBounds

def LeW (x y : List Bool) : Prop := ∀ i, x.getD i false ≤ y.getD i false

theorem boolLe (x y : Bool) : x ≤ y ↔ (x = true → y = true) := by
  cases x <;> cases y <;> decide

theorem appendLe {x y u v : List Bool} (len : x.length = y.length) (a : LeW x y) (b : LeW u v) :
    LeW (x ++ u) (y ++ v) := by
  intro i
  by_cases hi : i < x.length
  · rw [List.getD_append _ _ _ _ hi,List.getD_append _ _ _ _ (len ▸ hi)]
    exact a i
  · have hr := Nat.le_of_not_gt hi
    rw [List.getD_append_right _ _ _ _ hr,List.getD_append_right _ _ _ _ (len ▸ hr),len]
    exact b _

theorem reflW (x : List Bool) : LeW x x := fun _ => le_rfl

theorem singleLe {x y : Bool} (h : x ≤ y) : LeW [x] [y] := by
  intro i
  cases i with
  | zero => exact h
  | succ n => simp

theorem valLe {x y : List Bool} (h : LeW x y) (g : Gate)
    (op : g.op ∈ ({GateOp.and,GateOp.or} : Set GateOp)) :
    g.op.eval (g.inputs.map fun i => x.getD i false) ≤
    g.op.eval (g.inputs.map fun i => y.getD i false) := by
  simp at op
  apply (boolLe _ _).2
  rcases op with ha | ho
  · simp only [ha,GateOp.eval,List.all_eq_true,List.mem_map,forall_exists_index,and_imp]
    intro m z i im eq
    subst z
    exact (boolLe _ _).1 (h i) (m _ i im rfl)
  · rw [ho]
    change ((g.inputs.map (fun i => x.getD i false)).any id = true →
      (g.inputs.map (fun i => y.getD i false)).any id = true)
    intro yes
    obtain ⟨z, hz, trueZ⟩ := List.any_eq_true.mp yes
    obtain ⟨i, hi, eq⟩ := List.mem_map.mp hz
    exact List.any_eq_true.mpr ⟨_,List.mem_map.mpr ⟨i,hi,rfl⟩,(boolLe _ _).1 (h i) (eq.trans trueZ)⟩

theorem wiresLe (C : Circuit) (mono : PEqualNP.MetaComplexity.Monotone2 C)
    {x y : List Bool} (len : x.length = y.length) (h : LeW x y) :
    LeW (C.wires x) (C.wires y) := by
  rcases C with ⟨gs⟩
  unfold Circuit.wires
  induction gs generalizing x y with
  | nil => exact h
  | cons g gs ih =>
    simp only [List.foldl_cons]
    apply ih (by simpa using len) (appendLe len h (singleLe (valLe h g (mono g (by simp)).1)))
    intro z hz
    exact mono z (List.mem_cons_of_mem _ hz)

end Wire2157

namespace Encode2157
open Dot2157 Pairs2157 Wire2157

def rails {k : Nat} (x : V k) : List Bool :=
  List.ofFn x ++ List.ofFn (fun i => !(x i))

def block {k : Nat} (a : V k) (s : V k → Bool) (x : V k) : List Bool :=
  rails (root a s x) ++ [!(s x)]

def input {k : Nat} (a b : V k) (s t : V k → Bool) (L : V k → V k → Bool)
    (z : V k × V k) : List Bool :=
  block a s z.1 ++ block b t z.2 ++ [L z.1 z.2]

theorem railsLen {k : Nat} (x : V k) : (rails x).length = 2*k := by
  simp [rails]; omega

theorem blockLen {k : Nat} (a : V k) (s : V k → Bool) (x : V k) :
    (block a s x).length = 2*k+1 := by simp [block,railsLen]

theorem inputLen {k : Nat} (a b : V k) (s t : V k → Bool) (L : V k → V k → Bool)
    (z : V k × V k) : (input a b s t L z).length = 4*k+3 := by
  simp [input,blockLen]; omega

theorem splitLe {x y u v : List Bool} (len : x.length = y.length)
    (h : LeW (x ++ u) (y ++ v)) : LeW x y ∧ LeW u v := by
  constructor
  · intro i
    by_cases hi : i < x.length
    · simpa only [List.getD_append _ _ _ _ hi,List.getD_append _ _ _ _ (len ▸ hi)] using h i
    · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
      cases y.getD i false <;> decide
  · intro i
    have hx : x.length ≤ x.length+i := by omega
    have hy : y.length ≤ x.length+i := by omega
    have e : x.length+i-x.length = i := by omega
    have f : x.length+i-y.length = i := by omega
    simpa only [List.getD_append_right _ _ _ _ hx,List.getD_append_right _ _ _ _ hy,e,f] using h (x.length+i)

theorem railsLe {k : Nat} {x y : V k} (h : LeW (rails x) (rails y)) : x = y := by
  have h' := splitLe (by simp : (List.ofFn x).length = (List.ofFn y).length) h
  funext i
  have pos : x i ≤ y i := by
    simpa [List.getD_eq_getElem?_getD,List.getElem?_ofFn,i.isLt] using h'.1 i.val
  have neg : (!(x i)) ≤ (!(y i)) := by
    simpa [List.getD_eq_getElem?_getD,List.getElem?_ofFn,i.isLt] using h'.2 i.val
  cases hx : x i <;> cases hy : y i
  · rfl
  · exact ((by decide : ¬ true ≤ false) (by simpa [hx,hy] using neg)).elim
  · exact ((by decide : ¬ true ≤ false) (by simpa [hx,hy] using pos)).elim
  · rfl

theorem blockSplit {k : Nat} (a : V k) (s : V k → Bool) {x y : V k}
    (h : LeW (block a s x) (block a s y)) :
    root a s x = root a s y ∧ ( !(s x)) ≤ (!(s y)) := by
  have h' := splitLe (by simp [railsLen] : (rails (root a s x)).length = (rails (root a s y)).length) h
  exact ⟨railsLe h'.1,h'.2 0⟩

theorem blockOrder {k : Nat} (a : V k) (s : V k → Bool) {x y : V k}
    (eq : root a s x = root a s y) (ord : (!(s x)) ≤ (!(s y))) :
    LeW (block a s x) (block a s y) := by
  unfold block
  rw [eq]
  exact appendLe rfl (reflW _) (singleLe ord)

theorem inputSplit {k : Nat} (a b : V k) (s t : V k → Bool) (L : V k → V k → Bool)
    {x y : V k × V k} (h : LeW (input a b s t L x) (input a b s t L y)) :
    root a s x.1 = root a s y.1 ∧ root b t x.2 = root b t y.2 ∧
      Four2157.before (!(s x.1),!(t x.2)) (!(s y.1),!(t y.2)) ∧ L x.1 x.2 ≤ L y.1 y.2 := by
  have all := splitLe (by simp [blockLen] :
    (block a s x.1 ++ block b t x.2).length = (block a s y.1 ++ block b t y.2).length) h
  have blocks := splitLe (by simp [blockLen] : (block a s x.1).length = (block a s y.1).length) all.1
  have left := blockSplit a s blocks.1
  have right := blockSplit b t blocks.2
  exact ⟨left.1,right.1,⟨left.2,right.2⟩,all.2 0⟩

theorem inputOrder {k : Nat} (a b : V k) (s t : V k → Bool) (L : V k → V k → Bool)
    {x y : V k × V k} (left : root a s x.1 = root a s y.1)
    (right : root b t x.2 = root b t y.2)
    (ord : Four2157.before (!(s x.1),!(t x.2)) (!(s y.1),!(t y.2)))
    (lookup : L x.1 x.2 ≤ L y.1 y.2) :
    LeW (input a b s t L x) (input a b s t L y) :=
  appendLe (by simp [blockLen])
    (appendLe (by simp [blockLen]) (blockOrder a s left ord.1) (blockOrder b t right ord.2))
    (singleLe lookup)

end Encode2157

namespace Counts2157
open Dot2157 Pairs2157
open scoped BigOperators

abbrev Base {k : Nat} (s t : V k → Bool) := Low s × Low t

def alpha {k : Nat} (a : V k) {s t : V k → Bool} (z : Base s t) : Bool := dot a z.2.val
def beta {k : Nat} (b : V k) {s t : V k → Bool} (z : Base s t) : Bool := dot z.1.val b

abbrev Bad {k : Nat} (a b : V k) (s t : V k → Bool) :=
  {z : Base s t // Four2157.bad (alpha a z) (beta b z) (dot a b) = true}

def totals {k : Nat} (s t : V k → Bool) (a b : V k) : Nat :=
  let N := 2^(k-1)
  let U := Fintype.card (Both s fun x => dot x b)
  let W := Fintype.card (Both t fun y => dot a y)
  if dot a b then U*(N-W)+(N-U)*W else U*W

theorem insideCount {k : Nat} (s f : V k → Bool) (p : Bool) :
    Fintype.card {x : Low s // f x.val = p} =
      Fintype.card {x : V k // s x = true ∧ f x = p} := by
  apply Fintype.card_congr
  exact ⟨fun x => ⟨x.val.val,x.val.property,x.property⟩,
    fun x => ⟨⟨x.val,x.property.1⟩,x.property.2⟩,fun _ => rfl,fun _ => rfl⟩

theorem counts {k : Nat} (s f : V k → Bool) :
    Fintype.card {x : Low s // f x.val = false} =
      Fintype.card (Low s) - Fintype.card (Both s f) := by
  have eq : Fintype.card {x : Low s // ¬ f x.val = true} =
      Fintype.card {x : Low s // f x.val = false} := by
    apply Fintype.card_congr
    exact ⟨fun x => ⟨x.val,by cases e : f x.val; rfl; exact (x.property e).elim⟩,
      fun x => ⟨x.val,by simp [x.property]⟩,fun _ => rfl,fun _ => rfl⟩
  rw [← eq,Fintype.card_subtype_compl,insideCount]

theorem cardinal {k : Nat} (hk : 1 ≤ k) (a b : V k) (s t : V k → Bool)
    (hs : selects a s) (ht : selects b t) :
    Fintype.card (Bad a b s t) = totals s t a b := by
  let U : Bool → Finset (Low s) := fun p => Finset.univ.filter (fun x => dot x.val b = p)
  let W : Bool → Finset (Low t) := fun p => Finset.univ.filter (fun y => dot a y.val = p)
  have u (p : Bool) : (U p).card = Fintype.card {x : Low s // dot x.val b = p} :=
    (Fintype.card_subtype _).symm
  have w (p : Bool) : (W p).card = Fintype.card {y : Low t // dot a y.val = p} :=
    (Fintype.card_subtype _).symm
  rw [Fintype.card_subtype]
  cases cross : dot a b
  · have eq : (Finset.univ.filter fun z : Base s t =>
        Four2157.bad (alpha a z) (beta b z) false = true) = U true ×ˢ W true := by
      ext z
      simp [U,W,alpha,beta,Four2157.bad,and_comm]
    rw [eq,Finset.card_product,u,w,insideCount s (fun x => dot x b),insideCount t (fun y => dot a y)]
    simp [totals,cross]
  · have eq : (Finset.univ.filter fun z : Base s t =>
        Four2157.bad (alpha a z) (beta b z) true = true) =
        (U true ×ˢ W false) ∪ (U false ×ˢ W true) := by
      ext z
      cases r : dot z.1.val b <;> cases c : dot a z.2.val <;>
        simp [U,W,alpha,beta,Four2157.bad,r,c]
    have disj : Disjoint (U true ×ˢ W false) (U false ×ˢ W true) := by
      refine Finset.disjoint_left.mpr ?_
      intro z h g
      have f := (Finset.mem_filter.mp (Finset.mem_product.mp h).1).2
      have q := (Finset.mem_filter.mp (Finset.mem_product.mp g).1).2
      rw [f] at q
      contradiction
    rw [eq,Finset.card_union_of_disjoint disj,Finset.card_product,Finset.card_product,
      u true,u false,w true,w false,counts s (fun x => dot x b),counts t (fun y => dot a y),insideCount s (fun x => dot x b),insideCount t (fun y => dot a y),
      lowCard hk a s hs,lowCard hk b t ht]
    simp [totals,cross]

theorem orthoTotal {k : Nat} (hk : 1 ≤ k) (a b : V k) (ha : ∃ i, a i = true)
    (hb : ∃ i, b i = true) (s t : V k → Bool) (hs : selects a s) (ht : selects b t)
    (cross : dot a b = false) : 16*totals s t a b = 4^k := by
  have hU := splitCount hk a b s hs hb cross
  have hW := splitCount hk b a t ht ha ((dotSymm b a).trans cross)
  have eq : Fintype.card (Both t (fun y => dot y a)) =
      Fintype.card (Both t (fun y => dot a y)) := by
    apply Fintype.card_congr
    exact ⟨fun y => ⟨y.val,y.property.1,(dotSymm a y.val).trans y.property.2⟩,
      fun y => ⟨y.val,y.property.1,(dotSymm y.val a).trans y.property.2⟩, fun _ => rfl,fun _ => rfl⟩
  rw [eq] at hW
  have pow : 2^k = 2^(k-1)*2 := by conv_lhs => rw [← Nat.sub_add_cancel hk,pow_succ]
  have base : 4^k = (2^k)*(2^k) := by rw [← Nat.mul_pow]
  rw [base,pow]
  simp only [totals,cross,Bool.false_eq_true,ite_false]
  nlinarith only [congrArg₂ (· * ·) hU hW]

theorem noBad {k : Nat} (a b : V k) (cross : dot a b = true) :
    IsEmpty (Bad a b (fun x => !(dot x b)) (fun y => !(dot a y))) := by
  refine ⟨fun z => ?_⟩
  have r := z.val.1.property
  have c := z.val.2.property
  simp only [Bool.not_eq_true'] at r c
  have h := z.property
  simp [Four2157.bad,alpha,beta,cross,r,c] at h

theorem errorSum {k : Nat} (p : V k × V k → Prop) [DecidablePred p] :
    Fintype.card {z // p z} =
      ∑ x : V k, (Finset.univ.filter fun y : V k => p (x,y)).card := by
  classical
  rw [Fintype.card_subtype]
  have eq := (Finset.sum_boole (R := Nat) p (Finset.univ : Finset (V k × V k))).symm
  simp only [Nat.cast_id] at eq
  calc
    _ = _ := eq
    _ = _ := by
      rw [← Finset.univ_product_univ, Finset.sum_product]
      simp

end Counts2157

namespace Builder2157

open PEqualNP.CircuitLowerBounds Stock757
abbrev eval := run val

def Good (n : Nat) (gs : List Gate) : Prop :=
  (∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧
  ∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨.or, []⟩).inputs, i < n+j

theorem validity (n : Nat) (gs : List Gate) (out : Nat) (h : Good n gs) :
    PEqualNP.MetaComplexity.Monotone2 ⟨gs,out⟩ ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack n ⟨gs,out⟩ := h

theorem empty (n : Nat) : Good n [] := by simp [Good]

theorem add (n : Nat) (gs : List Gate) (g : Gate) (h : Good n gs)
    (op : g.op ∈ ({GateOp.and,GateOp.or} : Set GateOp)) (count : g.inputs.length ≤ 2)
    (bs : ∀ i ∈ g.inputs, i < n+gs.length) : Good n (gs ++ [g]) := by
  constructor
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact h.1 _ hz
    · have eq := List.mem_singleton.mp hz
      simpa [eq] using And.intro op count
  · intro j hj i hi
    by_cases old : j < gs.length
    · rw [List.getD_append _ _ _ _ old] at hi
      exact h.2 _ old _ hi
    · have eq : j = gs.length := by simp at hj; omega
      subst j
      rw [List.getD_append_right _ _ _ _ le_rfl] at hi
      simpa using bs i (by simpa using hi)

theorem join (n : Nat) (gs hs : List Gate) (hg : Good n gs) (hh : Good (n+gs.length) hs) :
    Good n (gs ++ hs) := by
  constructor
  · intro z hz
    exact (List.mem_append.mp hz).elim (hg.1 z) (hh.1 z)
  · intro j hj i hi
    by_cases old : j < gs.length
    · rw [List.getD_append _ _ _ _ old] at hi
      exact hg.2 _ old _ hi
    · rw [List.getD_append_right _ _ _ _ (by omega)] at hi
      have localLt : j-gs.length < hs.length := by simp at hj; omega
      have bound := hh.2 _ localLt _ hi
      omega

theorem appendEval (gs hs : List Gate) (x : List Bool) :
    eval (gs ++ hs) x = eval hs (eval gs x) := by simp [run,List.foldl_append]

theorem atLast (n : Nat) (gs : List Gate) (g : Gate) (x : List Bool) (len : x.length = n) :
    (eval (gs ++ [g]) x).getD (n+gs.length) false = val (eval gs x) g := by
  rw [appendEval]
  have w : (eval gs x).length = n+gs.length := by simp [runLen,len]
  rw [← w]
  change ((eval gs x) ++ [val (eval gs x) g]).getD (eval gs x).length false = _
  rw [List.getD_append_right _ _ _ _ le_rfl]
  simp

theorem lastRead (n : Nat) (gs : List Gate) (g : Gate) (x : List Bool) (len : x.length = n)
    (i : Nat) (hi : i < n+gs.length) :
    (eval (gs ++ [g]) x).getD i false = (eval gs x).getD i false := by
  rw [appendEval]
  exact runPrefix val [g] _ _ _ (by simpa [runLen,len] using hi)

theorem andBuild (n : Nat) (is : List Nat) (bound : ∀ i ∈ is, i < n) :
    ∃ gs o, Good n gs ∧ o < n+gs.length ∧ gs.length ≤ max 1 is.length ∧
      ∀ x : List Bool, x.length = n →
        (eval gs x).getD o false = (is.map fun i => x.getD i false).all id := by
  induction is with
  | nil =>
    refine ⟨[⟨.and,[]⟩], n, ?_, by simp, by simp, ?_⟩
    · exact add n [] _ (empty n) (by simp) (by simp) (by simp)
    · intro x len
      simpa [val,GateOp.eval] using atLast n [] ⟨.and,[]⟩ x len
  | cons i is ih =>
    have ib := bound i (by simp)
    have tb : ∀ j ∈ is, j < n := fun j hj => bound j (by simp [hj])
    cases is with
    | nil =>
      exact ⟨[],i,empty n,by simpa using ib,by simp,by intro x len; simp [run]⟩
    | cons j js =>
      obtain ⟨gs,o,hg,ho,hsize,hev⟩ := ih tb
      let g : Gate := ⟨.and,[i,o]⟩
      have ia : i < n+gs.length := by omega
      refine ⟨gs ++ [g],n+gs.length,add n gs g hg (by simp [g]) (by simp [g]) ?_,by simp,?_,?_⟩
      · intro b hb
        rcases (show b = i ∨ b = o by simpa [g] using hb) with rfl | rfl
        · exact ia
        · exact ho
      · simp at hsize ⊢
        omega
      · intro x len
        rw [atLast n gs g x len]
        have ro := runPrefix val gs x i false (by simpa [len] using ib)
        simp only [g,val,GateOp.eval,List.map_cons,List.map_nil,List.all_cons,List.all_nil,id,Bool.and_true]
        change ((eval gs x).getD i false && (eval gs x).getD o false) =
          (x.getD i false && ((j::js).map (fun i => x.getD i false)).all id)
        rw [ro,hev x len]

def isTerm (x : List Bool) (is : List Nat) : Bool :=
  (is.map fun i => x.getD i false).all id

theorem orBuild (w n : Nat) (wn : w ≤ n) (positive : 1 ≤ w) (terms : List (List Nat))
    (valid : ∀ t ∈ terms, ∀ i ∈ t, i < w)
    (width : ∀ t ∈ terms, t.length ≤ w) :
    ∃ gs o, Good n gs ∧ o < n+gs.length ∧ gs.length ≤ (w+1)*terms.length+1 ∧
      ∀ x : List Bool, x.length = n →
        (eval gs x).getD o false = (terms.map (isTerm x)).any id := by
  induction terms generalizing n with
  | nil =>
    refine ⟨[⟨.or,[]⟩],n,add n [] _ (empty n) (by simp) (by simp) (by simp),by simp,by simp,?_⟩
    intro x len
    simpa [val,GateOp.eval] using atLast n [] ⟨.or,[]⟩ x len
  | cons t ts ih =>
    have tb : ∀ i ∈ t, i < n := fun i hi => lt_of_lt_of_le (valid t (by simp) i hi) wn
    have restValid : ∀ t ∈ ts, ∀ i ∈ t, i < w := fun t ht => valid t (List.mem_cons_of_mem _ ht)
    have restWidth : ∀ t ∈ ts, t.length ≤ w := fun t ht => width t (List.mem_cons_of_mem _ ht)
    obtain ⟨gs,u,hg,hu,hsize,heg⟩ := andBuild n t tb
    have gsize : gs.length ≤ w := hsize.trans (max_le positive (width t (by simp)))
    obtain ⟨hs,v,hh,hv,tsize,heh⟩ := ih (n+gs.length) (by omega) restValid restWidth
    let g : Gate := ⟨.or,[u,v]⟩
    have ub : u < n+(gs++hs).length := by simp; omega
    have vb : v < n+(gs++hs).length := by simp; omega
    refine ⟨(gs++hs)++[g],n+(gs++hs).length,add n (gs++hs) g (join n gs hs hg hh)
      (by simp [g]) (by simp [g]) ?_,by simp,?_,?_⟩
    · intro i hi
      rcases (show i = u ∨ i = v by simpa [g] using hi) with rfl | rfl
      · exact ub
      · exact vb
    · simp only [List.length_append,List.length_cons,List.length_nil,Nat.mul_succ]
      omega
    · intro x len
      have xl : (eval gs x).length = n+gs.length := by simp [runLen,len]
      have prefixEq : (eval (gs++hs) x).getD u false = (eval gs x).getD u false := by
        rw [appendEval]
        exact runPrefix val hs _ _ _ (xl ▸ hu)
      have eqt (l : List Nat) (hl : l ∈ ts) : isTerm (eval gs x) l = isTerm x l := by
        unfold isTerm
        congr 1
        apply List.map_congr_left
        intro i hi
        exact runPrefix val gs _ _ _ (by rw [len]; exact (restValid _ hl _ hi).trans_le wn)
      have eqts : ts.map (isTerm (eval gs x)) = ts.map (isTerm x) :=
        List.map_congr_left eqt
      rw [atLast n (gs++hs) g x len]
      simp only [g,val,GateOp.eval,List.map_cons,List.map_nil,List.any_cons,List.any_nil,id,Bool.or_false]
      change ((eval (gs++hs) x).getD u false || (eval (gs++hs) x).getD v false) =
        (isTerm x t || (ts.map (isTerm x)).any id)
      rw [prefixEq,heg x len,appendEval,heh (eval gs x) xl,eqts]
      rfl

end Builder2157

namespace Grid2157
open Dot2157 Pairs2157 Encode2157 Counts2157 Wire2157
open PEqualNP.CircuitLowerBounds

section PairGrid
variable {k : Nat} (a b : V k) (s t : V k → Bool)

def base (hs : selects a s) (ht : selects b t) (z : V k × V k) : Base s t :=
  ⟨⟨root a s z.1,rootOk a s hs z.1⟩,⟨root b t z.2,rootOk b t ht z.2⟩⟩

def flags (z : V k × V k) : Four2157.Point := (!(s z.1),!(t z.2))

def point (z : Base s t) (p : Four2157.Point) : V k × V k :=
  (phase a p.1 z.1.val,phase b p.2 z.2.val)

theorem basePoint (hs : selects a s) (ht : selects b t) (z : Base s t) (p : Four2157.Point) :
    base a b s t hs ht (point a b s t z p) = z :=
  Prod.ext (Subtype.ext (rootPhase a s hs z.1 p.1)) (Subtype.ext (rootPhase b t ht z.2 p.2))

theorem flagsPoint (hs : selects a s) (ht : selects b t) (z : Base s t) (p : Four2157.Point) :
    flags s t (point a b s t z p) = p :=
  Prod.ext (flagPhase a s hs z.1 p.1) (flagPhase b t ht z.2 p.2)

theorem pointBase (hs : selects a s) (ht : selects b t) (z : V k × V k) :
    point a b s t (base a b s t hs ht z) (flags s t z) = z :=
  Prod.ext (phaseRoot a s z.1) (phaseRoot b t z.2)

def target (z : Base s t) (p : Four2157.Point) : Bool :=
  Four2157.value (dot z.1.val z.2.val) (alpha a z) (beta b z) (dot a b) p

theorem pointDot (z : Base s t) (p : Four2157.Point) :
    dot (point a b s t z p).1 (point a b s t z p).2 = target a b s t z p :=
  table a b z.1.val z.2.val p.1 p.2

def kept (hs : selects a s) (ht : selects b t) (z : V k × V k) : Bool :=
  let r := base a b s t hs ht z
  Four2157.keep (alpha a r) (beta b r) (dot a b) (flags s t z)

def look (hs : selects a s) (ht : selects b t) (x y : V k) : Bool :=
  let r := base a b s t hs ht (x,y)
  Four2157.lookup (dot r.1.val r.2.val) (alpha a r) (beta b r) (dot a b) (flags s t (x,y))

abbrev wrong (L : V k → V k → Bool) (C : Circuit) (u v : Nat) (z : V k × V k) : Prop :=
  let ws := C.wires (input a b s t L z)
  ws.getD u false ≠ dot z.1 z.2 ∨ ws.getD v false ≠ !(dot z.1 z.2)

theorem lowerGrid (hs : selects a s) (ht : selects b t) (L : V k → V k → Bool)
    (C : Circuit) (u v : Nat) (mono : PEqualNP.MetaComplexity.Monotone2 C) :
    Fintype.card (Bad a b s t) ≤ Fintype.card {z // wrong a b s t L C u v z} := by
  classical
  have witness (z : Bad a b s t) : ∃ p, wrong a b s t L C u v (point a b s t z.val p) := by
    let Lp := fun p => L (point a b s t z.val p).1 (point a b s t z.val p).2
    let f := fun p => (C.wires (input a b s t L (point a b s t z.val p))).getD u false
    let g := fun p => (C.wires (input a b s t L (point a b s t z.val p))).getD v false
    have mon (p q : Four2157.Point) (pq : Four2157.before p q) (l : Lp p ≤ Lp q) :
        f p ≤ f q ∧ g p ≤ g q := by
      have h := inputOrder a b s t L
        ((rootPhase a s hs z.val.1 p.1).trans (rootPhase a s hs z.val.1 q.1).symm)
        ((rootPhase b t ht z.val.2 p.2).trans (rootPhase b t ht z.val.2 q.2).symm)
        (by
          change Four2157.before (flags s t (point a b s t z.val p)) (flags s t (point a b s t z.val q))
          simpa only [flagsPoint a b s t hs ht z.val] using pq) l
      have hw := wiresLe C mono (by simp [inputLen]) h
      exact ⟨hw u,hw v⟩
    obtain ⟨p,hp⟩ := Four2157.lower (dot z.val.1.val z.val.2.val) (alpha a z.val) (beta b z.val)
      (dot a b) Lp f g mon z.property
    refine ⟨p,?_⟩
    unfold wrong
    rw [pointDot]
    exact hp
  let f : Bad a b s t → {z // wrong a b s t L C u v z} :=
    fun z => ⟨point a b s t z.val (Classical.choose (witness z)),Classical.choose_spec (witness z)⟩
  apply Fintype.card_le_of_injective f
  intro x y eq
  have p := congrArg (fun z => base a b s t hs ht z.val) eq
  apply Subtype.ext
  simpa only [f,basePoint] using p

theorem upperGrid (hs : selects a s) (ht : selects b t) (L : V k → V k → Bool)
    (C : Circuit) (u v : Nat)
    (correct : ∀ z, kept a b s t hs ht z = true → ¬ wrong a b s t L C u v z) :
    Fintype.card {z // wrong a b s t L C u v z} ≤ Fintype.card (Bad a b s t) := by
  have dropped (z : {z // wrong a b s t L C u v z}) :
      Four2157.bad (alpha a (base a b s t hs ht z.val)) (beta b (base a b s t hs ht z.val))
        (dot a b) = true ∧ flags s t z.val = (true,true) := by
    apply (Four2157.onlyTopDropped _ _ _ _).1
    change kept a b s t hs ht z.val = false
    cases eq : kept a b s t hs ht z.val
    · rfl
    · exact (correct z.val eq z.property).elim
  let f : {z // wrong a b s t L C u v z} → Bad a b s t :=
    fun z => ⟨base a b s t hs ht z.val,(dropped z).1⟩
  apply Fintype.card_le_of_injective f
  intro x y eq
  have r : base a b s t hs ht x.val = base a b s t hs ht y.val := congrArg Subtype.val eq
  apply Subtype.ext
  rw [← pointBase a b s t hs ht x.val,← pointBase a b s t hs ht y.val,r,(dropped x).2,(dropped y).2]

theorem lookSound (hs : selects a s) (ht : selects b t) {x y : V k × V k}
    (xx : kept a b s t hs ht x = true) (yy : kept a b s t hs ht y = true)
    (h : LeW (input a b s t (look a b s t hs ht) x) (input a b s t (look a b s t hs ht) y)) :
    dot x.1 x.2 = dot y.1 y.2 := by
  obtain ⟨r,c,ord,l⟩ := inputSplit a b s t _ h
  have rb : base a b s t hs ht x = base a b s t hs ht y :=
    Prod.ext (Subtype.ext r) (Subtype.ext c)
  have dy (z : V k × V k) : dot z.1 z.2 = target a b s t (base a b s t hs ht z) (flags s t z) := by
    simpa only [pointBase] using (pointDot a b s t (base a b s t hs ht z) (flags s t z))
  by_contra diff
  rw [dy x,dy y,← rb] at diff
  unfold kept at xx yy
  rw [← rb] at yy
  have lk := Four2157.lookupAgrees _ _ _ _ (flags s t x) (flags s t y) xx yy ord diff
  change (look a b s t hs ht x.1 x.2) ≤ (look a b s t hs ht y.1 y.2) at l
  have ex : (x.1,x.2) = x := rfl
  have ey : (y.1,y.2) = y := rfl
  unfold look at l
  rw [ex,ey,← rb,lk.1,lk.2] at l
  exact (by decide : ¬ true ≤ false) l
end PairGrid

end Grid2157

namespace Decoder2157
open Dot2157 Pairs2157 Encode2157 Counts2157 Wire2157 Grid2157 Builder2157
open PEqualNP.CircuitLowerBounds

def support (w : Nat) (x : List Bool) : List Nat :=
  (List.range w).filter fun i => x.getD i false

theorem widthSupport (w : Nat) (x : List Bool) : (support w x).length ≤ w := by
  simpa [support] using List.length_filter_le (fun i => x.getD i false) (List.range w)

theorem insideSupport (w : Nat) (x : List Bool) (i : Nat) (hi : i ∈ support w x) : i < w :=
  List.mem_range.mp (List.mem_filter.mp hi).1

theorem evalSupport (w : Nat) (x y : List Bool) (len : x.length = w) :
    isTerm y (support w x) = true ↔ LeW x y := by
  constructor
  · intro yes i
    apply (boolLe _ _).2
    intro bit
    have lt : i < w := by
      by_contra hn
      have missing := List.getElem?_eq_none (l := x) (i := i) (by omega)
      simp [List.getD_eq_getElem?_getD,missing] at bit
    have mem : i ∈ support w x := List.mem_filter.mpr ⟨List.mem_range.mpr lt,bit⟩
    exact List.all_eq_true.mp yes _ (List.mem_map.mpr ⟨i,mem,rfl⟩)
  · intro less
    apply List.all_eq_true.mpr
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    exact (boolLe _ _).1 (less i) (List.mem_filter.mp hi).2

theorem twoDnf {A : Type} [Fintype A] (w : Nat) (pos : 1 ≤ w)
    (encode : A → List Bool) (keep target : A → Bool)
    (len : ∀ z, (encode z).length = w)
    (uniform : ∀ x y, keep x = true → keep y = true → LeW (encode x) (encode y) → target x = target y) :
    ∃ (C : Circuit) (u v : Nat), PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack w C ∧
      u < w+C.size ∧ v < w+C.size ∧ C.size ≤ (w+1)*Fintype.card A+2 ∧
      ∀ z, keep z = true →
        (C.wires (encode z)).getD u false = target z ∧
        (C.wires (encode z)).getD v false = !(target z) := by
  classical
  let S (b : Bool) := Finset.univ.filter (fun x : A => keep x = true ∧ target x = b)
  let terms (b : Bool) := (S b).toList.map (fun x => support w (encode x))
  have nterms (b : Bool) : (terms b).length = (S b).card := by simp [terms]
  have count : (terms true).length+(terms false).length ≤ Fintype.card A := by
    have disj : Disjoint (S true) (S false) := by
      refine Finset.disjoint_left.mpr ?_
      intro a ha hb
      exact (by decide : true ≠ false) ((Finset.mem_filter.mp ha).2.2.symm.trans (Finset.mem_filter.mp hb).2.2)
    rw [nterms,nterms,← Finset.card_union_of_disjoint disj]
    exact Finset.card_le_univ _
  have bits (b : Bool) (is : List Nat) (mem : is ∈ terms b) :
      (∀ i ∈ is, i < w) ∧ is.length ≤ w := by
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨fun i => insideSupport w _ i,widthSupport w _⟩
  obtain ⟨gs,u,hg,hu,sg,eg⟩ := orBuild w w le_rfl pos (terms true)
    (fun is hi => (bits _ is hi).1) (fun is hi => (bits _ is hi).2)
  obtain ⟨hs,v,hh,hv,sh,eh⟩ := orBuild w (w+gs.length) (by omega) pos (terms false)
    (fun is hi => (bits _ is hi).1) (fun is hi => (bits _ is hi).2)
  have good := validity w (gs++hs) u (join w gs hs hg hh)
  refine ⟨⟨gs++hs,u⟩,u,v,good.1,good.2,?_,?_,?_,?_⟩
  · simp [Circuit.size]; omega
  · simpa [Circuit.size,Nat.add_assoc] using hv
  · simp only [Circuit.size,List.length_append]
    have bound := Nat.mul_le_mul_left (w+1) count
    rw [Nat.mul_add] at bound
    omega
  · intro z hz
    have value (b : Bool) : ((terms b).map (isTerm (encode z))).any id = (target z == b) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq,List.any_eq_true,List.mem_map,id_eq,terms]
      constructor
      · rintro ⟨_,⟨_,ht,rfl⟩,hp⟩
        obtain ⟨q,hq,rfl⟩ := ht
        have qkeep := (Finset.mem_filter.mp (Finset.mem_toList.mp hq)).2
        exact (uniform q z qkeep.1 hz ((evalSupport w _ _ (len q)).mp hp)).symm.trans qkeep.2
      · intro same
        have hzS : z ∈ S b := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz,same⟩
        refine ⟨_,⟨_,⟨z,Finset.mem_toList.mpr hzS,rfl⟩,rfl⟩,?_⟩
        exact (evalSupport w _ _ (len z)).mpr (reflW _)
    have xlen : (eval gs (encode z)).length = w+gs.length := by simp [Stock757.runLen,len]
    have same (is : List Nat) (mem : is ∈ terms false) :
        isTerm (eval gs (encode z)) is = isTerm (encode z) is := by
      unfold isTerm
      congr 1
      apply List.map_congr_left
      intro i hi
      exact Stock757.runPrefix _ gs _ _ _ (by rw [len]; exact (bits _ _ mem).1 i hi)
    change (eval (gs++hs) (encode z)).getD u false = target z ∧
      (eval (gs++hs) (encode z)).getD v false = !(target z)
    rw [appendEval,Stock757.runPrefix _ hs _ u false (xlen ▸ hu),eg _ (len z),eh _ xlen,
      List.map_congr_left same,value true,value false]
    cases target z <;> decide

theorem construct {k : Nat} (a b : V k) (s t : V k → Bool) (hs : selects a s) (ht : selects b t) :
    ∃ (C : Circuit) (u v : Nat), PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (4*k+3) C ∧
      u < 4*k+3+C.size ∧ v < 4*k+3+C.size ∧ C.size ≤ (4*k+4)*4^k+2 ∧
      ∀ z, kept a b s t hs ht z = true → ¬ wrong a b s t (look a b s t hs ht) C u v z := by
  obtain ⟨C,u,v,m,r,hu,hv,hc,ok⟩ := twoDnf (4*k+3) (by omega)
    (input a b s t (look a b s t hs ht)) (kept a b s t hs ht)
    (fun z => dot z.1 z.2) (inputLen a b s t _) (fun _ _ => lookSound a b s t hs ht)
  have card : Fintype.card (V k × V k) = 4^k := by
    rw [Fintype.card_prod,wholeCard,← Nat.mul_pow]
  refine ⟨C,u,v,m,r,hu,hv,?_,?_⟩
  · simpa only [card] using hc
  · intro z keep err
    exact err.elim (fun h => h (ok z keep).1) (fun h => h (ok z keep).2)

end Decoder2157

namespace Main2157
open Dot2157 Pairs2157 Counts2157 Wire2157 Grid2157 Decoder2157
open PEqualNP.CircuitLowerBounds
open scoped BigOperators

abbrev legal (w : Nat) (C : Circuit) (u v : Nat) : Prop :=
  PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack w C ∧
  u < w+C.size ∧ v < w+C.size

theorem solve {k : Nat} (hk : 1 ≤ k) (a b : V k) (ha : ∃ i, a i = true) (hb : ∃ i, b i = true) :
    let w := 4*k+3
    let errors := fun s t L C u v => Fintype.card {z // wrong a b s t L C u v z}
    (∀ s t, selects a s → selects b t →
      let e := totals s t a b
      (∀ L C u v, legal w C u v → e ≤ errors s t L C u v) ∧
      (∃ L C u v, legal w C u v ∧ C.size ≤ (4*k+4)*4^k+2 ∧ errors s t L C u v = e) ∧
      (dot a b = false → 16*e = 4^k)) ∧
    (dot a b = true → ∃ s t L C u v, selects a s ∧ selects b t ∧ legal w C u v ∧
      C.size ≤ (4*k+4)*4^k+2 ∧ errors s t L C u v = 0) := by
  dsimp only
  have all s t (hs : selects a s) (ht : selects b t) :
      ∃ L C u v, legal (4*k+3) C u v ∧ C.size ≤ (4*k+4)*4^k+2 ∧
      Fintype.card {z // wrong a b s t L C u v z} = Fintype.card (Bad a b s t) := by
    obtain ⟨C,u,v,mon,rb,hu,hv,size,ok⟩ := construct a b s t hs ht
    exact ⟨look a b s t hs ht,C,u,v,⟨mon,rb,hu,hv⟩,size,
      Nat.le_antisymm (upperGrid a b s t hs ht _ C u v ok) (lowerGrid a b s t hs ht _ C u v mon)⟩
  constructor
  · intro s t hs ht
    have count := cardinal hk a b s t hs ht
    refine ⟨?_,?_,orthoTotal hk a b ha hb s t hs ht⟩
    · intro L C u v legis
      exact count ▸ lowerGrid a b s t hs ht L C u v legis.1
    · obtain ⟨L,C,u,v,legis,size,eq⟩ := all s t hs ht
      exact ⟨L,C,u,v,legis,size,eq.trans count⟩
  · intro cross
    obtain ⟨hs,ht⟩ := nonOrthogonal a b cross
    obtain ⟨L,C,u,v,legis,size,eq⟩ := all _ _ hs ht
    let _ := noBad a b cross
    exact ⟨_,_,L,C,u,v,hs,ht,legis,size,eq.trans Fintype.card_of_isEmpty⟩

theorem dotBridge (d : ∀ P : Prop, Decidable P) {k : Nat} (x y : V k) :
    (letI := d
     decide (((Finset.univ.filter (fun i : Fin k => x i = true ∧ y i = true)).card % 2) = 1)) =
      dot x y := by
  rw [dotForm]
  congr 3
  congr 1
  ext i
  simp only [Finset.mem_filter]

end Main2157

namespace Main2157
open Dot2157 Pairs2157 Counts2157 Grid2157 Encode2157
open PEqualNP.CircuitLowerBounds

theorem blockBridge {k : Nat} (a : V k) (s : V k → Bool) (x : V k) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
     let base := if s x then x else fun i => Bool.xor (x i) (a i)
     List.ofFn base ++ List.ofFn (fun i : Fin k => !(base i)) ++ [!(s x)]) = block a s x := by
  cases h : s x <;> simp [h,block,rails,root,shift]; rfl

theorem totalBridge {k : Nat} (s t : V k → Bool) (a b : V k) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
     let N := 2^(k-1)
     let U := (Finset.univ.filter (fun x : V k => s x = true ∧ dot x b = true)).card
     let W := (Finset.univ.filter (fun y : V k => t y = true ∧ dot a y = true)).card
     if dot a b then U*(N-W)+(N-U)*W else U*W) = totals s t a b := by
  dsimp only
  unfold totals
  rw [Fintype.card_subtype,Fintype.card_subtype]
  have hu : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
       Finset.univ.filter (fun x : V k => s x = true ∧ dot x b = true)) =
       (Finset.univ.filter (fun x : V k => s x = true ∧ dot x b = true)) := by
    ext z
    simp only [Finset.mem_filter,Finset.mem_univ]
  have hw : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
       Finset.univ.filter (fun y : V k => t y = true ∧ dot a y = true)) =
       (Finset.univ.filter (fun y : V k => t y = true ∧ dot a y = true)) := by
    ext z
    simp only [Finset.mem_filter,Finset.mem_univ]
  rw [hu,hw]
  cases h : dot a b <;> simp

theorem errorBridge {k : Nat} (a b : V k) (s t : V k → Bool) (L : V k → V k → Bool)
    (C : Circuit) (u v : Nat) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
     Finset.univ.sum (fun x : V k => (Finset.univ.filter (fun y : V k =>
        let ws := C.wires (block a s x ++ block b t y ++ [L x y])
        ws.getD u false ≠ dot x y ∨ ws.getD v false ≠ !(dot x y))).card)) =
      Fintype.card {z // wrong a b s t L C u v z} := by
  rw [errorSum]
  dsimp only
  refine Finset.sum_congr ?_ ?_
  · ext x
    simp only [Finset.mem_univ]
  · intro x _
    congr 1
    ext y
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rfl

end Main2157

namespace Export2157
open Dot2157 Pairs2157 Counts2157 Grid2157 Encode2157 Main2157

def specification (k : Nat) (dot : V k → V k → Bool)
    (block : V k → (V k → Bool) → V k → List Bool) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let V := Fin k → Bool
  let shift := fun a x : V => fun i : Fin k => Bool.xor (x i) (a i)
  let selects := fun (a : V) (low : V → Bool) => ∀ x, low (shift a x) = !(low x)
  ∀ a b : V, (∃ i, a i = true) → (∃ i, b i = true) →
  let N := 2^(k-1)
  let w := 4*k+3
  let legal := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (u v : Nat) =>
    PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack w C ∧
    u < w+C.size ∧ v < w+C.size
  let errors := fun (sr sc : V → Bool) (L : V → V → Bool)
      (C : PEqualNP.CircuitLowerBounds.Circuit) (u v : Nat) =>
    Finset.univ.sum (fun x : V => (Finset.univ.filter (fun y : V =>
      let ws := C.wires (block a sr x ++ block b sc y ++ [L x y])
      ws.getD u false ≠ dot x y ∨ ws.getD v false ≠ !(dot x y))).card)
  (∀ sr sc, selects a sr → selects b sc →
    let U := (Finset.univ.filter (fun x : V => sr x = true ∧ dot x b = true)).card
    let W := (Finset.univ.filter (fun y : V => sc y = true ∧ dot a y = true)).card
    let e := if dot a b then U*(N-W)+(N-U)*W else U*W
    (∀ L C u v, legal C u v → e ≤ errors sr sc L C u v) ∧
    (∃ L C u v, legal C u v ∧ C.size ≤ (4*k+4)*4^k+2 ∧ errors sr sc L C u v = e) ∧
    (dot a b = false → 16*e = 4^k)) ∧
  (dot a b = true → ∃ sr sc L C u v, selects a sr ∧ selects b sc ∧ legal C u v ∧
    C.size ≤ (4*k+4)*4^k+2 ∧ errors sr sc L C u v = 0)

theorem solved (k : Nat) (hk : 1 ≤ k) :
    specification k Dot2157.dot Encode2157.block := by
  unfold specification
  dsimp only
  intro a b ha hb
  simp only [totalBridge,errorBridge]
  exact solve hk a b ha hb

end Export2157

end PEqualNP.Outside.L_lib_2157_aux

open PEqualNP.Outside.L_lib_2157_aux

open Dot2157 Pairs2157 Counts2157 Grid2157 Encode2157 Main2157 Export2157
theorem PEqualNP.Outside.L_lib_2157 : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ k : Nat, 1 ≤ k →
    let V := Fin k → Bool
    let dot := fun x y : V => decide (((Finset.univ.filter (fun i : Fin k =>
      x i = true ∧ y i = true)).card % 2) = 1)
    let shift := fun a x : V => fun i : Fin k => Bool.xor (x i) (a i)
    let selects := fun (a : V) (low : V → Bool) => ∀ x, low (shift a x) = !(low x)
    let block := fun (a : V) (low : V → Bool) (x : V) =>
      let base := if low x then x else shift a x
      List.ofFn base ++ List.ofFn (fun i : Fin k => !(base i)) ++ [!(low x)]
    ∀ a b : V, (∃ i, a i = true) → (∃ i, b i = true) →
    let N := 2^(k-1)
    let w := 4*k+3
    let legal := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (u v : Nat) =>
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack w C ∧
      u < w+C.size ∧ v < w+C.size
    let errors := fun (sr sc : V → Bool) (L : V → V → Bool)
        (C : PEqualNP.CircuitLowerBounds.Circuit) (u v : Nat) =>
      Finset.univ.sum (fun x : V => (Finset.univ.filter (fun y : V =>
        let ws := C.wires (block a sr x ++ block b sc y ++ [L x y])
        ws.getD u false ≠ dot x y ∨ ws.getD v false ≠ !(dot x y))).card)
    (∀ sr sc, selects a sr → selects b sc →
      let U := (Finset.univ.filter (fun x : V => sr x = true ∧ dot x b = true)).card
      let W := (Finset.univ.filter (fun y : V => sc y = true ∧ dot a y = true)).card
      let e := if dot a b then U*(N-W)+(N-U)*W else U*W
      (∀ L C u v, legal C u v → e ≤ errors sr sc L C u v) ∧
      (∃ L C u v, legal C u v ∧ C.size ≤ (4*k+4)*4^k+2 ∧ errors sr sc L C u v = e) ∧
      (dot a b = false → 16*e = 4^k)) ∧
    (dot a b = true → ∃ sr sc L C u v, selects a sr ∧ selects b sc ∧ legal C u v ∧
      C.size ≤ (4*k+4)*4^k+2 ∧ errors sr sc L C u v = 0)
  ) := by
  dsimp only
  intro k hk
  let d : V k → V k → Bool := fun x y =>
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    decide (((Finset.univ.filter (fun i : Fin k => x i = true ∧ y i = true)).card % 2) = 1)
  let e : V k → (V k → Bool) → V k → List Bool := fun a low x =>
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let base := if low x then x else fun i => Bool.xor (x i) (a i)
    List.ofFn base ++ List.ofFn (fun i : Fin k => !(base i)) ++ [!(low x)]
  change specification k d e
  have hd : d = Dot2157.dot := by
    funext x y
    exact dotBridge Classical.propDecidable x y
  have he : e = Encode2157.block := by
    funext a low x
    exact blockBridge a low x
  rw [hd,he]
  exact solved k hk
