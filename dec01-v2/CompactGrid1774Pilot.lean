import Mathlib
import Std.Tactic.BVDecide

namespace Choice805.Orbit
abbrev V := Fin 12
abbrev S := Finset V
abbrev Pick := Fin 4 → Fin 3
def word (s : Pick) : S := Finset.univ.image (fun b => finProdFinEquiv (b,s b))
def legal (s : Pick) : Prop := (∑ b, (s b : ℕ)) % 3 = 0
def zeroWord : S := {0,3,6,9}
def move (e : V ≃ V) (x : S) : S := x.image e
def mask (s : S) : Nat := ∑ i ∈ s, 2^i.val
def legalWords : Finset S := {
  ({0,3,6,9} : S),
  ({0,3,7,11} : S),
  ({0,3,8,10} : S),
  ({0,4,6,11} : S),
  ({0,4,7,10} : S),
  ({0,4,8,9} : S),
  ({0,5,6,10} : S),
  ({0,5,7,9} : S),
  ({0,5,8,11} : S),
  ({1,3,6,11} : S),
  ({1,3,7,10} : S),
  ({1,3,8,9} : S),
  ({1,4,6,10} : S),
  ({1,4,7,9} : S),
  ({1,4,8,11} : S),
  ({1,5,6,9} : S),
  ({1,5,7,11} : S),
  ({1,5,8,10} : S),
  ({2,3,6,10} : S),
  ({2,3,7,9} : S),
  ({2,3,8,11} : S),
  ({2,4,6,9} : S),
  ({2,4,7,11} : S),
  ({2,4,8,10} : S),
  ({2,5,6,11} : S),
  ({2,5,7,10} : S),
  ({2,5,8,9} : S)}
def representatives : Finset S := {
  ({0,1,2,3,4,5,6,7} : S),
  ({0,1,2,3,4,5,7,8} : S),
  ({0,1,2,3,4,5,6,9} : S),
  ({0,1,2,3,4,5,7,9} : S),
  ({0,1,2,3,4,6,7,9} : S),
  ({0,1,2,3,5,6,7,9} : S),
  ({0,1,2,4,5,6,7,9} : S),
  ({0,1,2,4,5,7,8,9} : S),
  ({0,1,2,3,4,5,7,10} : S),
  ({0,1,2,3,4,6,7,10} : S),
  ({0,1,2,3,5,6,7,10} : S),
  ({0,1,2,4,5,6,7,10} : S),
  ({0,1,2,3,4,5,8,10} : S),
  ({0,1,2,3,5,6,8,10} : S),
  ({0,1,2,4,5,6,8,10} : S),
  ({0,1,2,4,5,7,8,10} : S),
  ({0,1,3,4,6,7,9,10} : S),
  ({0,2,3,4,6,7,9,10} : S),
  ({1,2,3,4,6,7,9,10} : S),
  ({0,2,3,5,6,7,9,10} : S),
  ({1,2,3,5,6,7,9,10} : S),
  ({1,2,4,5,6,7,9,10} : S),
  ({1,2,4,5,6,8,9,10} : S),
  ({1,2,4,5,7,8,9,10} : S),
  ({1,2,4,5,7,8,10,11} : S)}
theorem move_card (f : V ≃ V) (x : S) : (move f x).card = x.card :=
  Finset.card_image_of_injective _ f.injective


end Choice805.Orbit

namespace PEqualNP.MetaComplexity

/-- A de Morgan formula on `n` inputs: a literal `lit i b` (the input `i` when `b` is true, its
negation when `b` is false), or the AND or the OR of two formulas. -/
inductive DMFormula (n : ℕ) : Type
  | lit : Fin n → Bool → DMFormula n
  | and : DMFormula n → DMFormula n → DMFormula n
  | or : DMFormula n → DMFormula n → DMFormula n

/-- The value of a formula at the input `x`. -/
def DMFormula.eval {n : ℕ} : DMFormula n → (Fin n → Bool) → Bool
  | DMFormula.lit i b, x => if b then x i else !x i
  | DMFormula.and φ ψ, x => φ.eval x && ψ.eval x
  | DMFormula.or φ ψ, x => φ.eval x || ψ.eval x

/-- The number of leaves of a formula, every occurrence of a literal counted. -/
def DMFormula.leaves {n : ℕ} : DMFormula n → ℕ
  | DMFormula.lit _ _ => 1
  | DMFormula.and φ ψ => φ.leaves + ψ.leaves
  | DMFormula.or φ ψ => φ.leaves + ψ.leaves

end PEqualNP.MetaComplexity
namespace PEqualNP.ReadOnceFormula

/-- The operation of an inner node: AND or OR. -/
inductive Op where
  | and
  | or
  deriving DecidableEq, Repr

/-- A monotone formula on `n` variables: a leaf reads variable `i`; a node applies AND or OR to
two subformulas. No constants. -/
inductive Formula (n : ℕ) where
  | leaf (i : Fin n)
  | node (o : Op) (l r : Formula n)
  deriving DecidableEq, Repr

namespace Formula

variable {n : ℕ}

/-- The value of `φ` at the point `y`. -/
def eval : Formula n → (Fin n → Bool) → Bool
  | leaf i, y => y i
  | node Op.and l r, y => l.eval y && r.eval y
  | node Op.or l r, y => l.eval y || r.eval y

/-- The variables of the leaves of `φ`, left to right, with repetitions. -/
def leaves : Formula n → List (Fin n)
  | leaf i => [i]
  | node _ l r => l.leaves ++ r.leaves

end Formula
end PEqualNP.ReadOnceFormula

namespace Choice805.Orbit
open PEqualNP.MetaComplexity PEqualNP.ReadOnceFormula
abbrev D := DMFormula 12
abbrev M := Formula 12
def input (x : S) (i : V) := decide (i ∈ x)
def band (x : S) := 4 ≤ x.card ∧ x.card ≤ 6
def good (x : S) := ∃ w ∈ legalWords, w ⊆ x

theorem moved_mem (f : V ≃ V) (x : S) (i : V) :
    f i ∈ move f x ↔ i ∈ x := by
  constructor
  · intro h
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp h
    exact f.injective eq ▸ hj
  · exact fun h => Finset.mem_image.mpr ⟨i,h,rfl⟩

theorem undo (f : V ≃ V) (x : S) : move f.symm (move f x) = x := by
  simp [move, Finset.image_image, Function.comp_def]

theorem move_surj (f : V ≃ V) (y : S) : ∃ x, move f x = y :=
  ⟨move f.symm y, undo f.symm y⟩

theorem moved_band (f : V ≃ V) (x : S) : band (move f x) ↔ band x := by
  simp [band, move_card]

theorem moved_compl (f : V ≃ V) (x : S) :
    move f (Finset.univ \ x) = Finset.univ \ move f x := by
  ext j
  obtain ⟨i,rfl⟩ := f.surjective j
  simp only [moved_mem, Finset.mem_sdiff, Finset.mem_univ, true_and]

theorem moved_erase (f : V ≃ V) (x : S) (i : V) :
    move f (x.erase i) = (move f x).erase (f i) := by
  ext j
  obtain ⟨k,rfl⟩ := f.surjective j
  simp [moved_mem, Finset.mem_erase]

def Hom (f : V ≃ V) := ∀ w ∈ legalWords, move f w ∈ legalWords

theorem move_good (f : V ≃ V) (h : Hom f) {x : S} (hx : good x) : good (move f x) := by
  obtain ⟨w,hw,sub⟩ := hx
  exact ⟨move f w,h w hw,Finset.image_subset_image sub⟩

def dmMap (f : V ≃ V) : D → D
  | .lit i s => .lit (f i) s
  | .and a b => .and (dmMap f a) (dmMap f b)
  | .or a b => .or (dmMap f a) (dmMap f b)

def mMap (f : V ≃ V) : M → M
  | .leaf i => .leaf (f i)
  | .node op a b => .node op (mMap f a) (mMap f b)

theorem dm_size (f : V ≃ V) (t : D) : (dmMap f t).leaves = t.leaves := by
  induction t <;> simp_all [dmMap, DMFormula.leaves]

theorem m_size (f : V ≃ V) (t : M) : (mMap f t).leaves.length = t.leaves.length := by
  induction t <;> simp_all [mMap, Formula.leaves]

theorem dm_undo (f : V ≃ V) (t : D) : dmMap f.symm (dmMap f t) = t := by
  induction t <;> simp_all [dmMap]

theorem dm_eval (f : V ≃ V) (t : D) (x : S) :
    (dmMap f t).eval (input (move f x)) = t.eval (input x) := by
  induction t <;> simp_all [dmMap, DMFormula.eval, input, moved_mem]

theorem m_eval (f : V ≃ V) (t : M) (x : S) :
    (mMap f t).eval (input (move f x)) = t.eval (input x) := by
  induction t with
  | leaf i => simp [mMap, Formula.eval, input, moved_mem]
  | node op a b ha hb => cases op <;> simp [mMap, Formula.eval, ha, hb]

def pool (s : Bool) : D → S
  | .lit i b => if b=s then {i} else ∅
  | .and a b | .or a b => pool s a ∪ pool s b

theorem pool_map (f : V ≃ V) (s : Bool) (t : D) :
    pool s (dmMap f t) = move f (pool s t) := by
  induction t with
  | lit i b => by_cases h : b=s <;> simp [pool, dmMap, move, h]
  | and a b ha hb => simp [pool, dmMap, ha, hb, move, Finset.image_union]
  | or a b ha hb => simp [pool, dmMap, ha, hb, move, Finset.image_union]

def splitEval : D → S → S → Bool
  | .lit i true, p, _ => decide (i ∈ p)
  | .lit i false, _, n => decide (i ∈ n)
  | .and a b, p, n => splitEval a p n && splitEval b p n
  | .or a b, p, n => splitEval a p n || splitEval b p n

theorem split_map (f : V ≃ V) (t : D) (p n : S) :
    splitEval (dmMap f t) (move f p) (move f n) = splitEval t p n := by
  induction t with
  | lit i b => cases b <;> simp [dmMap, splitEval, moved_mem]
  | and a b ha hb => simp [dmMap, splitEval, ha, hb]
  | or a b ha hb => simp [dmMap, splitEval, ha, hb]

def Sound (t : D) := ∀ x, band x → t.eval (input x) = true → good x
def HasFive (t : D) := ∃ x : S, x.card = 5 ∧ t.eval (input x) = true
def Covers (t : D) (r : M) := ∀ x, band x →
  (t.eval (input x) = true → r.eval (input x) = true) ∧
  (r.eval (input x) = true → good x)

def ExceptionalAt (t : D) (e : S) :=
  ∃ i ∈ e, splitEval t (e.erase i) (Finset.univ \ e) = true

structure Branch (e u : S) (t : D) : Prop where
  size : t.leaves = 16
  positives : pool true t = u
  negatives : pool false t = Finset.univ \ e
  sound : Sound t
  five : HasFive t
  exceptional : ExceptionalAt t e

def LocalCase (e u : S) (k : ℕ) := ∀ t : D, Branch e u t →
  ∃ r : M, Covers t r ∧ r.leaves.length ≤ k

theorem branch_map (f : V ≃ V) (h : Hom f) {e u : S} {t : D} (ht : Branch e u t) :
    Branch (move f e) (move f u) (dmMap f t) := by
  constructor
  · exact (dm_size f t).trans ht.size
  · rw [pool_map, ht.positives]
  · rw [pool_map, ht.negatives, moved_compl]
  · intro y hy why
    obtain ⟨x,rfl⟩ := move_surj f y
    have ok := ht.sound x ((moved_band f x).mp hy) (by simpa only [dm_eval] using why)
    exact move_good f h ok
  · obtain ⟨x,cx,ok⟩ := ht.five
    exact ⟨move f x,(move_card f x).trans cx,(dm_eval f t x).trans ok⟩
  · obtain ⟨i, hi, hit⟩ := ht.exceptional
    refine ⟨f i,(moved_mem f e i).mpr hi,?_⟩
    rw [← moved_erase, ← moved_compl, split_map]
    exact hit

theorem cover_map (f : V ≃ V) (h : Hom f) {t : D} {r : M} (hc : Covers t r) :
    Covers (dmMap f t) (mMap f r) := by
  intro y hy
  obtain ⟨x,rfl⟩ := move_surj f y
  obtain ⟨yes,no⟩ := hc x ((moved_band f x).mp hy)
  rw [dm_eval, m_eval]
  exact ⟨yes,fun hr => move_good f h (no hr)⟩

theorem transfer (f : V ≃ V) (hf : Hom f) (hb : Hom f.symm)
    (e u : S) (k : ℕ) (h : LocalCase (move f e) (move f u) k) :
    LocalCase e u k := by
  intro t ht
  obtain ⟨r,hc,sz⟩ := h (dmMap f t) (branch_map f hf ht)
  refine ⟨mMap f.symm r,?_,(m_size f.symm r).le.trans sz⟩
  simpa only [dm_undo] using cover_map f.symm hb hc

end Choice805.Orbit
namespace Choice805.Orbit
open PEqualNP.MetaComplexity

def slots : D → List (V × Bool)
  | .lit i b => [(i,b)]
  | .and a b | .or a b => slots a ++ slots b

end Choice805.Orbit
namespace Choice805.Orbit
open PEqualNP.MetaComplexity
abbrev Atom := V × Bool

/-- At AND consult the false input; at OR consult the true input. -/
def pickAtom (p n : S) : D → Atom
  | .lit i b => (i,b)
  | .and a b => if a.eval (input n) then pickAtom p n b else pickAtom p n a
  | .or a b => if a.eval (input p) then pickAtom p n a else pickAtom p n b

private theorem pick_mem (t : D) (p n : S) : pickAtom p n t ∈ slots t := by
  induction t with
  | lit => simp [pickAtom,slots]
  | and a b ha hb => cases h : a.eval (input n) <;> simp [pickAtom,slots,h,ha,hb]
  | or a b ha hb => cases h : a.eval (input p) <;> simp [pickAtom,slots,h,ha,hb]

def value (x : S) (z : Atom) : Bool := if z.2 then input x z.1 else !(input x z.1)

theorem picked_diff (t : D) (p n : S) (yes : t.eval (input p)=true)
    (no : t.eval (input n)=false) : value p (pickAtom p n t)=true ∧ value n (pickAtom p n t)=false := by
  induction t with
  | lit i b => exact ⟨yes,no⟩
  | and a b ha hb =>
    have hp := Bool.and_eq_true_iff.mp yes
    cases hn : a.eval (input n)
    · simpa only [pickAtom,hn,Bool.false_eq_true,if_false] using ha hp.1 hn
    · have bn : b.eval (input n)=false := by simpa [DMFormula.eval,hn] using no
      simpa only [pickAtom,hn,if_true] using hb hp.2 bn
  | or a b ha hb =>
    have hn : a.eval (input n)=false ∧ b.eval (input n)=false := by
      cases e : a.eval (input n) <;> cases f : b.eval (input n) <;> simp_all [DMFormula.eval]
    cases hp : a.eval (input p)
    · have bp : b.eval (input p)=true := by simpa [DMFormula.eval,hp] using yes
      simpa [pickAtom,hp] using hb bp hn.2
    · simpa [pickAtom,hp] using ha hp hn.1

theorem pick_rectangle (t : D) (nd : (slots t).Nodup) (p n q m : S)
    (same : pickAtom p n t=pickAtom q m t) : pickAtom p m t=pickAtom p n t := by
  induction t with
  | lit => rfl
  | and a b ha hb =>
    obtain ⟨na,nb,dis⟩ := List.nodup_append.mp nd
    cases hn : a.eval (input n) <;> cases hm : a.eval (input m) <;> simp [pickAtom,hn,hm] at same ⊢
    · exact ha na same
    · exact False.elim (dis _ (pick_mem a p n) _ (pick_mem b q m) same)
    · exact False.elim (dis _ (pick_mem a q m) _ (pick_mem b p n) same.symm)
    · exact hb nb same
  | or a b ha hb =>
    obtain ⟨na,nb,dis⟩ := List.nodup_append.mp nd
    cases hp : a.eval (input p) <;> cases hq : a.eval (input q) <;> simp [pickAtom,hp,hq] at same ⊢
    · exact hb nb same
    · exact False.elim (dis _ (pick_mem a q m) _ (pick_mem b p n) same.symm)
    · exact False.elim (dis _ (pick_mem a p n) _ (pick_mem b q m) same)
    · exact ha na same
end Choice805.Orbit

namespace Choice805.Orbit
def board (m : Nat) : S := Finset.univ.filter (fun i => m.testBit i.val=true)
def atoms : List Atom := [(1,true), (1,false), (2,true), (2,false), (3,true), (4,false), (5,true), (5,false), (6,true), (7,true), (7,false), (8,false), (9,true), (10,true), (10,false), (11,false)]
def code (a : Atom) : BitVec 4 := BitVec.ofNat 4 (atoms.idxOf a)
set_option maxRecDepth 10000 in
private theorem injective_on : ∀ a ∈ atoms, ∀ b ∈ atoms, code a = code b → a = b := by decide +kernel

def Inside (t : D) := ∀ z ∈ slots t, z ∈ atoms
def Hit (t : D) (P : List S) := ∀ p ∈ P, t.eval (input p)=true
def Miss (t : D) (N : List S) := ∀ n ∈ N, t.eval (input n)=false
def Forced (P N : List S) := ∀ t : D, (slots t).Nodup → Inside t → Hit t P → Miss t N → False
private def cell (t : D) (p n : S) := code (pickAtom p n t)
private theorem makes (t : D) (allow : Inside t) (p n : S) (hp : t.eval (input p)=true)
    (hn : t.eval (input n)=false) (pred : BitVec 4 → Prop)
    (close : ∀ z ∈ atoms, value p z=true → value n z=false → pred (code z)) :
    pred (cell t p n) := by
  obtain ⟨a,b⟩ := picked_diff t p n hp hn
  exact close _ (allow _ (pick_mem t p n)) a b

private theorem linked (t : D) (nd : (slots t).Nodup) (allow : Inside t) (p n q m : S)
    (eqn : cell t p n=cell t q m) : cell t p m=cell t p n ∧ cell t q n=cell t p n := by
  have h := injective_on _ (allow _ (pick_mem t p n)) _ (allow _ (pick_mem t q m)) eqn
  exact ⟨congrArg code (pick_rectangle t nd p n q m h),
         congrArg code ((pick_rectangle t nd q m p n h.symm).trans h.symm)⟩

private def flag (mask : BitVec 16) (x : BitVec 4) : Bool :=
  ((mask >>> (x.zeroExtend 16)) &&& 1) == 1

private theorem gridClosed {a b : Nat} (p : Fin a → Nat) (n : Fin b → Nat)
    (masks : Fin a → Fin b → BitVec 16)
    (cells : ∀ i j, ∀ z ∈ atoms, value (board (p i)) z=true →
      value (board (n j)) z=false → flag (masks i j) (code z)=true)
    (contra : ∀ f : Fin a → Fin b → BitVec 4, (∀ i j, flag (masks i j) (f i j)=true) →
      (∀ i j k h, f i j=f k h → f i h=f i j ∧ f k j=f i j) → False) :
    Forced ((List.ofFn p).map board) ((List.ofFn n).map board) := by
  intro t nd allow hit miss
  apply contra (fun i j => cell t (board (p i)) (board (n j)))
  · intro i j
    apply makes t allow _ _ (hit _ ?_) (miss _ ?_) (flag (masks i j)) (cells i j)
    · exact List.mem_map.mpr ⟨p i,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩
    · exact List.mem_map.mpr ⟨n j,List.mem_ofFn.mpr ⟨j,rfl⟩,rfl⟩
  · intro i j k h
    exact linked t nd allow _ _ _ _
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def p0 : Fin 4 → Nat := ![585,686,1166,1702]
private def n0 : Fin 3 → Nat := ![207,678,1734]
private def bits0 : Fin 4 → Fin 3 → BitVec 16 := ![![5130,1434,17434],![4160,16,16464],![8192,8336,16],![12352,8192,64]]
theorem force0 : Forced ((List.ofFn p0).map board) ((List.ofFn n0).map board) := by
  apply gridClosed p0 n0 bits0 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5130 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1434 (f 0 1)=true := hit 0 1
  have h0_2 : flag 17434 (f 0 2)=true := hit 0 2
  have h1_0 : flag 4160 (f 1 0)=true := hit 1 0
  have h1_1 : flag 16 (f 1 1)=true := hit 1 1
  have h1_2 : flag 16464 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8336 (f 2 1)=true := hit 2 1
  have h2_2 : flag 16 (f 2 2)=true := hit 2 2
  have h3_0 : flag 12352 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8192 (f 3 1)=true := hit 3 1
  have h3_2 : flag 64 (f 3 2)=true := hit 3 2
  have r0_1_1_2 := rect 0 1 1 2
  have r0_2_1_1 := rect 0 2 1 1
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_0_3_2 := rect 1 0 3 2
  have r1_2_3_0 := rect 1 2 3 0
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p79 : Fin 5 → Nat := ![585,716,1228,1738,1762]
private def n79 : Fin 10 → Nat := ![205,581,609,620,714,1098,1222,1224,1250,1732]
private def bits79 : Fin 5 → Fin 10 → BitVec 16 := ![![5128,24,144,136,1026,20482,21530,21504,21650,17432],![4096,528,660,640,6,20998,20498,20484,20630,16400],![8192,8720,8852,8832,8198,518,18,4,150,16],![12297,8729,8849,8841,8192,4608,4120,4097,4240,25],![12361,8777,8705,8713,8256,4672,4168,4161,4096,73]]
theorem force79 : Forced ((List.ofFn p79).map board) ((List.ofFn n79).map board) := by
  apply gridClosed p79 n79 bits79 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5128 (f 0 0)=true := hit 0 0
  have h0_1 : flag 24 (f 0 1)=true := hit 0 1
  have h0_2 : flag 144 (f 0 2)=true := hit 0 2
  have h0_3 : flag 136 (f 0 3)=true := hit 0 3
  have h0_4 : flag 1026 (f 0 4)=true := hit 0 4
  have h0_5 : flag 20482 (f 0 5)=true := hit 0 5
  have h0_6 : flag 21530 (f 0 6)=true := hit 0 6
  have h0_7 : flag 21504 (f 0 7)=true := hit 0 7
  have h0_8 : flag 21650 (f 0 8)=true := hit 0 8
  have h0_9 : flag 17432 (f 0 9)=true := hit 0 9
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 528 (f 1 1)=true := hit 1 1
  have h1_2 : flag 660 (f 1 2)=true := hit 1 2
  have h1_3 : flag 640 (f 1 3)=true := hit 1 3
  have h1_4 : flag 6 (f 1 4)=true := hit 1 4
  have h1_5 : flag 20998 (f 1 5)=true := hit 1 5
  have h1_6 : flag 20498 (f 1 6)=true := hit 1 6
  have h1_7 : flag 20484 (f 1 7)=true := hit 1 7
  have h1_8 : flag 20630 (f 1 8)=true := hit 1 8
  have h1_9 : flag 16400 (f 1 9)=true := hit 1 9
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8720 (f 2 1)=true := hit 2 1
  have h2_2 : flag 8852 (f 2 2)=true := hit 2 2
  have h2_3 : flag 8832 (f 2 3)=true := hit 2 3
  have h2_4 : flag 8198 (f 2 4)=true := hit 2 4
  have h2_5 : flag 518 (f 2 5)=true := hit 2 5
  have h2_6 : flag 18 (f 2 6)=true := hit 2 6
  have h2_7 : flag 4 (f 2 7)=true := hit 2 7
  have h2_8 : flag 150 (f 2 8)=true := hit 2 8
  have h2_9 : flag 16 (f 2 9)=true := hit 2 9
  have h3_0 : flag 12297 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8729 (f 3 1)=true := hit 3 1
  have h3_2 : flag 8849 (f 3 2)=true := hit 3 2
  have h3_3 : flag 8841 (f 3 3)=true := hit 3 3
  have h3_4 : flag 8192 (f 3 4)=true := hit 3 4
  have h3_5 : flag 4608 (f 3 5)=true := hit 3 5
  have h3_6 : flag 4120 (f 3 6)=true := hit 3 6
  have h3_7 : flag 4097 (f 3 7)=true := hit 3 7
  have h3_8 : flag 4240 (f 3 8)=true := hit 3 8
  have h3_9 : flag 25 (f 3 9)=true := hit 3 9
  have h4_0 : flag 12361 (f 4 0)=true := hit 4 0
  have h4_1 : flag 8777 (f 4 1)=true := hit 4 1
  have h4_2 : flag 8705 (f 4 2)=true := hit 4 2
  have h4_3 : flag 8713 (f 4 3)=true := hit 4 3
  have h4_4 : flag 8256 (f 4 4)=true := hit 4 4
  have h4_5 : flag 4672 (f 4 5)=true := hit 4 5
  have h4_6 : flag 4168 (f 4 6)=true := hit 4 6
  have h4_7 : flag 4161 (f 4 7)=true := hit 4 7
  have h4_8 : flag 4096 (f 4 8)=true := hit 4 8
  have h4_9 : flag 73 (f 4 9)=true := hit 4 9
  have r0_0_1_5 := rect 0 0 1 5
  have r0_5_1_0 := rect 0 5 1 0
  have r0_0_1_6 := rect 0 0 1 6
  have r0_6_1_0 := rect 0 6 1 0
  have r0_0_1_7 := rect 0 0 1 7
  have r0_7_1_0 := rect 0 7 1 0
  have r0_0_1_8 := rect 0 0 1 8
  have r0_8_1_0 := rect 0 8 1 0
  have r0_1_1_2 := rect 0 1 1 2
  have r0_2_1_1 := rect 0 2 1 1
  have r0_1_1_6 := rect 0 1 1 6
  have r0_6_1_1 := rect 0 6 1 1
  have r0_1_1_8 := rect 0 1 1 8
  have r0_8_1_1 := rect 0 8 1 1
  have r0_1_1_9 := rect 0 1 1 9
  have r0_9_1_1 := rect 0 9 1 1
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_2_1_6 := rect 0 2 1 6
  have r0_6_1_2 := rect 0 6 1 2
  have r0_2_1_8 := rect 0 2 1 8
  have r0_8_1_2 := rect 0 8 1 2
  have r0_2_1_9 := rect 0 2 1 9
  have r0_9_1_2 := rect 0 9 1 2
  have r0_3_1_8 := rect 0 3 1 8
  have r0_8_1_3 := rect 0 8 1 3
  have r0_4_1_5 := rect 0 4 1 5
  have r0_5_1_4 := rect 0 5 1 4
  have r0_4_1_6 := rect 0 4 1 6
  have r0_6_1_4 := rect 0 6 1 4
  have r0_4_1_8 := rect 0 4 1 8
  have r0_8_1_4 := rect 0 8 1 4
  have r0_5_1_6 := rect 0 5 1 6
  have r0_6_1_5 := rect 0 6 1 5
  have r0_5_1_7 := rect 0 5 1 7
  have r0_7_1_5 := rect 0 7 1 5
  have r0_5_1_8 := rect 0 5 1 8
  have r0_8_1_5 := rect 0 8 1 5
  have r0_5_1_9 := rect 0 5 1 9
  have r0_9_1_5 := rect 0 9 1 5
  have r0_6_1_7 := rect 0 6 1 7
  have r0_7_1_6 := rect 0 7 1 6
  have r0_6_1_8 := rect 0 6 1 8
  have r0_8_1_6 := rect 0 8 1 6
  have r0_6_1_9 := rect 0 6 1 9
  have r0_9_1_6 := rect 0 9 1 6
  have r0_7_1_8 := rect 0 7 1 8
  have r0_8_1_7 := rect 0 8 1 7
  have r0_7_1_9 := rect 0 7 1 9
  have r0_9_1_7 := rect 0 9 1 7
  have r0_8_1_9 := rect 0 8 1 9
  have r0_9_1_8 := rect 0 9 1 8
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r0_1_2_6 := rect 0 1 2 6
  have r0_6_2_1 := rect 0 6 2 1
  have r0_1_2_8 := rect 0 1 2 8
  have r0_8_2_1 := rect 0 8 2 1
  have r0_1_2_9 := rect 0 1 2 9
  have r0_9_2_1 := rect 0 9 2 1
  have r0_2_2_3 := rect 0 2 2 3
  have r0_3_2_2 := rect 0 3 2 2
  have r0_2_2_6 := rect 0 2 2 6
  have r0_6_2_2 := rect 0 6 2 2
  have r0_2_2_8 := rect 0 2 2 8
  have r0_8_2_2 := rect 0 8 2 2
  have r0_2_2_9 := rect 0 2 2 9
  have r0_9_2_2 := rect 0 9 2 2
  have r0_3_2_8 := rect 0 3 2 8
  have r0_8_2_3 := rect 0 8 2 3
  have r0_4_2_5 := rect 0 4 2 5
  have r0_5_2_4 := rect 0 5 2 4
  have r0_4_2_6 := rect 0 4 2 6
  have r0_6_2_4 := rect 0 6 2 4
  have r0_4_2_8 := rect 0 4 2 8
  have r0_8_2_4 := rect 0 8 2 4
  have r0_5_2_6 := rect 0 5 2 6
  have r0_6_2_5 := rect 0 6 2 5
  have r0_5_2_8 := rect 0 5 2 8
  have r0_8_2_5 := rect 0 8 2 5
  have r0_6_2_8 := rect 0 6 2 8
  have r0_8_2_6 := rect 0 8 2 6
  have r0_6_2_9 := rect 0 6 2 9
  have r0_9_2_6 := rect 0 9 2 6
  have r0_8_2_9 := rect 0 8 2 9
  have r0_9_2_8 := rect 0 9 2 8
  have r0_0_3_1 := rect 0 0 3 1
  have r0_1_3_0 := rect 0 1 3 0
  have r0_0_3_3 := rect 0 0 3 3
  have r0_3_3_0 := rect 0 3 3 0
  have r0_0_3_5 := rect 0 0 3 5
  have r0_5_3_0 := rect 0 5 3 0
  have r0_0_3_6 := rect 0 0 3 6
  have r0_6_3_0 := rect 0 6 3 0
  have r0_0_3_7 := rect 0 0 3 7
  have r0_7_3_0 := rect 0 7 3 0
  have r0_0_3_8 := rect 0 0 3 8
  have r0_8_3_0 := rect 0 8 3 0
  have r0_0_3_9 := rect 0 0 3 9
  have r0_9_3_0 := rect 0 9 3 0
  have r0_1_3_2 := rect 0 1 3 2
  have r0_2_3_1 := rect 0 2 3 1
  have r0_1_3_3 := rect 0 1 3 3
  have r0_3_3_1 := rect 0 3 3 1
  have r0_1_3_6 := rect 0 1 3 6
  have r0_6_3_1 := rect 0 6 3 1
  have r0_1_3_8 := rect 0 1 3 8
  have r0_8_3_1 := rect 0 8 3 1
  have r0_1_3_9 := rect 0 1 3 9
  have r0_9_3_1 := rect 0 9 3 1
  have r0_2_3_3 := rect 0 2 3 3
  have r0_3_3_2 := rect 0 3 3 2
  have r0_2_3_6 := rect 0 2 3 6
  have r0_6_3_2 := rect 0 6 3 2
  have r0_2_3_8 := rect 0 2 3 8
  have r0_8_3_2 := rect 0 8 3 2
  have r0_2_3_9 := rect 0 2 3 9
  have r0_9_3_2 := rect 0 9 3 2
  have r0_3_3_6 := rect 0 3 3 6
  have r0_6_3_3 := rect 0 6 3 3
  have r0_3_3_8 := rect 0 3 3 8
  have r0_8_3_3 := rect 0 8 3 3
  have r0_3_3_9 := rect 0 3 3 9
  have r0_9_3_3 := rect 0 9 3 3
  have r0_5_3_6 := rect 0 5 3 6
  have r0_6_3_5 := rect 0 6 3 5
  have r0_5_3_7 := rect 0 5 3 7
  have r0_7_3_5 := rect 0 7 3 5
  have r0_5_3_8 := rect 0 5 3 8
  have r0_8_3_5 := rect 0 8 3 5
  have r0_6_3_7 := rect 0 6 3 7
  have r0_7_3_6 := rect 0 7 3 6
  have r0_6_3_8 := rect 0 6 3 8
  have r0_8_3_6 := rect 0 8 3 6
  have r0_6_3_9 := rect 0 6 3 9
  have r0_9_3_6 := rect 0 9 3 6
  have r0_7_3_8 := rect 0 7 3 8
  have r0_8_3_7 := rect 0 8 3 7
  have r0_8_3_9 := rect 0 8 3 9
  have r0_9_3_8 := rect 0 9 3 8
  have r0_0_4_1 := rect 0 0 4 1
  have r0_1_4_0 := rect 0 1 4 0
  have r0_0_4_3 := rect 0 0 4 3
  have r0_3_4_0 := rect 0 3 4 0
  have r0_0_4_5 := rect 0 0 4 5
  have r0_5_4_0 := rect 0 5 4 0
  have r0_0_4_6 := rect 0 0 4 6
  have r0_6_4_0 := rect 0 6 4 0
  have r0_0_4_7 := rect 0 0 4 7
  have r0_7_4_0 := rect 0 7 4 0
  have r0_0_4_8 := rect 0 0 4 8
  have r0_8_4_0 := rect 0 8 4 0
  have r0_0_4_9 := rect 0 0 4 9
  have r0_9_4_0 := rect 0 9 4 0
  have r0_1_4_3 := rect 0 1 4 3
  have r0_3_4_1 := rect 0 3 4 1
  have r0_1_4_6 := rect 0 1 4 6
  have r0_6_4_1 := rect 0 6 4 1
  have r0_1_4_9 := rect 0 1 4 9
  have r0_9_4_1 := rect 0 9 4 1
  have r0_3_4_6 := rect 0 3 4 6
  have r0_6_4_3 := rect 0 6 4 3
  have r0_3_4_9 := rect 0 3 4 9
  have r0_9_4_3 := rect 0 9 4 3
  have r0_5_4_6 := rect 0 5 4 6
  have r0_6_4_5 := rect 0 6 4 5
  have r0_5_4_7 := rect 0 5 4 7
  have r0_7_4_5 := rect 0 7 4 5
  have r0_5_4_8 := rect 0 5 4 8
  have r0_8_4_5 := rect 0 8 4 5
  have r0_6_4_7 := rect 0 6 4 7
  have r0_7_4_6 := rect 0 7 4 6
  have r0_6_4_8 := rect 0 6 4 8
  have r0_8_4_6 := rect 0 8 4 6
  have r0_6_4_9 := rect 0 6 4 9
  have r0_9_4_6 := rect 0 9 4 6
  have r0_7_4_8 := rect 0 7 4 8
  have r0_8_4_7 := rect 0 8 4 7
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_1_2_3 := rect 1 1 2 3
  have r1_3_2_1 := rect 1 3 2 1
  have r1_1_2_5 := rect 1 1 2 5
  have r1_5_2_1 := rect 1 5 2 1
  have r1_1_2_6 := rect 1 1 2 6
  have r1_6_2_1 := rect 1 6 2 1
  have r1_1_2_8 := rect 1 1 2 8
  have r1_8_2_1 := rect 1 8 2 1
  have r1_1_2_9 := rect 1 1 2 9
  have r1_9_2_1 := rect 1 9 2 1
  have r1_2_2_3 := rect 1 2 2 3
  have r1_3_2_2 := rect 1 3 2 2
  have r1_2_2_4 := rect 1 2 2 4
  have r1_4_2_2 := rect 1 4 2 2
  have r1_2_2_5 := rect 1 2 2 5
  have r1_5_2_2 := rect 1 5 2 2
  have r1_2_2_6 := rect 1 2 2 6
  have r1_6_2_2 := rect 1 6 2 2
  have r1_2_2_7 := rect 1 2 2 7
  have r1_7_2_2 := rect 1 7 2 2
  have r1_2_2_8 := rect 1 2 2 8
  have r1_8_2_2 := rect 1 8 2 2
  have r1_2_2_9 := rect 1 2 2 9
  have r1_9_2_2 := rect 1 9 2 2
  have r1_3_2_5 := rect 1 3 2 5
  have r1_5_2_3 := rect 1 5 2 3
  have r1_3_2_8 := rect 1 3 2 8
  have r1_8_2_3 := rect 1 8 2 3
  have r1_4_2_5 := rect 1 4 2 5
  have r1_5_2_4 := rect 1 5 2 4
  have r1_4_2_6 := rect 1 4 2 6
  have r1_6_2_4 := rect 1 6 2 4
  have r1_4_2_7 := rect 1 4 2 7
  have r1_7_2_4 := rect 1 7 2 4
  have r1_4_2_8 := rect 1 4 2 8
  have r1_8_2_4 := rect 1 8 2 4
  have r1_5_2_6 := rect 1 5 2 6
  have r1_6_2_5 := rect 1 6 2 5
  have r1_5_2_7 := rect 1 5 2 7
  have r1_7_2_5 := rect 1 7 2 5
  have r1_5_2_8 := rect 1 5 2 8
  have r1_8_2_5 := rect 1 8 2 5
  have r1_6_2_8 := rect 1 6 2 8
  have r1_8_2_6 := rect 1 8 2 6
  have r1_6_2_9 := rect 1 6 2 9
  have r1_9_2_6 := rect 1 9 2 6
  have r1_7_2_8 := rect 1 7 2 8
  have r1_8_2_7 := rect 1 8 2 7
  have r1_8_2_9 := rect 1 8 2 9
  have r1_9_2_8 := rect 1 9 2 8
  have r1_0_3_5 := rect 1 0 3 5
  have r1_5_3_0 := rect 1 5 3 0
  have r1_0_3_6 := rect 1 0 3 6
  have r1_6_3_0 := rect 1 6 3 0
  have r1_0_3_7 := rect 1 0 3 7
  have r1_7_3_0 := rect 1 7 3 0
  have r1_0_3_8 := rect 1 0 3 8
  have r1_8_3_0 := rect 1 8 3 0
  have r1_1_3_2 := rect 1 1 3 2
  have r1_2_3_1 := rect 1 2 3 1
  have r1_1_3_3 := rect 1 1 3 3
  have r1_3_3_1 := rect 1 3 3 1
  have r1_1_3_5 := rect 1 1 3 5
  have r1_5_3_1 := rect 1 5 3 1
  have r1_1_3_6 := rect 1 1 3 6
  have r1_6_3_1 := rect 1 6 3 1
  have r1_1_3_8 := rect 1 1 3 8
  have r1_8_3_1 := rect 1 8 3 1
  have r1_1_3_9 := rect 1 1 3 9
  have r1_9_3_1 := rect 1 9 3 1
  have r1_2_3_3 := rect 1 2 3 3
  have r1_3_3_2 := rect 1 3 3 2
  have r1_2_3_5 := rect 1 2 3 5
  have r1_5_3_2 := rect 1 5 3 2
  have r1_2_3_6 := rect 1 2 3 6
  have r1_6_3_2 := rect 1 6 3 2
  have r1_2_3_8 := rect 1 2 3 8
  have r1_8_3_2 := rect 1 8 3 2
  have r1_2_3_9 := rect 1 2 3 9
  have r1_9_3_2 := rect 1 9 3 2
  have r1_3_3_5 := rect 1 3 3 5
  have r1_5_3_3 := rect 1 5 3 3
  have r1_3_3_8 := rect 1 3 3 8
  have r1_8_3_3 := rect 1 8 3 3
  have r1_5_3_6 := rect 1 5 3 6
  have r1_6_3_5 := rect 1 6 3 5
  have r1_5_3_7 := rect 1 5 3 7
  have r1_7_3_5 := rect 1 7 3 5
  have r1_5_3_8 := rect 1 5 3 8
  have r1_8_3_5 := rect 1 8 3 5
  have r1_6_3_7 := rect 1 6 3 7
  have r1_7_3_6 := rect 1 7 3 6
  have r1_6_3_8 := rect 1 6 3 8
  have r1_8_3_6 := rect 1 8 3 6
  have r1_6_3_9 := rect 1 6 3 9
  have r1_9_3_6 := rect 1 9 3 6
  have r1_7_3_8 := rect 1 7 3 8
  have r1_8_3_7 := rect 1 8 3 7
  have r1_8_3_9 := rect 1 8 3 9
  have r1_9_3_8 := rect 1 9 3 8
  have r1_0_4_5 := rect 1 0 4 5
  have r1_5_4_0 := rect 1 5 4 0
  have r1_0_4_6 := rect 1 0 4 6
  have r1_6_4_0 := rect 1 6 4 0
  have r1_0_4_7 := rect 1 0 4 7
  have r1_7_4_0 := rect 1 7 4 0
  have r1_0_4_8 := rect 1 0 4 8
  have r1_8_4_0 := rect 1 8 4 0
  have r1_1_4_2 := rect 1 1 4 2
  have r1_2_4_1 := rect 1 2 4 1
  have r1_1_4_3 := rect 1 1 4 3
  have r1_3_4_1 := rect 1 3 4 1
  have r1_1_4_5 := rect 1 1 4 5
  have r1_5_4_1 := rect 1 5 4 1
  have r1_2_4_3 := rect 1 2 4 3
  have r1_3_4_2 := rect 1 3 4 2
  have r1_2_4_5 := rect 1 2 4 5
  have r1_5_4_2 := rect 1 5 4 2
  have r1_3_4_5 := rect 1 3 4 5
  have r1_5_4_3 := rect 1 5 4 3
  have r1_5_4_6 := rect 1 5 4 6
  have r1_6_4_5 := rect 1 6 4 5
  have r1_5_4_7 := rect 1 5 4 7
  have r1_7_4_5 := rect 1 7 4 5
  have r1_5_4_8 := rect 1 5 4 8
  have r1_8_4_5 := rect 1 8 4 5
  have r1_6_4_7 := rect 1 6 4 7
  have r1_7_4_6 := rect 1 7 4 6
  have r1_6_4_8 := rect 1 6 4 8
  have r1_8_4_6 := rect 1 8 4 6
  have r1_7_4_8 := rect 1 7 4 8
  have r1_8_4_7 := rect 1 8 4 7
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  have r2_0_3_2 := rect 2 0 3 2
  have r2_2_3_0 := rect 2 2 3 0
  have r2_0_3_3 := rect 2 0 3 3
  have r2_3_3_0 := rect 2 3 3 0
  have r2_0_3_4 := rect 2 0 3 4
  have r2_4_3_0 := rect 2 4 3 0
  have r2_1_3_2 := rect 2 1 3 2
  have r2_2_3_1 := rect 2 2 3 1
  have r2_1_3_3 := rect 2 1 3 3
  have r2_3_3_1 := rect 2 3 3 1
  have r2_1_3_4 := rect 2 1 3 4
  have r2_4_3_1 := rect 2 4 3 1
  have r2_1_3_5 := rect 2 1 3 5
  have r2_5_3_1 := rect 2 5 3 1
  have r2_1_3_6 := rect 2 1 3 6
  have r2_6_3_1 := rect 2 6 3 1
  have r2_1_3_8 := rect 2 1 3 8
  have r2_8_3_1 := rect 2 8 3 1
  have r2_1_3_9 := rect 2 1 3 9
  have r2_9_3_1 := rect 2 9 3 1
  have r2_2_3_3 := rect 2 2 3 3
  have r2_3_3_2 := rect 2 3 3 2
  have r2_2_3_4 := rect 2 2 3 4
  have r2_4_3_2 := rect 2 4 3 2
  have r2_2_3_5 := rect 2 2 3 5
  have r2_5_3_2 := rect 2 5 3 2
  have r2_2_3_6 := rect 2 2 3 6
  have r2_6_3_2 := rect 2 6 3 2
  have r2_2_3_8 := rect 2 2 3 8
  have r2_8_3_2 := rect 2 8 3 2
  have r2_2_3_9 := rect 2 2 3 9
  have r2_9_3_2 := rect 2 9 3 2
  have r2_3_3_4 := rect 2 3 3 4
  have r2_4_3_3 := rect 2 4 3 3
  have r2_3_3_5 := rect 2 3 3 5
  have r2_5_3_3 := rect 2 5 3 3
  have r2_3_3_8 := rect 2 3 3 8
  have r2_8_3_3 := rect 2 8 3 3
  have r2_6_3_8 := rect 2 6 3 8
  have r2_8_3_6 := rect 2 8 3 6
  have r2_6_3_9 := rect 2 6 3 9
  have r2_9_3_6 := rect 2 9 3 6
  have r2_8_3_9 := rect 2 8 3 9
  have r2_9_3_8 := rect 2 9 3 8
  have r2_0_4_1 := rect 2 0 4 1
  have r2_1_4_0 := rect 2 1 4 0
  have r2_0_4_2 := rect 2 0 4 2
  have r2_2_4_0 := rect 2 2 4 0
  have r2_0_4_3 := rect 2 0 4 3
  have r2_3_4_0 := rect 2 3 4 0
  have r2_0_4_4 := rect 2 0 4 4
  have r2_4_4_0 := rect 2 4 4 0
  have r2_1_4_2 := rect 2 1 4 2
  have r2_2_4_1 := rect 2 2 4 1
  have r2_1_4_3 := rect 2 1 4 3
  have r2_3_4_1 := rect 2 3 4 1
  have r2_1_4_4 := rect 2 1 4 4
  have r2_4_4_1 := rect 2 4 4 1
  have r2_1_4_5 := rect 2 1 4 5
  have r2_5_4_1 := rect 2 5 4 1
  have r2_2_4_3 := rect 2 2 4 3
  have r2_3_4_2 := rect 2 3 4 2
  have r2_2_4_4 := rect 2 2 4 4
  have r2_4_4_2 := rect 2 4 4 2
  have r2_2_4_5 := rect 2 2 4 5
  have r2_5_4_2 := rect 2 5 4 2
  have r2_3_4_4 := rect 2 3 4 4
  have r2_4_4_3 := rect 2 4 4 3
  have r2_3_4_5 := rect 2 3 4 5
  have r2_5_4_3 := rect 2 5 4 3
  have r3_0_4_1 := rect 3 0 4 1
  have r3_1_4_0 := rect 3 1 4 0
  have r3_0_4_2 := rect 3 0 4 2
  have r3_2_4_0 := rect 3 2 4 0
  have r3_0_4_3 := rect 3 0 4 3
  have r3_3_4_0 := rect 3 3 4 0
  have r3_0_4_4 := rect 3 0 4 4
  have r3_4_4_0 := rect 3 4 4 0
  have r3_0_4_5 := rect 3 0 4 5
  have r3_5_4_0 := rect 3 5 4 0
  have r3_0_4_6 := rect 3 0 4 6
  have r3_6_4_0 := rect 3 6 4 0
  have r3_0_4_7 := rect 3 0 4 7
  have r3_7_4_0 := rect 3 7 4 0
  have r3_0_4_8 := rect 3 0 4 8
  have r3_8_4_0 := rect 3 8 4 0
  have r3_0_4_9 := rect 3 0 4 9
  have r3_9_4_0 := rect 3 9 4 0
  have r3_1_4_2 := rect 3 1 4 2
  have r3_2_4_1 := rect 3 2 4 1
  have r3_1_4_3 := rect 3 1 4 3
  have r3_3_4_1 := rect 3 3 4 1
  have r3_1_4_4 := rect 3 1 4 4
  have r3_4_4_1 := rect 3 4 4 1
  have r3_1_4_5 := rect 3 1 4 5
  have r3_5_4_1 := rect 3 5 4 1
  have r3_1_4_6 := rect 3 1 4 6
  have r3_6_4_1 := rect 3 6 4 1
  have r3_1_4_7 := rect 3 1 4 7
  have r3_7_4_1 := rect 3 7 4 1
  have r3_1_4_9 := rect 3 1 4 9
  have r3_9_4_1 := rect 3 9 4 1
  have r3_2_4_3 := rect 3 2 4 3
  have r3_3_4_2 := rect 3 3 4 2
  have r3_2_4_4 := rect 3 2 4 4
  have r3_4_4_2 := rect 3 4 4 2
  have r3_2_4_5 := rect 3 2 4 5
  have r3_5_4_2 := rect 3 5 4 2
  have r3_2_4_7 := rect 3 2 4 7
  have r3_7_4_2 := rect 3 7 4 2
  have r3_2_4_9 := rect 3 2 4 9
  have r3_9_4_2 := rect 3 9 4 2
  have r3_3_4_4 := rect 3 3 4 4
  have r3_4_4_3 := rect 3 4 4 3
  have r3_3_4_5 := rect 3 3 4 5
  have r3_5_4_3 := rect 3 5 4 3
  have r3_3_4_6 := rect 3 3 4 6
  have r3_6_4_3 := rect 3 6 4 3
  have r3_3_4_7 := rect 3 3 4 7
  have r3_7_4_3 := rect 3 7 4 3
  have r3_3_4_9 := rect 3 3 4 9
  have r3_9_4_3 := rect 3 9 4 3
  have r3_5_4_6 := rect 3 5 4 6
  have r3_6_4_5 := rect 3 6 4 5
  have r3_5_4_7 := rect 3 5 4 7
  have r3_7_4_5 := rect 3 7 4 5
  have r3_5_4_8 := rect 3 5 4 8
  have r3_8_4_5 := rect 3 8 4 5
  have r3_6_4_7 := rect 3 6 4 7
  have r3_7_4_6 := rect 3 7 4 6
  have r3_6_4_8 := rect 3 6 4 8
  have r3_8_4_6 := rect 3 8 4 6
  have r3_6_4_9 := rect 3 6 4 9
  have r3_9_4_6 := rect 3 9 4 6
  have r3_7_4_8 := rect 3 7 4 8
  have r3_8_4_7 := rect 3 8 4 7
  have r3_7_4_9 := rect 3 7 4 9
  have r3_9_4_7 := rect 3 9 4 7
  clear hit rect
  simp only [flag] at *
  bv_decide
end Choice805.Orbit
