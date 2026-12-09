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
def atoms : List Atom := [(1,true), (1,false), (2,true), (2,false), (3,true), (4,true), (4,false), (5,false), (6,true), (7,true), (7,false), (8,false), (9,true), (10,true), (10,false), (11,false)]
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
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private theorem grid0 (v0_0 v0_1 v0_2 v1_0 v1_1 v1_2 v2_0 v2_1 v2_2 v3_0 v3_1 v3_2 : BitVec 4)
    (hit0_0 : v0_0=3 ∨ v0_0=4 ∨ v0_0=6 ∨ v0_0=8 ∨ v0_0=10)
    (hit0_1 : v0_1=1 ∨ v0_1=4 ∨ v0_1=10 ∨ v0_1=14)
    (hit0_2 : v0_2=10 ∨ v0_2=14)
    (hit1_0 : v1_0=0)
    (hit1_1 : v1_1=2 ∨ v1_1=5 ∨ v1_1=14)
    (hit1_2 : v1_2=0 ∨ v1_2=2 ∨ v1_2=5 ∨ v1_2=14)
    (hit2_0 : v2_0=4)
    (hit2_1 : v2_1=1 ∨ v2_1=2 ∨ v2_1=4 ∨ v2_1=5 ∨ v2_1=14)
    (hit2_2 : v2_2=2 ∨ v2_2=5 ∨ v2_2=14)
    (hit3_0 : v3_0=0 ∨ v3_0=3 ∨ v3_0=4 ∨ v3_0=6 ∨ v3_0=8 ∨ v3_0=13)
    (hit3_1 : v3_1=4)
    (hit3_2 : v3_2=0)
    (rel0_1_1_2 : v0_1=v1_2 → v0_2=v0_1 ∧ v1_1=v0_1)
    (rel0_2_1_1 : v0_2=v1_1 → v0_1=v0_2 ∧ v1_2=v0_2)
    (rel0_0_2_1 : v0_0=v2_1 → v0_1=v0_0 ∧ v2_0=v0_0)
    (rel0_1_2_0 : v0_1=v2_0 → v0_0=v0_1 ∧ v2_1=v0_1)
    (rel0_1_2_2 : v0_1=v2_2 → v0_2=v0_1 ∧ v2_1=v0_1)
    (rel0_2_2_1 : v0_2=v2_1 → v0_1=v0_2 ∧ v2_2=v0_2)
    (rel0_0_3_1 : v0_0=v3_1 → v0_1=v0_0 ∧ v3_0=v0_0)
    (rel0_1_3_0 : v0_1=v3_0 → v0_0=v0_1 ∧ v3_1=v0_1)
    (rel1_1_2_2 : v1_1=v2_2 → v1_2=v1_1 ∧ v2_1=v1_1)
    (rel1_2_2_1 : v1_2=v2_1 → v1_1=v1_2 ∧ v2_2=v1_2)
    (rel1_0_3_2 : v1_0=v3_2 → v1_2=v1_0 ∧ v3_0=v1_0)
    (rel1_2_3_0 : v1_2=v3_0 → v1_0=v1_2 ∧ v3_2=v1_2)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1) : False := by
  bv_decide
theorem force0 : Forced [(board 585), (board 662), (board 668), (board 1738)] [(board 661), (board 1731), (board 1736)] := by
  intro t nd allow hit miss
  exact grid0
    (cell t (board 585) (board 661))
    (cell t (board 585) (board 1731))
    (cell t (board 585) (board 1736))
    (cell t (board 662) (board 661))
    (cell t (board 662) (board 1731))
    (cell t (board 662) (board 1736))
    (cell t (board 668) (board 661))
    (cell t (board 668) (board 1731))
    (cell t (board 668) (board 1736))
    (cell t (board 1738) (board 661))
    (cell t (board 1738) (board 1731))
    (cell t (board 1738) (board 1736))
    (makes t allow (board 585) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10) (by decide +kernel))
    (makes t allow (board 585) (board 1731) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=4 ∨ k=10 ∨ k=14) (by decide +kernel))
    (makes t allow (board 585) (board 1736) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=10 ∨ k=14) (by decide +kernel))
    (makes t allow (board 662) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0) (by decide +kernel))
    (makes t allow (board 662) (board 1731) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=5 ∨ k=14) (by decide +kernel))
    (makes t allow (board 662) (board 1736) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=2 ∨ k=5 ∨ k=14) (by decide +kernel))
    (makes t allow (board 668) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4) (by decide +kernel))
    (makes t allow (board 668) (board 1731) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=2 ∨ k=4 ∨ k=5 ∨ k=14) (by decide +kernel))
    (makes t allow (board 668) (board 1736) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=5 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1738) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=3 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1738) (board 1731) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4) (by decide +kernel))
    (makes t allow (board 1738) (board 1736) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0) (by decide +kernel))
    (linked t nd allow (board 585) (board 1731) (board 662) (board 1736))
    (linked t nd allow (board 585) (board 1736) (board 662) (board 1731))
    (linked t nd allow (board 585) (board 661) (board 668) (board 1731))
    (linked t nd allow (board 585) (board 1731) (board 668) (board 661))
    (linked t nd allow (board 585) (board 1731) (board 668) (board 1736))
    (linked t nd allow (board 585) (board 1736) (board 668) (board 1731))
    (linked t nd allow (board 585) (board 661) (board 1738) (board 1731))
    (linked t nd allow (board 585) (board 1731) (board 1738) (board 661))
    (linked t nd allow (board 662) (board 1731) (board 668) (board 1736))
    (linked t nd allow (board 662) (board 1736) (board 668) (board 1731))
    (linked t nd allow (board 662) (board 661) (board 1738) (board 1736))
    (linked t nd allow (board 662) (board 1736) (board 1738) (board 661))
    (linked t nd allow (board 668) (board 661) (board 1738) (board 1731))
    (linked t nd allow (board 668) (board 1731) (board 1738) (board 661))

private theorem grid10 (v0_0 v0_1 v0_2 v0_3 v0_4 v0_5 v0_6 v0_7 v1_0 v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7 v2_0 v2_1 v2_2 v2_3 v2_4 v2_5 v2_6 v2_7 v3_0 v3_1 v3_2 v3_3 v3_4 v3_5 v3_6 v3_7 : BitVec 4)
    (hit0_0 : v0_0=3 ∨ v0_0=6 ∨ v0_0=12)
    (hit0_1 : v0_1=1 ∨ v0_1=3 ∨ v0_1=4 ∨ v0_1=6 ∨ v0_1=8)
    (hit0_2 : v0_2=3 ∨ v0_2=6 ∨ v0_2=8)
    (hit0_3 : v0_3=6)
    (hit0_4 : v0_4=1 ∨ v0_4=3 ∨ v0_4=4 ∨ v0_4=10)
    (hit0_5 : v0_5=6 ∨ v0_5=10)
    (hit0_6 : v0_6=1 ∨ v0_6=4 ∨ v0_6=6 ∨ v0_6=8 ∨ v0_6=10 ∨ v0_6=12 ∨ v0_6=14)
    (hit0_7 : v0_7=14)
    (hit1_0 : v1_0=12)
    (hit1_1 : v1_1=1 ∨ v1_1=4 ∨ v1_1=8)
    (hit1_2 : v1_2=8)
    (hit1_3 : v1_3=2)
    (hit1_4 : v1_4=1 ∨ v1_4=4 ∨ v1_4=5 ∨ v1_4=10)
    (hit1_5 : v1_5=2 ∨ v1_5=10)
    (hit1_6 : v1_6=1 ∨ v1_6=2 ∨ v1_6=4 ∨ v1_6=8 ∨ v1_6=10 ∨ v1_6=12 ∨ v1_6=14)
    (hit1_7 : v1_7=2 ∨ v1_7=5 ∨ v1_7=14)
    (hit2_0 : v2_0=0 ∨ v2_0=9 ∨ v2_0=12)
    (hit2_1 : v2_1=9)
    (hit2_2 : v2_2=0 ∨ v2_2=9)
    (hit2_3 : v2_3=0 ∨ v2_3=2 ∨ v2_3=9)
    (hit2_4 : v2_4=5)
    (hit2_5 : v2_5=0 ∨ v2_5=2)
    (hit2_6 : v2_6=2 ∨ v2_6=12 ∨ v2_6=14)
    (hit2_7 : v2_7=0 ∨ v2_7=2 ∨ v2_7=5 ∨ v2_7=9 ∨ v2_7=14)
    (hit3_0 : v3_0=0 ∨ v3_0=3 ∨ v3_0=9 ∨ v3_0=13)
    (hit3_1 : v3_1=3 ∨ v3_1=8 ∨ v3_1=9 ∨ v3_1=13)
    (hit3_2 : v3_2=0 ∨ v3_2=3 ∨ v3_2=8 ∨ v3_2=9 ∨ v3_2=13)
    (hit3_3 : v3_3=0 ∨ v3_3=9 ∨ v3_3=13)
    (hit3_4 : v3_4=3 ∨ v3_4=5 ∨ v3_4=13)
    (hit3_5 : v3_5=0 ∨ v3_5=13)
    (hit3_6 : v3_6=8)
    (hit3_7 : v3_7=0 ∨ v3_7=5 ∨ v3_7=9)
    (rel0_0_1_6 : v0_0=v1_6 → v0_6=v0_0 ∧ v1_0=v0_0)
    (rel0_6_1_0 : v0_6=v1_0 → v0_0=v0_6 ∧ v1_6=v0_6)
    (rel0_1_1_2 : v0_1=v1_2 → v0_2=v0_1 ∧ v1_1=v0_1)
    (rel0_2_1_1 : v0_2=v1_1 → v0_1=v0_2 ∧ v1_2=v0_2)
    (rel0_1_1_4 : v0_1=v1_4 → v0_4=v0_1 ∧ v1_1=v0_1)
    (rel0_4_1_1 : v0_4=v1_1 → v0_1=v0_4 ∧ v1_4=v0_4)
    (rel0_1_1_6 : v0_1=v1_6 → v0_6=v0_1 ∧ v1_1=v0_1)
    (rel0_6_1_1 : v0_6=v1_1 → v0_1=v0_6 ∧ v1_6=v0_6)
    (rel0_2_1_6 : v0_2=v1_6 → v0_6=v0_2 ∧ v1_2=v0_2)
    (rel0_6_1_2 : v0_6=v1_2 → v0_2=v0_6 ∧ v1_6=v0_6)
    (rel0_4_1_5 : v0_4=v1_5 → v0_5=v0_4 ∧ v1_4=v0_4)
    (rel0_5_1_4 : v0_5=v1_4 → v0_4=v0_5 ∧ v1_5=v0_5)
    (rel0_4_1_6 : v0_4=v1_6 → v0_6=v0_4 ∧ v1_4=v0_4)
    (rel0_6_1_4 : v0_6=v1_4 → v0_4=v0_6 ∧ v1_6=v0_6)
    (rel0_5_1_6 : v0_5=v1_6 → v0_6=v0_5 ∧ v1_5=v0_5)
    (rel0_6_1_5 : v0_6=v1_5 → v0_5=v0_6 ∧ v1_6=v0_6)
    (rel0_6_1_7 : v0_6=v1_7 → v0_7=v0_6 ∧ v1_6=v0_6)
    (rel0_7_1_6 : v0_7=v1_6 → v0_6=v0_7 ∧ v1_7=v0_7)
    (rel0_0_2_6 : v0_0=v2_6 → v0_6=v0_0 ∧ v2_0=v0_0)
    (rel0_6_2_0 : v0_6=v2_0 → v0_0=v0_6 ∧ v2_6=v0_6)
    (rel0_6_2_7 : v0_6=v2_7 → v0_7=v0_6 ∧ v2_6=v0_6)
    (rel0_7_2_6 : v0_7=v2_6 → v0_6=v0_7 ∧ v2_7=v0_7)
    (rel0_0_3_1 : v0_0=v3_1 → v0_1=v0_0 ∧ v3_0=v0_0)
    (rel0_1_3_0 : v0_1=v3_0 → v0_0=v0_1 ∧ v3_1=v0_1)
    (rel0_0_3_2 : v0_0=v3_2 → v0_2=v0_0 ∧ v3_0=v0_0)
    (rel0_2_3_0 : v0_2=v3_0 → v0_0=v0_2 ∧ v3_2=v0_2)
    (rel0_0_3_4 : v0_0=v3_4 → v0_4=v0_0 ∧ v3_0=v0_0)
    (rel0_4_3_0 : v0_4=v3_0 → v0_0=v0_4 ∧ v3_4=v0_4)
    (rel0_1_3_2 : v0_1=v3_2 → v0_2=v0_1 ∧ v3_1=v0_1)
    (rel0_2_3_1 : v0_2=v3_1 → v0_1=v0_2 ∧ v3_2=v0_2)
    (rel0_1_3_4 : v0_1=v3_4 → v0_4=v0_1 ∧ v3_1=v0_1)
    (rel0_4_3_1 : v0_4=v3_1 → v0_1=v0_4 ∧ v3_4=v0_4)
    (rel0_1_3_6 : v0_1=v3_6 → v0_6=v0_1 ∧ v3_1=v0_1)
    (rel0_6_3_1 : v0_6=v3_1 → v0_1=v0_6 ∧ v3_6=v0_6)
    (rel0_2_3_4 : v0_2=v3_4 → v0_4=v0_2 ∧ v3_2=v0_2)
    (rel0_4_3_2 : v0_4=v3_2 → v0_2=v0_4 ∧ v3_4=v0_4)
    (rel0_2_3_6 : v0_2=v3_6 → v0_6=v0_2 ∧ v3_2=v0_2)
    (rel0_6_3_2 : v0_6=v3_2 → v0_2=v0_6 ∧ v3_6=v0_6)
    (rel1_0_2_6 : v1_0=v2_6 → v1_6=v1_0 ∧ v2_0=v1_0)
    (rel1_6_2_0 : v1_6=v2_0 → v1_0=v1_6 ∧ v2_6=v1_6)
    (rel1_3_2_5 : v1_3=v2_5 → v1_5=v1_3 ∧ v2_3=v1_3)
    (rel1_5_2_3 : v1_5=v2_3 → v1_3=v1_5 ∧ v2_5=v1_5)
    (rel1_3_2_6 : v1_3=v2_6 → v1_6=v1_3 ∧ v2_3=v1_3)
    (rel1_6_2_3 : v1_6=v2_3 → v1_3=v1_6 ∧ v2_6=v1_6)
    (rel1_3_2_7 : v1_3=v2_7 → v1_7=v1_3 ∧ v2_3=v1_3)
    (rel1_7_2_3 : v1_7=v2_3 → v1_3=v1_7 ∧ v2_7=v1_7)
    (rel1_4_2_7 : v1_4=v2_7 → v1_7=v1_4 ∧ v2_4=v1_4)
    (rel1_7_2_4 : v1_7=v2_4 → v1_4=v1_7 ∧ v2_7=v1_7)
    (rel1_5_2_6 : v1_5=v2_6 → v1_6=v1_5 ∧ v2_5=v1_5)
    (rel1_6_2_5 : v1_6=v2_5 → v1_5=v1_6 ∧ v2_6=v1_6)
    (rel1_5_2_7 : v1_5=v2_7 → v1_7=v1_5 ∧ v2_5=v1_5)
    (rel1_7_2_5 : v1_7=v2_5 → v1_5=v1_7 ∧ v2_7=v1_7)
    (rel1_6_2_7 : v1_6=v2_7 → v1_7=v1_6 ∧ v2_6=v1_6)
    (rel1_7_2_6 : v1_7=v2_6 → v1_6=v1_7 ∧ v2_7=v1_7)
    (rel1_1_3_2 : v1_1=v3_2 → v1_2=v1_1 ∧ v3_1=v1_1)
    (rel1_2_3_1 : v1_2=v3_1 → v1_1=v1_2 ∧ v3_2=v1_2)
    (rel1_1_3_6 : v1_1=v3_6 → v1_6=v1_1 ∧ v3_1=v1_1)
    (rel1_6_3_1 : v1_6=v3_1 → v1_1=v1_6 ∧ v3_6=v1_6)
    (rel1_2_3_6 : v1_2=v3_6 → v1_6=v1_2 ∧ v3_2=v1_2)
    (rel1_6_3_2 : v1_6=v3_2 → v1_2=v1_6 ∧ v3_6=v1_6)
    (rel1_4_3_7 : v1_4=v3_7 → v1_7=v1_4 ∧ v3_4=v1_4)
    (rel1_7_3_4 : v1_7=v3_4 → v1_4=v1_7 ∧ v3_7=v1_7)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1)
    (rel2_0_3_2 : v2_0=v3_2 → v2_2=v2_0 ∧ v3_0=v2_0)
    (rel2_2_3_0 : v2_2=v3_0 → v2_0=v2_2 ∧ v3_2=v2_2)
    (rel2_0_3_3 : v2_0=v3_3 → v2_3=v2_0 ∧ v3_0=v2_0)
    (rel2_3_3_0 : v2_3=v3_0 → v2_0=v2_3 ∧ v3_3=v2_3)
    (rel2_0_3_5 : v2_0=v3_5 → v2_5=v2_0 ∧ v3_0=v2_0)
    (rel2_5_3_0 : v2_5=v3_0 → v2_0=v2_5 ∧ v3_5=v2_5)
    (rel2_0_3_7 : v2_0=v3_7 → v2_7=v2_0 ∧ v3_0=v2_0)
    (rel2_7_3_0 : v2_7=v3_0 → v2_0=v2_7 ∧ v3_7=v2_7)
    (rel2_1_3_2 : v2_1=v3_2 → v2_2=v2_1 ∧ v3_1=v2_1)
    (rel2_2_3_1 : v2_2=v3_1 → v2_1=v2_2 ∧ v3_2=v2_2)
    (rel2_1_3_3 : v2_1=v3_3 → v2_3=v2_1 ∧ v3_1=v2_1)
    (rel2_3_3_1 : v2_3=v3_1 → v2_1=v2_3 ∧ v3_3=v2_3)
    (rel2_1_3_7 : v2_1=v3_7 → v2_7=v2_1 ∧ v3_1=v2_1)
    (rel2_7_3_1 : v2_7=v3_1 → v2_1=v2_7 ∧ v3_7=v2_7)
    (rel2_2_3_3 : v2_2=v3_3 → v2_3=v2_2 ∧ v3_2=v2_2)
    (rel2_3_3_2 : v2_3=v3_2 → v2_2=v2_3 ∧ v3_3=v2_3)
    (rel2_2_3_5 : v2_2=v3_5 → v2_5=v2_2 ∧ v3_2=v2_2)
    (rel2_5_3_2 : v2_5=v3_2 → v2_2=v2_5 ∧ v3_5=v2_5)
    (rel2_2_3_7 : v2_2=v3_7 → v2_7=v2_2 ∧ v3_2=v2_2)
    (rel2_7_3_2 : v2_7=v3_2 → v2_2=v2_7 ∧ v3_7=v2_7)
    (rel2_3_3_5 : v2_3=v3_5 → v2_5=v2_3 ∧ v3_3=v2_3)
    (rel2_5_3_3 : v2_5=v3_3 → v2_3=v2_5 ∧ v3_5=v2_5)
    (rel2_3_3_7 : v2_3=v3_7 → v2_7=v2_3 ∧ v3_3=v2_3)
    (rel2_7_3_3 : v2_7=v3_3 → v2_3=v2_7 ∧ v3_7=v2_7)
    (rel2_4_3_7 : v2_4=v3_7 → v2_7=v2_4 ∧ v3_4=v2_4)
    (rel2_7_3_4 : v2_7=v3_4 → v2_4=v2_7 ∧ v3_7=v2_7)
    (rel2_5_3_7 : v2_5=v3_7 → v2_7=v2_5 ∧ v3_5=v2_5)
    (rel2_7_3_5 : v2_7=v3_5 → v2_5=v2_7 ∧ v3_7=v2_7) : False := by
  bv_decide
theorem force10 : Forced [(board 585), (board 604), (board 662), (board 1234)] [(board 92), (board 534), (board 540), (board 600), (board 710), (board 728), (board 1170), (board 1608)] := by
  intro t nd allow hit miss
  exact grid10
    (cell t (board 585) (board 92))
    (cell t (board 585) (board 534))
    (cell t (board 585) (board 540))
    (cell t (board 585) (board 600))
    (cell t (board 585) (board 710))
    (cell t (board 585) (board 728))
    (cell t (board 585) (board 1170))
    (cell t (board 585) (board 1608))
    (cell t (board 604) (board 92))
    (cell t (board 604) (board 534))
    (cell t (board 604) (board 540))
    (cell t (board 604) (board 600))
    (cell t (board 604) (board 710))
    (cell t (board 604) (board 728))
    (cell t (board 604) (board 1170))
    (cell t (board 604) (board 1608))
    (cell t (board 662) (board 92))
    (cell t (board 662) (board 534))
    (cell t (board 662) (board 540))
    (cell t (board 662) (board 600))
    (cell t (board 662) (board 710))
    (cell t (board 662) (board 728))
    (cell t (board 662) (board 1170))
    (cell t (board 662) (board 1608))
    (cell t (board 1234) (board 92))
    (cell t (board 1234) (board 534))
    (cell t (board 1234) (board 540))
    (cell t (board 1234) (board 600))
    (cell t (board 1234) (board 710))
    (cell t (board 1234) (board 728))
    (cell t (board 1234) (board 1170))
    (cell t (board 1234) (board 1608))
    (makes t allow (board 585) (board 92) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=6 ∨ k=12) (by decide +kernel))
    (makes t allow (board 585) (board 534) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=4 ∨ k=6 ∨ k=8) (by decide +kernel))
    (makes t allow (board 585) (board 540) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=6 ∨ k=8) (by decide +kernel))
    (makes t allow (board 585) (board 600) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=6) (by decide +kernel))
    (makes t allow (board 585) (board 710) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=4 ∨ k=10) (by decide +kernel))
    (makes t allow (board 585) (board 728) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=6 ∨ k=10) (by decide +kernel))
    (makes t allow (board 585) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 585) (board 1608) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=14) (by decide +kernel))
    (makes t allow (board 604) (board 92) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=12) (by decide +kernel))
    (makes t allow (board 604) (board 534) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=4 ∨ k=8) (by decide +kernel))
    (makes t allow (board 604) (board 540) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8) (by decide +kernel))
    (makes t allow (board 604) (board 600) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2) (by decide +kernel))
    (makes t allow (board 604) (board 710) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=4 ∨ k=5 ∨ k=10) (by decide +kernel))
    (makes t allow (board 604) (board 728) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=10) (by decide +kernel))
    (makes t allow (board 604) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=2 ∨ k=4 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 604) (board 1608) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=5 ∨ k=14) (by decide +kernel))
    (makes t allow (board 662) (board 92) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=9 ∨ k=12) (by decide +kernel))
    (makes t allow (board 662) (board 534) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9) (by decide +kernel))
    (makes t allow (board 662) (board 540) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=9) (by decide +kernel))
    (makes t allow (board 662) (board 600) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=2 ∨ k=9) (by decide +kernel))
    (makes t allow (board 662) (board 710) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5) (by decide +kernel))
    (makes t allow (board 662) (board 728) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=2) (by decide +kernel))
    (makes t allow (board 662) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 662) (board 1608) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=2 ∨ k=5 ∨ k=9 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1234) (board 92) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=3 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1234) (board 534) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=8 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1234) (board 540) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=3 ∨ k=8 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1234) (board 600) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1234) (board 710) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=5 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1234) (board 728) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1234) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8) (by decide +kernel))
    (makes t allow (board 1234) (board 1608) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=5 ∨ k=9) (by decide +kernel))
    (linked t nd allow (board 585) (board 92) (board 604) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 604) (board 92))
    (linked t nd allow (board 585) (board 534) (board 604) (board 540))
    (linked t nd allow (board 585) (board 540) (board 604) (board 534))
    (linked t nd allow (board 585) (board 534) (board 604) (board 710))
    (linked t nd allow (board 585) (board 710) (board 604) (board 534))
    (linked t nd allow (board 585) (board 534) (board 604) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 604) (board 534))
    (linked t nd allow (board 585) (board 540) (board 604) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 604) (board 540))
    (linked t nd allow (board 585) (board 710) (board 604) (board 728))
    (linked t nd allow (board 585) (board 728) (board 604) (board 710))
    (linked t nd allow (board 585) (board 710) (board 604) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 604) (board 710))
    (linked t nd allow (board 585) (board 728) (board 604) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 604) (board 728))
    (linked t nd allow (board 585) (board 1170) (board 604) (board 1608))
    (linked t nd allow (board 585) (board 1608) (board 604) (board 1170))
    (linked t nd allow (board 585) (board 92) (board 662) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 662) (board 92))
    (linked t nd allow (board 585) (board 1170) (board 662) (board 1608))
    (linked t nd allow (board 585) (board 1608) (board 662) (board 1170))
    (linked t nd allow (board 585) (board 92) (board 1234) (board 534))
    (linked t nd allow (board 585) (board 534) (board 1234) (board 92))
    (linked t nd allow (board 585) (board 92) (board 1234) (board 540))
    (linked t nd allow (board 585) (board 540) (board 1234) (board 92))
    (linked t nd allow (board 585) (board 92) (board 1234) (board 710))
    (linked t nd allow (board 585) (board 710) (board 1234) (board 92))
    (linked t nd allow (board 585) (board 534) (board 1234) (board 540))
    (linked t nd allow (board 585) (board 540) (board 1234) (board 534))
    (linked t nd allow (board 585) (board 534) (board 1234) (board 710))
    (linked t nd allow (board 585) (board 710) (board 1234) (board 534))
    (linked t nd allow (board 585) (board 534) (board 1234) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 1234) (board 534))
    (linked t nd allow (board 585) (board 540) (board 1234) (board 710))
    (linked t nd allow (board 585) (board 710) (board 1234) (board 540))
    (linked t nd allow (board 585) (board 540) (board 1234) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 1234) (board 540))
    (linked t nd allow (board 604) (board 92) (board 662) (board 1170))
    (linked t nd allow (board 604) (board 1170) (board 662) (board 92))
    (linked t nd allow (board 604) (board 600) (board 662) (board 728))
    (linked t nd allow (board 604) (board 728) (board 662) (board 600))
    (linked t nd allow (board 604) (board 600) (board 662) (board 1170))
    (linked t nd allow (board 604) (board 1170) (board 662) (board 600))
    (linked t nd allow (board 604) (board 600) (board 662) (board 1608))
    (linked t nd allow (board 604) (board 1608) (board 662) (board 600))
    (linked t nd allow (board 604) (board 710) (board 662) (board 1608))
    (linked t nd allow (board 604) (board 1608) (board 662) (board 710))
    (linked t nd allow (board 604) (board 728) (board 662) (board 1170))
    (linked t nd allow (board 604) (board 1170) (board 662) (board 728))
    (linked t nd allow (board 604) (board 728) (board 662) (board 1608))
    (linked t nd allow (board 604) (board 1608) (board 662) (board 728))
    (linked t nd allow (board 604) (board 1170) (board 662) (board 1608))
    (linked t nd allow (board 604) (board 1608) (board 662) (board 1170))
    (linked t nd allow (board 604) (board 534) (board 1234) (board 540))
    (linked t nd allow (board 604) (board 540) (board 1234) (board 534))
    (linked t nd allow (board 604) (board 534) (board 1234) (board 1170))
    (linked t nd allow (board 604) (board 1170) (board 1234) (board 534))
    (linked t nd allow (board 604) (board 540) (board 1234) (board 1170))
    (linked t nd allow (board 604) (board 1170) (board 1234) (board 540))
    (linked t nd allow (board 604) (board 710) (board 1234) (board 1608))
    (linked t nd allow (board 604) (board 1608) (board 1234) (board 710))
    (linked t nd allow (board 662) (board 92) (board 1234) (board 534))
    (linked t nd allow (board 662) (board 534) (board 1234) (board 92))
    (linked t nd allow (board 662) (board 92) (board 1234) (board 540))
    (linked t nd allow (board 662) (board 540) (board 1234) (board 92))
    (linked t nd allow (board 662) (board 92) (board 1234) (board 600))
    (linked t nd allow (board 662) (board 600) (board 1234) (board 92))
    (linked t nd allow (board 662) (board 92) (board 1234) (board 728))
    (linked t nd allow (board 662) (board 728) (board 1234) (board 92))
    (linked t nd allow (board 662) (board 92) (board 1234) (board 1608))
    (linked t nd allow (board 662) (board 1608) (board 1234) (board 92))
    (linked t nd allow (board 662) (board 534) (board 1234) (board 540))
    (linked t nd allow (board 662) (board 540) (board 1234) (board 534))
    (linked t nd allow (board 662) (board 534) (board 1234) (board 600))
    (linked t nd allow (board 662) (board 600) (board 1234) (board 534))
    (linked t nd allow (board 662) (board 534) (board 1234) (board 1608))
    (linked t nd allow (board 662) (board 1608) (board 1234) (board 534))
    (linked t nd allow (board 662) (board 540) (board 1234) (board 600))
    (linked t nd allow (board 662) (board 600) (board 1234) (board 540))
    (linked t nd allow (board 662) (board 540) (board 1234) (board 728))
    (linked t nd allow (board 662) (board 728) (board 1234) (board 540))
    (linked t nd allow (board 662) (board 540) (board 1234) (board 1608))
    (linked t nd allow (board 662) (board 1608) (board 1234) (board 540))
    (linked t nd allow (board 662) (board 600) (board 1234) (board 728))
    (linked t nd allow (board 662) (board 728) (board 1234) (board 600))
    (linked t nd allow (board 662) (board 600) (board 1234) (board 1608))
    (linked t nd allow (board 662) (board 1608) (board 1234) (board 600))
    (linked t nd allow (board 662) (board 710) (board 1234) (board 1608))
    (linked t nd allow (board 662) (board 1608) (board 1234) (board 710))
    (linked t nd allow (board 662) (board 728) (board 1234) (board 1608))
    (linked t nd allow (board 662) (board 1608) (board 1234) (board 728))

end Choice805.Orbit
