import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.GetD
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace PEqualNP.Outside.L_lib_26053_aux

namespace PrivateMatch
abbrev Word := BitVec 64
abbrev Vec := Fin 64 → ZMod 2

def vec (w : Word) : Vec := fun i => if w.getLsbD i.val then 1 else 0

theorem vec_zero : vec 0 = 0 := by funext i; simp [vec]
theorem vec_xor (u v : Word) : vec (u ^^^ v) = vec u + vec v := by
  funext i
  simp only [vec,Pi.add_apply,BitVec.getLsbD_xor]
  cases u.getLsbD i.val <;> cases v.getLsbD i.val <;> decide

def Matching (k : Nat) (domain : Word) (rows : List Word) := ∃ (p : Fin k → Fin 64) (r : Fin k → Word),
  (∀ i, domain.getLsbD (p i).val = true) ∧ (∀ i, r i ∈ rows) ∧
  (∀ i j, (r i).getLsbD (p j).val = decide (i=j))

def reduce (bs : List Word) (w : Word) : Word :=
  bs.foldl (fun x y => if (x ^^^ y).toNat < x.toNat then x ^^^ y else x) w

theorem reconstruct (S : Submodule (ZMod 2) Vec) (bs : List Word) (w : Word)
    (pool : ∀ b ∈ bs, vec b ∈ S) (last : vec (reduce bs w) ∈ S) : vec w ∈ S := by
  induction bs generalizing w with
  | nil => exact last
  | cons b bs ih =>
    let x := if (w ^^^ b).toNat < w.toNat then w ^^^ b else w
    have rem := ih x (fun y hy => pool y (List.mem_cons_of_mem _ hy)) last
    dsimp [x] at rem
    split at rem
    · have joined := S.add_mem rem (pool b (by simp))
      rwa [← vec_xor,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero] at joined
    · exact rem

theorem rank_cut {k : Nat} (D : Word) (rs bs : List Word)
    (fit : ∀ r ∈ rs, reduce bs (r &&& D) = 0)
    (small : bs.length < k) : ¬ Matching k D rs := by
  classical
  rintro ⟨p,r,dom,rows,hits⟩
  let vals : Fin bs.length → Vec := fun i => vec bs[i]
  let space := Submodule.span (ZMod 2) (Set.range vals)
  have inside (i : Fin k) : vec (r i &&& D) ∈ space := by
    apply reconstruct space bs _
    · intro b hb
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hb
      exact Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩
    · rw [fit _ (rows i),vec_zero]
      exact space.zero_mem
  let chosen : Fin k → space := fun i => ⟨_,inside i⟩
  have ident (i j : Fin k) : (chosen i).val (p j) = if i = j then 1 else 0 := by
    change vec (r i &&& D) (p j) = _
    simp only [vec,BitVec.getLsbD_and,hits,dom,Bool.and_true,decide_eq_true_eq]
  have lin : LinearIndependent (ZMod 2) chosen := by
    apply Fintype.linearIndependent_iff.mpr
    intro g sum i
    have h := congrArg (fun x : space => x.val (p i)) sum
    simpa [Submodule.coe_sum,Finset.sum_apply,Pi.smul_apply,ident,Finset.sum_ite_eq',mul_ite] using h
  have lower := lin.fintype_card_le_finrank
  have bound := finrank_range_le_card (R:=ZMod 2) vals
  change Module.finrank (ZMod 2) space ≤ _ at bound
  simp only [Fintype.card_fin] at lower bound
  omega

end PrivateMatch

namespace PrivateMatch.Packing
abbrev Point := Fin 64
def bit (w : Word) (p : Point) := w.getLsbD p.val


def Possible (k : Nat) (D : Word) (A : List Word) (W : List (List Word))
    (allowed : Point → Word := fun _ => BitVec.allOnes 64) : Prop :=
  ∃ S : Finset Point, S.card = k ∧ (∀ p ∈ S, bit D p = true) ∧
    (∀ p ∈ S, ∃ r ∈ A, ∀ q ∈ S, bit r q = decide (p=q)) ∧
    (∀ group ∈ W, ∃ r ∈ group, ∀ q ∈ S, bit r q = false) ∧
    (∀ p ∈ S, ∀ q ∈ S, p ≠ q → bit (allowed p) q = true)

theorem to_matching {k D A W B} (h : Possible k D A W B) : Matching k D A := by
  classical
  obtain ⟨S,hcard,dom,rows,_,_⟩ := h
  let e : Fin k ≃ S := Fintype.equivOfCardEq (by simpa using hcard.symm)
  choose r member id using fun i : Fin k => rows (e i).val (e i).property
  refine ⟨fun i => (e i).val,r,fun i => dom _ (e i).property,member,?_⟩
  intro i j
  simpa only [bit,Subtype.val_inj,e.injective.eq_iff] using id i _ (e j).property

theorem from_matching {k D A} (h : Matching k D A) : Possible k D A [] := by
  classical
  obtain ⟨p,r,dom,rows,hits⟩ := h
  have inj : Function.Injective p := by
    intro i j eq
    have hi := hits i i
    rw [eq,hits] at hi
    simpa using hi
  refine ⟨Finset.univ.image p,by simp [Finset.card_image_of_injective _ inj],?_,?_,by simp,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact dom i
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    refine ⟨r i,rows i,?_⟩
    intro y hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    simpa [bit,inj.eq_iff] using hits i j
  · intro x hx y hy ne
    exact (by decide +kernel : ∀ j : Point, bit (BitVec.allOnes 64) j = true) y

def unionRows : List Word → Word := List.foldr (· ||| ·) 0
theorem union_hit (rs : List Word) (p : Point) :
    bit (unionRows rs) p = true ↔ ∃ r ∈ rs, bit r p = true := by
  induction rs with
  | nil => simp [unionRows,bit]
  | cons r rs ih =>
    change (r ||| unionRows rs).getLsbD p.val = true ↔ _
    rw [BitVec.getLsbD_or,Bool.or_eq_true]
    change (bit r p = true ∨ bit (unionRows rs) p = true) ↔ _
    rw [ih]
    simp

def freeMask : List (List Word) → Word
  | [] => BitVec.allOnes 64
  | g::gs => unionRows (g.map (fun r => ~~~r)) &&& freeMask gs

theorem all_ones (p : Point) : bit (BitVec.allOnes 64) p = true := by
  exact (by decide +kernel : ∀ j : Point, bit (BitVec.allOnes 64) j = true) p

theorem complement (r : Word) (p : Point) : bit (~~~r) p = !bit r p := by
  simp [bit,p.isLt]

theorem free_hit (gs : List (List Word)) (p : Point)
    (ok : ∀ g ∈ gs, ∃ r ∈ g, bit r p = false) : bit (freeMask gs) p = true := by
  induction gs with
  | nil => exact all_ones _
  | cons g gs ih =>
    obtain ⟨r,hr,hz⟩ := ok g (by simp)
    have pos := (union_hit (g.map (fun x => ~~~x)) p).mpr
      ⟨~~~r,List.mem_map.mpr ⟨r,hr,rfl⟩,by rw [complement,hz]; rfl⟩
    change ((unionRows _ &&& freeMask gs).getLsbD p.val = true)
    rw [BitVec.getLsbD_and,Bool.and_eq_true]
    exact ⟨pos,ih (fun g hg => ok g (List.mem_cons_of_mem _ hg))⟩

def narrow (D : Word) (A : List Word) (W : List (List Word)) :=
  D &&& unionRows A &&& freeMask W

theorem normalize {k D A W B} (h : Possible k D A W B) : Possible k (narrow D A W) A W B := by
  obtain ⟨S,n,dom,rows,groups,sep⟩ := h
  refine ⟨S,n,?_,rows,groups,sep⟩
  intro p hp
  obtain ⟨r,hr,hb⟩ := rows p hp
  have ha := (union_hit A p).mpr ⟨r,hr,by simpa using hb p hp⟩
  have hw := free_hit W p (fun g hg => by
    obtain ⟨z,hz,zero⟩ := groups g hg
    exact ⟨z,hz,zero p hp⟩)
  simp only [bit,narrow,BitVec.getLsbD_and,Bool.and_eq_true]
  exact ⟨⟨dom p hp,ha⟩,hw⟩

end PrivateMatch.Packing

namespace PrivateMatch.Packing
def dropPoint (D : Word) (v : Point) := D &&& ~~~((1 : Word) <<< v.val)
def avoid (v : Point) (A : List Word) := A.filter (fun r => !bit r v)
def own (v : Point) (A : List Word) := A.filter (fun r => bit r v)

theorem omit_spec : ∀ v q : Point, bit ((1 : Word) <<< v.val) q = decide (v=q) := by decide +kernel
theorem omits (D : Word) (v q : Point) (good : bit D q = true) (ne : v ≠ q) :
    bit (dropPoint D v) q = true := by
  change (D &&& _).getLsbD q.val = true
  rw [BitVec.getLsbD_and,Bool.and_eq_true]
  exact ⟨good,by change bit (~~~_) q = true; rw [complement,omit_spec]; simp [ne]⟩

theorem avoided {v : Point} {r : Word} {A : List Word} (hr : r ∈ A) (zero : bit r v = false) :
    r ∈ avoid v A := by simp [avoid,hr,zero]

theorem branch {k D A W B} (v : Point) (h : Possible (k+1) D A W B) :
    Possible k (dropPoint D v &&& B v) (avoid v A) (own v A :: W.map (avoid v)) B ∨
    Possible (k+1) (dropPoint D v) A W B := by
  classical
  obtain ⟨S,n,dom,rows,groups,sep⟩ := h
  by_cases hv : v ∈ S
  · left
    refine ⟨S.erase v,by rw [Finset.card_erase_of_mem hv,n]; omega,?_,?_,?_,?_⟩
    · intro q hq
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
      change (dropPoint D v &&& B v).getLsbD q.val = true
      rw [BitVec.getLsbD_and,Bool.and_eq_true]
      exact ⟨omits _ _ _ (dom q mem) ne.symm,sep v hv q mem ne.symm⟩
    · intro p hp
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hp
      obtain ⟨r,hr,hp⟩ := rows p mem
      exact ⟨r,avoided hr (by simpa [ne] using hp v hv),fun q hq => hp q (Finset.mem_of_mem_erase hq)⟩
    · intro g hg
      rcases List.mem_cons.mp hg with eq|before
      · subst g
        obtain ⟨r,hr,hv'⟩ := rows v hv
        refine ⟨r,List.mem_filter.mpr ⟨hr,by simpa using hv' v hv⟩,?_⟩
        intro q hq
        obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
        simpa [ne.symm] using hv' q mem
      · obtain ⟨old,ho,rfl⟩ := List.mem_map.mp before
        obtain ⟨r,hr,zero⟩ := groups old ho
        exact ⟨r,avoided hr (zero v hv),fun q hq => zero q (Finset.mem_of_mem_erase hq)⟩
    · intro p hp q hq ne
      exact sep _ (Finset.mem_of_mem_erase hp) _ (Finset.mem_of_mem_erase hq) ne
  · right
    refine ⟨S,n,?_,rows,groups,sep⟩
    intro q hq
    exact omits _ _ _ (dom q hq) (fun eq => hv (eq ▸ hq))

def count (D : Word) : Nat := ((Finset.univ : Finset Point).filter (fun q => bit D q = true)).card
theorem small {k D A W B} (lt : count D < k) : ¬ Possible k D A W B := by
  rintro ⟨S,n,dom,_,_,_⟩
  have incl : S ⊆ (Finset.univ : Finset Point).filter (fun q => bit D q = true) :=
    fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _,dom q hq⟩
  have bound := Finset.card_le_card incl
  change S.card ≤ count D at bound
  omega

theorem rank {k D A W B} (bs : List Word) (h : ∀ r ∈ A, reduce bs (r &&& D) = 0)
    (lt : bs.length < k) : ¬Possible k D A W B :=
  fun yes => rank_cut D A bs h lt (to_matching yes)

end PrivateMatch.Packing

namespace PrivateMatch.Replay
def ins (z : Word) : List Word → List Word
  | [] => [z]
  | y :: ys => if y.toNat < z.toNat then z :: y :: ys else y :: ins z ys

theorem mem_ins (z r : Word) (bs : List Word) : r ∈ ins z bs ↔ r = z ∨ r ∈ bs := by
  induction bs with
  | nil => simp [ins]
  | cons y ys ih =>
    simp only [ins]
    split <;> simp [ih,or_left_comm]

def grow (bs : List Word) (x : Word) :=
  let z := reduce bs x
  if z = 0 then bs else ins z bs

theorem incl (bs : List Word) (x : Word) : bs ⊆ grow bs x := by
  intro r hr
  simp only [grow]
  split
  · exact hr
  · exact (mem_ins _ _ bs).mpr (Or.inr hr)

theorem step (M : Submodule (ZMod 2) Vec) (bs : List Word) (x : Word)
    (ok : ∀ r ∈ grow bs x, vec r ∈ M) : vec x ∈ M := by
  apply reconstruct M bs x (fun r hr => ok r (incl bs x hr))
  by_cases h : reduce bs x = 0
  · rw [h,vec_zero]
    exact M.zero_mem
  · apply ok
    unfold grow
    rw [if_neg h]
    exact (mem_ins _ _ bs).mpr (Or.inl rfl)

def build (D : Word) (A : List Word) (bs : List Word := []) :=
  A.foldl (fun sofar r => grow sofar (r &&& D)) bs

theorem preserved (D : Word) (A : List Word) (bs : List Word) : bs ⊆ build D A bs := by
  induction A generalizing bs with
  | nil => exact fun x h => h
  | cons r rs ih => exact List.Subset.trans (incl bs (r &&& D)) (ih _)

theorem cover (D : Word) (A : List Word) (bs : List Word) (M : Submodule (ZMod 2) Vec)
    (ok : ∀ r ∈ build D A bs, vec r ∈ M) : ∀ r ∈ A, vec (r &&& D) ∈ M := by
  induction A generalizing bs with
  | nil => simp
  | cons r rs ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hm
    · exact step M bs _ (fun b hb => ok _ (preserved D rs _ hb))
    · exact ih _ ok z hm

theorem bound {k : Nat} (D : Word) (A : List Word)
    (small : (build D A).length < k) : ¬Matching k D A := by
  classical
  rintro ⟨p,r,dom,rows,hits⟩
  let bs := build D A
  let vals : Fin bs.length → Vec := fun i => vec bs[i]
  let space := Submodule.span (ZMod 2) (Set.range vals)
  have inside (i : Fin k) : vec (r i &&& D) ∈ space := by
    apply cover D A [] space _ (r i) (rows i)
    intro b hb
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hb
    exact Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩
  let chosen : Fin k → space := fun i => ⟨_,inside i⟩
  have ident (i j : Fin k) : (chosen i).val (p j) = if i = j then 1 else 0 := by
    change vec (r i &&& D) (p j) = _
    simp only [vec,BitVec.getLsbD_and,hits,dom,Bool.and_true,decide_eq_true_eq]
  have lin : LinearIndependent (ZMod 2) chosen := by
    apply Fintype.linearIndependent_iff.mpr
    intro g sum i
    have h := congrArg (fun x : space => x.val (p i)) sum
    simpa [Submodule.coe_sum,Finset.sum_apply,Pi.smul_apply,ident,Finset.sum_ite_eq',mul_ite] using h
  have lower := lin.fintype_card_le_finrank
  have upper := finrank_range_le_card (R:=ZMod 2) vals
  change Module.finrank (ZMod 2) space ≤ _ at upper
  simp only [Fintype.card_fin] at lower upper
  change bs.length < k at small
  omega
end PrivateMatch.Replay

namespace PrivateMatch.Replay
open Packing

def nib (n : Nat) := (0x8da691691448 >>> (3*n)) % 8
def byte (b : BitVec 8) := nib (Nat.mod b.toNat 16) + nib (Nat.div b.toNat 16)

theorem byteExact : ∀ b : BitVec 8, byte b = ∑ i : Fin 8, (if b.getLsbD i.val then 1 else 0) := by decide +kernel

def quickCount (w : Word) : Nat := byte (w.extractLsb' 0 8) + byte (w.extractLsb' 8 8) + byte (w.extractLsb' 16 8) + byte (w.extractLsb' 24 8) + byte (w.extractLsb' 32 8) + byte (w.extractLsb' 40 8) + byte (w.extractLsb' 48 8) + byte (w.extractLsb' 56 8)

set_option maxHeartbeats 1300000 in
theorem quickExact (w : Word) : quickCount w = count w := by
  let f (p : Point) : Nat := if bit w p then 1 else 0
  let g (i : Fin 8) := byte (w.extractLsb' (8*i.val) 8)
  have splitByte (i : Fin 8) : g i = ∑ j : Fin 8, f (finProdFinEquiv (i,j)) := by
    rw [show g i=byte (w.extractLsb' (8*i.val) 8) from rfl,byteExact]
    apply Finset.sum_congr rfl
    intro j _
    simp [f,bit,BitVec.getLsbD_extractLsb',j.isLt,finProdFinEquiv,Nat.add_comm] <;> rfl
  have total : (∑ i : Fin 8, g i) = ∑ p : Point, f p := by
    simp_rw [splitByte]
    rw [← Fintype.sum_prod_type']
    exact (finProdFinEquiv (m:=8) (n:=8)).sum_comp f
  rw [count,Finset.card_filter]
  change quickCount w = ∑ p : Point, f p
  rw [←total]
  simp [quickCount,g,Fin.sum_univ_succ,Nat.add_assoc]

end PrivateMatch.Replay

namespace PrivateMatch.Replay
open Packing
inductive Trace
  | leaf
  | fork (p : Point) (take skip : Trace)

def valid (B : Point → Word) : Trace → Nat → Word → List Word → List (List Word) → Bool
  | .leaf,k,D,A,W =>
    let X := narrow D A W
    decide (quickCount X < k) || decide ((build X A).length < k)
  | .fork _ _ _,0,_,_,_ => false
  | .fork v yes no,k+1,D,A,W =>
    let R := dropPoint (narrow D A W) v
    valid B yes k (R &&& B v) (avoid v A) (own v A :: W.map (avoid v)) &&
    valid B no (k+1) R A W

theorem sound (t : Trace) {k D A W B} (h : valid B t k D A W = true) : ¬Possible k D A W B := by
  intro hh
  induction t generalizing k D A W with
  | leaf =>
    simp only [valid,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with short|rk
    · rw [quickExact] at short
      exact small short (normalize hh)
    · exact bound _ _ rk (to_matching (normalize hh))
  | fork v yes no iy ino =>
    cases k with
    | zero => cases h
    | succ k =>
      simp only [valid,Bool.and_eq_true] at h
      rcases branch v (normalize hh) with pos|neg
      · exact iy h.1 pos
      · exact ino h.2 neg
end PrivateMatch.Replay

namespace PrivateMatch.Replay
open Packing

theorem fork_no {k D A W B} (v : Point)
    (yes : ¬Possible k (dropPoint (narrow D A W) v &&& B v)
      (avoid v A) (own v A :: W.map (avoid v)) B)
    (no : ¬Possible (k+1) (dropPoint (narrow D A W) v) A W B) :
    ¬ Possible (k+1) D A W B := by
  intro h
  exact (branch v (normalize h)).elim yes no

end PrivateMatch.Replay

namespace PrivateMatch.Replay
open Packing

structure State where
  need : Nat
  domain : Word
  pool : List Word
  groups : List (List Word)

def Good (B : Point → Word) (s : State) := Possible s.need s.domain s.pool s.groups B
def inner (s : State) := narrow s.domain s.pool s.groups
def yes (B : Point → Word) (s : State) (v : Point) : State :=
  ⟨s.need-1,dropPoint (inner s) v &&& B v,avoid v s.pool,own v s.pool :: s.groups.map (avoid v)⟩
def no (s : State) (O : Word) : State := ⟨s.need,inner s &&& ~~~O,s.pool,s.groups⟩
def single (v : Point) : Word := (1 : Word) <<< v.val

theorem divide (B : Point → Word) (s : State) (v : Point) (pos : 0<s.need)
    (p : ¬Good B (yes B s v)) (q : ¬Good B (no s (single v))) : ¬Good B s := by
  rcases s with ⟨n,D,A,W⟩
  cases n with
  | zero => exact False.elim (by exact Nat.not_lt_zero _ pos)
  | succ k => exact fork_no v p q


def parse (tokens : List Nat) : List Trace :=
  tokens.foldl (fun stack n => if n=0 then .leaf::stack else
    match stack with
    | neg::pos::tail => Trace.fork (Fin.ofNat 64 (n-1)) pos neg :: tail
    | _ => []) []

def verify (B : Point → Word) (s : State) (xs : List Nat) : Bool :=
  match parse xs with
  | [t] => valid B t s.need s.domain s.pool s.groups
  | _ => false

theorem packet (B : Point → Word) (s : State) (xs : List Nat) (ok : verify B s xs = true) : ¬Good B s := by
  unfold verify at ok
  split at ok
  · exact sound _ ok
  · cases ok

def inflate (xs : List Nat) : List Nat := xs.flatMap fun n => if n≥65 then List.replicate (n-64) 0 else [n]
end PrivateMatch.Replay

namespace PrivateMatch.Geometry
open Packing

abbrev Cut := BitVec 6
def point (x : Cut) : Point := ⟨x.toNat,x.isLt⟩
def word (p : Point) : Cut := BitVec.ofFin p

theorem inv (p : Point) : point (word p) = p := rfl

def weight (w : Cut) : Nat := ((Finset.univ : Finset (Fin 7)).filter (fun i => w.toNat.testBit i.val = true)).card
def norm (w : Cut) : Nat := min (weight w) (7-weight w)
def dist (p q : Point) := norm (word p ^^^ word q)
def offset : Fin 8 → Cut := ![0,1,2,4,8,16,32,63]

theorem offset_injective : Function.Injective offset := by
  change ∀ ⦃a b : Fin 8⦄, offset a = offset b → a=b
  decide +kernel

theorem small_offset : ∀ a b, norm (offset a ^^^ offset b) ≤ 2 := by decide +kernel
theorem meet {p q a b : Cut} (h : p ^^^ a = q ^^^ b) : p ^^^ q = a ^^^ b := by
  have e : p = (q ^^^ b) ^^^ a := by
    rw [← h,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]
  rw [e]
  calc
    q ^^^ b ^^^ a ^^^ q = (q ^^^ q) ^^^ (a ^^^ b) := by ac_rfl
    _ = _ := by rw [BitVec.xor_self,BitVec.zero_xor]


theorem close_pair {m : Nat} (n : 8 < m) (p : Fin m → Point) :
    ∃ i j, i ≠ j ∧ dist (p i) (p j) ≤ 2 := by
  classical
  by_contra! no
  let f : Fin m × Fin 8 → Point := fun u => point (word (p u.1) ^^^ offset u.2)
  have inj : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ eq
    have e : word (p i) ^^^ offset a = word (p j) ^^^ offset b :=
      congrArg word eq
    have d : dist (p i) (p j) ≤ 2 := by
      unfold dist
      rw [meet e]
      exact small_offset _ _
    have ij : i=j := by by_contra ne; exact (not_le_of_gt (no i j ne)) d
    subst j
    have ab : offset a = offset b := by
      simpa only [← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor] using
        congrArg (fun z => word (p i) ^^^ z) e
    exact Prod.ext rfl (offset_injective ab)
  have bound := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_prod,Fintype.card_fin] at bound
  omega

end PrivateMatch.Geometry

namespace NAEWitness

def finite (F : List (List Nat)) (A : Fin 7 → Bool) (c : Nat) : Prop :=
  ∃ i : Fin (F.getD c []).length, ∃ j : Fin (F.getD c []).length,
    let x := (F.getD c []).getD i 0
    let y := (F.getD c []).getD j 0
    (A (Fin.ofNat 7 (x/2)) != (x%2==1)) ≠ (A (Fin.ofNat 7 (y/2)) != (y%2==1))

instance (F : List (List Nat)) (A : Fin 7 → Bool) (c : Nat) : Decidable (finite F A c) := by
  unfold finite
  infer_instance

def value (F : List (List Nat)) (A : Nat → Bool) (c : Nat) : Prop :=
  ∃ i : Nat, i < (F.getD c []).length ∧ ∃ j : Nat, j < (F.getD c []).length ∧
    let x := (F.getD c []).getD i 0
    let y := (F.getD c []).getD j 0
    (A (x/2) != (x%2==1)) ≠ (A (y/2) != (y%2==1))

theorem bridge {F : List (List Nat)} {A : Nat → Bool} {c : Nat}
    (bound : ∀ j : Fin (F.getD c []).length, (F.getD c []).getD j 0 / 2 < 7) :
    value F A c ↔ finite F (fun i => A i.val) c := by
  constructor
  · rintro ⟨i,hi,j,hj,diff⟩
    refine ⟨⟨i,hi⟩,⟨j,hj⟩,?_⟩
    simpa only [Fin.ofNat,Nat.mod_eq_of_lt (bound ⟨i,hi⟩),
      Nat.mod_eq_of_lt (bound ⟨j,hj⟩)] using diff
  · rintro ⟨i,j,diff⟩
    refine ⟨i.val,i.isLt,j.val,j.isLt,?_⟩
    simpa only [Fin.ofNat,Nat.mod_eq_of_lt (bound i),
      Nat.mod_eq_of_lt (bound j)] using diff

def assign (b : BitVec 7) (i : Fin 7) := b.getLsbD i.val

theorem encode (A : Fin 7 → Bool) : ∃ v : BitVec 7, ∀ j, assign v j = A j := by
  let num : BitVec 7 := (BitVec.ofBoolListLE (List.ofFn A)).cast (by simp)
  refine ⟨num,?_⟩
  intro j
  rw [assign,show num = _ from rfl,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem _ _ (by simpa using j.isLt)]
  fin_cases j <;> rfl

end NAEWitness

namespace NAEWitness.Reflect
def read (A : Nat → Bool) (x : Nat) := A (x/2) != (x%2==1)

def mixed (A : Nat → Bool) (C : List Nat) : Prop := ∃ p : Nat, p < C.length ∧
  ∃ q : Nat, q < C.length ∧ read A (C.getD p 0) ≠ read A (C.getD q 0)

theorem pair_shape {A u v} : ¬ mixed A [u,v] ↔ read A u = read A v := by
  constructor
  · exact fun h => Classical.byContradiction fun ne => h ⟨0,by simp,1,by simp,ne⟩
  · rintro same ⟨p,hp,q,hq,diff⟩
    change p < 2 at hp
    change q < 2 at hq
    interval_cases p <;> interval_cases q <;> simp_all

theorem triple_shape {A u v w} : ¬ mixed A [u,v,w] ↔ read A u = read A v ∧ read A v = read A w := by
  constructor
  · intro h
    exact ⟨Classical.byContradiction fun ne => h ⟨0,by simp,1,by simp,ne⟩,
      Classical.byContradiction fun ne => h ⟨1,by simp,2,by simp,ne⟩⟩
  · rintro ⟨same,also⟩ ⟨p,hp,q,hq,diff⟩
    change p < 3 at hp
    change q < 3 at hq
    interval_cases p <;> interval_cases q <;> simp_all

def triple (C : List Nat) : List Nat := [C.getD 0 0,C.getD 1 0,C.getD (C.length-1) 0]

theorem normalize_shape (A : Nat → Bool) (C : List Nat) (h : C.length = 2 ∨ C.length = 3) :
    mixed A C ↔ mixed A (triple C) := by
  match C with
  | [a,b] =>
    apply not_iff_not.mp
    simpa [triple] using (pair_shape (A:=A) (u:=a) (v:=b)).trans
      (show read A a = read A b ↔ ¬mixed A [a,b,b] from by rw [triple_shape]; simp)
  | [a,b,c] => rfl
  | [] | [_] | _ :: _ :: _ :: _ :: _ => simp at h

def normalize (A : Nat → Bool) (i : Nat) := A i != A 6

theorem norm_read (A : Nat → Bool) (x : Nat) : read (normalize A) x = (read A x != A 6) := by
  simp only [read,normalize]
  cases A (x/2) <;> cases A 6 <;> cases (x%2==1) <;> rfl

theorem norm_mixed (A : Nat → Bool) (C : List Nat) : mixed (normalize A) C ↔ mixed A C := by
  unfold mixed
  simp only [norm_read]
  cases h : A 6 <;> simp

noncomputable def encode6 (A : Nat → Bool) : BitVec 6 :=
  (BitVec.ofBoolListLE (List.ofFn (fun j : Fin 6 => normalize A j.val))).cast (by simp)

theorem read6 (A : Nat → Bool) {i : Nat} (hi : i < 7) :
    (encode6 A).toNat.testBit i = normalize A i := by
  by_cases small : i < 6
  · change (encode6 A).getLsbD i = _
    rw [encode6,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem _ _ (by simpa using small)]
    exact List.getElem_ofFn _
  · have eq : i = 6 := by omega
    subst i
    change (encode6 A).getLsbD 6 = normalize A 6
    simp [BitVec.getLsbD_of_ge,normalize]

theorem point_mixed (A : Nat → Bool) (C : List Nat) (small : ∀ p, p < C.length → C.getD p 0 / 2 < 7) :
    mixed (fun i => (encode6 A).toNat.testBit i) C ↔ mixed A C := by
  rw [← norm_mixed A C]
  unfold mixed read
  constructor <;> rintro ⟨i,hi,j,hj,diff⟩ <;> refine ⟨i,hi,j,hj,?_⟩
  · simpa only [read6 A (small i hi),read6 A (small j hj)] using diff
  · simpa only [read6 A (small i hi),read6 A (small j hj)] using diff

theorem extract {F : List (List Nat)} (wide : 17 ≤ F.length)
    (well : ∀ c, c < F.length → ∀ p, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < 7)
    (unsat : ¬ ∃ A : Nat → Bool, ∀ c, c < F.length → mixed A (F.getD c []))
    (minimal : ∀ c, c < F.length → ∃ A : Nat → Bool, ∀ d, d < F.length → d ≠ c → mixed A (F.getD d [])) :
    ∃ cuts : Fin 17 → BitVec 6, ∀ i j : Fin 17,
      (¬ mixed (fun x => (cuts j).toNat.testBit x) (F.getD i.val [])) ↔ i=j := by
  classical
  have within (i : Fin 17) : i.val < F.length := by omega
  choose test good using fun i : Fin 17 => minimal i.val (within i)
  refine ⟨fun j => encode6 (test j),?_⟩
  intro i j
  rw [point_mixed _ _ (well i (within i))]
  constructor
  · intro bad
    by_contra diff
    exact bad (good j i (within i) (fun eq => diff (Fin.ext eq)))
  · rintro rfl goodSelf
    apply unsat
    refine ⟨test i,fun d hd => ?_⟩
    by_cases eq : d = i.val
    · exact eq ▸ goodSelf
    · exact good i d hd eq

end NAEWitness.Reflect

namespace PrivateMatch.Actual
open NAEWitness.Reflect
def words : List Word := [0x9999999999999999,0x6666666666666666,0xa5a5a5a5a5a5a5a5,0x5a5a5a5a5a5a5a5a,0xaa55aa55aa55aa55,0x55aa55aa55aa55aa,0xaaaa5555aaaa5555,0x5555aaaa5555aaaa,0xaaaaaaaa55555555,0x55555555aaaaaaaa,0x5555555555555555,0xaaaaaaaaaaaaaaaa,0xc3c3c3c3c3c3c3c3,0x3c3c3c3c3c3c3c3c,0xcc33cc33cc33cc33,0x33cc33cc33cc33cc,0xcccc3333cccc3333,0x3333cccc3333cccc,0xcccccccc33333333,0x33333333cccccccc,0x3333333333333333,0xcccccccccccccccc,0xf00ff00ff00ff00f,0xff00ff00ff00ff0,0xf0f00f0ff0f00f0f,0xf0ff0f00f0ff0f0,0xf0f0f0f00f0f0f0f,0xf0f0f0ff0f0f0f0,0xf0f0f0f0f0f0f0f,0xf0f0f0f0f0f0f0f0,0xff0000ffff0000ff,0xffff0000ffff00,0xff00ff0000ff00ff,0xff00ffff00ff00,0xff00ff00ff00ff,0xff00ff00ff00ff00,0xffff00000000ffff,0xffffffff0000,0xffff0000ffff,0xffff0000ffff0000,0xffffffff,0xffffffff00000000,0x8181818181818181,0x2424242424242424,0x1818181818181818,0x4242424242424242,0x8811881188118811,0x2244224422442244,0x1188118811881188,0x4422442244224422,0x8888111188881111,0x2222444422224444,0x1111888811118888,0x4444222244442222,0x8888888811111111,0x2222222244444444,0x1111111188888888,0x4444444422222222,0x1111111111111111,0x4444444444444444,0x8888888888888888,0x2222222222222222,0xa005a005a005a005,0xa500a500a500a50,0x5a005a005a005a0,0x500a500a500a500a,0xa0a00505a0a00505,0xa0a50500a0a5050,0x505a0a00505a0a0,0x50500a0a50500a0a,0xa0a0a0a005050505,0xa0a0a0a50505050,0x5050505a0a0a0a0,0x505050500a0a0a0a,0x505050505050505,0x5050505050505050,0xa0a0a0a0a0a0a0a0,0xa0a0a0a0a0a0a0a,0xaa000055aa000055,0xaa550000aa5500,0x55aa000055aa00,0x550000aa550000aa,0xaa00aa0000550055,0xaa00aa55005500,0x550055aa00aa00,0x5500550000aa00aa,0x55005500550055,0x5500550055005500,0xaa00aa00aa00aa00,0xaa00aa00aa00aa,0xaaaa000000005555,0xaaaa55550000,0x5555aaaa0000,0x555500000000aaaa,0x555500005555,0x5555000055550000,0xaaaa0000aaaa0000,0xaaaa0000aaaa,0x55555555,0x5555555500000000,0xaaaaaaaa00000000,0xaaaaaaaa,0xc003c003c003c003,0xc300c300c300c30,0x3c003c003c003c0,0x300c300c300c300c,0xc0c00303c0c00303,0xc0c30300c0c3030,0x303c0c00303c0c0,0x30300c0c30300c0c,0xc0c0c0c003030303,0xc0c0c0c30303030,0x3030303c0c0c0c0,0x303030300c0c0c0c,0x303030303030303,0x3030303030303030,0xc0c0c0c0c0c0c0c0,0xc0c0c0c0c0c0c0c,0xcc000033cc000033,0xcc330000cc3300,0x33cc000033cc00,0x330000cc330000cc,0xcc00cc0000330033,0xcc00cc33003300,0x330033cc00cc00,0x3300330000cc00cc,0x33003300330033,0x3300330033003300,0xcc00cc00cc00cc00,0xcc00cc00cc00cc,0xcccc000000003333,0xcccc33330000,0x3333cccc0000,0x333300000000cccc,0x333300003333,0x3333000033330000,0xcccc0000cccc0000,0xcccc0000cccc,0x33333333,0x3333333300000000,0xcccccccc00000000,0xcccccccc,0xf000000ff000000f,0xf00f0000f00f00,0xff000000ff000,0xf0000f00f0000f0,0xf000f000000f000f,0xf000f00f000f00,0xf000ff000f000,0xf000f0000f000f0,0xf000f000f000f,0xf000f000f000f00,0xf000f000f000f000,0xf000f000f000f0,0xf0f0000000000f0f,0xf0f00f0f0000,0xf0ff0f00000,0xf0f00000000f0f0,0xf0f00000f0f,0xf0f00000f0f0000,0xf0f00000f0f00000,0xf0f00000f0f0,0xf0f0f0f,0xf0f0f0f00000000,0xf0f0f0f000000000,0xf0f0f0f0,0xff000000000000ff,0xff0000ff0000,0xffff000000,0xff00000000ff00,0xff000000ff,0xff000000ff0000,0xff000000ff000000,0xff000000ff00,0xff00ff,0xff00ff00000000,0xff00ff0000000000,0xff00ff00,0xffff,0xffff00000000,0xffff000000000000,0xffff0000,0x0,0xffffffffffffffff]
def litMask : Fin 14 → Word := ![0xaaaaaaaaaaaaaaaa,0x5555555555555555,0xcccccccccccccccc,0x3333333333333333,0xf0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f,0xff00ff00ff00ff00,0xff00ff00ff00ff,0xffff0000ffff0000,0xffff0000ffff,0xffffffff00000000,0xffffffff,0x0,0xffffffffffffffff]
def row (a b c : Fin 14) : Word := ~~~ ((litMask a ^^^ litMask b) ||| (litMask a ^^^ litMask c))

theorem literal : ∀ (x : Fin 14) (v : Fin 64),
    (litMask x).getLsbD v.val = read (fun j => v.val.testBit j) x.val := by decide +kernel
theorem valid (a b c : Fin 14) (v : Fin 64) :
    (row a b c).getLsbD v.val = true ↔
      read (fun j => v.val.testBit j) a = read (fun j => v.val.testBit j) b ∧
      read (fun j => v.val.testBit j) b = read (fun j => v.val.testBit j) c := by
  simp only [row,BitVec.getLsbD_not,BitVec.getLsbD_or,BitVec.getLsbD_xor,literal,v.isLt,decide_true,Bool.true_and]
  cases read (fun j => v.val.testBit j) a <;> cases read (fun j => v.val.testBit j) b <;>
    cases read (fun j => v.val.testBit j) c <;> decide

theorem present0 : ∀ b c : Fin 14, row 0 b c ∈ words := by decide +kernel
theorem present1 : ∀ b c : Fin 14, row 1 b c ∈ words := by decide +kernel
theorem present2 : ∀ b c : Fin 14, row 2 b c ∈ words := by decide +kernel
theorem present3 : ∀ b c : Fin 14, row 3 b c ∈ words := by decide +kernel
theorem present4 : ∀ b c : Fin 14, row 4 b c ∈ words := by decide +kernel
theorem present5 : ∀ b c : Fin 14, row 5 b c ∈ words := by decide +kernel
theorem present6 : ∀ b c : Fin 14, row 6 b c ∈ words := by decide +kernel
theorem present7 : ∀ b c : Fin 14, row 7 b c ∈ words := by decide +kernel
theorem present8 : ∀ b c : Fin 14, row 8 b c ∈ words := by decide +kernel
theorem present9 : ∀ b c : Fin 14, row 9 b c ∈ words := by decide +kernel
theorem present10 : ∀ b c : Fin 14, row 10 b c ∈ words := by decide +kernel
theorem present11 : ∀ b c : Fin 14, row 11 b c ∈ words := by decide +kernel
theorem present12 : ∀ b c : Fin 14, row 12 b c ∈ words := by decide +kernel
theorem present13 : ∀ b c : Fin 14, row 13 b c ∈ words := by decide +kernel
theorem present (a b c : Fin 14) : row a b c ∈ words := by
  fin_cases a
  · exact present0 b c
  · exact present1 b c
  · exact present2 b c
  · exact present3 b c
  · exact present4 b c
  · exact present5 b c
  · exact present6 b c
  · exact present7 b c
  · exact present8 b c
  · exact present9 b c
  · exact present10 b c
  · exact present11 b c
  · exact present12 b c
  · exact present13 b c

theorem represent (C : List Nat) (h : C.length = 2 ∨ C.length = 3)
    (small : ∀ p, p < C.length → C.getD p 0 / 2 < 7) :
    ∃ w ∈ words, ∀ v : Fin 64, w.getLsbD v.val = true ↔ ¬mixed (fun j => v.val.testBit j) C := by
  match C with
  | [a,b] =>
    have ab : a < 14 := by have := small 0 (by simp); change a / 2 < 7 at this; omega
    have bb : b < 14 := by have := small 1 (by simp); change b / 2 < 7 at this; omega
    let i : Fin 14 := ⟨a,ab⟩
    let j : Fin 14 := ⟨b,bb⟩
    refine ⟨row i j j,present _ _ _,fun v => ?_⟩
    rw [valid,pair_shape]
    simp [i,j]
  | [a,b,c] =>
    have ab : a < 14 := by have := small 0 (by simp); change a / 2 < 7 at this; omega
    have bb : b < 14 := by have := small 1 (by simp); change b / 2 < 7 at this; omega
    have cb : c < 14 := by have := small 2 (by simp); change c / 2 < 7 at this; omega
    let i : Fin 14 := ⟨a,ab⟩
    let j : Fin 14 := ⟨b,bb⟩
    let k : Fin 14 := ⟨c,cb⟩
    exact ⟨row i j k,present _ _ _,fun v => (valid i j k v).trans triple_shape.symm⟩
  | [] | [_] | _ :: _ :: _ :: _ :: _ => simp at h

theorem from_formula (F : List (List Nat)) (wide : 17 ≤ F.length)
    (arity : ∀ c, c < F.length → (F.getD c []).length = 2 ∨ (F.getD c []).length = 3)
    (well : ∀ c, c < F.length → ∀ p, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < 7)
    (unsat : ¬ ∃ A : Nat → Bool, ∀ c, c < F.length → mixed A (F.getD c []))
    (minimal : ∀ c, c < F.length → ∃ A : Nat → Bool, ∀ d, d < F.length → d ≠ c → mixed A (F.getD d [])) :
    Matching 17 (BitVec.allOnes 64) words := by
  obtain ⟨cuts,unique⟩ := extract wide well unsat minimal
  have inside (i : Fin 17) : i.val < F.length := by omega
  choose w avail decode using fun i : Fin 17 => represent (F.getD i []) (arity _ (inside i)) (well _ (inside i))
  refine ⟨fun i => ⟨(cuts i).toNat,(cuts i).isLt⟩,w,?_,avail,?_⟩
  · intro i
    exact (by decide +kernel : ∀ j : Fin 64, (BitVec.allOnes 64).getLsbD j.val = true) ⟨(cuts i).toNat,(cuts i).isLt⟩
  · intro i j
    apply Bool.eq_iff_iff.mpr
    simpa using (decode i ⟨(cuts j).toNat,(cuts j).isLt⟩).trans (unique i j)

end PrivateMatch.Actual

namespace PrivateMatch.Symmetry
open Packing NAEWitness.Reflect
abbrev Vertex := Fin 7
def coord (p : Point) (i : Vertex) := p.val.testBit i.val
def restriction (s : Finset Vertex) (p q : Point) : Prop :=
  ∃ t : Bool, ∀ i ∈ s, coord q i = (coord p i != t)
instance (s : Finset Vertex) (p q : Point) : Decidable (restriction s p q) := by
  unfold restriction
  infer_instance

theorem self (s : Finset Vertex) (p : Point) : restriction s p p :=
  ⟨false,fun _ _ => by simp⟩

def clVars (C : List Nat) : Finset Vertex := (C.map (fun l => Fin.ofNat 7 (l/2))).toFinset

theorem mem_clVars {C : List Nat} {j : Nat} (hj : j < C.length) :
    Fin.ofNat 7 (C.getD j 0 / 2) ∈ clVars C := by
  apply List.mem_toFinset.mpr
  exact List.mem_map.mpr ⟨_,by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj,rfl⟩

theorem support (C : List Nat) (h : C.length ≤ 3) : ∃ s : Finset Vertex,
    s.card=3 ∧ clVars C ⊆ s := by
  have n : (clVars C).card ≤ 3 := by
    exact le_trans (List.toFinset_card_le _ ) (by simpa using h)
  obtain ⟨s,hs,_,card⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ (clVars C)) n
    (by decide : 3 ≤ (Finset.univ : Finset Vertex).card)
  exact ⟨s,card,hs⟩

theorem transports_mixed (C : List Nat) {s : Finset Vertex} {p q : Point}
    (use : clVars C ⊆ s)
    (bound : ∀ j, j < C.length → C.getD j 0 / 2 < 7) (same : restriction s p q) :
    mixed (fun i => q.val.testBit i) C ↔ mixed (fun i => p.val.testBit i) C := by
  obtain ⟨t,eq⟩ := same
  have lit (j : Nat) (hj : j < C.length) :
      read (fun i => q.val.testBit i) (C.getD j 0) =
        (read (fun i => p.val.testBit i) (C.getD j 0) != t) := by
    have hx := eq _ (use (mem_clVars hj))
    simp only [coord,Fin.ofNat,Nat.mod_eq_of_lt (bound j hj)] at hx
    simp only [NAEWitness.Reflect.read]
    rw [hx]
    cases p.val.testBit (C.getD j 0 / 2) <;> cases (C.getD j 0 % 2 == 1) <;> cases t <;> rfl
  constructor <;> rintro ⟨i,hi,j,hj,ne⟩ <;> refine ⟨i,hi,j,hj,?_⟩
  · rw [lit _ hi,lit _ hj] at ne
    cases t <;> simpa using ne
  · rw [lit _ hi,lit _ hj]
    cases t <;> simpa using ne

def HasPrivate (k : Nat) := ∃ cuts : Fin k → Point, ∃ supports : Fin k → Finset Vertex,
  (∀ i, (supports i).card=3) ∧ ∀ i j, restriction (supports i) (cuts i) (cuts j) ↔ i=j

theorem extracted {F : List (List Nat)} (wide : 17 ≤ F.length)
    (arity : ∀ c, c < F.length → (F.getD c []).length = 2 ∨ (F.getD c []).length = 3)
    (well : ∀ c, c < F.length → ∀ j, j < (F.getD c []).length → (F.getD c []).getD j 0 / 2 < 7)
    (unsat : ¬∃ A : Nat → Bool, ∀ c, c < F.length → mixed A (F.getD c []))
    (minimal : ∀ c, c < F.length → ∃ A : Nat → Bool, ∀ d, d < F.length → d ≠ c → mixed A (F.getD d [])) :
    HasPrivate 17 := by
  obtain ⟨w,hits⟩ := extract wide well unsat minimal
  have within (i : Fin 17) : i.val < F.length := by omega
  choose s card covers using fun i : Fin 17 => support (F.getD i []) (by
    rcases arity i (within i) with h|h <;> omega)
  refine ⟨fun i => ⟨(w i).toNat,(w i).isLt⟩,s,card,?_⟩
  intro i j
  constructor
  · intro same
    apply (hits i j).mp
    intro good
    have tr := transports_mixed _ (covers i) (well i (within i)) same
    exact ((hits i i).mpr rfl) (tr.mp good)
  · rintro rfl
    exact self _ _

end PrivateMatch.Symmetry

namespace PrivateMatch.Symmetry
open Packing Geometry

def encode (x : Vertex → Bool) : Point :=
  point ((BitVec.ofBoolListLE (List.ofFn fun i : Fin 6 => x (Fin.ofNat 7 i.val) != x 6)).cast (by simp))

theorem read_encode (x : Vertex → Bool) (i : Vertex) :
    coord (encode x) i = (x i != x 6) := by
  have h := NAEWitness.Reflect.read6 (fun j => x (Fin.ofNat 7 j)) i.isLt
  change (NAEWitness.Reflect.encode6 (fun j => x (Fin.ofNat 7 j))).toNat.testBit i.val = _
  simpa [NAEWitness.Reflect.normalize] using h

def trans (σ : Equiv.Perm Vertex) (a p : Point) := encode (fun i => coord p (σ i) != coord a (σ i))
def flip (σ : Equiv.Perm Vertex) (a p : Point) := coord p (σ 6) != coord a (σ 6)
theorem translated (σ : Equiv.Perm Vertex) (a p : Point) (i : Vertex) :
    coord (trans σ a p) i = ((coord p (σ i) != coord a (σ i)) != flip σ a p) := read_encode _ _

def moved (σ : Equiv.Perm Vertex) (s : Finset Vertex) := s.map σ.symm.toEmbedding

theorem mem_moved (σ : Equiv.Perm Vertex) (s : Finset Vertex) (j : Vertex) :
    j ∈ moved σ s ↔ σ j ∈ s := by simp [moved]

theorem fuse (p q a hp hq t : Bool) :
    (((q != a) != hq) = (((p != a) != hp) != ((t != hp) != hq))) ↔ q = (p != t) := by
  cases p <;> cases q <;> cases a <;> cases hp <;> cases hq <;> cases t <;> decide

theorem keep (σ : Equiv.Perm Vertex) (a p q : Point) (s : Finset Vertex) :
    restriction (moved σ s) (trans σ a p) (trans σ a q) ↔ restriction s p q := by
  constructor
  · rintro ⟨t,h⟩
    let hp := flip σ a p
    let hq := flip σ a q
    refine ⟨(t != hp) != hq,?_⟩
    intro i hi
    have hh := h (σ.symm i) ((mem_moved σ s _).mpr (by simpa using hi))
    simp only [translated,Equiv.apply_symm_apply] at hh
    apply (fuse _ _ (coord a i) hp hq _).mp
    have cancel : ((((t != hp) != hq) != hp) != hq) = t := by cases t <;> cases hp <;> cases hq <;> rfl
    rw [cancel]
    exact hh
  · rintro ⟨t,h⟩
    refine ⟨(t != flip σ a p) != flip σ a q,?_⟩
    intro i hi
    simp only [translated]
    exact (fuse _ _ _ _ _ _).mpr (h (σ i) ((mem_moved σ s _).mp hi))

def difference (p q : Point) := (Finset.univ : Finset Vertex).filter (fun i => coord p i ≠ coord q i)

theorem mask_difference (p q : Point) :
    difference p q = (Finset.univ : Finset Vertex).filter
      (fun i => (word p ^^^ word q).toNat.testBit i.val = true) := by
  ext i
  simp only [difference,Finset.mem_filter,Finset.mem_univ,true_and,BitVec.toNat_xor,Nat.testBit_xor]
  change (p.val.testBit i.val ≠ q.val.testBit i.val) ↔ ((p.val.testBit i.val ^^ q.val.testBit i.val) = true)
  cases p.val.testBit i.val <;> cases q.val.testBit i.val <;> decide

theorem distance_card (p q : Point) :
    dist p q = min (difference p q).card (7-(difference p q).card) := by
  rw [mask_difference]; rfl

theorem distance_moved (σ : Equiv.Perm Vertex) (a p q : Point) :
    dist (trans σ a p) (trans σ a q) = dist p q := by
  classical
  let D := moved σ (difference p q)
  have mem (i : Vertex) : i ∈ D ↔ coord p (σ i) ≠ coord q (σ i) := by simp [D,mem_moved,difference]
  have card : D.card = (difference p q).card := Finset.card_map _
  rw [distance_card,distance_card]
  by_cases eq : flip σ a p = flip σ a q
  · have h : difference (trans σ a p) (trans σ a q) = D := by
      ext i
      simp only [difference,Finset.mem_filter,Finset.mem_univ,true_and,mem,translated,eq]
      cases coord p (σ i) <;> cases coord q (σ i) <;> cases coord a (σ i) <;> cases flip σ a q <;> decide
    rw [h,card]
  · have h : difference (trans σ a p) (trans σ a q) = Dᶜ := by
      ext i
      simp only [difference,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_compl,mem,translated]
      cases coord p (σ i) <;> cases coord q (σ i) <;> cases coord a (σ i) <;>
        cases h1 : flip σ a p <;> cases h2 : flip σ a q <;> simp_all
    have size : (difference p q).card ≤ 7 := Finset.card_le_univ _
    rw [h,Finset.card_compl,card]
    simp only [Fintype.card_fin,Nat.sub_sub_self size,min_comm]

end PrivateMatch.Symmetry

namespace PrivateMatch.Symmetry
open Packing Actual NAEWitness.Reflect

def signed (v : Vertex) (b : Bool) : Fin 14 :=
  ⟨2*v.val+(if b then 1 else 0),by have := v.isLt; split <;> omega⟩

theorem sign_view (p q : Point) (i : Vertex) :
    NAEWitness.Reflect.read (fun j => q.val.testBit j) (signed i (coord p i)).val = (coord q i != coord p i) := by
  unfold NAEWitness.Reflect.read signed
  cases h : coord p i <;> simp [coord,Nat.mul_add_div,h,Nat.add_div]

theorem shape (s : Finset Vertex) (n : s.card=3) (p : Point) :
    ∃ r ∈ words, ∀ q, bit r q = true ↔ restriction s p q := by
  obtain ⟨i,j,k,_,_,_,rfl⟩ := Finset.card_eq_three.mp n
  let a := signed i (coord p i)
  let b := signed j (coord p j)
  let c := signed k (coord p k)
  refine ⟨row a b c,present _ _ _,?_⟩
  intro q
  change (row a b c).getLsbD q.val = true ↔ _
  rw [valid]
  simp only [a,b,c,sign_view,restriction,Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,
    forall_eq]
  cases coord p i <;> cases coord p j <;> cases coord p k <;>
    cases coord q i <;> cases coord q j <;> cases coord q k <;> decide

def isolate (s : Finset Vertex) (p : Point) : Word :=
  (BitVec.ofBoolListLE (List.ofFn (fun q : Point => decide (restriction s p q)))).cast (by simp)

theorem isolate_bit (s : Finset Vertex) (p q : Point) : bit (isolate s p) q = decide (restriction s p q) := by
  simp only [bit,isolate,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem _ _ (by simpa using q.isLt)]
  exact List.getElem_ofFn _

theorem isolate_pool (s : Finset Vertex) (card : s.card=3) (p : Point) : isolate s p ∈ words := by
  obtain ⟨r,hr,eq⟩ := shape s card p
  suffices isolate s p = r by rwa [this]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change bit (isolate s p) ⟨i,hi⟩ = bit r ⟨i,hi⟩
  rw [isolate_bit]
  exact Bool.eq_iff_iff.mpr (by simpa using (eq ⟨i,hi⟩).symm)
end PrivateMatch.Symmetry

namespace PrivateMatch.Replay
open Packing

structure Motion where
  f : Point → Point
  back : Point → Point
  inv : ∀ p, back (f p) = p

def permWord (back : Point → Point) (r : Word) : Word :=
  (BitVec.ofBoolListLE (List.ofFn (fun p : Point => bit r (back p)))).cast (by simp)

theorem perm_bit (m : Motion) (r : Word) (p : Point) :
    bit (permWord m.back r) (m.f p) = bit r p := by
  change (permWord m.back r).getLsbD (m.f p).val = bit r p
  rw [permWord,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem _ _ (by simpa using (m.f p).isLt),List.getElem_ofFn]
  exact congrArg (bit r) (m.inv p)

def on (m : Motion) (D : Word) := ∀ p : Point, bit D p = true → bit D (m.f p) = true
def order (m : Motion) (A : List Word) := ∀ r ∈ A, permWord m.back r ∈ A
def options (m : Motion) (W : List (List Word)) := ∀ g ∈ W, ∃ h ∈ W, ∀ r ∈ h, permWord m.back r ∈ g
instance (m : Motion) (D : Word) : Decidable (on m D) := by unfold on; infer_instance
instance (m : Motion) (A : List Word) : Decidable (order m A) := by unfold order; infer_instance
instance (m : Motion) (W : List (List Word)) : Decidable (options m W) := by unfold options; infer_instance

def Fits (B : Point → Word) (k : Nat) (D : Word) (A : List Word) (W : List (List Word)) (S : Finset Point) :=
  S.card = k ∧ (∀ p ∈ S, bit D p = true) ∧
    (∀ p ∈ S, ∃ r ∈ A, ∀ q ∈ S, bit r q = decide (p=q)) ∧
    (∀ g ∈ W, ∃ r ∈ g, ∀ q ∈ S, bit r q = false) ∧
    (∀ p ∈ S, ∀ q ∈ S, p ≠ q → bit (B p) q = true)

theorem transport (m : Motion) {B k D A W S} (adm : on m D) (ord : order m A) (opts : options m W)
    (far : ∀ p q : Point, p≠q → bit (B p) q = true) (h : Fits B k D A W S) :
    Fits B k D A W (S.image m.f) := by
  obtain ⟨n,dom,rows,groups,_⟩ := h
  have inj := Function.LeftInverse.injective m.inv
  refine ⟨by rw [Finset.card_image_of_injective _ inj,n],?_,?_,?_,fun p _ q _ ne => far p q ne⟩
  · intro v hv
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    exact adm p (dom p hp)
  · intro v hv
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨r,hr,diag⟩ := rows p hp
    refine ⟨permWord m.back r,ord _ hr,?_⟩
    intro w hw
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hw
    rw [perm_bit,diag q hq]
    simp [inj.eq_iff]
  · intro g hg
    obtain ⟨a,ha,choice⟩ := opts g hg
    obtain ⟨r,hr,off⟩ := groups a ha
    refine ⟨_,choice r hr,?_⟩
    intro w hw
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hw
    rw [perm_bit,off q hq]

theorem selected {k D A W B S} (v : Point) (h : Fits B (k+1) D A W S) (hv : v∈S) :
    Possible k (dropPoint D v &&& B v) (avoid v A) (own v A :: W.map (avoid v)) B := by
  classical
  obtain ⟨n,dom,rows,groups,sep⟩ := h
  refine ⟨S.erase v,by rw [Finset.card_erase_of_mem hv,n]; omega,?_,?_,?_,?_⟩
  · intro q hq
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
    change (dropPoint D v &&& B v).getLsbD q.val = true
    rw [BitVec.getLsbD_and,Bool.and_eq_true]
    exact ⟨omits _ _ _ (dom q mem) ne.symm,sep v hv q mem ne.symm⟩
  · intro p hp
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hp
    obtain ⟨r,hr,hp⟩ := rows p mem
    exact ⟨r,avoided hr (by simpa [ne] using hp v hv),fun q hq => hp q (Finset.mem_of_mem_erase hq)⟩
  · intro g hg
    rcases List.mem_cons.mp hg with eq|before
    · subst g
      obtain ⟨r,hr,hv'⟩ := rows v hv
      refine ⟨r,List.mem_filter.mpr ⟨hr,by simpa using hv' v hv⟩,?_⟩
      intro q hq
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
      simpa [ne.symm] using hv' q mem
    · obtain ⟨old,ho,rfl⟩ := List.mem_map.mp before
      obtain ⟨r,hr,zero⟩ := groups old ho
      exact ⟨r,avoided hr (zero v hv),fun q hq => zero q (Finset.mem_of_mem_erase hq)⟩
  · intro p hp q hq ne
    exact sep _ (Finset.mem_of_mem_erase hp) _ (Finset.mem_of_mem_erase hq) ne

theorem orbit {k D A W B} (O : Word) (v : Point)
    (far : ∀ p q : Point, p≠q → bit (B p) q = true)
    (moves : ∀ p : Point, bit O p = true → ∃ m : Motion,
      m.f p = v ∧ on m (narrow D A W) ∧ order m A ∧ options m W)
    (inc : ¬Possible k (dropPoint (narrow D A W) v &&& B v) (avoid v A) (own v A :: W.map (avoid v)) B)
    (exc : ¬Possible (k+1) (narrow D A W &&& ~~~O) A W B) : ¬Possible (k+1) D A W B := by
  classical
  intro h
  obtain ⟨S,hs⟩ := normalize h
  change Fits B (k+1) (narrow D A W) A W S at hs
  by_cases hits : ∃ p ∈ S, bit O p = true
  · obtain ⟨p,hp,inO⟩ := hits
    obtain ⟨m,eq,adm,ord,opts⟩ := moves p inO
    exact inc (selected v (transport m adm ord opts far hs) (eq ▸ Finset.mem_image_of_mem m.f hp))
  · obtain ⟨n,dom,rows,groups,sep⟩ := hs
    apply exc
    refine ⟨S,n,?_,rows,groups,sep⟩
    intro p hp
    have off : bit O p = false := Bool.eq_false_iff.mpr (fun h => hits ⟨p,hp,h⟩)
    change (_ &&& ~~~O : Word).getLsbD p.val = true
    rw [BitVec.getLsbD_and,Bool.and_eq_true]
    exact ⟨dom p hp,by change bit (~~~O) p = true; rw [complement,off]; rfl⟩

end PrivateMatch.Replay

namespace PrivateMatch.Symmetry
open Packing Geometry Actual

def band (m : Nat) (p : Point) : Word :=
  (BitVec.ofBoolListLE (List.ofFn (fun q : Point => decide (m ≤ dist p q)))).cast (by simp)
theorem band_spec (m : Nat) (p q : Point) : bit (band m p) q = decide (m ≤ dist p q) := by
  simp only [bit,band,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem _ _ (by simpa using q.isLt)]
  exact List.getElem_ofFn _

def remaining (m : Nat) (p q : Point) (s t : Finset Vertex) :=
  band m p &&& band m q &&& ~~~isolate s p &&& ~~~isolate t q

def anchorPool (p q : Point) := avoid q (avoid p words)
def needs (p q : Point) (s t : Finset Vertex) := [[isolate s p],[isolate t q]]
def Root (m : Nat) (p q : Point) (s t : Finset Vertex) :=
  Possible 15 (remaining m p q s t) (anchorPool p q) (needs p q s t) (band m)

theorem anchor (p : Fin 17 → Point) (s : Fin 17 → Finset Vertex)
    (card : ∀ i, (s i).card=3)
    (diag : ∀ i j, restriction (s i) (p i) (p j) ↔ i=j)
    (i j : Fin 17) (ne : i ≠ j) (m : Nat)
    (sep : ∀ a b, a ≠ b → m ≤ dist (p a) (p b)) :
    Root m (p i) (p j) (s i) (s j) := by
  classical
  have inj : Function.Injective p := by
    intro a b eq
    apply (diag a b).mp
    rw [←eq]
    exact self _ _
  have lab (a b : Fin 17) : bit (isolate (s a) (p a)) (p b) = decide (a=b) := by
    rw [isolate_bit]
    simp only [diag]
  let I := ((Finset.univ : Finset (Fin 17)).erase i).erase j
  have mem {a : Fin 17} : a ∈ I ↔ a ≠ j ∧ a ≠ i := by simp [I]
  have nc : I.card=15 := by
    unfold I
    rw [Finset.card_erase_of_mem (by simp [ne.symm]),Finset.card_erase_of_mem (Finset.mem_univ i)]
    decide
  refine ⟨I.image p,by rw [Finset.card_image_of_injective _ inj,nc],?_,?_,?_,?_⟩
  · intro v hv
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨aj,ai⟩ := mem.mp ha
    change (_ &&& _ &&& _ &&& _ : Word).getLsbD (p a).val = true
    simp only [BitVec.getLsbD_and,Bool.and_eq_true]
    refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
    · exact (band_spec m (p i) (p a)).trans (decide_eq_true (sep i a ai.symm))
    · exact (band_spec m (p j) (p a)).trans (decide_eq_true (sep j a aj.symm))
    · change bit (~~~_) (p a) = true
      rw [complement,lab]; simp [ai.symm]
    · change bit (~~~_) (p a) = true
      rw [complement,lab]; simp [aj.symm]
  · intro v hv
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨aj,ai⟩ := mem.mp ha
    refine ⟨isolate (s a) (p a),?_,?_⟩
    · apply avoided (avoided (isolate_pool _ (card a) _) ?_)
      · simp [lab,aj]
      · simp [lab,ai]
    · intro w hw
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hw
      simpa [inj.eq_iff] using lab a b
  · intro g hg
    simp only [needs,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl
    · refine ⟨_,List.mem_singleton_self _,?_⟩
      intro w hw
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hw
      simp [lab,(mem.mp ha).2.symm]
    · refine ⟨_,List.mem_singleton_self _,?_⟩
      intro w hw
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hw
      simp [lab,(mem.mp ha).1.symm]
  · intro v hv w hw diff
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hw
    rw [band_spec]
    exact decide_eq_true (sep _ _ (fun eq => diff (congrArg p eq)))

theorem anchor_moved (p : Fin 17 → Point) (s : Fin 17 → Finset Vertex)
    (card : ∀ i, (s i).card=3) (diag : ∀ i j, restriction (s i) (p i) (p j) ↔ i=j)
    (i j : Fin 17) (ne : i ≠ j) (m : Nat) (sep : ∀ a b, a ≠ b → m ≤ dist (p a) (p b))
    (σ : Equiv.Perm Vertex) : Root m (trans σ (p i) (p i)) (trans σ (p i) (p j))
      (moved σ (s i)) (moved σ (s j)) :=
  anchor (fun a => trans σ (p i) (p a)) (fun a => moved σ (s a))
    (fun a => by simpa [moved] using card a) (fun a b => (keep _ _ _ _ _).trans (diag a b)) i j ne m
    (fun a b h => by rw [distance_moved]; exact sep a b h)
end PrivateMatch.Symmetry

namespace PrivateMatch.Classify
open Symmetry

def code (d a b : Bool) : Fin 8 :=
  (if d then 4 else 0) + (if a then 2 else 0) + (if b then 1 else 0)
def label (D A B : Finset Vertex) (i : Vertex) := code (decide (i∈D)) (decide (i∈A)) (decide (i∈B))
def mass (f : Vertex → Fin 8) (i : Fin 8) := ((Finset.univ : Finset Vertex).filter (fun j => f j=i)).card

theorem faithful : ∀ (d a b e x y : Bool), code d a b = code e x y → d=e ∧ a=x ∧ b=y := by decide +kernel

theorem permutation {f g : Vertex → Fin 8} (eq : ∀ i, mass f i = mass g i) :
    ∃ σ : Equiv.Perm Vertex, ∀ i, f (σ i) = g i := by
  classical
  have counts (i : Fin 8) : Fintype.card {v // g v = i} = Fintype.card {v // f v = i} := by
    simpa [mass,Fintype.card_subtype] using (eq i).symm
  let e := fun i => Fintype.equivOfCardEq (counts i)
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

def profile : Fin 15 → Fin 8 → Nat := ![![4,0,0,2,0,0,0,1],![3,1,1,1,0,0,0,1],![2,2,2,0,0,0,0,1],![4,0,0,1,0,0,0,2],![3,1,1,0,0,0,0,2],![3,1,0,1,0,0,1,1],![2,2,1,0,0,0,1,1],![3,0,1,1,0,1,0,1],![2,1,2,0,0,1,0,1],![3,0,0,2,1,0,0,1],![2,1,1,1,1,0,0,1],![1,2,2,0,1,0,0,1],![3,0,0,2,0,1,1,0],![2,1,1,1,0,1,1,0],![1,2,2,0,0,1,1,0]]

theorem arithmetic (a b c d e f g h : Nat)
    (n : a+b+c+d+e+f+g+h=7) (lo : 1≤e+f+g+h) (hi : e+f+g+h≤2)
    (ac : c+d+g+h=3) (bc : b+d+f+h=3) (meetA : 1≤g+h) (meetB : 1≤f+h) :
    ∃ i, ![a,b,c,d,e,f,g,h] = profile i := by
  have splitCases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
  rcases splitCases with hfix|hfix|hfix
  · have efix : e = 0 := by omega
    have ffix : f = 1 := by omega
    have gfix : g = 1 := by omega
    have splitCases : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases splitCases with dfix|dfix|dfix
    · refine ⟨14,?_⟩
      have va : a = 1 := by omega
      have vb : b = 2 := by omega
      have vc : c = 2 := by omega
      have vd : d = 0 := by omega
      have ve : e = 0 := by omega
      have vf : f = 1 := by omega
      have vg : g = 1 := by omega
      have vh : h = 0 := by omega
      rw [va,vb,vc,vd,ve,vf,vg,vh]
      rfl
    · refine ⟨13,?_⟩
      have va : a = 2 := by omega
      have vb : b = 1 := by omega
      have vc : c = 1 := by omega
      have vd : d = 1 := by omega
      have ve : e = 0 := by omega
      have vf : f = 1 := by omega
      have vg : g = 1 := by omega
      have vh : h = 0 := by omega
      rw [va,vb,vc,vd,ve,vf,vg,vh]
      rfl
    · refine ⟨12,?_⟩
      have va : a = 3 := by omega
      have vb : b = 0 := by omega
      have vc : c = 0 := by omega
      have vd : d = 2 := by omega
      have ve : e = 0 := by omega
      have vf : f = 1 := by omega
      have vg : g = 1 := by omega
      have vh : h = 0 := by omega
      rw [va,vb,vc,vd,ve,vf,vg,vh]
      rfl
  · have splitCases : e = 0 ∨ e = 1 := by omega
    rcases splitCases with efix|efix
    · have splitCases : f = 0 ∨ f = 1 := by omega
      rcases splitCases with ffix|ffix
      · have splitCases : g = 0 ∨ g = 1 := by omega
        rcases splitCases with gfix|gfix
        · have splitCases : d = 0 ∨ d = 1 ∨ d = 2 := by omega
          rcases splitCases with dfix|dfix|dfix
          · refine ⟨2,?_⟩
            have va : a = 2 := by omega
            have vb : b = 2 := by omega
            have vc : c = 2 := by omega
            have vd : d = 0 := by omega
            have ve : e = 0 := by omega
            have vf : f = 0 := by omega
            have vg : g = 0 := by omega
            have vh : h = 1 := by omega
            rw [va,vb,vc,vd,ve,vf,vg,vh]
            rfl
          · refine ⟨1,?_⟩
            have va : a = 3 := by omega
            have vb : b = 1 := by omega
            have vc : c = 1 := by omega
            have vd : d = 1 := by omega
            have ve : e = 0 := by omega
            have vf : f = 0 := by omega
            have vg : g = 0 := by omega
            have vh : h = 1 := by omega
            rw [va,vb,vc,vd,ve,vf,vg,vh]
            rfl
          · refine ⟨0,?_⟩
            have va : a = 4 := by omega
            have vb : b = 0 := by omega
            have vc : c = 0 := by omega
            have vd : d = 2 := by omega
            have ve : e = 0 := by omega
            have vf : f = 0 := by omega
            have vg : g = 0 := by omega
            have vh : h = 1 := by omega
            rw [va,vb,vc,vd,ve,vf,vg,vh]
            rfl
        · have splitCases : d = 0 ∨ d = 1 := by omega
          rcases splitCases with dfix|dfix
          · refine ⟨6,?_⟩
            have va : a = 2 := by omega
            have vb : b = 2 := by omega
            have vc : c = 1 := by omega
            have vd : d = 0 := by omega
            have ve : e = 0 := by omega
            have vf : f = 0 := by omega
            have vg : g = 1 := by omega
            have vh : h = 1 := by omega
            rw [va,vb,vc,vd,ve,vf,vg,vh]
            rfl
          · refine ⟨5,?_⟩
            have va : a = 3 := by omega
            have vb : b = 1 := by omega
            have vc : c = 0 := by omega
            have vd : d = 1 := by omega
            have ve : e = 0 := by omega
            have vf : f = 0 := by omega
            have vg : g = 1 := by omega
            have vh : h = 1 := by omega
            rw [va,vb,vc,vd,ve,vf,vg,vh]
            rfl
      · have gfix : g = 0 := by omega
        have splitCases : d = 0 ∨ d = 1 := by omega
        rcases splitCases with dfix|dfix
        · refine ⟨8,?_⟩
          have va : a = 2 := by omega
          have vb : b = 1 := by omega
          have vc : c = 2 := by omega
          have vd : d = 0 := by omega
          have ve : e = 0 := by omega
          have vf : f = 1 := by omega
          have vg : g = 0 := by omega
          have vh : h = 1 := by omega
          rw [va,vb,vc,vd,ve,vf,vg,vh]
          rfl
        · refine ⟨7,?_⟩
          have va : a = 3 := by omega
          have vb : b = 0 := by omega
          have vc : c = 1 := by omega
          have vd : d = 1 := by omega
          have ve : e = 0 := by omega
          have vf : f = 1 := by omega
          have vg : g = 0 := by omega
          have vh : h = 1 := by omega
          rw [va,vb,vc,vd,ve,vf,vg,vh]
          rfl
    · have ffix : f = 0 := by omega
      have gfix : g = 0 := by omega
      have splitCases : d = 0 ∨ d = 1 ∨ d = 2 := by omega
      rcases splitCases with dfix|dfix|dfix
      · refine ⟨11,?_⟩
        have va : a = 1 := by omega
        have vb : b = 2 := by omega
        have vc : c = 2 := by omega
        have vd : d = 0 := by omega
        have ve : e = 1 := by omega
        have vf : f = 0 := by omega
        have vg : g = 0 := by omega
        have vh : h = 1 := by omega
        rw [va,vb,vc,vd,ve,vf,vg,vh]
        rfl
      · refine ⟨10,?_⟩
        have va : a = 2 := by omega
        have vb : b = 1 := by omega
        have vc : c = 1 := by omega
        have vd : d = 1 := by omega
        have ve : e = 1 := by omega
        have vf : f = 0 := by omega
        have vg : g = 0 := by omega
        have vh : h = 1 := by omega
        rw [va,vb,vc,vd,ve,vf,vg,vh]
        rfl
      · refine ⟨9,?_⟩
        have va : a = 3 := by omega
        have vb : b = 0 := by omega
        have vc : c = 0 := by omega
        have vd : d = 2 := by omega
        have ve : e = 1 := by omega
        have vf : f = 0 := by omega
        have vg : g = 0 := by omega
        have vh : h = 1 := by omega
        rw [va,vb,vc,vd,ve,vf,vg,vh]
        rfl
  · have efix : e = 0 := by omega
    have ffix : f = 0 := by omega
    have gfix : g = 0 := by omega
    have splitCases : d = 0 ∨ d = 1 := by omega
    rcases splitCases with dfix|dfix
    · refine ⟨4,?_⟩
      have va : a = 3 := by omega
      have vb : b = 1 := by omega
      have vc : c = 1 := by omega
      have vd : d = 0 := by omega
      have ve : e = 0 := by omega
      have vf : f = 0 := by omega
      have vg : g = 0 := by omega
      have vh : h = 2 := by omega
      rw [va,vb,vc,vd,ve,vf,vg,vh]
      rfl
    · refine ⟨3,?_⟩
      have va : a = 4 := by omega
      have vb : b = 0 := by omega
      have vc : c = 0 := by omega
      have vd : d = 1 := by omega
      have ve : e = 0 := by omega
      have vf : f = 0 := by omega
      have vg : g = 0 := by omega
      have vh : h = 2 := by omega
      rw [va,vb,vc,vd,ve,vf,vg,vh]
      rfl
end PrivateMatch.Classify

namespace PrivateMatch.Classify
open Symmetry
def repD : Fin 15 → Finset Vertex := ![{0},{0},{0},{0,1},{0,1},{0,1},{0,1},{0,1},{0,1},{0,1},{0,1},{0,1},{0,1},{0,1},{0,1}]
def repA : Fin 15 → Finset Vertex := ![{0,1,2},{0,1,2},{0,1,2},{0,1,2},{0,1,2},{0,1,2},{0,1,2},{0,2,3},{0,2,3},{0,2,3},{0,2,3},{0,2,3},{0,2,3},{0,2,3},{0,2,3}]
def repB : Fin 15 → Finset Vertex := ![{0,1,2},{0,1,3},{0,3,4},{0,1,2},{0,1,3},{0,2,3},{0,3,4},{0,1,2},{0,1,4},{0,2,3},{0,2,4},{0,4,5},{1,2,3},{1,2,4},{1,4,5}]
theorem reps : ∀ (k : Fin 15) (i : Fin 8),
    mass (label (repD k) (repA k) (repB k)) i = profile k i := by decide +kernel

theorem locate (D A B : Finset Vertex) (ds : 1 ≤ D.card ∧ D.card ≤ 2)
    (ac : A.card=3) (bc : B.card=3) (ha : (D ∩ A).Nonempty) (hb : (D ∩ B).Nonempty) :
    ∃ k : Fin 15, ∃ σ : Equiv.Perm Vertex,
      moved σ D = repD k ∧ moved σ A = repA k ∧ moved σ B = repB k := by
  classical
  let f := label D A B
  let m := mass f
  have nv : (Finset.univ : Finset Vertex).card = 7 := by decide
  have totaltags : ∀ d a b : Bool, code d a b ∈ ({0,1,2,3,4,5,6,7} : Finset (Fin 8)) ↔ True := by decide +kernel
  have totalset : (Finset.univ.filter (fun i => f i ∈ ({0,1,2,3,4,5,6,7} : Finset (Fin 8)))) = (Finset.univ : Finset Vertex) := by
    ext i
    simp only [f,label,Finset.mem_filter,Finset.mem_univ,Finset.mem_inter,totaltags,decide_eq_true_eq,true_and]
  have totalsum : m 0+m 1+m 2+m 3+m 4+m 5+m 6+m 7 = (Finset.univ : Finset Vertex).card := by
    have count := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset Vertex) ({0,1,2,3,4,5,6,7} : Finset (Fin 8)) f
    rw [totalset] at count
    change (∑ j ∈ ({0,1,2,3,4,5,6,7} : Finset (Fin 8)), m j) = _ at count
    simp at count
    omega
  have difftags : ∀ d a b : Bool, code d a b ∈ ({4,5,6,7} : Finset (Fin 8)) ↔ d=true := by decide +kernel
  have diffset : (Finset.univ.filter (fun i => f i ∈ ({4,5,6,7} : Finset (Fin 8)))) = D := by
    ext i
    simp only [f,label,Finset.mem_filter,Finset.mem_univ,Finset.mem_inter,difftags,decide_eq_true_eq,true_and]
  have diffsum : m 4+m 5+m 6+m 7 = D.card := by
    have count := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset Vertex) ({4,5,6,7} : Finset (Fin 8)) f
    rw [diffset] at count
    change (∑ j ∈ ({4,5,6,7} : Finset (Fin 8)), m j) = _ at count
    simp at count
    omega
  have atags : ∀ d a b : Bool, code d a b ∈ ({2,3,6,7} : Finset (Fin 8)) ↔ a=true := by decide +kernel
  have aset : (Finset.univ.filter (fun i => f i ∈ ({2,3,6,7} : Finset (Fin 8)))) = A := by
    ext i
    simp only [f,label,Finset.mem_filter,Finset.mem_univ,Finset.mem_inter,atags,decide_eq_true_eq,true_and]
  have asum : m 2+m 3+m 6+m 7 = A.card := by
    have count := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset Vertex) ({2,3,6,7} : Finset (Fin 8)) f
    rw [aset] at count
    change (∑ j ∈ ({2,3,6,7} : Finset (Fin 8)), m j) = _ at count
    simp at count
    omega
  have btags : ∀ d a b : Bool, code d a b ∈ ({1,3,5,7} : Finset (Fin 8)) ↔ b=true := by decide +kernel
  have bset : (Finset.univ.filter (fun i => f i ∈ ({1,3,5,7} : Finset (Fin 8)))) = B := by
    ext i
    simp only [f,label,Finset.mem_filter,Finset.mem_univ,Finset.mem_inter,btags,decide_eq_true_eq,true_and]
  have bsum : m 1+m 3+m 5+m 7 = B.card := by
    have count := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset Vertex) ({1,3,5,7} : Finset (Fin 8)) f
    rw [bset] at count
    change (∑ j ∈ ({1,3,5,7} : Finset (Fin 8)), m j) = _ at count
    simp at count
    omega
  have datags : ∀ d a b : Bool, code d a b ∈ ({6,7} : Finset (Fin 8)) ↔ d=true ∧ a=true := by decide +kernel
  have daset : (Finset.univ.filter (fun i => f i ∈ ({6,7} : Finset (Fin 8)))) = (D ∩ A) := by
    ext i
    simp only [f,label,Finset.mem_filter,Finset.mem_univ,Finset.mem_inter,datags,decide_eq_true_eq,true_and]
  have dasum : m 6+m 7 = (D ∩ A).card := by
    have count := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset Vertex) ({6,7} : Finset (Fin 8)) f
    rw [daset] at count
    change (∑ j ∈ ({6,7} : Finset (Fin 8)), m j) = _ at count
    simp at count
    omega
  have dbtags : ∀ d a b : Bool, code d a b ∈ ({5,7} : Finset (Fin 8)) ↔ d=true ∧ b=true := by decide +kernel
  have dbset : (Finset.univ.filter (fun i => f i ∈ ({5,7} : Finset (Fin 8)))) = (D ∩ B) := by
    ext i
    simp only [f,label,Finset.mem_filter,Finset.mem_univ,Finset.mem_inter,dbtags,decide_eq_true_eq,true_and]
  have dbsum : m 5+m 7 = (D ∩ B).card := by
    have count := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset Vertex) ({5,7} : Finset (Fin 8)) f
    rw [dbset] at count
    change (∑ j ∈ ({5,7} : Finset (Fin 8)), m j) = _ at count
    simp at count
    omega
  have n : (Finset.univ : Finset Vertex).card = 7 := by decide
  obtain ⟨k,h⟩ := arithmetic (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) (m 6) (m 7)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by have := Finset.card_pos.mpr ha; omega) (by have := Finset.card_pos.mpr hb; omega)
  have entries : m = profile k := by
    rw [←h]
    funext t
    fin_cases t <;> rfl
  obtain ⟨σ,correct⟩ := permutation (f:=f) (g:=label (repD k) (repA k) (repB k))
    (fun i => (congrFun entries i).trans (reps k i).symm)
  have mp (i : Vertex) := faithful _ _ _ _ _ _ (correct i)
  refine ⟨k,σ,?_,?_,?_⟩
  · ext i
    rw [mem_moved]
    simpa using (mp i).1
  · ext i
    rw [mem_moved]
    simpa using (mp i).2.1
  · ext i
    rw [mem_moved]
    simpa using (mp i).2.2
end PrivateMatch.Classify

namespace PrivateMatch.Symmetry
open Packing Geometry Classify

theorem points_ext {p q : Point} (h : ∀ i, coord p i = coord q i) : p=q := by
  apply congrArg point (a₁:=word p) (a₂:=word q)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact h ⟨i,by omega⟩

theorem dist_pos (p q : Point) (ne : p ≠ q) : 1 ≤ dist p q := by
  have ok : ∀ w : Cut, norm w = 0 → w = 0 := by decide +kernel
  by_contra! no
  have z : norm (word p ^^^ word q) = 0 := by unfold Geometry.dist at no; omega
  have ww := ok _ z
  have eq : word p = word q := by
    have comp := congrArg (fun x : Cut => x ^^^ word q) ww
    change (word p ^^^ word q) ^^^ word q = (0 : Cut) ^^^ word q at comp
    simpa [BitVec.xor_assoc] using comp
  exact ne (congrArg point eq)

def reverse (p q : Point) := decide (3 < (difference p q).card)
def delta (p q : Point) := if reverse p q then (difference p q)ᶜ else difference p q

theorem delta_card (p q : Point) : (delta p q).card = dist p q := by
  rw [distance_card]
  have cap : (difference p q).card ≤ 7 := Finset.card_le_univ _
  unfold delta reverse
  split
  · rename_i yes
    simp only [decide_eq_true_eq] at yes
    rw [Finset.card_compl]
    simp only [Fintype.card_fin]
    omega
  · rename_i no
    simp only [decide_eq_true_eq] at no
    omega

theorem delta_coord (p q : Point) (i : Vertex) :
    ((coord q i != coord p i) != reverse p q) = decide (i ∈ delta p q) := by
  cases e : reverse p q <;> simp [delta,e,difference] <;>
    cases coord p i <;> cases coord q i <;> decide

theorem meets {p q : Point} {s : Finset Vertex} (no : ¬restriction s p q) :
    (delta p q ∩ s).Nonempty := by
  by_contra h
  apply no
  refine ⟨reverse p q,?_⟩
  intro i hi
  have off : i ∉ delta p q := fun on => h ⟨i,Finset.mem_inter.mpr ⟨on,hi⟩⟩
  have d := delta_coord p q i
  rw [decide_eq_false off] at d
  cases a : coord p i <;> cases b : coord q i <;> cases c : reverse p q <;> simp_all

theorem restrict_symm {p q : Point} {s : Finset Vertex} (same : restriction s p q) : restriction s q p := by
  obtain ⟨t,h⟩ := same
  refine ⟨t,?_⟩
  intro i hi
  rw [h i hi]
  cases coord p i <;> cases t <;> rfl

def repPoint (k : Fin 15) : Point := if k.val < 3 then 1 else 3
def repDistance (k : Fin 15) : Nat := if k.val < 3 then 1 else 2

theorem rep_coord : ∀ k i, coord (repPoint k) i = decide (i∈repD k) := by decide +kernel
theorem rep_ground : ∀ k, (6 : Vertex) ∉ repD k := by decide +kernel
theorem rep_dist : ∀ k, (repD k).card = repDistance k := by decide +kernel

theorem centered (σ : Equiv.Perm Vertex) (p : Point) : trans σ p p = 0 := by
  apply points_ext
  intro i
  rw [translated]
  simp [flip,coord]

theorem aligned {σ : Equiv.Perm Vertex} {k : Fin 15} {p q : Point}
    (align : moved σ (delta p q) = repD k) : trans σ p q = repPoint k := by
  apply points_ext
  intro i
  simp only [translated,rep_coord,←align,mem_moved]
  have ground : σ 6 ∉ delta p q := by
    rw [←mem_moved,align]
    exact rep_ground k
  have h0 := delta_coord p q (σ 6)
  rw [decide_eq_false ground] at h0
  rw [← delta_coord]
  unfold flip
  cases a : coord q (σ 6) <;> cases b : coord p (σ 6) <;> cases c : reverse p q <;>
    simp_all

def normalized (k : Fin 15) := Root (repDistance k) 0 (repPoint k) (repA k) (repB k)

theorem classify_private (hh : HasPrivate 17) : ∃ k, normalized k := by
  classical
  obtain ⟨p,s,card,diag⟩ := hh
  let I := (Finset.univ : Finset (Fin 17 × Fin 17)).filter (fun ij => ij.1 ≠ ij.2)
  have existsPair : I.Nonempty := ⟨(0,1),by decide +kernel⟩
  obtain ⟨⟨i,j⟩,mem,least⟩ := Finset.exists_min_image I (fun ij => dist (p ij.1) (p ij.2)) existsPair
  have ne : i≠j := (Finset.mem_filter.mp mem).2
  have sep (x y : Fin 17) (h : x ≠ y) : dist (p i) (p j) ≤ dist (p x) (p y) :=
    least (x,y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  obtain ⟨a,b,diff,near⟩ := close_pair (by decide : 8<17) p
  have lohi : 1 ≤ (delta (p i) (p j)).card ∧ (delta (p i) (p j)).card ≤ 2 := by
    rw [delta_card]
    refine ⟨dist_pos _ _ (fun eq => ne ((diag i j).mp (eq ▸ self _ _))),le_trans (sep a b diff) near⟩
  have aa := meets (fun h => ne ((diag i j).mp h))
  have bb := meets (p:=p i) (q:=p j) (s:=s j) (fun h => ne.symm ((diag j i).mp (restrict_symm h)))
  obtain ⟨k,σ,D,A,B⟩ := locate _ _ _ lohi (card i) (card j) aa bb
  have dd : dist (p i) (p j) = repDistance k := by
    rw [← delta_card,← rep_dist,←D]
    simp [moved]
  have out := anchor_moved p s card diag i j ne _ sep σ
  rw [centered,aligned D,A,B,dd] at out
  exact ⟨k,out⟩
end PrivateMatch.Symmetry

namespace PrivateMatch.VerifiedBands
open Packing Symmetry
def tab1 : List Word := [0xfffffffffffffffe,0xfffffffffffffffd,0xfffffffffffffffb,0xfffffffffffffff7,0xffffffffffffffef,0xffffffffffffffdf,0xffffffffffffffbf,0xffffffffffffff7f,0xfffffffffffffeff,0xfffffffffffffdff,0xfffffffffffffbff,0xfffffffffffff7ff,0xffffffffffffefff,0xffffffffffffdfff,0xffffffffffffbfff,0xffffffffffff7fff,0xfffffffffffeffff,0xfffffffffffdffff,0xfffffffffffbffff,0xfffffffffff7ffff,0xffffffffffefffff,0xffffffffffdfffff,0xffffffffffbfffff,0xffffffffff7fffff,0xfffffffffeffffff,0xfffffffffdffffff,0xfffffffffbffffff,0xfffffffff7ffffff,0xffffffffefffffff,0xffffffffdfffffff,0xffffffffbfffffff,0xffffffff7fffffff,0xfffffffeffffffff,0xfffffffdffffffff,0xfffffffbffffffff,0xfffffff7ffffffff,0xffffffefffffffff,0xffffffdfffffffff,0xffffffbfffffffff,0xffffff7fffffffff,0xfffffeffffffffff,0xfffffdffffffffff,0xfffffbffffffffff,0xfffff7ffffffffff,0xffffefffffffffff,0xffffdfffffffffff,0xffffbfffffffffff,0xffff7fffffffffff,0xfffeffffffffffff,0xfffdffffffffffff,0xfffbffffffffffff,0xfff7ffffffffffff,0xffefffffffffffff,0xffdfffffffffffff,0xffbfffffffffffff,0xff7fffffffffffff,0xfeffffffffffffff,0xfdffffffffffffff,0xfbffffffffffffff,0xf7ffffffffffffff,0xefffffffffffffff,0xdfffffffffffffff,0xbfffffffffffffff,0x7fffffffffffffff]
theorem p1_0 : ∀ i : Fin 8, band 1 ⟨0+i.val,by omega⟩ = tab1.getD (0+i.val) 0 := by decide +kernel
theorem p1_1 : ∀ i : Fin 8, band 1 ⟨8+i.val,by omega⟩ = tab1.getD (8+i.val) 0 := by decide +kernel
theorem p1_2 : ∀ i : Fin 8, band 1 ⟨16+i.val,by omega⟩ = tab1.getD (16+i.val) 0 := by decide +kernel
theorem p1_3 : ∀ i : Fin 8, band 1 ⟨24+i.val,by omega⟩ = tab1.getD (24+i.val) 0 := by decide +kernel
theorem p1_4 : ∀ i : Fin 8, band 1 ⟨32+i.val,by omega⟩ = tab1.getD (32+i.val) 0 := by decide +kernel
theorem p1_5 : ∀ i : Fin 8, band 1 ⟨40+i.val,by omega⟩ = tab1.getD (40+i.val) 0 := by decide +kernel
theorem p1_6 : ∀ i : Fin 8, band 1 ⟨48+i.val,by omega⟩ = tab1.getD (48+i.val) 0 := by decide +kernel
theorem p1_7 : ∀ i : Fin 8, band 1 ⟨56+i.val,by omega⟩ = tab1.getD (56+i.val) 0 := by decide +kernel
theorem band1 : band 1 = fun i => tab1.getD i.val 0 := by
  funext i
  have v := i.isLt
  have e : i.val / 8 = 0 ∨ i.val / 8 = 1 ∨ i.val / 8 = 2 ∨ i.val / 8 = 3 ∨ i.val / 8 = 4 ∨ i.val / 8 = 5 ∨ i.val / 8 = 6 ∨ i.val / 8 = 7 := by omega
  rcases e with eq|eq|eq|eq|eq|eq|eq|eq
  · let j : Fin 8 := ⟨i.val % 8,by omega⟩
    have same : 0+j.val=i.val := by dsimp [j]; omega
    have q := p1_0 j
    simpa only [same] using q
  · let j : Fin 8 := ⟨i.val % 8,by omega⟩
    have same : 8+j.val=i.val := by dsimp [j]; omega
    have q := p1_1 j
    simpa only [same] using q
  · let j : Fin 8 := ⟨i.val % 8,by omega⟩
    have same : 16+j.val=i.val := by dsimp [j]; omega
    have q := p1_2 j
    simpa only [same] using q
  · let j : Fin 8 := ⟨i.val % 8,by omega⟩
    have same : 24+j.val=i.val := by dsimp [j]; omega
    have q := p1_3 j
    simpa only [same] using q
  · let j : Fin 8 := ⟨i.val % 8,by omega⟩
    have same : 32+j.val=i.val := by dsimp [j]; omega
    have q := p1_4 j
    simpa only [same] using q
  · let j : Fin 8 := ⟨i.val % 8,by omega⟩
    have same : 40+j.val=i.val := by dsimp [j]; omega
    have q := p1_5 j
    simpa only [same] using q
  · let j : Fin 8 := ⟨i.val % 8,by omega⟩
    have same : 48+j.val=i.val := by dsimp [j]; omega
    have q := p1_6 j
    simpa only [same] using q
  · let j : Fin 8 := ⟨i.val % 8,by omega⟩
    have same : 56+j.val=i.val := by dsimp [j]; omega
    have q := p1_7 j
    simpa only [same] using q
def tab2 : List Word := [0x7ffffffefffefee8,0xbffffffdfffdfdd4,0xdffffffbfffbfbb2,0xeffffff7fff7f771,0xf7ffffefffefef8e,0xfbffffdfffdfdf4d,0xfdffffbfffbfbf2b,0xfeffff7fff7f7f17,0xff7ffefffeffe8fe,0xffbffdfffdffd4fd,0xffdffbfffbffb2fb,0xffeff7fff7ff71f7,0xfff7efffefff8eef,0xfffbdfffdfff4ddf,0xfffdbfffbfff2bbf,0xfffe7fff7fff177f,0xfffe7ffffee8fffe,0xfffdbffffdd4fffd,0xfffbdffffbb2fffb,0xfff7effff771fff7,0xffeff7ffef8effef,0xffdffbffdf4dffdf,0xffbffdffbf2bffbf,0xff7ffeff7f17ff7f,0xfeffff7fe8fefeff,0xfdffffbfd4fdfdff,0xfbffffdfb2fbfbff,0xf7ffffef71f7f7ff,0xeffffff78eefefff,0xdffffffb4ddfdfff,0xbffffffd2bbfbfff,0x7ffffffe177f7fff,0xfffefee87ffffffe,0xfffdfdd4bffffffd,0xfffbfbb2dffffffb,0xfff7f771effffff7,0xffefef8ef7ffffef,0xffdfdf4dfbffffdf,0xffbfbf2bfdffffbf,0xff7f7f17feffff7f,0xfeffe8feff7ffeff,0xfdffd4fdffbffdff,0xfbffb2fbffdffbff,0xf7ff71f7ffeff7ff,0xefff8eeffff7efff,0xdfff4ddffffbdfff,0xbfff2bbffffdbfff,0x7fff177ffffe7fff,0xfee8fffefffe7fff,0xfdd4fffdfffdbfff,0xfbb2fffbfffbdfff,0xf771fff7fff7efff,0xef8effefffeff7ff,0xdf4dffdfffdffbff,0xbf2bffbfffbffdff,0x7f17ff7fff7ffeff,0xe8fefefffeffff7f,0xd4fdfdfffdffffbf,0xb2fbfbfffbffffdf,0x71f7f7fff7ffffef,0x8eefefffeffffff7,0x4ddfdfffdffffffb,0x2bbfbfffbffffffd,0x177f7fff7ffffffe]
theorem p2_0 : ∀ i : Fin 8, band 2 ⟨0+i.val,by omega⟩ = tab2.getD (0+i.val) 0 := by decide +kernel
theorem p2_1 : ∀ i : Fin 8, band 2 ⟨8+i.val,by omega⟩ = tab2.getD (8+i.val) 0 := by decide +kernel
theorem p2_2 : ∀ i : Fin 8, band 2 ⟨16+i.val,by omega⟩ = tab2.getD (16+i.val) 0 := by decide +kernel
theorem p2_3 : ∀ i : Fin 8, band 2 ⟨24+i.val,by omega⟩ = tab2.getD (24+i.val) 0 := by decide +kernel
theorem p2_4 : ∀ i : Fin 8, band 2 ⟨32+i.val,by omega⟩ = tab2.getD (32+i.val) 0 := by decide +kernel
theorem p2_5 : ∀ i : Fin 8, band 2 ⟨40+i.val,by omega⟩ = tab2.getD (40+i.val) 0 := by decide +kernel
theorem p2_6 : ∀ i : Fin 8, band 2 ⟨48+i.val,by omega⟩ = tab2.getD (48+i.val) 0 := by decide +kernel
theorem p2_7 : ∀ i : Fin 8, band 2 ⟨56+i.val,by omega⟩ = tab2.getD (56+i.val) 0 := by decide +kernel
theorem band2 : band 2 = fun i => tab2.getD i.val 0 := by
  funext i
  have v := i.isLt
  have e : i.val / 8 = 0 ∨ i.val / 8 = 1 ∨ i.val / 8 = 2 ∨ i.val / 8 = 3 ∨ i.val / 8 = 4 ∨ i.val / 8 = 5 ∨ i.val / 8 = 6 ∨ i.val / 8 = 7 := by omega
  rcases e with eq|eq|eq|eq|eq|eq|eq|eq
  · let j : Fin 8 := ⟨i.val % 8,by omega⟩
    have same : 0+j.val=i.val := by dsimp [j]; omega
    have q := p2_0 j
    simpa only [same] using q
  · let j : Fin 8 := ⟨i.val % 8,by omega⟩
    have same : 8+j.val=i.val := by dsimp [j]; omega
    have q := p2_1 j
    simpa only [same] using q
  · let j : Fin 8 := ⟨i.val % 8,by omega⟩
    have same : 16+j.val=i.val := by dsimp [j]; omega
    have q := p2_2 j
    simpa only [same] using q
  · let j : Fin 8 := ⟨i.val % 8,by omega⟩
    have same : 24+j.val=i.val := by dsimp [j]; omega
    have q := p2_3 j
    simpa only [same] using q
  · let j : Fin 8 := ⟨i.val % 8,by omega⟩
    have same : 32+j.val=i.val := by dsimp [j]; omega
    have q := p2_4 j
    simpa only [same] using q
  · let j : Fin 8 := ⟨i.val % 8,by omega⟩
    have same : 40+j.val=i.val := by dsimp [j]; omega
    have q := p2_5 j
    simpa only [same] using q
  · let j : Fin 8 := ⟨i.val % 8,by omega⟩
    have same : 48+j.val=i.val := by dsimp [j]; omega
    have q := p2_6 j
    simpa only [same] using q
  · let j : Fin 8 := ⟨i.val % 8,by omega⟩
    have same : 56+j.val=i.val := by dsimp [j]; omega
    have q := p2_7 j
    simpa only [same] using q
end PrivateMatch.VerifiedBands

namespace PrivateMatch.Replay
open Packing Symmetry VerifiedBands

def table (xs : List Point) (p : Point) : Point := xs.getD p.val 0
def stable (s : State) (m : Motion) := on m (inner s) ∧ order m s.pool ∧ options m s.groups
instance (s : State) (m : Motion) : Decidable (stable s m) := by unfold stable; infer_instance

def covers (s : State) (O : Word) (v : Point) (ms : List {m // stable s m}) :=
  ∀ p : Point, bit O p = true → ∃ m ∈ ms, m.val.f p = v
instance (s O v ms) : Decidable (covers s O v ms) := by unfold covers; infer_instance

theorem symDivide (B : Point → Word) (s : State) (v : Point) (O : Word)
    (far : ∀ p q : Point, p≠q → bit (B p) q = true)
    (ms : List {m // stable s m}) (cover : covers s O v ms) (pos : 0<s.need)
    (inc : ¬Good B (yes B s v)) (exc : ¬Good B (no s O)) : ¬Good B s := by
  rcases s with ⟨n,D,A,W⟩
  cases n with
  | zero => exact False.elim (by exact Nat.not_lt_zero _ pos)
  | succ k =>
    apply orbit O v far _ inc exc
    intro p hp
    obtain ⟨m,_,h⟩ := cover p hp
    exact ⟨m.val,h,m.property⟩

def maskBand1 (p : Point) : Word := tab1.getD p.val 0
def maskBand2 (p : Point) : Word := tab2.getD p.val 0

theorem far1 (p q : Point) (ne : p ≠ q) : bit (maskBand1 p) q = true := by
  change bit ((fun v : Point => tab1.getD v.val 0) p) q = true
  rw [← band1,band_spec]
  exact decide_eq_true (dist_pos p q ne)

end PrivateMatch.Replay

namespace PrivateMatch.Replay
open Packing

abbrev Route := List (Word × Point)
def routed : Route → Word → Word
  | [],r => r
  | (mask,j)::rest,r => (mask &&& r.rotateRight j.val) ||| ((~~~mask) &&& routed rest r)

def fromPoint : Route → Point → Point
  | [],p => p
  | (mask,j)::rest,p => if bit mask p then j + p else fromPoint rest p

theorem turn (r : Word) (p j : Point) : bit (r.rotateRight j.val) p = bit r (j+p) := by
  unfold bit
  rw [BitVec.getLsbD_rotateRight_of_lt j.isLt,Fin.val_add]
  have a := j.isLt
  have b := p.isLt
  split <;> rename_i h
  · rw [Nat.mod_eq_of_lt (by omega : j.val+p.val<64)]
  · simp only [decide_eq_true b,Bool.true_and]
    congr 1
    omega

theorem readRoute (R : Route) (r : Word) (p : Point) : bit (routed R r) p = bit r (fromPoint R p) := by
  induction R with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨mask,j⟩
    change ((mask &&& r.rotateRight j.val) ||| (~~~mask &&& routed rest r)).getLsbD p.val = _
    rw [BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_and]
    change ((bit mask p && bit (r.rotateRight j.val) p) || (bit (~~~mask) p && bit (routed rest r) p)) = _
    rw [complement,turn,ih]
    cases eq : bit mask p <;> simp [fromPoint,eq]

theorem sameWord (m : Motion) (R : Route) (agreement : ∀ y, fromPoint R y=m.back y) (r : Word) :
    permWord m.back r = routed R r := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let y : Point := ⟨i,hi⟩
  change (permWord m.back r).getLsbD y.val = bit (routed R r) y
  rw [readRoute,agreement,permWord,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem _ _ (by simpa using y.isLt),List.getElem_ofFn]

def steady (s : State) (R : Route) : Bool :=
  routed R (inner s) == inner s &&
  s.pool.all (fun r => s.pool.contains (routed R r)) &&
  s.groups.all (fun g => s.groups.any (fun h => h.all (fun r => g.contains (routed R r))))

theorem stableOf (s : State) (m : Motion) (R : Route)
    (agrees : ∀ y, fromPoint R y=m.back y) (checked : steady s R=true) : stable s m := by
  simp only [steady,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.any_eq_true,
    List.contains_iff_mem] at checked
  obtain ⟨⟨domain,orderRows⟩,groupRows⟩ := checked
  refine ⟨?_,?_,?_⟩
  · intro p hp
    change bit (inner s) (m.f p) = true
    rw [←domain,readRoute,agrees,m.inv]
    exact hp
  · intro r hr
    rw [sameWord m R agrees]
    exact orderRows r hr
  · intro g hg
    obtain ⟨h,hh,ok⟩ := groupRows g hg
    exact ⟨h,hh,fun r hr => sameWord m R agrees r ▸ ok r hr⟩

end PrivateMatch.Replay

namespace PrivateMatch.CM
open Packing Replay
def f0 : Point → Point := table [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63]
def m0 : Motion := ⟨f0,f0,by decide +kernel⟩
def r0 : Route := []
theorem a0 : ∀ p, fromPoint r0 p=m0.back p := by decide +kernel
theorem t0 (s : State) : steady s r0=true → stable s m0 := stableOf s m0 r0 a0
def f1 : Point → Point := table [1,0,3,2,5,4,7,6,9,8,11,10,13,12,15,14,17,16,19,18,21,20,23,22,25,24,27,26,29,28,31,30,33,32,35,34,37,36,39,38,41,40,43,42,45,44,47,46,49,48,51,50,53,52,55,54,57,56,59,58,61,60,63,62]
def m1 : Motion := ⟨f1,f1,by decide +kernel⟩
def r1 : Route := [(0x5555555555555555,1),(0xaaaaaaaaaaaaaaaa,63)]
theorem a1 : ∀ p, fromPoint r1 p=m1.back p := by decide +kernel
theorem t1 (s : State) : steady s r1=true → stable s m1 := stableOf s m1 r1 a1
def f2 : Point → Point := table [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,63,62,61,60,59,58,57,56,55,54,53,52,51,50,49,48,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,32]
def m2 : Motion := ⟨f2,f2,by decide +kernel⟩
def r2 : Route := [(0x800000000000,1),(0x400000000000,3),(0x200000000000,5),(0x100000000000,7),(0x80000000000,9),(0x40000000000,11),(0x20000000000,13),(0x10000000000,15),(0x8000000000,17),(0x4000000000,19),(0x2000000000,21),(0x1000000000,23),(0x800000000,25),(0x400000000,27),(0x200000000,29),(0x100000000,31),(0x8000000000000000,33),(0x4000000000000000,35),(0x2000000000000000,37),(0x1000000000000000,39),(0x800000000000000,41),(0x400000000000000,43),(0x200000000000000,45),(0x100000000000000,47),(0x80000000000000,49),(0x40000000000000,51),(0x20000000000000,53),(0x10000000000000,55),(0x8000000000000,57),(0x4000000000000,59),(0x2000000000000,61),(0x1000000000000,63)]
theorem a2 : ∀ p, fromPoint r2 p=m2.back p := by decide +kernel
theorem t2 (s : State) : steady s r2=true → stable s m2 := stableOf s m2 r2 a2
def f4 : Point → Point := table [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63]
def m4 : Motion := ⟨f4,f4,by decide +kernel⟩
def r4 : Route := [(0xffff0000,16),(0xffff00000000,48)]
theorem a4 : ∀ p, fromPoint r4 p=m4.back p := by decide +kernel
theorem t4 (s : State) : steady s r4=true → stable s m4 := stableOf s m4 r4 a4
def f6 : Point → Point := table [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,63,62,61,60,59,58,57,56,55,54,53,52,51,50,49,48,31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16]
def b6 : Point → Point := table [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,63,62,61,60,59,58,57,56,55,54,53,52,51,50,49,48,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,32]
def m6 : Motion := ⟨f6,b6,by decide +kernel⟩
def r6 : Route := [(0x80000000,17),(0x40000000,19),(0x20000000,21),(0x10000000,23),(0x8000000,25),(0x4000000,27),(0x2000000,29),(0x1000000,31),(0x8000000000800000,33),(0x4000000000400000,35),(0x2000000000200000,37),(0x1000000000100000,39),(0x800000000080000,41),(0x400000000040000,43),(0x200000000020000,45),(0x100000000010000,47),(0xffff00000000,48),(0x80000000000000,49),(0x40000000000000,51),(0x20000000000000,53),(0x10000000000000,55),(0x8000000000000,57),(0x4000000000000,59),(0x2000000000000,61),(0x1000000000000,63)]
theorem a6 : ∀ p, fromPoint r6 p=m6.back p := by decide +kernel
theorem t6 (s : State) : steady s r6=true → stable s m6 := stableOf s m6 r6 a6
def f12 : Point → Point := table [0,1,2,3,4,5,6,7,16,17,18,19,20,21,22,23,8,9,10,11,12,13,14,15,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,48,49,50,51,52,53,54,55,40,41,42,43,44,45,46,47,56,57,58,59,60,61,62,63]
def m12 : Motion := ⟨f12,f12,by decide +kernel⟩
def r12 : Route := [(0xff000000ff00,8),(0xff000000ff0000,56)]
theorem a12 : ∀ p, fromPoint r12 p=m12.back p := by decide +kernel
theorem t12 (s : State) : steady s r12=true → stable s m12 := stableOf s m12 r12 a12
def f13 : Point → Point := table [1,0,3,2,5,4,7,6,17,16,19,18,21,20,23,22,9,8,11,10,13,12,15,14,25,24,27,26,29,28,31,30,33,32,35,34,37,36,39,38,49,48,51,50,53,52,55,54,41,40,43,42,45,44,47,46,57,56,59,58,61,60,63,62]
def m13 : Motion := ⟨f13,f13,by decide +kernel⟩
def r13 : Route := [(0x5500005555000055,1),(0xaa000000aa00,7),(0x550000005500,9),(0xaa000000aa0000,55),(0x55000000550000,57),(0xaa0000aaaa0000aa,63)]
theorem a13 : ∀ p, fromPoint r13 p=m13.back p := by decide +kernel
theorem t13 (s : State) : steady s r13=true → stable s m13 := stableOf s m13 r13 a13
def f14 : Point → Point := table [0,1,2,3,4,5,6,7,16,17,18,19,20,21,22,23,8,9,10,11,12,13,14,15,24,25,26,27,28,29,30,31,63,62,61,60,59,58,57,56,47,46,45,44,43,42,41,40,55,54,53,52,51,50,49,48,39,38,37,36,35,34,33,32]
def m14 : Motion := ⟨f14,f14,by decide +kernel⟩
def r14 : Route := [(0x8080000000000,1),(0x4040000000000,3),(0x2020000000000,5),(0x1010000000000,7),(0xff00,8),(0x8000000000,17),(0x4000000000,19),(0x2000000000,21),(0x1000000000,23),(0x800000000,25),(0x400000000,27),(0x200000000,29),(0x100000000,31),(0x8000000000000000,33),(0x4000000000000000,35),(0x2000000000000000,37),(0x1000000000000000,39),(0x800000000000000,41),(0x400000000000000,43),(0x200000000000000,45),(0x100000000000000,47),(0xff0000,56),(0x80800000000000,57),(0x40400000000000,59),(0x20200000000000,61),(0x10100000000000,63)]
theorem a14 : ∀ p, fromPoint r14 p=m14.back p := by decide +kernel
theorem t14 (s : State) : steady s r14=true → stable s m14 := stableOf s m14 r14 a14
def f16 : Point → Point := table [0,1,2,3,4,5,6,7,16,17,18,19,20,21,22,23,32,33,34,35,36,37,38,39,48,49,50,51,52,53,54,55,8,9,10,11,12,13,14,15,24,25,26,27,28,29,30,31,40,41,42,43,44,45,46,47,56,57,58,59,60,61,62,63]
def b16 : Point → Point := table [0,1,2,3,4,5,6,7,32,33,34,35,36,37,38,39,8,9,10,11,12,13,14,15,40,41,42,43,44,45,46,47,16,17,18,19,20,21,22,23,48,49,50,51,52,53,54,55,24,25,26,27,28,29,30,31,56,57,58,59,60,61,62,63]
def m16 : Motion := ⟨f16,b16,by decide +kernel⟩
def r16 : Route := [(0xff0000000000,8),(0xff000000,16),(0xff00,24),(0xff000000000000,40),(0xff00000000,48),(0xff0000,56)]
theorem a16 : ∀ p, fromPoint r16 p=m16.back p := by decide +kernel
theorem t16 (s : State) : steady s r16=true → stable s m16 := stableOf s m16 r16 a16
def f17 : Point → Point := table [1,0,3,2,5,4,7,6,17,16,19,18,21,20,23,22,33,32,35,34,37,36,39,38,49,48,51,50,53,52,55,54,9,8,11,10,13,12,15,14,25,24,27,26,29,28,31,30,41,40,43,42,45,44,47,46,57,56,59,58,61,60,63,62]
def b17 : Point → Point := table [1,0,3,2,5,4,7,6,33,32,35,34,37,36,39,38,9,8,11,10,13,12,15,14,41,40,43,42,45,44,47,46,17,16,19,18,21,20,23,22,49,48,51,50,53,52,55,54,25,24,27,26,29,28,31,30,57,56,59,58,61,60,63,62]
def m17 : Motion := ⟨f17,b17,by decide +kernel⟩
def r17 : Route := [(0x5500000000000055,1),(0xaa0000000000,7),(0x550000000000,9),(0xaa000000,15),(0x55000000,17),(0xaa00,23),(0x5500,25),(0xaa000000000000,39),(0x55000000000000,41),(0xaa00000000,47),(0x5500000000,49),(0xaa0000,55),(0x550000,57),(0xaa000000000000aa,63)]
theorem a17 : ∀ p, fromPoint r17 p=m17.back p := by decide +kernel
theorem t17 (s : State) : steady s r17=true → stable s m17 := stableOf s m17 r17 a17
def f18 : Point → Point := table [0,1,2,3,4,5,6,7,16,17,18,19,20,21,22,23,32,33,34,35,36,37,38,39,48,49,50,51,52,53,54,55,63,62,61,60,59,58,57,56,47,46,45,44,43,42,41,40,31,30,29,28,27,26,25,24,15,14,13,12,11,10,9,8]
def b18 : Point → Point := table [0,1,2,3,4,5,6,7,63,62,61,60,59,58,57,56,8,9,10,11,12,13,14,15,55,54,53,52,51,50,49,48,16,17,18,19,20,21,22,23,47,46,45,44,43,42,41,40,24,25,26,27,28,29,30,31,39,38,37,36,35,34,33,32]
def m18 : Motion := ⟨f18,b18,by decide +kernel⟩
def r18 : Route := [(0x80000000000,1),(0x40000000000,3),(0x20000000000,5),(0x10000000000,7),(0x80000000,17),(0x40000000,19),(0x20000000,21),(0x10000000,23),(0x8000000,25),(0x4000000,27),(0x2000000,29),(0x1000000,31),(0x8000000000000000,33),(0x4000000000000000,35),(0x2000000000000000,37),(0x1000000000000000,39),(0xff000000000000,40),(0x800000000008000,41),(0x400000000004000,43),(0x200000000002000,45),(0x100000000001000,47),(0xff00000000,48),(0x800,49),(0x400,51),(0x200,53),(0x100,55),(0xff0000,56),(0x800000000000,57),(0x400000000000,59),(0x200000000000,61),(0x100000000000,63)]
theorem a18 : ∀ p, fromPoint r18 p=m18.back p := by decide +kernel
theorem t18 (s : State) : steady s r18=true → stable s m18 := stableOf s m18 r18 a18
def f19 : Point → Point := table [1,0,3,2,5,4,7,6,17,16,19,18,21,20,23,22,33,32,35,34,37,36,39,38,49,48,51,50,53,52,55,54,62,63,60,61,58,59,56,57,46,47,44,45,42,43,40,41,30,31,28,29,26,27,24,25,14,15,12,13,10,11,8,9]
def b19 : Point → Point := table [1,0,3,2,5,4,7,6,62,63,60,61,58,59,56,57,9,8,11,10,13,12,15,14,54,55,52,53,50,51,48,49,17,16,19,18,21,20,23,22,46,47,44,45,42,43,40,41,25,24,27,26,29,28,31,30,38,39,36,37,34,35,32,33]
def m19 : Motion := ⟨f19,b19,by decide +kernel⟩
def r19 : Route := [(0x55,1),(0xc0000000000,2),(0x30000000000,6),(0xc0000000,18),(0x30000000,22),(0xc000000,26),(0x3000000,30),(0xc000000000000000,34),(0x3000000000000000,38),(0xaa000000000000,39),(0x55000000000000,41),(0xc0000000000c000,42),(0x300000000003000,46),(0xaa00000000,47),(0x5500000000,49),(0xc00,50),(0x300,54),(0xaa0000,55),(0x550000,57),(0xc00000000000,58),(0x300000000000,62),(0xaa,63)]
theorem a19 : ∀ p, fromPoint r19 p=m19.back p := by decide +kernel
theorem t19 (s : State) : steady s r19=true → stable s m19 := stableOf s m19 r19 a19
def f49 : Point → Point := table [1,0,3,2,9,8,11,10,5,4,7,6,13,12,15,14,17,16,19,18,25,24,27,26,21,20,23,22,29,28,31,30,33,32,35,34,41,40,43,42,37,36,39,38,45,44,47,46,49,48,51,50,57,56,59,58,53,52,55,54,61,60,63,62]
def m49 : Motion := ⟨f49,f49,by decide +kernel⟩
def r49 : Route := [(0x5005500550055005,1),(0xa000a000a000a0,3),(0x50005000500050,5),(0xa000a000a000a00,59),(0x500050005000500,61),(0xa00aa00aa00aa00a,63)]
theorem a49 : ∀ p, fromPoint r49 p=m49.back p := by decide +kernel
theorem t49 (s : State) : steady s r49=true → stable s m49 := stableOf s m49 r49 a49
def f53 : Point → Point := table [1,0,3,2,9,8,11,10,5,4,7,6,13,12,15,14,33,32,35,34,41,40,43,42,37,36,39,38,45,44,47,46,17,16,19,18,25,24,27,26,21,20,23,22,29,28,31,30,49,48,51,50,57,56,59,58,53,52,55,54,61,60,63,62]
def m53 : Motion := ⟨f53,f53,by decide +kernel⟩
def r53 : Route := [(0x5005000000005005,1),(0xa00000000000a0,3),(0x50000000000050,5),(0xa000000,11),(0x5000000,13),(0xa00a0000,15),(0x50050000,17),(0xa00000,19),(0x500000,21),(0xa0000000000,43),(0x50000000000,45),(0xa00a00000000,47),(0x500500000000,49),(0xa000000000,51),(0x5000000000,53),(0xa00000000000a00,59),(0x500000000000500,61),(0xa00a00000000a00a,63)]
theorem a53 : ∀ p, fromPoint r53 p=m53.back p := by decide +kernel
theorem t53 (s : State) : steady s r53=true → stable s m53 := stableOf s m53 r53 a53
def f55 : Point → Point := table [1,0,3,2,9,8,11,10,5,4,7,6,13,12,15,14,33,32,35,34,41,40,43,42,37,36,39,38,45,44,47,46,62,63,60,61,54,55,52,53,58,59,56,57,50,51,48,49,30,31,28,29,22,23,20,21,26,27,24,25,18,19,16,17]
def b55 : Point → Point := table [1,0,3,2,9,8,11,10,5,4,7,6,13,12,15,14,62,63,60,61,54,55,52,53,58,59,56,57,50,51,48,49,17,16,19,18,25,24,27,26,21,20,23,22,29,28,31,30,46,47,44,45,38,39,36,37,42,43,40,41,34,35,32,33]
def m55 : Motion := ⟨f55,b55,by decide +kernel⟩
def r55 : Route := [(0x5005,1),(0xa0,3),(0x50,5),(0xc0000000,18),(0x30000000,22),(0xcc00000,30),(0xc000000003300000,34),(0x3000000000000000,38),(0xc0000,42),(0xa0000000000,43),(0x50000000000,45),(0xcc0000000030000,46),(0xa00a00000000,47),(0x500500000000,49),(0x330000000000000,50),(0xa000000000,51),(0x5000000000,53),(0xc000000000000,58),(0xa00,59),(0x500,61),(0x3000000000000,62),(0xa00a,63)]
theorem a55 : ∀ p, fromPoint r55 p=m55.back p := by decide +kernel
theorem t55 (s : State) : steady s r55=true → stable s m55 := stableOf s m55 r55 a55
def f240 : Point → Point := table [0,1,4,5,2,3,6,7,8,9,12,13,10,11,14,15,16,17,20,21,18,19,22,23,24,25,28,29,26,27,30,31,32,33,36,37,34,35,38,39,40,41,44,45,42,43,46,47,48,49,52,53,50,51,54,55,56,57,60,61,58,59,62,63]
def m240 : Motion := ⟨f240,f240,by decide +kernel⟩
def r240 : Route := [(0xc0c0c0c0c0c0c0c,2),(0x3030303030303030,62)]
theorem a240 : ∀ p, fromPoint r240 p=m240.back p := by decide +kernel
theorem t240 (s : State) : steady s r240=true → stable s m240 := stableOf s m240 r240 a240
def f241 : Point → Point := table [1,0,5,4,3,2,7,6,9,8,13,12,11,10,15,14,17,16,21,20,19,18,23,22,25,24,29,28,27,26,31,30,33,32,37,36,35,34,39,38,41,40,45,44,43,42,47,46,49,48,53,52,51,50,55,54,57,56,61,60,59,58,63,62]
def m241 : Motion := ⟨f241,f241,by decide +kernel⟩
def r241 : Route := [(0x4949494949494949,1),(0x404040404040404,3),(0x2020202020202020,61),(0x9292929292929292,63)]
theorem a241 : ∀ p, fromPoint r241 p=m241.back p := by decide +kernel
theorem t241 (s : State) : steady s r241=true → stable s m241 := stableOf s m241 r241 a241
def f242 : Point → Point := table [0,1,4,5,2,3,6,7,8,9,12,13,10,11,14,15,16,17,20,21,18,19,22,23,24,25,28,29,26,27,30,31,63,62,59,58,61,60,57,56,55,54,51,50,53,52,49,48,47,46,43,42,45,44,41,40,39,38,35,34,37,36,33,32]
def m242 : Motion := ⟨f242,f242,by decide +kernel⟩
def r242 : Route := [(0x800000000000,1),(0xc0c0c0c,2),(0x400000000000,3),(0x280000000000,7),(0x140000000000,9),(0x20000000000,13),(0x10000000000,15),(0x8000000000,17),(0x4000000000,19),(0x2800000000,23),(0x1400000000,25),(0x200000000,29),(0x100000000,31),(0x8000000000000000,33),(0x4000000000000000,35),(0x2800000000000000,39),(0x1400000000000000,41),(0x200000000000000,45),(0x100000000000000,47),(0x80000000000000,49),(0x40000000000000,51),(0x28000000000000,55),(0x14000000000000,57),(0x2000000000000,61),(0x30303030,62),(0x1000000000000,63)]
theorem a242 : ∀ p, fromPoint r242 p=m242.back p := by decide +kernel
theorem t242 (s : State) : steady s r242=true → stable s m242 := stableOf s m242 r242 a242
def f252 : Point → Point := table [0,1,4,5,2,3,6,7,16,17,20,21,18,19,22,23,8,9,12,13,10,11,14,15,24,25,28,29,26,27,30,31,32,33,36,37,34,35,38,39,48,49,52,53,50,51,54,55,40,41,44,45,42,43,46,47,56,57,60,61,58,59,62,63]
def m252 : Motion := ⟨f252,f252,by decide +kernel⟩
def r252 : Route := [(0xc00000c0c00000c,2),(0x300000003000,6),(0xc3000000c300,8),(0xc0000000c00,10),(0x30000000300000,54),(0xc3000000c30000,56),(0xc0000000c0000,58),(0x3000003030000030,62)]
theorem a252 : ∀ p, fromPoint r252 p=m252.back p := by decide +kernel
theorem t252 (s : State) : steady s r252=true → stable s m252 := stableOf s m252 r252 a252
def f253 : Point → Point := table [1,0,5,4,3,2,7,6,17,16,21,20,19,18,23,22,9,8,13,12,11,10,15,14,25,24,29,28,27,26,31,30,33,32,37,36,35,34,39,38,49,48,53,52,51,50,55,54,41,40,45,44,43,42,47,46,57,56,61,60,59,58,63,62]
def m253 : Motion := ⟨f253,f253,by decide +kernel⟩
def r253 : Route := [(0x4900004949000049,1),(0x400000404000004,3),(0x200000002000,5),(0x920000009200,7),(0x490000004900,9),(0x40000000400,11),(0x20000000200000,53),(0x92000000920000,55),(0x49000000490000,57),(0x4000000040000,59),(0x2000002020000020,61),(0x9200009292000092,63)]
theorem a253 : ∀ p, fromPoint r253 p=m253.back p := by decide +kernel
theorem t253 (s : State) : steady s r253=true → stable s m253 := stableOf s m253 r253 a253
def f254 : Point → Point := table [0,1,4,5,2,3,6,7,16,17,20,21,18,19,22,23,8,9,12,13,10,11,14,15,24,25,28,29,26,27,30,31,63,62,59,58,61,60,57,56,47,46,43,42,45,44,41,40,55,54,51,50,53,52,49,48,39,38,35,34,37,36,33,32]
def m254 : Motion := ⟨f254,f254,by decide +kernel⟩
def r254 : Route := [(0x14140000000000,1),(0xc00000c,2),(0x2020000000000,5),(0x3000,6),(0x1010000000000,7),(0xc300,8),(0xc00,10),(0x8000000000,17),(0x4000000000,19),(0x2800000000,23),(0x1400000000,25),(0x200000000,29),(0x100000000,31),(0x8000000000000000,33),(0x4000000000000000,35),(0x2800000000000000,39),(0x1400000000000000,41),(0x200000000000000,45),(0x100000000000000,47),(0x300000,54),(0xc30000,56),(0x80800000000000,57),(0xc0000,58),(0x40400000000000,59),(0x30000030,62),(0x28280000000000,63)]
theorem a254 : ∀ p, fromPoint r254 p=m254.back p := by decide +kernel
theorem t254 (s : State) : steady s r254=true → stable s m254 := stableOf s m254 r254 a254
def f256 : Point → Point := table [0,1,4,5,2,3,6,7,16,17,20,21,18,19,22,23,32,33,36,37,34,35,38,39,48,49,52,53,50,51,54,55,8,9,12,13,10,11,14,15,24,25,28,29,26,27,30,31,40,41,44,45,42,43,46,47,56,57,60,61,58,59,62,63]
def b256 : Point → Point := table [0,1,4,5,2,3,6,7,32,33,36,37,34,35,38,39,8,9,12,13,10,11,14,15,40,41,44,45,42,43,46,47,16,17,20,21,18,19,22,23,48,49,52,53,50,51,54,55,24,25,28,29,26,27,30,31,56,57,60,61,58,59,62,63]
def m256 : Motion := ⟨f256,b256,by decide +kernel⟩
def r256 : Route := [(0xc0000000000000c,2),(0x300000000000,6),(0xc30000000000,8),(0xc0000000000,10),(0x30000000,14),(0xc3000000,16),(0xc000000,18),(0x3000,22),(0xc300,24),(0xc00,26),(0x30000000000000,38),(0xc3000000000000,40),(0xc000000000000,42),(0x3000000000,46),(0xc300000000,48),(0xc00000000,50),(0x300000,54),(0xc30000,56),(0xc0000,58),(0x3000000000000030,62)]
theorem a256 : ∀ p, fromPoint r256 p=m256.back p := by decide +kernel
theorem t256 (s : State) : steady s r256=true → stable s m256 := stableOf s m256 r256 a256
def f257 : Point → Point := table [1,0,5,4,3,2,7,6,17,16,21,20,19,18,23,22,33,32,37,36,35,34,39,38,49,48,53,52,51,50,55,54,9,8,13,12,11,10,15,14,25,24,29,28,27,26,31,30,41,40,45,44,43,42,47,46,57,56,61,60,59,58,63,62]
def b257 : Point → Point := table [1,0,5,4,3,2,7,6,33,32,37,36,35,34,39,38,9,8,13,12,11,10,15,14,41,40,45,44,43,42,47,46,17,16,21,20,19,18,23,22,49,48,53,52,51,50,55,54,25,24,29,28,27,26,31,30,57,56,61,60,59,58,63,62]
def m257 : Motion := ⟨f257,b257,by decide +kernel⟩
def r257 : Route := [(0x4900000000000049,1),(0x400000000000004,3),(0x200000000000,5),(0x920000000000,7),(0x490000000000,9),(0x40000000000,11),(0x20000000,13),(0x92000000,15),(0x49000000,17),(0x4000000,19),(0x2000,21),(0x9200,23),(0x4900,25),(0x400,27),(0x20000000000000,37),(0x92000000000000,39),(0x49000000000000,41),(0x4000000000000,43),(0x2000000000,45),(0x9200000000,47),(0x4900000000,49),(0x400000000,51),(0x200000,53),(0x920000,55),(0x490000,57),(0x40000,59),(0x2000000000000020,61),(0x9200000000000092,63)]
theorem a257 : ∀ p, fromPoint r257 p=m257.back p := by decide +kernel
theorem t257 (s : State) : steady s r257=true → stable s m257 := stableOf s m257 r257 a257
def f258 : Point → Point := table [0,1,4,5,2,3,6,7,16,17,20,21,18,19,22,23,32,33,36,37,34,35,38,39,48,49,52,53,50,51,54,55,63,62,59,58,61,60,57,56,47,46,43,42,45,44,41,40,31,30,27,26,29,28,25,24,15,14,11,10,13,12,9,8]
def b258 : Point → Point := table [0,1,4,5,2,3,6,7,63,62,59,58,61,60,57,56,8,9,12,13,10,11,14,15,55,54,51,50,53,52,49,48,16,17,20,21,18,19,22,23,47,46,43,42,45,44,41,40,24,25,28,29,26,27,30,31,39,38,35,34,37,36,33,32]
def m258 : Motion := ⟨f258,b258,by decide +kernel⟩
def r258 : Route := [(0x140000000000,1),(0xc,2),(0x20000000000,5),(0x10000000000,7),(0x80000000,17),(0x40000000,19),(0x28000000,23),(0x14000000,25),(0x2000000,29),(0x1000000,31),(0x8000000000000000,33),(0x4000000000000000,35),(0x30000000000000,38),(0x2800000000000000,39),(0xc3000000000000,40),(0x1400000000008000,41),(0xc000000000000,42),(0x4000,43),(0x200000000000000,45),(0x3000000000,46),(0x100000000002800,47),(0xc300000000,48),(0x1400,49),(0xc00000000,50),(0x200,53),(0x300000,54),(0x100,55),(0xc30000,56),(0x800000000000,57),(0xc0000,58),(0x400000000000,59),(0x30,62),(0x280000000000,63)]
theorem a258 : ∀ p, fromPoint r258 p=m258.back p := by decide +kernel
theorem t258 (s : State) : steady s r258=true → stable s m258 := stableOf s m258 r258 a258
def f259 : Point → Point := table [1,0,5,4,3,2,7,6,17,16,21,20,19,18,23,22,33,32,37,36,35,34,39,38,49,48,53,52,51,50,55,54,62,63,58,59,60,61,56,57,46,47,42,43,44,45,40,41,30,31,26,27,28,29,24,25,14,15,10,11,12,13,8,9]
def b259 : Point → Point := table [1,0,5,4,3,2,7,6,62,63,58,59,60,61,56,57,9,8,13,12,11,10,15,14,54,55,50,51,52,53,48,49,17,16,21,20,19,18,23,22,46,47,42,43,44,45,40,41,25,24,29,28,27,26,31,30,38,39,34,35,36,37,32,33]
def m259 : Motion := ⟨f259,b259,by decide +kernel⟩
def r259 : Route := [(0x49,1),(0x4,3),(0x30000000000,6),(0xc0000000,18),(0x3c000000,24),(0x3000000,30),(0xc000000000000000,34),(0x20000000000000,37),(0x92000000000000,39),(0x3c00000000000000,40),(0x49000000000000,41),(0xc000,42),(0x4000000000000,43),(0x2000000000,45),(0x300000000000000,46),(0x9200000000,47),(0x3c00,48),(0x4900000000,49),(0x400000000,51),(0x200000,53),(0x300,54),(0x920000,55),(0x490000,57),(0xc00000000000,58),(0x40000,59),(0x20,61),(0x92,63)]
theorem a259 : ∀ p, fromPoint r259 p=m259.back p := by decide +kernel
theorem t259 (s : State) : steady s r259=true → stable s m259 := stableOf s m259 r259 a259
def f577 : Point → Point := table [1,0,9,8,17,16,25,24,3,2,11,10,19,18,27,26,5,4,13,12,21,20,29,28,7,6,15,14,23,22,31,30,33,32,41,40,49,48,57,56,35,34,43,42,51,50,59,58,37,36,45,44,53,52,61,60,39,38,47,46,55,54,63,62]
def m577 : Motion := ⟨f577,f577,by decide +kernel⟩
def r577 : Route := [(0x4010040140100401,1),(0x80200800802008,5),(0x40100400401004,7),(0x802000008020,11),(0x401000004010,13),(0x8000000080,17),(0x4000000040,19),(0x200000002000000,45),(0x100000001000000,47),(0x802000008020000,51),(0x401000004010000,53),(0x2008020020080200,57),(0x1004010010040100,59),(0x8020080280200802,63)]
theorem a577 : ∀ p, fromPoint r577 p=m577.back p := by decide +kernel
theorem t577 (s : State) : steady s r577=true → stable s m577 := stableOf s m577 r577 a577
def f579 : Point → Point := table [1,0,9,8,17,16,25,24,3,2,11,10,19,18,27,26,5,4,13,12,21,20,29,28,7,6,15,14,23,22,31,30,62,63,54,55,46,47,38,39,60,61,52,53,44,45,36,37,58,59,50,51,42,43,34,35,56,57,48,49,40,41,32,33]
def m579 : Motion := ⟨f579,f579,by decide +kernel⟩
def r579 : Route := [(0x40100401,1),(0x802008,5),(0x401004,7),(0x30c3000000000,10),(0x8020,11),(0x4010,13),(0x80,17),(0x40,19),(0x30c00000000,20),(0x300000000,30),(0xc000000000000000,34),(0x30c0000000000000,44),(0x2000000,45),(0x1000000,47),(0x8020000,51),(0x4010000,53),(0xc30c00000000000,54),(0x20080200,57),(0x10040100,59),(0x80200802,63)]
theorem a579 : ∀ p, fromPoint r579 p=m579.back p := by decide +kernel
theorem t579 (s : State) : steady s r579=true → stable s m579 := stableOf s m579 r579 a579
def f589 : Point → Point := table [1,0,9,8,17,16,25,24,5,4,13,12,21,20,29,28,3,2,11,10,19,18,27,26,7,6,15,14,23,22,31,30,33,32,41,40,49,48,57,56,37,36,45,44,53,52,61,60,35,34,43,42,51,50,59,58,39,38,47,46,55,54,63,62]
def b589 : Point → Point := table [1,0,17,16,9,8,25,24,3,2,19,18,11,10,27,26,5,4,21,20,13,12,29,28,7,6,23,22,15,14,31,30,33,32,49,48,41,40,57,56,35,34,51,50,43,42,59,58,37,36,53,52,45,44,61,60,39,38,55,54,47,46,63,62]
def m589 : Motion := ⟨f589,b589,by decide +kernel⟩
def r589 : Route := [(0x4008000140080001,1),(0x4002000040020,3),(0x80001000800010,5),(0x40080000400800,7),(0x40000000400,9),(0x800000008000,11),(0x400800004008,13),(0x400000004,15),(0x8000000080,17),(0x4000000040,19),(0x200000002000000,45),(0x100000001000000,47),(0x2000000020000000,49),(0x1002000010020000,51),(0x1000000010000,53),(0x20000000200000,55),(0x10020000100200,57),(0x800010008000100,59),(0x400200004002000,61),(0x8000100280001002,63)]
theorem a589 : ∀ p, fromPoint r589 p=m589.back p := by decide +kernel
theorem t589 (s : State) : steady s r589=true → stable s m589 := stableOf s m589 r589 a589
def f591 : Point → Point := table [1,0,9,8,17,16,25,24,5,4,13,12,21,20,29,28,3,2,11,10,19,18,27,26,7,6,15,14,23,22,31,30,62,63,54,55,46,47,38,39,58,59,50,51,42,43,34,35,60,61,52,53,44,45,36,37,56,57,48,49,40,41,32,33]
def b591 : Point → Point := table [1,0,17,16,9,8,25,24,3,2,19,18,11,10,27,26,5,4,21,20,13,12,29,28,7,6,23,22,15,14,31,30,62,63,46,47,54,55,38,39,60,61,44,45,52,53,36,37,58,59,42,43,50,51,34,35,56,57,40,41,48,49,32,33]
def m591 : Motion := ⟨f591,b591,by decide +kernel⟩
def r591 : Route := [(0x40080001,1),(0xc0000000000,2),(0x40020,3),(0x800010,5),(0x400800,7),(0x300000000000,8),(0x400,9),(0x3000000000000,10),(0x8000,11),(0xc00000000,12),(0x4008,13),(0x4,15),(0x80,17),(0x3000000000,18),(0x40,19),(0x30000000000,20),(0x300000000,30),(0xc000000000000000,34),(0xc0000000000000,44),(0x2000000,45),(0xc00000000000000,46),(0x1000000,47),(0x20000000,49),(0x10020000,51),(0x3000000000000000,52),(0x10000,53),(0xc00000000000,54),(0x200000,55),(0xc000000000000,56),(0x100200,57),(0x8000100,59),(0x4002000,61),(0x30000000000000,62),(0x80001002,63)]
theorem a591 : ∀ p, fromPoint r591 p=m591.back p := by decide +kernel
theorem t591 (s : State) : steady s r591=true → stable s m591 := stableOf s m591 r591 a591
def f817 : Point → Point := table [1,0,17,16,9,8,25,24,3,2,19,18,11,10,27,26,5,4,21,20,13,12,29,28,7,6,23,22,15,14,31,30,33,32,49,48,41,40,57,56,35,34,51,50,43,42,59,58,37,36,53,52,45,44,61,60,39,38,55,54,47,46,63,62]
def b817 : Point → Point := table [1,0,9,8,17,16,25,24,5,4,13,12,21,20,29,28,3,2,11,10,19,18,27,26,7,6,15,14,23,22,31,30,33,32,41,40,49,48,57,56,37,36,45,44,53,52,61,60,35,34,43,42,51,50,59,58,39,38,47,46,55,54,63,62]
def m817 : Motion := ⟨f817,b817,by decide +kernel⟩
def r817 : Route := [(0x4000080140000801,1),(0x80040000800400,3),(0x40000800400008,5),(0x200400002004,7),(0x100000001000,9),(0x2000000020,11),(0x801000008010,13),(0x400000004000,15),(0x8000000080,17),(0x4000000040,19),(0x200000002000000,45),(0x100000001000000,47),(0x2000000020000,49),(0x801000008010000,51),(0x400000004000000,53),(0x8000000080000,55),(0x2004000020040000,57),(0x1000020010000200,59),(0x20010000200100,61),(0x8010000280100002,63)]
theorem a817 : ∀ p, fromPoint r817 p=m817.back p := by decide +kernel
theorem t817 (s : State) : steady s r817=true → stable s m817 := stableOf s m817 r817 a817
def f829 : Point → Point := table [1,0,17,16,9,8,25,24,5,4,21,20,13,12,29,28,3,2,19,18,11,10,27,26,7,6,23,22,15,14,31,30,33,32,49,48,41,40,57,56,37,36,53,52,45,44,61,60,35,34,51,50,43,42,59,58,39,38,55,54,47,46,63,62]
def m829 : Motion := ⟨f829,f829,by decide +kernel⟩
def r829 : Route := [(0x4004100140041001,1),(0x80002000800020,3),(0x40001000400010,5),(0x80000000800,9),(0x40000000400,11),(0x800800008008,13),(0x400400004004,15),(0x8000000080,17),(0x4000000040,19),(0x200000002000000,45),(0x100000001000000,47),(0x2002000020020000,49),(0x1001000010010000,51),(0x20000000200000,53),(0x10000000100000,55),(0x800020008000200,59),(0x400010004000100,61),(0x8008200280082002,63)]
theorem a829 : ∀ p, fromPoint r829 p=m829.back p := by decide +kernel
theorem t829 (s : State) : steady s r829=true → stable s m829 := stableOf s m829 r829 a829
def f831 : Point → Point := table [1,0,17,16,9,8,25,24,5,4,21,20,13,12,29,28,3,2,19,18,11,10,27,26,7,6,23,22,15,14,31,30,62,63,46,47,54,55,38,39,58,59,42,43,50,51,34,35,60,61,44,45,52,53,36,37,56,57,40,41,48,49,32,33]
def m831 : Motion := ⟨f831,f831,by decide +kernel⟩
def r831 : Route := [(0x40041001,1),(0x800020,3),(0x400010,5),(0x300000000000,6),(0x800,9),(0x400,11),(0x3000c00000000,12),(0x8008,13),(0x4004,15),(0x80,17),(0x33000000000,18),(0x40,19),(0x300000000,30),(0xc000000000000000,34),(0x2000000,45),(0xcc0000000000000,46),(0x1000000,47),(0x20020000,49),(0x10010000,51),(0x3000c00000000000,52),(0x200000,53),(0x100000,55),(0xc000000000000,58),(0x8000200,59),(0x4000100,61),(0x80082002,63)]
theorem a831 : ∀ p, fromPoint r831 p=m831.back p := by decide +kernel
theorem t831 (s : State) : steady s r831=true → stable s m831 := stableOf s m831 r831 a831
end PrivateMatch.CM

namespace PrivateMatch.CompactRoot0
open Packing Replay Symmetry Classify VerifiedBands
abbrev B := maskBand1
def s0 : State := ⟨15,0x3c3c3c3c3c3c3c3c,anchorPool 0 1,[[0x8181818181818181],[0x4242424242424242]]⟩
theorem g0_0 : stable s0 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g0_1 : stable s0 CM.m1 := CM.t1 _ (by decide +kernel)
theorem g0_240 : stable s0 CM.m240 := CM.t240 _ (by decide +kernel)
theorem g0_241 : stable s0 CM.m241 := CM.t241 _ (by decide +kernel)
theorem g0_12 : stable s0 CM.m12 := CM.t12 _ (by decide +kernel)
theorem g0_13 : stable s0 CM.m13 := CM.t13 _ (by decide +kernel)
theorem g0_252 : stable s0 CM.m252 := CM.t252 _ (by decide +kernel)
theorem g0_253 : stable s0 CM.m253 := CM.t253 _ (by decide +kernel)
theorem g0_16 : stable s0 CM.m16 := CM.t16 _ (by decide +kernel)
theorem g0_17 : stable s0 CM.m17 := CM.t17 _ (by decide +kernel)
theorem g0_256 : stable s0 CM.m256 := CM.t256 _ (by decide +kernel)
theorem g0_257 : stable s0 CM.m257 := CM.t257 _ (by decide +kernel)
theorem g0_259 : stable s0 CM.m259 := CM.t259 _ (by decide +kernel)
theorem g0_258 : stable s0 CM.m258 := CM.t258 _ (by decide +kernel)
theorem g0_19 : stable s0 CM.m19 := CM.t19 _ (by decide +kernel)
theorem g0_18 : stable s0 CM.m18 := CM.t18 _ (by decide +kernel)
def g0 : List {m // stable s0 m} := [⟨CM.m0,g0_0⟩,⟨CM.m1,g0_1⟩,⟨CM.m240,g0_240⟩,⟨CM.m241,g0_241⟩,⟨CM.m12,g0_12⟩,⟨CM.m13,g0_13⟩,⟨CM.m252,g0_252⟩,⟨CM.m253,g0_253⟩,⟨CM.m16,g0_16⟩,⟨CM.m17,g0_17⟩,⟨CM.m256,g0_256⟩,⟨CM.m257,g0_257⟩,⟨CM.m259,g0_259⟩,⟨CM.m258,g0_258⟩,⟨CM.m19,g0_19⟩,⟨CM.m18,g0_18⟩]
def s1 := yes B s0 10
theorem g1_0 : stable s1 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g1_4 : stable s1 CM.m4 := CM.t4 _ (by decide +kernel)
theorem g1_6 : stable s1 CM.m6 := CM.t6 _ (by decide +kernel)
def g1 : List {m // stable s1 m} := [⟨CM.m0,g1_0⟩,⟨CM.m4,g1_4⟩,⟨CM.m6,g1_6⟩]
def s2 := yes B s1 18
def s3 := yes B s2 29
def s4 := yes B s3 36
theorem p4 : ¬Good B s4 := packet B s4 [0] (by decide +kernel)
def s5 := no s3 (single 36)
def s6 := yes B s5 59
theorem p6 : ¬Good B s6 := packet B s6 [0] (by decide +kernel)
def s7 := no s5 (single 59)
def s8 := yes B s7 43
theorem p8 : ¬Good B s8 := packet B s8 (inflate [78,28,20,59,51,6,54,52,13,38,5,61,53,45]) (by decide +kernel)
def s9 := no s7 (single 43)
def s10 := yes B s9 44
theorem p10 : ¬Good B s10 := packet B s10 (inflate [77,28,12,54,38,6,53,51,21,59,5,36,52]) (by decide +kernel)
def s11 := no s9 (single 44)
theorem p11 : ¬Good B s11 := packet B s11 (inflate [76,28,12,59,43,6,46,21,38,5,61,53,75,28,20,46,38,6,43,13,59,5,36,74,12,66,12,66,12,0,62,54,46,28,21,13,38,6,59,61,5,73,12,66,12,66,51,43,35,28,21,13,59,6,38,5,0,61,36,53,52]) (by decide +kernel)
theorem p9 : ¬Good B s9 := divide B s9 44 (by decide) p10 p11
theorem p7 : ¬Good B s7 := divide B s7 43 (by decide) p8 p9
theorem p5 : ¬Good B s5 := divide B s5 59 (by decide) p6 p7
theorem p3 : ¬Good B s3 := divide B s3 36 (by decide) p4 p5
def s12 := no s2 (single 29)
def s13 := yes B s12 28
def s14 := yes B s13 36
theorem p14 : ¬Good B s14 := packet B s14 [0] (by decide +kernel)
def s15 := no s13 (single 36)
def s16 := yes B s15 59
theorem p16 : ¬Good B s16 := packet B s16 [0] (by decide +kernel)
def s17 := no s15 (single 59)
def s18 := yes B s17 37
theorem p18 : ¬Good B s18 := packet B s18 [0] (by decide +kernel)
def s19 := no s17 (single 37)
def s20 := yes B s19 43
theorem p20 : ¬Good B s20 := packet B s20 (inflate [77,61,59,52,35,22,14,5,51,28,6,45,53]) (by decide +kernel)
def s21 := no s19 (single 43)
def s22 := yes B s21 44
theorem p22 : ¬Good B s22 := packet B s22 (inflate [75,12,62,66,36,35,22,14,5,54,28,6,59,52]) (by decide +kernel)
def s23 := no s21 (single 44)
theorem p23 : ¬Good B s23 := packet B s23 (inflate [75,61,59,35,22,14,5,43,28,6,53,74,13,62,0,35,22,14,5,46,28,6,59,71,12,6,67,13,6,67,61,6,54,46,5,62,68,13,6,5,0,62,68,22,6,5,68,12,6,5,0,62,0,51,46,43,35,28,59,53,52]) (by decide +kernel)
theorem p21 : ¬Good B s21 := divide B s21 44 (by decide) p22 p23
theorem p19 : ¬Good B s19 := divide B s19 43 (by decide) p20 p21
theorem p17 : ¬Good B s17 := divide B s17 37 (by decide) p18 p19
theorem p15 : ¬Good B s15 := divide B s15 59 (by decide) p16 p17
theorem p13 : ¬Good B s13 := divide B s13 36 (by decide) p14 p15
def s24 := no s12 (single 28)
def s25 := yes B s24 35
theorem p25 : ¬Good B s25 := packet B s25 (inflate [75,21,14,13,53,45,28,6,5,75,38,66,38,66,51,43,35,60,59,28,22,14,54,46,72,46,38,59,0,22,21,54,28,60,69,13,46,28,60,69,54,46,60,28,0,6,22,14,5,53,45,62,61,37]) (by decide +kernel)
def s26 := no s24 (single 35)
def s27 := yes B s26 36
def s28 := yes B s27 59
theorem p28 : ¬Good B s28 := packet B s28 [0] (by decide +kernel)
def s29 := no s27 (single 59)
def s30 := yes B s29 43
theorem p30 : ¬Good B s30 := packet B s30 (inflate [75,35,6,54,51,52,22,13,61,14,62]) (by decide +kernel)
def s31 := no s29 (single 43)
def s32 := yes B s31 51
theorem p32 : ¬Good B s32 := packet B s32 (inflate [74,35,6,46,43,14,21,61,22,62]) (by decide +kernel)
def s33 := no s31 (single 51)
def s34 := yes B s33 61
theorem p34 : ¬Good B s34 := packet B s34 [0] (by decide +kernel)
def s35 := no s33 (single 61)
def s36 := yes B s35 13
theorem p36 : ¬Good B s36 := packet B s36 (inflate [72,51,43,35,4,59,69,53,54,69,28,20,0,53,4,54,35,59,43,22,21,61]) (by decide +kernel)
def s37 := no s35 (single 13)
def s38 := yes B s37 21
theorem p38 : ¬Good B s38 := packet B s38 (inflate [71,45,46,69,28,12,0,45,4,46,35,59,51,13,61]) (by decide +kernel)
def s39 := no s37 (single 21)
theorem p39 : ¬Good B s39 := packet B s39 (inflate [72,51,46,35,28,69,53,46,28,54,69,4,0,51,46,28,54,35,21,61,59,43,71,45,28,46,69,4,54,0,43,28,46,35,61,59,51,70,5,59,54,46,61,70,45,0,12,4,54,46,61,70,28,4,46,54,0,43,61,59,35,21,13]) (by decide +kernel)
theorem p37 : ¬Good B s37 := divide B s37 21 (by decide) p38 p39
theorem p35 : ¬Good B s35 := divide B s35 13 (by decide) p36 p37
theorem p33 : ¬Good B s33 := divide B s33 61 (by decide) p34 p35
theorem p31 : ¬Good B s31 := divide B s31 51 (by decide) p32 p33
theorem p29 : ¬Good B s29 := divide B s29 43 (by decide) p30 p31
theorem p27 : ¬Good B s27 := divide B s27 59 (by decide) p28 p29
def s40 := no s26 (single 36)
def s41 := yes B s40 59
def s42 := yes B s41 60
theorem p42 : ¬Good B s42 := packet B s42 [0] (by decide +kernel)
def s43 := no s41 (single 60)
def s44 := yes B s43 44
theorem p44 : ¬Good B s44 := packet B s44 (inflate [75,62,38,6,54,51,53,14,21,22,35]) (by decide +kernel)
def s45 := no s43 (single 44)
def s46 := yes B s45 52
theorem p46 : ¬Good B s46 := packet B s46 (inflate [74,62,38,6,46,43,22,13,14,35]) (by decide +kernel)
def s47 := no s45 (single 52)
def s48 := yes B s47 34
theorem p48 : ¬Good B s48 := packet B s48 [0] (by decide +kernel)
def s49 := no s47 (single 34)
def s50 := yes B s49 13
theorem p50 : ¬Good B s50 := packet B s50 (inflate [71,62,54,46,4,38,68,62,66,44,68,28,20,0,44,4,62,43,54,38,22,21]) (by decide +kernel)
def s51 := no s49 (single 13)
def s52 := yes B s51 21
theorem p52 : ¬Good B s52 := packet B s52 (inflate [69,62,66,52,68,28,12,0,52,4,62,51,46,38,13]) (by decide +kernel)
def s53 := no s51 (single 21)
theorem p53 : ¬Good B s53 := packet B s53 (inflate [72,62,51,46,43,28,66,62,67,44,28,68,6,51,0,44,28,62,43,21,54,38,68,62,68,52,43,28,68,6,0,52,43,28,62,51,46,38,70,52,0,12,4,62,51,43,68,5,51,43,69,28,4,43,51,0,46,62,38,21,13]) (by decide +kernel)
theorem p51 : ¬Good B s51 := divide B s51 21 (by decide) p52 p53
theorem p49 : ¬Good B s49 := divide B s49 13 (by decide) p50 p51
theorem p47 : ¬Good B s47 := divide B s47 34 (by decide) p48 p49
theorem p45 : ¬Good B s45 := divide B s45 52 (by decide) p46 p47
theorem p43 : ¬Good B s43 := divide B s43 44 (by decide) p44 p45
theorem p41 : ¬Good B s41 := divide B s41 60 (by decide) p42 p43
def s54 := no s40 (single 59)
def s55 := yes B s54 60
theorem p55 : ¬Good B s55 := packet B s55 (inflate [73,21,14,13,52,44,28,6,5,74,59,66,59,66,59,0,62,54,46,38,28,22,14,51,43,71,59,51,38,0,22,21,43,28,68,13,51,28,68,51,43,28,0,6,22,14,5,52,44,35]) (by decide +kernel)
def s56 := no s54 (single 60)
def s57 := yes B s56 34
theorem p57 : ¬Good B s57 := packet B s57 (inflate [73,52,45,44,28,6,21,13,5,72,52,44,28,53,45,54,46,70,59,6,69,14,0,53,52,28,6,54,44,22,21,68,52,0,46,14,13,70,38,46,66,22,21,44,28,54,69,14,52,28,46,0,21,13,53,45,5,62]) (by decide +kernel)
def s58 := no s56 (single 34)
def s59 := yes B s58 43
def s60 := yes B s59 44
theorem p60 : ¬Good B s60 := packet B s60 (inflate [75,38,28,53,52,6,62,54,51,22,14]) (by decide +kernel)
def s61 := no s59 (single 44)
def s62 := yes B s61 52
theorem p62 : ¬Good B s62 := packet B s62 (inflate [74,20,22,5,62,52,28,6,14,13]) (by decide +kernel)
def s63 := no s61 (single 52)
def s64 := yes B s63 61
theorem p64 : ¬Good B s64 := packet B s64 (inflate [70,38,6,68,22,0,52,28,6,51,14,5,13]) (by decide +kernel)
def s65 := no s63 (single 61)
def s66 := yes B s65 12
theorem p66 : ¬Good B s66 := packet B s66 (inflate [70,21,6,67,21,20,67,14,6,59,51,38,28,22]) (by decide +kernel)
def s67 := no s65 (single 12)
theorem p67 : ¬Good B s67 := packet B s67 (inflate [66,28,71,4,59,52,66,21,66,5,52,22,20,38,28,54,69,20,4,51,67,6,4,67,4,0,52,20,66,59,0,52,6,51,5,28,68,38,28,67,59,0,38,28,52,51,67,21,28,66,21,67,20,28,52,51,67,46,28,67,46,0,52,28,51,0,5,38,22,54,14]) (by decide +kernel)
theorem p65 : ¬Good B s65 := divide B s65 12 (by decide) p66 p67
theorem p63 : ¬Good B s63 := divide B s63 61 (by decide) p64 p65
theorem p61 : ¬Good B s61 := divide B s61 52 (by decide) p62 p63
theorem p59 : ¬Good B s59 := divide B s59 44 (by decide) p60 p61
def s68 := no s58 (single 43)
def s69 := yes B s68 44
def s70 := yes B s69 51
theorem p70 : ¬Good B s70 := packet B s70 (inflate [74,12,14,5,62,53,28,6,22,21]) (by decide +kernel)
def s71 := no s69 (single 51)
def s72 := yes B s71 20
theorem p72 : ¬Good B s72 := packet B s72 (inflate [71,43,66,43,13,12,68,12,6,54,38,62,59,28,14]) (by decide +kernel)
def s73 := no s71 (single 20)
theorem p73 : ¬Good B s73 := packet B s73 (inflate [66,28,72,4,62,53,38,66,13,67,5,62,53,14,12,59,28,51,70,12,4,54,67,6,4,67,4,0,53,12,66,38,6,54,5,28,62,67,43,28,69,38,0,59,28,62,54,53,67,13,62,66,28,68,12,28,62,54,53,68,43,28,67,43,0,53,28,54,62,0,5,59,14,51,22]) (by decide +kernel)
theorem p71 : ¬Good B s71 := divide B s71 20 (by decide) p72 p73
theorem p69 : ¬Good B s69 := divide B s69 51 (by decide) p70 p71
def s74 := no s68 (single 44)
def s75 := yes B s74 51
theorem p75 : ¬Good B s75 := packet B s75 (inflate [73,38,28,6,62,46,43,22,14,69,43,22,5,21,70,12,0,59,43,38,28,14,66,28,70,4,59,66,5,14,12,38,28,46,67,43,66,4,66,12,0,6,43,5,28,68,59,0,38,28,43,66,28,67,12,28,43,66,28,0,43,0,5,38,14,46,22,21,62,53]) (by decide +kernel)
def s76 := no s74 (single 51)
def s77 := yes B s76 52
theorem p77 : ¬Good B s77 := packet B s77 (inflate [71,21,20,66,46,38,62,59,28,22,66,28,71,4,62,38,67,5,62,22,20,59,28,43,68,46,66,4,66,20,0,6,46,5,28,62,69,38,0,59,28,62,46,66,28,68,20,28,62,46,67,28,0,46,62,0,5,59,22,43,14,13]) (by decide +kernel)
def s78 := no s76 (single 52)
theorem p78 : ¬Good B s78 := packet B s78 (inflate [69,46,66,4,0,22,21,38,28,68,51,66,4,0,22,21,59,28,0,54,43,68,4,0,14,59,28,68,4,0,14,38,28,0,51,46,69,46,28,14,54,67,22,51,66,22,0,51,46,43,0,5,21,13,62]) (by decide +kernel)
theorem p76 : ¬Good B s76 := divide B s76 52 (by decide) p77 p78
theorem p74 : ¬Good B s74 := divide B s74 51 (by decide) p75 p76
theorem p68 : ¬Good B s68 := divide B s68 44 (by decide) p69 p74
theorem p58 : ¬Good B s58 := divide B s58 43 (by decide) p59 p68
theorem p56 : ¬Good B s56 := divide B s56 34 (by decide) p57 p58
theorem p54 : ¬Good B s54 := divide B s54 60 (by decide) p55 p56
theorem p40 : ¬Good B s40 := divide B s40 59 (by decide) p41 p54
theorem p26 : ¬Good B s26 := divide B s26 36 (by decide) p27 p40
theorem p24 : ¬Good B s24 := divide B s24 35 (by decide) p25 p26
theorem p12 : ¬Good B s12 := divide B s12 28 (by decide) p13 p24
theorem p2 : ¬Good B s2 := divide B s2 29 (by decide) p3 p12
def s79 := no s1 0x2000000400040000
theorem g79_0 : stable s79 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g79_4 : stable s79 CM.m4 := CM.t4 _ (by decide +kernel)
theorem g79_6 : stable s79 CM.m6 := CM.t6 _ (by decide +kernel)
def g79 : List {m // stable s79 m} := [⟨CM.m0,g79_0⟩,⟨CM.m4,g79_4⟩,⟨CM.m6,g79_6⟩]
def s80 := yes B s79 19
def s81 := yes B s80 28
theorem p81 : ¬Good B s81 := packet B s81 (inflate [76,22,30,52,43,6,44,14,60,59,74,22,30,54,45,6,53,14,72,22,66,22,0,61,45,30,5,54,53,14,6,71,22,66,52,36,30,5,43,14,6,0,53,44,60,59,38,37,51,46]) (by decide +kernel)
def s82 := no s80 (single 28)
def s83 := yes B s82 29
theorem p83 : ¬Good B s83 := packet B s83 (inflate [77,36,52,43,5,61,51,21,60,59,72,61,54,45,5,36,46,21,72,61,36,52,51,21,5,70,61,36,45,21,5,0,51,46,60,59,38,37,53,44]) (by decide +kernel)
def s84 := no s82 (single 29)
def s85 := yes B s84 13
theorem p85 : ¬Good B s85 := packet B s85 (inflate [74,22,43,59,60,68,22,54,38,69,52,51,68,45,0,52,5,51,22,43,59,68,45,46,68,52,0,45,5,46,22,54,68,28,27,5,68,28,27,5,0,54,43,59,38,60,37,21,61,53,44,36]) (by decide +kernel)
def s86 := no s84 (single 13)
def s87 := yes B s86 20
def s88 := yes B s87 45
theorem p88 : ¬Good B s88 := packet B s88 [0] (by decide +kernel)
def s89 := no s87 (single 45)
def s90 := yes B s89 50
theorem p90 : ¬Good B s90 := packet B s90 [0] (by decide +kernel)
def s91 := no s89 (single 50)
def s92 := yes B s91 37
theorem p92 : ¬Good B s92 := packet B s92 (inflate [71,36,13,52,61,60,59]) (by decide +kernel)
def s93 := no s91 (single 37)
theorem p93 : ¬Good B s93 := packet B s93 (inflate [71,61,54,13,45,37,36,67,6,68,13,60,68,28,0,13,53,60,37,6,45,61,70,43,44,68,54,0,43,6,44,13,61,52,60,69,52,13,6,67,54,53,68,43,0,54,6,53,13,61,45,66,6,68,28,0,13,44,6,52,67,28,6,67,28,6,0,52,45,61,60,37,36,59]) (by decide +kernel)
theorem p91 : ¬Good B s91 := divide B s91 37 (by decide) p92 p93
theorem p89 : ¬Good B s89 := divide B s89 50 (by decide) p90 p91
theorem p87 : ¬Good B s87 := divide B s87 45 (by decide) p88 p89
def s94 := no s86 (single 20)
def s95 := yes B s94 35
theorem p95 : ¬Good B s95 := packet B s95 (inflate [72,22,13,5,60,59,46,6,71,37,22,51,46,5,6,73,13,0,12,60,59,54,51,37,45,71,54,44,66,44,13,60,22,51,59,69,54,45,59,51,0,5,37,6,46,61,53]) (by decide +kernel)
def s96 := no s94 (single 35)
def s97 := yes B s96 43
def s98 := yes B s97 60
theorem p98 : ¬Good B s98 := packet B s98 (inflate [72,22,13,5,37,38,51,6]) (by decide +kernel)
def s99 := no s97 (single 60)
theorem p99 : ¬Good B s99 := packet B s99 (inflate [73,27,5,59,38,51,46,13,6,72,52,46,22,6,59,13,51,71,46,52,45,66,52,66,46,66,46,0,5,52,45,22,59,13,51,69,28,13,67,27,59,66,46,13,54,45,69,28,27,66,27,22,59,54,67,52,0,5,59,66,59,0,54,46,13,6,51,38,37,53]) (by decide +kernel)
theorem p97 : ¬Good B s97 := divide B s97 60 (by decide) p98 p99
def s100 := no s96 (single 43)
def s101 := yes B s100 45
theorem p101 : ¬Good B s101 := packet B s101 (inflate [74,13,28,6,60,37,61,53,22,5,72,12,0,52,61,13,5,37,22,53,71,54,43,66,54,66,54,43,13,37,61,22,69,22,52,43,61,69,28,0,13,61,37,52,66,52,22,5,60,53,59,51]) (by decide +kernel)
def s102 := no s100 (single 45)
def s103 := yes B s102 50
theorem p103 : ¬Good B s103 := packet B s103 (inflate [72,43,53,13,5,60,22,70,53,54,43,67,53,54,67,45,0,5,54,43,13,60,22,69,27,60,66,53,22,54,45,69,27,28,66,28,13,60,45,67,53,0,6,60,66,53,45,22,5,37,38,61]) (by decide +kernel)
def s104 := no s102 (single 50)
def s105 := yes B s104 52
theorem p105 : ¬Good B s105 := packet B s105 (inflate [70,43,22,6,38,13,71,61,37,52,45,66,52,67,37,6,66,43,0,5,52,45,22,38,13,67,52,13,67,13,52,43,68,27,0,22,38,43,66,38,0,43,13,6,59,60]) (by decide +kernel)
def s106 := no s104 (single 52)
def s107 := yes B s106 60
theorem p107 : ¬Good B s107 := packet B s107 (inflate [68,37,60,52,69,43,0,13,37,22,38,68,52,43,38,0,5,60,6]) (by decide +kernel)
def s108 := no s106 (single 60)
theorem p108 : ¬Good B s108 := packet B s108 (inflate [68,12,66,54,52,22,13,68,6,13,22,67,27,66,27,13,52,66,27,0,12,66,43,6,66,43,0,13,52,22,60,59,67,12,13,68,43,22,13,67,22,43,66,43,13,60,59,67,12,66,12,22,54,66,5,66,45,0,22,54,13,67,13,45,66,6,0,45,22,0,60,59,38,37]) (by decide +kernel)
theorem p106 : ¬Good B s106 := divide B s106 60 (by decide) p107 p108
theorem p104 : ¬Good B s104 := divide B s104 52 (by decide) p105 p106
theorem p102 : ¬Good B s102 := divide B s102 50 (by decide) p103 p104
theorem p100 : ¬Good B s100 := divide B s100 45 (by decide) p101 p102
theorem p96 : ¬Good B s96 := divide B s96 43 (by decide) p97 p100
theorem p94 : ¬Good B s94 := divide B s94 35 (by decide) p95 p96
theorem p86 : ¬Good B s86 := divide B s86 20 (by decide) p87 p94
theorem p84 : ¬Good B s84 := divide B s84 13 (by decide) p85 p86
theorem p82 : ¬Good B s82 := divide B s82 29 (by decide) p83 p84
theorem p80 : ¬Good B s80 := divide B s80 28 (by decide) p81 p82
def s109 := no s79 0x1000000800080000
theorem g109_0 : stable s109 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g109_4 : stable s109 CM.m4 := CM.t4 _ (by decide +kernel)
theorem g109_6 : stable s109 CM.m6 := CM.t6 _ (by decide +kernel)
def g109 : List {m // stable s109 m} := [⟨CM.m0,g109_0⟩,⟨CM.m4,g109_4⟩,⟨CM.m6,g109_6⟩]
def s110 := yes B s109 20
def s111 := yes B s110 44
theorem p111 : ¬Good B s111 := packet B s111 (inflate [76,3,54,46,38,6,68,13,6,3,69,29,13,4,67,4,3,46,54,44,66,29,68,46,44,0,29,6,38,27,28,14,59,30,60,52,51]) (by decide +kernel)
def s112 := no s110 (single 44)
def s113 := yes B s112 45
theorem p113 : ¬Good B s113 := packet B s113 (inflate [73,29,4,37,30,70,13,5,53,4,37,66,29,67,5,4,68,5,4,53,43,67,27,0,13,4,29,37,30,59,60,28,51,52]) (by decide +kernel)
def s114 := no s112 (single 45)
def s115 := yes B s114 50
theorem p115 : ¬Good B s115 := packet B s115 (inflate [71,29,4,60,30,71,13,5,52,44,4,60,66,29,69,27,5,4,68,27,14,6,67,5,4,52,54,44,67,27,66,27,0,14,13,4,29,60,30,38,37,28]) (by decide +kernel)
def s116 := no s114 (single 50)
theorem p116 : ¬Good B s116 := packet B s116 (inflate [73,3,59,43,6,67,3,67,4,3,53,43,66,29,66,6,59,27,28,14,38,30,37,70,59,38,28,60,37,68,13,60,30,67,13,30,68,13,66,13,0,59,38,30,28,60,37,14,52]) (by decide +kernel)
theorem p114 : ¬Good B s114 := divide B s114 50 (by decide) p115 p116
theorem p112 : ¬Good B s112 := divide B s112 45 (by decide) p113 p114
theorem p110 : ¬Good B s110 := divide B s110 44 (by decide) p111 p112
def s117 := no s109 0x800001000100000
theorem g117_0 : stable s117 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g117_4 : stable s117 CM.m4 := CM.t4 _ (by decide +kernel)
theorem g117_6 : stable s117 CM.m6 := CM.t6 _ (by decide +kernel)
def g117 : List {m // stable s117 m} := [⟨CM.m0,g117_0⟩,⟨CM.m4,g117_4⟩,⟨CM.m6,g117_6⟩]
def s118 := yes B s117 21
def s119 := yes B s118 44
theorem p119 : ¬Good B s119 := packet B s119 (inflate [72,38,30,27,12,29,28,44,71,28,14,30,27,59,69,13,67,13,53,46,14,29,69,5,53,66,53,46,12,14,67,38,27,66,53,0,30,66,53,0,30,27,14,29,28,59,44,52,51]) (by decide +kernel)
def s120 := no s118 (single 44)
def s121 := yes B s120 45
theorem p121 : ¬Good B s121 := packet B s121 (inflate [72,59,30,27,12,29,28,53,72,44,4,59,53,13,29,70,27,0,44,12,5,53,59,68,27,13,59,67,27,66,4,13,59,53,29,28,51,52]) (by decide +kernel)
def s122 := no s120 (single 45)
def s123 := yes B s122 50
theorem p123 : ¬Good B s123 := packet B s123 (inflate [71,14,66,5,53,4,44,38,13,29,70,27,66,4,53,12,5,44,38,68,27,13,66,27,67,5,4,13,44,38,29,28]) (by decide +kernel)
def s124 := no s122 (single 50)
theorem p124 : ¬Good B s124 := packet B s124 (inflate [70,28,14,30,27,69,13,44,14,29,68,44,12,14,66,27,66,27,14,29,28,53,38,68,27,66,27,0,53,44,38,28,69,38,53,27,67,38,27,0,53,44,28,0,14,13,52]) (by decide +kernel)
theorem p122 : ¬Good B s122 := divide B s122 50 (by decide) p123 p124
theorem p120 : ¬Good B s120 := divide B s120 45 (by decide) p121 p122
theorem p118 : ¬Good B s118 := divide B s118 44 (by decide) p119 p120
def s125 := no s117 0x400002000200000
theorem p125 : ¬Good B s125 := packet B s125 [0] (by decide +kernel)
theorem p117 : ¬Good B s117 := symDivide B s117 21 0x400002000200000 far1 g117 (by decide +kernel) (by decide) p118 p125
theorem p109 : ¬Good B s109 := symDivide B s109 20 0x800001000100000 far1 g109 (by decide +kernel) (by decide) p110 p117
theorem p79 : ¬Good B s79 := symDivide B s79 19 0x1000000800080000 far1 g79 (by decide +kernel) (by decide) p80 p109
theorem p1 : ¬Good B s1 := symDivide B s1 18 0x2000000400040000 far1 g1 (by decide +kernel) (by decide) p2 p79
def s126 := no s0 0x3c00003c003c3c00
theorem p126 : ¬Good B s126 := packet B s126 [0] (by decide +kernel)
theorem p0 : ¬Good B s0 := symDivide B s0 10 0x3c00003c003c3c00 far1 g0 (by decide +kernel) (by decide) p1 p126
theorem done : ¬normalized 0 := by
  intro h
  apply p0
  change Possible 15 (remaining 1 0 1 (repA 0) (repB 0)) (anchorPool 0 1) (needs 0 1 (repA 0) (repB 0)) (Symmetry.band 1) at h
  have hd : remaining 1 0 1 (repA 0) (repB 0) = 0x3c3c3c3c3c3c3c3c := by decide +kernel
  have hw : needs 0 1 (repA 0) (repB 0) = [[0x8181818181818181],[0x4242424242424242]] := by decide +kernel
  rw [hd,hw,band1] at h
  exact h
end PrivateMatch.CompactRoot0

namespace PrivateMatch.CompactRoot1
open Packing Replay Symmetry Classify VerifiedBands
abbrev B := maskBand1
def s0 : State := ⟨15,0x3a5c3a5c3a5c3a5c,anchorPool 0 1,[[0x8181818181818181],[0x4422442244224422]]⟩
theorem g0_0 : stable s0 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g0_49 : stable s0 CM.m49 := CM.t49 _ (by decide +kernel)
theorem g0_4 : stable s0 CM.m4 := CM.t4 _ (by decide +kernel)
theorem g0_53 : stable s0 CM.m53 := CM.t53 _ (by decide +kernel)
theorem g0_55 : stable s0 CM.m55 := CM.t55 _ (by decide +kernel)
theorem g0_6 : stable s0 CM.m6 := CM.t6 _ (by decide +kernel)
def g0 : List {m // stable s0 m} := [⟨CM.m0,g0_0⟩,⟨CM.m49,g0_49⟩,⟨CM.m4,g0_4⟩,⟨CM.m53,g0_53⟩,⟨CM.m55,g0_55⟩,⟨CM.m6,g0_6⟩]
def s1 := yes B s0 18
theorem g1_0 : stable s1 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g1_2 : stable s1 CM.m2 := CM.t2 _ (by decide +kernel)
def g1 : List {m // stable s1 m} := [⟨CM.m0,g1_0⟩,⟨CM.m2,g1_2⟩]
def s2 := yes B s1 34
def s3 := yes B s2 57
def s4 := yes B s3 52
theorem p4 : ¬Good B s4 := packet B s4 (inflate [75,20,7,52,46,30,12,45,29,14,13]) (by decide +kernel)
def s5 := no s3 (single 52)
def s6 := yes B s5 12
theorem p6 : ¬Good B s6 := packet B s6 (inflate [76,60,4,61,39,23,55,44,37,28,21,12]) (by decide +kernel)
def s7 := no s5 (single 12)
def s8 := yes B s7 11
theorem p8 : ¬Good B s8 := packet B s8 [0] (by decide +kernel)
def s9 := no s7 (single 11)
def s10 := yes B s9 28
theorem p10 : ¬Good B s10 := packet B s10 (inflate [72,21,20,10,67,5,66,21,71,60,7,4,52,20,46,70,23,4,52,20,67,52,20,0,7,5,46,21,14,10,45,39,55,44,28,37]) (by decide +kernel)
def s11 := no s9 (single 28)
def s12 := yes B s11 44
theorem p12 : ¬Good B s12 := packet B s12 (inflate [72,44,30,14,7,55,23,69,36,10,66,5,66,37,66,37,70,60,7,4,52,36,69,26,4,52,36,67,52,36,0,7,5,37,30,14,10,23,55,44,28,21]) (by decide +kernel)
def s13 := no s11 (single 44)
def s14 := yes B s13 20
theorem p14 : ¬Good B s14 := packet B s14 (inflate [68,61,52,68,20,10,52,74,26,20,7,55,44,39,10,67,20,10,61,52,46,37,28,14]) (by decide +kernel)
def s15 := no s13 (single 20)
def s16 := yes B s15 36
theorem p16 : ¬Good B s16 := packet B s16 (inflate [68,61,52,74,36,20,7,55,28,23,10,68,36,23,10,61,52,30,44,14]) (by decide +kernel)
def s17 := no s15 (single 36)
theorem p17 : ¬Good B s17 := packet B s17 (inflate [66,28,69,5,55,23,7,68,5,67,23,68,30,26,23,20,52,68,60,52,66,39,23,7,5,55,10,44,28,14,67,44,28,67,44,28,66,44,70,42,23,66,26,66,23,0,62,46,30,0,4,52,10,44,28,67,44,28,5,55,14,61]) (by decide +kernel)
theorem p15 : ¬Good B s15 := divide B s15 36 (by decide) p16 p17
theorem p13 : ¬Good B s13 := divide B s13 20 (by decide) p14 p15
theorem p11 : ¬Good B s11 := divide B s11 44 (by decide) p12 p13
theorem p9 : ¬Good B s9 := divide B s9 28 (by decide) p10 p11
theorem p7 : ¬Good B s7 := divide B s7 11 (by decide) p8 p9
theorem p5 : ¬Good B s5 := divide B s5 12 (by decide) p6 p7
theorem p3 : ¬Good B s3 := divide B s3 52 (by decide) p4 p5
def s18 := no s2 (single 57)
def s19 := yes B s18 52
def s20 := yes B s19 12
theorem p20 : ¬Good B s20 := packet B s20 (inflate [74,39,23,68,39,30,23,12,62,7,44,42,28,26,60]) (by decide +kernel)
def s21 := no s19 (single 12)
def s22 := yes B s21 59
theorem p22 : ¬Good B s22 := packet B s22 (inflate [71,42,23,67,39,26,69,61,52,39,23,66,61,67,61,52,67,42,39,26,23,10,46,30,7,45,29,14]) (by decide +kernel)
def s23 := no s21 (single 59)
def s24 := yes B s23 6
theorem p24 : ¬Good B s24 := packet B s24 [0] (by decide +kernel)
def s25 := no s23 (single 6)
def s26 := yes B s25 25
theorem p26 : ¬Good B s26 := packet B s26 (inflate [69,5,52,45,29,73,20,62,12,66,23,69,28,0,21,0,10,39,66,28,20,62,23,12,5,46,42,67,20,5,67,36,69,20,0,21,12,0,61,36,23,5,46,42,29,14,52,45,44]) (by decide +kernel)
def s27 := no s25 (single 25)
def s28 := yes B s27 41
theorem p28 : ¬Good B s28 := packet B s28 (inflate [69,5,52,45,29,72,20,62,12,66,39,70,36,23,20,62,39,12,5,66,20,70,36,23,0,37,12,0,61,39,20,5,45,30,14,52,29,28]) (by decide +kernel)
def s29 := no s27 (single 41)
def s30 := yes B s29 13
theorem p30 : ¬Good B s30 := packet B s30 (inflate [66,23,69,39,29,66,12,0,45,68,12,5,39,67,39,36,29,23,20,44,28,52]) (by decide +kernel)
def s31 := no s29 (single 13)
def s32 := yes B s31 27
theorem p32 : ¬Good B s32 := packet B s32 (inflate [73,10,62,52,5,44,39,23,69,30,62,61,52,67,61,67,61,39,67,21,39,67,21,39,66,30,62,61,44,5,52,23,29,45]) (by decide +kernel)
def s33 := no s31 (single 27)
def s34 := yes B s33 28
theorem p34 : ¬Good B s34 := packet B s34 (inflate [71,20,0,10,62,52,46,12,68,23,5,52,67,12,67,45,23,66,23,67,20,0,10,62,45,12,5,52,46,39,44]) (by decide +kernel)
def s35 := no s33 (single 28)
theorem p35 : ¬Good B s35 := packet B s35 (inflate [71,10,62,52,5,39,23,68,62,61,52,67,61,67,20,23,67,20,23,66,20,62,61,5,52,39,45,67,30,12,66,52,68,39,67,36,0,10,62,12,5,52,30,23,67,12,68,20,0,12,23,39,5,52,69,39,23,5,52,69,39,23,5,67,20,0,10,5,62,52,46,30,45,44]) (by decide +kernel)
theorem p33 : ¬Good B s33 := divide B s33 28 (by decide) p34 p35
theorem p31 : ¬Good B s31 := divide B s31 27 (by decide) p32 p33
theorem p29 : ¬Good B s29 := divide B s29 13 (by decide) p30 p31
theorem p27 : ¬Good B s27 := divide B s27 41 (by decide) p28 p29
theorem p25 : ¬Good B s25 := divide B s25 25 (by decide) p26 p27
theorem p23 : ¬Good B s23 := divide B s23 6 (by decide) p24 p25
theorem p21 : ¬Good B s21 := divide B s21 59 (by decide) p22 p23
theorem p19 : ¬Good B s19 := divide B s19 12 (by decide) p20 p21
def s36 := no s18 (single 52)
def s37 := yes B s36 11
def s38 := yes B s37 6
theorem p38 : ¬Good B s38 := packet B s38 (inflate [77,21,55,52,42,26,60,67,14,66,20,68,21,66,21,20,42,26,14,60,52,13,46,30,45,29,61,62]) (by decide +kernel)
def s39 := no s37 (single 6)
def s40 := yes B s39 12
theorem p40 : ¬Good B s40 := packet B s40 (inflate [70,26,39,23,73,45,42,39,37,28,30,46,26,71,29,21,46,42,30,67,55,42,39,26,23,61,60,62]) (by decide +kernel)
def s41 := no s39 (single 12)
def s42 := yes B s41 60
theorem p42 : ¬Good B s42 := packet B s42 (inflate [71,26,21,14,67,55,14,68,42,21,14,69,37,21,14,42,26,60,52,39,23,5]) (by decide +kernel)
def s43 := no s41 (single 60)
def s44 := yes B s43 61
theorem p44 : ¬Good B s44 := packet B s44 (inflate [69,26,67,42,21,67,26,66,42,68,42,26,60,37,21,52,45,29,39,23,5]) (by decide +kernel)
def s45 := no s43 (single 61)
def s46 := yes B s45 28
theorem p46 : ¬Good B s46 := packet B s46 (inflate [71,45,44,46,52,42,60,72,23,55,52,45,46,42,72,55,46,44,26,23,52,42,70,55,52,26,23,69,26,23,52,46,45,42,37,5,60,39]) (by decide +kernel)
def s47 := no s45 (single 28)
def s48 := yes B s47 44
theorem p48 : ¬Good B s48 := packet B s48 (inflate [70,28,30,52,26,60,71,39,55,52,30,26,71,42,30,28,39,52,26,70,42,39,52,30,26,21,5,60,23]) (by decide +kernel)
def s49 := no s47 (single 44)
def s50 := yes B s49 4
theorem p50 : ¬Good B s50 := packet B s50 (inflate [70,55,46,39,52,42,69,55,23,52,26,69,23,55,42,52,68,20,55,52,68,20,66,20,14,60,68,20,14,66,14,0,39,23,60,55,52,42,26,46,30]) (by decide +kernel)
def s51 := no s49 (single 4)
theorem p51 : ¬Good B s51 := packet B s51 (inflate [69,30,14,68,39,37,68,39,37,14,30,26,60,52,46,68,55,69,46,55,42,37,60,52,39,68,46,14,69,21,14,46,42,60,52,70,55,26,21,60,52,69,42,26,52,67,42,52,0,37,21,60,46,39,30,23]) (by decide +kernel)
theorem p49 : ¬Good B s49 := divide B s49 4 (by decide) p50 p51
theorem p47 : ¬Good B s47 := divide B s47 44 (by decide) p48 p49
theorem p45 : ¬Good B s45 := divide B s45 28 (by decide) p46 p47
theorem p43 : ¬Good B s43 := divide B s43 61 (by decide) p44 p45
theorem p41 : ¬Good B s41 := divide B s41 60 (by decide) p42 p43
theorem p39 : ¬Good B s39 := divide B s39 12 (by decide) p40 p41
theorem p37 : ¬Good B s37 := divide B s37 6 (by decide) p38 p39
def s52 := no s36 (single 11)
def s53 := yes B s52 12
def s54 := yes B s53 59
theorem p54 : ¬Good B s54 := packet B s54 (inflate [73,28,26,37,21,7,4,62,61,70,28,62,37,21,72,39,28,26,4,62,37,70,42,29,4,62,68,28,66,44,42,4,67,28,4,0,42,26,62,39,37,23,21,7,61,55]) (by decide +kernel)
def s55 := no s53 (single 59)
def s56 := yes B s55 27
theorem p56 : ¬Good B s56 := packet B s56 (inflate [75,45,30,29,55,42,46,44,21,68,55,39,42,68,45,42,44,67,39,55,66,44,71,36,4,30,29,46,69,30,29,4,0,37,0,26,46,39,44,55,42,23,21,7,61,62]) (by decide +kernel)
def s57 := no s55 (single 27)
def s58 := yes B s57 43
theorem p58 : ¬Good B s58 := packet B s58 (inflate [72,29,55,26,37,30,66,37,67,55,23,66,29,71,20,4,46,45,30,69,45,20,4,0,42,0,21,30,23,55,39,37,26,7,61,62]) (by decide +kernel)
def s59 := no s57 (single 43)
def s60 := yes B s59 61
theorem p60 : ¬Good B s60 := packet B s60 [0] (by decide +kernel)
def s61 := no s59 (single 61)
def s62 := yes B s61 25
theorem p62 : ¬Good B s62 := packet B s62 (inflate [68,37,73,29,52,46,36,4,55,7,42,69,39,7,4,55,68,45,46,68,36,0,5,0,45,4,46,7,55,42,37,23,21,61]) (by decide +kernel)
def s63 := no s61 (single 25)
def s64 := yes B s63 41
theorem p64 : ¬Good B s64 := packet B s64 (inflate [75,45,52,30,20,4,55,7,39,69,29,30,68,20,0,5,0,29,4,30,7,55,39,21,37,61]) (by decide +kernel)
def s65 := no s63 (single 41)
def s66 := yes B s65 6
theorem p66 : ¬Good B s66 := packet B s66 (inflate [66,10,67,37,46,66,37,69,29,0,10,55,46,37,30,21,61]) (by decide +kernel)
def s67 := no s65 (single 6)
def s68 := yes B s67 20
theorem p68 : ¬Good B s68 := packet B s68 (inflate [66,39,66,23,66,23,67,14,66,39,23,67,39,23,66,23,20,4,66,4,66,39,23,10,52,46,30,69,4,52,30,46,66,55,68,20,4,30,67,4,30,0,45,0,10,55,46,39,37,61]) (by decide +kernel)
def s69 := no s67 (single 20)
theorem p69 : ¬Good B s69 := packet B s69 (inflate [70,4,52,46,30,66,55,68,52,0,29,4,46,67,4,46,0,29,0,10,55,30,23,61,70,29,0,20,0,5,4,46,30,61,70,52,0,39,4,30,46,0,23,61,55,37]) (by decide +kernel)
theorem p67 : ¬Good B s67 := divide B s67 20 (by decide) p68 p69
theorem p65 : ¬Good B s65 := divide B s65 6 (by decide) p66 p67
theorem p63 : ¬Good B s63 := divide B s63 41 (by decide) p64 p65
theorem p61 : ¬Good B s61 := divide B s61 25 (by decide) p62 p63
theorem p59 : ¬Good B s59 := divide B s59 61 (by decide) p60 p61
theorem p57 : ¬Good B s57 := divide B s57 43 (by decide) p58 p59
theorem p55 : ¬Good B s55 := divide B s55 27 (by decide) p56 p57
theorem p53 : ¬Good B s53 := divide B s53 59 (by decide) p54 p55
def s70 := no s52 (single 12)
def s71 := yes B s70 59
def s72 := yes B s71 60
theorem p72 : ¬Good B s72 := packet B s72 (inflate [72,21,55,52,44,28,14,10,73,30,29,37,21,14,5,39,23,70,39,37,28,26,69,44,42,29,21,70,26,0,5,46,45,30,29,66,26,67,37,5,0,26,21,55,39,23,14,10,7]) (by decide +kernel)
def s73 := no s71 (single 60)
def s74 := yes B s73 28
theorem p74 : ¬Good B s74 := packet B s74 (inflate [74,44,42,28,14,55,46,10,45,37,68,42,23,10,70,46,44,10,45,42,72,20,4,62,42,14,46,45,66,23,67,23,68,20,14,4,68,14,5,4,23,62,46,68,42,67,20,4,28,62,14,69,62,46,28,14,68,62,14,46,42,23,10,45,55,39,37,7]) (by decide +kernel)
def s75 := no s73 (single 28)
def s76 := yes B s75 44
theorem p76 : ¬Good B s76 := packet B s76 (inflate [73,44,28,26,14,55,30,10,21,68,39,26,10,69,30,28,10,26,72,36,28,4,62,26,14,30,67,39,68,36,14,4,68,14,5,4,39,62,30,66,44,67,62,68,5,4,62,44,30,14,69,44,62,14,67,62,14,39,30,26,10,55,23,21,7]) (by decide +kernel)
def s77 := no s75 (single 44)
def s78 := yes B s77 6
theorem p78 : ¬Good B s78 := packet B s78 (inflate [70,21,55,14,0,4,52,10,70,20,52,67,42,0,26,23,10,66,44,0,20,4,55,37,21,70,42,0,4,55,52,44,10,69,55,52,28,10,70,20,0,5,55,52,66,36,0,20,4,37,21,69,44,0,26,55,37,21,10,46,30,14,62]) (by decide +kernel)
def s79 := no s77 (single 6)
def s80 := yes B s79 13
theorem p80 : ¬Good B s80 := packet B s80 (inflate [67,20,4,68,20,4,37,66,4,67,26,4,66,4,67,42,0,26,66,36,0,5,66,44,42,66,42,0,36,20,66,28,0,5,0,20,0,42,26,4,62,39,37,23,21,55]) (by decide +kernel)
def s81 := no s79 (single 13)
def s82 := yes B s81 20
def s83 := yes B s82 45
theorem p83 : ¬Good B s83 := packet B s83 [0,0,0,26,10] (by decide +kernel)
def s84 := no s82 (single 45)
theorem p84 : ¬Good B s84 := packet B s84 (inflate [70,36,0,28,0,26,0,20,0,5,52,0,30,0,23,66,36,0,28,0,26,0,5,0,3,0,30,0,23,66,52,20,4,39,62,37,68,4,62,52,68,62,52,67,23,66,23,62,52,42,30,26,67,42,62,67,20,52,68,55,52,28,26,68,55,42,67,55,42,66,42,20,4,52,66,28,66,55,42,26,62,39,37,10]) (by decide +kernel)
theorem p82 : ¬Good B s82 := divide B s82 45 (by decide) p83 p84
def s85 := no s81 (single 20)
def s86 := yes B s85 36
theorem p86 : ¬Good B s86 := packet B s86 (inflate [69,46,0,26,66,46,0,26,66,52,36,4,23,62,67,26,62,67,36,52,68,55,52,44,42,66,55,67,55,52,44,67,55,66,55,0,36,4,52,66,55,42,26,62,23,10,30]) (by decide +kernel)
def s87 := no s85 (single 36)
def s88 := yes B s87 54
theorem p88 : ¬Good B s88 := packet B s88 (inflate [66,4,66,4,67,10,5,66,44,0,20,4,66,5,0,26,67,42,0,20,5,66,5,0,42,26,4,62,46,30]) (by decide +kernel)
def s89 := no s87 (single 54)
theorem p89 : ¬Good B s89 := packet B s89 (inflate [67,28,10,67,44,10,66,5,66,5,10,39,23,66,10,66,28,66,10,52,4,67,36,0,39,0,20,4,67,52,4,0,26,10,30,67,36,0,20,0,5,4,67,52,4,0,42,10,66,10,66,28,66,10,52,4,66,10,46,66,10,0,46,39,30,23,62]) (by decide +kernel)
theorem p87 : ¬Good B s87 := divide B s87 54 (by decide) p88 p89
theorem p85 : ¬Good B s85 := divide B s85 36 (by decide) p86 p87
theorem p81 : ¬Good B s81 := divide B s81 20 (by decide) p82 p85
theorem p79 : ¬Good B s79 := divide B s79 13 (by decide) p80 p81
theorem p77 : ¬Good B s77 := divide B s77 6 (by decide) p78 p79
theorem p75 : ¬Good B s75 := divide B s75 44 (by decide) p76 p77
theorem p73 : ¬Good B s73 := divide B s73 28 (by decide) p74 p75
theorem p71 : ¬Good B s71 := divide B s71 60 (by decide) p72 p73
def s90 := no s70 (single 59)
def s91 := yes B s90 60
def s92 := yes B s91 6
theorem p92 : ¬Good B s92 := packet B s92 (inflate [74,37,36,26,21,20,70,20,46,42,36,21,69,21,37,30,20,67,37,21,67,37,21,67,37,21,66,20,62,46,30,42,26,14,52,10,44,28]) (by decide +kernel)
def s93 := no s91 (single 6)
def s94 := yes B s93 27
theorem p94 : ¬Good B s94 := packet B s94 (inflate [69,5,45,44,52,71,55,21,52,39,5,14,69,55,52,44,10,69,10,39,52,68,55,52,39,0,44,21,14,5,42,23]) (by decide +kernel)
def s95 := no s93 (single 27)
def s96 := yes B s95 43
theorem p96 : ¬Good B s96 := packet B s96 (inflate [68,5,29,52,70,37,52,23,5,14,68,55,52,10,69,10,23,52,0,37,14,5,26,39]) (by decide +kernel)
def s97 := no s95 (single 43)
def s98 := yes B s97 4
theorem p98 : ¬Good B s98 := packet B s98 (inflate [71,30,26,66,42,66,39,66,39,30,26,23,62,36,20,52,70,20,36,69,20,55,46,36,23,14,42,52,70,29,67,29,55,39,30,20,14,52,67,23,67,45,20,66,29,66,20,0,62,46,30,67,37,20,67,20,0,62,46,30,0,23,55,14,52,42,26,10]) (by decide +kernel)
def s99 := no s97 (single 4)
theorem p99 : ¬Good B s99 := packet B s99 (inflate [71,37,20,68,23,20,66,20,10,45,42,36,46,14,52,66,52,68,37,0,42,14,52,23,21,71,36,66,23,21,66,36,0,21,10,29,20,30,14,52,66,52,0,39,37,69,62,36,20,69,14,62,36,0,37,20,39,66,23,21,52,68,37,14,52,0,23,10,42,26]) (by decide +kernel)
theorem p97 : ¬Good B s97 := divide B s97 4 (by decide) p98 p99
theorem p95 : ¬Good B s95 := divide B s95 43 (by decide) p96 p97
theorem p93 : ¬Good B s93 := divide B s93 27 (by decide) p94 p95
theorem p91 : ¬Good B s91 := divide B s91 6 (by decide) p92 p93
def s100 := no s90 (single 60)
def s101 := yes B s100 6
def s102 := yes B s101 61
theorem p102 : ¬Good B s102 := packet B s102 (inflate [71,21,20,37,69,37,36,26,21,66,21,69,37,26,21,14,66,21,0,20,4,52,45,29,10,44,28]) (by decide +kernel)
def s103 := no s101 (single 61)
def s104 := yes B s103 27
theorem p104 : ¬Good B s104 := packet B s104 (inflate [69,44,42,46,69,36,52,44,68,10,42,52,66,44,67,55,52,67,55,52,0,44,42,30,21,14,46,29,45]) (by decide +kernel)
def s105 := no s103 (single 27)
def s106 := yes B s105 28
theorem p106 : ¬Good B s106 := packet B s106 (inflate [71,45,55,20,52,37,69,21,55,37,10,67,45,37,67,14,52,68,55,26,52,68,14,55,52,45,37,10,46,42,44]) (by decide +kernel)
def s107 := no s105 (single 28)
theorem p107 : ¬Good B s107 := packet B s107 (inflate [67,26,67,20,52,67,46,37,67,46,37,26,14,45,30,68,36,52,21,68,55,21,10,66,21,69,14,55,52,21,10,30,26,68,36,37,52,68,20,21,52,66,21,67,37,21,52,67,21,52,0,14,10,46,30,45,44]) (by decide +kernel)
theorem p105 : ¬Good B s105 := divide B s105 28 (by decide) p106 p107
theorem p103 : ¬Good B s103 := divide B s103 27 (by decide) p104 p105
theorem p101 : ¬Good B s101 := divide B s101 61 (by decide) p102 p103
def s108 := no s100 (single 6)
def s109 := yes B s108 27
def s110 := yes B s109 28
def s111 := yes B s110 41
theorem p111 : ¬Good B s111 := packet B s111 (inflate [71,5,62,52,14,55,39]) (by decide +kernel)
def s112 := no s110 (single 41)
theorem p112 : ¬Good B s112 := packet B s112 (inflate [66,39,71,30,66,30,26,0,23,0,21,0,20,0,10,66,30,66,30,26,0,23,0,21,0,20,0,10,0,4,3,52,68,23,0,20,0,10,0,4,3,66,39,37,66,23,21,52,5,14,62,45,44,66,23,67,37,67,37,44,52,45,68,14,52,44,66,14,66,21,66,14,45,44,39,23,62,55,46]) (by decide +kernel)
theorem p110 : ¬Good B s110 := divide B s110 41 (by decide) p111 p112
def s113 := no s109 (single 28)
def s114 := yes B s113 44
theorem p114 : ¬Good B s114 := packet B s114 (inflate [71,39,23,14,62,55,52,69,44,36,62,52,67,5,44,68,39,14,5,66,39,68,5,52,30,14,62,68,30,14,62,67,39,30,67,30,0,10,66,36,0,14,5,62,52,44,42,55,23,21]) (by decide +kernel)
def s115 := no s113 (single 44)
def s116 := yes B s115 61
theorem p116 : ¬Good B s116 := packet B s116 (inflate [69,10,39,52,67,42,10,69,55,14,52,67,55,52,0,44,42,39,5,21,23]) (by decide +kernel)
def s117 := no s115 (single 61)
def s118 := yes B s117 20
theorem p118 : ¬Good B s118 := packet B s118 (inflate [66,52,69,4,55,39,52,66,39,67,4,36,67,36,30,10,66,4,66,5,66,4,0,44,36,30,66,37,66,4,0,37,36,66,23,10,55,39,52,42,14]) (by decide +kernel)
def s119 := no s117 (single 20)
theorem p119 : ¬Good B s119 := packet B s119 (inflate [66,44,66,37,30,68,42,36,44,66,5,66,5,4,66,37,0,44,42,30,52,67,5,39,66,10,66,10,4,66,44,66,4,0,42,39,5,52,67,52,39,67,37,66,52,0,39,44,55,42,67,5,30,67,30,52,66,30,5,55,66,5,66,5,44,66,30,0,44,0,5,55,42,14,46,23]) (by decide +kernel)
theorem p117 : ¬Good B s117 := divide B s117 20 (by decide) p118 p119
theorem p115 : ¬Good B s115 := divide B s115 61 (by decide) p116 p117
theorem p113 : ¬Good B s113 := divide B s113 44 (by decide) p114 p115
theorem p109 : ¬Good B s109 := divide B s109 28 (by decide) p110 p113
def s120 := no s108 (single 27)
def s121 := yes B s120 28
def s122 := yes B s121 43
theorem p122 : ¬Good B s122 := packet B s122 (inflate [71,26,23,14,62,55,52,69,45,20,62,52,67,5,45,70,52,46,14,62,45,66,23,66,23,67,20,0,10,66,20,0,14,5,62,52,45,26,55,39,37]) (by decide +kernel)
def s123 := no s121 (single 43)
def s124 := yes B s123 36
def s125 := yes B s124 41
theorem p125 : ¬Good B s125 := packet B s125 (inflate [74,30,26,4,55,51,20,14,62,52]) (by decide +kernel)
def s126 := no s124 (single 41)
def s127 := yes B s126 51
theorem p127 : ¬Good B s127 := packet B s127 [0,0,0,23,10] (by decide +kernel)
def s128 := no s126 (single 51)
def s129 := yes B s128 61
theorem p129 : ¬Good B s129 := packet B s129 [0,0,0,23,10] (by decide +kernel)
def s130 := no s128 (single 61)
def s131 := yes B s130 9
theorem p131 : ¬Good B s131 := packet B s131 (inflate [66,30,66,30,26,0,21,0,5,67,30,26,0,21,0,5,0,4,3,67,55,39,67,39,0,21,14,5,23,67,30,0,21,66,14,5,0,3,4,67,26,14,67,26,14,4,46,66,5,67,39,26,67,39,26,0,21,5,4,67,30,26,0,5,67,30,26,0,5,4,46,23,20]) (by decide +kernel)
def s132 := no s130 (single 9)
theorem p132 : ¬Good B s132 := packet B s132 (inflate [66,4,67,55,21,67,4,20,67,21,20,55,26,23,67,45,66,20,26,46,67,45,66,45,0,21,55,46,67,20,0,55,46,26,23,14]) (by decide +kernel)
theorem p130 : ¬Good B s130 := divide B s130 9 (by decide) p131 p132
theorem p128 : ¬Good B s128 := divide B s128 61 (by decide) p129 p130
theorem p126 : ¬Good B s126 := divide B s126 51 (by decide) p127 p128
theorem p124 : ¬Good B s124 := divide B s124 41 (by decide) p125 p126
def s133 := no s123 (single 36)
def s134 := yes B s133 41
theorem p134 : ¬Good B s134 := packet B s134 (inflate [69,4,62,20,52,66,5,69,26,66,45,66,10,0,45,26,4,20,62,55,70,62,45,14,66,45,26,20,55,5,52,39]) (by decide +kernel)
def s135 := no s133 (single 41)
def s136 := yes B s135 38
theorem p136 : ¬Good B s136 := packet B s136 (inflate [67,21,10,66,46,68,14,10,4,67,10,0,5,4,21,66,5,66,4,66,4,0,21,5,66,4,45,20,66,20,66,26,0,21,0,45,14,10,46,52,62]) (by decide +kernel)
def s137 := no s135 (single 38)
theorem p137 : ¬Good B s137 := packet B s137 (inflate [68,51,14,62,66,23,21,66,21,66,10,0,5,68,14,5,66,4,0,5,55,52,62,46,45,67,5,62,66,5,67,5,62,46,45,68,46,45,0,10,62,0,5,55,26]) (by decide +kernel)
theorem p135 : ¬Good B s135 := divide B s135 38 (by decide) p136 p137
theorem p133 : ¬Good B s133 := divide B s133 41 (by decide) p134 p135
theorem p123 : ¬Good B s123 := divide B s123 36 (by decide) p124 p133
theorem p121 : ¬Good B s121 := divide B s121 43 (by decide) p122 p123
def s138 := no s120 (single 28)
def s139 := yes B s138 43
def s140 := yes B s139 44
theorem p140 : ¬Good B s140 := packet B s140 (inflate [71,5,62,52,14,55,23,70,20,0,10,66,20,0,10,0,4,3,52,68,20,0,10,0,4,3,0,37,66,23,21,52,5,14,62,66,39,67,14,52,66,52,66,14,39,23,62,55,30,26]) (by decide +kernel)
def s141 := no s139 (single 44)
theorem p141 : ¬Good B s141 := packet B s141 (inflate [68,23,52,69,14,52,0,26,23,5,37,39,70,4,55,23,52,67,20,66,20,10,67,4,0,46,20,66,20,0,10,55,23,52,26,14,66,23,66,4,66,23,5,52,66,46,67,4,46,66,20,0,46,26,52,66,23,67,52,0,23,55,26,66,46,66,52,0,5,55,66,5,0,55,26,14,39,30,37,62]) (by decide +kernel)
theorem p139 : ¬Good B s139 := divide B s139 44 (by decide) p140 p141
def s142 := no s138 (single 43)
def s143 := yes B s142 44
def s144 := yes B s143 20
theorem p144 : ¬Good B s144 := packet B s144 (inflate [71,55,51,36,14,62,52,67,39,10,67,39,10,68,5,4,39,67,5,39,66,4,66,4,39,36,30,67,37,66,36,66,23,55,42,39,66,39,66,42,66,55,0,42,39,30,14,10,62,52,26]) (by decide +kernel)
def s145 := no s143 (single 20)
theorem p145 : ¬Good B s145 := packet B s145 (inflate [67,36,52,66,5,70,42,4,36,62,55,69,62,14,0,42,36,55,5,52,23,67,37,10,67,4,66,4,37,67,4,36,66,14,10,30,52,62,66,37,66,10,0,5,68,14,5,66,4,0,5,55,52,62,30,66,5,67,5,62,30,67,30,0,10,62,0,5,55,42,23,26]) (by decide +kernel)
theorem p143 : ¬Good B s143 := divide B s143 20 (by decide) p144 p145
def s146 := no s142 (single 44)
def s147 := yes B s146 61
theorem p147 : ¬Good B s147 := packet B s147 (inflate [69,42,23,0,4,52,67,39,0,4,52,67,55,52,42,26,10,69,14,10,52,0,39,26,0,21,5]) (by decide +kernel)
def s148 := no s146 (single 61)
def s149 := yes B s148 20
theorem p149 : ¬Good B s149 := packet B s149 (inflate [66,52,69,42,36,66,4,0,42,37,14,52,46,67,4,66,4,66,55,0,37,10,39,52,68,20,42,67,20,39,37,52,67,30,66,39,37,52,67,20,0,37,0,10,52,42,14,46,26]) (by decide +kernel)
def s150 := no s148 (single 20)
theorem p150 : ¬Good B s150 := packet B s150 (inflate [69,4,0,26,14,52,30,67,23,52,68,26,23,52,67,23,52,0,26,14,30,42,67,4,52,67,4,0,42,52,46,66,30,67,30,52,0,10,42,26,0,5,37]) (by decide +kernel)
theorem p148 : ¬Good B s148 := divide B s148 20 (by decide) p149 p150
theorem p146 : ¬Good B s146 := divide B s146 61 (by decide) p147 p148
theorem p142 : ¬Good B s142 := divide B s142 44 (by decide) p143 p146
theorem p138 : ¬Good B s138 := divide B s138 43 (by decide) p139 p142
theorem p120 : ¬Good B s120 := divide B s120 28 (by decide) p121 p138
theorem p108 : ¬Good B s108 := divide B s108 27 (by decide) p109 p120
theorem p100 : ¬Good B s100 := divide B s100 6 (by decide) p101 p108
theorem p90 : ¬Good B s90 := divide B s90 60 (by decide) p91 p100
theorem p70 : ¬Good B s70 := divide B s70 59 (by decide) p71 p90
theorem p52 : ¬Good B s52 := divide B s52 12 (by decide) p53 p70
theorem p36 : ¬Good B s36 := divide B s36 11 (by decide) p37 p52
theorem p18 : ¬Good B s18 := divide B s18 52 (by decide) p19 p36
theorem p2 : ¬Good B s2 := divide B s2 57 (by decide) p3 p18
def s151 := no s1 0x2000000400000000
theorem g151_0 : stable s151 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g151_2 : stable s151 CM.m2 := CM.t2 _ (by decide +kernel)
def g151 : List {m // stable s151 m} := [⟨CM.m0,g151_0⟩,⟨CM.m2,g151_2⟩]
def s152 := yes B s151 35
def s153 := yes B s152 52
def s154 := yes B s153 57
theorem p154 : ¬Good B s154 := packet B s154 (inflate [71,46,29,45,30,14,13]) (by decide +kernel)
def s155 := no s153 (single 57)
def s156 := yes B s155 25
theorem p156 : ¬Good B s156 := packet B s156 (inflate [73,42,66,42,30,23,5,46,45,7,14,13]) (by decide +kernel)
def s157 := no s155 (single 25)
def s158 := yes B s157 29
theorem p158 : ¬Good B s158 := packet B s158 (inflate [74,23,44,5,45,42,39,13,60,7]) (by decide +kernel)
def s159 := no s157 (single 29)
def s160 := yes B s159 6
theorem p160 : ¬Good B s160 := packet B s160 [0] (by decide +kernel)
def s161 := no s159 (single 6)
def s162 := yes B s161 12
theorem p162 : ¬Good B s162 := packet B s162 (inflate [70,23,66,12,68,46,20,14,66,20,66,46,66,46,66,45,37,20,14,5,69,37,20,14,5,0,12,10,23,44,42,39,28,60]) (by decide +kernel)
def s163 := no s161 (single 12)
def s164 := yes B s163 13
theorem p164 : ¬Good B s164 := packet B s164 (inflate [72,23,20,45,42,39,28,60]) (by decide +kernel)
def s165 := no s163 (single 13)
def s166 := yes B s165 59
theorem p166 : ¬Good B s166 := packet B s166 (inflate [69,42,23,66,10,68,42,23,10,46,29,39,45]) (by decide +kernel)
def s167 := no s165 (single 59)
theorem p167 : ¬Good B s167 := packet B s167 (inflate [67,39,23,71,10,66,10,0,61,29,5,39,23,46,42,45,68,39,10,12,67,42,12,68,51,66,3,66,52,51,12,29,5,67,51,67,44,29,21,67,29,21,66,44,12,10,5,42,39,23,69,20,29,5,39,67,10,67,20,23,5,67,23,0,20,5,0,10,46,39,42,45,28]) (by decide +kernel)
theorem p165 : ¬Good B s165 := divide B s165 59 (by decide) p166 p167
theorem p163 : ¬Good B s163 := divide B s163 13 (by decide) p164 p165
theorem p161 : ¬Good B s161 := divide B s161 12 (by decide) p162 p163
theorem p159 : ¬Good B s159 := divide B s159 6 (by decide) p160 p161
theorem p157 : ¬Good B s157 := divide B s157 29 (by decide) p158 p159
theorem p155 : ¬Good B s155 := divide B s155 25 (by decide) p156 p157
theorem p153 : ¬Good B s153 := divide B s153 57 (by decide) p154 p155
def s168 := no s152 (single 52)
def s169 := yes B s168 57
def s170 := yes B s169 36
theorem p170 : ¬Good B s170 := packet B s170 (inflate [76,55,45,44,23,21,10,29,30,12,14,13]) (by decide +kernel)
def s171 := no s169 (single 36)
def s172 := yes B s171 44
theorem p172 : ¬Good B s172 := packet B s172 (inflate [74,44,66,44,39,23,10,30,28,21,14,55,12]) (by decide +kernel)
def s173 := no s171 (single 44)
def s174 := yes B s173 11
theorem p174 : ¬Good B s174 := packet B s174 [0] (by decide +kernel)
def s175 := no s173 (single 11)
def s176 := yes B s175 12
theorem p176 : ¬Good B s176 := packet B s176 (inflate [75,20,0,5,0,14,10,61,44,23,30,21,39,28,55]) (by decide +kernel)
def s177 := no s175 (single 12)
def s178 := yes B s177 13
theorem p178 : ¬Good B s178 := packet B s178 (inflate [68,28,69,7,68,29,0,26,10,20,67,10,20,0,7,5,44,23,61,28,21,39,55]) (by decide +kernel)
def s179 := no s177 (single 13)
def s180 := yes B s179 54
theorem p180 : ¬Good B s180 := packet B s180 (inflate [69,46,20,67,44,21,68,44,21,5,46,29,28,30]) (by decide +kernel)
def s181 := no s179 (single 54)
def s182 := yes B s181 29
theorem p182 : ¬Good B s182 := packet B s182 (inflate [67,28,44,71,20,7,46,10,61,28,67,23,7,67,7,61,69,23,20,10,67,20,10,0,7,5,61,44,28,21,39]) (by decide +kernel)
def s183 := no s181 (single 29)
theorem p183 : ¬Good B s183 := packet B s183 (inflate [66,28,67,46,66,61,67,5,10,67,46,10,61,44,28,29,21,67,61,67,61,46,10,28,67,5,67,26,0,5,44,10,28,67,5,67,46,44,10,67,44,0,26,10,0,5,29,28,61,21,39]) (by decide +kernel)
theorem p181 : ¬Good B s181 := divide B s181 29 (by decide) p182 p183
theorem p179 : ¬Good B s179 := divide B s179 54 (by decide) p180 p181
theorem p177 : ¬Good B s177 := divide B s177 13 (by decide) p178 p179
theorem p175 : ¬Good B s175 := divide B s175 12 (by decide) p176 p177
theorem p173 : ¬Good B s173 := divide B s173 11 (by decide) p174 p175
theorem p171 : ¬Good B s171 := divide B s171 44 (by decide) p172 p173
theorem p169 : ¬Good B s169 := divide B s169 36 (by decide) p170 p171
def s184 := no s168 (single 57)
def s185 := yes B s184 25
def s186 := yes B s185 44
theorem p186 : ¬Good B s186 := packet B s186 (inflate [68,44,21,12,75,30,28,23,13,60,55,52,51,14,69,44,14,5,66,44,66,44,66,51,68,10,61,51,44,30,14,66,44,69,61,13,51,30,68,37,29,67,29,13,10,30,67,51,30,60,44,14,5,55,23,21,12,7]) (by decide +kernel)
def s187 := no s185 (single 44)
def s188 := yes B s187 60
theorem p188 : ¬Good B s188 := packet B s188 (inflate [71,21,13,10,14,44,12,72,39,30,21,13,23,14,5,72,55,42,23,13,10,44,68,51,46,66,44,68,39,37,30,68,30,10,42,66,28,0,42,37,44,23,21,13,5,14,12,7]) (by decide +kernel)
def s189 := no s187 (single 60)
def s190 := yes B s189 12
theorem p190 : ¬Good B s190 := packet B s190 (inflate [74,14,30,60,55,42,21,7,23,66,28,67,28,7,67,28,7,46,67,44,28,66,7,68,60,46,28,67,39,28,66,39,66,28,60,42,7,44,23,21,55,37,12]) (by decide +kernel)
def s191 := no s189 (single 12)
def s192 := yes B s191 36
def s193 := yes B s192 13
theorem p193 : ¬Good B s193 := packet B s193 (inflate [73,29,60,55,42,21,12,7,44]) (by decide +kernel)
def s194 := no s192 (single 13)
def s195 := yes B s194 6
theorem p195 : ¬Good B s195 := packet B s195 (inflate [69,46,30,44,12]) (by decide +kernel)
def s196 := no s194 (single 6)
theorem p196 : ¬Good B s196 := packet B s196 (inflate [68,29,30,23,69,42,0,29,0,28,0,21,0,20,0,5,66,42,0,29,0,28,0,21,0,20,0,5,0,4,3,0,10,0,30,60,52,44,67,51,30,71,20,0,10,0,5,0,4,3,60,55,52,51,66,42,68,42,0,30,60,52,51,46,69,55,52,60,42,66,51,66,51,29,66,46,66,60,55,42,30,21,44,23,12]) (by decide +kernel)
theorem p194 : ¬Good B s194 := divide B s194 6 (by decide) p195 p196
theorem p192 : ¬Good B s192 := divide B s192 13 (by decide) p193 p194
def s197 := no s191 (single 36)
def s198 := yes B s197 6
theorem p198 : ¬Good B s198 := packet B s198 (inflate [67,14,46,70,60,52,44,28,21,67,20,55,70,42,60,28,21,55,44,69,51,29,55,30,67,30,28,67,28,51,66,42,67,42,0,29,28,30,21,55,44,14,46,12]) (by decide +kernel)
def s199 := no s197 (single 6)
def s200 := yes B s199 13
theorem p200 : ¬Good B s200 := packet B s200 (inflate [68,28,44,12,66,39,69,20,4,0,42,39,28,69,4,29,39,68,28,60,42,67,4,0,5,28,66,29,66,28,0,5,60,42,39,44,23,21,12,55]) (by decide +kernel)
def s201 := no s199 (single 13)
def s202 := yes B s201 20
theorem p202 : ¬Good B s202 := packet B s202 (inflate [72,4,60,28,55,52,51,12,67,51,39,71,20,4,44,39,28,42,66,28,66,5,0,30,66,60,0,30,28,42,68,28,60,42,68,60,0,30,28,52,67,4,0,30,0,60,52,42,39,55,51,12,46]) (by decide +kernel)
def s203 := no s201 (single 20)
def s204 := yes B s203 54
theorem p204 : ¬Good B s204 := packet B s204 (inflate [66,5,67,28,67,28,44,42,66,30,67,60,42,66,28,66,60,42,30,44,5,46,12]) (by decide +kernel)
def s205 := no s203 (single 54)
theorem p205 : ¬Good B s205 := packet B s205 (inflate [69,29,0,10,52,66,4,66,52,44,28,51,68,52,51,28,68,39,0,29,28,51,30,66,51,66,51,30,67,28,51,66,10,0,30,23,44,42,46,12,68,30,51,67,30,0,60,51,44,67,29,51,67,29,0,60,51,44,67,39,0,42,44,66,44,0,30,29,46,23,12,5]) (by decide +kernel)
theorem p203 : ¬Good B s203 := divide B s203 54 (by decide) p204 p205
theorem p201 : ¬Good B s201 := divide B s201 20 (by decide) p202 p203
theorem p199 : ¬Good B s199 := divide B s199 13 (by decide) p200 p201
theorem p197 : ¬Good B s197 := divide B s197 6 (by decide) p198 p199
theorem p191 : ¬Good B s191 := divide B s191 36 (by decide) p192 p197
theorem p189 : ¬Good B s189 := divide B s189 12 (by decide) p190 p191
theorem p187 : ¬Good B s187 := divide B s187 60 (by decide) p188 p189
theorem p185 : ¬Good B s185 := divide B s185 44 (by decide) p186 p187
def s206 := no s184 (single 25)
def s207 := yes B s206 36
def s208 := yes B s207 29
theorem p208 : ¬Good B s208 := packet B s208 (inflate [68,42,23,71,61,60,55,51,52,13,66,55,66,10,67,23,68,20,66,14,5,66,20,66,14,5,0,4,3,52,45,68,39,66,39,0,21,5,52,45,23,13,61,70,14,61,52,45,68,5,61,45,0,55,23,13,10,60,44,42,12,7]) (by decide +kernel)
def s209 := no s207 (single 29)
def s210 := yes B s209 13
theorem p210 : ¬Good B s210 := packet B s210 (inflate [68,39,21,67,42,23,67,44,12,67,39,12,67,28,0,21,12,29,66,39,66,39,67,55,39,29,67,39,28,66,28,66,39,0,28,55,21,12,44,42,23,61,60,7]) (by decide +kernel)
def s211 := no s209 (single 13)
def s212 := yes B s211 11
theorem p212 : ¬Good B s212 := packet B s212 (inflate [68,13,29,61,71,60,52,42,13,5,23,69,51,42,39,23,71,21,55,42,39,60,23,68,46,60,45,67,45,39,67,21,52,66,21,67,46,39,66,39,21,45,42,60,23,13,29,61,7]) (by decide +kernel)
def s213 := no s211 (single 11)
def s214 := yes B s213 12
theorem p214 : ¬Good B s214 := packet B s214 (inflate [69,39,21,23,7,66,28,69,3,39,28,67,29,28,21,61,69,46,61,28,66,39,0,10,68,3,0,10,39,28,67,39,55,66,46,66,29,0,10,55,28,21,61,23,44,42,7,60]) (by decide +kernel)
def s215 := no s213 (single 12)
def s216 := yes B s215 41
theorem p216 : ¬Good B s216 := packet B s216 (inflate [72,20,66,20,3,55,39,60,51,52,7,71,5,60,51,66,21,67,10,0,5,60,51,39,28,52,7,68,60,52,28,70,3,39,28,23,21,67,45,39,68,10,45,66,55,66,55,45,39,23,21,69,55,0,45,39,51,28,67,23,55,67,3,0,45,0,55,51,28,21,60,52,7,61,29]) (by decide +kernel)
def s217 := no s215 (single 41)
def s218 := yes B s217 59
theorem p218 : ¬Good B s218 := packet B s218 (inflate [66,10,66,10,66,23,66,39,67,39,23,21,61,68,55,39,67,39,45,66,55,66,55,45,21,61,23,10,29,7]) (by decide +kernel)
def s219 := no s217 (single 59)
def s220 := yes B s219 60
theorem p220 : ¬Good B s220 := packet B s220 (inflate [66,10,67,39,66,39,67,44,39,21,5,23,67,39,23,66,28,67,39,0,21,28,23,44,10,7]) (by decide +kernel)
def s221 := no s219 (single 60)
theorem p221 : ¬Good B s221 := packet B s221 (inflate [68,20,66,20,3,66,51,66,3,0,51,39,23,52,66,51,67,52,51,39,68,46,39,66,39,28,52,45,66,45,67,39,52,66,5,0,45,44,23,21,29,67,28,52,67,28,0,55,52,23,67,45,52,67,45,0,55,52,23,67,21,0,28,23,44,29,10,7]) (by decide +kernel)
theorem p219 : ¬Good B s219 := divide B s219 60 (by decide) p220 p221
theorem p217 : ¬Good B s217 := divide B s217 59 (by decide) p218 p219
theorem p215 : ¬Good B s215 := divide B s215 41 (by decide) p216 p217
theorem p213 : ¬Good B s213 := divide B s213 12 (by decide) p214 p215
theorem p211 : ¬Good B s211 := divide B s211 11 (by decide) p212 p213
theorem p209 : ¬Good B s209 := divide B s209 13 (by decide) p210 p211
theorem p207 : ¬Good B s207 := divide B s207 29 (by decide) p208 p209
def s222 := no s206 (single 36)
def s223 := yes B s222 6
def s224 := yes B s223 11
theorem p224 : ¬Good B s224 := packet B s224 (inflate [73,28,60,55,69,20,60,55,14,13,46,29,45,30,61]) (by decide +kernel)
def s225 := no s223 (single 11)
def s226 := yes B s225 29
theorem p226 : ¬Good B s226 := packet B s226 (inflate [70,28,13,55,61,67,28,10,69,46,42,13,55,67,60,68,51,39,13,67,39,13,67,46,13,60,42,10,55,28,61,44,45]) (by decide +kernel)
def s227 := no s225 (single 29)
def s228 := yes B s227 60
theorem p228 : ¬Good B s228 := packet B s228 (inflate [72,42,13,60,44,14,10,28]) (by decide +kernel)
def s229 := no s227 (single 60)
def s230 := yes B s229 27
theorem p230 : ¬Good B s230 := packet B s230 (inflate [70,42,21,55,66,55,68,21,55,29,14,13,46,45]) (by decide +kernel)
def s231 := no s229 (single 27)
theorem p231 : ¬Good B s231 := packet B s231 (inflate [71,21,55,44,14,60,10,70,29,20,39,21,55,69,39,29,20,55,69,39,0,29,20,21,55,44,60,69,46,44,20,60,68,21,20,60,67,21,13,66,21,60,46,29,67,29,60,68,29,21,60,55,67,44,60,66,44,0,29,13,46,10,14,45]) (by decide +kernel)
theorem p229 : ¬Good B s229 := divide B s229 27 (by decide) p230 p231
theorem p227 : ¬Good B s227 := divide B s227 60 (by decide) p228 p229
theorem p225 : ¬Good B s225 := divide B s225 29 (by decide) p226 p227
theorem p223 : ¬Good B s223 := divide B s223 11 (by decide) p224 p225
def s232 := no s222 (single 6)
def s233 := yes B s232 11
def s234 := yes B s233 44
theorem p234 : ¬Good B s234 := packet B s234 (inflate [68,14,60,70,61,29,21,14,60,67,55,68,51,28,14,67,28,14,67,42,66,42,0,61,29,14,55,21,5,60,39,23,30]) (by decide +kernel)
def s235 := no s233 (single 44)
def s236 := yes B s235 60
theorem p236 : ¬Good B s236 := packet B s236 (inflate [72,55,42,28,67,55,67,42,21,66,21,0,28,20,60,14,13,30,23,5,39]) (by decide +kernel)
def s237 := no s235 (single 60)
def s238 := yes B s237 29
theorem p238 : ¬Good B s238 := packet B s238 (inflate [72,42,60,23,13,55,5,39]) (by decide +kernel)
def s239 := no s237 (single 29)
theorem p239 : ¬Good B s239 := packet B s239 (inflate [68,21,60,69,21,60,46,14,13,29,70,14,0,5,46,42,28,60,69,51,46,28,60,69,46,28,66,28,21,42,60,23,55,66,20,67,46,42,55,67,23,55,67,42,14,66,42,55,46,29,67,23,55,68,42,23,55,60,67,23,55,66,46,0,23,14,29,5,13,39]) (by decide +kernel)
theorem p237 : ¬Good B s237 := divide B s237 29 (by decide) p238 p239
theorem p235 : ¬Good B s235 := divide B s235 60 (by decide) p236 p237
theorem p233 : ¬Good B s233 := divide B s233 44 (by decide) p234 p235
def s240 := no s232 (single 11)
def s241 := yes B s240 27
def s242 := yes B s241 60
theorem p242 : ¬Good B s242 := packet B s242 (inflate [68,39,67,42,21,66,10,68,42,30,10,66,30,66,30,0,55,42,21,5,39,13,23,14]) (by decide +kernel)
def s243 := no s241 (single 60)
def s244 := yes B s243 44
theorem p244 : ¬Good B s244 := packet B s244 (inflate [70,55,51,39,14,69,3,5,14,30,67,39,66,51,66,10,66,42,5,39,14,30,55,21,23]) (by decide +kernel)
def s245 := no s243 (single 44)
def s246 := yes B s245 12
theorem p246 : ¬Good B s246 := packet B s246 (inflate [69,44,21,42,30,68,42,21,69,44,30,42,21,39,23,55]) (by decide +kernel)
def s247 := no s245 (single 12)
theorem p247 : ¬Good B s247 := packet B s247 (inflate [69,44,42,21,66,42,67,44,66,44,29,42,21,39,55,68,5,44,42,67,3,66,39,5,42,67,44,66,39,0,21,5,42,29,30,68,30,42,67,51,66,51,30,42,39,46,66,39,66,39,0,29,30,66,42,66,42,39,66,29,66,46,39,30,23,21,55,14]) (by decide +kernel)
theorem p245 : ¬Good B s245 := divide B s245 12 (by decide) p246 p247
theorem p243 : ¬Good B s243 := divide B s243 44 (by decide) p244 p245
theorem p241 : ¬Good B s241 := divide B s241 60 (by decide) p242 p243
def s248 := no s240 (single 27)
def s249 := yes B s248 29
theorem p249 : ¬Good B s249 := packet B s249 (inflate [69,60,52,13,68,61,13,45,69,5,66,21,10,13,61,45,60,42,44,69,5,44,60,45,71,4,14,10,67,21,5,67,21,5,0,42,10,23,13,61,68,44,4,66,4,67,4,52,51,13,66,44,66,44,10,42,61,69,51,0,21,52,61,13,66,44,42,5,60,45,55,39]) (by decide +kernel)
def s250 := no s248 (single 29)
def s251 := yes B s250 38
theorem p251 : ¬Good B s251 := packet B s251 (inflate [69,10,13,68,42,13,10,60,44,14,66,21,70,23,45,42,21,44,60,67,21,66,46,66,46,66,46,23,21,42,60,67,23,21,66,46,66,10,66,10,46,21,45,67,45,0,10,42,66,45,66,51,66,52,45,21,66,45,66,45,44,42,29,60,13,14,61]) (by decide +kernel)
def s252 := no s250 (single 38)
def s253 := yes B s252 44
theorem p253 : ¬Good B s253 := packet B s253 (inflate [68,10,23,55,67,61,68,3,61,13,5,68,42,29,10,67,42,10,0,21,5,44,14,67,3,61,69,3,61,52,51,14,67,23,61,66,23,5,21,69,61,0,13,52,0,42,51,14,66,14,0,23,21,10,55,60]) (by decide +kernel)
def s254 := no s252 (single 44)
def s255 := yes B s254 60
theorem p255 : ¬Good B s255 := packet B s255 (inflate [66,20,69,21,13,23,14,66,13,60,5,68,46,13,67,23,13,55,14,67,20,66,13,55,66,44,42,14,67,13,0,44,14,5,60,10]) (by decide +kernel)
def s256 := no s254 (single 60)
def s257 := yes B s256 12
theorem p257 : ¬Good B s257 := packet B s257 (inflate [67,20,68,14,46,66,46,21,42,44,60,68,20,0,3,0,46,0,10,21,23,66,4,66,4,3,67,52,0,3,20,66,3,0,20,14,51,66,29,0,5,66,20,0,14,0,5,51,21,67,14,51,66,51,23,66,20,0,46,0,10,0,21,44,42,60,55]) (by decide +kernel)
def s258 := no s256 (single 12)
theorem p258 : ¬Good B s258 := packet B s258 (inflate [67,44,60,68,20,0,42,0,29,21,23,67,3,0,52,0,42,20,66,23,21,60,55,67,20,46,67,42,0,21,46,29,66,29,0,5,66,29,46,60,67,20,46,66,23,10,66,10,0,21,29,66,46,0,20,0,29,0,10,0,5,60,55,14]) (by decide +kernel)
theorem p256 : ¬Good B s256 := divide B s256 12 (by decide) p257 p258
theorem p254 : ¬Good B s254 := divide B s254 60 (by decide) p255 p256
theorem p252 : ¬Good B s252 := divide B s252 44 (by decide) p253 p254
theorem p250 : ¬Good B s250 := divide B s250 38 (by decide) p251 p252
theorem p248 : ¬Good B s248 := divide B s248 29 (by decide) p249 p250
theorem p240 : ¬Good B s240 := divide B s240 27 (by decide) p241 p248
theorem p232 : ¬Good B s232 := divide B s232 11 (by decide) p233 p240
theorem p222 : ¬Good B s222 := divide B s222 6 (by decide) p223 p232
theorem p206 : ¬Good B s206 := divide B s206 36 (by decide) p207 p222
theorem p184 : ¬Good B s184 := divide B s184 25 (by decide) p185 p206
theorem p168 : ¬Good B s168 := divide B s168 57 (by decide) p169 p184
theorem p152 : ¬Good B s152 := divide B s152 52 (by decide) p153 p168
def s259 := no s151 0x1000000800000000
theorem g259_0 : stable s259 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g259_2 : stable s259 CM.m2 := CM.t2 _ (by decide +kernel)
def g259 : List {m // stable s259 m} := [⟨CM.m0,g259_0⟩,⟨CM.m2,g259_2⟩]
def s260 := yes B s259 36
def s261 := yes B s260 28
def s262 := yes B s261 57
theorem p262 : ¬Good B s262 := packet B s262 (inflate [76,60,53,51,39,13,10,55,52,14,44,12]) (by decide +kernel)
def s263 := no s261 (single 57)
def s264 := yes B s263 43
theorem p264 : ¬Good B s264 := packet B s264 (inflate [75,23,13,55,51,39,30,26,14,52,7]) (by decide +kernel)
def s265 := no s263 (single 43)
def s266 := yes B s265 59
theorem p266 : ¬Good B s266 := packet B s266 (inflate [70,30,3,69,30,3,66,53,42,23,14,10,39,12,7]) (by decide +kernel)
def s267 := no s265 (single 59)
def s268 := yes B s267 11
theorem p268 : ¬Good B s268 := packet B s268 (inflate [69,14,30,69,14,30,68,55,30,26,23,51,39,42,52,7]) (by decide +kernel)
def s269 := no s267 (single 11)
def s270 := yes B s269 41
theorem p270 : ¬Good B s270 := packet B s270 (inflate [69,28,20,14,70,30,20,13,51,14,67,28,66,26,0,4,3,67,55,53,66,20,68,20,13,0,3,55,53,30,14,51,39,7,52]) (by decide +kernel)
def s271 := no s269 (single 41)
def s272 := yes B s271 6
theorem p272 : ¬Good B s272 := packet B s272 (inflate [69,28,20,51,69,55,53,51,28,66,51,67,51,46,28,14,10,52]) (by decide +kernel)
def s273 := no s271 (single 6)
def s274 := yes B s273 51
theorem p274 : ¬Good B s274 := packet B s274 (inflate [67,23,68,4,30,23,3,39,66,26,69,53,46,21,14,69,46,30,14,39,26,23,10]) (by decide +kernel)
def s275 := no s273 (single 51)
def s276 := yes B s275 9
def s277 := yes B s276 38
theorem p277 : ¬Good B s277 := packet B s277 (inflate [68,46,28,20,68,21,66,21,4,28,20,66,5,67,4,66,4,0,46,30,28,20,14,51]) (by decide +kernel)
def s278 := no s276 (single 38)
def s279 := yes B s278 50
theorem p279 : ¬Good B s279 := packet B s279 (inflate [66,28,67,30,26,66,21,66,46,66,28,26,20,4,3]) (by decide +kernel)
def s280 := no s278 (single 50)
theorem p280 : ¬Good B s280 := packet B s280 (inflate [66,53,66,46,45,67,21,5,66,5,55,23,66,20,67,20,13,66,13,3,53,67,46,0,20,5,66,20,66,13,5,66,5,3,66,5,0,3,55,53,23,4,68,55,28,23,66,23,67,46,28,66,28,23,20,14,68,55,26,23,67,46,26,66,46,0,26,23,14,67,23,20,66,23,0,20,14,4,3,30]) (by decide +kernel)
theorem p278 : ¬Good B s278 := divide B s278 50 (by decide) p279 p280
theorem p276 : ¬Good B s276 := divide B s276 38 (by decide) p277 p278
def s281 := no s275 (single 9)
theorem p281 : ¬Good B s281 := packet B s281 (inflate [68,26,66,26,4,67,4,23,21,20,28,66,26,68,3,4,0,55,53,68,4,3,28,66,28,55,26,23,39,68,45,21,67,45,21,4,46,66,13,68,13,4,46,67,46,0,23,13,55,53,51,67,51,66,51,46,28,66,3,66,46,28,67,4,0,30,28,66,28,0,23,55,51,39,26,14]) (by decide +kernel)
theorem p275 : ¬Good B s275 := divide B s275 9 (by decide) p276 p281
theorem p273 : ¬Good B s273 := divide B s273 51 (by decide) p274 p275
theorem p271 : ¬Good B s271 := divide B s271 6 (by decide) p272 p273
theorem p269 : ¬Good B s269 := divide B s269 41 (by decide) p270 p271
theorem p267 : ¬Good B s267 := divide B s267 11 (by decide) p268 p269
theorem p265 : ¬Good B s265 := divide B s265 59 (by decide) p266 p267
theorem p263 : ¬Good B s263 := divide B s263 43 (by decide) p264 p265
theorem p261 : ¬Good B s261 := divide B s261 57 (by decide) p262 p263
def s282 := no s260 (single 28)
def s283 := yes B s282 29
def s284 := yes B s283 43
theorem p284 : ¬Good B s284 := packet B s284 (inflate [72,39,23,55,58,52,13,7]) (by decide +kernel)
def s285 := no s283 (single 43)
def s286 := yes B s285 57
theorem p286 : ¬Good B s286 := packet B s286 (inflate [69,4,52,13,12]) (by decide +kernel)
def s287 := no s285 (single 57)
def s288 := yes B s287 51
theorem p288 : ¬Good B s288 := packet B s288 (inflate [69,4,66,4,67,39,21,10,23,42,7,12]) (by decide +kernel)
def s289 := no s287 (single 51)
def s290 := yes B s289 59
theorem p290 : ¬Good B s290 := packet B s290 (inflate [72,23,10,4,53,13,7,12]) (by decide +kernel)
def s291 := no s289 (single 59)
def s292 := yes B s291 11
theorem p292 : ¬Good B s292 := packet B s292 (inflate [71,45,39,23,13,42,7]) (by decide +kernel)
def s293 := no s291 (single 11)
def s294 := yes B s293 41
theorem p294 : ¬Good B s294 := packet B s294 (inflate [69,39,7,55,68,39,53,7,4,13]) (by decide +kernel)
def s295 := no s293 (single 41)
theorem p295 : ¬Good B s295 := packet B s295 (inflate [68,28,21,53,67,55,51,68,51,10,53,45,13,68,28,53,4,68,28,4,21,66,26,67,21,4,66,4,55,53,39,23,67,55,53,67,14,10,45,68,39,28,53,67,10,53,45,4,67,5,66,5,4,45,67,5,45,66,21,66,20,0,21,45,4,66,51,0,10,66,21,0,10,4,55,53,23,13,7]) (by decide +kernel)
theorem p293 : ¬Good B s293 := divide B s293 41 (by decide) p294 p295
theorem p291 : ¬Good B s291 := divide B s291 11 (by decide) p292 p293
theorem p289 : ¬Good B s289 := divide B s289 59 (by decide) p290 p291
theorem p287 : ¬Good B s287 := divide B s287 51 (by decide) p288 p289
theorem p285 : ¬Good B s285 := divide B s285 57 (by decide) p286 p287
theorem p283 : ¬Good B s283 := divide B s283 43 (by decide) p284 p285
def s296 := no s282 (single 29)
def s297 := yes B s296 43
def s298 := yes B s297 12
theorem p298 : ¬Good B s298 := packet B s298 (inflate [73,3,55,53,23,39,26,7,58]) (by decide +kernel)
def s299 := no s297 (single 12)
def s300 := yes B s299 57
theorem p300 : ¬Good B s300 := packet B s300 (inflate [68,45,52,14]) (by decide +kernel)
def s301 := no s299 (single 57)
def s302 := yes B s301 13
theorem p302 : ¬Good B s302 := packet B s302 (inflate [68,52,69,55,53,23,52,39,26,7]) (by decide +kernel)
def s303 := no s301 (single 13)
def s304 := yes B s303 25
theorem p304 : ¬Good B s304 := packet B s304 (inflate [70,45,23,51,7,52]) (by decide +kernel)
def s305 := no s303 (single 25)
theorem p305 : ¬Good B s305 := packet B s305 (inflate [68,51,45,52,68,45,21,66,10,67,53,21,67,53,0,42,21,10,3,39,23,66,21,66,60,51,67,21,20,68,21,12,10,66,20,66,12,10,60,51,45,67,4,67,10,0,53,28,21,3,67,4,3,45,67,60,3,66,20,0,3,45,67,3,60,0,45,67,60,53,0,45,23,66,45,0,23,10,55,51,39,52,7]) (by decide +kernel)
theorem p303 : ¬Good B s303 := divide B s303 25 (by decide) p304 p305
theorem p301 : ¬Good B s301 := divide B s301 13 (by decide) p302 p303
theorem p299 : ¬Good B s299 := divide B s299 57 (by decide) p300 p301
theorem p297 : ¬Good B s297 := divide B s297 12 (by decide) p298 p299
def s306 := no s296 (single 43)
def s307 := yes B s306 57
def s308 := yes B s307 12
theorem p308 : ¬Good B s308 := packet B s308 (inflate [72,55,39,23,4,53,21,12]) (by decide +kernel)
def s309 := no s307 (single 12)
def s310 := yes B s309 11
theorem p310 : ¬Good B s310 := packet B s310 (inflate [72,45,39,23,51,21,52,14]) (by decide +kernel)
def s311 := no s309 (single 11)
def s312 := yes B s311 13
theorem p312 : ¬Good B s312 := packet B s312 (inflate [69,52,39,55,67,53,52,4,21]) (by decide +kernel)
def s313 := no s311 (single 13)
def s314 := yes B s313 20
theorem p314 : ¬Good B s314 := packet B s314 (inflate [68,51,45,52]) (by decide +kernel)
def s315 := no s313 (single 20)
theorem p315 : ¬Good B s315 := packet B s315 (inflate [69,46,45,7,67,39,7,66,7,0,42,10,66,10,66,39,66,39,10,7,4,53,23,67,55,53,67,39,7,66,42,10,45,67,10,67,10,0,39,28,7,53,67,20,7,67,10,7,53,45,4,69,23,10,7,66,10,66,7,4,60,45,66,45,66,60,0,45,4,66,23,0,10,66,23,0,10,4,55,53,51,52]) (by decide +kernel)
theorem p313 : ¬Good B s313 := divide B s313 20 (by decide) p314 p315
theorem p311 : ¬Good B s311 := divide B s311 13 (by decide) p312 p313
theorem p309 : ¬Good B s309 := divide B s309 11 (by decide) p310 p311
theorem p307 : ¬Good B s307 := divide B s307 12 (by decide) p308 p309
def s316 := no s306 (single 57)
def s317 := yes B s316 12
def s318 := yes B s317 59
theorem p318 : ¬Good B s318 := packet B s318 (inflate [68,12,53,21,67,3,39,0,21,7]) (by decide +kernel)
def s319 := no s317 (single 59)
def s320 := yes B s319 11
theorem p320 : ¬Good B s320 := packet B s320 (inflate [70,51,42,21,52,68,52,0,21,55,67,46,52,68,55,51,52,66,55,66,46,66,46,0,51,55,52,21,23,42,39,7,26]) (by decide +kernel)
def s321 := no s319 (single 11)
theorem p321 : ¬Good B s321 := packet B s321 (inflate [69,51,42,7,52,66,4,66,7,67,52,4,66,55,67,51,52,67,55,52,7,4,23,53,42,21,66,28,66,53,66,28,67,52,51,67,46,52,28,53,42,21,69,46,52,42,28,67,3,67,3,52,28,42,39,68,23,28,67,23,28,66,23,0,4,53,39,42,21,7,26]) (by decide +kernel)
theorem p319 : ¬Good B s319 := divide B s319 11 (by decide) p320 p321
theorem p317 : ¬Good B s317 := divide B s317 59 (by decide) p318 p319
def s322 := no s316 (single 12)
def s323 := yes B s322 59
def s324 := yes B s323 6
theorem p324 : ¬Good B s324 := packet B s324 (inflate [68,4,12,53,68,52,45,67,52,45,66,4,66,52,45,67,51,26,66,26,66,26,52,45,10,53,12,21,14]) (by decide +kernel)
def s325 := no s323 (single 6)
theorem p325 : ¬Good B s325 := packet B s325 (inflate [69,52,45,23,14,67,21,39,68,45,66,55,66,52,45,21,23,39,14,26,66,39,66,39,21,67,52,45,67,52,45,66,3,66,3,66,52,45,10,39,26,68,42,66,45,4,23,53,66,23,67,23,10,45,66,23,67,23,10,45,67,23,10,0,4,53,39,26,21,14,12]) (by decide +kernel)
theorem p323 : ¬Good B s323 := divide B s323 6 (by decide) p324 p325
def s326 := no s322 (single 59)
def s327 := yes B s326 51
theorem p327 : ¬Good B s327 := packet B s327 (inflate [69,45,26,21,14,69,14,39,68,14,42,39,21,23,26,7,68,45,14,7,68,14,53,66,53,67,14,53,42,7,23,21,66,53,67,53,66,53,0,10,42,21,14,67,39,66,39,0,10,42,14,66,39,67,39,0,10,14,42,21,7,26,12]) (by decide +kernel)
def s328 := no s326 (single 51)
def s329 := yes B s328 11
theorem p329 : ¬Good B s329 := packet B s329 (inflate [69,45,42,26,21,66,45,67,21,67,55,0,42,21,45,26,51,14,66,42,69,55,0,45,66,55,21,39,23,42,26,66,23,69,3,55,66,55,45,66,55,21,51,39,68,55,0,45,51,39,66,39,66,39,0,51,23,21,42,26,14,7]) (by decide +kernel)
def s330 := no s328 (single 11)
def s331 := yes B s330 13
theorem p331 : ¬Good B s331 := packet B s331 (inflate [67,28,68,55,0,45,4,66,28,26,42,53,21,66,4,66,28,67,28,0,4,42,39,26,69,4,53,23,42,67,23,66,23,0,53,39,42,26,21,7]) (by decide +kernel)
def s332 := no s330 (single 13)
def s333 := yes B s332 25
theorem p333 : ¬Good B s333 := packet B s333 (inflate [66,45,67,55,7,67,4,0,42,7,45,51,68,55,66,55,0,45,0,7,4,53,51,68,55,0,45,53,51,66,4,66,4,0,51,23,7,42,21]) (by decide +kernel)
def s334 := no s332 (single 25)
theorem p334 : ¬Good B s334 := packet B s334 (inflate [69,55,0,28,53,51,21,68,55,0,4,51,39,66,51,66,51,0,53,39,21,7,68,53,51,21,67,51,0,28,21,10,66,45,66,51,39,66,39,0,28,10,66,23,0,4,0,10,21,7,42]) (by decide +kernel)
theorem p332 : ¬Good B s332 := divide B s332 25 (by decide) p333 p334
theorem p330 : ¬Good B s330 := divide B s330 13 (by decide) p331 p332
theorem p328 : ¬Good B s328 := divide B s328 11 (by decide) p329 p330
theorem p326 : ¬Good B s326 := divide B s326 51 (by decide) p327 p328
theorem p322 : ¬Good B s322 := divide B s322 59 (by decide) p323 p326
theorem p316 : ¬Good B s316 := divide B s316 12 (by decide) p317 p322
theorem p306 : ¬Good B s306 := divide B s306 57 (by decide) p307 p316
theorem p296 : ¬Good B s296 := divide B s296 43 (by decide) p297 p306
theorem p282 : ¬Good B s282 := divide B s282 29 (by decide) p283 p296
theorem p260 : ¬Good B s260 := divide B s260 28 (by decide) p261 p282
def s335 := no s259 0x800001000000000
theorem g335_0 : stable s335 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g335_2 : stable s335 CM.m2 := CM.t2 _ (by decide +kernel)
def g335 : List {m // stable s335 m} := [⟨CM.m0,g335_0⟩,⟨CM.m2,g335_2⟩]
def s336 := yes B s335 38
def s337 := yes B s336 28
def s338 := yes B s337 11
theorem p338 : ¬Good B s338 := packet B s338 (inflate [70,46,44,52,42,58]) (by decide +kernel)
def s339 := no s337 (single 11)
def s340 := yes B s339 43
theorem p340 : ¬Good B s340 := packet B s340 (inflate [75,30,28,20,13,7,51,14,52,58,53]) (by decide +kernel)
def s341 := no s339 (single 43)
theorem p341 : ¬Good B s341 := packet B s341 (inflate [67,28,53,73,13,4,51,20,14,52,28,53,67,28,67,46,28,14,52,67,7,67,51,46,14,52,69,21,14,10,46,67,45,67,23,7,66,4,45,21,20,67,10,66,4,0,21,7,51,68,51,0,45,20,7,67,7,51,66,51,45,10,46,14,52,28,53,42,58]) (by decide +kernel)
theorem p339 : ¬Good B s339 := divide B s339 43 (by decide) p340 p341
theorem p337 : ¬Good B s337 := divide B s337 11 (by decide) p338 p339
def s342 := no s336 (single 28)
def s343 := yes B s342 43
theorem p343 : ¬Good B s343 := packet B s343 (inflate [71,26,12,28,30,58,53,66,52,69,52,45,58,53,67,45,52,67,52,45,68,21,12,7,67,28,26,68,26,12,7,51,52,67,28,12,67,21,12,46,68,26,21,46,68,46,7,51,67,51,46,66,46,28,26,12,52,45,58,53,14,30,13]) (by decide +kernel)
def s344 := no s342 (single 43)
def s345 := yes B s344 12
theorem p345 : ¬Good B s345 := packet B s345 (inflate [69,28,21,53,12,71,52,46,23,21,42,30,69,26,30,28,42,69,4,21,30,28,68,52,66,52,46,30,28,69,4,46,23,30,66,4,66,23,66,26,0,23,4,30,28,21,42,53,12,58]) (by decide +kernel)
def s346 := no s344 (single 12)
def s347 := yes B s346 29
theorem p347 : ¬Good B s347 := packet B s347 (inflate [67,52,58,70,28,21,58,42,53,68,45,58,42,68,28,68,4,0,5,28,7,21,66,28,66,28,21,45,42,58,53,52,12]) (by decide +kernel)
def s348 := no s346 (single 29)
def s349 := yes B s348 57
theorem p349 : ¬Good B s349 := packet B s349 (inflate [68,45,21,14,67,45,14,68,45,52,14,68,51,23,67,4,23,67,4,0,51,23,52,28,68,4,0,46,23,28,66,28,52,45,14,53,21,12]) (by decide +kernel)
def s350 := no s348 (single 57)
def s351 := yes B s350 11
theorem p351 : ¬Good B s351 := packet B s351 (inflate [69,45,42,21,14,69,45,23,21,42,68,51,45,21,66,45,67,46,0,5,45,21,42,14,52]) (by decide +kernel)
def s352 := no s350 (single 11)
theorem p352 : ¬Good B s352 := packet B s352 (inflate [68,28,52,42,67,28,52,66,28,67,23,28,66,45,66,4,28,52,42,21,53,66,28,67,42,45,66,20,66,51,0,45,42,28,52,67,28,52,68,45,4,28,66,45,66,4,28,52,53,67,23,0,45,66,45,28,53,67,45,0,28,53,52,42,21,14]) (by decide +kernel)
theorem p350 : ¬Good B s350 := divide B s350 11 (by decide) p351 p352
theorem p348 : ¬Good B s348 := divide B s348 57 (by decide) p349 p350
theorem p346 : ¬Good B s346 := divide B s346 29 (by decide) p347 p348
theorem p344 : ¬Good B s344 := divide B s344 12 (by decide) p345 p346
theorem p342 : ¬Good B s342 := divide B s342 43 (by decide) p343 p344
theorem p336 : ¬Good B s336 := divide B s336 28 (by decide) p337 p342
def s353 := no s335 0x200004000000000
theorem g353_0 : stable s353 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g353_2 : stable s353 CM.m2 := CM.t2 _ (by decide +kernel)
def g353 : List {m // stable s353 m} := [⟨CM.m0,g353_0⟩,⟨CM.m2,g353_2⟩]
def s354 := yes B s353 41
def s355 := yes B s354 28
def s356 := yes B s355 52
theorem p356 : ¬Good B s356 := packet B s356 (inflate [72,4,51,12,52,44,14,69,5,14,66,30,20,52,28,26,7]) (by decide +kernel)
def s357 := no s355 (single 52)
theorem p357 : ¬Good B s357 := packet B s357 (inflate [67,26,68,45,26,55,52,7,70,45,0,30,14,3,67,3,66,3,66,3,45,13,14,52,55,7,68,52,51,55,67,44,0,26,20,66,44,66,5,67,3,66,14,5,45,30,26,68,45,14,67,45,14,44,51,67,4,0,5,45,66,44,0,45,51,26,52,55,7,28,12]) (by decide +kernel)
theorem p355 : ¬Good B s355 := divide B s355 52 (by decide) p356 p357
def s358 := no s354 (single 28)
def s359 := yes B s358 29
theorem p359 : ¬Good B s359 := packet B s359 (inflate [69,45,52,13,7,69,52,45,13,7,66,28,68,21,55,45,69,44,4,67,26,4,66,44,21,5,55,45,28,7,67,44,28,68,26,66,4,44,28,55,68,28,55,44,67,4,66,4,0,5,28,55,45,13,7,52,12,53]) (by decide +kernel)
def s360 := no s358 (single 29)
def s361 := yes B s360 52
theorem p361 : ¬Good B s361 := packet B s361 (inflate [71,52,20,0,3,44,7,28,26,70,45,44,7,52,14,69,3,66,3,45,28,14,7,67,28,14,67,45,66,51,66,51,44,0,45,28,14,7,52,26,13]) (by decide +kernel)
def s362 := no s360 (single 52)
def s363 := yes B s362 12
theorem p363 : ¬Good B s363 := packet B s363 (inflate [68,7,28,67,21,66,21,66,52,0,21,51,28,7,55,26,69,23,7,51,55,66,4,67,21,4,55,44,66,7,68,21,0,3,66,45,51,7,55,67,21,0,7,55,44,28,26,12]) (by decide +kernel)
def s364 := no s362 (single 12)
theorem p364 : ¬Good B s364 := packet B s364 (inflate [66,45,68,14,51,45,52,66,14,66,21,68,55,14,51,52,66,21,67,55,14,52,45,26,7,66,45,67,14,51,67,14,51,45,52,69,14,51,52,44,66,44,0,7,67,55,14,52,45,21,66,21,67,21,14,52,67,14,52,66,14,21,7,67,45,21,66,45,0,21,7,66,44,66,51,14,0,7,52,28,26,12]) (by decide +kernel)
theorem p362 : ¬Good B s362 := divide B s362 12 (by decide) p363 p364
theorem p360 : ¬Good B s360 := divide B s360 52 (by decide) p361 p362
theorem p358 : ¬Good B s358 := divide B s358 29 (by decide) p359 p360
theorem p354 : ¬Good B s354 := divide B s354 28 (by decide) p355 p358
def s365 := no s353 0x40020000000000
theorem g365_0 : stable s365 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g365_2 : stable s365 CM.m2 := CM.t2 _ (by decide +kernel)
def g365 : List {m // stable s365 m} := [⟨CM.m0,g365_0⟩,⟨CM.m2,g365_2⟩]
def s366 := yes B s365 43
def s367 := yes B s366 29
theorem p367 : ¬Good B s367 := packet B s367 (inflate [70,23,12,68,12,5,23,67,51,12,66,23,66,23,12,5,52,13,45,7,53]) (by decide +kernel)
def s368 := no s366 (single 29)
theorem p368 : ¬Good B s368 := packet B s368 (inflate [67,7,26,69,51,45,28,66,23,66,29,66,29,23,66,29,66,51,45,0,23,12,28,7,26,53,70,14,51,45,68,45,14,51,67,12,51,66,20,0,51,45,28,26,7,53,70,52,28,66,28,0,52,45,14,7,26,67,14,45,66,45,66,45,14,66,28,66,28,45,66,28,0,45,14,7,26,53,29,13]) (by decide +kernel)
theorem p366 : ¬Good B s366 := divide B s366 29 (by decide) p367 p368
def s369 := no s365 0x10080000000000
theorem g369_0 : stable s369 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g369_2 : stable s369 CM.m2 := CM.t2 _ (by decide +kernel)
def g369 : List {m // stable s369 m} := [⟨CM.m0,g369_0⟩,⟨CM.m2,g369_2⟩]
def s370 := yes B s369 44
theorem p370 : ¬Good B s370 := packet B s370 (inflate [68,28,52,67,28,66,23,21,52,7,12,68,51,52,7,67,26,67,51,0,21,26,52,7,29,68,51,66,23,7,52,21,66,28,66,28,7,66,28,0,7,29,26,12,30]) (by decide +kernel)
def s371 := no s369 0x8100000000000
theorem g371_0 : stable s371 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g371_2 : stable s371 CM.m2 := CM.t2 _ (by decide +kernel)
def g371 : List {m // stable s371 m} := [⟨CM.m0,g371_0⟩,⟨CM.m2,g371_2⟩]
def s372 := yes B s371 45
theorem p372 : ¬Good B s372 := packet B s372 (inflate [68,28,7,12,68,26,0,13,7,30,66,21,66,7,0,30,26,12,29]) (by decide +kernel)
def s373 := no s371 0x4200000000000
theorem p373 : ¬Good B s373 := packet B s373 [0] (by decide +kernel)
theorem p371 : ¬Good B s371 := symDivide B s371 45 0x4200000000000 far1 g371 (by decide +kernel) (by decide) p372 p373
theorem p369 : ¬Good B s369 := symDivide B s369 44 0x8100000000000 far1 g369 (by decide +kernel) (by decide) p370 p371
theorem p365 : ¬Good B s365 := symDivide B s365 43 0x10080000000000 far1 g365 (by decide +kernel) (by decide) p366 p369
theorem p353 : ¬Good B s353 := symDivide B s353 41 0x40020000000000 far1 g353 (by decide +kernel) (by decide) p354 p365
theorem p335 : ¬Good B s335 := symDivide B s335 38 0x200004000000000 far1 g335 (by decide +kernel) (by decide) p336 p353
theorem p259 : ¬Good B s259 := symDivide B s259 36 0x800001000000000 far1 g259 (by decide +kernel) (by decide) p260 p335
theorem p151 : ¬Good B s151 := symDivide B s151 35 0x1000000800000000 far1 g151 (by decide +kernel) (by decide) p152 p259
theorem p1 : ¬Good B s1 := symDivide B s1 34 0x2000000400000000 far1 g1 (by decide +kernel) (by decide) p2 p151
def s374 := no s0 0x3000000c000c0000
theorem g374_0 : stable s374 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g374_49 : stable s374 CM.m49 := CM.t49 _ (by decide +kernel)
theorem g374_4 : stable s374 CM.m4 := CM.t4 _ (by decide +kernel)
theorem g374_53 : stable s374 CM.m53 := CM.t53 _ (by decide +kernel)
theorem g374_55 : stable s374 CM.m55 := CM.t55 _ (by decide +kernel)
theorem g374_6 : stable s374 CM.m6 := CM.t6 _ (by decide +kernel)
def g374 : List {m // stable s374 m} := [⟨CM.m0,g374_0⟩,⟨CM.m49,g374_49⟩,⟨CM.m4,g374_4⟩,⟨CM.m53,g374_53⟩,⟨CM.m55,g374_55⟩,⟨CM.m6,g374_6⟩]
def s375 := yes B s374 20
theorem g375_0 : stable s375 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g375_2 : stable s375 CM.m2 := CM.t2 _ (by decide +kernel)
def g375 : List {m // stable s375 m} := [⟨CM.m0,g375_0⟩,⟨CM.m2,g375_2⟩]
def s376 := yes B s375 36
def s377 := yes B s376 51
theorem p377 : ¬Good B s377 := packet B s377 (inflate [66,14,75,45,4,46,44,39,12,3,42,23,73,29,4,28,23,12,3,39,26,70,42,26,39,23,3,66,3,66,3,68,23,0,10,12,3,42,26,14,46,30,7,58]) (by decide +kernel)
def s378 := no s376 (single 51)
def s379 := yes B s378 57
theorem p379 : ¬Good B s379 := packet B s379 (inflate [66,13,68,29,66,29,66,46,66,45,29,66,30,0,4,3,55,12,14,13,51]) (by decide +kernel)
def s380 := no s378 (single 57)
def s381 := yes B s380 50
theorem p381 : ¬Good B s381 := packet B s381 (inflate [67,3,69,13,12,4,46,45,70,13,12,4,30,29,68,3,39,46,67,23,66,46,45,30,29,67,23,13,68,3,45,23,4,67,29,13,67,39,29,4,67,23,3,66,28,66,28,3,60,66,3,66,29,28,13,46,30,12,42,26,7]) (by decide +kernel)
def s382 := no s380 (single 50)
def s383 := yes B s382 13
def s384 := yes B s383 6
theorem p384 : ¬Good B s384 := packet B s384 (inflate [69,26,66,29,13,69,4,55,42,26,67,42,0,29,26,13,12,44,28,60]) (by decide +kernel)
def s385 := no s383 (single 6)
def s386 := yes B s385 59
theorem p386 : ¬Good B s386 := packet B s386 (inflate [71,42,26,66,26,13,4,39,23,3]) (by decide +kernel)
def s387 := no s385 (single 59)
theorem p387 : ¬Good B s387 := packet B s387 (inflate [69,44,39,13,42,67,13,26,66,42,66,42,13,66,13,66,12,0,13,66,12,0,23,0,13,55,42,26,44,28,67,42,23,66,28,68,30,0,13,28,44,66,39,66,44,0,39,28,23,42,26,68,39,66,12,28,26,44,68,55,42,39,67,44,42,66,26,0,44,39,28,23,4,3]) (by decide +kernel)
theorem p385 : ¬Good B s385 := divide B s385 59 (by decide) p386 p387
theorem p383 : ¬Good B s383 := divide B s383 6 (by decide) p384 p385
def s388 := no s382 (single 13)
def s389 := yes B s388 6
theorem p389 : ¬Good B s389 := packet B s389 (inflate [70,42,12,66,12,66,12,46,30,44,28,60,67,30,29,69,55,12,28,67,28,12,45,44,68,12,44,0,29,28,0,46,30,60,13]) (by decide +kernel)
def s390 := no s388 (single 6)
def s391 := yes B s390 12
theorem p391 : ¬Good B s391 := packet B s391 (inflate [70,30,4,39,23,3,68,42,67,30,42,26,44,28,69,30,28,26,44,68,46,42,39,67,44,42,66,26,0,44,39,28,23,3,60]) (by decide +kernel)
def s392 := no s390 (single 12)
theorem p392 : ¬Good B s392 := packet B s392 (inflate [67,45,67,55,39,0,45,3,23,67,4,28,66,4,45,66,26,66,10,45,66,39,0,45,3,68,45,55,42,66,55,0,4,66,4,0,55,42,12,44,23,60,67,3,39,66,29,0,3,66,44,0,29,66,26,66,26,12,39,28,60,68,55,44,0,45,66,28,0,29,66,28,0,10,42,26,0,3,60,46,30]) (by decide +kernel)
theorem p390 : ¬Good B s390 := divide B s390 12 (by decide) p391 p392
theorem p388 : ¬Good B s388 := divide B s388 6 (by decide) p389 p390
theorem p382 : ¬Good B s382 := divide B s382 13 (by decide) p383 p388
theorem p380 : ¬Good B s380 := divide B s380 50 (by decide) p381 p382
theorem p378 : ¬Good B s378 := divide B s378 57 (by decide) p379 p380
theorem p376 : ¬Good B s376 := divide B s376 51 (by decide) p377 p378
def s393 := no s375 0x800001000000000
theorem g393_0 : stable s393 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g393_2 : stable s393 CM.m2 := CM.t2 _ (by decide +kernel)
def g393 : List {m // stable s393 m} := [⟨CM.m0,g393_0⟩,⟨CM.m2,g393_2⟩]
def s394 := yes B s393 38
def s395 := yes B s394 45
theorem p395 : ¬Good B s395 := packet B s395 (inflate [73,30,29,26,7,4,58,28,12,66,13,69,29,13,58,51,67,13,4,67,4,13,67,30,26,66,53,67,53,26,44,4,66,26,66,53,0,29,66,42,0,29,26,14,68,7,53,44,66,44,66,53,0,26,14,29,4,13,58,51,12,28,52]) (by decide +kernel)
def s396 := no s394 (single 45)
def s397 := yes B s396 27
theorem p397 : ¬Good B s397 := packet B s397 (inflate [68,51,42,58,70,30,58,42,69,29,42,58,51,52,45,14,13]) (by decide +kernel)
def s398 := no s396 (single 27)
def s399 := yes B s398 44
theorem p399 : ¬Good B s399 := packet B s399 (inflate [68,30,14,12,68,51,14,12,69,42,30,26,12,66,14,67,23,7,66,4,66,26,0,3,42,44,68,42,7,44,67,13,7,66,26,44,30,14,12,51,58,52]) (by decide +kernel)
def s400 := no s398 (single 44)
theorem p400 : ¬Good B s400 := packet B s400 (inflate [69,30,14,58,42,67,30,14,67,30,14,66,14,58,42,12,70,4,12,51,14,13,68,51,0,13,23,42,67,53,4,67,23,44,66,44,0,3,4,42,12,67,51,42,66,51,66,44,0,3,42,12,68,30,42,51,67,30,51,66,51,42,12,13,14,58,52]) (by decide +kernel)
theorem p398 : ¬Good B s398 := divide B s398 44 (by decide) p399 p400
theorem p396 : ¬Good B s396 := divide B s396 27 (by decide) p397 p398
theorem p394 : ¬Good B s394 := divide B s394 45 (by decide) p395 p396
def s401 := no s393 0x200004000000000
theorem g401_0 : stable s401 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g401_2 : stable s401 CM.m2 := CM.t2 _ (by decide +kernel)
def g401 : List {m // stable s401 m} := [⟨CM.m0,g401_0⟩,⟨CM.m2,g401_2⟩]
def s402 := yes B s401 41
def s403 := yes B s402 27
theorem p403 : ¬Good B s403 := packet B s403 (inflate [69,29,45,13,7,68,14,3,7,69,30,3,55,7,68,3,55,7,68,3,0,45,66,3,0,45,30,55,7,14,13,52,51]) (by decide +kernel)
def s404 := no s402 (single 27)
def s405 := yes B s404 50
theorem p405 : ¬Good B s405 := packet B s405 (inflate [69,13,4,45,12,70,52,29,66,29,66,29,4,3,30,12,7,68,30,29,12,66,30,66,13,66,13,4,67,53,46,66,29,13,66,53,0,3,0,13,4,30,12,7,45,26]) (by decide +kernel)
def s406 := no s404 (single 50)
def s407 := yes B s406 51
theorem p407 : ¬Good B s407 := packet B s407 (inflate [69,3,46,45,12,66,45,68,46,0,3,45,12,7,66,45,68,14,3,66,53,0,14,0,3,45,12,7,30,26]) (by decide +kernel)
def s408 := no s406 (single 51)
theorem p408 : ¬Good B s408 := packet B s408 (inflate [69,7,55,30,26,68,3,30,67,30,53,66,7,3,55,26,12,66,12,67,12,53,45,68,45,55,0,4,26,7,67,7,55,66,3,66,53,0,3,55,12,67,53,0,46,55,0,4,45,66,45,0,7,0,30,26,14,13]) (by decide +kernel)
theorem p406 : ¬Good B s406 := divide B s406 51 (by decide) p407 p408
theorem p404 : ¬Good B s404 := divide B s404 50 (by decide) p405 p406
theorem p402 : ¬Good B s402 := divide B s402 27 (by decide) p403 p404
def s409 := no s401 0x40020000000000
theorem g409_0 : stable s409 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g409_2 : stable s409 CM.m2 := CM.t2 _ (by decide +kernel)
def g409 : List {m // stable s409 m} := [⟨CM.m0,g409_0⟩,⟨CM.m2,g409_2⟩]
def s410 := yes B s409 43
theorem p410 : ¬Good B s410 := packet B s410 (inflate [71,12,3,30,28,26,7,68,14,52,7,66,30,66,52,67,23,28,0,14,30,7,26,51,70,3,29,13,46,7,66,26,66,46,66,29,66,30,46,26,7,28,67,3,7,67,52,53,67,23,26,7,28,67,7,52,66,52,46,67,13,7,66,52,0,46,28,26,14,51,45]) (by decide +kernel)
def s411 := no s409 0x10080000000000
theorem g411_0 : stable s411 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g411_2 : stable s411 CM.m2 := CM.t2 _ (by decide +kernel)
def g411 : List {m // stable s411 m} := [⟨CM.m0,g411_0⟩,⟨CM.m2,g411_2⟩]
def s412 := yes B s411 44
theorem p412 : ¬Good B s412 := packet B s412 (inflate [68,7,28,26,68,3,52,7,67,26,7,66,26,52,28,51]) (by decide +kernel)
def s413 := no s411 0x8100000000000
theorem g413_0 : stable s413 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g413_2 : stable s413 CM.m2 := CM.t2 _ (by decide +kernel)
def g413 : List {m // stable s413 m} := [⟨CM.m0,g413_0⟩,⟨CM.m2,g413_2⟩]
def s414 := yes B s413 45
theorem p414 : ¬Good B s414 := packet B s414 [0,0,51,0,0,26,0,51,28] (by decide +kernel)
def s415 := no s413 0x4200000000000
theorem p415 : ¬Good B s415 := packet B s415 [0] (by decide +kernel)
theorem p413 : ¬Good B s413 := symDivide B s413 45 0x4200000000000 far1 g413 (by decide +kernel) (by decide) p414 p415
theorem p411 : ¬Good B s411 := symDivide B s411 44 0x8100000000000 far1 g411 (by decide +kernel) (by decide) p412 p413
theorem p409 : ¬Good B s409 := symDivide B s409 43 0x10080000000000 far1 g409 (by decide +kernel) (by decide) p410 p411
theorem p401 : ¬Good B s401 := symDivide B s401 41 0x40020000000000 far1 g401 (by decide +kernel) (by decide) p402 p409
theorem p393 : ¬Good B s393 := symDivide B s393 38 0x200004000000000 far1 g393 (by decide +kernel) (by decide) p394 p401
theorem p375 : ¬Good B s375 := symDivide B s375 36 0x800001000000000 far1 g375 (by decide +kernel) (by decide) p376 p393
def s416 := no s374 0x840021002100000
theorem g416_0 : stable s416 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g416_49 : stable s416 CM.m49 := CM.t49 _ (by decide +kernel)
theorem g416_4 : stable s416 CM.m4 := CM.t4 _ (by decide +kernel)
theorem g416_53 : stable s416 CM.m53 := CM.t53 _ (by decide +kernel)
theorem g416_55 : stable s416 CM.m55 := CM.t55 _ (by decide +kernel)
theorem g416_6 : stable s416 CM.m6 := CM.t6 _ (by decide +kernel)
def g416 : List {m // stable s416 m} := [⟨CM.m0,g416_0⟩,⟨CM.m49,g416_49⟩,⟨CM.m4,g416_4⟩,⟨CM.m53,g416_53⟩,⟨CM.m55,g416_55⟩,⟨CM.m6,g416_6⟩]
def s417 := yes B s416 22
theorem g417_0 : stable s417 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g417_2 : stable s417 CM.m2 := CM.t2 _ (by decide +kernel)
def g417 : List {m // stable s417 m} := [⟨CM.m0,g417_0⟩,⟨CM.m2,g417_2⟩]
def s418 := yes B s417 38
theorem p418 : ¬Good B s418 := packet B s418 (inflate [67,46,30,69,46,30,14,13,52,69,53,58,44,28,67,44,28,0,14,13,12]) (by decide +kernel)
def s419 := no s417 0x200004000000000
theorem g419_0 : stable s419 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g419_2 : stable s419 CM.m2 := CM.t2 _ (by decide +kernel)
def g419 : List {m // stable s419 m} := [⟨CM.m0,g419_0⟩,⟨CM.m2,g419_2⟩]
def s420 := yes B s419 43
theorem p420 : ¬Good B s420 := packet B s420 (inflate [69,45,0,51,30,53,28,68,53,45,28,0,14,13]) (by decide +kernel)
def s421 := no s419 0x10080000000000
theorem g421_0 : stable s421 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g421_2 : stable s421 CM.m2 := CM.t2 _ (by decide +kernel)
def g421 : List {m // stable s421 m} := [⟨CM.m0,g421_0⟩,⟨CM.m2,g421_2⟩]
def s422 := yes B s421 44
theorem p422 : ¬Good B s422 := packet B s422 [0,0,12,0,0,51,0,12,30] (by decide +kernel)
def s423 := no s421 0x8100000000000
theorem p423 : ¬Good B s423 := packet B s423 [0] (by decide +kernel)
theorem p421 : ¬Good B s421 := symDivide B s421 44 0x8100000000000 far1 g421 (by decide +kernel) (by decide) p422 p423
theorem p419 : ¬Good B s419 := symDivide B s419 43 0x10080000000000 far1 g419 (by decide +kernel) (by decide) p420 p421
theorem p417 : ¬Good B s417 := symDivide B s417 38 0x200004000000000 far1 g417 (by decide +kernel) (by decide) p418 p419
def s424 := no s416 0x210084008400000
theorem p424 : ¬Good B s424 := packet B s424 [0] (by decide +kernel)
theorem p416 : ¬Good B s416 := symDivide B s416 22 0x210084008400000 far1 g416 (by decide +kernel) (by decide) p417 p424
theorem p374 : ¬Good B s374 := symDivide B s374 20 0x840021002100000 far1 g374 (by decide +kernel) (by decide) p375 p416
theorem p0 : ¬Good B s0 := symDivide B s0 18 0x3000000c000c0000 far1 g0 (by decide +kernel) (by decide) p1 p374
theorem done : ¬normalized 1 := by
  intro h
  apply p0
  change Possible 15 (remaining 1 0 1 (repA 1) (repB 1)) (anchorPool 0 1) (needs 0 1 (repA 1) (repB 1)) (Symmetry.band 1) at h
  have hd : remaining 1 0 1 (repA 1) (repB 1) = 0x3a5c3a5c3a5c3a5c := by decide +kernel
  have hw : needs 0 1 (repA 1) (repB 1) = [[0x8181818181818181],[0x4422442244224422]] := by decide +kernel
  rw [hd,hw,band1] at h
  exact h
end PrivateMatch.CompactRoot1

namespace PrivateMatch.CompactRoot2
open Packing Replay Symmetry Classify VerifiedBands
abbrev B := maskBand1
def s0 : State := ⟨15,0x2a7e7e542a7e7e54,anchorPool 0 1,[[0x8181818181818181],[0x550000aa550000aa]]⟩
theorem g0_0 : stable s0 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g0_577 : stable s0 CM.m577 := CM.t577 _ (by decide +kernel)
theorem g0_240 : stable s0 CM.m240 := CM.t240 _ (by decide +kernel)
theorem g0_817 : stable s0 CM.m817 := CM.t817 _ (by decide +kernel)
theorem g0_12 : stable s0 CM.m12 := CM.t12 _ (by decide +kernel)
theorem g0_589 : stable s0 CM.m589 := CM.t589 _ (by decide +kernel)
theorem g0_252 : stable s0 CM.m252 := CM.t252 _ (by decide +kernel)
theorem g0_829 : stable s0 CM.m829 := CM.t829 _ (by decide +kernel)
def g0 : List {m // stable s0 m} := [⟨CM.m0,g0_0⟩,⟨CM.m577,g0_577⟩,⟨CM.m240,g0_240⟩,⟨CM.m817,g0_817⟩,⟨CM.m12,g0_12⟩,⟨CM.m589,g0_589⟩,⟨CM.m252,g0_252⟩,⟨CM.m829,g0_829⟩]
def s1 := yes B s0 10
theorem g1_0 : stable s1 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g1_2 : stable s1 CM.m2 := CM.t2 _ (by decide +kernel)
def g1 : List {m // stable s1 m} := [⟨CM.m0,g1_0⟩,⟨CM.m2,g1_2⟩]
def s2 := yes B s1 34
def s3 := yes B s2 22
def s4 := yes B s3 44
theorem p4 : ¬Good B s4 := packet B s4 (inflate [81,12,7,51,46,44,18,14,54,30,52,28,62,50,26,60,58]) (by decide +kernel)
def s5 := no s3 (single 44)
def s6 := yes B s5 45
theorem p6 : ¬Good B s6 := packet B s6 (inflate [78,13,62,66,13,12,7,5,53,18,50,26,20,52,28,60,58]) (by decide +kernel)
def s7 := no s5 (single 45)
def s8 := yes B s7 57
theorem p8 : ¬Good B s8 := packet B s8 (inflate [75,12,5,53,52,47,28,37,20,14,13]) (by decide +kernel)
def s9 := no s7 (single 57)
def s10 := yes B s9 59
theorem p10 : ¬Good B s10 := packet B s10 (inflate [76,50,19,18,15,20,74,28,19,18,12,26,22,21,20,69,21,20,12,5,70,21,19,12,5,66,21,68,19,12,5,66,21,66,7,66,7,0,22,21,19,50,39,26,20,18,15,54,30,53,47,37,13,62,14]) (by decide +kernel)
def s11 := no s9 (single 59)
def s12 := yes B s11 61
theorem p12 : ¬Good B s12 := packet B s12 [0] (by decide +kernel)
def s13 := no s11 (single 61)
def s14 := yes B s13 27
def s15 := yes B s14 13
theorem p15 : ¬Good B s15 := packet B s15 [0] (by decide +kernel)
def s16 := no s14 (single 13)
def s17 := yes B s16 12
theorem p17 : ¬Good B s17 := packet B s17 (inflate [74,26,22,21,18,47,44,42,53,50]) (by decide +kernel)
def s18 := no s16 (single 12)
def s19 := yes B s18 49
theorem p19 : ¬Good B s19 := packet B s19 (inflate [72,15,5,54,53,37,47,30]) (by decide +kernel)
def s20 := no s18 (single 49)
def s21 := yes B s20 53
theorem p21 : ¬Good B s21 := packet B s21 (inflate [69,5,52,51,7]) (by decide +kernel)
def s22 := no s20 (single 53)
def s23 := yes B s22 46
theorem p23 : ¬Good B s23 := packet B s23 (inflate [73,5,51,42,22,21,52,30,53]) (by decide +kernel)
def s24 := no s22 (single 46)
theorem p24 : ¬Good B s24 := packet B s24 (inflate [72,5,51,42,30,7,52,15,70,44,37,21,42,30,71,42,39,37,7,51,52,68,22,21,37,68,44,42,70,21,0,19,7,44,42,26,18,51,68,7,5,51,67,22,21,66,44,68,21,0,19,44,26,18,68,44,22,21,66,44,66,21,18,7,5,51,42,37,52,30,15,53]) (by decide +kernel)
theorem p22 : ¬Good B s22 := divide B s22 46 (by decide) p23 p24
theorem p20 : ¬Good B s20 := divide B s20 53 (by decide) p21 p22
theorem p18 : ¬Good B s18 := divide B s18 49 (by decide) p19 p20
theorem p16 : ¬Good B s16 := divide B s16 12 (by decide) p17 p18
theorem p14 : ¬Good B s14 := divide B s14 13 (by decide) p15 p16
def s25 := no s13 (single 27)
def s26 := yes B s25 51
def s27 := yes B s26 13
theorem p27 : ¬Good B s27 := packet B s27 (inflate [75,20,12,7,54,50,18,47,53,37,26]) (by decide +kernel)
def s28 := no s26 (single 13)
def s29 := yes B s28 25
theorem p29 : ¬Good B s29 := packet B s29 (inflate [74,15,12,5,30,13,54,47,53,37]) (by decide +kernel)
def s30 := no s28 (single 25)
def s31 := yes B s30 29
theorem p31 : ¬Good B s31 := packet B s31 (inflate [68,5,7,53]) (by decide +kernel)
def s32 := no s30 (single 29)
def s33 := yes B s32 36
theorem p33 : ¬Good B s33 := packet B s33 [0] (by decide +kernel)
def s34 := no s32 (single 36)
def s35 := yes B s34 46
theorem p35 : ¬Good B s35 := packet B s35 (inflate [70,22,21,12,54,53]) (by decide +kernel)
def s36 := no s34 (single 46)
def s37 := yes B s36 52
theorem p37 : ¬Good B s37 := packet B s37 [0] (by decide +kernel)
def s38 := no s36 (single 52)
def s39 := yes B s38 38
theorem p39 : ¬Good B s39 := packet B s39 (inflate [69,13,12,54,42]) (by decide +kernel)
def s40 := no s38 (single 38)
def s41 := yes B s40 53
theorem p41 : ¬Good B s41 := packet B s41 (inflate [69,15,13,12,7]) (by decide +kernel)
def s42 := no s40 (single 53)
def s43 := yes B s42 12
theorem p43 : ¬Good B s43 := packet B s43 (inflate [70,20,19,0,10,67,20,19,0,10,0,7,5,44,42,67,19,7,69,19,7,50,44,42,18,12]) (by decide +kernel)
def s44 := no s42 (single 12)
theorem p44 : ¬Good B s44 := packet B s44 (inflate [68,15,12,18,66,7,5,68,15,50,18,68,20,19,0,15,0,10,44,67,15,50,67,15,0,10,50,44,18,12,67,18,22,66,10,66,44,66,44,22,21,12,66,15,66,10,66,22,21,66,18,15,12,7,5,42]) (by decide +kernel)
theorem p42 : ¬Good B s42 := divide B s42 12 (by decide) p43 p44
theorem p40 : ¬Good B s40 := divide B s40 53 (by decide) p41 p42
theorem p38 : ¬Good B s38 := divide B s38 38 (by decide) p39 p40
theorem p36 : ¬Good B s36 := divide B s36 52 (by decide) p37 p38
theorem p34 : ¬Good B s34 := divide B s34 46 (by decide) p35 p36
theorem p32 : ¬Good B s32 := divide B s32 36 (by decide) p33 p34
theorem p30 : ¬Good B s30 := divide B s30 29 (by decide) p31 p32
theorem p28 : ¬Good B s28 := divide B s28 25 (by decide) p29 p30
theorem p26 : ¬Good B s26 := divide B s26 13 (by decide) p27 p28
def s45 := no s25 (single 51)
def s46 := yes B s45 12
def s47 := yes B s46 25
theorem p47 : ¬Good B s47 := packet B s47 [0] (by decide +kernel)
def s48 := no s46 (single 25)
theorem p48 : ¬Good B s48 := packet B s48 (inflate [71,30,20,14,44,37,12,71,47,39,37,19,18,20,70,14,44,30,20,18,67,37,67,30,14,68,30,14,42,37,12,44,67,39,37,72,12,7,47,39,37,44,42,30,70,12,47,44,39,37,67,12,44,67,22,66,22,19,39,68,42,39,12,44,37,30,20,18,53,54,50]) (by decide +kernel)
theorem p46 : ¬Good B s46 := divide B s46 25 (by decide) p47 p48
def s49 := no s45 (single 12)
def s50 := yes B s49 13
theorem p50 : ¬Good B s50 := packet B s50 (inflate [72,42,39,37,26,54,53,50,72,7,47,39,18,66,44,66,12,69,30,7,47,68,30,7,66,5,12,47,44,39,54,18,53,37,50,26,20]) (by decide +kernel)
def s51 := no s49 (single 13)
def s52 := yes B s51 19
theorem p52 : ¬Good B s52 := packet B s52 (inflate [74,15,5,54,53,47,39,37,7,50,66,26,70,42,67,42,15,5,50,47,37,53,68,5,47,37,69,47,42,15,7,72,10,7,51,47,15,44,42,68,21,5,67,15,66,12,10,44,66,44,67,21,44,66,39,15,7,5,47,42,37,53,50,26,54,30]) (by decide +kernel)
def s53 := no s51 (single 19)
def s54 := yes B s53 25
theorem p54 : ¬Good B s54 := packet B s54 (inflate [71,12,54,47,15,50,44,69,5,51,47,15,66,5,69,12,50,47,44,69,19,50,47,15,70,19,15,0,12,51,50,47,44,5,54,53,37]) (by decide +kernel)
def s55 := no s53 (single 25)
def s56 := yes B s55 36
theorem p56 : ¬Good B s56 := packet B s56 (inflate [68,18,15,68,12,42,44,70,42,15,54,51,44,18,30,50]) (by decide +kernel)
def s57 := no s55 (single 36)
theorem p57 : ¬Good B s57 := packet B s57 (inflate [66,5,67,44,12,67,44,12,5,30,67,5,53,70,22,51,0,12,5,54,53,30,69,44,19,18,53,67,18,12,68,53,44,42,68,44,42,53,18,54,30,66,30,66,44,68,19,0,7,51,54,67,42,0,12,54,44,30,53,69,44,0,15,54,53,30,18,5,47,50]) (by decide +kernel)
theorem p55 : ¬Good B s55 := divide B s55 36 (by decide) p56 p57
theorem p53 : ¬Good B s53 := divide B s53 25 (by decide) p54 p55
theorem p51 : ¬Good B s51 := divide B s51 19 (by decide) p52 p53
theorem p49 : ¬Good B s49 := divide B s49 13 (by decide) p50 p51
theorem p45 : ¬Good B s45 := divide B s45 12 (by decide) p46 p49
theorem p25 : ¬Good B s25 := divide B s25 51 (by decide) p26 p45
theorem p13 : ¬Good B s13 := divide B s13 27 (by decide) p14 p25
theorem p11 : ¬Good B s11 := divide B s11 61 (by decide) p12 p13
theorem p9 : ¬Good B s9 := divide B s9 59 (by decide) p10 p11
theorem p7 : ¬Good B s7 := divide B s7 57 (by decide) p8 p9
theorem p5 : ¬Good B s5 := divide B s5 45 (by decide) p6 p7
theorem p3 : ¬Good B s3 := divide B s3 44 (by decide) p4 p5
def s58 := no s2 (single 22)
def s59 := yes B s58 45
def s60 := yes B s59 57
theorem p60 : ¬Good B s60 := packet B s60 (inflate [80,51,39,30,15,13,19,68,37,19,13,12,7,5,52,28,22,55,20,53,21]) (by decide +kernel)
def s61 := no s59 (single 57)
def s62 := yes B s61 20
theorem p62 : ¬Good B s62 := packet B s62 (inflate [77,18,12,62,55,51,70,19,18,13,12,62,69,42,12,67,42,13,66,37,66,42,66,42,37,13,12,5,51,55,68,47,45,37,68,37,13,5,68,30,0,19,12,62,68,30,0,19,12,62,67,30,0,19,62,66,45,37,13,5,55,51,18,39,15,50,26,20,7,52,28,60]) (by decide +kernel)
def s63 := no s61 (single 20)
def s64 := yes B s63 59
def s65 := yes B s64 52
theorem p65 : ¬Good B s65 := packet B s65 [0] (by decide +kernel)
def s66 := no s64 (single 52)
def s67 := yes B s66 6
theorem p67 : ¬Good B s67 := packet B s67 [0] (by decide +kernel)
def s68 := no s66 (single 6)
def s69 := yes B s68 54
theorem p69 : ¬Good B s69 := packet B s69 [0] (by decide +kernel)
def s70 := no s68 (single 54)
def s71 := yes B s70 21
theorem p71 : ¬Good B s71 := packet B s71 [0] (by decide +kernel)
def s72 := no s70 (single 21)
def s73 := yes B s72 14
theorem p73 : ¬Good B s73 := packet B s73 (inflate [72,28,12,30,26,19,18,20]) (by decide +kernel)
def s74 := no s72 (single 14)
def s75 := yes B s74 38
theorem p75 : ¬Good B s75 := packet B s75 (inflate [73,26,13,12,54,50,19,18,20]) (by decide +kernel)
def s76 := no s74 (single 38)
theorem p76 : ¬Good B s76 := packet B s76 (inflate [74,54,0,47,42,30,20,12,45,37,13,5,69,47,30,26,5,70,54,45,37,13,5,68,47,45,37,71,19,12,45,37,13,5,68,47,45,13,68,28,12,19,68,28,12,19,66,37,66,42,66,45,37,19,13,5,54,50,30,26,20,18]) (by decide +kernel)
theorem p74 : ¬Good B s74 := divide B s74 38 (by decide) p75 p76
theorem p72 : ¬Good B s72 := divide B s72 14 (by decide) p73 p74
theorem p70 : ¬Good B s70 := divide B s70 21 (by decide) p71 p72
theorem p68 : ¬Good B s68 := divide B s68 54 (by decide) p69 p70
theorem p66 : ¬Good B s66 := divide B s66 6 (by decide) p67 p68
theorem p64 : ¬Good B s64 := divide B s64 52 (by decide) p65 p66
def s77 := no s63 (single 59)
def s78 := yes B s77 6
theorem p78 : ¬Good B s78 := packet B s78 [0] (by decide +kernel)
def s79 := no s77 (single 6)
def s80 := yes B s79 27
def s81 := yes B s80 52
theorem p81 : ¬Good B s81 := packet B s81 [0] (by decide +kernel)
def s82 := no s80 (single 52)
def s83 := yes B s82 54
theorem p83 : ¬Good B s83 := packet B s83 [0] (by decide +kernel)
def s84 := no s82 (single 54)
def s85 := yes B s84 14
theorem p85 : ¬Good B s85 := packet B s85 (inflate [69,62,52,51,50]) (by decide +kernel)
def s86 := no s84 (single 14)
def s87 := yes B s86 49
theorem p87 : ¬Good B s87 := packet B s87 (inflate [73,44,42,37,30,13,39,22,5]) (by decide +kernel)
def s88 := no s86 (single 49)
theorem p88 : ¬Good B s88 := packet B s88 (inflate [69,26,22,18,54,70,47,42,52,39,13,67,42,67,19,51,66,42,26,18,39,70,42,30,54,51,52,69,47,42,30,26,66,42,67,14,66,47,0,30,18,51,68,47,44,26,66,14,66,62,66,45,37,66,37,0,30,14,44,66,44,67,19,0,47,44,66,44,30,26,18,51,42,54,52,39,13,22,5]) (by decide +kernel)
theorem p86 : ¬Good B s86 := divide B s86 49 (by decide) p87 p88
theorem p84 : ¬Good B s84 := divide B s84 14 (by decide) p85 p86
theorem p82 : ¬Good B s82 := divide B s82 54 (by decide) p83 p84
theorem p80 : ¬Good B s80 := divide B s80 52 (by decide) p81 p82
def s89 := no s79 (single 27)
def s90 := yes B s89 51
def s91 := yes B s90 52
theorem p91 : ¬Good B s91 := packet B s91 [0] (by decide +kernel)
def s92 := no s90 (single 52)
def s93 := yes B s92 25
theorem p93 : ¬Good B s93 := packet B s93 (inflate [75,42,30,13,12,39,37,22,15,5,55]) (by decide +kernel)
def s94 := no s92 (single 25)
theorem p94 : ¬Good B s94 := packet B s94 (inflate [66,62,73,37,20,12,50,18,15,5,22,70,50,22,18,15,30,67,37,15,67,37,30,69,62,44,42,67,19,0,50,42,18,67,47,18,67,47,13,66,47,18,67,45,13,67,45,13,0,10,44,66,47,66,47,44,18,12,42,37,30,15,22,5,55,39]) (by decide +kernel)
theorem p92 : ¬Good B s92 := divide B s92 25 (by decide) p93 p94
theorem p90 : ¬Good B s90 := divide B s90 52 (by decide) p91 p92
def s95 := no s89 (single 51)
def s96 := yes B s95 52
def s97 := yes B s96 25
theorem p97 : ¬Good B s97 := packet B s97 [0] (by decide +kernel)
def s98 := no s96 (single 25)
def s99 := yes B s98 14
theorem p99 : ¬Good B s99 := packet B s99 (inflate [70,30,22,19,18,20]) (by decide +kernel)
def s100 := no s98 (single 14)
def s101 := yes B s100 19
theorem p101 : ¬Good B s101 := packet B s101 (inflate [69,50,42,39,5]) (by decide +kernel)
def s102 := no s100 (single 19)
theorem p102 : ¬Good B s102 := packet B s102 (inflate [75,12,0,10,44,42,19,13,55,39,30,22,5,70,55,39,30,19,18,68,42,68,42,30,22,19,39,18,72,30,22,14,55,44,39,42,69,42,19,30,22,68,19,51,0,47,42,67,44,42,66,19,68,14,47,44,67,51,0,47,44,19,42,30,22,39,18,13,5,50]) (by decide +kernel)
theorem p100 : ¬Good B s100 := divide B s100 19 (by decide) p101 p102
theorem p98 : ¬Good B s98 := divide B s98 14 (by decide) p99 p100
theorem p96 : ¬Good B s96 := divide B s96 25 (by decide) p97 p98
def s103 := no s95 (single 52)
def s104 := yes B s103 19
theorem p104 : ¬Good B s104 := packet B s104 (inflate [73,42,30,22,13,26,50,15,68,39,22,26,71,42,13,62,30,22,50,70,44,42,50,22,13,67,37,22,66,47,68,44,51,66,44,37,13,42,66,37,66,13,0,54,30,66,54,68,47,44,37,67,44,62,67,47,0,54,44,37,30,13,42,22,50,26,39,15,55,5]) (by decide +kernel)
def s105 := no s103 (single 19)
def s106 := yes B s105 25
theorem p106 : ¬Good B s106 := packet B s106 (inflate [72,19,12,54,51,22,66,12,69,37,66,37,19,54,50,69,39,66,39,19,54,66,37,12,51,50,44,22,15,13,5,55]) (by decide +kernel)
def s107 := no s105 (single 25)
def s108 := yes B s107 49
theorem p108 : ¬Good B s108 := packet B s108 (inflate [74,42,15,13,0,12,44,19,30,22,69,44,22,12,39,37,5,55]) (by decide +kernel)
def s109 := no s107 (single 49)
def s110 := yes B s109 54
theorem p110 : ¬Good B s110 := packet B s110 (inflate [71,44,12,30,22,18,66,12,66,44,66,39,0,12,68,39,37,67,42,39,66,37,12,44,30,22,18,15,13,5]) (by decide +kernel)
def s111 := no s109 (single 54)
def s112 := yes B s111 4
theorem p112 : ¬Good B s112 := packet B s112 (inflate [70,30,0,19,15,62,51,12,0,18]) (by decide +kernel)
def s113 := no s111 (single 4)
def s114 := yes B s113 21
theorem p114 : ¬Good B s114 := packet B s114 (inflate [66,37,67,13,12,67,37,0,19,51,68,44,42,66,42,19,51,67,19,0,47,51,0,12,37,13,39,15]) (by decide +kernel)
def s115 := no s113 (single 21)
theorem p115 : ¬Good B s115 := packet B s115 (inflate [68,37,12,0,18,54,68,42,66,42,37,12,39,69,30,51,44,42,66,44,67,45,0,30,51,66,42,0,12,44,39,37,13,67,51,30,67,42,19,0,54,67,42,19,66,44,37,67,44,42,66,19,51,66,44,0,51,37,30,13,39,18,15]) (by decide +kernel)
theorem p113 : ¬Good B s113 := divide B s113 21 (by decide) p114 p115
theorem p111 : ¬Good B s111 := divide B s111 4 (by decide) p112 p113
theorem p109 : ¬Good B s109 := divide B s109 54 (by decide) p110 p111
theorem p107 : ¬Good B s107 := divide B s107 49 (by decide) p108 p109
theorem p105 : ¬Good B s105 := divide B s105 25 (by decide) p106 p107
theorem p103 : ¬Good B s103 := divide B s103 19 (by decide) p104 p105
theorem p95 : ¬Good B s95 := divide B s95 52 (by decide) p96 p103
theorem p89 : ¬Good B s89 := divide B s89 51 (by decide) p90 p95
theorem p79 : ¬Good B s79 := divide B s79 27 (by decide) p80 p89
theorem p77 : ¬Good B s77 := divide B s77 6 (by decide) p78 p79
theorem p63 : ¬Good B s63 := divide B s63 59 (by decide) p64 p77
theorem p61 : ¬Good B s61 := divide B s61 20 (by decide) p62 p63
theorem p59 : ¬Good B s59 := divide B s59 57 (by decide) p60 p61
def s116 := no s58 (single 45)
def s117 := yes B s116 57
def s118 := yes B s117 44
theorem p118 : ¬Good B s118 := packet B s118 (inflate [72,14,51,53,22,55,19,21]) (by decide +kernel)
def s119 := no s117 (single 44)
def s120 := yes B s119 20
theorem p120 : ¬Good B s120 := packet B s120 (inflate [79,7,62,69,30,18,12,0,5,62,60,55,39,15,51,52,47,37,28,13,19,14,20]) (by decide +kernel)
def s121 := no s119 (single 20)
def s122 := yes B s121 18
theorem p122 : ¬Good B s122 := packet B s122 [0] (by decide +kernel)
def s123 := no s121 (single 18)
def s124 := yes B s123 19
theorem p124 : ¬Good B s124 := packet B s124 [0] (by decide +kernel)
def s125 := no s123 (single 19)
def s126 := yes B s125 52
def s127 := yes B s126 13
theorem p127 : ¬Good B s127 := packet B s127 [0] (by decide +kernel)
def s128 := no s126 (single 13)
def s129 := yes B s128 12
theorem p129 : ¬Good B s129 := packet B s129 (inflate [70,44,42,22,18,28]) (by decide +kernel)
def s130 := no s128 (single 12)
def s131 := yes B s130 27
theorem p131 : ¬Good B s131 := packet B s131 (inflate [73,52,51,42,30,22,7,47,15]) (by decide +kernel)
def s132 := no s130 (single 27)
theorem p132 : ¬Good B s132 := packet B s132 (inflate [67,51,52,72,39,37,18,7,30,22,15,68,18,51,42,71,39,37,18,7,30,22,70,42,37,30,7,5,68,42,39,37,67,42,37,70,60,7,55,44,42,69,26,55,44,67,60,44,66,44,0,39,7,5,42,37,30,22,18,51,15,52,47]) (by decide +kernel)
theorem p130 : ¬Good B s130 := divide B s130 27 (by decide) p131 p132
theorem p128 : ¬Good B s128 := divide B s128 12 (by decide) p129 p130
theorem p126 : ¬Good B s126 := divide B s126 13 (by decide) p127 p128
def s133 := no s125 (single 52)
def s134 := yes B s133 12
theorem p134 : ¬Good B s134 := packet B s134 (inflate [67,37,68,14,51,44,68,12,51,44,73,12,0,5,52,7,47,66,47,30,18,51,39,54,69,12,54,47,39,69,47,39,18,68,42,39,18,12,54,51,44,37,28,22,55]) (by decide +kernel)
def s135 := no s133 (single 12)
def s136 := yes B s135 13
theorem p136 : ¬Good B s136 := packet B s136 (inflate [75,42,18,0,5,44,37,7,54,47,39,22,68,52,44,22,67,7,47,0,12,67,51,66,7,67,51,18,66,51,0,5,67,52,51,18,7,54,47,66,52,68,42,18,7,69,42,7,54,18,68,5,54,18,12,52,47,44,39,22,37,28,55]) (by decide +kernel)
def s137 := no s135 (single 13)
def s138 := yes B s137 36
theorem p138 : ¬Good B s138 := packet B s138 (inflate [70,12,7,62,47,15,71,52,47,18,15,44,22,72,42,18,15,44,30,52,22,55,51]) (by decide +kernel)
def s139 := no s137 (single 36)
def s140 := yes B s139 54
theorem p140 : ¬Good B s140 := packet B s140 (inflate [72,62,44,5,47,30,22,15,70,26,22,15,47,69,42,30,22,68,42,30,22,12,47,44,18,66,52,69,62,67,52,51,18,47,15,70,42,18,15,0,12,52,47,44,30,22,5,28]) (by decide +kernel)
def s141 := no s139 (single 54)
theorem p141 : ¬Good B s141 := packet B s141 (inflate [67,51,47,67,12,68,42,0,5,39,0,12,52,51,47,28,66,51,66,5,67,5,52,51,28,70,12,62,44,30,28,67,44,42,67,42,30,68,44,42,18,52,28,51,66,51,66,51,0,54,15,67,39,30,67,44,66,44,66,44,0,39,30,15,52,51,28,5,47,22]) (by decide +kernel)
theorem p139 : ¬Good B s139 := divide B s139 54 (by decide) p140 p141
theorem p137 : ¬Good B s137 := divide B s137 36 (by decide) p138 p139
theorem p135 : ¬Good B s135 := divide B s135 13 (by decide) p136 p137
theorem p133 : ¬Good B s133 := divide B s133 12 (by decide) p134 p135
theorem p125 : ¬Good B s125 := divide B s125 52 (by decide) p126 p133
theorem p123 : ¬Good B s123 := divide B s123 19 (by decide) p124 p125
theorem p121 : ¬Good B s121 := divide B s121 18 (by decide) p122 p123
theorem p119 : ¬Good B s119 := divide B s119 20 (by decide) p120 p121
theorem p117 : ¬Good B s117 := divide B s117 44 (by decide) p118 p119
def s142 := no s116 (single 57)
def s143 := yes B s142 44
def s144 := yes B s143 20
theorem p144 : ¬Good B s144 := packet B s144 (inflate [78,18,54,66,42,66,42,18,15,55,39,20,69,19,54,30,20,72,10,5,55,54,30,42,39,68,42,0,19,55,39,67,19,54,68,55,54,42,39,30,20,15,14,51,62,7,52,50,28,26,60]) (by decide +kernel)
def s145 := no s143 (single 20)
def s146 := yes B s145 59
theorem p146 : ¬Good B s146 := packet B s146 (inflate [73,44,15,42,67,14,42,71,42,15,50,39,26,18,66,51,68,44,39,42,66,51,66,51,67,50,42,39,26,18,15,14,54,30,19,7,55,53,22]) (by decide +kernel)
def s147 := no s145 (single 59)
def s148 := yes B s147 6
theorem p148 : ¬Good B s148 := packet B s148 [0] (by decide +kernel)
def s149 := no s147 (single 6)
def s150 := yes B s149 25
theorem p150 : ¬Good B s150 := packet B s150 (inflate [70,14,54,53,22,69,50,54,15,5,68,19,14,53,69,14,5,42,15,71,42,54,50,22,15,5,71,15,66,15,14,5,54,50,42,22,19,53,52,51,44,55]) (by decide +kernel)
def s151 := no s149 (single 25)
def s152 := yes B s151 49
def s153 := yes B s152 54
theorem p153 : ¬Good B s153 := packet B s153 (inflate [74,62,42,19,12,5,22,14,44,28]) (by decide +kernel)
def s154 := no s152 (single 54)
theorem p154 : ¬Good B s154 := packet B s154 (inflate [70,44,42,19,14,53,72,51,14,5,39,19,30,22,72,14,0,53,42,12,39,30,22,5,67,42,71,51,39,15,5,20,14,67,14,5,53,68,62,20,67,62,39,68,51,15,67,51,15,0,10,62,39,20,5,14,66,12,67,39,66,39,14,12,5,53,42,30,22,19,44,28]) (by decide +kernel)
theorem p152 : ¬Good B s152 := divide B s152 54 (by decide) p153 p154
def s155 := no s151 (single 49)
def s156 := yes B s155 54
def s157 := yes B s156 27
theorem p157 : ¬Good B s157 := packet B s157 [0,0,0,42,15] (by decide +kernel)
def s158 := no s156 (single 27)
def s159 := yes B s158 29
theorem p159 : ¬Good B s159 := packet B s159 (inflate [68,19,15,5]) (by decide +kernel)
def s160 := no s158 (single 29)
def s161 := yes B s160 43
theorem p161 : ¬Good B s161 := packet B s161 (inflate [70,62,15,14,22,18]) (by decide +kernel)
def s162 := no s160 (single 43)
theorem p162 : ¬Good B s162 := packet B s162 (inflate [68,19,67,19,12,68,19,18,66,62,66,51,19,14,12,5,15,52,42,69,15,5,66,62,0,52,20,14,18,68,15,5,18,67,15,5,67,19,18,69,12,19,18,15,5,62,14,68,19,15,5,67,19,18,67,15,66,15,20,18,68,54,0,19,18,15,14,5,62,52,42,22]) (by decide +kernel)
theorem p160 : ¬Good B s160 := divide B s160 43 (by decide) p161 p162
theorem p158 : ¬Good B s158 := divide B s158 29 (by decide) p159 p160
theorem p156 : ¬Good B s156 := divide B s156 27 (by decide) p157 p158
def s163 := no s155 (single 54)
def s164 := yes B s163 21
theorem p164 : ¬Good B s164 := packet B s164 (inflate [71,39,0,20,15,19,52,28,51,73,14,5,52,39,28,19,15,51,67,19,51,68,62,67,47,52,67,62,52,10,5,15,12,66,10,71,13,0,10,62,12,5,39,15,68,62,5,39,67,39,15,12,19,52,51,28,44,42]) (by decide +kernel)
def s165 := no s163 (single 21)
def s166 := yes B s165 27
theorem p166 : ¬Good B s166 := packet B s166 (inflate [67,42,15,67,14,51,67,30,62,69,14,62,51,44,19,67,14,51,69,14,0,12,0,10,0,18,0,13,62,39,5,66,19,68,19,66,18,62,52,39,68,39,0,62,52,19,14,5,51,44,15,42,53]) (by decide +kernel)
def s167 := no s165 (single 27)
def s168 := yes B s167 51
theorem p168 : ¬Good B s168 := packet B s168 (inflate [70,14,5,19,0,54,39,53,67,15,39,67,44,19,68,62,19,66,62,66,18,67,10,62,44,19,5,39,15,14,66,19,68,62,44,19,14,67,19,0,54,15,67,62,19,67,37,19,66,37,66,19,18,15,66,62,67,18,0,10,15,66,15,0,10,62,19,14,5,44,39,53,42]) (by decide +kernel)
def s169 := no s167 (single 51)
def s170 := yes B s169 52
theorem p170 : ¬Good B s170 := packet B s170 (inflate [68,14,30,20,67,30,62,66,44,68,62,44,30,20,19,70,20,39,19,5,44,69,51,39,5,0,18,14,66,62,66,20,19,68,62,66,62,19,39,66,19,18,20,68,13,39,62,67,62,39,66,62,20,19,14,5,44,30,15,42]) (by decide +kernel)
def s171 := no s169 (single 52)
theorem p171 : ¬Good B s171 := packet B s171 (inflate [72,13,12,44,42,39,15,5,69,44,42,54,30,70,12,15,44,42,39,67,54,67,39,15,67,39,15,54,44,42,30,5,62,67,15,66,20,68,12,15,39,5,44,42,67,54,0,51,69,12,15,39,5,68,54,39,5,62,67,15,5,67,15,5,0,62,54,51,44,42,30,19]) (by decide +kernel)
theorem p169 : ¬Good B s169 := divide B s169 52 (by decide) p170 p171
theorem p167 : ¬Good B s167 := divide B s167 51 (by decide) p168 p169
theorem p165 : ¬Good B s165 := divide B s165 27 (by decide) p166 p167
theorem p163 : ¬Good B s163 := divide B s163 21 (by decide) p164 p165
theorem p155 : ¬Good B s155 := divide B s155 54 (by decide) p156 p163
theorem p151 : ¬Good B s151 := divide B s151 49 (by decide) p152 p155
theorem p149 : ¬Good B s149 := divide B s149 25 (by decide) p150 p151
theorem p147 : ¬Good B s147 := divide B s147 6 (by decide) p148 p149
theorem p145 : ¬Good B s145 := divide B s145 59 (by decide) p146 p147
theorem p143 : ¬Good B s143 := divide B s143 20 (by decide) p144 p145
def s172 := no s142 (single 44)
def s173 := yes B s172 19
def s174 := yes B s173 6
def s175 := yes B s174 61
theorem p175 : ¬Good B s175 := packet B s175 [0] (by decide +kernel)
def s176 := no s174 (single 61)
def s177 := yes B s176 52
theorem p177 : ¬Good B s177 := packet B s177 [0] (by decide +kernel)
def s178 := no s176 (single 52)
def s179 := yes B s178 29
theorem p179 : ¬Good B s179 := packet B s179 [0] (by decide +kernel)
def s180 := no s178 (single 29)
def s181 := yes B s180 53
theorem p181 : ¬Good B s181 := packet B s181 [0] (by decide +kernel)
def s182 := no s180 (single 53)
def s183 := yes B s182 13
theorem p183 : ¬Good B s183 := packet B s183 (inflate [72,22,0,19,60,55,50,44,42,21]) (by decide +kernel)
def s184 := no s182 (single 13)
def s185 := yes B s184 20
theorem p185 : ¬Good B s185 := packet B s185 (inflate [72,37,67,28,13,10,50,47,44,26,60,42]) (by decide +kernel)
def s186 := no s184 (single 20)
theorem p186 : ¬Good B s186 := packet B s186 (inflate [66,22,67,55,22,67,19,13,67,22,13,68,19,12,50,66,19,0,10,67,37,66,37,19,66,19,0,12,10,50,22,13,60,26,67,22,19,69,37,66,12,10,50,47,26,71,52,0,10,47,37,13,50,26,22,67,47,26,0,51,69,37,13,66,10,51,50,26,22,19,60,55,44,42]) (by decide +kernel)
theorem p184 : ¬Good B s184 := divide B s184 20 (by decide) p185 p186
theorem p182 : ¬Good B s182 := divide B s182 13 (by decide) p183 p184
theorem p180 : ¬Good B s180 := divide B s180 53 (by decide) p181 p182
theorem p178 : ¬Good B s178 := divide B s178 29 (by decide) p179 p180
theorem p176 : ¬Good B s176 := divide B s176 52 (by decide) p177 p178
theorem p174 : ¬Good B s174 := divide B s174 61 (by decide) p175 p176
def s187 := no s173 (single 6)
def s188 := yes B s187 20
def s189 := yes B s188 61
theorem p189 : ¬Good B s189 := packet B s189 [0] (by decide +kernel)
def s190 := no s188 (single 61)
def s191 := yes B s190 13
theorem p191 : ¬Good B s191 := packet B s191 (inflate [73,55,54,47,26,60,50,42,39]) (by decide +kernel)
def s192 := no s190 (single 13)
def s193 := yes B s192 41
theorem p193 : ¬Good B s193 := packet B s193 [0] (by decide +kernel)
def s194 := no s192 (single 41)
def s195 := yes B s194 59
theorem p195 : ¬Good B s195 := packet B s195 [0] (by decide +kernel)
def s196 := no s194 (single 59)
def s197 := yes B s196 14
theorem p197 : ¬Good B s197 := packet B s197 (inflate [76,55,53,50,44,39,37,28,10,30,54,26]) (by decide +kernel)
def s198 := no s196 (single 14)
theorem p198 : ¬Good B s198 := packet B s198 (inflate [67,50,47,72,10,52,44,13,54,50,30,70,28,10,54,30,50,67,10,30,68,55,54,37,66,13,66,28,69,53,44,37,28,55,68,44,52,51,68,52,51,44,10,67,10,44,66,28,5,66,10,0,5,55,37,13,54,30,50,47,39,26]) (by decide +kernel)
theorem p196 : ¬Good B s196 := divide B s196 14 (by decide) p197 p198
theorem p194 : ¬Good B s194 := divide B s194 59 (by decide) p195 p196
theorem p192 : ¬Good B s192 := divide B s192 41 (by decide) p193 p194
theorem p190 : ¬Good B s190 := divide B s190 13 (by decide) p191 p192
theorem p188 : ¬Good B s188 := divide B s188 61 (by decide) p189 p190
def s199 := no s187 (single 20)
def s200 := yes B s199 61
theorem p200 : ¬Good B s200 := packet B s200 (inflate [72,47,37,14,13,69,50,44,14,13,69,47,37,14,13,71,47,26,60,50,14,13,70,47,37,22,0,10,26,19,66,19,66,50,67,19,0,10,66,50,47,60,37,26,66,50,66,50,19,66,19,68,50,22,66,50,47,26,67,47,26,19,60,37,14,13,53,44,55,42,39,15,5]) (by decide +kernel)
def s201 := no s199 (single 61)
def s202 := yes B s201 52
def s203 := yes B s202 41
theorem p203 : ¬Good B s203 := packet B s203 [0] (by decide +kernel)
def s204 := no s202 (single 41)
def s205 := yes B s204 13
theorem p205 : ¬Good B s205 := packet B s205 (inflate [75,43,28,47,5,50,39,26,15,44,60]) (by decide +kernel)
def s206 := no s204 (single 13)
def s207 := yes B s206 14
theorem p207 : ¬Good B s207 := packet B s207 (inflate [73,19,5,28,10,30,44,26,60]) (by decide +kernel)
def s208 := no s206 (single 14)
def s209 := yes B s208 59
theorem p209 : ¬Good B s209 := packet B s209 (inflate [69,47,39,30,13]) (by decide +kernel)
def s210 := no s208 (single 59)
def s211 := yes B s210 4
theorem p211 : ¬Good B s211 := packet B s211 (inflate [70,19,10,67,19,50,66,13,67,19,0,13,50,39,10,47,44,30,26]) (by decide +kernel)
def s212 := no s210 (single 4)
theorem p212 : ¬Good B s212 := packet B s212 (inflate [69,19,30,67,50,47,67,50,47,67,19,10,67,19,66,19,10,50,47,30,28,39,44,26,68,50,47,44,69,52,47,50,39,67,10,66,50,47,39,67,22,50,67,22,10,67,22,10,50,66,10,66,52,0,22,66,28,0,22,10,50,47,39,44,30,26,13]) (by decide +kernel)
theorem p210 : ¬Good B s210 := divide B s210 4 (by decide) p211 p212
theorem p208 : ¬Good B s208 := divide B s208 59 (by decide) p209 p210
theorem p206 : ¬Good B s206 := divide B s206 14 (by decide) p207 p208
theorem p204 : ¬Good B s204 := divide B s204 13 (by decide) p205 p206
theorem p202 : ¬Good B s202 := divide B s202 41 (by decide) p203 p204
def s213 := no s201 (single 52)
def s214 := yes B s213 41
theorem p214 : ¬Good B s214 := packet B s214 (inflate [70,14,47,55,54,30,70,47,37,26,54,55,67,30,22,68,54,22,66,13,0,54,39,30,15,14,5]) (by decide +kernel)
def s215 := no s213 (single 41)
def s216 := yes B s215 4
def s217 := yes B s216 29
theorem p217 : ¬Good B s217 := packet B s217 (inflate [68,19,67,47,39,68,51,47,39,19,50,44,55]) (by decide +kernel)
def s218 := no s216 (single 29)
def s219 := yes B s218 53
theorem p219 : ¬Good B s219 := packet B s219 (inflate [71,55,47,44,39,26,15,67,44,19,68,39,19,68,47,19,15,10,44,26,14]) (by decide +kernel)
def s220 := no s218 (single 53)
def s221 := yes B s220 54
theorem p221 : ¬Good B s221 := packet B s221 (inflate [69,15,26,44,50,68,15,50,44,67,15,50,67,10,60,67,18,15,66,19,66,19,66,19,12,10,66,19,66,19,0,12,10,66,12,66,12,19,66,12,0,22,66,12,0,22,19,18,67,19,18,66,18,13,66,18,0,13,12,10,47,15,60,50,44,26,14]) (by decide +kernel)
def s222 := no s220 (single 54)
def s223 := yes B s222 13
theorem p223 : ¬Good B s223 := packet B s223 (inflate [69,19,47,44,39,69,15,60,47,44,67,52,22,66,22,19,69,52,22,66,22,19,60,68,37,22,66,22,19,66,37,0,19,0,18,15,60,47,44,39,26,50]) (by decide +kernel)
def s224 := no s222 (single 13)
theorem p224 : ¬Good B s224 := packet B s224 (inflate [69,15,50,47,68,51,50,47,19,44,67,15,50,67,19,47,66,19,10,66,22,0,19,67,12,66,12,22,60,66,22,0,51,19,10,66,15,68,37,39,66,52,0,39,22,66,39,0,22,19,15,67,12,22,66,22,0,51,19,66,22,0,39,0,19,15,10,60,47,50,44,26]) (by decide +kernel)
theorem p222 : ¬Good B s222 := divide B s222 13 (by decide) p223 p224
theorem p220 : ¬Good B s220 := divide B s220 54 (by decide) p221 p222
theorem p218 : ¬Good B s218 := divide B s218 53 (by decide) p219 p220
theorem p216 : ¬Good B s216 := divide B s216 29 (by decide) p217 p218
def s225 := no s215 (single 4)
def s226 := yes B s225 13
def s227 := yes B s226 54
theorem p227 : ¬Good B s227 := packet B s227 (inflate [71,22,54,68,37,28,67,37,28,66,43,0,28,22,18,54,15,26,60,50,44]) (by decide +kernel)
def s228 := no s226 (single 54)
theorem p228 : ¬Good B s228 := packet B s228 (inflate [71,52,30,22,54,60,50,68,37,22,67,47,37,15,54,70,15,50,37,26,54,66,19,66,47,68,10,28,66,28,22,47,26,37,70,37,28,47,26,15,67,37,15,67,30,22,67,52,47,67,52,0,47,30,22,15,67,28,22,67,52,0,28,22,66,28,0,22,47,15,37,26,54,50,44,60,39]) (by decide +kernel)
theorem p226 : ¬Good B s226 := divide B s226 54 (by decide) p227 p228
def s229 := no s225 (single 13)
def s230 := yes B s229 54
def s231 := yes B s230 29
theorem p231 : ¬Good B s231 := packet B s231 (inflate [69,19,67,39,37,13,15,60,50]) (by decide +kernel)
def s232 := no s230 (single 29)
theorem p232 : ¬Good B s232 := packet B s232 (inflate [68,47,66,50,22,15,13,68,54,50,66,28,69,15,12,28,66,15,66,15,66,15,12,28,22,54,50,26,44,70,50,66,37,28,22,54,26,44,68,22,50,26,66,26,67,28,26,22,66,47,0,22,66,28,67,37,0,19,52,66,37,28,47,66,47,66,47,0,37,54,22,26,50,44,15,13,60]) (by decide +kernel)
theorem p230 : ¬Good B s230 := divide B s230 29 (by decide) p231 p232
def s233 := no s229 (single 54)
def s234 := yes B s233 14
theorem p234 : ¬Good B s234 := packet B s234 (inflate [68,22,30,68,19,30,22,66,19,68,50,0,19,39,37,67,10,66,50,66,39,10,37,22,30,26,60,44,54]) (by decide +kernel)
def s235 := no s233 (single 14)
def s236 := yes B s235 29
theorem p236 : ¬Good B s236 := packet B s236 (inflate [67,47,67,19,47,66,50,68,26,66,54,51,47,50,37,60,44,39]) (by decide +kernel)
def s237 := no s235 (single 29)
theorem p237 : ¬Good B s237 := packet B s237 (inflate [67,13,54,68,13,54,22,66,13,67,26,0,19,13,66,22,0,19,67,51,22,13,54,50,60,44,67,47,69,10,47,26,13,60,44,67,44,0,22,19,0,13,67,19,67,47,0,10,0,22,50,26,44,68,26,50,44,67,26,0,22,44,37,13,60,54,39]) (by decide +kernel)
theorem p235 : ¬Good B s235 := divide B s235 29 (by decide) p236 p237
theorem p233 : ¬Good B s233 := divide B s233 14 (by decide) p234 p235
theorem p229 : ¬Good B s229 := divide B s229 54 (by decide) p230 p233
theorem p225 : ¬Good B s225 := divide B s225 13 (by decide) p226 p229
theorem p215 : ¬Good B s215 := divide B s215 4 (by decide) p216 p225
theorem p213 : ¬Good B s213 := divide B s213 41 (by decide) p214 p215
theorem p201 : ¬Good B s201 := divide B s201 52 (by decide) p202 p213
theorem p199 : ¬Good B s199 := divide B s199 61 (by decide) p200 p201
theorem p187 : ¬Good B s187 := divide B s187 20 (by decide) p188 p199
theorem p173 : ¬Good B s173 := divide B s173 6 (by decide) p174 p187
def s238 := no s172 (single 19)
def s239 := yes B s238 20
def s240 := yes B s239 59
def s241 := yes B s240 13
theorem p241 : ¬Good B s241 := packet B s241 [0] (by decide +kernel)
def s242 := no s240 (single 13)
def s243 := yes B s242 41
theorem p243 : ¬Good B s243 := packet B s243 (inflate [76,28,26,62,19,18,7,37,13,39,15,47]) (by decide +kernel)
def s244 := no s242 (single 41)
def s245 := yes B s244 46
theorem p245 : ¬Good B s245 := packet B s245 (inflate [74,30,28,26,37,13,10,7,62,19]) (by decide +kernel)
def s246 := no s244 (single 46)
def s247 := yes B s246 6
theorem p247 : ¬Good B s247 := packet B s247 (inflate [71,51,30,67,51,30,28,62,37,19,13]) (by decide +kernel)
def s248 := no s246 (single 6)
def s249 := yes B s248 12
theorem p249 : ¬Good B s249 := packet B s249 (inflate [70,28,67,28,26,15,62,19,39,37]) (by decide +kernel)
def s250 := no s248 (single 12)
theorem p250 : ¬Good B s250 := packet B s250 (inflate [69,28,67,28,53,68,53,39,28,26,10,62,37,19,70,30,26,37,62,39,67,50,66,26,10,62,67,50,62,66,55,0,18,66,28,67,30,28,55,67,54,53,68,54,53,52,51,50,67,30,28,67,30,28,66,28,10,55,67,28,30,66,28,18,67,54,53,0,18,0,10,55,50,26,62,39,37,19,15]) (by decide +kernel)
theorem p248 : ¬Good B s248 := divide B s248 12 (by decide) p249 p250
theorem p246 : ¬Good B s246 := divide B s246 6 (by decide) p247 p248
theorem p244 : ¬Good B s244 := divide B s244 46 (by decide) p245 p246
theorem p242 : ¬Good B s242 := divide B s242 41 (by decide) p243 p244
theorem p240 : ¬Good B s240 := divide B s240 13 (by decide) p241 p242
def s251 := no s239 (single 59)
def s252 := yes B s251 27
def s253 := yes B s252 61
theorem p253 : ¬Good B s253 := packet B s253 [0] (by decide +kernel)
def s254 := no s252 (single 61)
def s255 := yes B s254 13
theorem p255 : ¬Good B s255 := packet B s255 (inflate [72,55,54,47,39,50,7,42]) (by decide +kernel)
def s256 := no s254 (single 13)
def s257 := yes B s256 41
theorem p257 : ¬Good B s257 := packet B s257 (inflate [73,52,51,50,39,7,13,47,15]) (by decide +kernel)
def s258 := no s256 (single 41)
theorem p258 : ¬Good B s258 := packet B s258 (inflate [75,55,53,30,19,51,50,47,54,52,13,70,15,55,47,39,50,68,10,55,52,70,19,10,51,52,50,68,10,55,39,68,30,26,39,70,44,10,30,54,19,68,30,26,54,66,19,66,30,67,5,30,19,67,18,0,37,0,10,19,55,54,51,39,52,50,47,15,13,7]) (by decide +kernel)
theorem p256 : ¬Good B s256 := divide B s256 41 (by decide) p257 p258
theorem p254 : ¬Good B s254 := divide B s254 13 (by decide) p255 p256
theorem p252 : ¬Good B s252 := divide B s252 61 (by decide) p253 p254
def s259 := no s251 (single 27)
def s260 := yes B s259 51
def s261 := yes B s260 61
theorem p261 : ¬Good B s261 := packet B s261 [0] (by decide +kernel)
def s262 := no s260 (single 61)
def s263 := yes B s262 41
theorem p263 : ¬Good B s263 := packet B s263 (inflate [73,30,26,15,14,7,37,47,39]) (by decide +kernel)
def s264 := no s262 (single 41)
def s265 := yes B s264 6
theorem p265 : ¬Good B s265 := packet B s265 (inflate [75,12,10,54,53,19,47,26,37,30,14]) (by decide +kernel)
def s266 := no s264 (single 6)
def s267 := yes B s266 25
theorem p267 : ¬Good B s267 := packet B s267 (inflate [73,54,53,39,19,15,14,47,37]) (by decide +kernel)
def s268 := no s266 (single 25)
def s269 := yes B s268 36
theorem p269 : ¬Good B s269 := packet B s269 (inflate [69,10,47,15,14]) (by decide +kernel)
def s270 := no s268 (single 36)
def s271 := yes B s270 38
theorem p271 : ¬Good B s271 := packet B s271 [0] (by decide +kernel)
def s272 := no s270 (single 38)
def s273 := yes B s272 46
theorem p273 : ¬Good B s273 := packet B s273 (inflate [71,53,50,12,19,10,14]) (by decide +kernel)
def s274 := no s272 (single 46)
def s275 := yes B s274 13
theorem p275 : ¬Good B s275 := packet B s275 (inflate [69,55,54,53,19,66,50,66,55,0,50,19,15]) (by decide +kernel)
def s276 := no s274 (single 13)
theorem p276 : ¬Good B s276 := packet B s276 (inflate [69,54,53,10,30,68,55,54,53,67,3,53,66,44,68,44,12,54,53,10,30,19,66,50,67,5,55,67,55,53,50,19,66,50,66,50,0,13,10,66,18,0,13,0,3,66,12,0,3,66,12,0,3,0,55,54,53,67,54,53,0,13,5,67,54,53,50,68,44,12,55,67,54,53,50,66,55,0,50,13,10,19,30,15]) (by decide +kernel)
theorem p274 : ¬Good B s274 := divide B s274 13 (by decide) p275 p276
theorem p272 : ¬Good B s272 := divide B s272 46 (by decide) p273 p274
theorem p270 : ¬Good B s270 := divide B s270 38 (by decide) p271 p272
theorem p268 : ¬Good B s268 := divide B s268 36 (by decide) p269 p270
theorem p266 : ¬Good B s266 := divide B s266 25 (by decide) p267 p268
theorem p264 : ¬Good B s264 := divide B s264 6 (by decide) p265 p266
theorem p262 : ¬Good B s262 := divide B s262 41 (by decide) p263 p264
theorem p260 : ¬Good B s260 := divide B s260 61 (by decide) p261 p262
def s277 := no s259 (single 51)
def s278 := yes B s277 61
theorem p278 : ¬Good B s278 := packet B s278 (inflate [69,14,13,51,19,70,26,13,5,39,15,72,42,18,12,51,66,42,66,42,18,15,37,39,26,69,14,26,51,37,67,14,66,26,66,26,0,14,51,39,37,15,13,19,7]) (by decide +kernel)
def s279 := no s277 (single 61)
def s280 := yes B s279 13
def s281 := yes B s280 25
theorem p281 : ¬Good B s281 := packet B s281 (inflate [71,15,55,50,44,7,66,19,67,19,7,66,7,0,54,53,50,37,42]) (by decide +kernel)
def s282 := no s280 (single 25)
def s283 := yes B s282 49
def s284 := yes B s283 36
theorem p284 : ¬Good B s284 := packet B s284 [0] (by decide +kernel)
def s285 := no s283 (single 36)
def s286 := yes B s285 6
theorem p286 : ¬Good B s286 := packet B s286 (inflate [69,42,12,47,19]) (by decide +kernel)
def s287 := no s285 (single 6)
theorem p287 : ¬Good B s287 := packet B s287 (inflate [70,44,42,12,55,47,69,53,12,55,47,68,44,66,44,30,66,30,18,66,30,0,18,15,66,30,0,18,0,15,13,66,30,0,18,0,15,0,13,10,66,30,0,18,0,15,0,13,0,10,5,66,30,0,18,0,15,0,13,0,10,0,5,3,67,13,0,10,0,5,0,3,53,66,3,66,10,0,5,0,3,53,44,12,55,47,42,19]) (by decide +kernel)
theorem p285 : ¬Good B s285 := divide B s285 6 (by decide) p286 p287
theorem p283 : ¬Good B s283 := divide B s283 36 (by decide) p284 p285
def s288 := no s282 (single 49)
def s289 := yes B s288 6
theorem p289 : ¬Good B s289 := packet B s289 (inflate [68,19,18,54,69,42,18,12,19,68,51,18,67,44,18,0,53,42,19,54,37]) (by decide +kernel)
def s290 := no s288 (single 6)
def s291 := yes B s290 36
theorem p291 : ¬Good B s291 := packet B s291 (inflate [70,30,19,67,30,19,15,44,18,70,18,54,51,44,19,68,47,39,67,51,66,51,47,39,19,44,68,47,44,39,68,51,66,51,47,44,39,19,18,15,55,42]) (by decide +kernel)
def s292 := no s290 (single 36)
def s293 := yes B s292 38
theorem p293 : ¬Good B s293 := packet B s293 (inflate [66,54,66,12,66,18,0,53,54,19]) (by decide +kernel)
def s294 := no s292 (single 38)
def s295 := yes B s294 41
theorem p295 : ¬Good B s295 := packet B s295 (inflate [67,12,55,68,19,12,51,67,19,0,15,55,47,18]) (by decide +kernel)
def s296 := no s294 (single 41)
def s297 := yes B s296 46
theorem p297 : ¬Good B s297 := packet B s297 (inflate [68,30,0,12,53,54,67,3,66,3,55,51,66,44,0,18,0,15,0,13,66,18,0,15,0,13,10,0,5,0,3,0,12,66,55,67,44,30,18,66,18,0,12,66,18,0,12,55,53,51,54,19]) (by decide +kernel)
def s298 := no s296 (single 46)
theorem p298 : ¬Good B s298 := packet B s298 (inflate [67,54,19,66,19,12,67,10,0,5,0,3,66,12,0,10,0,5,0,3,15,19,68,15,12,19,66,44,66,44,19,54,53,55,66,15,67,44,53,67,55,53,15,54,67,55,15,67,12,44,66,44,15,66,44,66,44,53,66,44,0,53,15,55,54,19,18]) (by decide +kernel)
theorem p296 : ¬Good B s296 := divide B s296 46 (by decide) p297 p298
theorem p294 : ¬Good B s294 := divide B s294 41 (by decide) p295 p296
theorem p292 : ¬Good B s292 := divide B s292 38 (by decide) p293 p294
theorem p290 : ¬Good B s290 := divide B s290 36 (by decide) p291 p292
theorem p288 : ¬Good B s288 := divide B s288 6 (by decide) p289 p290
theorem p282 : ¬Good B s282 := divide B s282 49 (by decide) p283 p288
theorem p280 : ¬Good B s280 := divide B s280 25 (by decide) p281 p282
def s299 := no s279 (single 13)
def s300 := yes B s299 25
def s301 := yes B s300 12
theorem p301 : ¬Good B s301 := packet B s301 (inflate [69,37,7,19,69,50,44,7,67,55,47,66,53,50,37,19,54,42]) (by decide +kernel)
def s302 := no s300 (single 12)
theorem p302 : ¬Good B s302 := packet B s302 (inflate [71,42,66,42,37,7,54,50,47,15,69,55,37,47,15,69,55,53,37,69,54,47,44,70,30,54,44,55,47,7,50,69,39,7,55,68,55,53,54,66,55,0,5,66,5,66,5,0,53,55,54,7,50,47,37,15,51,42,19]) (by decide +kernel)
theorem p300 : ¬Good B s300 := divide B s300 12 (by decide) p301 p302
def s303 := no s299 (single 25)
def s304 := yes B s303 49
def s305 := yes B s304 18
theorem p305 : ¬Good B s305 := packet B s305 (inflate [68,55,37,7,72,44,42,37,12,0,13,7,47,39,30]) (by decide +kernel)
def s306 := no s304 (single 18)
def s307 := yes B s306 36
theorem p307 : ¬Good B s307 := packet B s307 (inflate [70,13,7,47,0,10,30,42]) (by decide +kernel)
def s308 := no s306 (single 36)
def s309 := yes B s308 41
theorem p309 : ¬Good B s309 := packet B s309 (inflate [67,51,69,30,12,7,55,67,55,30,66,30,0,7,5,13,47,39]) (by decide +kernel)
def s310 := no s308 (single 41)
theorem p310 : ¬Good B s310 := packet B s310 (inflate [69,44,30,12,67,30,12,68,44,30,12,66,51,0,30,67,51,44,66,51,66,53,0,51,0,10,44,30,12,55,47,7,39,67,51,0,10,66,51,68,44,12,0,10,51,30,67,51,55,67,44,12,0,5,67,15,12,0,5,0,10,55,30,7,47,39,13]) (by decide +kernel)
theorem p308 : ¬Good B s308 := divide B s308 41 (by decide) p309 p310
theorem p306 : ¬Good B s306 := divide B s306 36 (by decide) p307 p308
theorem p304 : ¬Good B s304 := divide B s304 18 (by decide) p305 p306
def s311 := no s303 (single 49)
def s312 := yes B s311 6
theorem p312 : ¬Good B s312 := packet B s312 (inflate [70,12,44,42,54,30,68,30,0,18,13,51,69,47,44,54,30,67,30,66,30,37,54,69,54,53,47,37,69,44,0,18,47,54,37,30,13,51,42,19]) (by decide +kernel)
def s313 := no s311 (single 6)
def s314 := yes B s313 12
def s315 := yes B s314 41
theorem p315 : ¬Good B s315 := packet B s315 (inflate [70,54,51,37,55,67,30,54,67,47,37,19,18,39]) (by decide +kernel)
def s316 := no s314 (single 41)
def s317 := yes B s316 18
theorem p317 : ¬Good B s317 := packet B s317 (inflate [68,44,30,69,55,53,47,37,67,15,44,67,12,66,53,47,44,37,30,39,54]) (by decide +kernel)
def s318 := no s316 (single 18)
theorem p318 : ¬Good B s318 := packet B s318 (inflate [67,15,55,66,51,66,15,68,15,55,54,51,44,30,66,44,67,44,30,54,67,10,51,67,44,0,18,15,47,66,53,66,22,66,44,12,66,55,0,12,51,30,66,30,66,30,12,67,44,30,18,67,30,0,53,44,66,30,18,55,47,54,39,37]) (by decide +kernel)
theorem p316 : ¬Good B s316 := divide B s316 18 (by decide) p317 p318
theorem p314 : ¬Good B s314 := divide B s314 41 (by decide) p315 p316
def s319 := no s313 (single 12)
def s320 := yes B s319 18
theorem p320 : ¬Good B s320 := packet B s320 (inflate [71,53,44,37,30,54,42,69,44,54,42,30,66,47,66,30,66,30,47,42,39,15]) (by decide +kernel)
def s321 := no s319 (single 18)
theorem p321 : ¬Good B s321 := packet B s321 (inflate [66,51,67,55,66,10,30,67,47,55,66,10,66,55,47,30,15,51,42,67,5,51,66,51,0,15,47,67,10,54,66,55,67,5,0,10,54,30,51,68,44,54,30,67,55,66,44,0,55,30,54,51,66,30,66,30,0,51,39,15,47,42,37]) (by decide +kernel)
theorem p319 : ¬Good B s319 := divide B s319 18 (by decide) p320 p321
theorem p313 : ¬Good B s313 := divide B s313 12 (by decide) p314 p319
theorem p311 : ¬Good B s311 := divide B s311 6 (by decide) p312 p313
theorem p303 : ¬Good B s303 := divide B s303 49 (by decide) p304 p311
theorem p299 : ¬Good B s299 := divide B s299 25 (by decide) p300 p303
theorem p279 : ¬Good B s279 := divide B s279 13 (by decide) p280 p299
theorem p277 : ¬Good B s277 := divide B s277 61 (by decide) p278 p279
theorem p259 : ¬Good B s259 := divide B s259 51 (by decide) p260 p277
theorem p251 : ¬Good B s251 := divide B s251 27 (by decide) p252 p259
theorem p239 : ¬Good B s239 := divide B s239 59 (by decide) p240 p251
def s322 := no s238 (single 20)
def s323 := yes B s322 59
def s324 := yes B s323 52
def s325 := yes B s324 18
theorem p325 : ¬Good B s325 := packet B s325 [0] (by decide +kernel)
def s326 := no s324 (single 18)
def s327 := yes B s326 13
theorem p327 : ¬Good B s327 := packet B s327 (inflate [71,47,39,26,18,7,42]) (by decide +kernel)
def s328 := no s326 (single 13)
def s329 := yes B s328 41
theorem p329 : ¬Good B s329 := packet B s329 (inflate [74,26,22,39,30,18,7,13,47,15]) (by decide +kernel)
def s330 := no s328 (single 41)
def s331 := yes B s330 6
theorem p331 : ¬Good B s331 := packet B s331 (inflate [70,51,66,51,68,52,51,28,26,22,47,30,18,13]) (by decide +kernel)
def s332 := no s330 (single 6)
def s333 := yes B s332 12
theorem p333 : ¬Good B s333 := packet B s333 (inflate [73,30,28,22,15,47,39,26,18]) (by decide +kernel)
def s334 := no s332 (single 12)
def s335 := yes B s334 14
theorem p335 : ¬Good B s335 := packet B s335 (inflate [69,30,28,18,68,30,28,18,10,26]) (by decide +kernel)
def s336 := no s334 (single 14)
def s337 := yes B s336 46
theorem p337 : ¬Good B s337 := packet B s337 (inflate [70,3,62,28,22,67,51,26,66,51,67,51,28,67,37,0,18,0,5,0,3,66,52,51,28,62,26,22,10,30]) (by decide +kernel)
def s338 := no s336 (single 46)
def s339 := yes B s338 17
theorem p339 : ¬Good B s339 := packet B s339 (inflate [67,10,55,69,10,5,55,39,66,28,67,44,66,44,39,0,37,28,22,0,3,67,39,37,67,39,37,22,5,68,52,51,22,66,26,66,26,22,0,3,66,37,66,37,22,5,67,22,5,55,39,10,62,30]) (by decide +kernel)
def s340 := no s338 (single 17)
theorem p340 : ¬Good B s340 := packet B s340 (inflate [67,52,51,67,52,51,66,62,68,5,62,52,51,30,22,67,55,0,50,37,67,51,68,10,52,51,62,22,67,28,0,50,37,0,10,66,28,67,5,50,66,44,0,50,0,37,28,66,50,0,28,10,62,22,39,30,26]) (by decide +kernel)
theorem p338 : ¬Good B s338 := divide B s338 17 (by decide) p339 p340
theorem p336 : ¬Good B s336 := divide B s336 46 (by decide) p337 p338
theorem p334 : ¬Good B s334 := divide B s334 14 (by decide) p335 p336
theorem p332 : ¬Good B s332 := divide B s332 12 (by decide) p333 p334
theorem p330 : ¬Good B s330 := divide B s330 6 (by decide) p331 p332
theorem p328 : ¬Good B s328 := divide B s328 41 (by decide) p329 p330
theorem p326 : ¬Good B s326 := divide B s326 13 (by decide) p327 p328
theorem p324 : ¬Good B s324 := divide B s324 18 (by decide) p325 p326
def s341 := no s323 (single 52)
def s342 := yes B s341 18
theorem p342 : ¬Good B s342 := packet B s342 (inflate [77,50,47,42,26,12,37,22,14,13,54,30,62,72,55,47,37,13,5,39,15,71,30,0,15,50,37,22,55,39,70,14,55,37,30,22,68,5,55,47,69,54,0,39,26,22,14,68,54,22,14,67,14,47,0,54,39,37,30,15,13,62,7]) (by decide +kernel)
def s343 := no s341 (single 18)
def s344 := yes B s343 13
def s345 := yes B s344 54
theorem p345 : ¬Good B s345 := packet B s345 (inflate [71,22,7,0,37,28,26,18,42]) (by decide +kernel)
def s346 := no s344 (single 54)
def s347 := yes B s346 6
theorem p347 : ¬Good B s347 := packet B s347 (inflate [70,42,26,54,69,50,44,42,67,30,26,67,44,0,26,62,42,28,54,37,22,18]) (by decide +kernel)
def s348 := no s346 (single 6)
def s349 := yes B s348 36
theorem p349 : ¬Good B s349 := packet B s349 (inflate [69,44,39,15,42,67,26,42,70,50,47,15,44,71,3,62,47,39,30,44,68,62,44,30,69,47,44,39,30,15,50,26,42,22,18]) (by decide +kernel)
def s350 := no s348 (single 36)
def s351 := yes B s350 38
theorem p351 : ¬Good B s351 := packet B s351 (inflate [69,62,54,50,18]) (by decide +kernel)
def s352 := no s350 (single 38)
def s353 := yes B s352 41
theorem p353 : ¬Good B s353 := packet B s353 (inflate [70,13,12,5,54,47,67,15,47,69,26,12,30,54,69,30,28,66,28,15,26,54,47,22,18]) (by decide +kernel)
def s354 := no s352 (single 41)
def s355 := yes B s354 17
def s356 := yes B s355 53
theorem p356 : ¬Good B s356 := packet B s356 (inflate [66,28,66,26,10,0,5,66,5,3,67,28,13,12]) (by decide +kernel)
def s357 := no s355 (single 53)
def s358 := yes B s357 61
theorem p358 : ¬Good B s358 := packet B s358 (inflate [69,47,13,66,13,12,5,15]) (by decide +kernel)
def s359 := no s357 (single 61)
def s360 := yes B s359 14
def s361 := yes B s360 11
def s362 := yes B s361 2
def s363 := yes B s362 4
theorem p363 : ¬Good B s363 := packet B s363 (inflate [66,47,66,47,30,66,47,0,44,66,47,0,44,30,28,66,47,66,47,30,66,44,66,47,0,44,30,28,13,66,47,66,47,30,66,44,66,44,30,28,66,30,66,30,28,26,66,47,66,47,30,66,44,66,44,30,28,66,30,66,30,28,26,13,10]) (by decide +kernel)
def s364 := no s362 (single 4)
theorem p364 : ¬Good B s364 := packet B s364 (inflate [66,30,66,30,28,66,30,66,30,28,13,66,30,66,30,28,66,28,26,66,30,66,30,28,66,28,26,13,10]) (by decide +kernel)
theorem p362 : ¬Good B s362 := divide B s362 4 (by decide) p363 p364
def s365 := no s361 (single 2)
theorem p365 : ¬Good B s365 := packet B s365 (inflate [66,30,66,30,28,66,30,66,30,28,13,66,30,66,30,28,66,28,26,66,30,66,30,28,66,28,26,13,10,66,28,66,28,13,66,28,0,26,66,28,0,26,13,10,5]) (by decide +kernel)
theorem p361 : ¬Good B s361 := divide B s361 2 (by decide) p362 p365
def s366 := no s360 (single 11)
theorem p366 : ¬Good B s366 := packet B s366 (inflate [68,30,66,30,13,66,30,0,26,66,30,0,26,13,10,0,5,0,3,44,66,30,66,30,13,66,26,66,26,13,10,0,5,0,3,0,44,28,22]) (by decide +kernel)
theorem p360 : ¬Good B s360 := divide B s360 11 (by decide) p361 p366
def s367 := no s359 (single 14)
theorem p367 : ¬Good B s367 := packet B s367 (inflate [67,28,66,28,13,66,26,66,26,13,10,0,5,0,3,50,66,28,12,66,28,67,28,22,13,66,26,67,26,22,13,10,0,3,0,50,0,12,66,22,66,22,13,66,13,12,5,47]) (by decide +kernel)
theorem p359 : ¬Good B s359 := divide B s359 14 (by decide) p360 p367
theorem p357 : ¬Good B s357 := divide B s357 61 (by decide) p358 p359
theorem p355 : ¬Good B s355 := divide B s355 53 (by decide) p356 p357
def s368 := no s354 (single 17)
def s369 := yes B s368 21
theorem p369 : ¬Good B s369 := packet B s369 (inflate [66,12,69,28,0,5,0,3,0,50,13,0,12,62,66,50,0,28,26,15,47]) (by decide +kernel)
def s370 := no s368 (single 21)
def s371 := yes B s370 46
theorem p371 : ¬Good B s371 := packet B s371 (inflate [69,30,26,0,12,28,68,51,26,0,12,28,67,52,51,66,44,0,28,12,67,44,30,66,30,28,26,62,50,54]) (by decide +kernel)
def s372 := no s370 (single 46)
theorem p372 : ¬Good B s372 := packet B s372 (inflate [66,44,67,44,28,26,67,44,15,67,50,66,28,12,44,67,5,0,50,44,15,62,67,5,62,66,5,66,5,62,66,5,66,5,62,44,28,66,28,66,28,15,66,44,66,30,28,66,44,0,28,15,62,50,26,54]) (by decide +kernel)
theorem p370 : ¬Good B s370 := divide B s370 46 (by decide) p371 p372
theorem p368 : ¬Good B s368 := divide B s368 21 (by decide) p369 p370
theorem p354 : ¬Good B s354 := divide B s354 17 (by decide) p355 p368
theorem p352 : ¬Good B s352 := divide B s352 41 (by decide) p353 p354
theorem p350 : ¬Good B s350 := divide B s350 38 (by decide) p351 p352
theorem p348 : ¬Good B s348 := divide B s348 36 (by decide) p349 p350
theorem p346 : ¬Good B s346 := divide B s346 6 (by decide) p347 p348
theorem p344 : ¬Good B s344 := divide B s344 54 (by decide) p345 p346
def s373 := no s343 (single 13)
def s374 := yes B s373 54
def s375 := yes B s374 12
theorem p375 : ¬Good B s375 := packet B s375 (inflate [70,50,67,44,7,66,50,37,28,26,22,18,42]) (by decide +kernel)
def s376 := no s374 (single 12)
def s377 := yes B s376 29
theorem p377 : ¬Good B s377 := packet B s377 (inflate [69,50,18,15,7]) (by decide +kernel)
def s378 := no s376 (single 29)
def s379 := yes B s378 41
theorem p379 : ¬Good B s379 := packet B s379 (inflate [68,26,18,22,68,37,22,5,70,12,7,39,37,47,67,62,54,67,50,66,7,66,5,62,37,26,47,22,18,15]) (by decide +kernel)
def s380 := no s378 (single 41)
def s381 := yes B s380 61
theorem p381 : ¬Good B s381 := packet B s381 (inflate [70,44,67,44,22,0,37,28,7,47,18,15]) (by decide +kernel)
def s382 := no s380 (single 61)
def s383 := yes B s382 14
theorem p383 : ¬Good B s383 := packet B s383 (inflate [69,44,26,18,66,28,66,26,10,0,5,66,28,66,26,10,0,7,0,5,3,0,12,66,44,67,44,28,26,18,37,22]) (by decide +kernel)
def s384 := no s382 (single 14)
def s385 := yes B s384 17
def s386 := yes B s385 36
theorem p386 : ¬Good B s386 := packet B s386 (inflate [68,3,66,47,0,12,66,26,0,12,10,0,5,0,3,44,22,7]) (by decide +kernel)
def s387 := no s385 (single 36)
theorem p387 : ¬Good B s387 := packet B s387 (inflate [68,28,66,26,10,0,5,22,66,22,12,54,68,47,0,44,28,22,68,28,26,22,10,67,28,22,67,26,22,10,3,67,22,66,22,10,0,3,54,50,66,50,66,50,0,44,28,12,67,28,66,26,10,0,3,50,66,28,12,66,28,66,28,0,26,10,0,3,66,28,12,66,47,0,12,54,22,5,7]) (by decide +kernel)
theorem p385 : ¬Good B s385 := divide B s385 36 (by decide) p386 p387
def s388 := no s384 (single 17)
theorem p388 : ¬Good B s388 := packet B s388 (inflate [67,47,7,67,12,7,66,28,66,28,67,39,0,28,26,50,7,47,37,68,47,44,26,67,47,44,66,50,66,5,0,3,0,50,44,67,3,44,67,54,0,51,44,50,47,26,7,67,26,66,26,7,54,66,44,67,54,28,26,67,44,5,67,44,0,5,28,66,54,0,28,50,26,7,47,37,22]) (by decide +kernel)
theorem p384 : ¬Good B s384 := divide B s384 17 (by decide) p385 p388
theorem p382 : ¬Good B s382 := divide B s382 14 (by decide) p383 p384
theorem p380 : ¬Good B s380 := divide B s380 61 (by decide) p381 p382
theorem p378 : ¬Good B s378 := divide B s378 41 (by decide) p379 p380
theorem p376 : ¬Good B s376 := divide B s376 29 (by decide) p377 p378
theorem p374 : ¬Good B s374 := divide B s374 12 (by decide) p375 p376
def s389 := no s373 (single 54)
def s390 := yes B s389 6
def s391 := yes B s390 61
theorem p391 : ¬Good B s391 := packet B s391 (inflate [69,44,42,18,51]) (by decide +kernel)
def s392 := no s390 (single 61)
theorem p392 : ¬Good B s392 := packet B s392 (inflate [69,28,67,28,0,10,47,51,37,13,42,71,52,47,44,18,51,42,71,51,47,37,13,18,54,68,26,18,28,68,44,28,18,51,68,44,0,28,37,18,68,28,0,15,66,26,0,15,10,0,5,47,0,12,66,10,51,37,66,51,67,28,26,67,44,0,26,47,51,37,18,13,54,42,30,22]) (by decide +kernel)
theorem p390 : ¬Good B s390 := divide B s390 61 (by decide) p391 p392
def s393 := no s389 (single 6)
def s394 := yes B s393 12
def s395 := yes B s394 41
theorem p395 : ¬Good B s395 := packet B s395 (inflate [73,47,37,30,26,39,18,54,22]) (by decide +kernel)
def s396 := no s394 (single 41)
def s397 := yes B s396 21
theorem p397 : ¬Good B s397 := packet B s397 (inflate [66,44,66,12,67,15,12,47,37]) (by decide +kernel)
def s398 := no s396 (single 21)
def s399 := yes B s398 53
theorem p399 : ¬Good B s399 := packet B s399 (inflate [68,39,26,18]) (by decide +kernel)
def s400 := no s398 (single 53)
def s401 := yes B s400 17
theorem p401 : ¬Good B s401 := packet B s401 (inflate [66,44,66,12,68,28,66,28,0,26,10,0,5,0,3,51,66,28,66,26,10,0,5,0,3,0,51,30,66,47,0,30,15,66,28,0,15,66,51,44,12,39,62,37]) (by decide +kernel)
def s402 := no s400 (single 17)
theorem p402 : ¬Good B s402 := packet B s402 (inflate [67,51,44,67,50,66,51,67,62,51,50,44,30,26,66,44,67,50,44,62,67,51,44,67,15,66,47,44,28,26,68,47,66,47,12,51,44,67,50,30,66,28,66,44,0,28,50,47,26,62,39,37]) (by decide +kernel)
theorem p400 : ¬Good B s400 := divide B s400 17 (by decide) p401 p402
theorem p398 : ¬Good B s398 := divide B s398 53 (by decide) p399 p400
theorem p396 : ¬Good B s396 := divide B s396 21 (by decide) p397 p398
theorem p394 : ¬Good B s394 := divide B s394 41 (by decide) p395 p396
def s403 := no s393 (single 12)
def s404 := yes B s403 21
theorem p404 : ¬Good B s404 := packet B s404 (inflate [71,51,18,37,39,15,47,67,51,10,66,10,67,50,0,10,51,66,62,68,50,66,18,0,3,0,12,0,10,0,5,0,50,28,26,62,67,28,66,18,50,66,50,0,12,0,26,10,62,51,39,37,15,47,42]) (by decide +kernel)
def s405 := no s403 (single 21)
def s406 := yes B s405 36
theorem p406 : ¬Good B s406 := packet B s406 (inflate [70,50,47,18,15,30,67,18,15,69,44,18,26,62,67,10,62,51,66,51,66,47,66,47,44,67,39,26,66,44,51,10,62,66,26,68,10,54,67,44,39,47,26,62,68,50,47,44,67,47,44,66,10,66,44,0,10,0,50,47,26,62,51,18,15,30,42]) (by decide +kernel)
def s407 := no s405 (single 36)
def s408 := yes B s407 41
theorem p408 : ¬Good B s408 := packet B s408 (inflate [69,5,62,54,30,67,62,30,67,39,30,15,47]) (by decide +kernel)
def s409 := no s407 (single 41)
def s410 := yes B s409 46
theorem p410 : ¬Good B s410 := packet B s410 (inflate [66,10,66,10,66,28,66,28,0,10,51,68,50,28,66,28,5,26,66,5,66,5,50,66,5,0,26,10,51,62,54,30]) (by decide +kernel)
def s411 := no s409 (single 46)
def s412 := yes B s411 61
theorem p412 : ¬Good B s412 := packet B s412 (inflate [66,28,67,28,18,51,68,44,18,51,67,51,5,67,26,5,66,5,51,18,39,15]) (by decide +kernel)
def s413 := no s411 (single 61)
theorem p413 : ¬Good B s413 := packet B s413 (inflate [66,28,66,28,66,18,0,10,44,51,66,28,0,3,0,51,0,12,0,5,66,39,0,51,10,67,44,51,66,28,0,51,26,18,30,66,18,0,5,66,10,0,5,66,44,0,50,18,51,66,28,0,54,66,28,66,18,0,10,44,66,18,54,51,66,10,66,51,0,26,18,66,18,54,39,30,15]) (by decide +kernel)
theorem p411 : ¬Good B s411 := divide B s411 61 (by decide) p412 p413
theorem p409 : ¬Good B s409 := divide B s409 46 (by decide) p410 p411
theorem p407 : ¬Good B s407 := divide B s407 41 (by decide) p408 p409
theorem p405 : ¬Good B s405 := divide B s405 36 (by decide) p406 p407
theorem p403 : ¬Good B s403 := divide B s403 21 (by decide) p404 p405
theorem p393 : ¬Good B s393 := divide B s393 12 (by decide) p394 p403
theorem p389 : ¬Good B s389 := divide B s389 6 (by decide) p390 p393
theorem p373 : ¬Good B s373 := divide B s373 54 (by decide) p374 p389
theorem p343 : ¬Good B s343 := divide B s343 13 (by decide) p344 p373
theorem p341 : ¬Good B s341 := divide B s341 18 (by decide) p342 p343
theorem p323 : ¬Good B s323 := divide B s323 52 (by decide) p324 p341
def s414 := no s322 (single 59)
def s415 := yes B s414 6
def s416 := yes B s415 18
theorem p416 : ¬Good B s416 := packet B s416 (inflate [73,55,44,42,50,68,44,42,50,68,47,44,42,68,44,68,52,47,44,37,50,42,22,14,13,68,26,50,70,52,50,37,26,14,13,22,71,12,42,37,26,22,14,67,13,66,26,68,42,26,14,13,50,22,68,26,22,50,68,26,22,14,13,12,52,44,28,54,53,30,62]) (by decide +kernel)
def s417 := no s415 (single 18)
def s418 := yes B s417 61
theorem p418 : ¬Good B s418 := packet B s418 (inflate [72,53,37,26,70,50,26,55,37,14,13,67,42,26,69,37,26,42,14,13,66,26,68,55,42,14,13,66,42,67,37,14,13,12,53,44,18,52,51,28]) (by decide +kernel)
def s419 := no s417 (single 61)
def s420 := yes B s419 27
theorem p420 : ¬Good B s420 := packet B s420 (inflate [69,44,13,42,14,68,44,42,14,71,52,22,55,50,44,42,68,51,30,22,71,50,37,47,13,22,30,71,50,47,22,44,30,13,66,44,67,52,44,66,44,67,50,44,30,22,13,55,51,42,14,54,53]) (by decide +kernel)
def s421 := no s419 (single 27)
def s422 := yes B s421 51
theorem p422 : ¬Good B s422 := packet B s422 (inflate [66,42,69,44,26,14,42,69,26,14,54,22,66,37,66,26,67,26,12,44,66,44,68,47,54,44,37,67,10,44,66,54,68,12,47,54,44,37,26,22,14,42,53,30]) (by decide +kernel)
def s423 := no s421 (single 51)
def s424 := yes B s423 52
theorem p424 : ¬Good B s424 := packet B s424 (inflate [70,37,0,22,44,42,26,18,69,51,30,26,18,66,44,71,37,0,22,18,15,47,51,44,13,70,37,47,18,13,51,68,22,18,44,67,51,44,66,51,68,10,0,22,47,51,44,18,13,30,26,42,14]) (by decide +kernel)
def s425 := no s423 (single 52)
def s426 := yes B s425 29
theorem p426 : ¬Good B s426 := packet B s426 (inflate [68,12,37,67,13,50,66,55,67,47,18,0,12,69,54,47,18,0,12,50,55,37,44,42,51]) (by decide +kernel)
def s427 := no s425 (single 29)
theorem p427 : ¬Good B s427 := packet B s427 (inflate [69,12,37,54,22,68,13,22,54,66,12,66,12,67,47,0,12,37,67,13,0,18,0,12,37,26,22,54,44,42,69,26,18,12,44,66,13,66,26,67,12,13,44,42,14,68,42,37,44,67,37,44,0,50,18,66,13,0,18,67,37,13,67,37,13,44,66,13,66,13,44,66,44,0,26,22,18,42,14,54,51]) (by decide +kernel)
theorem p425 : ¬Good B s425 := divide B s425 29 (by decide) p426 p427
theorem p423 : ¬Good B s423 := divide B s423 52 (by decide) p424 p425
theorem p421 : ¬Good B s421 := divide B s421 51 (by decide) p422 p423
theorem p419 : ¬Good B s419 := divide B s419 27 (by decide) p420 p421
theorem p417 : ¬Good B s417 := divide B s417 61 (by decide) p418 p419
theorem p415 : ¬Good B s415 := divide B s415 18 (by decide) p416 p417
def s428 := no s414 (single 6)
def s429 := yes B s428 18
def s430 := yes B s429 61
theorem p430 : ¬Good B s430 := packet B s430 (inflate [72,37,28,26,12,68,50,44,42,67,14,47,67,44,22,66,55,69,44,22,14,55,50,47,42,67,14,68,14,55,50,26,47,68,26,55,53,67,26,50,68,26,50,47,0,12,53,52,44,28,37,13,39,15,5]) (by decide +kernel)
def s431 := no s429 (single 61)
def s432 := yes B s431 4
def s433 := yes B s432 29
theorem p433 : ¬Good B s433 := packet B s433 (inflate [74,55,54,52,47,44,39,53,50,42]) (by decide +kernel)
def s434 := no s432 (single 29)
def s435 := yes B s434 53
theorem p435 : ¬Good B s435 := packet B s435 (inflate [73,10,47,44,28,15,12,42,26]) (by decide +kernel)
def s436 := no s434 (single 53)
def s437 := yes B s436 25
theorem p437 : ¬Good B s437 := packet B s437 (inflate [71,13,52,47,12,55,68,37,15,55,67,52,50,66,12,68,12,55,52,50,47,44,42,53]) (by decide +kernel)
def s438 := no s436 (single 25)
def s439 := yes B s438 41
theorem p439 : ¬Good B s439 := packet B s439 (inflate [70,28,15,12,47,67,55,47,67,12,67,55,52,50,47,28,22,53]) (by decide +kernel)
def s440 := no s438 (single 41)
def s441 := yes B s440 49
theorem p441 : ¬Good B s441 := packet B s441 (inflate [70,39,14,13,55,47,70,44,39,28,55,53,67,55,47,68,53,47,44,28,14,12]) (by decide +kernel)
def s442 := no s440 (single 49)
def s443 := yes B s442 52
theorem p443 : ¬Good B s443 := packet B s443 (inflate [68,28,15,52,66,28,68,47,44,28,15,14]) (by decide +kernel)
def s444 := no s442 (single 52)
theorem p444 : ¬Good B s444 := packet B s444 (inflate [68,14,10,66,13,66,44,66,44,0,13,10,55,52,22,69,44,15,14,13,67,52,44,68,22,14,13,67,44,0,14,13,39,15,55,47,68,15,14,13,67,52,22,67,39,22,15,55,67,12,10,67,55,22,0,12,52,67,10,0,15,14,66,13,0,12,66,15,0,12,55,52,47,44,28]) (by decide +kernel)
theorem p442 : ¬Good B s442 := divide B s442 52 (by decide) p443 p444
theorem p440 : ¬Good B s440 := divide B s440 49 (by decide) p441 p442
theorem p438 : ¬Good B s438 := divide B s438 41 (by decide) p439 p440
theorem p436 : ¬Good B s436 := divide B s436 25 (by decide) p437 p438
theorem p434 : ¬Good B s434 := divide B s434 53 (by decide) p435 p436
theorem p432 : ¬Good B s432 := divide B s432 29 (by decide) p433 p434
def s445 := no s431 (single 4)
def s446 := yes B s445 52
theorem p446 : ¬Good B s446 := packet B s446 (inflate [73,14,10,52,44,30,28,42,26,71,47,39,67,50,39,30,44,28,42,26,69,52,44,42,14,69,39,30,28,14,70,44,39,28,52,50,69,47,52,50,39,66,28,67,47,39,66,47,67,44,39,28,52,50,30,14,42,26,13,15]) (by decide +kernel)
def s447 := no s445 (single 52)
def s448 := yes B s447 12
def s449 := yes B s448 53
theorem p449 : ¬Good B s449 := packet B s449 (inflate [70,15,10,39,42,26]) (by decide +kernel)
def s450 := no s448 (single 53)
theorem p450 : ¬Good B s450 := packet B s450 (inflate [70,39,37,22,12,55,70,52,50,67,12,50,37,22,55,44,42,70,55,39,30,28,22,69,15,22,44,68,30,44,68,52,0,37,30,66,15,47,44,39,22,55,50,70,12,22,50,44,30,69,30,22,55,50,67,12,55,66,30,66,15,0,37,66,30,22,55,50,44,39,28,42,26]) (by decide +kernel)
theorem p448 : ¬Good B s448 := divide B s448 53 (by decide) p449 p450
def s451 := no s447 (single 12)
def s452 := yes B s451 36
theorem p452 : ¬Good B s452 := packet B s452 (inflate [69,39,15,50,42,67,52,66,14,67,54,52,50,22,15,68,12,55,44,69,10,26,22,44,14,70,52,22,54,44,26,67,52,44,67,22,14,67,22,14,66,54,66,47,0,22,14,52,44,26,15,50,42,30]) (by decide +kernel)
def s453 := no s451 (single 36)
theorem p453 : ¬Good B s453 := packet B s453 (inflate [68,52,44,69,44,55,30,42,66,44,68,55,22,67,12,22,44,42,30,28,26,54,68,52,47,67,50,47,69,55,47,52,50,44,42,39,67,52,22,67,22,54,68,54,52,50,44,42,66,44,67,14,42,67,44,42,28,26,68,50,42,26,54,39,30,15]) (by decide +kernel)
theorem p451 : ¬Good B s451 := divide B s451 36 (by decide) p452 p453
theorem p447 : ¬Good B s447 := divide B s447 12 (by decide) p448 p451
theorem p445 : ¬Good B s445 := divide B s445 52 (by decide) p446 p447
theorem p431 : ¬Good B s431 := divide B s431 4 (by decide) p432 p445
theorem p429 : ¬Good B s429 := divide B s429 61 (by decide) p430 p431
def s454 := no s428 (single 18)
def s455 := yes B s454 27
def s456 := yes B s455 41
theorem p456 : ¬Good B s456 := packet B s456 (inflate [73,50,39,30,5,47,13,15,14,71,51,50,39,62,22,55,71,62,50,47,22,54,55,68,30,62,55,68,51,39,5,68,47,22,5,67,39,47,67,51,30,0,47,22,55,54,15,14,13,53]) (by decide +kernel)
def s457 := no s455 (single 41)
def s458 := yes B s457 52
def s459 := yes B s458 12
theorem p459 : ¬Good B s459 := packet B s459 (inflate [73,50,43,39,22,15,62,47,44]) (by decide +kernel)
def s460 := no s458 (single 12)
theorem p460 : ¬Good B s460 := packet B s460 (inflate [72,52,43,39,50,47,15,44,70,26,52,10,62,44,67,62,22,66,62,66,44,5,52,68,62,52,67,10,62,68,62,52,51,50,39,30,67,22,5,67,55,66,5,30,22,62,70,5,39,30,22,62,67,18,66,30,0,18,10,67,51,39,0,22,5,62,52,50,44,47,15,14]) (by decide +kernel)
theorem p458 : ¬Good B s458 := divide B s458 12 (by decide) p459 p460
def s461 := no s457 (single 52)
def s462 := yes B s461 61
theorem p462 : ¬Good B s462 := packet B s462 (inflate [68,51,44,55,70,18,51,39,44,55,68,44,14,5,69,44,39,18,67,44,18,14,51,70,50,47,22,44,39,68,22,47,39,68,47,44,39,51,14,5,55,13,15]) (by decide +kernel)
def s463 := no s461 (single 61)
def s464 := yes B s463 12
def s465 := yes B s464 54
theorem p465 : ¬Good B s465 := packet B s465 (inflate [71,30,0,15,0,12,0,5,0,3,43,14,68,30,14,67,15,14,47,43,18,22,50,44]) (by decide +kernel)
def s466 := no s464 (single 54)
def s467 := yes B s466 21
theorem p467 : ¬Good B s467 := packet B s467 (inflate [68,47,39,44]) (by decide +kernel)
def s468 := no s466 (single 21)
def s469 := yes B s468 43
theorem p469 : ¬Good B s469 := packet B s469 (inflate [70,37,30,66,18,15,51,39,50]) (by decide +kernel)
def s470 := no s468 (single 43)
def s471 := yes B s470 49
theorem p471 : ¬Good B s471 := packet B s471 (inflate [67,14,66,30,0,18,0,15,0,12,66,30,0,26,0,18,0,15,0,12,10,0,3,0,5,66,51,14,47,39]) (by decide +kernel)
def s472 := no s470 (single 49)
theorem p472 : ¬Good B s472 := packet B s472 (inflate [66,14,0,12,0,5,0,3,66,5,0,3,0,47,18,66,18,66,12,66,30,18,14,51,67,10,0,3,26,67,3,0,37,26,5,66,18,66,18,5,66,5,66,5,0,52,30,14,51,67,18,0,37,30,66,37,66,26,18,15,66,37,66,10,0,37,14,66,15,0,14,18,51,47,39]) (by decide +kernel)
theorem p470 : ¬Good B s470 := divide B s470 49 (by decide) p471 p472
theorem p468 : ¬Good B s468 := divide B s468 43 (by decide) p469 p470
theorem p466 : ¬Good B s466 := divide B s466 21 (by decide) p467 p468
theorem p464 : ¬Good B s464 := divide B s464 54 (by decide) p465 p466
def s473 := no s463 (single 12)
def s474 := yes B s473 13
theorem p474 : ¬Good B s474 := packet B s474 (inflate [71,43,22,18,15,50,44,69,54,47,37,69,30,0,18,0,15,0,12,66,30,0,26,0,18,0,15,0,12,10,0,3,54,66,37,5,22,47,44,39,68,5,39,44,67,51,37,67,37,22,15,67,47,39,66,18,66,18,52,66,5,66,51,66,51,5,52,66,37,0,52,66,37,0,52,15,47,39,22,44,54,50,55]) (by decide +kernel)
def s475 := no s473 (single 13)
def s476 := yes B s475 54
theorem p476 : ¬Good B s476 := packet B s476 (inflate [67,47,66,5,66,18,0,5,50,30,44,68,5,67,47,5,44,30,22,67,26,18,66,47,66,47,22,5,68,54,30,68,22,54,30,18,47,68,30,26,67,18,51,52,47,66,47,67,54,0,52,47,30,22,5,44,50,15]) (by decide +kernel)
def s477 := no s475 (single 54)
def s478 := yes B s477 14
theorem p478 : ¬Good B s478 := packet B s478 (inflate [66,52,67,37,51,30,68,10,26,66,26,0,5,37,30,67,50,52,66,10,0,50,30,51,44]) (by decide +kernel)
def s479 := no s477 (single 14)
theorem p479 : ¬Good B s479 := packet B s479 (inflate [68,5,51,39,67,39,26,66,18,0,10,51,67,22,39,66,39,51,5,44,66,51,67,10,39,66,44,66,37,66,44,0,39,52,51,50,47,67,5,30,66,5,66,5,66,5,52,51,50,67,10,44,66,30,5,67,44,30,66,44,51,66,44,0,30,5,50,47,22,54]) (by decide +kernel)
theorem p477 : ¬Good B s477 := divide B s477 14 (by decide) p478 p479
theorem p475 : ¬Good B s475 := divide B s475 54 (by decide) p476 p477
theorem p473 : ¬Good B s473 := divide B s473 13 (by decide) p474 p475
theorem p463 : ¬Good B s463 := divide B s463 12 (by decide) p464 p473
theorem p461 : ¬Good B s461 := divide B s461 61 (by decide) p462 p463
theorem p457 : ¬Good B s457 := divide B s457 52 (by decide) p458 p461
theorem p455 : ¬Good B s455 := divide B s455 41 (by decide) p456 p457
def s480 := no s454 (single 27)
def s481 := yes B s480 51
def s482 := yes B s481 41
theorem p482 : ¬Good B s482 := packet B s482 (inflate [68,15,5,70,26,15,14,62,22,67,54,62,70,62,0,5,55,26,15,47,69,14,5,62,54,68,26,15,5,66,26,0,5,62,47,22,39,37,30,53]) (by decide +kernel)
def s483 := no s481 (single 41)
def s484 := yes B s483 52
def s485 := yes B s484 25
theorem p485 : ¬Good B s485 := packet B s485 (inflate [72,5,62,44,22,47,15,14]) (by decide +kernel)
def s486 := no s484 (single 25)
def s487 := yes B s486 13
theorem p487 : ¬Good B s487 := packet B s487 (inflate [67,5,68,5,62,44,66,44,18,47,39]) (by decide +kernel)
def s488 := no s486 (single 13)
def s489 := yes B s488 29
theorem p489 : ¬Good B s489 := packet B s489 [0,0,0,5,15] (by decide +kernel)
def s490 := no s488 (single 29)
def s491 := yes B s490 46
theorem p491 : ¬Good B s491 := packet B s491 (inflate [69,37,15,22,5,67,37,10,67,13,0,3,66,12,0,3,44,10,67,44,66,44,37,15,67,15,13,66,3,66,39,37,67,37,15,13,44,10,5,22,62]) (by decide +kernel)
def s492 := no s490 (single 46)
theorem p492 : ¬Good B s492 := packet B s492 (inflate [68,18,66,37,0,18,5,15,39,69,5,0,18,10,22,44,67,13,44,66,10,66,44,0,18,0,5,66,44,0,13,10,37,66,18,0,13,66,3,66,3,0,55,0,13,10,66,10,18,66,10,0,18,0,13,5,44,22,39,15,62]) (by decide +kernel)
theorem p490 : ¬Good B s490 := divide B s490 46 (by decide) p491 p492
theorem p488 : ¬Good B s488 := divide B s488 29 (by decide) p489 p490
theorem p486 : ¬Good B s486 := divide B s486 13 (by decide) p487 p488
theorem p484 : ¬Good B s484 := divide B s484 25 (by decide) p485 p486
def s493 := no s483 (single 52)
def s494 := yes B s493 61
theorem p494 : ¬Good B s494 := packet B s494 (inflate [67,12,44,69,14,55,15,44,68,44,26,18,67,44,68,22,14,44,66,47,66,47,44,26,15,55,5,37,39]) (by decide +kernel)
def s495 := no s493 (single 61)
def s496 := yes B s495 36
theorem p496 : ¬Good B s496 := packet B s496 (inflate [67,47,70,43,39,15,55,68,15,55,47,18,44,26,22,66,44,68,51,67,51,55,47,15,44,68,18,13,0,55,15,67,18,66,12,55,10,66,54,66,5,66,12,55,10,66,12,0,13,66,43,0,13,18,66,3,0,54,0,51,0,5,0,18,0,10,55,47,15,44,26,22,14]) (by decide +kernel)
def s497 := no s495 (single 36)
def s498 := yes B s497 29
theorem p498 : ¬Good B s498 := packet B s498 (inflate [69,26,5,15,66,15,66,51,0,15,12,66,12,66,12,0,26,15,5,44,55]) (by decide +kernel)
def s499 := no s497 (single 29)
def s500 := yes B s499 38
theorem p500 : ¬Good B s500 := packet B s500 (inflate [67,54,50,0,12,0,18,67,26,13,67,26,13,54,66,12,67,12,5,54,67,10,12,66,13,0,12,54,26,44,14]) (by decide +kernel)
def s501 := no s499 (single 38)
def s502 := yes B s501 13
theorem p502 : ¬Good B s502 := packet B s502 (inflate [69,22,47,44,55,68,50,66,44,5,22,66,44,66,5,0,50,66,5,44,15,66,54,66,5,44,22,47,55,26]) (by decide +kernel)
def s503 := no s501 (single 13)
theorem p503 : ¬Good B s503 := packet B s503 (inflate [67,55,15,66,10,66,44,66,13,66,13,0,12,44,15,66,44,66,44,15,55,47,26,67,5,54,66,44,66,44,0,5,55,47,66,54,66,12,10,66,54,66,54,44,5,66,13,66,13,0,12,0,18,0,5,44,66,44,0,5,55,47,26,22]) (by decide +kernel)
theorem p501 : ¬Good B s501 := divide B s501 13 (by decide) p502 p503
theorem p499 : ¬Good B s499 := divide B s499 38 (by decide) p500 p501
theorem p497 : ¬Good B s497 := divide B s497 29 (by decide) p498 p499
theorem p495 : ¬Good B s495 := divide B s495 36 (by decide) p496 p497
theorem p493 : ¬Good B s493 := divide B s493 61 (by decide) p494 p495
theorem p483 : ¬Good B s483 := divide B s483 52 (by decide) p484 p493
theorem p481 : ¬Good B s481 := divide B s481 41 (by decide) p482 p483
def s504 := no s480 (single 51)
def s505 := yes B s504 52
def s506 := yes B s505 41
theorem p506 : ¬Good B s506 := packet B s506 (inflate [70,22,39,30,18,26,66,26,66,26,69,51,30,5,67,51,30,0,47,18,26,15,14,13]) (by decide +kernel)
def s507 := no s505 (single 41)
def s508 := yes B s507 12
def s509 := yes B s508 25
theorem p509 : ¬Good B s509 := packet B s509 (inflate [69,50,47,69,51,50,14,67,50,15,66,51,66,51,66,51,50,15,14,47,43,22,62,44]) (by decide +kernel)
def s510 := no s508 (single 25)
def s511 := yes B s510 43
theorem p511 : ¬Good B s511 := packet B s511 (inflate [70,37,15,67,30,15,14,62,55,39,68,62,68,14,62,55,37,66,15,67,22,15,62,50,30,39,18]) (by decide +kernel)
def s512 := no s510 (single 43)
def s513 := yes B s512 61
theorem p513 : ¬Good B s513 := packet B s513 (inflate [68,5,55,39,68,50,51,22,67,50,67,50,0,37,22,5,51,66,22,67,55,0,50,0,37,22,15,47,39,18]) (by decide +kernel)
def s514 := no s512 (single 61)
def s515 := yes B s514 17
def s516 := yes B s515 13
def s517 := yes B s516 38
theorem p517 : ¬Good B s517 := packet B s517 (inflate [67,30,0,15,66,30,0,15,12,67,37,0,30,0,22,0,15,12,5,66,12,66,12,5,3,50]) (by decide +kernel)
def s518 := no s516 (single 38)
theorem p518 : ¬Good B s518 := packet B s518 (inflate [67,12,0,3,50,66,37,5,66,47,0,37,66,47,0,37,30,66,30,12,66,30,0,12,10,66,30,0,12,0,10,3,67,10,0,3,50,66,3,66,3,50,47,15,66,30,0,12,66,12,10,66,10,3,66,10,0,3,37,66,50,67,10,0,3,50,66,50,47,43,67,50,0,47,43,37,15,5,55]) (by decide +kernel)
theorem p516 : ¬Good B s516 := divide B s516 38 (by decide) p517 p518
def s519 := no s515 (single 13)
theorem p519 : ¬Good B s519 := packet B s519 (inflate [67,12,5,0,3,67,12,0,3,50,66,37,5,66,51,67,50,47,15,66,37,66,43,66,43,37,15,5,55,39,67,50,22,67,51,66,51,50,22,12,68,54,50,12,68,43,0,37,22,12,5,67,50,66,50,47,15,66,15,0,12,10,67,37,0,22,15,0,10,5,55,39,30]) (by decide +kernel)
theorem p515 : ¬Good B s515 := divide B s515 13 (by decide) p516 p519
def s520 := no s514 (single 17)
def s521 := yes B s520 21
theorem p521 : ¬Good B s521 := packet B s521 (inflate [67,14,12,68,12,10,67,12,10,51,50,66,37,67,51,66,10,0,51,37,15,50,47,39]) (by decide +kernel)
def s522 := no s520 (single 21)
theorem p522 : ¬Good B s522 := packet B s522 (inflate [66,5,0,3,0,47,67,55,66,55,0,37,5,50,66,37,66,37,66,37,15,50,47,39,67,12,14,66,51,0,47,66,51,14,50,67,5,14,66,51,66,51,0,37,5,66,54,0,51,14,50,67,43,0,37,14,66,15,0,14,50,47,39,30]) (by decide +kernel)
theorem p520 : ¬Good B s520 := divide B s520 21 (by decide) p521 p522
theorem p514 : ¬Good B s514 := divide B s514 17 (by decide) p515 p520
theorem p512 : ¬Good B s512 := divide B s512 61 (by decide) p513 p514
theorem p510 : ¬Good B s510 := divide B s510 43 (by decide) p511 p512
theorem p508 : ¬Good B s508 := divide B s508 25 (by decide) p509 p510
def s523 := no s507 (single 12)
def s524 := yes B s523 13
def s525 := yes B s524 25
theorem p525 : ¬Good B s525 := packet B s525 (inflate [71,62,50,47,43,15,44]) (by decide +kernel)
def s526 := no s524 (single 25)
def s527 := yes B s526 17
theorem p527 : ¬Good B s527 := packet B s527 (inflate [67,5,67,30,0,12,66,30,0,12,10,0,3,66,50,66,50,66,50,47,39,15,55,68,12,10,0,3,55,66,39,37,66,50,67,37,55,67,43,0,37,55,50,39,15,5,62,44]) (by decide +kernel)
def s528 := no s526 (single 17)
theorem p528 : ¬Good B s528 := packet B s528 (inflate [66,37,66,30,66,37,15,50,67,5,66,37,66,43,0,37,22,47,39,66,22,66,15,66,30,22,62,66,5,67,51,0,22,30,66,15,66,30,22,5,62,67,22,62,67,55,0,22,0,5,62,15,47,39,50,44]) (by decide +kernel)
theorem p526 : ¬Good B s526 := divide B s526 17 (by decide) p527 p528
theorem p524 : ¬Good B s524 := divide B s524 25 (by decide) p525 p526
def s529 := no s523 (single 13)
def s530 := yes B s529 25
theorem p530 : ¬Good B s530 := packet B s530 (inflate [69,47,0,5,62,51,44,67,55,47,68,37,30,47,5,66,51,66,51,66,22,68,30,22,55,67,30,0,18,55,50,51,62,47,66,51,67,22,62,68,30,62,22,67,55,0,37,0,22,62,50,51,47,5,44,15]) (by decide +kernel)
def s531 := no s529 (single 25)
def s532 := yes B s531 14
theorem p532 : ¬Good B s532 := packet B s532 (inflate [68,44,66,44,37,18,51,67,51,30,68,10,55,67,47,18,66,18,5,37,51,66,5,67,12,5,66,5,51,10,67,10,0,51,22,18,30,44,62]) (by decide +kernel)
def s533 := no s531 (single 14)
def s534 := yes B s533 46
theorem p534 : ¬Good B s534 := packet B s534 (inflate [67,50,44,67,50,44,5,67,55,51,66,44,66,44,51,5,67,44,22,66,44,0,18,50,66,51,66,50,44,10,66,51,67,37,22,66,22,10,66,22,0,51,50,44,5,62,30]) (by decide +kernel)
def s535 := no s533 (single 46)
theorem p535 : ¬Good B s535 := packet B s535 (inflate [67,44,37,67,18,55,66,22,0,37,5,66,37,66,51,66,22,18,66,55,10,66,22,5,44,62,30,66,18,67,55,44,67,51,0,10,44,30,67,51,44,66,44,30,18,62,68,51,0,30,44,62,67,39,0,30,62,18,5,50]) (by decide +kernel)
theorem p533 : ¬Good B s533 := divide B s533 46 (by decide) p534 p535
theorem p531 : ¬Good B s531 := divide B s531 14 (by decide) p532 p533
theorem p529 : ¬Good B s529 := divide B s529 25 (by decide) p530 p531
theorem p523 : ¬Good B s523 := divide B s523 13 (by decide) p524 p529
theorem p507 : ¬Good B s507 := divide B s507 12 (by decide) p508 p523
theorem p505 : ¬Good B s505 := divide B s505 41 (by decide) p506 p507
def s536 := no s504 (single 52)
def s537 := yes B s536 61
def s538 := yes B s537 4
theorem p538 : ¬Good B s538 := packet B s538 (inflate [70,44,39,26,18,42,67,55,42,69,55,50,47,26,67,50,66,47,44,26,66,13,66,13,0,12,44,66,37,66,15,50,66,50,0,12,66,50,47,44,26,55,42,18,51]) (by decide +kernel)
def s539 := no s537 (single 4)
theorem p539 : ¬Good B s539 := packet B s539 (inflate [70,55,51,39,26,18,68,44,26,18,67,51,44,68,12,51,44,67,37,18,67,51,0,37,18,44,39,26,55,42,69,55,44,67,50,44,15,42,51,67,44,42,68,44,42,51,67,44,42,67,55,42,51,39,15,37,13]) (by decide +kernel)
theorem p537 : ¬Good B s537 := divide B s537 4 (by decide) p538 p539
def s540 := no s536 (single 61)
def s541 := yes B s540 12
def s542 := yes B s541 41
theorem p542 : ¬Good B s542 := packet B s542 (inflate [66,55,68,51,39,18,69,51,39,37,0,18,55,54,26]) (by decide +kernel)
def s543 := no s541 (single 41)
def s544 := yes B s543 25
theorem p544 : ¬Good B s544 := packet B s544 (inflate [68,50,22,0,12,44,67,37,54,66,51,66,51,66,47,66,47,37,66,12,66,12,50,66,12,0,50,37,51,22,54,44,55]) (by decide +kernel)
def s545 := no s543 (single 25)
def s546 := yes B s545 54
theorem p546 : ¬Good B s546 := packet B s546 (inflate [68,37,50,18,67,22,14,66,50,37,67,30,14,67,30,14,37,12,67,22,12,67,14,12,68,47,39,12,37,66,37,66,54,0,37,30,22,50,18,44]) (by decide +kernel)
def s547 := no s545 (single 54)
theorem p547 : ¬Good B s547 := packet B s547 (inflate [67,18,39,67,14,51,66,51,66,51,37,66,37,10,66,47,66,47,51,66,51,0,47,37,18,39,44,67,47,66,51,50,37,68,12,50,51,68,47,0,10,0,50,12,39,37,44,68,30,39,37,66,37,0,18,50,67,12,30,67,12,39,37,66,12,66,12,51,66,12,37,66,37,0,30,18,50,44,22,54]) (by decide +kernel)
theorem p545 : ¬Good B s545 := divide B s545 54 (by decide) p546 p547
theorem p543 : ¬Good B s543 := divide B s543 25 (by decide) p544 p545
theorem p541 : ¬Good B s541 := divide B s541 41 (by decide) p542 p543
def s548 := no s540 (single 12)
def s549 := yes B s548 36
theorem p549 : ¬Good B s549 := packet B s549 (inflate [71,30,26,22,55,44,67,55,67,26,22,68,15,47,0,10,22,55,44,30,14,68,18,15,66,10,67,47,18,0,14,15,55,44,68,15,66,54,66,18,0,14,15,26,22,44,69,54,15,55,44,67,55,44,66,44,66,44,26,22,18,68,26,0,55,15,44,67,55,44,66,44,26,22,14,51,30,50,42]) (by decide +kernel)
def s550 := no s548 (single 36)
def s551 := yes B s550 41
theorem p551 : ¬Good B s551 := packet B s551 (inflate [68,51,30,55,66,55,66,30,26,18,0,5]) (by decide +kernel)
def s552 := no s550 (single 41)
def s553 := yes B s552 4
theorem p553 : ¬Good B s553 := packet B s553 (inflate [66,44,66,47,67,14,54,66,14,66,14,54,44,51,55,67,44,30,66,30,68,12,39,47,44,66,44,66,44,30,14,55,68,30,14,44,67,14,66,14,44,30,18,66,54,66,54,44,66,30,66,30,44,14,67,44,51,66,44,0,51,30,18,55,50,26]) (by decide +kernel)
def s554 := no s552 (single 4)
theorem p554 : ¬Good B s554 := packet B s554 (inflate [66,44,68,44,39,55,66,44,67,39,44,66,39,18,55,50,26,66,44,66,44,66,44,15,55,67,44,30,66,30,55,67,30,44,66,44,0,18,15,66,54,0,15,55,50,26,14]) (by decide +kernel)
theorem p552 : ¬Good B s552 := divide B s552 4 (by decide) p553 p554
theorem p550 : ¬Good B s550 := divide B s550 41 (by decide) p551 p552
theorem p548 : ¬Good B s548 := divide B s548 36 (by decide) p549 p550
theorem p540 : ¬Good B s540 := divide B s540 12 (by decide) p541 p548
theorem p536 : ¬Good B s536 := divide B s536 61 (by decide) p537 p540
theorem p504 : ¬Good B s504 := divide B s504 52 (by decide) p505 p536
theorem p480 : ¬Good B s480 := divide B s480 51 (by decide) p481 p504
theorem p454 : ¬Good B s454 := divide B s454 27 (by decide) p455 p480
theorem p428 : ¬Good B s428 := divide B s428 18 (by decide) p429 p454
theorem p414 : ¬Good B s414 := divide B s414 6 (by decide) p415 p428
theorem p322 : ¬Good B s322 := divide B s322 59 (by decide) p323 p414
theorem p238 : ¬Good B s238 := divide B s238 20 (by decide) p239 p322
theorem p172 : ¬Good B s172 := divide B s172 19 (by decide) p173 p238
theorem p142 : ¬Good B s142 := divide B s142 44 (by decide) p143 p172
theorem p116 : ¬Good B s116 := divide B s116 57 (by decide) p117 p142
theorem p58 : ¬Good B s58 := divide B s58 45 (by decide) p59 p116
theorem p2 : ¬Good B s2 := divide B s2 22 (by decide) p3 p58
def s555 := no s1 0x2000000400000000
theorem g555_0 : stable s555 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g555_2 : stable s555 CM.m2 := CM.t2 _ (by decide +kernel)
def g555 : List {m // stable s555 m} := [⟨CM.m0,g555_0⟩,⟨CM.m2,g555_2⟩]
def s556 := yes B s555 36
def s557 := yes B s556 22
def s558 := yes B s557 29
theorem p558 : ¬Good B s558 := packet B s558 (inflate [76,43,42,69,19,18,15,14,13,47,46,20,44,58,51,50,60,52]) (by decide +kernel)
def s559 := no s557 (single 29)
def s560 := yes B s559 51
theorem p560 : ¬Good B s560 := packet B s560 (inflate [77,12,10,60,45,42,70,13,10,60,45,42,68,10,60,42,68,43,15,7,69,7,60,45,43,42,39,21,18,47,44,22,46,14,58,26]) (by decide +kernel)
def s561 := no s559 (single 51)
def s562 := yes B s561 57
theorem p562 : ¬Good B s562 := packet B s562 (inflate [72,43,22,66,45,66,45,69,19,15,47,45,43,22,20,46,44,13,51,14]) (by decide +kernel)
def s563 := no s561 (single 57)
def s564 := yes B s563 13
theorem p564 : ¬Good B s564 := packet B s564 (inflate [72,51,43,42,71,51,42,21,47,43,39,71,51,42,21,47,43,39,71,12,7,68,45,7,42,66,42,0,22,21,54,51,47,43,39,28,20,18,50,44,26,60]) (by decide +kernel)
def s565 := no s563 (single 13)
def s566 := yes B s565 50
theorem p566 : ¬Good B s566 := packet B s566 (inflate [73,13,12,45,42,69,13,12,45,42,71,50,42,39,21,13,47,70,54,50,47,45,42,28,22,18,60,46,44,26]) (by decide +kernel)
def s567 := no s565 (single 50)
def s568 := yes B s567 59
theorem p568 : ¬Good B s568 := packet B s568 (inflate [74,15,7,50,21,18,22,69,43,0,42,0,20,0,19,67,43,0,42,21,0,20,0,19,12,22,10,69,42,0,20,66,42,0,20,12,0,7,39,22,0,19,10,3,67,19,68,50,21,10,68,50,21,0,19,10,3,66,3,67,7,21,0,19,50,47,39,22,18,15,45,46,26,13]) (by decide +kernel)
def s569 := no s567 (single 59)
def s570 := yes B s569 25
theorem p570 : ¬Good B s570 := packet B s570 (inflate [70,50,45,15,46,69,12,5,50,43,67,22,20,68,19,45,20,69,42,22,20,66,22,66,22,67,22,19,47,20,15,45,43,50,46,44,13]) (by decide +kernel)
def s571 := no s569 (single 25)
def s572 := yes B s571 49
def s573 := yes B s572 43
theorem p573 : ¬Good B s573 := packet B s573 (inflate [69,3,45,46,13]) (by decide +kernel)
def s574 := no s572 (single 43)
def s575 := yes B s574 45
theorem p575 : ¬Good B s575 := packet B s575 (inflate [70,22,21,13,43,39]) (by decide +kernel)
def s576 := no s574 (single 45)
def s577 := yes B s576 12
theorem p577 : ¬Good B s577 := packet B s577 (inflate [68,28,22,12]) (by decide +kernel)
def s578 := no s576 (single 12)
def s579 := yes B s578 42
theorem p579 : ¬Good B s579 := packet B s579 [0,0,45] (by decide +kernel)
def s580 := no s578 (single 42)
def s581 := yes B s580 44
theorem p581 : ¬Good B s581 := packet B s581 (inflate [70,47,10,21,12,22]) (by decide +kernel)
def s582 := no s580 (single 44)
def s583 := yes B s582 21
theorem p583 : ¬Good B s583 := packet B s583 (inflate [68,3,47,20,67,20,12,10]) (by decide +kernel)
def s584 := no s582 (single 21)
def s585 := yes B s584 38
theorem p585 : ¬Good B s585 := packet B s585 [0,0,19,0,0,20,12] (by decide +kernel)
def s586 := no s584 (single 38)
def s587 := yes B s586 46
theorem p587 : ¬Good B s587 := packet B s587 (inflate [66,20,67,20,12,10]) (by decide +kernel)
def s588 := no s586 (single 46)
def s589 := yes B s588 9
def s590 := yes B s589 19
theorem p590 : ¬Good B s590 := packet B s590 (inflate [67,42,0,28,0,19,0,18,66,42,0,28,0,19,0,18,15,66,42,0,28,0,19,0,18,66,42,0,28,0,19,0,18,15,12,66,15,66,15,12,5,66,42,0,28,0,19,0,18,66,42,0,28,0,19,0,18,15,66,42,0,28,0,19,0,18,66,42,0,28,0,19,0,18,15,12,66,15,66,15,12,7,66,15,66,15,12,0,7,5,3,21]) (by decide +kernel)
def s591 := no s589 (single 19)
theorem p591 : ¬Good B s591 := packet B s591 (inflate [66,3,66,15,0,5,66,15,0,5,0,28,12,66,15,0,7,0,5,0,19,66,15,0,7,0,5,0,28,0,19,12,3,21]) (by decide +kernel)
theorem p589 : ¬Good B s589 := divide B s589 19 (by decide) p590 p591
def s592 := no s588 (single 9)
theorem p592 : ¬Good B s592 := packet B s592 (inflate [67,5,0,55,0,42,21,67,55,0,42,21,0,19,3,67,55,0,42,21,67,3,0,28,21,20,12]) (by decide +kernel)
theorem p588 : ¬Good B s588 := divide B s588 9 (by decide) p589 p592
theorem p586 : ¬Good B s586 := divide B s586 46 (by decide) p587 p588
theorem p584 : ¬Good B s584 := divide B s584 38 (by decide) p585 p586
theorem p582 : ¬Good B s582 := divide B s582 21 (by decide) p583 p584
theorem p580 : ¬Good B s580 := divide B s580 44 (by decide) p581 p582
theorem p578 : ¬Good B s578 := divide B s578 42 (by decide) p579 p580
theorem p576 : ¬Good B s576 := divide B s576 12 (by decide) p577 p578
theorem p574 : ¬Good B s574 := divide B s574 45 (by decide) p575 p576
theorem p572 : ¬Good B s572 := divide B s572 43 (by decide) p573 p574
def s593 := no s571 (single 49)
def s594 := yes B s593 12
theorem p594 : ¬Good B s594 := packet B s594 (inflate [70,28,22,12,69,54,28,12,43,42,46,66,39,72,53,0,19,7,47,43,39,46,42,28,70,54,47,46,39,43,70,42,47,39,67,42,39,54,46,43,28,22,18,44]) (by decide +kernel)
def s595 := no s593 (single 12)
def s596 := yes B s595 43
def s597 := yes B s596 45
theorem p597 : ¬Good B s597 := packet B s597 (inflate [69,28,22,20,71,54,39,28,22,20,15,7,18]) (by decide +kernel)
def s598 := no s596 (single 45)
def s599 := yes B s598 14
theorem p599 : ¬Good B s599 := packet B s599 [0,0,0,18,20] (by decide +kernel)
def s600 := no s598 (single 14)
theorem p600 : ¬Good B s600 := packet B s600 (inflate [68,54,22,67,19,66,7,5,55,66,19,66,7,5,67,19,66,7,5,55,54,22,10,67,19,10,67,54,22,0,19,68,54,39,22,67,39,22,0,20,19,10,7,3,45,69,45,10,39,68,45,10,66,47,67,53,0,47,45,10,54,39,22,7,67,54,22,69,39,7,54,22,67,54,22,19,45,20,18]) (by decide +kernel)
theorem p598 : ¬Good B s598 := divide B s598 14 (by decide) p599 p600
theorem p596 : ¬Good B s596 := divide B s596 45 (by decide) p597 p598
def s601 := no s595 (single 43)
def s602 := yes B s601 45
def s603 := yes B s602 17
def s604 := yes B s603 42
theorem p604 : ¬Good B s604 := packet B s604 [0] (by decide +kernel)
def s605 := no s603 (single 42)
def s606 := yes B s605 38
theorem p606 : ¬Good B s606 := packet B s606 [0] (by decide +kernel)
def s607 := no s605 (single 38)
def s608 := yes B s607 54
theorem p608 : ¬Good B s608 := packet B s608 [0,0,0,7,5] (by decide +kernel)
def s609 := no s607 (single 54)
def s610 := yes B s609 4
theorem p610 : ¬Good B s610 := packet B s610 (inflate [67,28,20,66,22,66,28,0,22,20,15,66,15,10,67,28,20,0,15,0,10,66,15,0,10,7,3,68,21,15,66,15,10,67,15,0,10,7,3,53,67,21,15,66,15,10,67,15,0,10,7,3,67,15,0,10,66,7,3,53,28,20,12]) (by decide +kernel)
def s611 := no s609 (single 4)
theorem p611 : ¬Good B s611 := packet B s611 (inflate [68,21,20,0,15,0,10,22,68,22,21,20,12,67,21,20,0,10,0,3,66,22,15,68,22,21,20,66,21,66,21,20,15,12,7]) (by decide +kernel)
theorem p609 : ¬Good B s609 := divide B s609 4 (by decide) p610 p611
theorem p607 : ¬Good B s607 := divide B s607 54 (by decide) p608 p609
theorem p605 : ¬Good B s605 := divide B s605 38 (by decide) p606 p607
theorem p603 : ¬Good B s603 := divide B s603 42 (by decide) p604 p605
def s612 := no s602 (single 17)
def s613 := yes B s612 21
theorem p613 : ¬Good B s613 := packet B s613 (inflate [68,28,20,66,20,67,43,55,66,43,67,43,66,43,12,55,28,20,15,7,39]) (by decide +kernel)
def s614 := no s612 (single 21)
theorem p614 : ¬Good B s614 := packet B s614 (inflate [71,54,53,7,28,20,66,15,67,55,53,67,55,53,0,15,7,21,68,54,67,54,0,47,55,15,7,28,66,7,66,12,66,12,10,0,5,66,55,47,66,12,0,54,53,67,12,10,0,5,0,3,66,55,47,66,54,53,66,53,0,47,15,7,28,21,20,43,39]) (by decide +kernel)
theorem p612 : ¬Good B s612 := divide B s612 21 (by decide) p613 p614
theorem p602 : ¬Good B s602 := divide B s602 17 (by decide) p603 p612
def s615 := no s601 (single 45)
def s616 := yes B s615 17
def s617 := yes B s616 41
def s618 := yes B s617 14
theorem p618 : ¬Good B s618 := packet B s618 (inflate [68,12,66,19,0,10,66,19,0,10,5,66,21,12,66,19,67,21,19,12,3,39,22,20]) (by decide +kernel)
def s619 := no s617 (single 14)
def s620 := yes B s619 19
theorem p620 : ¬Good B s620 := packet B s620 (inflate [66,5,0,3,66,43,0,28,0,19,66,43,66,43,28,66,28,21,66,28,0,21,19,12,67,28,0,21,0,19,12,10,67,28,0,21,0,19,12,0,10,5,67,28,0,21,0,19,12,0,10,0,5,3,53,68,5,0,3,67,55,54,53,7,68,53,47,68,47,21,7,5,55,43,39,22]) (by decide +kernel)
def s621 := no s619 (single 19)
theorem p621 : ¬Good B s621 := packet B s621 (inflate [68,28,0,19,0,10,0,5,0,3,66,28,12,7,66,47,66,28,12,67,12,7,3,45,39,68,43,19,67,21,19,12,5,66,12,67,28,12,7,67,28,12,66,12,66,12,7,3,45,68,28,12,66,12,66,12,7,5,55,67,12,66,47,0,12,5,66,12,0,5,3,55,45,43,39,22]) (by decide +kernel)
theorem p619 : ¬Good B s619 := divide B s619 19 (by decide) p620 p621
theorem p617 : ¬Good B s617 := divide B s617 14 (by decide) p618 p619
def s622 := no s616 (single 41)
def s623 := yes B s622 42
theorem p623 : ¬Good B s623 := packet B s623 (inflate [70,10,7,54,28,12,68,22,0,19,66,21,0,19,12,0,5,66,22,0,19,66,21,0,19,12,0,5,3,53,7,66,12,67,12,7,3,20,67,19,66,7,5,55,67,39,0,19,7,3,69,53,39,0,28,7,54,66,3,66,54,28,20,12,10,45]) (by decide +kernel)
def s624 := no s622 (single 42)
def s625 := yes B s624 44
theorem p625 : ¬Good B s625 := packet B s625 (inflate [69,7,5,55,22,68,15,7,68,53,15,66,15,10,7,55,28,67,10,66,10,66,10,7,5,67,5,55,54,28,22,12]) (by decide +kernel)
def s626 := no s624 (single 44)
theorem p626 : ¬Good B s626 := packet B s626 (inflate [67,47,39,68,12,66,12,3,54,22,20,66,53,67,54,47,22,67,12,67,12,7,3,47,67,3,54,66,3,0,54,47,22,20,15,67,55,39,68,55,47,39,66,54,66,3,66,54,47,39,22,15,66,39,67,28,22,20,68,47,39,22,66,28,0,22,20,15,12,10]) (by decide +kernel)
theorem p624 : ¬Good B s624 := divide B s624 44 (by decide) p625 p626
theorem p622 : ¬Good B s622 := divide B s622 42 (by decide) p623 p624
theorem p616 : ¬Good B s616 := divide B s616 41 (by decide) p617 p622
def s627 := no s615 (single 17)
def s628 := yes B s627 19
def s629 := yes B s628 42
theorem p629 : ¬Good B s629 := packet B s629 (inflate [66,7,66,53,67,53,42,10,66,47,68,28,0,22,0,19,0,5,0,3,47,39,68,19,0,12,0,5,0,3,47,39,67,47,39,22,21,53,66,42,66,47,67,22,21,53,66,28,66,22,0,12,53,42,39,10,7,54]) (by decide +kernel)
def s630 := no s628 (single 42)
theorem p630 : ¬Good B s630 := packet B s630 (inflate [67,47,7,71,28,12,7,10,67,45,66,45,10,7,47,39,15,42,67,15,42,69,54,53,67,53,7,47,21,15,68,53,21,66,15,66,53,21,10,54,67,54,21,66,10,66,7,0,54,21,15,47,42,39,22]) (by decide +kernel)
theorem p628 : ¬Good B s628 := divide B s628 42 (by decide) p629 p630
def s631 := no s627 (single 19)
def s632 := yes B s631 21
theorem p632 : ¬Good B s632 := packet B s632 (inflate [66,7,66,12,66,55,66,42,67,55,42,15,12,7,28,66,42,68,47,39,19,66,3,66,19,66,12,10,28,67,43,0,10,39,66,28,19,47,42,15,45]) (by decide +kernel)
def s633 := no s631 (single 21)
theorem p633 : ¬Good B s633 := packet B s633 (inflate [67,19,67,53,39,66,39,19,7,45,68,12,7,54,68,10,7,0,19,54,45,28,66,21,66,21,66,21,0,15,7,67,15,7,66,7,21,54,28,66,42,66,3,0,42,21,66,10,66,19,0,42,54,28,67,39,21,67,39,21,0,42,28,67,21,39,0,28,15,47,45,43]) (by decide +kernel)
theorem p631 : ¬Good B s631 := divide B s631 21 (by decide) p632 p633
theorem p627 : ¬Good B s627 := divide B s627 19 (by decide) p628 p631
theorem p615 : ¬Good B s615 := divide B s615 17 (by decide) p616 p627
theorem p601 : ¬Good B s601 := divide B s601 45 (by decide) p602 p615
theorem p595 : ¬Good B s595 := divide B s595 43 (by decide) p596 p601
theorem p593 : ¬Good B s593 := divide B s593 12 (by decide) p594 p595
theorem p571 : ¬Good B s571 := divide B s571 49 (by decide) p572 p593
theorem p569 : ¬Good B s569 := divide B s569 25 (by decide) p570 p571
theorem p567 : ¬Good B s567 := divide B s567 59 (by decide) p568 p569
theorem p565 : ¬Good B s565 := divide B s565 50 (by decide) p566 p567
theorem p563 : ¬Good B s563 := divide B s563 13 (by decide) p564 p565
theorem p561 : ¬Good B s561 := divide B s561 57 (by decide) p562 p563
theorem p559 : ¬Good B s559 := divide B s559 51 (by decide) p560 p561
theorem p557 : ¬Good B s557 := divide B s557 29 (by decide) p558 p559
def s634 := no s556 (single 22)
def s635 := yes B s634 29
def s636 := yes B s635 51
theorem p636 : ¬Good B s636 := packet B s636 (inflate [80,53,51,45,43,39,15,55,47,58,46,44,21,19,7,42]) (by decide +kernel)
def s637 := no s635 (single 51)
def s638 := yes B s637 50
theorem p638 : ¬Good B s638 := packet B s638 (inflate [75,19,45,20,66,50,66,50,66,50,66,19,67,5,39,68,5,43,39,19,50,47,45,20,15,60,46,21,7,58,44,42]) (by decide +kernel)
def s639 := no s637 (single 50)
def s640 := yes B s639 18
theorem p640 : ¬Good B s640 := packet B s640 (inflate [75,21,13,5,69,12,5,55,13,70,21,13,5,55,47,43,39,15,50,42,7,44,60,58]) (by decide +kernel)
def s641 := no s639 (single 18)
def s642 := yes B s641 41
theorem p642 : ¬Good B s642 := packet B s642 (inflate [72,21,18,53,67,21,53,71,47,14,13,0,12,53,44,39,68,21,53,70,21,14,13,58,53,47,39,18,15,7,60,50,55,20]) (by decide +kernel)
def s643 := no s641 (single 41)
def s644 := yes B s643 57
theorem p644 : ¬Good B s644 := packet B s644 (inflate [74,53,47,45,14,46,44,21,55,20]) (by decide +kernel)
def s645 := no s643 (single 57)
def s646 := yes B s645 43
theorem p646 : ¬Good B s646 := packet B s646 (inflate [73,60,53,46,45,68,26,18,39,68,26,18,39,67,45,39,66,46,67,26,60,0,45,39,18,14,13,15,50,7,55,20]) (by decide +kernel)
def s647 := no s645 (single 43)
def s648 := yes B s647 59
theorem p648 : ¬Good B s648 := packet B s648 (inflate [75,47,18,15,39,68,39,18,15,14,45,21,7,55,46,20]) (by decide +kernel)
def s649 := no s647 (single 59)
def s650 := yes B s649 19
theorem p650 : ¬Good B s650 := packet B s650 (inflate [69,46,55,21,66,15,66,15,66,46,67,43,5,68,47,43,39,46,15,55,21,50,7]) (by decide +kernel)
def s651 := no s649 (single 19)
def s652 := yes B s651 49
theorem p652 : ¬Good B s652 := packet B s652 (inflate [70,45,39,7,67,12,69,10,47,43,39,45,7,21,46,55]) (by decide +kernel)
def s653 := no s651 (single 49)
def s654 := yes B s653 54
theorem p654 : ¬Good B s654 := packet B s654 (inflate [67,15,7,68,43,21,18,70,22,18,12,45,21,68,14,13,45,69,47,18,43,67,43,18,13,45,21,15,7,46]) (by decide +kernel)
def s655 := no s653 (single 54)
def s656 := yes B s655 6
theorem p656 : ¬Good B s656 := packet B s656 (inflate [70,28,14,13,45,69,13,47,43,68,43,18,14,53,45,21,46]) (by decide +kernel)
def s657 := no s655 (single 6)
def s658 := yes B s657 45
theorem p658 : ¬Good B s658 := packet B s658 (inflate [68,28,53,21,68,28,26,39,67,13,67,26,18,66,18,66,43,66,26,18,13,5,53,39,21,15]) (by decide +kernel)
def s659 := no s657 (single 45)
def s660 := yes B s659 20
theorem p660 : ¬Good B s660 := packet B s660 (inflate [66,28,67,13,66,10,0,3,39,28,45,66,28,68,18,28,14,13,68,14,0,47,28,26,66,28,67,28,14,13,67,14,13,47,45,39,15]) (by decide +kernel)
def s661 := no s659 (single 20)
def s662 := yes B s661 14
theorem p662 : ¬Good B s662 := packet B s662 (inflate [68,28,12,53,68,22,18,66,14,13,66,10,0,3,66,10,0,3,47,39,28,66,3,67,28,22,18,67,18,0,14,12,10,53,45]) (by decide +kernel)
def s663 := no s661 (single 14)
theorem p663 : ¬Good B s663 := packet B s663 (inflate [66,43,66,12,66,43,66,26,18,66,18,0,14,12,5,53,66,3,66,3,66,14,5,13,66,3,67,54,28,12,67,54,28,66,10,0,5,14,13,53,67,43,53,67,53,43,39,66,43,66,43,39,66,39,0,18,14,13,47,45]) (by decide +kernel)
theorem p661 : ¬Good B s661 := divide B s661 14 (by decide) p662 p663
theorem p659 : ¬Good B s659 := divide B s659 20 (by decide) p660 p661
theorem p657 : ¬Good B s657 := divide B s657 45 (by decide) p658 p659
theorem p655 : ¬Good B s655 := divide B s655 6 (by decide) p656 p657
theorem p653 : ¬Good B s653 := divide B s653 54 (by decide) p654 p655
theorem p651 : ¬Good B s651 := divide B s651 49 (by decide) p652 p653
theorem p649 : ¬Good B s649 := divide B s649 19 (by decide) p650 p651
theorem p647 : ¬Good B s647 := divide B s647 59 (by decide) p648 p649
theorem p645 : ¬Good B s645 := divide B s645 43 (by decide) p646 p647
theorem p643 : ¬Good B s643 := divide B s643 57 (by decide) p644 p645
theorem p641 : ¬Good B s641 := divide B s641 41 (by decide) p642 p643
theorem p639 : ¬Good B s639 := divide B s639 18 (by decide) p640 p641
theorem p637 : ¬Good B s637 := divide B s637 50 (by decide) p638 p639
theorem p635 : ¬Good B s635 := divide B s635 51 (by decide) p636 p637
def s664 := no s634 (single 29)
def s665 := yes B s664 50
def s666 := yes B s665 57
theorem p666 : ¬Good B s666 := packet B s666 (inflate [74,42,19,18,68,42,19,18,70,45,42,12,7,68,39,12,7,68,28,12,7,66,43,42,19,18,15,14,13,47,46,20,44,22,21]) (by decide +kernel)
def s667 := no s665 (single 57)
def s668 := yes B s667 41
def s669 := yes B s668 21
theorem p669 : ¬Good B s669 := packet B s669 [0] (by decide +kernel)
def s670 := no s668 (single 21)
def s671 := yes B s670 25
theorem p671 : ¬Good B s671 := packet B s671 [0] (by decide +kernel)
def s672 := no s670 (single 25)
def s673 := yes B s672 20
theorem p673 : ¬Good B s673 := packet B s673 [0] (by decide +kernel)
def s674 := no s672 (single 20)
def s675 := yes B s674 17
theorem p675 : ¬Good B s675 := packet B s675 (inflate [73,39,28,20,12,15,14,13,7]) (by decide +kernel)
def s676 := no s674 (single 17)
def s677 := yes B s676 6
theorem p677 : ¬Good B s677 := packet B s677 (inflate [71,53,52,44,54,28,20]) (by decide +kernel)
def s678 := no s676 (single 6)
theorem p678 : ¬Good B s678 := packet B s678 (inflate [70,53,52,44,28,20,70,54,53,14,47,39,71,54,53,14,13,47,39,67,13,54,68,53,52,54,69,52,66,60,66,19,0,5,0,3,0,52,45,14,12,44,13,67,12,0,50,44,67,50,44,66,45,0,50,66,45,66,60,0,53,0,45,12,66,53,0,52,50,44,14,13,54,47,39,28,20,15]) (by decide +kernel)
theorem p676 : ¬Good B s676 := divide B s676 6 (by decide) p677 p678
theorem p674 : ¬Good B s674 := divide B s674 17 (by decide) p675 p676
theorem p672 : ¬Good B s672 := divide B s672 20 (by decide) p673 p674
theorem p670 : ¬Good B s670 := divide B s670 25 (by decide) p671 p672
theorem p668 : ¬Good B s668 := divide B s668 21 (by decide) p669 p670
def s679 := no s667 (single 41)
def s680 := yes B s679 20
theorem p680 : ¬Good B s680 := packet B s680 (inflate [74,28,69,3,47,44,28,15,50,39,20,70,10,52,44,28,20,68,50,67,50,44,10,47,39,68,50,66,50,13,47,39,68,13,52,44,68,10,52,67,52,50,47,44,39,28,20,15,14,45,60,7,46,26]) (by decide +kernel)
def s681 := no s679 (single 20)
def s682 := yes B s681 43
def s683 := yes B s682 25
theorem p683 : ¬Good B s683 := packet B s683 [0] (by decide +kernel)
def s684 := no s682 (single 25)
def s685 := yes B s684 6
theorem p685 : ¬Good B s685 := packet B s685 [0] (by decide +kernel)
def s686 := no s684 (single 6)
def s687 := yes B s686 21
theorem p687 : ¬Good B s687 := packet B s687 [0] (by decide +kernel)
def s688 := no s686 (single 21)
theorem p688 : ¬Good B s688 := packet B s688 (inflate [72,13,10,0,3,46,45,28,18,20,72,55,28,20,54,50,39,18,72,55,54,28,50,39,20,18,69,54,20,66,3,66,3,55,39,46,45,68,54,0,47,46,39,69,50,28,54,46,69,55,28,54,50,68,54,28,50,66,3,66,3,55,66,54,50,46,45,39,20,18,14,13,15]) (by decide +kernel)
theorem p686 : ¬Good B s686 := divide B s686 21 (by decide) p687 p688
theorem p684 : ¬Good B s684 := divide B s684 6 (by decide) p685 p686
theorem p682 : ¬Good B s682 := divide B s682 25 (by decide) p683 p684
def s689 := no s681 (single 43)
def s690 := yes B s689 21
def s691 := yes B s690 6
theorem p691 : ¬Good B s691 := packet B s691 [0] (by decide +kernel)
def s692 := no s690 (single 6)
def s693 := yes B s692 45
theorem p693 : ¬Good B s693 := packet B s693 (inflate [69,50,39,26,15]) (by decide +kernel)
def s694 := no s692 (single 45)
def s695 := yes B s694 25
theorem p695 : ¬Good B s695 := packet B s695 (inflate [71,50,47,20,13,60,52]) (by decide +kernel)
def s696 := no s694 (single 25)
def s697 := yes B s696 59
theorem p697 : ¬Good B s697 := packet B s697 (inflate [70,3,47,13,45,39]) (by decide +kernel)
def s698 := no s696 (single 59)
def s699 := yes B s698 14
theorem p699 : ¬Good B s699 := packet B s699 (inflate [68,52,20,45]) (by decide +kernel)
def s700 := no s698 (single 14)
def s701 := yes B s700 44
theorem p701 : ¬Good B s701 := packet B s701 (inflate [70,47,10,52,12,50]) (by decide +kernel)
def s702 := no s700 (single 44)
def s703 := yes B s702 12
theorem p703 : ¬Good B s703 := packet B s703 (inflate [67,28,12,68,50,47,66,3,66,3,67,10,3,50,47,28,12,39]) (by decide +kernel)
def s704 := no s702 (single 12)
def s705 := yes B s704 38
theorem p705 : ¬Good B s705 := packet B s705 (inflate [69,19,14,50,66,20,67,28,20,14,12,52]) (by decide +kernel)
def s706 := no s704 (single 38)
def s707 := yes B s706 46
theorem p707 : ¬Good B s707 := packet B s707 (inflate [67,20,67,50,0,20,12,10,52]) (by decide +kernel)
def s708 := no s706 (single 46)
theorem p708 : ¬Good B s708 := packet B s708 (inflate [67,3,20,66,12,10,66,10,66,43,0,28,0,19,0,18,66,43,0,28,0,19,0,18,14,66,43,0,28,0,19,0,18,66,43,0,28,0,19,0,18,14,12,66,14,66,14,12,5,66,14,66,14,12,0,5,3,66,14,0,5,66,14,0,5,0,28,12,66,12,3,20,66,18,0,5,0,55,0,14,0,3,66,55,0,20,0,14,12,10,52,50]) (by decide +kernel)
theorem p706 : ¬Good B s706 := divide B s706 46 (by decide) p707 p708
theorem p704 : ¬Good B s704 := divide B s704 38 (by decide) p705 p706
theorem p702 : ¬Good B s702 := divide B s702 12 (by decide) p703 p704
theorem p700 : ¬Good B s700 := divide B s700 44 (by decide) p701 p702
theorem p698 : ¬Good B s698 := divide B s698 14 (by decide) p699 p700
theorem p696 : ¬Good B s696 := divide B s696 59 (by decide) p697 p698
theorem p694 : ¬Good B s694 := divide B s694 25 (by decide) p695 p696
theorem p692 : ¬Good B s692 := divide B s692 45 (by decide) p693 p694
theorem p690 : ¬Good B s690 := divide B s690 6 (by decide) p691 p692
def s709 := no s689 (single 21)
def s710 := yes B s709 25
def s711 := yes B s710 45
theorem p711 : ¬Good B s711 := packet B s711 (inflate [70,52,13,5,15,7]) (by decide +kernel)
def s712 := no s710 (single 45)
theorem p712 : ¬Good B s712 := packet B s712 (inflate [71,60,54,52,47,43,20,72,47,12,52,19,60,45,20,66,60,66,19,67,47,68,43,47,20,19,14,13,68,19,12,54,68,47,12,54,70,50,12,54,47,20,19,43,67,54,47,66,43,0,14,5,67,50,66,50,14,52,66,52,66,14,66,19,0,5,52,47,43,20,13,60,45,15,7]) (by decide +kernel)
theorem p710 : ¬Good B s710 := divide B s710 45 (by decide) p711 p712
def s713 := no s709 (single 25)
def s714 := yes B s713 6
theorem p714 : ¬Good B s714 := packet B s714 (inflate [72,54,53,68,47,43,20,19,14,13,45,18,68,20,12,52,69,43,54,13,66,28,67,43,54,67,54,52,28,13,12,45,14,66,43,66,43,67,10,53,69,10,53,47,45,43,54,14,70,14,13,54,47,43,69,43,14,54,45,28,20,18,60,46]) (by decide +kernel)
def s715 := no s713 (single 6)
def s716 := yes B s715 45
def s717 := yes B s716 14
theorem p717 : ¬Good B s717 := packet B s717 (inflate [72,53,52,39,60,28,20,18]) (by decide +kernel)
def s718 := no s716 (single 14)
def s719 := yes B s718 17
theorem p719 : ¬Good B s719 := packet B s719 (inflate [70,43,66,43,20,0,12,0,10,66,43,66,43,20,0,14,0,12,0,10,5,0,3,53,13,55,39,70,52,20,12,55,39,69,28,12,55,39,68,43,55,67,43,66,43,66,28,20,12,55,52,39,13,5,60]) (by decide +kernel)
def s720 := no s718 (single 17)
theorem p720 : ¬Good B s720 := packet B s720 (inflate [66,60,67,55,43,69,53,52,13,66,60,67,5,60,55,43,28,20,69,54,20,13,53,0,47,68,55,53,0,43,5,67,43,66,53,0,47,67,47,0,53,0,43,13,5,52,28,20,60,50,39]) (by decide +kernel)
theorem p718 : ¬Good B s718 := divide B s718 17 (by decide) p719 p720
theorem p716 : ¬Good B s716 := divide B s716 14 (by decide) p717 p718
def s721 := no s715 (single 45)
def s722 := yes B s721 59
def s723 := yes B s722 14
theorem p723 : ¬Good B s723 := packet B s723 (inflate [69,13,10,3,45,71,14,13,53,67,10,0,3,53,39,45,20,19,18]) (by decide +kernel)
def s724 := no s722 (single 14)
def s725 := yes B s724 17
def s726 := yes B s725 12
theorem p726 : ¬Good B s726 := packet B s726 (inflate [69,19,3,55,39]) (by decide +kernel)
def s727 := no s725 (single 12)
def s728 := yes B s727 13
theorem p728 : ¬Good B s728 := packet B s728 [0,0,0,3,39] (by decide +kernel)
def s729 := no s727 (single 13)
def s730 := yes B s729 44
theorem p730 : ¬Good B s730 := packet B s730 (inflate [67,10,0,5,0,3,66,54,53,55]) (by decide +kernel)
def s731 := no s729 (single 44)
def s732 := yes B s731 38
theorem p732 : ¬Good B s732 := packet B s732 (inflate [68,10,0,5,0,3,66,10,0,5,0,3,66,3,54,53,20,19]) (by decide +kernel)
def s733 := no s731 (single 38)
def s734 := yes B s733 54
theorem p734 : ¬Good B s734 := packet B s734 (inflate [67,47,43,67,47,43,20,66,43,66,43,20,19,67,47,43,67,47,43,20,66,43,66,43,20,19,12,66,43,66,43,20,0,19,66,43,66,43,20,0,19,12,10,66,43,66,43,20,0,19,66,43,66,43,20,0,19,12,0,10,5,66,43,66,43,20,66,43,66,43,20,12,0,10,0,5,66,20,19,3]) (by decide +kernel)
def s735 := no s733 (single 54)
theorem p735 : ¬Good B s735 := packet B s735 (inflate [66,53,66,53,47,66,53,0,47,10,66,47,66,20,19,66,19,10,3]) (by decide +kernel)
theorem p733 : ¬Good B s733 := divide B s733 54 (by decide) p734 p735
theorem p731 : ¬Good B s731 := divide B s731 38 (by decide) p732 p733
theorem p729 : ¬Good B s729 := divide B s729 44 (by decide) p730 p731
theorem p727 : ¬Good B s727 := divide B s727 13 (by decide) p728 p729
theorem p725 : ¬Good B s725 := divide B s725 12 (by decide) p726 p727
def s736 := no s724 (single 17)
theorem p736 : ¬Good B s736 := packet B s736 (inflate [69,54,53,20,19,67,54,69,50,0,43,54,53,20,19,14,13,67,19,14,68,19,14,54,53,68,19,14,55,67,54,53,50,47,69,3,54,53,19,66,20,66,10,66,54,53,66,53,67,54,53,20,19,14,13,67,20,19,67,55,0,50,67,50,0,43,20,19,14,13,47,45,39]) (by decide +kernel)
theorem p724 : ¬Good B s724 := divide B s724 17 (by decide) p725 p736
theorem p722 : ¬Good B s722 := divide B s722 14 (by decide) p723 p724
def s737 := no s721 (single 59)
def s738 := yes B s737 14
def s739 := yes B s738 19
def s740 := yes B s739 53
theorem p740 : ¬Good B s740 := packet B s740 [0,0,14] (by decide +kernel)
def s741 := no s739 (single 53)
def s742 := yes B s741 9
theorem p742 : ¬Good B s742 := packet B s742 (inflate [67,28,0,19,0,18,0,14,0,5,0,3,47,66,47,0,28,0,19,66,47,0,28,0,19,14,66,14,12,66,14,0,12,5,67,39,0,28,0,19,14,66,14,12,66,14,0,12,5,3,66,50,67,14,0,12,0,5,0,3,50,66,14,0,12,0,5,0,3,66,14,0,12,0,5,0,3,50,47,39,18,53]) (by decide +kernel)
def s743 := no s741 (single 9)
theorem p743 : ¬Good B s743 := packet B s743 (inflate [66,19,0,18,0,12,0,5,67,28,0,19,0,18,0,5,0,3,47,66,55,67,50,47,18,53,39,67,18,0,13,0,5,50,0,12,68,47,45,28,66,3,0,55,67,50,0,47,45,18,67,28,18,12,53,39,14]) (by decide +kernel)
theorem p741 : ¬Good B s741 := divide B s741 9 (by decide) p742 p743
theorem p739 : ¬Good B s739 := divide B s739 53 (by decide) p740 p741
def s744 := no s738 (single 19)
def s745 := yes B s744 17
def s746 := yes B s745 44
theorem p746 : ¬Good B s746 := packet B s746 (inflate [67,5,0,3,55,68,52,0,10,54,28,12]) (by decide +kernel)
def s747 := no s745 (single 44)
def s748 := yes B s747 9
theorem p748 : ¬Good B s748 := packet B s748 (inflate [67,14,0,12,0,5,53,66,19,3,66,47,66,47,28,66,28,19,66,28,0,19,14,66,28,0,19,0,14,13,66,28,0,19,0,14,0,13,5,67,13,0,5,53,66,53,28,12,66,28,0,14,66,14,13,66,13,5,66,13,0,5,19,67,13,0,5,53,66,53,28,66,53,0,28,19,12,3,52]) (by decide +kernel)
def s749 := no s747 (single 9)
theorem p749 : ¬Good B s749 := packet B s749 (inflate [66,14,0,5,66,28,66,28,19,66,19,14,66,19,0,14,5,55,68,19,0,5,55,52,66,52,14,13,66,14,0,5,66,55,39,66,39,19,66,39,66,39,19,66,39,0,19,14,13,3,68,55,53,66,53,28,66,39,66,39,28,66,28,19,3,52,66,53,66,52,13,66,13,3,66,53,0,3,66,54,52,28,14,12]) (by decide +kernel)
theorem p747 : ¬Good B s747 := divide B s747 9 (by decide) p748 p749
theorem p745 : ¬Good B s745 := divide B s745 44 (by decide) p746 p747
def s750 := no s744 (single 17)
theorem p750 : ¬Good B s750 := packet B s750 (inflate [68,14,13,68,52,50,66,50,47,66,47,0,13,10,53,39,67,14,13,66,50,0,10,0,3,0,47,39,19,45,68,52,0,19,50,66,53,0,19,0,10,0,50,12,54,66,39,0,19,67,39,10,66,39,66,39,12,66,53,50,66,39,0,12,10,52,67,14,10,66,50,0,47,0,10,52,19,54,45,28]) (by decide +kernel)
theorem p744 : ¬Good B s744 := divide B s744 17 (by decide) p745 p750
theorem p738 : ¬Good B s738 := divide B s738 19 (by decide) p739 p744
def s751 := no s737 (single 14)
def s752 := yes B s751 17
def s753 := yes B s752 12
def s754 := yes B s753 11
theorem p754 : ¬Good B s754 := packet B s754 (inflate [68,50,19,43,67,50,66,19,3,67,10,0,5,50,66,5,66,5,50,47,67,50,47,67,50,0,47,45,19,3,55,43,39]) (by decide +kernel)
def s755 := no s753 (single 11)
theorem p755 : ¬Good B s755 := packet B s755 (inflate [66,43,68,50,66,19,3,67,50,47,66,47,66,45,19,3,55,54,43,39,67,14,54,67,19,67,20,19,14,54,43,68,19,0,10,55,54,66,5,67,5,0,55,47,10,66,19,67,20,19,10,3,67,50,14,67,19,14,3,66,50,66,50,47,66,14,10,66,47,0,19,0,10,3,55,54,43,39,28]) (by decide +kernel)
theorem p753 : ¬Good B s753 := divide B s753 11 (by decide) p754 p755
def s756 := no s752 (single 12)
def s757 := yes B s756 13
theorem p757 : ¬Good B s757 := packet B s757 (inflate [66,43,67,47,66,45,3,43,39,69,12,0,10,0,5,0,3,53,68,53,47,66,47,5,55,50,43,39,66,50,67,12,0,5,50,43,67,19,0,10,0,5,0,12,66,12,3,50,66,5,0,3,66,28,12,67,5,55,50,66,12,0,3,66,55,50,45,43,39,20,52]) (by decide +kernel)
def s758 := no s756 (single 13)
def s759 := yes B s758 44
theorem p759 : ¬Good B s759 := packet B s759 (inflate [67,50,55,66,3,66,55,10,66,50,66,50,0,10,55,54,12,66,50,67,55,66,52,50,28,12,5]) (by decide +kernel)
def s760 := no s758 (single 44)
def s761 := yes B s760 51
theorem p761 : ¬Good B s761 := packet B s761 (inflate [68,12,0,5,54,53,67,54,53,66,53,47,39,69,54,53,19,66,19,5,3,67,54,53,0,5,66,39,66,39,19,66,19,5,3,47,43,67,28,12,66,19,66,19,12,66,12,5,43,67,12,3,66,3,55,66,12,0,5,66,12,0,5,3,66,3,0,55,47,43,39,10]) (by decide +kernel)
def s762 := no s760 (single 51)
theorem p762 : ¬Good B s762 := packet B s762 (inflate [69,43,39,54,47,67,12,66,12,3,54,67,12,3,66,12,0,3,54,47,20,67,19,54,66,50,0,3,66,54,47,39,67,47,39,66,39,0,28,20,12,10,67,47,43,67,54,50,66,50,0,47,43,20,66,43,66,43,39,66,39,0,20,12,10,5]) (by decide +kernel)
theorem p760 : ¬Good B s760 := divide B s760 51 (by decide) p761 p762
theorem p758 : ¬Good B s758 := divide B s758 44 (by decide) p759 p760
theorem p756 : ¬Good B s756 := divide B s756 13 (by decide) p757 p758
theorem p752 : ¬Good B s752 := divide B s752 12 (by decide) p753 p756
def s763 := no s751 (single 17)
def s764 := yes B s763 19
theorem p764 : ¬Good B s764 := packet B s764 (inflate [66,43,66,47,69,5,54,53,66,5,66,5,66,55,54,53,47,43,50,39,66,43,66,50,13,67,12,67,13,12,5,10,66,5,66,53,66,53,10,66,53,66,13,10,5,54,50,68,53,45,66,53,0,13,5,66,12,0,55,0,13,10,43,68,10,0,53,54,43,67,53,0,10,54,66,5,0,54,43,13,50,47,39,14]) (by decide +kernel)
def s765 := no s763 (single 19)
def s766 := yes B s765 44
theorem p766 : ¬Good B s766 := packet B s766 (inflate [67,55,66,43,66,55,66,5,0,55,43,14,12,28,67,47,66,10,0,43,5,67,43,14,66,5,52,54,28,50]) (by decide +kernel)
def s767 := no s765 (single 44)
def s768 := yes B s767 46
theorem p768 : ¬Good B s768 := packet B s768 (inflate [68,39,0,19,3,50,67,10,0,3,0,5,50,13,66,3,68,5,3,19,67,19,0,13,12,10,14,68,53,19,66,19,10,14,66,13,66,19,0,12,0,13,54,52,50,28]) (by decide +kernel)
def s769 := no s767 (single 46)
theorem p769 : ¬Good B s769 := packet B s769 (inflate [67,19,43,66,13,67,12,39,66,28,19,66,39,0,19,13,43,14,67,43,39,67,19,54,0,39,28,66,52,66,52,0,43,39,66,39,0,28,14,13,50]) (by decide +kernel)
theorem p767 : ¬Good B s767 := divide B s767 46 (by decide) p768 p769
theorem p765 : ¬Good B s765 := divide B s765 44 (by decide) p766 p767
theorem p763 : ¬Good B s763 := divide B s763 19 (by decide) p764 p765
theorem p751 : ¬Good B s751 := divide B s751 17 (by decide) p752 p763
theorem p737 : ¬Good B s737 := divide B s737 14 (by decide) p738 p751
theorem p721 : ¬Good B s721 := divide B s721 59 (by decide) p722 p737
theorem p715 : ¬Good B s715 := divide B s715 45 (by decide) p716 p721
theorem p713 : ¬Good B s713 := divide B s713 6 (by decide) p714 p715
theorem p709 : ¬Good B s709 := divide B s709 25 (by decide) p710 p713
theorem p689 : ¬Good B s689 := divide B s689 21 (by decide) p690 p709
theorem p681 : ¬Good B s681 := divide B s681 43 (by decide) p682 p689
theorem p679 : ¬Good B s679 := divide B s679 20 (by decide) p680 p681
theorem p667 : ¬Good B s667 := divide B s667 41 (by decide) p668 p679
theorem p665 : ¬Good B s665 := divide B s665 57 (by decide) p666 p667
def s770 := no s664 (single 50)
def s771 := yes B s770 51
def s772 := yes B s771 20
theorem p772 : ¬Good B s772 := packet B s772 (inflate [74,13,10,60,69,22,66,19,3,45,47,15,66,3,66,55,66,3,67,22,0,13,60,66,19,3,47,45,15,10,39,42,26,14,7,46,58]) (by decide +kernel)
def s773 := no s771 (single 20)
def s774 := yes B s773 41
theorem p774 : ¬Good B s774 := packet B s774 (inflate [72,46,19,18,53,69,55,53,46,67,46,19,68,54,19,53,68,19,66,43,67,43,28,19,13,58,46,68,43,13,67,43,13,54,66,43,0,55,68,43,28,13,0,54,46,19,58,53,47,39,18,15,7,14,26,22]) (by decide +kernel)
def s775 := no s773 (single 41)
def s776 := yes B s775 57
theorem p776 : ¬Good B s776 := packet B s776 (inflate [71,43,46,44,19,14,22]) (by decide +kernel)
def s777 := no s775 (single 57)
def s778 := yes B s777 45
theorem p778 : ¬Good B s778 := packet B s778 (inflate [70,44,43,70,54,67,54,28,19,55,18,53,44,68,3,53,66,14,67,19,0,14,0,12,0,10,0,3,66,60,66,60,14,5,53,44,43,55,68,19,0,50,55,53,67,14,0,50,55,66,47,66,50,66,19,67,19,14,5,67,14,5,0,50,47,55,53,44,43,18,15,39,26,7,22]) (by decide +kernel)
def s779 := no s777 (single 45)
def s780 := yes B s779 21
theorem p780 : ¬Good B s780 := packet B s780 (inflate [68,44,19,71,55,47,44,19,15,39,69,10,47,39,15,70,3,45,44,39,47,66,44,69,47,15,45,0,55,44,39,10,19,14,26,7]) (by decide +kernel)
def s781 := no s779 (single 21)
def s782 := yes B s781 25
theorem p782 : ¬Good B s782 := packet B s782 (inflate [69,43,19,7,73,55,53,47,45,15,43,7,19,14,44]) (by decide +kernel)
def s783 := no s781 (single 25)
def s784 := yes B s783 6
theorem p784 : ¬Good B s784 := packet B s784 (inflate [72,54,53,47,45,43,71,10,47,45,18,53,43,19,14,44]) (by decide +kernel)
def s785 := no s783 (single 6)
def s786 := yes B s785 13
theorem p786 : ¬Good B s786 := packet B s786 (inflate [69,18,15,55,39,66,43,70,47,15,60,43,39,66,43,69,3,60,53,43,39,19,55,68,47,43,39,69,60,20,53,43,66,53,68,3,55,53,67,55,53,47,43,39,19,18,44]) (by decide +kernel)
def s787 := no s785 (single 13)
def s788 := yes B s787 43
theorem p788 : ¬Good B s788 := packet B s788 (inflate [66,19,67,54,13,69,50,10,54,66,55,66,54,50,47,13,39,67,10,0,5,0,3,66,10,0,5,0,3,66,18,54,53,13,68,3,45,68,3,50,45,18,13,67,10,66,10,0,53,0,47,18,13,67,45,13,66,47,18,67,18,13,10,3,55,39,19,15]) (by decide +kernel)
def s789 := no s787 (single 43)
def s790 := yes B s789 18
theorem p790 : ¬Good B s790 := packet B s790 (inflate [69,28,66,54,53,39,10,60,66,13,67,54,0,13,60,43,68,53,0,47,13,10,67,60,66,54,53,10,66,55,0,18,67,53,45,66,53,0,13,5,66,45,0,5,0,50,18,66,12,0,55,0,18,0,13,10,60,47,43,39,15]) (by decide +kernel)
def s791 := no s789 (single 18)
def s792 := yes B s791 38
theorem p792 : ¬Good B s792 := packet B s792 (inflate [67,10,13,68,18,13,54,67,13,12,10,53,66,60,69,20,18,15,13,67,47,0,5,66,20,18,15,67,15,13,66,13,12,10,60,53,43]) (by decide +kernel)
def s793 := no s791 (single 38)
theorem p793 : ¬Good B s793 := packet B s793 (inflate [67,28,18,68,10,3,45,68,12,50,66,50,45,28,18,13,66,47,66,18,53,68,28,13,3,66,3,53,10,55,68,3,54,53,66,60,66,60,3,67,3,0,60,28,0,55,53,10,69,15,13,60,45,67,50,15,66,60,66,60,15,45,18,68,53,45,0,18,15,66,53,0,15,10,55,47,43]) (by decide +kernel)
theorem p791 : ¬Good B s791 := divide B s791 38 (by decide) p792 p793
theorem p789 : ¬Good B s789 := divide B s789 18 (by decide) p790 p791
theorem p787 : ¬Good B s787 := divide B s787 43 (by decide) p788 p789
theorem p785 : ¬Good B s785 := divide B s785 13 (by decide) p786 p787
theorem p783 : ¬Good B s783 := divide B s783 6 (by decide) p784 p785
theorem p781 : ¬Good B s781 := divide B s781 25 (by decide) p782 p783
theorem p779 : ¬Good B s779 := divide B s779 21 (by decide) p780 p781
theorem p777 : ¬Good B s777 := divide B s777 45 (by decide) p778 p779
theorem p775 : ¬Good B s775 := divide B s775 57 (by decide) p776 p777
theorem p773 : ¬Good B s773 := divide B s773 41 (by decide) p774 p775
theorem p771 : ¬Good B s771 := divide B s771 20 (by decide) p772 p773
def s794 := no s770 (single 51)
def s795 := yes B s794 57
def s796 := yes B s795 13
theorem p796 : ¬Good B s796 := packet B s796 (inflate [73,53,39,66,53,66,53,66,53,66,28,68,45,7,42,66,42,28,53,47,43,39,18,22,55,44,20,19,21]) (by decide +kernel)
def s797 := no s795 (single 13)
def s798 := yes B s797 18
theorem p798 : ¬Good B s798 := packet B s798 (inflate [74,39,20,12,7,55,69,12,60,55,39,67,12,5,69,53,20,12,5,69,45,20,12,5,67,46,45,68,46,45,26,7,68,46,45,26,67,46,26,67,53,0,45,26,20,12,67,20,12,0,7,5,60,55,47,39,15,43,44,21,13,22]) (by decide +kernel)
def s799 := no s797 (single 18)
def s800 := yes B s799 20
theorem p800 : ¬Good B s800 := packet B s800 (inflate [77,28,22,10,0,3,60,47,39,15,45,55,46,20,13]) (by decide +kernel)
def s801 := no s799 (single 20)
def s802 := yes B s801 19
theorem p802 : ¬Good B s802 := packet B s802 (inflate [68,46,44,55,68,43,13,68,53,46,68,53,47,15,70,42,53,47,39,15,46,43,13,55,44,22]) (by decide +kernel)
def s803 := no s801 (single 19)
def s804 := yes B s803 21
theorem p804 : ¬Good B s804 := packet B s804 (inflate [69,45,66,12,69,10,47,39,15,45,44,46,13,55]) (by decide +kernel)
def s805 := no s803 (single 21)
def s806 := yes B s805 54
theorem p806 : ¬Good B s806 := packet B s806 (inflate [67,46,66,43,68,18,12,45,69,47,18,15,45,43,46,44,13]) (by decide +kernel)
def s807 := no s805 (single 54)
def s808 := yes B s807 12
theorem p808 : ¬Good B s808 := packet B s808 (inflate [67,53,67,53,39,69,42,39,18,53,46,43,44]) (by decide +kernel)
def s809 := no s807 (single 12)
def s810 := yes B s809 43
theorem p810 : ¬Good B s810 := packet B s810 (inflate [66,53,68,43,0,18,0,10,0,5,0,3,67,43,28,66,26,10,0,5,0,3,67,28,26,18,53,39,15,7,68,10,0,5,0,3,66,54,53,7,67,42,0,39,0,3,0,53,10,67,28,10,0,50,18,66,10,0,5,0,3,0,53,67,53,0,47,10,0,3,39,67,3,0,53,28,0,50,66,10,0,3,0,53,0,47,39,18,7,45,15,46]) (by decide +kernel)
def s811 := no s809 (single 43)
def s812 := yes B s811 45
theorem p812 : ¬Good B s812 := packet B s812 (inflate [68,60,7,69,18,12,28,7,53,66,15,67,15,7,60,68,3,67,3,0,50,0,47,26,18,15,7,67,28,15,67,26,15,10,0,5,0,12,67,28,26,18,66,12,66,12,66,28,26,18,66,47,0,12,0,5,66,26,18,15,7,60,53,43,39]) (by decide +kernel)
def s813 := no s811 (single 45)
def s814 := yes B s813 42
theorem p814 : ¬Good B s814 := packet B s814 (inflate [67,10,0,5,0,3,66,10,0,5,0,3,60,7,66,12,68,54,28,12,7,53,67,42,66,26,18,10,68,60,42,67,60,0,47,42,18,67,26,10,66,10,3,66,10,0,3,47,39,28,7,67,12,10,66,3,67,54,0,47,28,18,67,18,12,10,7,53,45]) (by decide +kernel)
def s815 := no s813 (single 42)
theorem p815 : ¬Good B s815 := packet B s815 (inflate [66,15,67,15,7,60,68,42,66,26,18,15,7,67,18,12,67,18,15,66,18,0,15,12,7,60,53,67,3,60,67,3,60,42,68,60,54,28,67,54,28,0,10,42,53,68,60,53,39,67,60,39,66,18,53,42,66,42,66,60,66,60,0,53,42,39,66,42,66,60,0,53,0,42,39,18,15,47,45]) (by decide +kernel)
theorem p813 : ¬Good B s813 := divide B s813 42 (by decide) p814 p815
theorem p811 : ¬Good B s811 := divide B s811 45 (by decide) p812 p813
theorem p809 : ¬Good B s809 := divide B s809 43 (by decide) p810 p811
theorem p807 : ¬Good B s807 := divide B s807 12 (by decide) p808 p809
theorem p805 : ¬Good B s805 := divide B s805 54 (by decide) p806 p807
theorem p803 : ¬Good B s803 := divide B s803 21 (by decide) p804 p805
theorem p801 : ¬Good B s801 := divide B s801 19 (by decide) p802 p803
theorem p799 : ¬Good B s799 := divide B s799 20 (by decide) p800 p801
theorem p797 : ¬Good B s797 := divide B s797 18 (by decide) p798 p799
theorem p795 : ¬Good B s795 := divide B s795 13 (by decide) p796 p797
def s816 := no s794 (single 57)
def s817 := yes B s816 13
def s818 := yes B s817 20
def s819 := yes B s818 59
theorem p819 : ¬Good B s819 := packet B s819 [0] (by decide +kernel)
def s820 := no s818 (single 59)
def s821 := yes B s820 6
theorem p821 : ¬Good B s821 := packet B s821 (inflate [72,43,42,26,50,44,28,20]) (by decide +kernel)
def s822 := no s820 (single 6)
theorem p822 : ¬Good B s822 := packet B s822 (inflate [72,55,47,44,26,50,42,39,72,43,39,19,55,44,42,72,18,54,46,19,44,42,28,66,28,70,46,45,18,44,28,66,3,67,3,47,44,66,19,68,15,13,0,12,0,10,0,3,54,67,43,15,47,67,18,54,67,18,54,3,66,15,0,3,47,19,44,28,55,42,39,26,50,20]) (by decide +kernel)
theorem p820 : ¬Good B s820 := divide B s820 6 (by decide) p821 p822
theorem p818 : ¬Good B s818 := divide B s818 59 (by decide) p819 p820
def s823 := no s817 (single 20)
def s824 := yes B s823 59
def s825 := yes B s824 6
theorem p825 : ¬Good B s825 := packet B s825 (inflate [74,43,42,26,20,53,44,19,18,22]) (by decide +kernel)
def s826 := no s824 (single 6)
theorem p826 : ¬Good B s826 := packet B s826 (inflate [72,26,20,3,55,42,39,70,53,44,70,26,15,53,44,20,3,39,55,42,71,55,53,44,42,39,26,71,46,45,53,44,55,42,70,50,46,44,53,42,66,53,67,50,0,43,44,66,50,66,47,67,50,3,66,3,0,50,47,53,44,55,42,39,26,20,18,22,19]) (by decide +kernel)
theorem p824 : ¬Good B s824 := divide B s824 6 (by decide) p825 p826
def s827 := no s823 (single 59)
def s828 := yes B s827 43
theorem p828 : ¬Good B s828 := packet B s828 (inflate [70,53,7,19,55,69,28,7,50,18,69,54,39,50,7,69,3,39,0,18,7,50,19,55,26,20]) (by decide +kernel)
def s829 := no s827 (single 43)
def s830 := yes B s829 19
def s831 := yes B s830 41
theorem p831 : ¬Good B s831 := packet B s831 [0] (by decide +kernel)
def s832 := no s830 (single 41)
def s833 := yes B s832 6
theorem p833 : ¬Good B s833 := packet B s833 (inflate [68,22,53,43]) (by decide +kernel)
def s834 := no s832 (single 6)
theorem p834 : ¬Good B s834 := packet B s834 (inflate [68,47,26,69,15,0,12,0,10,0,5,0,3,66,46,19,53,47,26,22,55,69,15,53,55,43,67,43,22,68,22,0,12,0,10,0,5,0,3,0,19,0,18,55,53,66,15,68,47,18,46,68,47,46,18,15,22,69,53,46,47,15,68,5,54,53,66,15,66,54,66,5,0,54,15,53,47,22,55,43,39,26,50]) (by decide +kernel)
theorem p832 : ¬Good B s832 := divide B s832 6 (by decide) p833 p834
theorem p830 : ¬Good B s830 := divide B s830 41 (by decide) p831 p832
def s835 := no s829 (single 19)
def s836 := yes B s835 41
theorem p836 : ¬Good B s836 := packet B s836 (inflate [67,19,55,68,53,39,68,47,7,0,22,39,0,19,18,55,26]) (by decide +kernel)
def s837 := no s835 (single 41)
def s838 := yes B s837 49
theorem p838 : ¬Good B s838 := packet B s838 (inflate [67,22,68,55,47,26,70,28,0,18,0,15,0,13,0,10,0,5,0,3,45,67,53,45,0,28,12,55,47,26,22,7,39,70,46,45,26,43,22,67,28,22,68,47,28,66,26,3,39,67,46,43,69,47,46,45,67,3,28,67,46,45,66,45,28,47,26,43,39,22,7,55,19]) (by decide +kernel)
def s839 := no s837 (single 49)
def s840 := yes B s839 18
def s841 := yes B s840 6
theorem p841 : ¬Good B s841 := packet B s841 [0,0,43,0,0,43,22] (by decide +kernel)
def s842 := no s840 (single 6)
theorem p842 : ¬Good B s842 := packet B s842 (inflate [69,22,15,55,43,66,12,68,28,0,10,0,5,0,3,55,67,28,13,12,66,43,67,28,13,12,66,18,0,10,0,5,0,3,0,12,66,45,66,13,12,43,55,47,15,39,67,43,54,66,18,66,55,53,67,5,67,5,55,66,55,28,53,54,67,5,66,5,55,15,66,18,66,28,0,53,0,15,55,54,47,43,39,22,26]) (by decide +kernel)
theorem p840 : ¬Good B s840 := divide B s840 6 (by decide) p841 p842
def s843 := no s839 (single 18)
def s844 := yes B s843 21
theorem p844 : ¬Good B s844 := packet B s844 (inflate [67,46,66,43,55,28,66,46,68,3,67,12,0,3,45,28,15,46,26,68,26,66,15,13,66,12,53,46,28,68,43,15,46,67,47,67,3,47,46,66,53,0,47,66,3,0,47,46,28,15,26,39,55,7]) (by decide +kernel)
def s845 := no s843 (single 21)
theorem p845 : ¬Good B s845 := packet B s845 (inflate [68,7,46,43,66,43,67,54,53,66,15,66,47,66,45,53,46,43,7,55,67,46,68,3,45,46,43,7,67,28,67,46,28,43,7,18,68,46,43,66,3,66,3,53,67,15,53,66,28,0,15,0,3,0,53,46,43,39,68,47,43,39,67,43,39,28,18,7,55,26]) (by decide +kernel)
theorem p843 : ¬Good B s843 := divide B s843 21 (by decide) p844 p845
theorem p839 : ¬Good B s839 := divide B s839 18 (by decide) p840 p843
theorem p837 : ¬Good B s837 := divide B s837 49 (by decide) p838 p839
theorem p835 : ¬Good B s835 := divide B s835 41 (by decide) p836 p837
theorem p829 : ¬Good B s829 := divide B s829 19 (by decide) p830 p835
theorem p827 : ¬Good B s827 := divide B s827 43 (by decide) p828 p829
theorem p823 : ¬Good B s823 := divide B s823 59 (by decide) p824 p827
theorem p817 : ¬Good B s817 := divide B s817 20 (by decide) p818 p823
def s846 := no s816 (single 13)
def s847 := yes B s846 41
def s848 := yes B s847 19
def s849 := yes B s848 20
theorem p849 : ¬Good B s849 := packet B s849 (inflate [73,43,26,22,60,55,46,13,68,55,47,26,68,50,47,46,66,50,67,55,46,69,28,0,19,0,18,0,10,0,5,0,3,66,54,66,54,43,22,46,60,55,50,47,26,13,7,15]) (by decide +kernel)
def s850 := no s848 (single 20)
def s851 := yes B s850 21
theorem p851 : ¬Good B s851 := packet B s851 (inflate [70,19,60,53,13,67,47,26,66,47,66,50,70,43,0,28,0,18,0,12,0,10,0,5,0,3,44,67,46,44,19,53,60,50,47,26,13,7,55]) (by decide +kernel)
def s852 := no s850 (single 21)
def s853 := yes B s852 12
theorem p853 : ¬Good B s853 := packet B s853 (inflate [70,43,7,18,67,7,68,19,60,66,43,18,7,54,47,55,53,26]) (by decide +kernel)
def s854 := no s852 (single 12)
def s855 := yes B s854 14
theorem p855 : ¬Good B s855 := packet B s855 (inflate [72,47,0,46,0,28,0,12,0,10,0,5,66,46,0,28,0,12,0,10,0,7,0,5,3,0,19,0,18,60,44,39,55,53,26]) (by decide +kernel)
def s856 := no s854 (single 14)
def s857 := yes B s856 25
theorem p857 : ¬Good B s857 := packet B s857 (inflate [66,7,67,46,66,46,66,7,5,60,53,55]) (by decide +kernel)
def s858 := no s856 (single 25)
def s859 := yes B s858 38
theorem p859 : ¬Good B s859 := packet B s859 [0,0,0,60,50] (by decide +kernel)
def s860 := no s858 (single 38)
def s861 := yes B s860 54
theorem p861 : ¬Good B s861 := packet B s861 (inflate [70,47,18,46,44,43,69,5,46,44,43,69,43,47,46,18,67,60,46,67,47,46,66,44,43,18,5,50,7]) (by decide +kernel)
def s862 := no s860 (single 54)
theorem p862 : ¬Good B s862 := packet B s862 (inflate [69,47,46,44,43,66,54,69,19,60,47,67,46,60,54,44,43,53,66,5,66,54,0,19,66,43,0,19,5,68,5,60,54,50,53,69,60,53,66,60,66,60,53,46,44,43,67,5,46,66,60,43,66,46,66,46,18,66,54,66,44,43,60,53,50,47,7]) (by decide +kernel)
theorem p860 : ¬Good B s860 := divide B s860 54 (by decide) p861 p862
theorem p858 : ¬Good B s858 := divide B s858 38 (by decide) p859 p860
theorem p856 : ¬Good B s856 := divide B s856 25 (by decide) p857 p858
theorem p854 : ¬Good B s854 := divide B s854 14 (by decide) p855 p856
theorem p852 : ¬Good B s852 := divide B s852 12 (by decide) p853 p854
theorem p850 : ¬Good B s850 := divide B s850 21 (by decide) p851 p852
theorem p848 : ¬Good B s848 := divide B s848 20 (by decide) p849 p850
def s863 := no s847 (single 19)
def s864 := yes B s863 21
def s865 := yes B s864 12
theorem p865 : ¬Good B s865 := packet B s865 (inflate [71,26,7,39,19,60,55]) (by decide +kernel)
def s866 := no s864 (single 12)
theorem p866 : ¬Good B s866 := packet B s866 (inflate [71,26,12,55,44,68,50,47,44,66,50,67,55,44,68,45,66,45,0,28,12,44,55,50,47,26,7,60,39,69,45,26,50,15,68,26,0,45,7,39,67,50,68,47,44,28,66,7,3,67,46,45,67,46,45,28,67,46,45,66,28,66,45,0,28,47,26,7,50,39,15,60,55,19]) (by decide +kernel)
theorem p864 : ¬Good B s864 := divide B s864 12 (by decide) p865 p866
def s867 := no s863 (single 21)
def s868 := yes B s867 18
def s869 := yes B s868 12
theorem p869 : ¬Good B s869 := packet B s869 (inflate [74,12,7,53,44,55,69,50,47,28,7,67,47,44,21,18,60,54,39,26]) (by decide +kernel)
def s870 := no s868 (single 12)
def s871 := yes B s870 25
theorem p871 : ¬Good B s871 := packet B s871 (inflate [69,45,7,21,70,39,7,55,50,47,69,54,47,66,43,0,7,5,55,44,21,60,15]) (by decide +kernel)
def s872 := no s870 (single 25)
def s873 := yes B s872 59
theorem p873 : ¬Good B s873 := packet B s873 (inflate [70,45,47,7,39,69,45,66,43,18,54,53,68,55,66,55,50,54,53,68,54,53,66,46,45,55,66,43,67,44,43,55,66,43,66,43,0,54,53,50,18,47,7,39,21,15]) (by decide +kernel)
def s874 := no s872 (single 59)
def s875 := yes B s874 14
theorem p875 : ¬Good B s875 := packet B s875 (inflate [66,28,66,50,68,47,18,67,45,0,28,0,10,0,5,66,45,0,28,0,10,0,7,0,5,3,0,12,0,18,55,53,39,44,21]) (by decide +kernel)
def s876 := no s874 (single 14)
def s877 := yes B s876 20
theorem p877 : ¬Good B s877 := packet B s877 (inflate [70,28,7,55,47,69,43,55,54,28,69,5,0,3,55,54,28,66,28,67,45,43,66,43,66,43,0,18,54,28,55,47,7,50,39]) (by decide +kernel)
def s878 := no s876 (single 20)
theorem p878 : ¬Good B s878 := packet B s878 (inflate [66,50,68,45,55,7,66,7,67,7,5,67,7,5,66,45,0,12,66,45,0,12,0,5,7,55,47,43,44,69,12,47,43,67,53,43,54,44,67,45,0,5,47,66,18,66,53,0,45,0,5,0,18,55,54,68,28,0,5,53,54,67,55,0,5,43,66,55,54,47,44,7,50,39]) (by decide +kernel)
theorem p876 : ¬Good B s876 := divide B s876 20 (by decide) p877 p878
theorem p874 : ¬Good B s874 := divide B s874 14 (by decide) p875 p876
theorem p872 : ¬Good B s872 := divide B s872 59 (by decide) p873 p874
theorem p870 : ¬Good B s870 := divide B s870 25 (by decide) p871 p872
theorem p868 : ¬Good B s868 := divide B s868 12 (by decide) p869 p870
def s879 := no s867 (single 18)
def s880 := yes B s879 20
def s881 := yes B s880 59
theorem p881 : ¬Good B s881 := packet B s881 (inflate [71,45,7,46,39,15,13]) (by decide +kernel)
def s882 := no s880 (single 59)
def s883 := yes B s882 12
theorem p883 : ¬Good B s883 := packet B s883 (inflate [69,28,7,39,55,68,55,39,28,26]) (by decide +kernel)
def s884 := no s882 (single 12)
theorem p884 : ¬Good B s884 := packet B s884 (inflate [71,15,47,28,66,28,0,7,3,46,55,39,67,46,55,69,3,39,55,28,26,69,28,39,7,55,70,39,7,47,45,55,46,66,46,67,45,0,18,46,66,46,67,45,46,28,66,47,66,47,46,66,43,0,3,66,47,18,66,47,46,28,7,55,39,26,15,50]) (by decide +kernel)
theorem p882 : ¬Good B s882 := divide B s882 12 (by decide) p883 p884
theorem p880 : ¬Good B s880 := divide B s880 59 (by decide) p881 p882
def s885 := no s879 (single 20)
def s886 := yes B s885 25
theorem p886 : ¬Good B s886 := packet B s886 (inflate [67,54,55,70,50,44,5,46,15,70,46,54,44,60,53,68,50,39,7,67,53,45,46,68,50,44,7,68,39,7,44,66,7,67,45,44,66,44,7,53,50,46,60,15,55,13]) (by decide +kernel)
def s887 := no s885 (single 25)
def s888 := yes B s887 49
def s889 := yes B s888 54
theorem p889 : ¬Good B s889 := packet B s889 (inflate [68,60,67,45,66,60,66,60,45,43,28,46,44,13]) (by decide +kernel)
def s890 := no s888 (single 54)
theorem p890 : ¬Good B s890 := packet B s890 (inflate [69,60,44,28,39,68,60,46,28,69,53,15,0,3,28,66,3,46,7,68,53,45,46,68,10,0,5,66,43,18,15,67,18,15,3,53,67,53,66,53,47,15,67,53,0,45,15,3,46,7,66,46,68,45,46,43,28,66,47,66,47,46,67,53,0,47,0,46,43,28,7,60,44,39,13]) (by decide +kernel)
theorem p888 : ¬Good B s888 := divide B s888 54 (by decide) p889 p890
def s891 := no s887 (single 49)
def s892 := yes B s891 54
theorem p892 : ¬Good B s892 := packet B s892 (inflate [66,18,67,46,44,69,44,66,44,7,5,60,46,15,67,60,28,68,47,45,46,67,46,28,60,15,18,13]) (by decide +kernel)
def s893 := no s891 (single 54)
theorem p893 : ¬Good B s893 := packet B s893 (inflate [66,18,66,53,66,46,67,53,0,46,39,7,68,53,46,67,47,53,66,47,46,7,39,18,15,13,68,53,67,45,43,67,45,43,66,43,28,53,46,44,68,53,44,39,66,46,66,53,0,46,66,53,0,46,44,39,15,7,66,28,67,46,66,47,7,39,67,46,0,7,0,53,39,28,15,18,13,60]) (by decide +kernel)
theorem p891 : ¬Good B s891 := divide B s891 54 (by decide) p892 p893
theorem p887 : ¬Good B s887 := divide B s887 49 (by decide) p888 p891
theorem p885 : ¬Good B s885 := divide B s885 25 (by decide) p886 p887
theorem p879 : ¬Good B s879 := divide B s879 20 (by decide) p880 p885
theorem p867 : ¬Good B s867 := divide B s867 18 (by decide) p868 p879
theorem p863 : ¬Good B s863 := divide B s863 21 (by decide) p864 p867
theorem p847 : ¬Good B s847 := divide B s847 19 (by decide) p848 p863
def s894 := no s846 (single 41)
def s895 := yes B s894 18
def s896 := yes B s895 59
def s897 := yes B s896 21
theorem p897 : ¬Good B s897 := packet B s897 [0] (by decide +kernel)
def s898 := no s896 (single 21)
def s899 := yes B s898 25
theorem p899 : ¬Good B s899 := packet B s899 (inflate [70,43,7,21,13,15]) (by decide +kernel)
def s900 := no s898 (single 25)
theorem p900 : ¬Good B s900 := packet B s900 (inflate [71,54,53,46,45,66,44,43,21,13,70,43,55,66,43,18,15,39,21,69,44,10,39,21,68,43,66,54,50,46,68,43,53,50,66,43,66,43,55,68,43,0,55,54,53,50,10,67,44,43,66,44,66,43,10,55,66,45,66,43,18,66,43,0,18,0,10,55,50,47,39,21,15,13,7]) (by decide +kernel)
theorem p898 : ¬Good B s898 := divide B s898 25 (by decide) p899 p900
theorem p896 : ¬Good B s896 := divide B s896 21 (by decide) p897 p898
def s901 := no s895 (single 59)
def s902 := yes B s901 43
theorem p902 : ¬Good B s902 := packet B s902 (inflate [68,7,13,15,71,55,53,66,53,67,55,53,46,45,50,54,22,13,71,18,15,55,39,50,22,67,10,55,69,10,55,39,22,68,46,0,21,54,68,47,45,10,68,46,45,18,66,53,66,53,0,46,45,66,45,0,21,5,66,20,0,47,0,21,18,66,45,0,18,10,55,54,39,22,50,15,13,7,26]) (by decide +kernel)
def s903 := no s901 (single 43)
def s904 := yes B s903 21
def s905 := yes B s904 49
theorem p905 : ¬Good B s905 := packet B s905 (inflate [69,7,45,67,28,7,67,46,45,13,10,39,26]) (by decide +kernel)
def s906 := no s904 (single 49)
def s907 := yes B s906 6
theorem p907 : ¬Good B s907 := packet B s907 (inflate [70,26,20,12,55,69,55,28,12,66,43,66,12,10,45,26,46,13]) (by decide +kernel)
def s908 := no s906 (single 6)
def s909 := yes B s908 12
theorem p909 : ¬Good B s909 := packet B s909 (inflate [67,28,68,46,10,28,68,15,46,28,68,43,28,15,55,47,39,26]) (by decide +kernel)
def s910 := no s908 (single 12)
theorem p910 : ¬Good B s910 := packet B s910 (inflate [68,5,0,43,47,67,12,46,68,20,12,0,10,66,12,0,10,5,67,20,12,0,10,67,20,12,0,10,5,47,55,66,5,66,55,66,28,12,10,67,5,12,66,5,66,5,0,28,12,45,66,12,0,5,66,5,0,45,43,66,12,0,45,10,55,47,46,39,26,15]) (by decide +kernel)
theorem p908 : ¬Good B s908 := divide B s908 12 (by decide) p909 p910
theorem p906 : ¬Good B s906 := divide B s906 6 (by decide) p907 p908
theorem p904 : ¬Good B s904 := divide B s904 49 (by decide) p905 p906
def s911 := no s903 (single 21)
def s912 := yes B s911 49
def s913 := yes B s912 20
theorem p913 : ¬Good B s913 := packet B s913 (inflate [69,10,7,67,45,47,67,28,7,66,55,66,47,45,13,10,46,39,26]) (by decide +kernel)
def s914 := no s912 (single 20)
theorem p914 : ¬Good B s914 := packet B s914 (inflate [68,46,0,5,47,13,67,39,7,68,28,12,68,28,12,66,46,66,46,66,46,28,12,55,47,7,39,67,5,46,68,20,12,55,68,54,0,12,0,10,47,45,46,69,20,12,0,10,47,66,47,5,55,67,5,10,67,12,0,5,45,66,45,0,5,0,10,55,47,46,7,39,13,43,26]) (by decide +kernel)
theorem p912 : ¬Good B s912 := divide B s912 20 (by decide) p913 p914
def s915 := no s911 (single 49)
def s916 := yes B s915 6
theorem p916 : ¬Good B s916 := packet B s916 (inflate [68,21,13,43,68,28,46,54,67,21,54,67,28,46,68,12,39,66,55,54,53,67,47,45,66,28,54,46,21,13,43,26]) (by decide +kernel)
def s917 := no s915 (single 6)
def s918 := yes B s917 12
theorem p918 : ¬Good B s918 := packet B s918 (inflate [66,43,71,54,47,46,28,39,67,28,54,68,28,15,47,66,28,67,28,18,66,46,0,18,55,47,54,39,21,43,26]) (by decide +kernel)
def s919 := no s917 (single 12)
theorem p919 : ¬Good B s919 := packet B s919 (inflate [69,28,10,46,67,28,46,68,10,0,43,28,55,68,54,28,10,66,28,66,43,0,10,55,47,46,39,15,26,70,53,55,0,46,39,54,69,53,55,0,46,39,54,66,39,43,15,26,21]) (by decide +kernel)
theorem p917 : ¬Good B s917 := divide B s917 12 (by decide) p918 p919
theorem p915 : ¬Good B s915 := divide B s915 6 (by decide) p916 p917
theorem p911 : ¬Good B s911 := divide B s911 49 (by decide) p912 p915
theorem p903 : ¬Good B s903 := divide B s903 21 (by decide) p904 p911
theorem p901 : ¬Good B s901 := divide B s901 43 (by decide) p902 p903
theorem p895 : ¬Good B s895 := divide B s895 59 (by decide) p896 p901
def s920 := no s894 (single 18)
def s921 := yes B s920 20
def s922 := yes B s921 45
theorem p922 : ¬Good B s922 := packet B s922 (inflate [71,26,20,7,55,39,72,44,43,13,55,26,28,20,69,13,20,15,55,69,13,20,15,67,13,15,68,10,0,3,44,28,66,13,67,18,13,28,15,20,55,39,26,7,50,60]) (by decide +kernel)
def s923 := no s921 (single 45)
def s924 := yes B s923 59
theorem p924 : ¬Good B s924 := packet B s924 (inflate [68,20,45,13,67,3,39,0,13,7]) (by decide +kernel)
def s925 := no s923 (single 59)
def s926 := yes B s925 19
theorem p926 : ¬Good B s926 := packet B s926 (inflate [70,50,10,66,50,43,13,44,67,15,13,67,55,10,68,55,44,10,69,28,10,0,43,44,13,67,13,66,13,0,44,43,47,67,43,44,67,47,44,13,10,55,15,50,39,7,26]) (by decide +kernel)
def s927 := no s925 (single 19)
def s928 := yes B s927 25
theorem p928 : ¬Good B s928 := packet B s928 (inflate [69,50,66,50,43,7,55,44,66,7,68,44,0,3,47,55,68,3,55,44,69,47,43,44,66,47,0,3,66,3,66,3,0,43,47,44,7,55,15,50,45,13]) (by decide +kernel)
def s929 := no s927 (single 25)
def s930 := yes B s929 6
theorem p930 : ¬Good B s930 := packet B s930 (inflate [68,50,44,28,69,54,44,50,28,66,28,0,10,67,10,66,47,44,43,66,55,67,43,0,10,55,44,28,50,45,13]) (by decide +kernel)
def s931 := no s929 (single 6)
theorem p931 : ¬Good B s931 := packet B s931 (inflate [70,12,0,22,54,44,50,28,66,55,68,43,0,18,44,28,66,3,67,3,44,28,55,50,39,66,45,0,55,66,15,66,28,66,28,15,45,67,15,28,67,15,28,66,15,0,10,45,39,55,50,13]) (by decide +kernel)
theorem p929 : ¬Good B s929 := divide B s929 6 (by decide) p930 p931
theorem p927 : ¬Good B s927 := divide B s927 25 (by decide) p928 p929
theorem p925 : ¬Good B s925 := divide B s925 19 (by decide) p926 p927
theorem p923 : ¬Good B s923 := divide B s923 59 (by decide) p924 p925
theorem p921 : ¬Good B s921 := divide B s921 45 (by decide) p922 p923
def s932 := no s920 (single 20)
def s933 := yes B s932 59
def s934 := yes B s933 45
theorem p934 : ¬Good B s934 := packet B s934 (inflate [70,13,26,55,39,7,72,43,20,13,55,26,18,53,70,50,20,13,15,55,70,13,50,18,15,68,20,18,53,67,3,53,66,3,66,43,0,10,66,20,0,10,3,53,13,67,44,43,66,43,67,44,43,20,13,68,20,13,53,50,18,15,55,39,26,7,22]) (by decide +kernel)
def s935 := no s933 (single 45)
def s936 := yes B s935 54
theorem p936 : ¬Good B s936 := packet B s936 (inflate [68,7,45,13,68,44,26,18,69,44,18,15,7,66,20,66,44,66,44,66,44,0,20,3,7,67,44,66,50,66,50,44,7,26,68,43,44,66,50,66,3,0,47,44,7,26,20,18,15,45,13,22]) (by decide +kernel)
def s937 := no s935 (single 54)
def s938 := yes B s937 6
theorem p938 : ¬Good B s938 := packet B s938 (inflate [68,20,10,45,68,53,44,67,44,53,67,44,10,67,50,26,66,26,66,26,53,44,18,45,20,13,22]) (by decide +kernel)
def s939 := no s937 (single 6)
theorem p939 : ¬Good B s939 := packet B s939 (inflate [67,26,39,67,53,44,69,20,18,44,53,67,44,3,67,20,3,66,3,66,20,53,44,18,39,26,22,68,44,22,15,66,39,68,50,66,47,44,66,44,10,15,39,22,26,66,39,68,50,66,53,44,15,45,66,15,67,18,15,53,66,15,67,18,15,53,67,18,15,0,10,45,39,26,22,20,13]) (by decide +kernel)
theorem p937 : ¬Good B s937 := divide B s937 6 (by decide) p938 p939
theorem p935 : ¬Good B s935 := divide B s935 54 (by decide) p936 p937
theorem p933 : ¬Good B s933 := divide B s933 45 (by decide) p934 p935
def s940 := no s932 (single 59)
def s941 := yes B s940 43
def s942 := yes B s941 19
theorem p942 : ¬Good B s942 := packet B s942 (inflate [71,54,53,46,26,22,13,67,13,15,67,10,55,69,46,22,50,13,68,50,22,39,67,46,66,47,0,10,66,46,22,50,39,13,55,15,26,7]) (by decide +kernel)
def s943 := no s941 (single 19)
def s944 := yes B s943 25
theorem p944 : ¬Good B s944 := packet B s944 (inflate [70,54,53,22,7,55,67,46,15,66,46,67,50,7,67,22,45,68,22,50,45,7,46,15,55,13]) (by decide +kernel)
def s945 := no s943 (single 25)
theorem p945 : ¬Good B s945 := packet B s945 (inflate [68,50,22,18,69,3,22,45,46,67,7,66,18,66,45,66,22,18,7,46,15,50,13,68,46,45,67,45,46,67,45,46,66,46,18,50,22,13,66,39,67,3,39,67,3,39,66,54,18,50,22,68,28,22,39,66,39,46,67,15,0,18,22,67,15,22,46,50,13,7,55]) (by decide +kernel)
theorem p943 : ¬Good B s943 := divide B s943 25 (by decide) p944 p945
theorem p941 : ¬Good B s941 := divide B s941 19 (by decide) p942 p943
def s946 := no s940 (single 43)
def s947 := yes B s946 45
def s948 := yes B s947 21
theorem p948 : ¬Good B s948 := packet B s948 (inflate [71,26,13,50,28,20,55,69,26,20,39,55,67,13,15,67,20,67,47,0,20,66,47,66,28,20,13,26,15,39,55,50,7]) (by decide +kernel)
def s949 := no s947 (single 21)
theorem p949 : ¬Good B s949 := packet B s949 (inflate [67,26,43,69,26,20,43,66,43,66,20,67,53,47,66,47,0,13,5,66,28,66,28,13,20,43,26,7,39,55,66,43,66,55,67,43,0,18,55,26,20,67,13,55,66,13,66,53,66,13,0,43,15,67,43,39,0,18,66,15,13,20,55,26,7,50]) (by decide +kernel)
theorem p947 : ¬Good B s947 := divide B s947 21 (by decide) p948 p949
def s950 := no s946 (single 45)
def s951 := yes B s950 19
def s952 := yes B s951 6
theorem p952 : ¬Good B s952 := packet B s952 (inflate [67,10,55,68,54,26,53,69,10,47,13,67,45,66,45,50,13,67,10,0,50,13,55,53,26,43,22]) (by decide +kernel)
def s953 := no s951 (single 6)
theorem p953 : ¬Good B s953 := packet B s953 (inflate [66,50,70,47,45,13,15,69,13,47,66,13,10,39,15,55,50,26,66,15,69,47,45,0,5,13,43,69,53,0,5,47,66,47,0,13,10,43,39,55,69,47,39,18,43,68,47,0,53,43,39,55,66,54,66,10,55,66,54,0,5,66,10,55,0,43,15,13,50,26,22]) (by decide +kernel)
theorem p951 : ¬Good B s951 := divide B s951 6 (by decide) p952 p953
def s954 := no s950 (single 19)
def s955 := yes B s954 21
theorem p955 : ¬Good B s955 := packet B s955 (inflate [67,13,45,69,12,28,7,26,66,26,66,7,68,28,26,7,45,15,13,50,67,28,68,47,28,66,47,0,26,10,50,45,13,67,53,50,66,28,67,28,50,39,26,69,47,45,15,50,67,15,66,15,0,45,39,50,26,13,7,55]) (by decide +kernel)
def s956 := no s954 (single 21)
def s957 := yes B s956 25
theorem p957 : ¬Good B s957 := packet B s957 (inflate [66,43,66,53,67,47,7,68,12,47,0,50,7,53,43,55,66,43,69,28,0,53,47,66,47,7,45,43,55,69,47,0,53,45,43,66,45,66,45,0,43,15,7,55,50,13]) (by decide +kernel)
def s958 := no s956 (single 25)
def s959 := yes B s958 49
theorem p959 : ¬Good B s959 := packet B s959 (inflate [67,45,13,67,7,5,66,28,66,47,66,47,28,66,28,7,13,45,43,69,47,0,10,45,43,13,68,47,0,28,43,39,66,43,66,43,0,45,39,13,7,55]) (by decide +kernel)
def s960 := no s958 (single 49)
theorem p960 : ¬Good B s960 := packet B s960 (inflate [68,12,7,43,66,43,18,67,45,43,67,45,43,18,66,45,0,18,66,45,0,18,0,43,15,7,13,68,45,43,66,43,0,28,18,13,66,43,66,43,39,66,39,0,28,18,66,15,13,7,55]) (by decide +kernel)
theorem p958 : ¬Good B s958 := divide B s958 49 (by decide) p959 p960
theorem p956 : ¬Good B s956 := divide B s956 25 (by decide) p957 p958
theorem p954 : ¬Good B s954 := divide B s954 21 (by decide) p955 p956
theorem p950 : ¬Good B s950 := divide B s950 19 (by decide) p951 p954
theorem p946 : ¬Good B s946 := divide B s946 45 (by decide) p947 p950
theorem p940 : ¬Good B s940 := divide B s940 43 (by decide) p941 p946
theorem p932 : ¬Good B s932 := divide B s932 59 (by decide) p933 p940
theorem p920 : ¬Good B s920 := divide B s920 20 (by decide) p921 p932
theorem p894 : ¬Good B s894 := divide B s894 18 (by decide) p895 p920
theorem p846 : ¬Good B s846 := divide B s846 41 (by decide) p847 p894
theorem p816 : ¬Good B s816 := divide B s816 13 (by decide) p817 p846
theorem p794 : ¬Good B s794 := divide B s794 57 (by decide) p795 p816
theorem p770 : ¬Good B s770 := divide B s770 51 (by decide) p771 p794
theorem p664 : ¬Good B s664 := divide B s664 50 (by decide) p665 p770
theorem p634 : ¬Good B s634 := divide B s634 29 (by decide) p635 p664
theorem p556 : ¬Good B s556 := divide B s556 22 (by decide) p557 p634
def s961 := no s555 0x800001000000000
theorem g961_0 : stable s961 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g961_2 : stable s961 CM.m2 := CM.t2 _ (by decide +kernel)
def g961 : List {m // stable s961 m} := [⟨CM.m0,g961_0⟩,⟨CM.m2,g961_2⟩]
def s962 := yes B s961 38
def s963 := yes B s962 51
def s964 := yes B s963 45
theorem p964 : ¬Good B s964 := packet B s964 (inflate [77,44,43,42,28,26,7,58,53,30,23,22,21]) (by decide +kernel)
def s965 := no s963 (single 45)
def s966 := yes B s965 20
theorem p966 : ¬Good B s966 := packet B s966 (inflate [72,26,66,26,66,26,67,7,26,23,20,19,28,30,14,58,45,42]) (by decide +kernel)
def s967 := no s965 (single 20)
def s968 := yes B s967 22
theorem p968 : ¬Good B s968 := packet B s968 (inflate [77,28,13,12,54,42,26,22,53,58,45,14,30]) (by decide +kernel)
def s969 := no s967 (single 22)
def s970 := yes B s969 29
theorem p970 : ¬Good B s970 := packet B s970 (inflate [74,12,7,20,58,53,45,44,19,42]) (by decide +kernel)
def s971 := no s969 (single 29)
def s972 := yes B s971 41
theorem p972 : ¬Good B s972 := packet B s972 (inflate [75,51,45,28,26,19,13,54,53,14,22]) (by decide +kernel)
def s973 := no s971 (single 41)
def s974 := yes B s973 21
theorem p974 : ¬Good B s974 := packet B s974 (inflate [71,28,20,70,26,20,13,7,67,10,28,12,53,44,14,19,58,45]) (by decide +kernel)
def s975 := no s973 (single 21)
def s976 := yes B s975 13
theorem p976 : ¬Good B s976 := packet B s976 (inflate [69,43,44,53,69,43,69,54,50,7,43,66,43,28,20,53,45,44,19,58]) (by decide +kernel)
def s977 := no s975 (single 13)
def s978 := yes B s977 44
theorem p978 : ¬Good B s978 := packet B s978 (inflate [72,54,53,43,26,7,58,71,54,28,7,67,12,7,51,26,58,53,19,44]) (by decide +kernel)
def s979 := no s977 (single 44)
def s980 := yes B s979 57
theorem p980 : ¬Good B s980 := packet B s980 (inflate [70,28,20,13,68,28,13,66,12,51,20,44,53,19]) (by decide +kernel)
def s981 := no s979 (single 57)
def s982 := yes B s981 18
theorem p982 : ¬Good B s982 := packet B s982 (inflate [67,44,43,70,50,26,15,13,54,68,12,7,43,69,28,26,12,43,66,43,67,50,66,28,12,66,12,0,7,5,43,26,13,54,44,53]) (by decide +kernel)
def s983 := no s981 (single 18)
def s984 := yes B s983 43
theorem p984 : ¬Good B s984 := packet B s984 (inflate [71,28,26,20,15,13,7,71,51,26,13,7,28,20,67,28,20,68,15,7,67,15,7,67,15,7,28,26,20,13,54,53]) (by decide +kernel)
def s985 := no s983 (single 43)
theorem p985 : ¬Good B s985 := packet B s985 (inflate [70,20,13,7,28,26,69,28,26,20,7,43,67,51,43,66,43,66,43,67,51,43,26,13,54,68,12,7,54,66,51,67,5,54,67,5,54,51,7,43,69,13,7,54,43,67,12,54,67,12,7,66,7,54,43,28,26,20,53]) (by decide +kernel)
theorem p983 : ¬Good B s983 := divide B s983 43 (by decide) p984 p985
theorem p981 : ¬Good B s981 := divide B s981 18 (by decide) p982 p983
theorem p979 : ¬Good B s979 := divide B s979 57 (by decide) p980 p981
theorem p977 : ¬Good B s977 := divide B s977 44 (by decide) p978 p979
theorem p975 : ¬Good B s975 := divide B s975 13 (by decide) p976 p977
theorem p973 : ¬Good B s973 := divide B s973 21 (by decide) p974 p975
theorem p971 : ¬Good B s971 := divide B s971 41 (by decide) p972 p973
theorem p969 : ¬Good B s969 := divide B s969 29 (by decide) p970 p971
theorem p967 : ¬Good B s967 := divide B s967 22 (by decide) p968 p969
theorem p965 : ¬Good B s965 := divide B s965 20 (by decide) p966 p967
theorem p963 : ¬Good B s963 := divide B s963 45 (by decide) p964 p965
def s986 := no s962 (single 51)
def s987 := yes B s986 20
def s988 := yes B s987 45
theorem p988 : ¬Good B s988 := packet B s988 (inflate [72,26,66,26,66,26,67,7,26,15,14,13,30,28,20,58,51,50]) (by decide +kernel)
def s989 := no s987 (single 45)
def s990 := yes B s989 57
theorem p990 : ¬Good B s990 := packet B s990 (inflate [77,42,22,66,42,66,47,66,47,42,22,12,23,15,30,28,19,13,51,45,20,14]) (by decide +kernel)
def s991 := no s989 (single 57)
def s992 := yes B s991 13
theorem p992 : ¬Good B s992 := packet B s992 (inflate [72,54,44,66,44,69,12,7,68,18,7,0,53,26,54,51,44,23,19,45,50,42,28,20]) (by decide +kernel)
def s993 := no s991 (single 13)
def s994 := yes B s993 19
theorem p994 : ¬Good B s994 := packet B s994 (inflate [71,54,44,66,44,69,22,7,54,45,70,10,7,0,43,26,54,45,44,15,13,51,50,42,30]) (by decide +kernel)
def s995 := no s993 (single 19)
def s996 := yes B s995 44
theorem p996 : ¬Good B s996 := packet B s996 (inflate [73,54,44,42,15,70,19,15,54,44,42,26,30,28,51,50]) (by decide +kernel)
def s997 := no s995 (single 44)
def s998 := yes B s997 50
theorem p998 : ¬Good B s998 := packet B s998 (inflate [72,54,50,44,23,66,13,68,13,0,12,54,50,44,26,30,28,42]) (by decide +kernel)
def s999 := no s997 (single 50)
def s1000 := yes B s999 41
theorem p1000 : ¬Good B s1000 := packet B s1000 (inflate [70,15,50,68,26,22,66,12,68,53,22,12,5,67,5,0,26,22,18,15,50,19,30,28,13]) (by decide +kernel)
def s1001 := no s999 (single 41)
def s1002 := yes B s1001 49
theorem p1002 : ¬Good B s1002 := packet B s1002 (inflate [70,23,12,67,26,12,67,22,12,68,43,22,12,3,67,3,0,26,12,10,23,13,30,28,19]) (by decide +kernel)
def s1003 := no s1001 (single 49)
def s1004 := yes B s1003 12
theorem p1004 : ¬Good B s1004 := packet B s1004 (inflate [70,12,54,44,30,66,23,66,23,67,26,23,67,26,23,54,44,30,19,28]) (by decide +kernel)
def s1005 := no s1003 (single 12)
def s1006 := yes B s1005 18
theorem p1006 : ¬Good B s1006 := packet B s1006 (inflate [67,15,68,26,54,15,66,15,67,26,15,54,44,28,30]) (by decide +kernel)
def s1007 := no s1005 (single 18)
def s1008 := yes B s1007 27
theorem p1008 : ¬Good B s1008 := packet B s1008 (inflate [68,23,15,7,68,43,66,43,66,10,0,3,0,43,23,7,54,15,30]) (by decide +kernel)
def s1009 := no s1007 (single 27)
theorem p1009 : ¬Good B s1009 := packet B s1009 (inflate [68,53,66,53,66,18,0,5,0,53,15,7,44,23,67,54,44,68,43,54,44,23,67,22,23,66,23,66,12,66,22,0,10,23,54,44,26,68,43,54,44,67,12,66,12,54,44,26,66,54,67,54,53,7,67,43,7,66,43,0,7,54,44,67,18,0,7,54,66,10,0,7,0,54,44,26,23,15,30]) (by decide +kernel)
theorem p1007 : ¬Good B s1007 := divide B s1007 27 (by decide) p1008 p1009
theorem p1005 : ¬Good B s1005 := divide B s1005 18 (by decide) p1006 p1007
theorem p1003 : ¬Good B s1003 := divide B s1003 12 (by decide) p1004 p1005
theorem p1001 : ¬Good B s1001 := divide B s1001 49 (by decide) p1002 p1003
theorem p999 : ¬Good B s999 := divide B s999 41 (by decide) p1000 p1001
theorem p997 : ¬Good B s997 := divide B s997 50 (by decide) p998 p999
theorem p995 : ¬Good B s995 := divide B s995 44 (by decide) p996 p997
theorem p993 : ¬Good B s993 := divide B s993 19 (by decide) p994 p995
theorem p991 : ¬Good B s991 := divide B s991 13 (by decide) p992 p993
theorem p989 : ¬Good B s989 := divide B s989 57 (by decide) p990 p991
theorem p987 : ¬Good B s987 := divide B s987 45 (by decide) p988 p989
def s1010 := no s986 (single 20)
def s1011 := yes B s1010 22
def s1012 := yes B s1011 13
theorem p1012 : ¬Good B s1012 := packet B s1012 (inflate [72,45,53,44,28,20,50,58]) (by decide +kernel)
def s1013 := no s1011 (single 13)
def s1014 := yes B s1013 29
theorem p1014 : ¬Good B s1014 := packet B s1014 (inflate [75,53,28,13,46,44,58,51,50,45,20]) (by decide +kernel)
def s1015 := no s1013 (single 29)
def s1016 := yes B s1015 45
theorem p1016 : ¬Good B s1016 := packet B s1016 (inflate [72,26,67,26,22,67,26,22,0,12,53,44,13,28,20,58,51,50]) (by decide +kernel)
def s1017 := no s1015 (single 45)
def s1018 := yes B s1017 57
theorem p1018 : ¬Good B s1018 := packet B s1018 (inflate [70,12,66,19,0,12,5,51,20,45,13]) (by decide +kernel)
def s1019 := no s1017 (single 57)
def s1020 := yes B s1019 12
theorem p1020 : ¬Good B s1020 := packet B s1020 (inflate [70,20,51,67,42,26,54,44,28,50]) (by decide +kernel)
def s1021 := no s1019 (single 12)
def s1022 := yes B s1021 44
theorem p1022 : ¬Good B s1022 := packet B s1022 (inflate [73,15,42,26,12,28,66,43,67,43,67,42,0,18,12,54,28,26,22,44,51,50]) (by decide +kernel)
def s1023 := no s1021 (single 44)
def s1024 := yes B s1023 50
theorem p1024 : ¬Good B s1024 := packet B s1024 (inflate [69,22,53,42,54,67,22,54,66,53,44,28]) (by decide +kernel)
def s1025 := no s1023 (single 50)
def s1026 := yes B s1025 49
theorem p1026 : ¬Good B s1026 := packet B s1026 (inflate [70,43,42,26,44,22,66,22,66,19,66,22,0,12,44,28,20]) (by decide +kernel)
def s1027 := no s1025 (single 49)
def s1028 := yes B s1027 19
theorem p1028 : ¬Good B s1028 := packet B s1028 (inflate [70,15,5,54,53,22,69,15,53,22,54,67,15,43,67,26,15,68,43,26,53,22,54,44,42]) (by decide +kernel)
def s1029 := no s1027 (single 19)
theorem p1029 : ¬Good B s1029 := packet B s1029 (inflate [69,19,44,42,69,19,5,53,15,68,19,53,15,68,19,0,43,15,53,44,42,22,54,66,19,69,15,26,53,22,67,26,15,67,53,15,67,15,53,26,22,19,54,68,26,22,42,68,15,42,26,19,67,19,12,67,19,66,19,12,42,66,5,66,42,26,22,54,53,44,28]) (by decide +kernel)
theorem p1027 : ¬Good B s1027 := divide B s1027 19 (by decide) p1028 p1029
theorem p1025 : ¬Good B s1025 := divide B s1025 49 (by decide) p1026 p1027
theorem p1023 : ¬Good B s1023 := divide B s1023 50 (by decide) p1024 p1025
theorem p1021 : ¬Good B s1021 := divide B s1021 44 (by decide) p1022 p1023
theorem p1019 : ¬Good B s1019 := divide B s1019 12 (by decide) p1020 p1021
theorem p1017 : ¬Good B s1017 := divide B s1017 57 (by decide) p1018 p1019
theorem p1015 : ¬Good B s1015 := divide B s1015 45 (by decide) p1016 p1017
theorem p1013 : ¬Good B s1013 := divide B s1013 29 (by decide) p1014 p1015
theorem p1011 : ¬Good B s1011 := divide B s1011 13 (by decide) p1012 p1013
def s1030 := no s1010 (single 22)
def s1031 := yes B s1030 29
def s1032 := yes B s1031 18
theorem p1032 : ¬Good B s1032 := packet B s1032 (inflate [74,12,7,5,53,45,50,42,44,58]) (by decide +kernel)
def s1033 := no s1031 (single 18)
def s1034 := yes B s1033 19
theorem p1034 : ¬Good B s1034 := packet B s1034 (inflate [75,14,5,7,53,51,46,50,44,58,42]) (by decide +kernel)
def s1035 := no s1033 (single 19)
def s1036 := yes B s1035 41
theorem p1036 : ¬Good B s1036 := packet B s1036 (inflate [70,45,13,53,28,51]) (by decide +kernel)
def s1037 := no s1035 (single 41)
def s1038 := yes B s1037 45
theorem p1038 : ¬Good B s1038 := packet B s1038 (inflate [73,13,5,7,68,55,0,12,7,5,28,53,44,58,51,50]) (by decide +kernel)
def s1039 := no s1037 (single 45)
def s1040 := yes B s1039 50
theorem p1040 : ¬Good B s1040 := packet B s1040 (inflate [72,5,43,50,0,12,7,58,45,44]) (by decide +kernel)
def s1041 := no s1039 (single 50)
theorem p1041 : ¬Good B s1041 := packet B s1041 (inflate [68,13,66,53,68,53,28,14,13,58,50,45,72,12,5,7,55,53,58,50,66,28,67,13,0,12,28,70,22,18,7,43,28,67,14,28,68,5,43,28,68,43,18,66,15,5,28,14,7,13,66,43,66,43,66,12,55,28,68,55,14,7,67,43,0,12,7,66,55,14,28,13,53,50,58,45,44]) (by decide +kernel)
theorem p1039 : ¬Good B s1039 := divide B s1039 50 (by decide) p1040 p1041
theorem p1037 : ¬Good B s1037 := divide B s1037 45 (by decide) p1038 p1039
theorem p1035 : ¬Good B s1035 := divide B s1035 41 (by decide) p1036 p1037
theorem p1033 : ¬Good B s1033 := divide B s1033 19 (by decide) p1034 p1035
theorem p1031 : ¬Good B s1031 := divide B s1031 18 (by decide) p1032 p1033
def s1042 := no s1030 (single 29)
def s1043 := yes B s1042 45
def s1044 := yes B s1043 21
theorem p1044 : ¬Good B s1044 := packet B s1044 (inflate [73,53,19,67,7,15,66,7,0,12,53,44,13,28,20,58,51,50]) (by decide +kernel)
def s1045 := no s1043 (single 21)
theorem p1045 : ¬Good B s1045 := packet B s1045 (inflate [71,13,5,43,68,13,51,0,12,5,53,44,28,20,72,5,42,7,67,7,5,53,58,44,28,20,70,43,14,69,55,19,14,0,12,44,28,13,53,20,71,55,54,53,0,5,44,13,66,53,67,26,0,5,13,66,13,53,44,28,20,58,51,50]) (by decide +kernel)
theorem p1043 : ¬Good B s1043 := divide B s1043 21 (by decide) p1044 p1045
def s1046 := no s1042 (single 45)
def s1047 := yes B s1046 50
def s1048 := yes B s1047 41
theorem p1048 : ¬Good B s1048 := packet B s1048 (inflate [71,45,13,53,28,20,22]) (by decide +kernel)
def s1049 := no s1047 (single 41)
def s1050 := yes B s1049 57
theorem p1050 : ¬Good B s1050 := packet B s1050 (inflate [72,53,28,13,44,45,22,20]) (by decide +kernel)
def s1051 := no s1049 (single 57)
def s1052 := yes B s1051 43
theorem p1052 : ¬Good B s1052 := packet B s1052 (inflate [69,13,67,26,28,69,53,28,26,14,13,54,20,22,45]) (by decide +kernel)
def s1053 := no s1051 (single 43)
def s1054 := yes B s1053 44
theorem p1054 : ¬Good B s1054 := packet B s1054 (inflate [67,5,67,50,7,69,7,5,14,12,67,5,7,67,5,7,54,50,28,26,22]) (by decide +kernel)
def s1055 := no s1053 (single 44)
def s1056 := yes B s1055 21
theorem p1056 : ¬Good B s1056 := packet B s1056 (inflate [71,7,26,15,14,13,50,68,7,50,13,68,7,50,13,66,13,12,28,20]) (by decide +kernel)
def s1057 := no s1055 (single 21)
def s1058 := yes B s1057 19
theorem p1058 : ¬Good B s1058 := packet B s1058 (inflate [70,43,7,54,53,50,68,15,13,7,69,43,26,53,50,67,10,26,67,43,26,5,68,15,0,10,26,66,26,0,7,5,53,50,13,54,14]) (by decide +kernel)
def s1059 := no s1057 (single 19)
theorem p1059 : ¬Good B s1059 := packet B s1059 (inflate [70,19,7,53,50,43,69,43,14,53,68,53,43,50,66,5,67,19,0,5,53,50,14,7,54,13,66,19,68,12,53,50,67,53,43,66,12,66,53,50,26,19,54,66,26,66,19,66,15,66,26,19,14,7,67,12,7,67,19,50,66,5,66,12,0,50,26,14,54,53,13,28]) (by decide +kernel)
theorem p1057 : ¬Good B s1057 := divide B s1057 19 (by decide) p1058 p1059
theorem p1055 : ¬Good B s1055 := divide B s1055 21 (by decide) p1056 p1057
theorem p1053 : ¬Good B s1053 := divide B s1053 44 (by decide) p1054 p1055
theorem p1051 : ¬Good B s1051 := divide B s1051 43 (by decide) p1052 p1053
theorem p1049 : ¬Good B s1049 := divide B s1049 57 (by decide) p1050 p1051
theorem p1047 : ¬Good B s1047 := divide B s1047 41 (by decide) p1048 p1049
def s1060 := no s1046 (single 50)
def s1061 := yes B s1060 57
def s1062 := yes B s1061 13
theorem p1062 : ¬Good B s1062 := packet B s1062 (inflate [72,45,22,53,44,28,19,20]) (by decide +kernel)
def s1063 := no s1061 (single 13)
def s1064 := yes B s1063 18
theorem p1064 : ¬Good B s1064 := packet B s1064 (inflate [71,5,53,45,44,22,13]) (by decide +kernel)
def s1065 := no s1063 (single 18)
def s1066 := yes B s1065 19
theorem p1066 : ¬Good B s1066 := packet B s1066 (inflate [70,5,53,44,13,22]) (by decide +kernel)
def s1067 := no s1065 (single 19)
def s1068 := yes B s1067 12
theorem p1068 : ¬Good B s1068 := packet B s1068 (inflate [69,28,53,44,22]) (by decide +kernel)
def s1069 := no s1067 (single 12)
theorem p1069 : ¬Good B s1069 := packet B s1069 (inflate [70,12,55,53,44,22,67,42,0,12,28,68,54,53,15,67,42,66,42,18,66,42,66,42,18,5,15,68,18,5,15,67,18,66,18,5,66,5,54,15,55,53,28,67,42,15,68,18,5,15,67,18,66,18,5,66,5,43,15,42,28,66,15,66,55,42,66,5,66,55,42,28,53,44,22,45]) (by decide +kernel)
theorem p1067 : ¬Good B s1067 := divide B s1067 12 (by decide) p1068 p1069
theorem p1065 : ¬Good B s1065 := divide B s1065 19 (by decide) p1066 p1067
theorem p1063 : ¬Good B s1063 := divide B s1063 18 (by decide) p1064 p1065
theorem p1061 : ¬Good B s1061 := divide B s1061 13 (by decide) p1062 p1063
def s1070 := no s1060 (single 57)
def s1071 := yes B s1070 13
def s1072 := yes B s1071 19
theorem p1072 : ¬Good B s1072 := packet B s1072 (inflate [72,43,22,54,53,50,44,42]) (by decide +kernel)
def s1073 := no s1071 (single 19)
theorem p1073 : ¬Good B s1073 := packet B s1073 (inflate [70,53,50,28,19,67,28,12,70,12,53,22,45,28,19,68,22,7,43,66,12,66,45,66,43,66,45,28,22,54,53,66,43,66,45,68,45,43,54,22,53,68,26,66,15,13,7,45,66,26,67,7,45,43,22,67,7,0,12,45,67,43,0,54,45,22,53,28,19,50,44,42]) (by decide +kernel)
theorem p1071 : ¬Good B s1071 := divide B s1071 19 (by decide) p1072 p1073
def s1074 := no s1070 (single 13)
def s1075 := yes B s1074 19
theorem p1075 : ¬Good B s1075 := packet B s1075 (inflate [72,50,15,5,54,53,13,22,67,50,69,15,54,53,50,22,13,68,19,53,69,7,45,66,45,19,53,15,13,50,70,45,0,19,5,53,43,13,68,43,54,53,67,19,67,43,26,66,26,19,54,66,54,66,54,0,43,15,5,53,13,50,22,44,42]) (by decide +kernel)
def s1076 := no s1074 (single 19)
def s1077 := yes B s1076 41
theorem p1077 : ¬Good B s1077 := packet B s1077 (inflate [67,12,70,12,53,50,45,28,19,69,50,28,5,15,66,5,67,50,28,66,15,66,45,28,5,54,53,66,15,69,45,15,54,50,53,66,26,68,26,5,66,5,50,45,15,67,5,45,67,5,0,54,45,50,53,28,19,22,13]) (by decide +kernel)
def s1078 := no s1076 (single 41)
def s1079 := yes B s1078 18
theorem p1079 : ¬Good B s1079 := packet B s1079 (inflate [66,22,66,45,66,45,69,15,53,45,54,50,22,13,67,28,50,69,28,53,54,50,22,67,15,67,15,12,45,50,66,43,66,12,66,12,5,45,66,45,67,53,45,54,67,53,45,5,50,22,13,44]) (by decide +kernel)
def s1080 := no s1078 (single 18)
def s1081 := yes B s1080 12
theorem p1081 : ¬Good B s1081 := packet B s1081 (inflate [70,45,26,66,12,53,50,28,44,67,50,28,68,43,50,53,67,43,12,67,26,43,66,54,53,50,28,44,22]) (by decide +kernel)
def s1082 := no s1080 (single 12)
def s1083 := yes B s1082 21
theorem p1083 : ¬Good B s1083 := packet B s1083 (inflate [69,12,28,50,44,66,28,66,7,67,53,15,28,50,66,28,67,7,53,67,26,0,7,15,66,12,53,28,50,44,45]) (by decide +kernel)
def s1084 := no s1082 (single 21)
theorem p1084 : ¬Good B s1084 := packet B s1084 (inflate [69,3,26,67,26,5,66,5,55,53,28,66,15,66,54,53,66,15,66,54,53,28,50,45,67,12,28,0,50,67,55,0,5,53,67,47,0,26,0,5,43,66,12,0,5,53,28,67,15,53,66,15,0,53,28,50,45,44]) (by decide +kernel)
theorem p1082 : ¬Good B s1082 := divide B s1082 21 (by decide) p1083 p1084
theorem p1080 : ¬Good B s1080 := divide B s1080 12 (by decide) p1081 p1082
theorem p1078 : ¬Good B s1078 := divide B s1078 18 (by decide) p1079 p1080
theorem p1076 : ¬Good B s1076 := divide B s1076 41 (by decide) p1077 p1078
theorem p1074 : ¬Good B s1074 := divide B s1074 19 (by decide) p1075 p1076
theorem p1070 : ¬Good B s1070 := divide B s1070 13 (by decide) p1071 p1074
theorem p1060 : ¬Good B s1060 := divide B s1060 57 (by decide) p1061 p1070
theorem p1046 : ¬Good B s1046 := divide B s1046 50 (by decide) p1047 p1060
theorem p1042 : ¬Good B s1042 := divide B s1042 45 (by decide) p1043 p1046
theorem p1030 : ¬Good B s1030 := divide B s1030 29 (by decide) p1031 p1042
theorem p1010 : ¬Good B s1010 := divide B s1010 22 (by decide) p1011 p1030
theorem p986 : ¬Good B s986 := divide B s986 20 (by decide) p987 p1010
theorem p962 : ¬Good B s962 := divide B s962 51 (by decide) p963 p986
def s1085 := no s961 0x200004000000000
theorem g1085_0 : stable s1085 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g1085_2 : stable s1085 CM.m2 := CM.t2 _ (by decide +kernel)
def g1085 : List {m // stable s1085 m} := [⟨CM.m0,g1085_0⟩,⟨CM.m2,g1085_2⟩]
def s1086 := yes B s1085 41
def s1087 := yes B s1086 29
def s1088 := yes B s1087 51
theorem p1088 : ¬Good B s1088 := packet B s1088 (inflate [78,28,26,19,46,23,21,15,5,55,45,7,53,47]) (by decide +kernel)
def s1089 := no s1087 (single 51)
def s1090 := yes B s1089 50
theorem p1090 : ¬Good B s1090 := packet B s1090 (inflate [73,13,53,28,20,5,47,7,45]) (by decide +kernel)
def s1091 := no s1089 (single 50)
def s1092 := yes B s1091 19
theorem p1092 : ¬Good B s1092 := packet B s1092 (inflate [76,54,50,45,23,21,15,5,47,7,53,55]) (by decide +kernel)
def s1093 := no s1091 (single 19)
def s1094 := yes B s1093 44
theorem p1094 : ¬Good B s1094 := packet B s1094 (inflate [72,28,66,54,0,28,21,53,50,23,19,7,55]) (by decide +kernel)
def s1095 := no s1093 (single 44)
def s1096 := yes B s1095 54
theorem p1096 : ¬Good B s1096 := packet B s1096 [0] (by decide +kernel)
def s1097 := no s1095 (single 54)
def s1098 := yes B s1097 46
theorem p1098 : ¬Good B s1098 := packet B s1098 (inflate [69,23,68,13,7,50,66,23,21,5,28,19,53]) (by decide +kernel)
def s1099 := no s1097 (single 46)
def s1100 := yes B s1099 52
theorem p1100 : ¬Good B s1100 := packet B s1100 (inflate [69,13,28,19,7]) (by decide +kernel)
def s1101 := no s1099 (single 52)
def s1102 := yes B s1101 6
theorem p1102 : ¬Good B s1102 := packet B s1102 (inflate [68,54,50,67,12,68,13,54,18,66,13,12,50,46,28,19]) (by decide +kernel)
def s1103 := no s1101 (single 6)
def s1104 := yes B s1103 18
theorem p1104 : ¬Good B s1104 := packet B s1104 (inflate [69,28,12,54,68,54,50,67,54,0,12,50,28,15,13,5]) (by decide +kernel)
def s1105 := no s1103 (single 18)
theorem p1105 : ¬Good B s1105 := packet B s1105 (inflate [67,23,21,67,13,50,68,21,54,67,54,21,13,50,23,15,67,12,23,67,54,0,12,23,66,46,66,54,0,12,66,54,46,23,18,50,66,26,67,21,46,66,21,12,66,26,66,12,0,18,54,50,23,67,21,23,66,46,66,23,21,66,23,0,18,15,50,13,5,28]) (by decide +kernel)
theorem p1103 : ¬Good B s1103 := divide B s1103 18 (by decide) p1104 p1105
theorem p1101 : ¬Good B s1101 := divide B s1101 6 (by decide) p1102 p1103
theorem p1099 : ¬Good B s1099 := divide B s1099 52 (by decide) p1100 p1101
theorem p1097 : ¬Good B s1097 := divide B s1097 46 (by decide) p1098 p1099
theorem p1095 : ¬Good B s1095 := divide B s1095 54 (by decide) p1096 p1097
theorem p1093 : ¬Good B s1093 := divide B s1093 44 (by decide) p1094 p1095
theorem p1091 : ¬Good B s1091 := divide B s1091 19 (by decide) p1092 p1093
theorem p1089 : ¬Good B s1089 := divide B s1089 50 (by decide) p1090 p1091
theorem p1087 : ¬Good B s1087 := divide B s1087 51 (by decide) p1088 p1089
def s1106 := no s1086 (single 29)
def s1107 := yes B s1106 50
def s1108 := yes B s1107 25
theorem p1108 : ¬Good B s1108 := packet B s1108 [0] (by decide +kernel)
def s1109 := no s1107 (single 25)
def s1110 := yes B s1109 44
theorem p1110 : ¬Good B s1110 := packet B s1110 (inflate [76,5,47,20,15,66,5,53,54,23,18,28,7,21,22]) (by decide +kernel)
def s1111 := no s1109 (single 44)
def s1112 := yes B s1111 20
theorem p1112 : ¬Good B s1112 := packet B s1112 (inflate [75,53,12,52,46,22,18,71,53,66,52,50,12,54,22,66,14,67,54,22,0,5,52,13,46,18,15,7,20,47,28]) (by decide +kernel)
def s1113 := no s1111 (single 20)
def s1114 := yes B s1113 21
theorem p1114 : ¬Good B s1114 := packet B s1114 (inflate [72,12,0,5,20,15,13,7,47,28]) (by decide +kernel)
def s1115 := no s1113 (single 21)
def s1116 := yes B s1115 27
theorem p1116 : ¬Good B s1116 := packet B s1116 (inflate [69,13,53,47,7]) (by decide +kernel)
def s1117 := no s1115 (single 27)
def s1118 := yes B s1117 46
theorem p1118 : ¬Good B s1118 := packet B s1118 (inflate [70,7,5,54,20,53]) (by decide +kernel)
def s1119 := no s1117 (single 46)
theorem p1119 : ¬Good B s1119 := packet B s1119 (inflate [72,14,13,66,13,12,46,54,18,53,20,71,43,23,19,66,52,67,19,0,14,52,46,67,46,14,5,13,15,20,18,69,44,12,66,50,0,12,66,50,0,19,66,50,0,23,15,66,50,0,19,0,44,0,15,12,46,54,20,18,69,12,66,12,0,55,23,54,20,18,0,13,5,53,7]) (by decide +kernel)
theorem p1117 : ¬Good B s1117 := divide B s1117 46 (by decide) p1118 p1119
theorem p1115 : ¬Good B s1115 := divide B s1115 27 (by decide) p1116 p1117
theorem p1113 : ¬Good B s1113 := divide B s1113 21 (by decide) p1114 p1115
theorem p1111 : ¬Good B s1111 := divide B s1111 20 (by decide) p1112 p1113
theorem p1109 : ¬Good B s1109 := divide B s1109 44 (by decide) p1110 p1111
theorem p1107 : ¬Good B s1107 := divide B s1107 25 (by decide) p1108 p1109
def s1120 := no s1106 (single 50)
def s1121 := yes B s1120 51
def s1122 := yes B s1121 52
theorem p1122 : ¬Good B s1122 := packet B s1122 (inflate [77,5,23,21,66,19,0,5,45,46,18,15,28,22,14,7,47,26]) (by decide +kernel)
def s1123 := no s1121 (single 52)
def s1124 := yes B s1123 20
theorem p1124 : ¬Good B s1124 := packet B s1124 (inflate [76,43,0,23,0,20,0,19,0,13,0,10,0,3,0,22,12,0,5,66,43,0,23,0,19,0,13,66,12,10,0,3,0,22,0,5,66,12,0,5,0,22,20,18,55,15,7,46,14,45,28,47,26]) (by decide +kernel)
def s1125 := no s1123 (single 20)
def s1126 := yes B s1125 21
theorem p1126 : ¬Good B s1126 := packet B s1126 (inflate [69,28,68,13,46,55,68,46,19,68,5,23,67,43,0,23,0,20,66,43,0,23,0,20,18,0,13,0,10,0,3,66,18,19,12,67,19,0,13,12,5,14,46,15,55,28,7,45,26,47]) (by decide +kernel)
def s1127 := no s1125 (single 21)
def s1128 := yes B s1127 25
theorem p1128 : ¬Good B s1128 := packet B s1128 [0] (by decide +kernel)
def s1129 := no s1127 (single 25)
def s1130 := yes B s1129 46
theorem p1130 : ¬Good B s1130 := packet B s1130 (inflate [69,7,5,23,67,54,12,68,5,19,7,67,19,12,67,19,12,66,46,67,19,12,55,7,5,54,23,28,14]) (by decide +kernel)
def s1131 := no s1129 (single 46)
def s1132 := yes B s1131 44
theorem p1132 : ¬Good B s1132 := packet B s1132 (inflate [67,28,14,68,28,18,68,15,55,54,68,43,19,67,19,15,5,18,66,5,67,5,19,66,19,66,15,5,54,18,55,28,14,23,7]) (by decide +kernel)
def s1133 := no s1131 (single 44)
theorem p1133 : ¬Good B s1133 := packet B s1133 (inflate [66,14,68,55,67,55,54,18,46,14,28,69,15,54,23,55,68,5,23,66,20,67,5,54,66,54,20,23,18,55,28,67,15,46,67,5,46,66,20,67,19,20,66,13,5,46,18,28,66,54,66,5,66,54,66,54,43,18,28,66,15,66,5,66,43,66,15,5,18,67,43,0,19,18,0,5,46,28,23,55,14,7]) (by decide +kernel)
theorem p1131 : ¬Good B s1131 := divide B s1131 44 (by decide) p1132 p1133
theorem p1129 : ¬Good B s1129 := divide B s1129 46 (by decide) p1130 p1131
theorem p1127 : ¬Good B s1127 := divide B s1127 25 (by decide) p1128 p1129
theorem p1125 : ¬Good B s1125 := divide B s1125 21 (by decide) p1126 p1127
theorem p1123 : ¬Good B s1123 := divide B s1123 20 (by decide) p1124 p1125
theorem p1121 : ¬Good B s1121 := divide B s1121 52 (by decide) p1122 p1123
def s1134 := no s1120 (single 51)
def s1135 := yes B s1134 19
def s1136 := yes B s1135 13
theorem p1136 : ¬Good B s1136 := packet B s1136 (inflate [74,5,45,7,54,47,23,69,28,23,66,50,68,50,45,67,50,45,28,15,67,44,43,66,44,0,28,5,66,5,50,22,23,54,7,47,26,21,55,53]) (by decide +kernel)
def s1137 := no s1135 (single 13)
def s1138 := yes B s1137 52
theorem p1138 : ¬Good B s1138 := packet B s1138 (inflate [69,43,26,22,13,68,22,47,26,68,5,68,50,46,0,28,55,67,28,46,68,3,0,28,66,44,0,28,18,55,46,43,22,68,28,46,67,50,0,28,66,50,0,44,0,28,21,46,43,22,5,47,26,15,13,7]) (by decide +kernel)
def s1139 := no s1137 (single 52)
def s1140 := yes B s1139 54
theorem p1140 : ¬Good B s1140 := packet B s1140 (inflate [66,26,71,7,21,46,15,5,71,50,47,46,21,18,15,68,43,46,21,70,50,28,66,28,0,50,47,46,21,15,7,5,26,22,13]) (by decide +kernel)
def s1141 := no s1139 (single 54)
def s1142 := yes B s1141 20
theorem p1142 : ¬Good B s1142 := packet B s1142 (inflate [67,28,68,28,13,67,28,13,54,46,68,46,43,28,67,3,67,50,46,66,50,66,50,46,43,54,28,68,3,0,54,43,67,10,0,5,43,28,50,66,45,67,43,45,28,67,54,45,66,10,0,5,66,10,0,5,54,66,43,0,5,0,54,45,28,50,46,13,15,7,47,26]) (by decide +kernel)
def s1143 := no s1141 (single 20)
def s1144 := yes B s1143 6
theorem p1144 : ¬Good B s1144 := packet B s1144 (inflate [69,46,66,45,28,13,47,26,71,28,47,44,13,43,26,66,46,68,28,47,43,67,28,50,67,47,0,28,50,67,28,50,66,44,47,46,43,13,26,54,22]) (by decide +kernel)
def s1145 := no s1143 (single 6)
def s1146 := yes B s1145 12
theorem p1146 : ¬Good B s1146 := packet B s1146 (inflate [68,23,22,54,69,18,12,44,28,69,43,66,23,19,12,68,43,0,19,15,12,50,28,47,67,50,0,23,28,66,50,67,18,50,43,66,43,66,50,66,44,0,50,43,28,23,47,22,54,26]) (by decide +kernel)
def s1147 := no s1145 (single 12)
def s1148 := yes B s1147 21
theorem p1148 : ¬Good B s1148 := packet B s1148 (inflate [67,28,26,67,45,67,10,28,67,19,66,12,10,66,10,5,28,50,66,46,66,46,28,67,43,23,66,54,46,66,23,0,10,0,46,28,66,23,0,46,0,28,5,50,45,26,15,47]) (by decide +kernel)
def s1149 := no s1147 (single 21)
def s1150 := yes B s1149 46
theorem p1150 : ¬Good B s1150 := packet B s1150 (inflate [66,5,67,28,66,15,66,15,12,0,10,0,3,0,19,66,10,28,50,67,28,23,66,46,66,46,28,66,15,0,28,23,50,5,54,26]) (by decide +kernel)
def s1151 := no s1149 (single 46)
theorem p1151 : ¬Good B s1151 := packet B s1151 (inflate [68,19,66,19,0,18,44,66,10,0,44,28,43,67,44,0,28,66,28,0,23,46,43,67,44,0,28,43,66,46,0,43,15,50,54,26,68,44,0,28,43,26,68,28,0,23,43,66,46,0,23,54,26,15,5]) (by decide +kernel)
theorem p1149 : ¬Good B s1149 := divide B s1149 46 (by decide) p1150 p1151
theorem p1147 : ¬Good B s1147 := divide B s1147 21 (by decide) p1148 p1149
theorem p1145 : ¬Good B s1145 := divide B s1145 12 (by decide) p1146 p1147
theorem p1143 : ¬Good B s1143 := divide B s1143 6 (by decide) p1144 p1145
theorem p1141 : ¬Good B s1141 := divide B s1141 20 (by decide) p1142 p1143
theorem p1139 : ¬Good B s1139 := divide B s1139 54 (by decide) p1140 p1141
theorem p1137 : ¬Good B s1137 := divide B s1137 52 (by decide) p1138 p1139
theorem p1135 : ¬Good B s1135 := divide B s1135 13 (by decide) p1136 p1137
def s1152 := no s1134 (single 19)
def s1153 := yes B s1152 12
def s1154 := yes B s1153 25
theorem p1154 : ¬Good B s1154 := packet B s1154 (inflate [73,21,12,47,22,68,28,14,47,69,14,66,14,12,7,47,22,21,19,54,23,53,55]) (by decide +kernel)
def s1155 := no s1153 (single 25)
def s1156 := yes B s1155 54
theorem p1156 : ¬Good B s1156 := packet B s1156 (inflate [71,50,47,67,43,14,67,44,43,21,12,7,68,50,47,67,46,45,14,7,69,44,7,0,50,14,12,67,14,12,68,14,12,7,50,47,21,19,22,18,28]) (by decide +kernel)
def s1157 := no s1155 (single 54)
def s1158 := yes B s1157 27
theorem p1158 : ¬Good B s1158 := packet B s1158 (inflate [67,19,70,46,43,14,7,47,69,50,43,47,68,14,0,50,7,47,23,22,21,54,53]) (by decide +kernel)
def s1159 := no s1157 (single 27)
def s1160 := yes B s1159 52
theorem p1160 : ¬Good B s1160 := packet B s1160 (inflate [71,14,44,7,47,22,69,14,67,14,43,23,7,47,22,19,18]) (by decide +kernel)
def s1161 := no s1159 (single 52)
def s1162 := yes B s1161 21
theorem p1162 : ¬Good B s1162 := packet B s1162 (inflate [68,45,66,45,44,7,47,69,44,14,50,0,23,7,66,45,68,18,50,68,44,18,50,45,67,44,50,67,3,46,0,44,66,54,0,44,0,18,50,45,23,12,7,47,19]) (by decide +kernel)
def s1163 := no s1161 (single 21)
def s1164 := yes B s1163 17
theorem p1164 : ¬Good B s1164 := packet B s1164 (inflate [70,44,7,66,44,43,54,14,12,70,43,14,19,12,7,68,14,0,5,47,0,19,68,43,0,21,47,66,47,0,21,19,14,12,7,54,23]) (by decide +kernel)
def s1165 := no s1163 (single 17)
theorem p1165 : ¬Good B s1165 := packet B s1165 (inflate [67,23,69,12,43,23,7,47,19,67,21,12,68,14,50,66,50,66,50,45,43,66,50,66,12,0,50,43,21,7,47,68,50,66,14,0,50,45,7,47,0,21,19,54]) (by decide +kernel)
theorem p1163 : ¬Good B s1163 := divide B s1163 17 (by decide) p1164 p1165
theorem p1161 : ¬Good B s1161 := divide B s1161 21 (by decide) p1162 p1163
theorem p1159 : ¬Good B s1159 := divide B s1159 52 (by decide) p1160 p1161
theorem p1157 : ¬Good B s1157 := divide B s1157 27 (by decide) p1158 p1159
theorem p1155 : ¬Good B s1155 := divide B s1155 54 (by decide) p1156 p1157
theorem p1153 : ¬Good B s1153 := divide B s1153 25 (by decide) p1154 p1155
def s1166 := no s1152 (single 12)
def s1167 := yes B s1166 13
def s1168 := yes B s1167 25
theorem p1168 : ¬Good B s1168 := packet B s1168 (inflate [71,19,54,67,12,66,12,67,22,19,66,19,12,7,47,54,45,21,23,53,55]) (by decide +kernel)
def s1169 := no s1167 (single 25)
def s1170 := yes B s1169 27
theorem p1170 : ¬Good B s1170 := packet B s1170 (inflate [73,45,66,50,22,7,54,47,23,21,53,55]) (by decide +kernel)
def s1171 := no s1169 (single 27)
theorem p1171 : ¬Good B s1171 := packet B s1171 (inflate [71,43,22,15,68,50,45,67,50,45,23,22,19,7,47,18,68,7,69,7,50,47,22,21,45,18,66,45,66,45,66,45,66,45,21,7,23,70,23,19,66,54,0,19,50,7,45,47,69,44,50,47,45,68,7,45,66,45,22,47,23,21,18,55,53]) (by decide +kernel)
theorem p1169 : ¬Good B s1169 := divide B s1169 27 (by decide) p1170 p1171
theorem p1167 : ¬Good B s1167 := divide B s1167 25 (by decide) p1168 p1169
def s1172 := no s1166 (single 13)
def s1173 := yes B s1172 25
def s1174 := yes B s1173 52
theorem p1174 : ¬Good B s1174 := packet B s1174 (inflate [68,22,46,19,69,5,55,23,7,67,7,5,70,5,55,23,22,7,66,47,68,43,28,22,66,47,7,5,45,19,46,15]) (by decide +kernel)
def s1175 := no s1173 (single 52)
def s1176 := yes B s1175 54
theorem p1176 : ¬Good B s1176 := packet B s1176 (inflate [70,19,15,12,68,28,19,68,7,19,66,19,12,22,21,15,5,46,45]) (by decide +kernel)
def s1177 := no s1175 (single 54)
def s1178 := yes B s1177 44
theorem p1178 : ¬Good B s1178 := packet B s1178 (inflate [67,43,22,69,54,19,15,7,66,19,68,19,15,7,66,19,67,50,19,7,54,22,21,23]) (by decide +kernel)
def s1179 := no s1177 (single 44)
theorem p1179 : ¬Good B s1179 := packet B s1179 (inflate [67,15,7,69,54,50,28,19,68,54,28,19,67,50,19,15,47,46,68,12,54,47,68,50,47,46,68,22,0,12,54,50,67,22,54,66,15,0,54,47,46,23,19,67,12,67,44,15,47,46,68,15,22,7,67,19,54,66,47,0,22,15,46,23,5,21]) (by decide +kernel)
theorem p1177 : ¬Good B s1177 := divide B s1177 44 (by decide) p1178 p1179
theorem p1175 : ¬Good B s1175 := divide B s1175 54 (by decide) p1176 p1177
theorem p1173 : ¬Good B s1173 := divide B s1173 52 (by decide) p1174 p1175
def s1180 := no s1172 (single 25)
def s1181 := yes B s1180 27
def s1182 := yes B s1181 54
theorem p1182 : ¬Good B s1182 := packet B s1182 (inflate [67,46,21,69,50,7,21,66,45,68,5,50,7,67,47,18,66,19,0,18,66,47,7,5,45,21,46,22,15]) (by decide +kernel)
def s1183 := no s1181 (single 54)
def s1184 := yes B s1183 52
theorem p1184 : ¬Good B s1184 := packet B s1184 (inflate [66,3,70,47,45,43,22,46,67,5,66,5,3,22,66,50,67,3,0,5,43,22,68,3,0,5,43,66,43,0,19,0,5,45,22,46,47,7,15]) (by decide +kernel)
def s1185 := no s1183 (single 52)
theorem p1185 : ¬Good B s1185 := packet B s1185 (inflate [67,3,50,70,3,54,50,7,68,43,50,7,67,50,7,46,45,15,47,69,19,50,7,67,19,46,67,23,50,66,50,46,7,45,47,68,3,66,45,5,46,50,66,5,66,19,66,19,0,7,5,50,23,66,19,66,50,67,50,46,45,54,66,44,0,19,67,50,23,66,54,45,15,7,47,22,21]) (by decide +kernel)
theorem p1183 : ¬Good B s1183 := divide B s1183 52 (by decide) p1184 p1185
theorem p1181 : ¬Good B s1181 := divide B s1181 54 (by decide) p1182 p1183
def s1186 := no s1180 (single 27)
def s1187 := yes B s1186 44
def s1188 := yes B s1187 54
theorem p1188 : ¬Good B s1188 := packet B s1188 (inflate [68,7,5,68,7,5,66,19,66,44,66,44,19,66,15,5,7,50,21,18,22]) (by decide +kernel)
def s1189 := no s1187 (single 54)
def s1190 := yes B s1189 21
theorem p1190 : ¬Good B s1190 := packet B s1190 (inflate [66,53,67,23,19,68,12,53,15,66,15,66,23,66,12,66,12,23,15,53,19,50,7]) (by decide +kernel)
def s1191 := no s1189 (single 21)
def s1192 := yes B s1191 20
theorem p1192 : ¬Good B s1192 := packet B s1192 (inflate [68,23,19,7,67,19,54,67,10,53,68,10,0,3,53,54,19,66,47,66,53,66,5,0,53,47,54,67,47,23,66,23,0,18,54,19,15,7,50]) (by decide +kernel)
def s1193 := no s1191 (single 20)
theorem p1193 : ¬Good B s1193 := packet B s1193 (inflate [67,43,66,7,5,66,12,66,7,5,53,67,43,7,66,54,53,18,50,66,43,0,19,68,43,12,66,43,5,44,66,53,66,43,0,53,44,19,7,66,43,0,18,66,19,66,19,0,5,0,18,15,7,67,19,7,66,7,54,53,50,23]) (by decide +kernel)
theorem p1191 : ¬Good B s1191 := divide B s1191 20 (by decide) p1192 p1193
theorem p1189 : ¬Good B s1189 := divide B s1189 21 (by decide) p1190 p1191
theorem p1187 : ¬Good B s1187 := divide B s1187 54 (by decide) p1188 p1189
def s1194 := no s1186 (single 44)
def s1195 := yes B s1194 52
theorem p1195 : ¬Good B s1195 := packet B s1195 (inflate [68,7,5,22,68,50,18,68,50,0,46,23,18,3,68,50,18,46,68,15,50,0,46,23,7,5,22,19,67,43,22,70,55,44,43,22,46,68,43,46,22,18,19,68,18,22,19,68,43,22,0,19,55,66,46,5,67,43,0,5,22,0,19,18,15,7,47]) (by decide +kernel)
def s1196 := no s1194 (single 52)
def s1197 := yes B s1196 54
theorem p1197 : ¬Good B s1197 := packet B s1197 (inflate [67,12,46,67,7,46,5,67,47,67,21,50,66,50,0,47,46,19,22,67,21,66,21,0,15,46,22,5,18]) (by decide +kernel)
def s1198 := no s1196 (single 54)
def s1199 := yes B s1198 20
theorem p1199 : ¬Good B s1199 := packet B s1199 (inflate [67,54,50,66,46,68,12,54,46,67,54,12,66,54,46,7,50,19,69,12,43,66,23,0,12,0,18,15,7,50,68,15,0,12,43,7,66,10,66,22,0,12,43,66,43,7,19,67,12,0,54,0,18,19,66,19,0,15,7,50,46,47]) (by decide +kernel)
def s1200 := no s1198 (single 20)
theorem p1200 : ¬Good B s1200 := packet B s1200 (inflate [67,12,19,68,12,46,19,67,50,0,12,0,5,0,19,15,7,47,67,50,66,50,5,54,66,23,0,5,66,50,0,23,54,19,67,15,0,12,54,66,46,0,23,19,0,18,0,5,47,22]) (by decide +kernel)
theorem p1198 : ¬Good B s1198 := divide B s1198 20 (by decide) p1199 p1200
theorem p1196 : ¬Good B s1196 := divide B s1196 54 (by decide) p1197 p1198
theorem p1194 : ¬Good B s1194 := divide B s1194 52 (by decide) p1195 p1196
theorem p1186 : ¬Good B s1186 := divide B s1186 44 (by decide) p1187 p1194
theorem p1180 : ¬Good B s1180 := divide B s1180 27 (by decide) p1181 p1186
theorem p1172 : ¬Good B s1172 := divide B s1172 25 (by decide) p1173 p1180
theorem p1166 : ¬Good B s1166 := divide B s1166 13 (by decide) p1167 p1172
theorem p1152 : ¬Good B s1152 := divide B s1152 12 (by decide) p1153 p1166
theorem p1134 : ¬Good B s1134 := divide B s1134 19 (by decide) p1135 p1152
theorem p1120 : ¬Good B s1120 := divide B s1120 51 (by decide) p1121 p1134
theorem p1106 : ¬Good B s1106 := divide B s1106 50 (by decide) p1107 p1120
theorem p1086 : ¬Good B s1086 := divide B s1086 29 (by decide) p1087 p1106
def s1201 := no s1085 0x40020000000000
theorem g1201_0 : stable s1201 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g1201_2 : stable s1201 CM.m2 := CM.t2 _ (by decide +kernel)
def g1201 : List {m // stable s1201 m} := [⟨CM.m0,g1201_0⟩,⟨CM.m2,g1201_2⟩]
def s1202 := yes B s1201 42
def s1203 := yes B s1202 22
def s1204 := yes B s1203 51
theorem p1204 : ¬Good B s1204 := packet B s1204 (inflate [69,28,66,28,70,21,10,54,68,22,21,67,21,13,10,67,44,10,67,19,0,10,50,18,67,50,18,66,44,0,18,10,66,15,0,10,5,13,7,54,47,53,28,45,14,46,30,26]) (by decide +kernel)
def s1205 := no s1203 (single 51)
def s1206 := yes B s1205 13
theorem p1206 : ¬Good B s1206 := packet B s1206 (inflate [69,45,20,67,30,53,68,30,7,18,66,30,67,44,12,67,44,12,66,12,67,44,12,7,30,18,45,53,20,50,28,26]) (by decide +kernel)
def s1207 := no s1205 (single 13)
def s1208 := yes B s1207 25
theorem p1208 : ¬Good B s1208 := packet B s1208 (inflate [71,19,20,70,30,15,5,50,20,53,51,13,46,45]) (by decide +kernel)
def s1209 := no s1207 (single 25)
def s1210 := yes B s1209 44
theorem p1210 : ¬Good B s1210 := packet B s1210 (inflate [71,13,7,53,51,70,18,46,7,69,46,44,66,13,66,46,44,18,12,7,53,54,51,28,50,30]) (by decide +kernel)
def s1211 := no s1209 (single 44)
def s1212 := yes B s1211 45
theorem p1212 : ¬Good B s1212 := packet B s1212 (inflate [69,53,20,71,12,7,13,53,51,20,30,50,28]) (by decide +kernel)
def s1213 := no s1211 (single 45)
theorem p1213 : ¬Good B s1213 := packet B s1213 (inflate [67,50,67,44,20,66,44,66,51,0,20,18,50,30,28,66,51,67,7,67,22,21,66,19,0,7,47,53,51,30,68,51,50,20,67,5,53,68,51,10,66,51,5,53,20,67,51,7,69,15,7,51,54,53,68,12,0,5,54,53,68,12,0,18,0,5,54,53,51,20,50,30,28,13]) (by decide +kernel)
theorem p1211 : ¬Good B s1211 := divide B s1211 45 (by decide) p1212 p1213
theorem p1209 : ¬Good B s1209 := divide B s1209 44 (by decide) p1210 p1211
theorem p1207 : ¬Good B s1207 := divide B s1207 25 (by decide) p1208 p1209
theorem p1205 : ¬Good B s1205 := divide B s1205 13 (by decide) p1206 p1207
theorem p1203 : ¬Good B s1203 := divide B s1203 51 (by decide) p1204 p1205
def s1214 := no s1202 (single 22)
def s1215 := yes B s1214 45
def s1216 := yes B s1215 51
theorem p1216 : ¬Good B s1216 := packet B s1216 (inflate [72,28,15,5,68,10,67,10,0,50,22,18,15,69,45,13,66,47,18,67,14,13,0,18,10,22,15,5,28,30,53,21,26,7]) (by decide +kernel)
def s1217 := no s1215 (single 51)
def s1218 := yes B s1217 25
theorem p1218 : ¬Good B s1218 := packet B s1218 (inflate [69,50,20,13,7,68,7,50,20,67,51,20,67,13,5,68,19,54,20,69,54,19,67,19,0,12,54,5,50,20,13,51,7,21,53]) (by decide +kernel)
def s1219 := no s1217 (single 25)
def s1220 := yes B s1219 6
theorem p1220 : ¬Good B s1220 := packet B s1220 (inflate [71,21,51,30,20,53,28]) (by decide +kernel)
def s1221 := no s1219 (single 6)
def s1222 := yes B s1221 27
theorem p1222 : ¬Good B s1222 := packet B s1222 (inflate [69,51,30,14,67,13,5,68,47,66,20,19,5,66,3,0,18,66,47,0,14,0,22,5,30,13,51,53,21]) (by decide +kernel)
def s1223 := no s1221 (single 27)
def s1224 := yes B s1223 52
theorem p1224 : ¬Good B s1224 := packet B s1224 (inflate [66,30,67,5,50,68,51,19,13,68,18,5,66,18,66,18,5,51,13,50,30,20]) (by decide +kernel)
def s1225 := no s1223 (single 52)
def s1226 := yes B s1225 20
theorem p1226 : ¬Good B s1226 := packet B s1226 (inflate [67,30,20,67,30,67,19,67,12,0,18,13,5,15,67,3,66,19,18,66,3,66,19,18,66,18,14,13,15,30,20,51,50]) (by decide +kernel)
def s1227 := no s1225 (single 20)
theorem p1227 : ¬Good B s1227 := packet B s1227 (inflate [66,20,66,5,67,19,51,66,13,5,20,30,68,51,15,5,68,54,51,68,14,13,51,5,15,30,68,15,12,19,69,12,13,15,51,5,66,18,66,15,5,67,19,66,19,0,13,10,12,66,54,0,19,18,66,54,66,15,13,5,51,30,20,50]) (by decide +kernel)
theorem p1225 : ¬Good B s1225 := divide B s1225 20 (by decide) p1226 p1227
theorem p1223 : ¬Good B s1223 := divide B s1223 52 (by decide) p1224 p1225
theorem p1221 : ¬Good B s1221 := divide B s1221 27 (by decide) p1222 p1223
theorem p1219 : ¬Good B s1219 := divide B s1219 6 (by decide) p1220 p1221
theorem p1217 : ¬Good B s1217 := divide B s1217 25 (by decide) p1218 p1219
theorem p1215 : ¬Good B s1215 := divide B s1215 51 (by decide) p1216 p1217
def s1228 := no s1214 (single 45)
def s1229 := yes B s1228 51
def s1230 := yes B s1229 29
theorem p1230 : ¬Good B s1230 := packet B s1230 (inflate [69,47,45,26,67,26,19,70,26,21,47,15,5,69,28,26,20,15,67,28,12,69,26,15,12,20,66,20,67,14,12,68,20,12,28,26,15,5,47,21,19,45,53,7]) (by decide +kernel)
def s1231 := no s1229 (single 29)
def s1232 := yes B s1231 6
theorem p1232 : ¬Good B s1232 := packet B s1232 (inflate [71,19,10,26,45,67,19,45,69,10,22,54,67,22,54,19,45,26,21,14,53]) (by decide +kernel)
def s1233 := no s1231 (single 6)
def s1234 := yes B s1233 25
theorem p1234 : ¬Good B s1234 := packet B s1234 (inflate [68,13,45,14,69,47,15,14,45,66,14,70,47,20,15,54,19,69,12,19,0,5,54,15,14,45,21,53]) (by decide +kernel)
def s1235 := no s1233 (single 25)
def s1236 := yes B s1235 52
theorem p1236 : ¬Good B s1236 := packet B s1236 (inflate [69,45,13,66,5,68,5,3,21,10,68,20,3,10,67,13,10,47,45,28,19,14]) (by decide +kernel)
def s1237 := no s1235 (single 52)
def s1238 := yes B s1237 20
theorem p1238 : ¬Good B s1238 := packet B s1238 (inflate [67,10,28,66,28,68,19,10,68,20,19,15,66,19,66,13,66,13,0,20,19,15,10,47,28,14,45]) (by decide +kernel)
def s1239 := no s1237 (single 20)
theorem p1239 : ¬Good B s1239 := packet B s1239 (inflate [67,47,45,67,19,66,19,18,15,67,18,15,5,66,50,66,15,5,66,15,66,15,5,68,5,54,47,20,19,45,28,69,5,54,19,67,12,19,10,28,69,22,0,15,10,54,67,54,15,5,68,54,47,20,66,12,10,67,22,15,5,19,28,45,14]) (by decide +kernel)
theorem p1237 : ¬Good B s1237 := divide B s1237 20 (by decide) p1238 p1239
theorem p1235 : ¬Good B s1235 := divide B s1235 52 (by decide) p1236 p1237
theorem p1233 : ¬Good B s1233 := divide B s1233 25 (by decide) p1234 p1235
theorem p1231 : ¬Good B s1231 := divide B s1231 6 (by decide) p1232 p1233
theorem p1229 : ¬Good B s1229 := divide B s1229 29 (by decide) p1230 p1231
def s1240 := no s1228 (single 51)
def s1241 := yes B s1240 13
def s1242 := yes B s1241 19
theorem p1242 : ¬Good B s1242 := packet B s1242 (inflate [70,15,50,26,67,5,69,51,0,47,44,15,30,68,47,44,67,22,0,47,0,28,44,30,15,5,50,26,21,7,53]) (by decide +kernel)
def s1243 := no s1241 (single 19)
def s1244 := yes B s1243 27
theorem p1244 : ¬Good B s1244 := packet B s1244 (inflate [66,7,70,30,22,66,22,66,5,47,45,26,66,51,66,26,66,22,51,45,19,21,7,53]) (by decide +kernel)
def s1245 := no s1243 (single 27)
def s1246 := yes B s1245 52
theorem p1246 : ¬Good B s1246 := packet B s1246 (inflate [68,45,19,7,66,19,67,5,30,67,45,30,67,45,0,30,3,66,45,66,21,0,45,30,18,50,19,7,26]) (by decide +kernel)
def s1247 := no s1245 (single 52)
theorem p1247 : ¬Good B s1247 := packet B s1247 (inflate [69,54,51,50,67,19,68,44,50,19,7,54,45,21,67,45,50,66,45,66,50,21,19,68,3,19,45,66,15,66,54,30,68,47,30,15,67,51,66,47,18,54,19,45,50,68,30,0,5,45,19,67,12,45,66,30,66,15,45,5,67,30,66,44,0,18,45,54,19,50,21,7,26]) (by decide +kernel)
theorem p1245 : ¬Good B s1245 := divide B s1245 52 (by decide) p1246 p1247
theorem p1243 : ¬Good B s1243 := divide B s1243 27 (by decide) p1244 p1245
theorem p1241 : ¬Good B s1241 := divide B s1241 19 (by decide) p1242 p1243
def s1248 := no s1240 (single 13)
def s1249 := yes B s1248 19
def s1250 := yes B s1249 29
theorem p1250 : ¬Good B s1250 := packet B s1250 (inflate [69,15,50,67,51,68,47,0,51,44,15,5,50,21,53,7]) (by decide +kernel)
def s1251 := no s1249 (single 29)
def s1252 := yes B s1251 6
theorem p1252 : ¬Good B s1252 := packet B s1252 (inflate [68,28,10,26,71,13,22,45,26,21,67,50,26,68,22,66,13,10,50,26,21,51,54,53]) (by decide +kernel)
def s1253 := no s1251 (single 6)
theorem p1253 : ¬Good B s1253 := packet B s1253 (inflate [67,28,66,5,67,19,47,66,28,66,19,51,10,66,47,66,28,0,51,10,5,50,13,26,67,13,66,15,67,47,66,28,66,54,13,10,15,51,50,26,69,22,28,66,19,0,22,66,28,10,51,50,68,50,66,50,51,66,50,5,54,15,13,26,21,53]) (by decide +kernel)
theorem p1251 : ¬Good B s1251 := divide B s1251 6 (by decide) p1252 p1253
theorem p1249 : ¬Good B s1249 := divide B s1249 29 (by decide) p1250 p1251
def s1254 := no s1248 (single 19)
def s1255 := yes B s1254 25
theorem p1255 : ¬Good B s1255 := packet B s1255 (inflate [67,54,7,69,19,54,7,50,69,19,13,7,68,54,19,7,53,50,21,51,71,50,21,51,54,19,53,68,28,0,5,7,67,30,28,67,30,0,5,50,7,51,19,66,21,69,28,66,54,7,15,50,66,50,67,54,15,7,21,19,51,53,13,45]) (by decide +kernel)
def s1256 := no s1254 (single 25)
def s1257 := yes B s1256 29
theorem p1257 : ¬Good B s1257 := packet B s1257 (inflate [71,50,28,53,45,51,19,68,45,50,68,45,15,50,5,53,66,15,68,28,15,67,5,53,21,50,51,67,50,28,67,53,28,5,66,53,68,54,0,5,28,53,50,51,45,19,7]) (by decide +kernel)
def s1258 := no s1256 (single 29)
def s1259 := yes B s1258 44
theorem p1259 : ¬Good B s1259 := packet B s1259 (inflate [69,54,50,28,7,66,28,66,3,68,5,0,19,54,66,15,10,50,28,66,19,66,53,66,19,66,54,0,19,53,28,50,21,7,51]) (by decide +kernel)
def s1260 := no s1258 (single 44)
theorem p1260 : ¬Good B s1260 := packet B s1260 (inflate [70,22,21,54,53,28,68,19,0,13,0,50,15,28,68,47,13,67,50,54,0,5,53,28,21,7,69,13,28,54,53,69,13,54,53,28,19,68,19,53,28,66,50,67,54,50,0,5,53,0,19,13,7,51]) (by decide +kernel)
theorem p1258 : ¬Good B s1258 := divide B s1258 44 (by decide) p1259 p1260
theorem p1256 : ¬Good B s1256 := divide B s1256 29 (by decide) p1257 p1258
theorem p1254 : ¬Good B s1254 := divide B s1254 25 (by decide) p1255 p1256
theorem p1248 : ¬Good B s1248 := divide B s1248 19 (by decide) p1249 p1254
theorem p1240 : ¬Good B s1240 := divide B s1240 13 (by decide) p1241 p1248
theorem p1228 : ¬Good B s1228 := divide B s1228 51 (by decide) p1229 p1240
theorem p1214 : ¬Good B s1214 := divide B s1214 45 (by decide) p1215 p1228
theorem p1202 : ¬Good B s1202 := divide B s1202 22 (by decide) p1203 p1214
def s1261 := no s1201 0x20040000000000
theorem g1261_0 : stable s1261 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g1261_2 : stable s1261 CM.m2 := CM.t2 _ (by decide +kernel)
def g1261 : List {m // stable s1261 m} := [⟨CM.m0,g1261_0⟩,⟨CM.m2,g1261_2⟩]
def s1262 := yes B s1261 43
def s1263 := yes B s1262 29
def s1264 := yes B s1263 44
theorem p1264 : ¬Good B s1264 := packet B s1264 (inflate [73,15,53,19,52,50,23,7,51]) (by decide +kernel)
def s1265 := no s1263 (single 44)
def s1266 := yes B s1265 19
theorem p1266 : ¬Good B s1266 := packet B s1266 (inflate [71,50,47,23,15,53,7]) (by decide +kernel)
def s1267 := no s1265 (single 19)
def s1268 := yes B s1267 50
theorem p1268 : ¬Good B s1268 := packet B s1268 (inflate [71,53,28,46,70,53,28,26,5,46,15,47,23,7]) (by decide +kernel)
def s1269 := no s1267 (single 50)
theorem p1269 : ¬Good B s1269 := packet B s1269 (inflate [72,23,50,28,53,46,52,19,72,23,13,5,50,47,15,53,67,53,66,53,67,28,67,26,5,15,53,47,46,23,69,21,5,53,66,15,66,28,67,26,5,15,53,50,67,53,47,68,5,53,47,28,67,13,66,10,0,3,0,5,28,53,67,13,53,47,50,46,23,52,19,7]) (by decide +kernel)
theorem p1267 : ¬Good B s1267 := divide B s1267 50 (by decide) p1268 p1269
theorem p1265 : ¬Good B s1265 := divide B s1265 19 (by decide) p1266 p1267
theorem p1263 : ¬Good B s1263 := divide B s1263 44 (by decide) p1264 p1265
def s1270 := no s1262 (single 29)
def s1271 := yes B s1270 44
def s1272 := yes B s1271 50
theorem p1272 : ¬Good B s1272 := packet B s1272 (inflate [73,18,15,28,21,23,22,7,26]) (by decide +kernel)
def s1273 := no s1271 (single 50)
def s1274 := yes B s1273 25
theorem p1274 : ¬Good B s1274 := packet B s1274 (inflate [72,53,50,22,14,7,52,23]) (by decide +kernel)
def s1275 := no s1273 (single 25)
def s1276 := yes B s1275 22
theorem p1276 : ¬Good B s1276 := packet B s1276 (inflate [71,15,13,7,69,53,22,18,7,28,52,14,50]) (by decide +kernel)
def s1277 := no s1275 (single 22)
theorem p1277 : ¬Good B s1277 := packet B s1277 (inflate [68,28,22,52,68,28,22,66,28,68,10,21,28,22,19,14,66,28,66,28,67,15,66,15,66,15,53,28,21,14,22,66,28,66,15,66,3,67,10,15,28,19,14,66,53,0,28,67,28,53,66,13,66,28,53,15,66,15,0,53,66,53,28,19,14,22,52,50,7]) (by decide +kernel)
theorem p1275 : ¬Good B s1275 := divide B s1275 22 (by decide) p1276 p1277
theorem p1273 : ¬Good B s1273 := divide B s1273 25 (by decide) p1274 p1275
theorem p1271 : ¬Good B s1271 := divide B s1271 50 (by decide) p1272 p1273
def s1278 := no s1270 (single 44)
def s1279 := yes B s1278 50
def s1280 := yes B s1279 6
theorem p1280 : ¬Good B s1280 := packet B s1280 (inflate [73,14,13,67,14,13,18,53,22,20,46,28,26]) (by decide +kernel)
def s1281 := no s1279 (single 6)
def s1282 := yes B s1281 25
theorem p1282 : ¬Good B s1282 := packet B s1282 (inflate [71,22,20,0,15,13,53,46,23]) (by decide +kernel)
def s1283 := no s1281 (single 25)
def s1284 := yes B s1283 22
theorem p1284 : ¬Good B s1284 := packet B s1284 (inflate [70,53,47,14,13,46,71,50,22,20,18,67,53,14,67,50,66,22,14,20,18,13,47,46,28]) (by decide +kernel)
def s1285 := no s1283 (single 22)
theorem p1285 : ¬Good B s1285 := packet B s1285 (inflate [68,53,22,15,70,53,21,18,20,66,5,68,5,21,20,18,15,22,28,66,28,68,14,13,68,5,20,13,28,15,47,67,50,53,67,21,53,66,14,0,53,15,13,68,53,66,13,10,66,10,3,50,66,13,66,50,0,5,53,21,20,67,53,66,53,18,20,67,53,20,66,20,15,13,47,28,22,46]) (by decide +kernel)
theorem p1283 : ¬Good B s1283 := divide B s1283 22 (by decide) p1284 p1285
theorem p1281 : ¬Good B s1281 := divide B s1281 25 (by decide) p1282 p1283
theorem p1279 : ¬Good B s1279 := divide B s1279 6 (by decide) p1280 p1281
def s1286 := no s1278 (single 50)
def s1287 := yes B s1286 13
def s1288 := yes B s1287 19
theorem p1288 : ¬Good B s1288 := packet B s1288 (inflate [71,47,21,67,22,66,15,47,21,50,26,23,7,53]) (by decide +kernel)
def s1289 := no s1287 (single 19)
theorem p1289 : ¬Good B s1289 := packet B s1289 (inflate [72,52,47,53,18,50,28,26,67,52,66,47,67,46,21,67,50,21,52,19,7,53,69,47,21,67,52,0,47,21,50,7,53,69,52,19,18,7,68,5,47,66,21,66,46,0,21,47,19,66,52,66,5,47,66,21,0,52,19,66,22,0,47,0,19,18,50,7,53,28,26,23]) (by decide +kernel)
theorem p1287 : ¬Good B s1287 := divide B s1287 19 (by decide) p1288 p1289
def s1290 := no s1286 (single 13)
def s1291 := yes B s1290 19
def s1292 := yes B s1291 6
theorem p1292 : ¬Good B s1292 := packet B s1292 (inflate [69,52,50,26,69,50,22,13,26,46,53]) (by decide +kernel)
def s1293 := no s1291 (single 6)
theorem p1293 : ¬Good B s1293 := packet B s1293 (inflate [69,28,23,67,50,23,66,10,0,5,66,5,23,46,13,15,26,68,46,50,67,10,28,66,28,22,67,15,66,47,46,28,67,28,21,66,28,0,21,46,22,50,23,66,28,68,28,23,22,21,67,21,66,21,10,22,46,67,52,50,66,28,66,52,0,47,50,46,66,21,66,21,50,66,50,0,5,46,23,15,13,26,53]) (by decide +kernel)
theorem p1291 : ¬Good B s1291 := divide B s1291 6 (by decide) p1292 p1293
def s1294 := no s1290 (single 19)
def s1295 := yes B s1294 25
theorem p1295 : ¬Good B s1295 := packet B s1295 (inflate [70,50,53,52,13,46,68,50,66,19,66,21,15,7,52,53,69,22,7,19,53,67,52,19,66,7,67,50,0,7,19,52,53,13,46,23]) (by decide +kernel)
def s1296 := no s1294 (single 25)
def s1297 := yes B s1296 22
theorem p1297 : ¬Good B s1297 := packet B s1297 (inflate [70,22,18,50,53,28,67,52,50,69,53,18,52,50,28,67,53,47,68,22,53,47,28,67,53,50,67,53,47,66,53,0,47,50,28,52,46,13]) (by decide +kernel)
def s1298 := no s1296 (single 22)
theorem p1298 : ¬Good B s1298 := packet B s1298 (inflate [68,28,66,28,22,53,7,66,28,67,13,15,66,50,53,67,47,0,10,0,21,53,66,53,50,28,7,52,68,22,28,53,67,13,15,0,28,66,28,66,28,47,66,21,0,47,22,53,7,67,22,53,66,28,19,66,28,0,13,7,52,46]) (by decide +kernel)
theorem p1296 : ¬Good B s1296 := divide B s1296 22 (by decide) p1297 p1298
theorem p1294 : ¬Good B s1294 := divide B s1294 25 (by decide) p1295 p1296
theorem p1290 : ¬Good B s1290 := divide B s1290 19 (by decide) p1291 p1294
theorem p1286 : ¬Good B s1286 := divide B s1286 13 (by decide) p1287 p1290
theorem p1278 : ¬Good B s1278 := divide B s1278 50 (by decide) p1279 p1286
theorem p1270 : ¬Good B s1270 := divide B s1270 44 (by decide) p1271 p1278
theorem p1262 : ¬Good B s1262 := divide B s1262 29 (by decide) p1263 p1270
def s1299 := no s1261 0x10080000000000
theorem g1299_0 : stable s1299 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g1299_2 : stable s1299 CM.m2 := CM.t2 _ (by decide +kernel)
def g1299 : List {m // stable s1299 m} := [⟨CM.m0,g1299_0⟩,⟨CM.m2,g1299_2⟩]
def s1300 := yes B s1299 44
def s1301 := yes B s1300 22
theorem p1301 : ¬Good B s1301 := packet B s1301 (inflate [68,28,67,28,14,70,10,22,12,28,14,67,22,68,15,0,10,12,7,67,13,12,66,7,18,22,28,14,50,52,51,26,30]) (by decide +kernel)
def s1302 := no s1300 (single 22)
def s1303 := yes B s1302 29
theorem p1303 : ¬Good B s1303 := packet B s1303 (inflate [71,50,26,15,5,21,7,69,19,5,21,7,70,12,5,19,21,66,15,68,26,15,5,67,46,20,66,20,66,20,15,5,19,21,50,7,52,51]) (by decide +kernel)
def s1304 := no s1302 (single 29)
def s1305 := yes B s1304 50
theorem p1305 : ¬Good B s1305 := packet B s1305 (inflate [68,28,7,26,71,50,15,12,28,67,50,15,66,5,28,22,7,26,21]) (by decide +kernel)
def s1306 := no s1304 (single 50)
def s1307 := yes B s1306 20
theorem p1307 : ¬Good B s1307 := packet B s1307 (inflate [69,28,14,7,26,66,50,67,7,67,10,7,28,14,66,28,66,28,66,15,66,15,0,10,28,14,7,50,26,52]) (by decide +kernel)
def s1308 := no s1306 (single 20)
theorem p1308 : ¬Good B s1308 := packet B s1308 (inflate [68,19,0,10,66,28,66,28,14,22,7,26,67,19,50,66,14,67,14,7,50,22,67,14,28,67,50,14,66,50,28,22,67,10,28,66,14,66,15,0,19,0,14,28,50,66,19,0,28,66,19,0,28,14,66,15,0,28,0,14,50,22,7,26,52]) (by decide +kernel)
theorem p1306 : ¬Good B s1306 := divide B s1306 20 (by decide) p1307 p1308
theorem p1304 : ¬Good B s1304 := divide B s1304 50 (by decide) p1305 p1306
theorem p1302 : ¬Good B s1302 := divide B s1302 29 (by decide) p1303 p1304
theorem p1300 : ¬Good B s1300 := divide B s1300 22 (by decide) p1301 p1302
def s1309 := no s1299 0x8100000000000
theorem g1309_0 : stable s1309 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g1309_2 : stable s1309 CM.m2 := CM.t2 _ (by decide +kernel)
def g1309 : List {m // stable s1309 m} := [⟨CM.m0,g1309_0⟩,⟨CM.m2,g1309_2⟩]
def s1310 := yes B s1309 45
def s1311 := yes B s1310 20
theorem p1311 : ¬Good B s1311 := packet B s1311 (inflate [68,7,28,26,68,50,7,70,47,23,7,20,30,68,30,20,7,50,28,26,51]) (by decide +kernel)
def s1312 := no s1310 (single 20)
theorem p1312 : ¬Good B s1312 := packet B s1312 (inflate [69,50,67,20,50,28,51,30,26,69,20,5,67,15,66,15,0,28,20,5,50,51,7,68,22,66,22,28,26,7,67,22,20,67,50,20,66,13,5,7,67,50,22,66,22,0,20,28,66,50,66,50,28,66,47,0,5,0,50,0,28,22,7,26,51,30,23]) (by decide +kernel)
theorem p1310 : ¬Good B s1310 := divide B s1310 20 (by decide) p1311 p1312
def s1313 := no s1309 0x4200000000000
theorem g1313_0 : stable s1313 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g1313_2 : stable s1313 CM.m2 := CM.t2 _ (by decide +kernel)
def g1313 : List {m // stable s1313 m} := [⟨CM.m0,g1313_0⟩,⟨CM.m2,g1313_2⟩]
def s1314 := yes B s1313 46
theorem p1314 : ¬Good B s1314 := packet B s1314 (inflate [71,22,50,13,67,50,13,28,26,14,30,69,50,66,50,21,7,20,19,68,50,28,20,68,26,50,7,67,7,50,66,50,28,20,21,67,50,26,66,19,66,28,26,20,66,22,0,19,21,14,30,23]) (by decide +kernel)
def s1315 := no s1313 0x2400000000000
theorem p1315 : ¬Good B s1315 := packet B s1315 [0] (by decide +kernel)
theorem p1313 : ¬Good B s1313 := symDivide B s1313 46 0x2400000000000 far1 g1313 (by decide +kernel) (by decide) p1314 p1315
theorem p1309 : ¬Good B s1309 := symDivide B s1309 45 0x4200000000000 far1 g1309 (by decide +kernel) (by decide) p1310 p1313
theorem p1299 : ¬Good B s1299 := symDivide B s1299 44 0x8100000000000 far1 g1299 (by decide +kernel) (by decide) p1300 p1309
theorem p1261 : ¬Good B s1261 := symDivide B s1261 43 0x10080000000000 far1 g1261 (by decide +kernel) (by decide) p1262 p1299
theorem p1201 : ¬Good B s1201 := symDivide B s1201 42 0x20040000000000 far1 g1201 (by decide +kernel) (by decide) p1202 p1261
theorem p1085 : ¬Good B s1085 := symDivide B s1085 41 0x40020000000000 far1 g1085 (by decide +kernel) (by decide) p1086 p1201
theorem p961 : ¬Good B s961 := symDivide B s961 38 0x200004000000000 far1 g961 (by decide +kernel) (by decide) p962 p1085
theorem p555 : ¬Good B s555 := symDivide B s555 36 0x800001000000000 far1 g555 (by decide +kernel) (by decide) p556 p961
theorem p1 : ¬Good B s1 := symDivide B s1 34 0x2000000400000000 far1 g1 (by decide +kernel) (by decide) p2 p555
def s1316 := no s0 0x3c3c00
theorem g1316_0 : stable s1316 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g1316_240 : stable s1316 CM.m240 := CM.t240 _ (by decide +kernel)
theorem g1316_577 : stable s1316 CM.m577 := CM.t577 _ (by decide +kernel)
theorem g1316_591 : stable s1316 CM.m591 := CM.t591 _ (by decide +kernel)
theorem g1316_589 : stable s1316 CM.m589 := CM.t589 _ (by decide +kernel)
theorem g1316_579 : stable s1316 CM.m579 := CM.t579 _ (by decide +kernel)
theorem g1316_242 : stable s1316 CM.m242 := CM.t242 _ (by decide +kernel)
theorem g1316_2 : stable s1316 CM.m2 := CM.t2 _ (by decide +kernel)
def g1316 : List {m // stable s1316 m} := [⟨CM.m0,g1316_0⟩,⟨CM.m240,g1316_240⟩,⟨CM.m577,g1316_577⟩,⟨CM.m591,g1316_591⟩,⟨CM.m589,g1316_589⟩,⟨CM.m579,g1316_579⟩,⟨CM.m242,g1316_242⟩,⟨CM.m2,g1316_2⟩]
def s1317 := yes B s1316 34
theorem g1317_0 : stable s1317 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g1317_12 : stable s1317 CM.m12 := CM.t12 _ (by decide +kernel)
def g1317 : List {m // stable s1317 m} := [⟨CM.m0,g1317_0⟩,⟨CM.m12,g1317_12⟩]
def s1318 := yes B s1317 9
def s1319 := yes B s1318 14
def s1320 := yes B s1319 27
theorem p1320 : ¬Good B s1320 := packet B s1320 (inflate [69,51,50,53,67,23,44,69,44,37,50,67,30,70,51,50,37,30,55,66,43,66,43,66,43,67,43,37,30,50,55,44,58,45,23,62,53,46,54]) (by decide +kernel)
def s1321 := no s1319 (single 27)
def s1322 := yes B s1321 52
theorem p1322 : ¬Good B s1322 := packet B s1322 (inflate [70,30,23,18,52,60,70,30,26,18,45,23,71,18,54,45,62,52,68,44,30,52,66,37,66,44,43,66,44,66,37,68,51,37,30,18,67,37,18,66,54,67,37,7,5,67,43,37,66,37,30,18,62,44,26,52,45,23,58,60,46]) (by decide +kernel)
def s1323 := no s1321 (single 52)
def s1324 := yes B s1323 53
theorem p1324 : ¬Good B s1324 := packet B s1324 (inflate [69,44,26,23,60,67,46,23,66,37,66,52,68,51,37,26,67,52,37,44,46,23,60,45]) (by decide +kernel)
def s1325 := no s1323 (single 53)
def s1326 := yes B s1325 45
theorem p1326 : ¬Good B s1326 := packet B s1326 (inflate [69,26,30,18,23,73,43,7,58,37,30,26,5,23,67,37,58,66,37,68,5,66,30,18,55,26,58,23,52,60]) (by decide +kernel)
def s1327 := no s1325 (single 45)
def s1328 := yes B s1327 59
theorem p1328 : ¬Good B s1328 := packet B s1328 (inflate [66,23,71,47,39,18,30,62,37,69,44,62,30,18,67,42,18,66,30,67,3,66,3,30,55,42,67,3,66,47,44,42,66,51,66,44,67,51,44,66,44,0,39,26,55,42,30,18,62,37,23,45]) (by decide +kernel)
def s1329 := no s1327 (single 59)
def s1330 := yes B s1329 61
theorem p1330 : ¬Good B s1330 := packet B s1330 (inflate [66,37,67,51,44,67,45,51,67,5,51,66,5,66,5,52,45,44,37,23]) (by decide +kernel)
def s1331 := no s1329 (single 61)
def s1332 := yes B s1331 44
theorem p1332 : ¬Good B s1332 := packet B s1332 (inflate [68,52,50,58,66,44,68,44,26,5,67,30,26,52,58,23]) (by decide +kernel)
def s1333 := no s1331 (single 44)
theorem p1333 : ¬Good B s1333 := packet B s1333 (inflate [68,44,67,18,47,66,39,5,30,66,30,67,5,50,44,52,58,37,67,44,66,44,0,18,52,58,67,52,0,30,51,66,30,66,5,52,44,66,30,67,39,66,55,0,18,0,5,44,30,42,68,51,30,26,67,55,42,66,42,5,66,26,18,44,52,58,37,23]) (by decide +kernel)
theorem p1331 : ¬Good B s1331 := divide B s1331 44 (by decide) p1332 p1333
theorem p1329 : ¬Good B s1329 := divide B s1329 61 (by decide) p1330 p1331
theorem p1327 : ¬Good B s1327 := divide B s1327 59 (by decide) p1328 p1329
theorem p1325 : ¬Good B s1325 := divide B s1325 45 (by decide) p1326 p1327
theorem p1323 : ¬Good B s1323 := divide B s1323 53 (by decide) p1324 p1325
theorem p1321 : ¬Good B s1321 := divide B s1321 52 (by decide) p1322 p1323
theorem p1319 : ¬Good B s1319 := divide B s1319 27 (by decide) p1320 p1321
def s1334 := no s1318 (single 14)
def s1335 := yes B s1334 44
def s1336 := yes B s1335 49
def s1337 := yes B s1336 22
theorem p1337 : ¬Good B s1337 := packet B s1337 [0] (by decide +kernel)
def s1338 := no s1336 (single 22)
def s1339 := yes B s1338 27
theorem p1339 : ¬Good B s1339 := packet B s1339 [0] (by decide +kernel)
def s1340 := no s1338 (single 27)
def s1341 := yes B s1340 59
theorem p1341 : ¬Good B s1341 := packet B s1341 (inflate [71,5,66,5,46,55,54,53,30,7]) (by decide +kernel)
def s1342 := no s1340 (single 59)
def s1343 := yes B s1342 6
theorem p1343 : ¬Good B s1343 := packet B s1343 (inflate [70,43,54,53,30,44]) (by decide +kernel)
def s1344 := no s1342 (single 6)
def s1345 := yes B s1344 43
theorem p1345 : ¬Good B s1345 := packet B s1345 (inflate [69,5,51,67,62,51,68,46,0,53,51,39,5,54,55,30]) (by decide +kernel)
def s1346 := no s1344 (single 43)
def s1347 := yes B s1346 4
theorem p1347 : ¬Good B s1347 := packet B s1347 (inflate [67,55,51,68,42,0,18,0,3,62,66,18,0,3,66,62,54,43,46,67,47,43,68,47,43,26,53,67,18,0,3,47,66,43,67,43,26,62,54,67,47,43,0,53,51,46,55,30]) (by decide +kernel)
def s1348 := no s1346 (single 4)
theorem p1348 : ¬Good B s1348 := packet B s1348 (inflate [67,39,68,39,37,55,53,43,68,62,58,66,52,51,46,67,52,67,52,47,39,58,67,42,66,47,0,42,39,58,46,43,69,43,42,39,66,42,66,39,55,51,26,68,58,46,43,67,46,26,67,47,0,46,0,37,26,43,55,54,53,30]) (by decide +kernel)
theorem p1346 : ¬Good B s1346 := divide B s1346 4 (by decide) p1347 p1348
theorem p1344 : ¬Good B s1344 := divide B s1344 43 (by decide) p1345 p1346
theorem p1342 : ¬Good B s1342 := divide B s1342 6 (by decide) p1343 p1344
theorem p1340 : ¬Good B s1340 := divide B s1340 59 (by decide) p1341 p1342
theorem p1338 : ¬Good B s1338 := divide B s1338 27 (by decide) p1339 p1340
theorem p1336 : ¬Good B s1336 := divide B s1336 22 (by decide) p1337 p1338
def s1349 := no s1335 (single 49)
def s1350 := yes B s1349 53
theorem p1350 : ¬Good B s1350 := packet B s1350 (inflate [69,26,18,69,55,51,44,68,55,18,67,30,55,66,30,18,5,51,68,42,67,39,30,18,47,66,55,67,30,0,52,47,18,51,26,67,47,68,47,39,30,42,68,47,0,42,39,30,67,55,0,18,42,52,51,26,5,44,58,28,60,7,23]) (by decide +kernel)
def s1351 := no s1349 (single 53)
def s1352 := yes B s1351 22
theorem p1352 : ¬Good B s1352 := packet B s1352 (inflate [68,43,28,44,71,30,26,7,62,18,53,69,44,18,7,62,67,62,66,44,43,53,68,44,66,30,18,7,62,66,44,67,43,44,67,51,66,30,18,7,66,46,67,37,7,5,67,43,0,30,7,18,44,26,62,53,52,28,60,58]) (by decide +kernel)
def s1353 := no s1351 (single 22)
def s1354 := yes B s1353 57
def s1355 := yes B s1354 52
theorem p1355 : ¬Good B s1355 := packet B s1355 (inflate [66,44,67,51,46,66,52,66,43,67,43,60,52,46,44,7]) (by decide +kernel)
def s1356 := no s1354 (single 52)
def s1357 := yes B s1356 27
theorem p1357 : ¬Good B s1357 := packet B s1357 (inflate [66,44,66,44,67,5,66,51,46,44,30,7]) (by decide +kernel)
def s1358 := no s1356 (single 27)
theorem p1358 : ¬Good B s1358 := packet B s1358 (inflate [67,51,66,52,67,5,66,18,66,18,5,52,51,30,7,55,68,52,7,46,68,18,7,66,5,60,46,43,66,51,66,60,66,52,51,43,68,52,51,43,66,46,0,5,67,5,66,5,46,52,51,66,46,66,46,66,46,18,47,67,18,47,66,47,37,5,66,46,66,37,5,66,18,0,60,52,51,43,30,7,55,44]) (by decide +kernel)
theorem p1356 : ¬Good B s1356 := divide B s1356 27 (by decide) p1357 p1358
theorem p1354 : ¬Good B s1354 := divide B s1354 52 (by decide) p1355 p1356
def s1359 := no s1353 (single 57)
def s1360 := yes B s1359 59
def s1361 := yes B s1360 52
theorem p1361 : ¬Good B s1361 := packet B s1361 (inflate [69,18,68,47,39,18,66,18,3,42,30,46,7]) (by decide +kernel)
def s1362 := no s1360 (single 52)
def s1363 := yes B s1362 6
theorem p1363 : ¬Good B s1363 := packet B s1363 (inflate [70,62,0,51,46,44,30,18]) (by decide +kernel)
def s1364 := no s1362 (single 6)
def s1365 := yes B s1364 17
def s1366 := yes B s1365 45
theorem p1366 : ¬Good B s1366 := packet B s1366 (inflate [66,3,68,43,66,43,42,66,43,66,43,42,39,66,42,66,51,0,47,0,44,0,43,0,42,39,37,30,28,67,42,66,42,39,66,28,66,28,39,37,30,5,67,42,66,42,39,0,37,66,30,62,28,67,43,42,66,42,37,67,42,0,37,0,62,39,30,66,42,0,37,66,37,30,28,5,3,55]) (by decide +kernel)
def s1367 := no s1365 (single 45)
theorem p1367 : ¬Good B s1367 := packet B s1367 (inflate [66,37,0,5,0,42,0,3,66,51,0,42,67,42,39,66,51,0,42,66,39,37,28,5,67,5,30,66,28,0,42,66,5,0,42,30,3,62,55]) (by decide +kernel)
theorem p1365 : ¬Good B s1365 := divide B s1365 45 (by decide) p1366 p1367
def s1368 := no s1364 (single 17)
def s1369 := yes B s1368 29
theorem p1369 : ¬Good B s1369 := packet B s1369 (inflate [69,28,51,47,66,28,66,47,0,46,44,42,3]) (by decide +kernel)
def s1370 := no s1368 (single 29)
def s1371 := yes B s1370 54
theorem p1371 : ¬Good B s1371 := packet B s1371 (inflate [66,37,0,5,66,44,43,66,43,3,66,5,0,3,66,43,0,42,44,66,44,0,3,62,46]) (by decide +kernel)
def s1372 := no s1370 (single 54)
theorem p1372 : ¬Good B s1372 := packet B s1372 (inflate [67,44,39,68,43,0,42,51,44,67,5,51,66,5,0,51,0,47,44,39,28,67,44,43,66,43,66,43,0,39,37,5,67,43,28,66,39,0,28,5,3,66,43,66,47,39,66,43,0,3,0,39,28,26,67,51,44,66,44,0,39,26,66,42,0,26,3,46,62]) (by decide +kernel)
theorem p1370 : ¬Good B s1370 := divide B s1370 54 (by decide) p1371 p1372
theorem p1368 : ¬Good B s1368 := divide B s1368 29 (by decide) p1369 p1370
theorem p1364 : ¬Good B s1364 := divide B s1364 17 (by decide) p1365 p1368
theorem p1362 : ¬Good B s1362 := divide B s1362 6 (by decide) p1363 p1364
theorem p1360 : ¬Good B s1360 := divide B s1360 52 (by decide) p1361 p1362
def s1373 := no s1359 (single 59)
def s1374 := yes B s1373 6
theorem p1374 : ¬Good B s1374 := packet B s1374 (inflate [67,44,62,67,30,52,68,62,43,44,68,18,51,44,66,44,0,18,62,52,53,28]) (by decide +kernel)
def s1375 := no s1373 (single 6)
def s1376 := yes B s1375 27
theorem p1376 : ¬Good B s1376 := packet B s1376 (inflate [67,62,0,5,46,67,44,18,67,52,39,67,51,42,44,5,67,30,18,67,52,0,30,51,66,30,66,5,52,44,42,62,53]) (by decide +kernel)
def s1377 := no s1375 (single 27)
def s1378 := yes B s1377 52
theorem p1378 : ¬Good B s1378 := packet B s1378 (inflate [68,43,0,18,66,43,0,18,5,39,67,47,66,39,5,46,42,30,66,46,66,44,43,66,43,66,39,51,5,66,47,66,5,51,18,67,5,0,18,30,66,18,0,46,66,46,0,30,5,44,42,52]) (by decide +kernel)
def s1379 := no s1377 (single 52)
def s1380 := yes B s1379 51
theorem p1380 : ¬Good B s1380 := packet B s1380 (inflate [66,44,68,55,51,66,47,18,66,37,5,39,67,18,0,3,0,55,39,62,67,42,66,43,18,47,67,37,43,5,67,43,0,3,55,66,55,0,3,46,66,26,18,66,26,5,62,44,30]) (by decide +kernel)
def s1381 := no s1379 (single 51)
theorem p1381 : ¬Good B s1381 := packet B s1381 (inflate [67,5,66,18,66,37,0,18,5,55,51,66,51,66,47,66,47,51,18,67,42,0,37,43,66,37,0,18,51,5,44,66,5,0,3,67,51,30,26,67,3,0,51,55,66,55,46,66,55,0,42,5,66,26,18,44,62]) (by decide +kernel)
theorem p1379 : ¬Good B s1379 := divide B s1379 51 (by decide) p1380 p1381
theorem p1377 : ¬Good B s1377 := divide B s1377 52 (by decide) p1378 p1379
theorem p1375 : ¬Good B s1375 := divide B s1375 27 (by decide) p1376 p1377
theorem p1373 : ¬Good B s1373 := divide B s1373 6 (by decide) p1374 p1375
theorem p1359 : ¬Good B s1359 := divide B s1359 59 (by decide) p1360 p1373
theorem p1353 : ¬Good B s1353 := divide B s1353 57 (by decide) p1354 p1359
theorem p1351 : ¬Good B s1351 := divide B s1351 22 (by decide) p1352 p1353
theorem p1349 : ¬Good B s1349 := divide B s1349 53 (by decide) p1350 p1351
theorem p1335 : ¬Good B s1335 := divide B s1335 49 (by decide) p1336 p1349
def s1382 := no s1334 (single 44)
def s1383 := yes B s1382 53
def s1384 := yes B s1383 27
theorem p1384 : ¬Good B s1384 := packet B s1384 (inflate [68,23,44,47,68,51,50,47,69,46,44,5,58,68,51,44,66,44,67,51,44,39,5,67,51,50,68,51,43,62,66,50,66,50,43,18,44,67,55,68,55,52,51,50,39,68,62,0,53,39,43,66,43,67,52,51,66,18,0,60,0,51,43,39,50,44,5,58,46,47,23,7]) (by decide +kernel)
def s1385 := no s1383 (single 27)
def s1386 := yes B s1385 6
theorem p1386 : ¬Good B s1386 := packet B s1386 (inflate [67,52,60,70,51,44,66,51,66,51,0,44,42,37,18,47,23,73,30,47,37,26,23,18,52,51,66,52,67,53,66,43,42,23,66,37,66,37,67,37,18,51,23,52,47,44,60,46]) (by decide +kernel)
def s1387 := no s1385 (single 6)
def s1388 := yes B s1387 22
theorem p1388 : ¬Good B s1388 := packet B s1388 (inflate [71,26,39,37,18,46,47,66,52,70,58,39,37,26,46,67,44,58,68,18,0,5,58,46,37,52,47,60]) (by decide +kernel)
def s1389 := no s1387 (single 22)
def s1390 := yes B s1389 59
def s1391 := yes B s1390 45
theorem p1391 : ¬Good B s1391 := packet B s1391 (inflate [69,43,42,0,37,0,18,0,5,0,3,66,18,68,58,50,18,66,18,5,55,39,53,47]) (by decide +kernel)
def s1392 := no s1390 (single 45)
def s1393 := yes B s1392 46
theorem p1393 : ¬Good B s1393 := packet B s1393 (inflate [67,3,66,3,53,42]) (by decide +kernel)
def s1394 := no s1392 (single 46)
def s1395 := yes B s1394 17
theorem p1395 : ¬Good B s1395 := packet B s1395 (inflate [68,55,53,51,67,43,0,39,0,5,55,67,53,51,44,66,44,68,58,55,51,66,58,66,53,51,44,30,3,42,66,5,66,51,0,5,53,67,43,67,51,50,0,44,0,43,39,30,67,39,30,5,67,62,58,67,39,30,5,3,66,51,0,44,66,51,0,44,3,66,3,66,3,0,55,39,5,53,42,37]) (by decide +kernel)
def s1396 := no s1394 (single 17)
def s1397 := yes B s1396 36
theorem p1397 : ¬Good B s1397 := packet B s1397 (inflate [66,3,66,52,66,53,66,53,0,52,50,39,51,67,50,44,69,62,55,51,3,68,26,0,3,58,51,50,66,51,66,51,66,51,43,3,67,3,58,66,43,0,58,51,50,44,30,42]) (by decide +kernel)
def s1398 := no s1396 (single 36)
theorem p1398 : ¬Good B s1398 := packet B s1398 (inflate [66,53,67,52,50,66,53,0,50,3,67,53,51,44,42,66,50,0,5,66,51,0,5,53,67,44,43,67,43,30,5,67,44,43,66,43,0,30,5,3,67,58,50,66,3,0,50,30,26,67,51,44,66,3,0,50,0,44,26,66,44,0,26,5,53,42,39]) (by decide +kernel)
theorem p1396 : ¬Good B s1396 := divide B s1396 36 (by decide) p1397 p1398
theorem p1394 : ¬Good B s1394 := divide B s1394 17 (by decide) p1395 p1396
theorem p1392 : ¬Good B s1392 := divide B s1392 46 (by decide) p1393 p1394
theorem p1390 : ¬Good B s1390 := divide B s1390 45 (by decide) p1391 p1392
def s1399 := no s1389 (single 59)
def s1400 := yes B s1399 46
theorem p1400 : ¬Good B s1400 := packet B s1400 (inflate [67,5,53,69,37,53,5,67,3,53,67,44,66,44,37,26,5,46,58,42,66,37,67,53,51,67,53,51,67,26,51,46,42,67,37,51,68,37,26,51,67,30,0,50,66,46,37,51,44,42,5,58,52]) (by decide +kernel)
def s1401 := no s1399 (single 46)
def s1402 := yes B s1401 45
theorem p1402 : ¬Good B s1402 := packet B s1402 (inflate [66,53,67,55,0,43,68,50,0,43,39,30,18,53,67,51,55,0,44,67,30,55,67,55,51,50,67,30,0,51,50,44,18,52,66,44,66,30,67,43,0,37,30,53,39,66,50,66,55,66,55,0,18,50,39,67,37,53,66,30,0,51,0,37,50,44,52,5,58]) (by decide +kernel)
def s1403 := no s1401 (single 45)
def s1404 := yes B s1403 57
theorem p1404 : ¬Good B s1404 := packet B s1404 (inflate [68,55,52,30,67,18,30,67,18,30,68,55,0,43,30,18,52,51,44,66,42,0,3,0,18,0,5,66,55,68,26,55,52,18,66,52,66,52,39,5,51,66,42,66,5,66,30,18,66,18,0,5,53,39,68,42,51,18,66,39,66,18,0,53,51,5,52,44,37]) (by decide +kernel)
def s1405 := no s1403 (single 57)
def s1406 := yes B s1405 4
theorem p1406 : ¬Good B s1406 := packet B s1406 (inflate [67,55,51,66,51,44,66,62,68,30,0,3,62,55,51,66,51,67,52,51,66,51,43,62,44,42,66,37,0,44,66,39,0,52,51,68,30,0,50,51,26,67,51,43,66,43,0,51,26,44,42,18]) (by decide +kernel)
def s1407 := no s1405 (single 4)
theorem p1407 : ¬Good B s1407 := packet B s1407 (inflate [67,18,0,37,39,67,62,30,67,30,43,44,67,44,39,37,42,68,55,30,66,30,0,18,50,51,67,43,0,50,42,44,67,39,26,66,42,0,18,44,37,52]) (by decide +kernel)
theorem p1405 : ¬Good B s1405 := divide B s1405 4 (by decide) p1406 p1407
theorem p1403 : ¬Good B s1403 := divide B s1403 57 (by decide) p1404 p1405
theorem p1401 : ¬Good B s1401 := divide B s1401 45 (by decide) p1402 p1403
theorem p1399 : ¬Good B s1399 := divide B s1399 46 (by decide) p1400 p1401
theorem p1389 : ¬Good B s1389 := divide B s1389 59 (by decide) p1390 p1399
theorem p1387 : ¬Good B s1387 := divide B s1387 22 (by decide) p1388 p1389
theorem p1385 : ¬Good B s1385 := divide B s1385 6 (by decide) p1386 p1387
theorem p1383 : ¬Good B s1383 := divide B s1383 27 (by decide) p1384 p1385
def s1408 := no s1382 (single 53)
def s1409 := yes B s1408 49
def s1410 := yes B s1409 22
theorem p1410 : ¬Good B s1410 := packet B s1410 (inflate [66,47,71,30,62,53,47,66,53,66,43,67,43,66,44,5,62,53,47,60,46,37,28]) (by decide +kernel)
def s1411 := no s1409 (single 22)
def s1412 := yes B s1411 45
theorem p1412 : ¬Good B s1412 := packet B s1412 (inflate [69,39,5,53,7,69,52,30,68,44,30,5,43,7,60,69,3,66,47,43,30,67,43,0,37,30,5,55,7,68,62,0,52,66,47,0,44,43,30,55,69,44,43,30,67,30,55,67,43,55,44,37,7,5,60,53,28]) (by decide +kernel)
def s1413 := no s1411 (single 45)
def s1414 := yes B s1413 27
theorem p1414 : ¬Good B s1414 := packet B s1414 (inflate [70,62,30,7,5,53,68,30,53,62,67,44,43,67,39,5,67,44,43,66,43,0,55,5,62,53,7,47]) (by decide +kernel)
def s1415 := no s1413 (single 27)
def s1416 := yes B s1415 36
theorem p1416 : ¬Good B s1416 := packet B s1416 (inflate [69,43,55,7,67,3,67,3,51,67,3,51,47,55,7,62,30,68,60,47,43,68,52,0,42,67,52,51,55,7,62,66,62,0,51,67,62,53,66,51,66,42,62,60,7,67,51,66,42,18,67,53,42,62,7,68,51,42,7,67,42,7,62,60,47,43,30,44]) (by decide +kernel)
def s1417 := no s1415 (single 36)
def s1418 := yes B s1417 52
def s1419 := yes B s1418 46
theorem p1419 : ¬Good B s1419 := packet B s1419 (inflate [69,3,42,30,7,67,51,30,67,51,67,62,52,42,30,67,51,67,58,52,42,30,5,7,60]) (by decide +kernel)
def s1420 := no s1418 (single 46)
theorem p1420 : ¬Good B s1420 := packet B s1420 (inflate [68,3,43,66,39,66,5,66,3,62,66,43,66,62,0,43,39,18,42,30,7,67,51,26,66,44,43,67,62,52,66,52,43,66,39,5,68,26,62,66,26,5,30,67,62,0,5,30,66,62,0,5,44,43,42,7,60]) (by decide +kernel)
theorem p1418 : ¬Good B s1418 := divide B s1418 46 (by decide) p1419 p1420
def s1421 := no s1417 (single 52)
def s1422 := yes B s1421 4
theorem p1422 : ¬Good B s1422 := packet B s1422 (inflate [66,51,0,44,67,51,0,44,66,44,0,51,66,51,0,44,42,3,30,62,67,55,51,66,51,66,18,43,44,68,7,3,67,39,26,66,7,3,55,30,68,55,43,42,66,3,0,43,0,55,66,55,0,43,42,30,44,62,47]) (by decide +kernel)
def s1423 := no s1421 (single 4)
theorem p1423 : ¬Good B s1423 := packet B s1423 (inflate [68,51,0,42,7,67,3,7,62,30,67,62,0,44,30,67,51,66,51,62,66,42,0,52,0,62,44,30,7,60,68,51,30,62,67,30,62,67,30,62,60,44,67,18,0,55,39,66,55,66,42,0,39,30,62,66,39,66,39,44,66,30,0,44,62,60,7,47]) (by decide +kernel)
theorem p1421 : ¬Good B s1421 := divide B s1421 4 (by decide) p1422 p1423
theorem p1417 : ¬Good B s1417 := divide B s1417 52 (by decide) p1418 p1421
theorem p1415 : ¬Good B s1415 := divide B s1415 36 (by decide) p1416 p1417
theorem p1413 : ¬Good B s1413 := divide B s1413 27 (by decide) p1414 p1415
theorem p1411 : ¬Good B s1411 := divide B s1411 45 (by decide) p1412 p1413
theorem p1409 : ¬Good B s1409 := divide B s1409 22 (by decide) p1410 p1411
def s1424 := no s1408 (single 49)
def s1425 := yes B s1424 22
def s1426 := yes B s1425 27
theorem p1426 : ¬Good B s1426 := packet B s1426 (inflate [72,51,30,52,58,53,70,43,37,30,67,30,66,5,60,37,67,30,7,66,7,43,18,52,58,53,47,62,46]) (by decide +kernel)
def s1427 := no s1425 (single 27)
def s1428 := yes B s1427 59
theorem p1428 : ¬Good B s1428 := packet B s1428 (inflate [70,30,37,62,68,3,66,3,30,66,43,67,58,0,43,39,30,18,62,37,47,53,46]) (by decide +kernel)
def s1429 := no s1427 (single 59)
theorem p1429 : ¬Good B s1429 := packet B s1429 (inflate [68,43,62,47,70,51,30,26,66,44,66,26,0,43,18,47,62,58,52,69,18,53,58,52,66,47,67,58,66,43,67,26,43,58,47,62,53,67,53,47,68,26,66,26,5,62,53,68,30,0,44,0,5,0,18,62,53,47,58,52,46,37]) (by decide +kernel)
theorem p1427 : ¬Good B s1427 := divide B s1427 59 (by decide) p1428 p1429
theorem p1425 : ¬Good B s1425 := divide B s1425 27 (by decide) p1426 p1427
def s1430 := no s1424 (single 22)
def s1431 := yes B s1430 27
def s1432 := yes B s1431 45
theorem p1432 : ¬Good B s1432 := packet B s1432 (inflate [68,47,66,5,68,43,39,5,47,67,43,62,66,47,18,67,30,0,60,51,66,39,0,60,66,39,0,43,18,47,5,52,58,53,7]) (by decide +kernel)
def s1433 := no s1431 (single 45)
theorem p1433 : ¬Good B s1433 := packet B s1433 (inflate [70,51,30,52,66,30,66,30,66,43,18,52,47,62,53,70,44,62,43,67,5,62,0,43,52,58,47,67,52,5,66,18,66,39,66,39,66,43,18,52,5,47,66,30,66,30,66,5,66,51,66,30,5,52,42,58,66,55,67,55,66,43,0,52,18,66,30,0,52,5,42,58,47,62,53,7]) (by decide +kernel)
theorem p1431 : ¬Good B s1431 := divide B s1431 45 (by decide) p1432 p1433
def s1434 := no s1430 (single 27)
def s1435 := yes B s1434 45
def s1436 := yes B s1435 52
theorem p1436 : ¬Good B s1436 := packet B s1436 (inflate [67,47,7,70,5,47,43,58,68,47,18,66,30,66,30,0,44,43,66,47,18,5,58,52,7,60]) (by decide +kernel)
def s1437 := no s1435 (single 52)
def s1438 := yes B s1437 59
theorem p1438 : ¬Good B s1438 := packet B s1438 (inflate [66,18,66,3,67,47,43,67,52,66,47,43,30,3,66,43,66,43,3,66,3,66,3,0,47,39,5,37,55,68,62,66,58,52,67,62,58,66,58,52,37,55,30,67,37,67,26,58,66,58,0,52,43,66,43,0,39,37,30,55,47,18,7]) (by decide +kernel)
def s1439 := no s1437 (single 59)
theorem p1439 : ¬Good B s1439 := packet B s1439 (inflate [66,43,66,47,67,47,43,37,67,26,62,68,62,55,43,67,30,26,18,47,68,47,43,30,67,47,43,37,5,58,7,67,43,67,5,7,0,43,37,55,69,43,62,55,66,43,66,43,0,55,26,18,67,51,55,66,55,44,66,55,0,44,37,66,26,18,5,7,58,52]) (by decide +kernel)
theorem p1437 : ¬Good B s1437 := divide B s1437 59 (by decide) p1438 p1439
theorem p1435 : ¬Good B s1435 := divide B s1435 52 (by decide) p1436 p1437
def s1440 := no s1434 (single 45)
def s1441 := yes B s1440 52
def s1442 := yes B s1441 57
theorem p1442 : ¬Good B s1442 := packet B s1442 (inflate [70,5,60,51,30,52,66,43,68,5,67,39,37,18,43,30,7,68,5,30,67,42,30,0,43,66,30,5,60,7,66,51,68,51,37,30,7,67,30,7,43,18,52,47]) (by decide +kernel)
def s1443 := no s1441 (single 57)
theorem p1443 : ¬Good B s1443 := packet B s1443 (inflate [68,3,42,7,69,37,5,66,30,0,3,62,42,67,43,66,39,30,42,18,7,47,67,43,47,67,30,26,66,44,66,43,18,47,52,66,42,66,39,67,39,0,62,43,42,47,66,51,66,62,66,62,5,42,67,62,0,5,42,66,42,18,47,52,7,60]) (by decide +kernel)
theorem p1441 : ¬Good B s1441 := divide B s1441 57 (by decide) p1442 p1443
def s1444 := no s1440 (single 52)
def s1445 := yes B s1444 57
theorem p1445 : ¬Good B s1445 := packet B s1445 (inflate [69,55,51,30,52,69,18,7,44,30,67,44,30,66,43,18,52,47,66,62,66,44,66,7,62,5,66,44,66,55,51,68,55,51,66,51,44,30,5,52,66,44,67,30,0,44,62,55,67,44,43,66,55,0,43,52,18,67,44,43,67,39,30,7,66,44,0,55,52,5,47,37]) (by decide +kernel)
def s1446 := no s1444 (single 57)
def s1447 := yes B s1446 6
theorem p1447 : ¬Good B s1447 := packet B s1447 (inflate [68,37,44,43,67,26,67,43,30,47,37,62,68,37,51,66,37,44,18,67,30,37,67,47,37,18,67,30,0,44,37,66,37,18,60,62,52]) (by decide +kernel)
def s1448 := no s1446 (single 6)
theorem p1448 : ¬Good B s1448 := packet B s1448 (inflate [68,18,47,44,66,42,67,42,30,47,62,66,43,0,42,66,3,62,66,62,66,43,0,62,47,18,66,44,66,44,18,66,30,0,42,0,18,62,60,52,67,52,51,66,51,42,67,55,30,66,30,0,3,42,62,66,5,66,39,18,66,18,62,47,66,5,66,18,0,5,47,66,18,0,5,52,66,47,0,52,62,60,37]) (by decide +kernel)
theorem p1446 : ¬Good B s1446 := divide B s1446 6 (by decide) p1447 p1448
theorem p1444 : ¬Good B s1444 := divide B s1444 57 (by decide) p1445 p1446
theorem p1440 : ¬Good B s1440 := divide B s1440 52 (by decide) p1441 p1444
theorem p1434 : ¬Good B s1434 := divide B s1434 45 (by decide) p1435 p1440
theorem p1430 : ¬Good B s1430 := divide B s1430 27 (by decide) p1431 p1434
theorem p1424 : ¬Good B s1424 := divide B s1424 22 (by decide) p1425 p1430
theorem p1408 : ¬Good B s1408 := divide B s1408 49 (by decide) p1409 p1424
theorem p1382 : ¬Good B s1382 := divide B s1382 53 (by decide) p1383 p1408
theorem p1334 : ¬Good B s1334 := divide B s1334 44 (by decide) p1335 p1382
theorem p1318 : ¬Good B s1318 := divide B s1318 14 (by decide) p1319 p1334
def s1449 := no s1317 0x20200
theorem g1449_0 : stable s1449 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g1449_12 : stable s1449 CM.m12 := CM.t12 _ (by decide +kernel)
def g1449 : List {m // stable s1449 m} := [⟨CM.m0,g1449_0⟩,⟨CM.m12,g1449_12⟩]
def s1450 := yes B s1449 14
def s1451 := yes B s1450 27
theorem p1451 : ¬Good B s1451 := packet B s1451 (inflate [73,43,42,7,58,55,54,23,53,74,37,50,42,30,58,53,45,54,62,70,30,62,55,54,53,73,54,52,7,43,62,44,58,45,72,43,30,44,58,45,69,51,30,67,43,30,66,30,51,44,58,45,55,62,54,53,42,23,46]) (by decide +kernel)
def s1452 := no s1450 (single 27)
def s1453 := yes B s1452 52
theorem p1453 : ¬Good B s1453 := packet B s1453 (inflate [74,43,42,30,7,23,52,58,26,60,73,45,37,58,51,30,52,26,60,69,51,52,45,23,69,7,67,7,62,30,26,45,23,71,51,43,52,44,45,23,68,30,52,62,67,30,44,68,51,30,52,66,62,66,51,66,43,0,30,62,52,44,45,23,26,60,58,42,46]) (by decide +kernel)
def s1454 := no s1452 (single 52)
def s1455 := yes B s1454 22
theorem p1455 : ¬Good B s1455 := packet B s1455 (inflate [74,58,39,30,26,62,37,54,46,45,68,44,26,37,71,44,37,54,52,58,26,70,37,44,58,45,26,67,45,37,66,26,67,44,26,66,44,67,39,0,50,30,66,30,0,52,44,26,45,37,58,54,46,62,60]) (by decide +kernel)
def s1456 := no s1454 (single 22)
def s1457 := yes B s1456 45
theorem p1457 : ¬Good B s1457 := packet B s1457 (inflate [72,7,39,37,30,26,55,54,70,5,52,44,55,54,69,5,52,44,58,69,5,52,44,58,68,52,44,37,66,52,66,52,44,58,55,54,26,60]) (by decide +kernel)
def s1458 := no s1456 (single 45)
def s1459 := yes B s1458 53
theorem p1459 : ¬Good B s1459 := packet B s1459 (inflate [69,37,26,52,60,68,44,26,45,68,51,26,45,69,51,66,51,37,26,58,45,44,60,42]) (by decide +kernel)
def s1460 := no s1458 (single 53)
def s1461 := yes B s1460 57
theorem p1461 : ¬Good B s1461 := packet B s1461 (inflate [66,55,67,44,55,66,62,66,42,0,5,44,69,30,62,52,51,67,5,62,66,52,51,44,55,45,37]) (by decide +kernel)
def s1462 := no s1460 (single 57)
theorem p1462 : ¬Good B s1462 := packet B s1462 (inflate [68,30,26,55,67,62,68,26,30,62,55,37,69,26,30,37,62,66,30,67,44,0,26,62,37,55,42,45,68,39,26,68,39,30,26,62,67,5,51,66,45,66,55,26,62,52,37,68,55,51,37,66,51,66,45,0,55,37,44,67,37,66,37,44,45,66,44,66,45,0,44,37,26,62,42,60]) (by decide +kernel)
theorem p1460 : ¬Good B s1460 := divide B s1460 57 (by decide) p1461 p1462
theorem p1458 : ¬Good B s1458 := divide B s1458 53 (by decide) p1459 p1460
theorem p1456 : ¬Good B s1456 := divide B s1456 45 (by decide) p1457 p1458
theorem p1454 : ¬Good B s1454 := divide B s1454 22 (by decide) p1455 p1456
theorem p1452 : ¬Good B s1452 := divide B s1452 52 (by decide) p1453 p1454
theorem p1450 : ¬Good B s1450 := divide B s1450 27 (by decide) p1451 p1452
def s1463 := no s1449 0x404000
theorem g1463_0 : stable s1463 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g1463_12 : stable s1463 CM.m12 := CM.t12 _ (by decide +kernel)
def g1463 : List {m // stable s1463 m} := [⟨CM.m0,g1463_0⟩,⟨CM.m12,g1463_12⟩]
def s1464 := yes B s1463 41
def s1465 := yes B s1464 27
theorem p1465 : ¬Good B s1465 := packet B s1465 (inflate [73,50,51,46,39,5,45,7,47,67,45,47,69,37,7,5,66,62,66,62,67,30,62,55,52,51,50,71,5,62,30,58,7,68,62,30,66,52,51,7,55,69,52,30,7,46,68,52,0,46,62,7,55,45,50,47,53,54]) (by decide +kernel)
def s1466 := no s1464 (single 27)
def s1467 := yes B s1466 52
def s1468 := yes B s1467 51
theorem p1468 : ¬Good B s1468 := packet B s1468 (inflate [74,5,60,58,66,43,0,5,45,46,39,30,26,7,47]) (by decide +kernel)
def s1469 := no s1467 (single 51)
def s1470 := yes B s1469 46
theorem p1470 : ¬Good B s1470 := packet B s1470 (inflate [71,30,54,46,7,5,67,7,5,70,46,0,50,7,5,58,51,30,26,60]) (by decide +kernel)
def s1471 := no s1469 (single 46)
theorem p1471 : ¬Good B s1471 := packet B s1471 (inflate [70,26,30,7,46,45,70,30,5,54,51,7,70,30,0,43,5,51,7,46,45,69,58,51,50,67,43,66,39,5,66,51,50,58,30,7,66,30,66,37,67,62,0,43,0,5,46,30,66,30,66,30,0,58,46,50,7,45,26,60]) (by decide +kernel)
theorem p1469 : ¬Good B s1469 := divide B s1469 46 (by decide) p1470 p1471
theorem p1467 : ¬Good B s1467 := divide B s1467 51 (by decide) p1468 p1469
def s1472 := no s1466 (single 52)
def s1473 := yes B s1472 53
def s1474 := yes B s1473 44
theorem p1474 : ¬Good B s1474 := packet B s1474 (inflate [69,30,67,52,67,47,39,0,52,30,58,51,26,7,60]) (by decide +kernel)
def s1475 := no s1473 (single 44)
theorem p1475 : ¬Good B s1475 := packet B s1475 (inflate [69,5,51,52,60,67,30,26,67,52,0,26,46,66,55,66,55,0,30,26,66,51,66,51,0,37,5,66,37,66,51,0,37,30,26,46,39,7,69,46,26,51,52,69,43,0,37,30,39,26,67,30,66,30,51,26,67,46,0,44,0,37,51,0,26,5,52,7,60,47]) (by decide +kernel)
theorem p1473 : ¬Good B s1473 := divide B s1473 44 (by decide) p1474 p1475
def s1476 := no s1472 (single 53)
def s1477 := yes B s1476 36
theorem p1477 : ¬Good B s1477 := packet B s1477 (inflate [70,44,7,0,55,52,51,66,7,68,44,7,0,55,52,51,26,66,43,66,43,26,68,26,0,46,45,7,67,43,7,67,26,7,62,60,55,47,30,68,26,62,67,26,7,67,44,66,43,26,7,62,47,30,67,55,66,55,47,51,66,26,67,26,62,47,66,55,66,55,47,66,47,0,60,58,51,30,52,50]) (by decide +kernel)
def s1478 := no s1476 (single 36)
def s1479 := yes B s1478 44
theorem p1479 : ¬Good B s1479 := packet B s1479 (inflate [70,44,39,7,60,55,68,5,26,60,67,26,7,66,26,67,44,0,5,26,7,60,55,30,68,3,67,62,58,26,7,30,68,47,51,67,52,51,66,51,0,39,26,30,7,55,66,44,67,52,51,55,67,30,7,67,30,58,66,58,55,52,26,60,50]) (by decide +kernel)
def s1480 := no s1478 (single 44)
theorem p1480 : ¬Good B s1480 := packet B s1480 (inflate [69,46,39,55,47,69,43,60,26,55,66,51,66,62,66,62,55,26,67,62,26,66,62,55,47,46,30,68,30,7,67,26,7,60,55,68,55,47,39,66,62,66,62,60,66,60,0,47,39,30,46,5,67,7,5,66,5,66,3,0,5,26,62,68,46,62,30,66,30,7,47,68,62,55,30,0,60,0,47,52,50]) (by decide +kernel)
theorem p1478 : ¬Good B s1478 := divide B s1478 44 (by decide) p1479 p1480
theorem p1476 : ¬Good B s1476 := divide B s1476 36 (by decide) p1477 p1478
theorem p1472 : ¬Good B s1472 := divide B s1472 53 (by decide) p1473 p1476
theorem p1466 : ¬Good B s1466 := divide B s1466 52 (by decide) p1467 p1472
theorem p1464 : ¬Good B s1464 := divide B s1464 27 (by decide) p1465 p1466
def s1481 := no s1463 0x2020000000000
theorem g1481_0 : stable s1481 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g1481_12 : stable s1481 CM.m12 := CM.t12 _ (by decide +kernel)
def g1481 : List {m // stable s1481 m} := [⟨CM.m0,g1481_0⟩,⟨CM.m12,g1481_12⟩]
def s1482 := yes B s1481 42
def s1483 := yes B s1482 27
theorem p1483 : ¬Good B s1483 := packet B s1483 (inflate [68,58,66,58,69,39,5,52,58,54,55,53,7,69,54,52,68,54,66,5,47,62,52,45,58,7,70,51,47,58,45,7,69,45,58,67,51,0,45,58,55,62,7,54,53,46]) (by decide +kernel)
def s1484 := no s1482 (single 27)
def s1485 := yes B s1484 45
theorem p1485 : ¬Good B s1485 := packet B s1485 (inflate [71,30,66,30,5,60,52,26,58,7,69,45,7,68,5,7,37,54,52,55,67,54,52,68,54,55,66,60,66,54,0,60,55,26,52,7,58,53]) (by decide +kernel)
def s1486 := no s1484 (single 45)
theorem p1486 : ¬Good B s1486 := packet B s1486 (inflate [69,26,52,7,30,68,51,67,7,51,47,30,52,45,68,45,26,52,68,47,0,60,45,67,30,45,66,30,0,45,60,26,52,7,58,68,51,54,55,68,54,0,5,52,66,54,55,37,45,67,26,7,68,55,26,7,54,66,51,67,60,26,7,67,62,52,66,52,0,37,7,54,45,58,53]) (by decide +kernel)
theorem p1484 : ¬Good B s1484 := divide B s1484 45 (by decide) p1485 p1486
theorem p1482 : ¬Good B s1482 := divide B s1482 27 (by decide) p1483 p1484
def s1487 := no s1481 0x4040000000000
theorem g1487_0 : stable s1487 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g1487_12 : stable s1487 CM.m12 := CM.t12 _ (by decide +kernel)
def g1487 : List {m // stable s1487 m} := [⟨CM.m0,g1487_0⟩,⟨CM.m12,g1487_12⟩]
def s1488 := yes B s1487 43
def s1489 := yes B s1488 44
theorem p1489 : ¬Good B s1489 := packet B s1489 (inflate [71,30,60,58,28,26,7,67,53,55,68,55,53,66,53,66,30,0,53,28,26,7,58,54]) (by decide +kernel)
def s1490 := no s1488 (single 44)
theorem p1490 : ¬Good B s1490 := packet B s1490 (inflate [69,52,26,46,28,66,39,67,58,47,46,67,5,55,66,52,66,52,47,46,67,39,58,66,47,0,58,46,26,28,7,66,46,67,55,53,66,47,0,53,46,7,67,26,7,66,55,66,7,58,53,67,47,0,58,7,0,53,46,28,54]) (by decide +kernel)
theorem p1488 : ¬Good B s1488 := divide B s1488 44 (by decide) p1489 p1490
def s1491 := no s1487 0x8080000000000
theorem g1491_0 : stable s1491 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g1491_12 : stable s1491 CM.m12 := CM.t12 _ (by decide +kernel)
def g1491 : List {m // stable s1491 m} := [⟨CM.m0,g1491_0⟩,⟨CM.m12,g1491_12⟩]
def s1492 := yes B s1491 44
theorem p1492 : ¬Good B s1492 := packet B s1492 (inflate [69,7,60,58,28,66,53,66,53,66,60,0,53,28,58,54]) (by decide +kernel)
def s1493 := no s1491 0x10100000000000
theorem p1493 : ¬Good B s1493 := packet B s1493 [0] (by decide +kernel)
theorem p1491 : ¬Good B s1491 := symDivide B s1491 44 0x10100000000000 far1 g1491 (by decide +kernel) (by decide) p1492 p1493
theorem p1487 : ¬Good B s1487 := symDivide B s1487 43 0x8080000000000 far1 g1487 (by decide +kernel) (by decide) p1488 p1491
theorem p1481 : ¬Good B s1481 := symDivide B s1481 42 0x4040000000000 far1 g1481 (by decide +kernel) (by decide) p1482 p1487
theorem p1463 : ¬Good B s1463 := symDivide B s1463 41 0x2020000000000 far1 g1463 (by decide +kernel) (by decide) p1464 p1481
theorem p1449 : ¬Good B s1449 := symDivide B s1449 14 0x404000 far1 g1449 (by decide +kernel) (by decide) p1450 p1463
theorem p1317 : ¬Good B s1317 := symDivide B s1317 9 0x20200 far1 g1317 (by decide +kernel) (by decide) p1318 p1449
def s1494 := no s1316 0x2842421400000000
theorem g1494_0 : stable s1494 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g1494_254 : stable s1494 CM.m254 := CM.t254 _ (by decide +kernel)
theorem g1494_240 : stable s1494 CM.m240 := CM.t240 _ (by decide +kernel)
theorem g1494_14 : stable s1494 CM.m14 := CM.t14 _ (by decide +kernel)
theorem g1494_12 : stable s1494 CM.m12 := CM.t12 _ (by decide +kernel)
theorem g1494_242 : stable s1494 CM.m242 := CM.t242 _ (by decide +kernel)
theorem g1494_252 : stable s1494 CM.m252 := CM.t252 _ (by decide +kernel)
theorem g1494_2 : stable s1494 CM.m2 := CM.t2 _ (by decide +kernel)
def g1494 : List {m // stable s1494 m} := [⟨CM.m0,g1494_0⟩,⟨CM.m254,g1494_254⟩,⟨CM.m240,g1494_240⟩,⟨CM.m14,g1494_14⟩,⟨CM.m12,g1494_12⟩,⟨CM.m242,g1494_242⟩,⟨CM.m252,g1494_252⟩,⟨CM.m2,g1494_2⟩]
def s1495 := yes B s1494 42
theorem g1495_0 : stable s1495 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g1495_831 : stable s1495 CM.m831 := CM.t831 _ (by decide +kernel)
def g1495 : List {m // stable s1495 m} := [⟨CM.m0,g1495_0⟩,⟨CM.m831,g1495_831⟩]
def s1496 := yes B s1495 2
def s1497 := yes B s1496 27
theorem p1497 : ¬Good B s1497 := packet B s1497 (inflate [71,58,23,7,52,46,15,68,51,23,67,51,23,46,54,67,51,52,68,45,54,52,46,67,51,52,66,7,66,52,54,46,23,15,53]) (by decide +kernel)
def s1498 := no s1496 (single 27)
theorem p1498 : ¬Good B s1498 := packet B s1498 (inflate [66,26,68,45,39,67,39,46,30,26,66,46,67,7,39,66,46,0,39,30,26,23,53,69,45,23,46,15,68,58,30,46,67,30,0,58,46,15,26,66,45,66,46,23,0,26,53,52]) (by decide +kernel)
theorem p1496 : ¬Good B s1496 := divide B s1496 27 (by decide) p1497 p1498
def s1499 := no s1495 0x20004
theorem g1499_0 : stable s1499 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g1499_831 : stable s1499 CM.m831 := CM.t831 _ (by decide +kernel)
def g1499 : List {m // stable s1499 m} := [⟨CM.m0,g1499_0⟩,⟨CM.m831,g1499_831⟩]
def s1500 := yes B s1499 4
theorem p1500 : ¬Good B s1500 := packet B s1500 (inflate [69,23,15,53,52,68,53,52,28,26,67,52,54,67,54,53,0,30,26,67,15,52,66,51,0,54,53,66,58,0,51,0,28,26,23,46]) (by decide +kernel)
def s1501 := no s1499 0x210
theorem g1501_0 : stable s1501 CM.m0 := CM.t0 _ (by decide +kernel)
theorem g1501_831 : stable s1501 CM.m831 := CM.t831 _ (by decide +kernel)
def g1501 : List {m // stable s1501 m} := [⟨CM.m0,g1501_0⟩,⟨CM.m831,g1501_831⟩]
def s1502 := yes B s1501 6
theorem p1502 : ¬Good B s1502 := packet B s1502 [0,0,0,51,46,0,28] (by decide +kernel)
def s1503 := no s1501 0x2000040
theorem p1503 : ¬Good B s1503 := packet B s1503 [0] (by decide +kernel)
theorem p1501 : ¬Good B s1501 := symDivide B s1501 6 0x2000040 far1 g1501 (by decide +kernel) (by decide) p1502 p1503
theorem p1499 : ¬Good B s1499 := symDivide B s1499 4 0x210 far1 g1499 (by decide +kernel) (by decide) p1500 p1501
theorem p1495 : ¬Good B s1495 := symDivide B s1495 2 0x20004 far1 g1495 (by decide +kernel) (by decide) p1496 p1499
def s1504 := no s1494 0x3c3c0000000000
theorem p1504 : ¬Good B s1504 := packet B s1504 [0] (by decide +kernel)
theorem p1494 : ¬Good B s1494 := symDivide B s1494 42 0x3c3c0000000000 far1 g1494 (by decide +kernel) (by decide) p1495 p1504
theorem p1316 : ¬Good B s1316 := symDivide B s1316 34 0x2842421400000000 far1 g1316 (by decide +kernel) (by decide) p1317 p1494
theorem p0 : ¬Good B s0 := symDivide B s0 10 0x3c3c00 far1 g0 (by decide +kernel) (by decide) p1 p1316
theorem done : ¬normalized 2 := by
  intro h
  apply p0
  change Possible 15 (remaining 1 0 1 (repA 2) (repB 2)) (anchorPool 0 1) (needs 0 1 (repA 2) (repB 2)) (Symmetry.band 1) at h
  have hd : remaining 1 0 1 (repA 2) (repB 2) = 0x2a7e7e542a7e7e54 := by decide +kernel
  have hw : needs 0 1 (repA 2) (repB 2) = [[0x8181818181818181],[0x550000aa550000aa]] := by decide +kernel
  rw [hd,hw,band1] at h
  exact h
end PrivateMatch.CompactRoot2

namespace PrivateMatch.CompactRoot3
open Packing Replay Symmetry Classify VerifiedBands
abbrev B := maskBand2
def s0 : State := ⟨15,0x6666666666666660,anchorPool 0 3,[[0x8181818181818181],[0x1818181818181818]]⟩
def s1 := yes B s0 13
theorem p1 : ¬Good B s1 := packet B s1 (inflate [68,50,47,43,67,47,39,67,50,31,66,31,66,31,66,58,54,43,39,27,23]) (by decide +kernel)
def s2 := no s0 (single 13)
def s3 := yes B s2 14
theorem p3 : ¬Good B s3 := packet B s3 (inflate [68,51,46,42,67,46,38,67,51,30,66,30,66,30,66,59,55,42,38,26,22]) (by decide +kernel)
def s4 := no s2 (single 14)
def s5 := yes B s4 21
theorem p5 : ¬Good B s5 := packet B s5 (inflate [68,42,31,66,31,66,31,66,58,51,46,39,27]) (by decide +kernel)
def s6 := no s4 (single 21)
theorem p6 : ¬Good B s6 := packet B s6 (inflate [68,43,30,66,30,66,30,66,59,50,47,38,26,67,38,31,66,31,66,31,66,54,51,46,43,67,39,30,66,30,67,55,50,47,42,66,47,66,47,67,50,47,42,38,66,46,66,46,67,51,46,43,39,67,51,43,67,50,42,66,51,66,50,0,43,42,39,38,31,30,27,26,23]) (by decide +kernel)
theorem p4 : ¬Good B s4 := divide B s4 21 (by decide) p5 p6
theorem p2 : ¬Good B s2 := divide B s2 14 (by decide) p3 p4
theorem p0 : ¬Good B s0 := divide B s0 13 (by decide) p1 p2
theorem done : ¬normalized 3 := by
  intro h
  apply p0
  change Possible 15 (remaining 2 0 3 (repA 3) (repB 3)) (anchorPool 0 3) (needs 0 3 (repA 3) (repB 3)) (Symmetry.band 2) at h
  have hd : remaining 2 0 3 (repA 3) (repB 3) = 0x6666666666666660 := by decide +kernel
  have hw : needs 0 3 (repA 3) (repB 3) = [[0x8181818181818181],[0x1818181818181818]] := by decide +kernel
  rw [hd,hw,band2] at h
  exact h
end PrivateMatch.CompactRoot3

namespace PrivateMatch.CompactRoot4
open Packing Replay Symmetry Classify VerifiedBands
abbrev B := maskBand2
def s0 : State := ⟨15,0x6e766e766e766660,anchorPool 0 3,[[0x8181818181818181],[0x1188118811881188]]⟩
def s1 := yes B s0 13
def s2 := yes B s1 22
theorem p2 : ¬Good B s2 := packet B s2 (inflate [70,58,54,38,26,50,71,28,58,50,38,27,54,69,28,59,39,27,68,59,39,26,68,26,18,58,68,27,11,59,66,11,66,18,68,37,27,26,59,58,39,38,54,50,47,43]) (by decide +kernel)
def s3 := no s1 (single 22)
def s4 := yes B s3 26
theorem p4 : ¬Good B s4 := packet B s4 (inflate [69,54,42,22,50,70,21,54,50,42,58,68,21,55,43,67,43,22,68,22,18,54,67,7,55,67,18,67,44,22,55,54,43,42,58,50,47,39]) (by decide +kernel)
def s5 := no s3 (single 26)
def s6 := yes B s5 38
theorem p6 : ¬Good B s6 := packet B s6 (inflate [71,44,58,50,43,22,54,68,21,59,43,67,59,42,68,42,34,58,66,11,66,21,66,60,67,43,42,21,59,58,22,54,50,31]) (by decide +kernel)
def s7 := no s5 (single 38)
def s8 := yes B s7 42
theorem p8 : ¬Good B s8 := packet B s8 (inflate [70,37,54,50,26,58,67,28,55,66,38,68,38,34,54,67,28,67,38,28,55,54,26,58,50,31]) (by decide +kernel)
def s9 := no s7 (single 42)
def s10 := yes B s9 53
theorem p10 : ¬Good B s10 := packet B s10 (inflate [69,44,58,47,26,68,28,58,42,67,44,42,66,28,66,44,67,58,44,28,42,26,47,31]) (by decide +kernel)
def s11 := no s9 (single 53)
def s12 := yes B s11 57
theorem p12 : ¬Good B s12 := packet B s12 (inflate [68,37,47,22,67,21,38,67,38,37,66,21,67,37,21,38,22,47,31]) (by decide +kernel)
def s13 := no s11 (single 57)
def s14 := yes B s13 30
theorem p14 : ¬Good B s14 := packet B s14 (inflate [69,18,50,69,53,50,47,44,37,26,22]) (by decide +kernel)
def s15 := no s13 (single 30)
def s16 := yes B s15 46
theorem p16 : ¬Good B s16 := packet B s16 (inflate [68,28,50,38,70,53,50,42,38,28,21]) (by decide +kernel)
def s17 := no s15 (single 46)
def s18 := yes B s17 49
theorem p18 : ¬Good B s18 := packet B s18 (inflate [67,28,59,67,37,28,21]) (by decide +kernel)
def s19 := no s17 (single 49)
theorem p19 : ¬Good B s19 := packet B s19 (inflate [69,60,55,63,59,66,59,68,60,63,59,66,63,67,59,55,42,38,37,34,68,59,63,55,68,59,55,63,67,63,55,67,53,44,42,38,34,69,60,55,63,59,66,59,67,59,55,21,18,68,59,63,55,67,53,28,18,67,44,34,66,28,18,66,34,0,18,66,21,59,55,42,38,26,22]) (by decide +kernel)
theorem p17 : ¬Good B s17 := divide B s17 49 (by decide) p18 p19
theorem p15 : ¬Good B s15 := divide B s15 46 (by decide) p16 p17
theorem p13 : ¬Good B s13 := divide B s13 30 (by decide) p14 p15
theorem p11 : ¬Good B s11 := divide B s11 57 (by decide) p12 p13
theorem p9 : ¬Good B s9 := divide B s9 53 (by decide) p10 p11
theorem p7 : ¬Good B s7 := divide B s7 42 (by decide) p8 p9
theorem p5 : ¬Good B s5 := divide B s5 38 (by decide) p6 p7
theorem p3 : ¬Good B s3 := divide B s3 26 (by decide) p4 p5
theorem p1 : ¬Good B s1 := divide B s1 22 (by decide) p2 p3
def s20 := no s0 (single 13)
def s21 := yes B s20 14
def s22 := yes B s21 21
theorem p22 : ¬Good B s22 := packet B s22 (inflate [69,55,39,27,51,71,28,59,51,39,26,55,69,28,58,38,26,67,38,27,68,26,10,58,67,19,59,66,19,68,27,26,59,58,39,38,55,51,46,42]) (by decide +kernel)
def s23 := no s21 (single 21)
def s24 := yes B s23 25
theorem p24 : ¬Good B s24 := packet B s24 (inflate [68,43,23,51,70,21,55,51,43,59,68,21,54,42,66,23,67,6,54,67,19,55,66,19,67,23,55,54,43,42,59,51,46,38]) (by decide +kernel)
def s25 := no s23 (single 25)
def s26 := yes B s25 37
theorem p26 : ¬Good B s26 := packet B s26 (inflate [71,44,59,51,42,23,55,68,21,58,42,68,35,59,66,21,68,42,21,59,58,23,55,51,30]) (by decide +kernel)
def s27 := no s25 (single 37)
def s28 := yes B s27 41
theorem p28 : ¬Good B s28 := packet B s28 (inflate [70,37,55,51,27,59,67,28,54,68,35,55,66,28,67,28,55,54,27,59,51,30]) (by decide +kernel)
def s29 := no s27 (single 41)
def s30 := yes B s29 54
theorem p30 : ¬Good B s30 := packet B s30 (inflate [69,44,59,46,27,68,28,59,43,66,43,68,44,28,43,27,46,30]) (by decide +kernel)
def s31 := no s29 (single 54)
def s32 := yes B s31 58
theorem p32 : ¬Good B s32 := packet B s32 (inflate [68,37,46,23,67,21,39,66,37,67,21,39,23,46,30]) (by decide +kernel)
def s33 := no s31 (single 58)
def s34 := yes B s33 29
theorem p34 : ¬Good B s34 := packet B s34 (inflate [69,19,51,69,53,51,46,44,37,27,23]) (by decide +kernel)
def s35 := no s33 (single 29)
theorem p35 : ¬Good B s35 := packet B s35 (inflate [68,28,51,39,70,53,51,43,39,28,21,67,28,58,67,37,28,21,68,54,62,58,68,62,58,67,54,43,39,37,35,67,62,54,66,62,67,44,43,39,35,68,54,62,58,67,54,21,19,67,62,54,66,28,19,68,21,58,54,43,39,27,23,51,46]) (by decide +kernel)
theorem p33 : ¬Good B s33 := divide B s33 29 (by decide) p34 p35
theorem p31 : ¬Good B s31 := divide B s31 58 (by decide) p32 p33
theorem p29 : ¬Good B s29 := divide B s29 54 (by decide) p30 p31
theorem p27 : ¬Good B s27 := divide B s27 41 (by decide) p28 p29
theorem p25 : ¬Good B s25 := divide B s25 37 (by decide) p26 p27
theorem p23 : ¬Good B s23 := divide B s23 25 (by decide) p24 p25
theorem p21 : ¬Good B s21 := divide B s21 21 (by decide) p22 p23
def s36 := no s20 (single 14)
def s37 := yes B s36 21
def s38 := yes B s37 26
theorem p38 : ¬Good B s38 := packet B s38 (inflate [67,46,42,66,47,66,58,66,58,55,42,39]) (by decide +kernel)
def s39 := no s37 (single 26)
def s40 := yes B s39 38
theorem p40 : ¬Good B s40 := packet B s40 (inflate [69,58,51,42,46,68,59,50,69,51,50,59,58,46,42,31]) (by decide +kernel)
def s41 := no s39 (single 38)
def s42 := yes B s41 45
theorem p42 : ¬Good B s42 := packet B s42 (inflate [70,60,58,55,51,26,67,58,50,68,59,50,51,67,59,28,66,7,66,7,67,59,58,28,51,50,26,55,31]) (by decide +kernel)
def s43 := no s41 (single 45)
def s44 := yes B s43 50
theorem p44 : ¬Good B s44 := packet B s44 (inflate [69,37,42,26,58,66,47,68,38,34,67,34,28,67,38,28,47,26,58,42,31]) (by decide +kernel)
def s45 := no s43 (single 50)
theorem p45 : ¬Good B s45 := packet B s45 (inflate [66,55,68,37,38,55,31,70,60,55,42,37,26,66,28,66,28,66,47,66,63,67,63,0,50,47,38,34,68,47,63,59,66,60,66,59,47,10,68,59,50,34,67,34,28,10,67,59,63,66,28,10,66,59,50,47,38,26,55,42,31,58]) (by decide +kernel)
theorem p43 : ¬Good B s43 := divide B s43 50 (by decide) p44 p45
theorem p41 : ¬Good B s41 := divide B s41 45 (by decide) p42 p43
theorem p39 : ¬Good B s39 := divide B s39 38 (by decide) p40 p41
theorem p37 : ¬Good B s37 := divide B s37 26 (by decide) p38 p39
def s46 := no s36 (single 21)
def s47 := yes B s46 22
def s48 := yes B s47 25
theorem p48 : ¬Good B s48 := packet B s48 (inflate [66,43,66,46,66,59,66,59,54,43,38]) (by decide +kernel)
def s49 := no s47 (single 25)
def s50 := yes B s49 37
theorem p50 : ¬Good B s50 := packet B s50 (inflate [69,59,50,43,47,70,50,59,58,47,43,30]) (by decide +kernel)
def s51 := no s49 (single 37)
def s52 := yes B s51 46
theorem p52 : ¬Good B s52 := packet B s52 (inflate [70,60,59,54,50,27,67,59,51,67,6,66,28,67,58,28,51,50,27,54,30]) (by decide +kernel)
def s53 := no s51 (single 46)
theorem p53 : ¬Good B s53 := packet B s53 (inflate [69,37,43,27,59,66,46,68,28,66,28,46,27,59,43,30,66,54,67,39,54,30,70,60,54,43,37,27,66,28,66,28,67,39,35,67,62,58,66,46,11,67,51,35,66,28,11,66,62,0,11,66,58,51,46,39,27,54,43,30,59,50]) (by decide +kernel)
theorem p51 : ¬Good B s51 := divide B s51 46 (by decide) p52 p53
theorem p49 : ¬Good B s49 := divide B s49 37 (by decide) p50 p51
theorem p47 : ¬Good B s47 := divide B s47 25 (by decide) p48 p49
def s54 := no s46 (single 22)
def s55 := yes B s54 25
def s56 := yes B s55 42
theorem p56 : ¬Good B s56 := packet B s56 (inflate [69,54,51,38,46,68,55,50,69,51,50,55,54,46,38,31]) (by decide +kernel)
def s57 := no s55 (single 42)
def s58 := yes B s57 45
theorem p58 : ¬Good B s58 := packet B s58 (inflate [69,53,59,54,51,66,50,67,55,21,66,11,66,11,67,55,54,21,51,50,59,31]) (by decide +kernel)
def s59 := no s57 (single 45)
theorem p59 : ¬Good B s59 := packet B s59 (inflate [68,44,38,54,69,34,21,67,42,21,47,54,38,31,66,59,68,44,42,59,31,68,53,44,38,66,21,66,21,68,47,63,55,66,53,66,53,47,6,68,53,50,34,67,34,21,6,67,55,63,66,21,6,66,55,50,47,42,59,38,31,54,51]) (by decide +kernel)
theorem p57 : ¬Good B s57 := divide B s57 45 (by decide) p58 p59
theorem p55 : ¬Good B s55 := divide B s55 42 (by decide) p56 p57
def s60 := no s54 (single 25)
def s61 := yes B s60 26
def s62 := yes B s61 41
theorem p62 : ¬Good B s62 := packet B s62 (inflate [69,55,50,39,47,70,50,55,54,47,39,30]) (by decide +kernel)
def s63 := no s61 (single 41)
theorem p63 : ¬Good B s63 := packet B s63 (inflate [69,53,58,55,50,66,51,66,10,66,21,67,54,21,51,50,58,30,68,44,39,55,68,21,66,21,46,55,39,30,66,58,67,43,58,30,68,53,44,39,66,21,66,21,67,62,54,66,46,7,67,51,35,66,21,7,66,62,0,7,66,54,51,46,43,58,39,30,55,50,47]) (by decide +kernel)
theorem p61 : ¬Good B s61 := divide B s61 41 (by decide) p62 p63
def s64 := no s60 (single 26)
def s65 := yes B s64 29
def s66 := yes B s65 37
theorem p66 : ¬Good B s66 := packet B s66 (inflate [70,60,58,55,51,42,68,58,50,43,68,59,50,51,68,51,7,50,67,59,44,66,7,66,7,67,59,58,44,51,50,43,42,55,47]) (by decide +kernel)
def s67 := no s65 (single 37)
def s68 := yes B s67 41
theorem p68 : ¬Good B s68 := packet B s68 (inflate [69,53,59,54,51,67,50,39,68,51,11,50,67,55,37,66,11,66,11,67,55,54,37,51,50,39,59,47]) (by decide +kernel)
def s69 := no s67 (single 41)
def s70 := yes B s69 46
theorem p70 : ¬Good B s70 := packet B s70 (inflate [68,51,19,59,68,50,34,58,67,51,19,67,50,34,68,53,51,50,59,58,55,54]) (by decide +kernel)
def s71 := no s69 (single 46)
def s72 := yes B s71 49
theorem p72 : ¬Good B s72 := packet B s72 (inflate [67,46,43,66,39,68,44,43,19,67,37,19,66,44,66,44,37,43,39,59,55]) (by decide +kernel)
def s73 := no s71 (single 49)
def s74 := yes B s73 54
theorem p74 : ¬Good B s74 := packet B s74 (inflate [68,43,11,59,69,60,43,59,58,46]) (by decide +kernel)
def s75 := no s73 (single 54)
def s76 := yes B s75 58
theorem p76 : ¬Good B s76 := packet B s76 (inflate [67,39,7,68,53,39,54,46]) (by decide +kernel)
def s77 := no s75 (single 58)
def s78 := yes B s77 38
theorem p78 : ¬Good B s78 := packet B s78 (inflate [69,58,46,51,19,68,44,54,43,68,31,46,51,68,60,54,66,54,0,51,46,44,43,19,11]) (by decide +kernel)
def s79 := no s77 (single 38)
theorem p79 : ¬Good B s79 := packet B s79 (inflate [69,53,46,51,19,67,37,58,68,53,58,66,58,0,51,46,37,19,7,69,51,53,54,11,68,51,60,58,68,60,58,66,58,54,53,11,7,68,44,54,11,67,37,58,67,44,37,11,7,66,19,66,58,0,19,7,66,19,0,11,66,37,58,54,51,46,43]) (by decide +kernel)
theorem p77 : ¬Good B s77 := divide B s77 38 (by decide) p78 p79
theorem p75 : ¬Good B s75 := divide B s75 58 (by decide) p76 p77
theorem p73 : ¬Good B s73 := divide B s73 54 (by decide) p74 p75
theorem p71 : ¬Good B s71 := divide B s71 49 (by decide) p72 p73
theorem p69 : ¬Good B s69 := divide B s69 46 (by decide) p70 p71
theorem p67 : ¬Good B s67 := divide B s67 41 (by decide) p68 p69
theorem p65 : ¬Good B s65 := divide B s65 37 (by decide) p66 p67
def s80 := no s64 (single 29)
def s81 := yes B s80 30
def s82 := yes B s81 38
theorem p82 : ¬Good B s82 := packet B s82 (inflate [69,59,54,50,43,67,51,42,68,50,6,51,67,51,50,66,6,66,44,67,58,44,51,50,43,42,54,46]) (by decide +kernel)
def s83 := no s81 (single 38)
def s84 := yes B s83 42
theorem p84 : ¬Good B s84 := packet B s84 (inflate [68,58,55,50,66,38,67,10,51,66,10,66,37,67,54,37,51,50,38,58,46]) (by decide +kernel)
def s85 := no s83 (single 42)
def s86 := yes B s85 45
theorem p86 : ¬Good B s86 := packet B s86 (inflate [68,51,35,59,68,50,18,58,67,51,35,66,18,67,51,50,59,58,55,54]) (by decide +kernel)
def s87 := no s85 (single 45)
def s88 := yes B s87 50
theorem p88 : ¬Good B s88 := packet B s88 (inflate [66,42,68,42,18,66,18,66,37,42,38,58,54]) (by decide +kernel)
def s89 := no s87 (single 50)
theorem p89 : ¬Good B s89 := packet B s89 (inflate [67,10,58,68,42,59,58,47,66,6,67,38,55,47,68,47,50,18,67,55,42,67,44,42,18,10,68,47,50,18,66,59,66,37,18,6,68,53,55,10,67,60,59,66,53,10,6,67,55,10,66,59,66,37,10,6,66,6,67,37,59,55,50,47,42,38,58,54]) (by decide +kernel)
theorem p87 : ¬Good B s87 := divide B s87 50 (by decide) p88 p89
theorem p85 : ¬Good B s85 := divide B s85 45 (by decide) p86 p87
theorem p83 : ¬Good B s83 := divide B s83 42 (by decide) p84 p85
theorem p81 : ¬Good B s81 := divide B s81 38 (by decide) p82 p83
def s90 := no s80 (single 30)
def s91 := yes B s90 37
theorem p91 : ¬Good B s91 := packet B s91 (inflate [67,58,55,66,58,68,44,42,58,47,67,55,47,68,55,42,21,66,44,67,63,0,50,18,67,59,63,66,44,10,66,59,50,42,55,47,58,51,43]) (by decide +kernel)
def s92 := no s90 (single 37)
def s93 := yes B s92 38
theorem p93 : ¬Good B s93 := packet B s93 (inflate [67,59,54,66,59,67,43,59,46,66,46,68,54,43,21,66,44,67,62,0,11,66,58,51,43,54,46,59,50,42]) (by decide +kernel)
def s94 := no s92 (single 38)
def s95 := yes B s94 41
theorem p95 : ¬Good B s95 := packet B s95 (inflate [68,37,54,47,67,59,47,67,53,28,68,55,63,66,37,6,66,55,50,59,47,54,51]) (by decide +kernel)
def s96 := no s94 (single 41)
def s97 := yes B s96 42
theorem p97 : ¬Good B s97 := packet B s97 (inflate [67,55,46,66,46,67,53,28,67,62,0,7,66,54,51,58,46,55,50]) (by decide +kernel)
def s98 := no s96 (single 42)
def s99 := yes B s98 45
theorem p99 : ¬Good B s99 := packet B s99 (inflate [68,21,59,55,68,60,59,58,67,53,54,68,28,54,11,67,21,58,67,28,21,11,7,66,35,66,58,0,35,7,66,35,0,11,66,21,58,54,51,59,55,50]) (by decide +kernel)
def s100 := no s98 (single 45)
theorem p100 : ¬Good B s100 := packet B s100 (inflate [67,58,54,67,59,58,66,55,67,55,10,66,59,66,21,10,6,66,6,67,21,59,55,50,58,54,51,68,21,59,55,68,21,58,54,66,59,66,58,69,28,21,59,58,55,54,51,50,47]) (by decide +kernel)
theorem p98 : ¬Good B s98 := divide B s98 45 (by decide) p99 p100
theorem p96 : ¬Good B s96 := divide B s96 42 (by decide) p97 p98
theorem p94 : ¬Good B s94 := divide B s94 41 (by decide) p95 p96
theorem p92 : ¬Good B s92 := divide B s92 38 (by decide) p93 p94
theorem p90 : ¬Good B s90 := divide B s90 37 (by decide) p91 p92
theorem p80 : ¬Good B s80 := divide B s80 30 (by decide) p81 p90
theorem p64 : ¬Good B s64 := divide B s64 29 (by decide) p65 p80
theorem p60 : ¬Good B s60 := divide B s60 26 (by decide) p61 p64
theorem p54 : ¬Good B s54 := divide B s54 25 (by decide) p55 p60
theorem p46 : ¬Good B s46 := divide B s46 22 (by decide) p47 p54
theorem p36 : ¬Good B s36 := divide B s36 21 (by decide) p37 p46
theorem p20 : ¬Good B s20 := divide B s20 14 (by decide) p21 p36
theorem p0 : ¬Good B s0 := divide B s0 13 (by decide) p1 p20
theorem done : ¬normalized 4 := by
  intro h
  apply p0
  change Possible 15 (remaining 2 0 3 (repA 4) (repB 4)) (anchorPool 0 3) (needs 0 3 (repA 4) (repB 4)) (Symmetry.band 2) at h
  have hd : remaining 2 0 3 (repA 4) (repB 4) = 0x6e766e766e766660 := by decide +kernel
  have hw : needs 0 3 (repA 4) (repB 4) = [[0x8181818181818181],[0x1188118811881188]] := by decide +kernel
  rw [hd,hw,band2] at h
  exact h
end PrivateMatch.CompactRoot4

namespace PrivateMatch.CompactRoot5
open Packing Replay Symmetry Classify VerifiedBands
abbrev B := maskBand2
def s0 : State := ⟨15,0x2e742e742e742660,anchorPool 0 3,[[0x8181818181818181],[0x500a500a500a500a]]⟩
def s1 := yes B s0 13
theorem p1 : ¬Good B s1 := packet B s1 (inflate [68,58,67,58,39,38,54,43,68,54,66,43,42,58,39,68,58,22,54,67,26,58,66,26,67,37,66,38,66,21,66,42,38,26,22,58,54,43,39,27,23]) (by decide +kernel)
def s2 := no s0 (single 13)
def s3 := yes B s2 21
theorem p3 : ¬Good B s3 := packet B s3 (inflate [67,42,39,67,46,42,68,51,26,55,66,42,70,38,26,55,42,58,51,46,39,27]) (by decide +kernel)
def s4 := no s2 (single 21)
def s5 := yes B s4 22
theorem p5 : ¬Good B s5 := packet B s5 (inflate [67,43,38,67,43,30,66,30,67,37,27,68,27,54,43,30,59,38,26]) (by decide +kernel)
def s6 := no s4 (single 22)
def s7 := yes B s6 25
theorem p7 : ¬Good B s7 := packet B s7 (inflate [67,46,38,67,51,59,66,38,69,42,59,38,54,51,46,43]) (by decide +kernel)
def s8 := no s6 (single 25)
theorem p8 : ¬Good B s8 := packet B s8 (inflate [67,39,30,66,30,66,39,67,58,39,30,55,42,69,51,43,42,55,68,51,39,59,66,46,66,46,67,19,11,66,7,66,7,66,51,46,43,39,59,55,42,38,69,55,58,51,43,69,54,46,59,42,68,59,54,51,67,46,55,68,51,59,55,69,58,55,54,51,46,43,42,39,38,30,27]) (by decide +kernel)
theorem p6 : ¬Good B s6 := divide B s6 25 (by decide) p7 p8
theorem p4 : ¬Good B s4 := divide B s4 22 (by decide) p5 p6
theorem p2 : ¬Good B s2 := divide B s2 21 (by decide) p3 p4
theorem p0 : ¬Good B s0 := divide B s0 13 (by decide) p1 p2
theorem done : ¬normalized 5 := by
  intro h
  apply p0
  change Possible 15 (remaining 2 0 3 (repA 5) (repB 5)) (anchorPool 0 3) (needs 0 3 (repA 5) (repB 5)) (Symmetry.band 2) at h
  have hd : remaining 2 0 3 (repA 5) (repB 5) = 0x2e742e742e742660 := by decide +kernel
  have hw : needs 0 3 (repA 5) (repB 5) = [[0x8181818181818181],[0x500a500a500a500a]] := by decide +kernel
  rw [hd,hw,band2] at h
  exact h
end PrivateMatch.CompactRoot5

namespace PrivateMatch.CompactRoot6
open Packing Replay Symmetry Classify VerifiedBands
abbrev B := maskBand2
def s0 : State := ⟨15,0x2a7e7e542a767640,anchorPool 0 3,[[0x8181818181818181],[0x550000aa550000aa]]⟩
def s1 := yes B s0 13
def s2 := yes B s1 22
theorem p2 : ¬Good B s2 := packet B s2 (inflate [68,54,26,50,68,58,50,54,66,39,66,26,66,11,68,37,26,58,39,54,50,47,43]) (by decide +kernel)
def s3 := no s1 (single 22)
def s4 := yes B s3 38
theorem p4 : ¬Good B s4 := packet B s4 (inflate [66,43,66,42,69,42,21,58,22,54,50]) (by decide +kernel)
def s5 := no s3 (single 38)
def s6 := yes B s5 42
theorem p6 : ¬Good B s6 := packet B s6 (inflate [66,55,68,53,54,67,28,66,28,55,54,26,58,50]) (by decide +kernel)
def s7 := no s5 (single 42)
theorem p7 : ¬Good B s7 := packet B s7 (inflate [67,58,42,66,42,66,28,67,44,28,42,26,47,68,21,22,47,66,50,69,53,50,42,28,21,68,37,28,21,68,28,55,66,28,0,55,42,37,67,53,55,67,53,44,42,68,37,53,55,67,53,28,18,67,60,44,66,28,18,67,28,21,55,42,26,22,50,47,58,54]) (by decide +kernel)
theorem p5 : ¬Good B s5 := divide B s5 42 (by decide) p6 p7
theorem p3 : ¬Good B s3 := divide B s3 38 (by decide) p4 p5
theorem p1 : ¬Good B s1 := divide B s1 22 (by decide) p2 p3
def s8 := no s0 (single 13)
def s9 := yes B s8 14
def s10 := yes B s9 21
theorem p10 : ¬Good B s10 := packet B s10 (inflate [67,39,51,68,39,26,55,66,26,69,26,58,39,55,51,46,42]) (by decide +kernel)
def s11 := no s9 (single 21)
theorem p11 : ¬Good B s11 := packet B s11 (inflate [66,43,69,54,43,42,51,46,68,37,55,51,67,28,67,28,55,54,51,30,67,44,46,68,28,43,46,30,67,51,68,51,46,44,37,23,66,39,67,39,28,21,68,37,28,21,67,37,35,67,62,58,66,21,19,66,54,0,19,67,58,54,43,39,23,51,46,30,55,42,26]) (by decide +kernel)
theorem p9 : ¬Good B s9 := divide B s9 21 (by decide) p10 p11
def s12 := no s8 (single 14)
def s13 := yes B s12 21
def s14 := yes B s13 38
theorem p14 : ¬Good B s14 := packet B s14 (inflate [67,50,68,50,13,58,46,42]) (by decide +kernel)
def s15 := no s13 (single 38)
theorem p15 : ¬Good B s15 := packet B s15 (inflate [67,58,50,67,50,51,66,28,66,7,67,52,28,51,50,26,55,66,47,67,45,66,28,66,28,47,26,58,42,67,13,55,66,55,67,37,28,13,67,28,13,68,52,50,66,50,47,45,68,60,52,50,67,50,28,10,67,37,45,66,28,10,67,28,13,50,47,26,55,42,58,51,46]) (by decide +kernel)
theorem p13 : ¬Good B s13 := divide B s13 38 (by decide) p14 p15
def s16 := no s12 (single 21)
def s17 := yes B s16 22
theorem p17 : ¬Good B s17 := packet B s17 (inflate [69,47,46,54,43,68,52,54,50,69,28,51,50,54,30,67,37,43,68,28,46,43,30,66,43,66,52,66,54,66,52,45,43,37,66,54,67,37,28,13,67,28,13,67,62,58,66,13,11,66,35,0,11,67,58,51,46,39,54,43,30,50,47,26]) (by decide +kernel)
def s18 := no s16 (single 22)
def s19 := yes B s18 25
theorem p19 : ¬Good B s19 := packet B s19 (inflate [69,13,55,54,46,66,21,67,21,51,50,67,47,54,66,42,66,55,66,52,66,53,47,13,67,50,21,66,21,66,55,50,47,42,54,51,46,43]) (by decide +kernel)
def s20 := no s18 (single 25)
def s21 := yes B s20 29
def s22 := yes B s21 41
theorem p22 : ¬Good B s22 := packet B s22 (inflate [68,52,54,51,68,51,11,50,66,37,66,11,68,54,52,37,51,50,39,47]) (by decide +kernel)
def s23 := no s21 (single 41)
def s24 := yes B s23 46
theorem p24 : ¬Good B s24 := packet B s24 (inflate [67,51,19,67,50,58,66,19,68,53,51,50,58,55,54]) (by decide +kernel)
def s25 := no s23 (single 46)
theorem p25 : ¬Good B s25 := packet B s25 (inflate [66,43,67,43,19,66,19,67,44,37,43,39,55,67,43,11,66,11,67,45,43,58,46,68,46,51,19,67,54,43,67,52,51,67,46,44,43,19,11,68,46,51,19,66,58,67,46,37,19,7,67,54,11,66,58,66,53,11,7,66,11,66,11,7,66,7,67,37,58,54,51,46,43,39,55,50]) (by decide +kernel)
theorem p23 : ¬Good B s23 := divide B s23 46 (by decide) p24 p25
theorem p21 : ¬Good B s21 := divide B s21 41 (by decide) p22 p23
def s26 := no s20 (single 29)
def s27 := yes B s26 38
theorem p27 : ¬Good B s27 := packet B s27 (inflate [67,50,54,66,46,67,43,21,66,13,66,19,67,58,51,43,54,46,50,42]) (by decide +kernel)
def s28 := no s26 (single 38)
def s29 := yes B s28 41
theorem p29 : ¬Good B s29 := packet B s29 (inflate [68,37,54,47,67,13,47,67,52,28,67,55,37,67,11,0,18,13,67,28,13,55,50,47,54,51]) (by decide +kernel)
def s30 := no s28 (single 41)
theorem p30 : ¬Good B s30 := packet B s30 (inflate [67,55,46,67,58,46,66,28,68,54,51,58,46,55,50,67,21,55,67,60,58,66,11,66,11,7,68,21,58,54,51,55,50,67,58,54,68,21,66,21,10,67,21,55,50,58,54,51,68,28,21,55,67,58,54,67,13,58,67,13,58,68,21,13,58,55,54,51,50,47,46,43]) (by decide +kernel)
theorem p28 : ¬Good B s28 := divide B s28 41 (by decide) p29 p30
theorem p26 : ¬Good B s26 := divide B s26 38 (by decide) p27 p28
theorem p20 : ¬Good B s20 := divide B s20 29 (by decide) p21 p26
theorem p18 : ¬Good B s18 := divide B s18 25 (by decide) p19 p20
theorem p16 : ¬Good B s16 := divide B s16 22 (by decide) p17 p18
theorem p12 : ¬Good B s12 := divide B s12 21 (by decide) p13 p16
theorem p8 : ¬Good B s8 := divide B s8 14 (by decide) p9 p12
theorem p0 : ¬Good B s0 := divide B s0 13 (by decide) p1 p8
theorem done : ¬normalized 6 := by
  intro h
  apply p0
  change Possible 15 (remaining 2 0 3 (repA 6) (repB 6)) (anchorPool 0 3) (needs 0 3 (repA 6) (repB 6)) (Symmetry.band 2) at h
  have hd : remaining 2 0 3 (repA 6) (repB 6) = 0x2a7e7e542a767640 := by decide +kernel
  have hw : needs 0 3 (repA 6) (repB 6) = [[0x8181818181818181],[0x550000aa550000aa]] := by decide +kernel
  rw [hd,hw,band2] at h
  exact h
end PrivateMatch.CompactRoot6

namespace PrivateMatch.CompactRoot7
open Packing Replay Symmetry Classify VerifiedBands
abbrev B := maskBand2
def s0 : State := ⟨15,0x47e247e247e24660,anchorPool 0 3,[[0xa005a005a005a005],[0x1818181818181818]]⟩
def s1 := yes B s0 14
theorem p1 : ¬Good B s1 := packet B s1 (inflate [70,58,39,38,55,42,69,43,42,59,38,68,58,23,55,67,27,59,66,27,68,40,39,66,39,66,24,66,43,39,27,23,59,55,42,38,26,22]) (by decide +kernel)
def s2 := no s0 (single 14)
def s3 := yes B s2 21
theorem p3 : ¬Good B s3 := packet B s3 (inflate [67,42,39,67,42,31,67,55,31,67,40,26,69,38,26,55,42,31,58,39,27]) (by decide +kernel)
def s4 := no s2 (single 21)
def s5 := yes B s4 22
theorem p5 : ¬Good B s5 := packet B s5 (inflate [67,43,38,67,47,43,67,27,54,66,43,69,27,54,43,59,50,47,38,26]) (by decide +kernel)
def s6 := no s4 (single 22)
def s7 := yes B s6 25
theorem p7 : ¬Good B s7 := packet B s7 (inflate [67,38,31,67,59,31,66,38,68,42,59,38,31,54,43]) (by decide +kernel)
def s8 := no s6 (single 25)
theorem p8 : ¬Good B s8 := packet B s8 (inflate [67,47,39,66,58,69,58,39,55,50,47,42,69,50,43,42,54,68,50,38,58,66,47,66,47,67,18,10,66,6,66,6,66,50,47,42,38,58,54,43,39,69,55,47,58,43,69,54,59,50,42,68,59,47,54,67,55,50,68,50,58,54,69,58,55,54,50,47,43,42,39,38,31,27]) (by decide +kernel)
theorem p6 : ¬Good B s6 := divide B s6 25 (by decide) p7 p8
theorem p4 : ¬Good B s4 := divide B s4 22 (by decide) p5 p6
theorem p2 : ¬Good B s2 := divide B s2 21 (by decide) p3 p4
theorem p0 : ¬Good B s0 := divide B s0 14 (by decide) p1 p2
theorem done : ¬normalized 7 := by
  intro h
  apply p0
  change Possible 15 (remaining 2 0 3 (repA 7) (repB 7)) (anchorPool 0 3) (needs 0 3 (repA 7) (repB 7)) (Symmetry.band 2) at h
  have hd : remaining 2 0 3 (repA 7) (repB 7) = 0x47e247e247e24660 := by decide +kernel
  have hw : needs 0 3 (repA 7) (repB 7) = [[0xa005a005a005a005],[0x1818181818181818]] := by decide +kernel
  rw [hd,hw,band2] at h
  exact h
end PrivateMatch.CompactRoot7

namespace PrivateMatch.CompactRoot8
open Packing Replay Symmetry Classify VerifiedBands
abbrev B := maskBand2
def s0 : State := ⟨15,0x4eea57724ee25660,anchorPool 0 3,[[0xa005a005a005a005],[0x1111888811118888]]⟩
def s1 := yes B s0 14
def s2 := yes B s1 21
theorem p2 : ¬Good B s2 := packet B s2 (inflate [67,39,27,66,27,67,10,58,67,27,59,66,27,67,26,59,58,39,38,55,42]) (by decide +kernel)
def s3 := no s1 (single 21)
def s4 := yes B s3 25
theorem p4 : ¬Good B s4 := packet B s4 (inflate [66,23,67,54,67,23,55,66,23,66,55,54,43,42,59,38]) (by decide +kernel)
def s5 := no s3 (single 25)
def s6 := yes B s5 37
theorem p6 : ¬Good B s6 := packet B s6 (inflate [68,43,59,66,24,67,24,59,58,23,55]) (by decide +kernel)
def s7 := no s5 (single 37)
theorem p7 : ¬Good B s7 := packet B s7 (inflate [68,39,55,66,28,66,55,54,27,59,66,41,67,28,43,27,66,37,66,39,23,70,6,54,60,58,67,58,54,66,28,66,58,54,43,39,37,68,24,58,54,68,56,54,66,54,43,41,39,66,58,66,41,66,58,54,24,67,54,28,66,28,66,58,54,43,39,27,23,59,55,42]) (by decide +kernel)
theorem p5 : ¬Good B s5 := divide B s5 37 (by decide) p6 p7
theorem p3 : ¬Good B s3 := divide B s3 25 (by decide) p4 p5
theorem p1 : ¬Good B s1 := divide B s1 21 (by decide) p2 p3
def s8 := no s0 (single 14)
def s9 := yes B s8 21
def s10 := yes B s9 26
theorem p10 : ¬Good B s10 := packet B s10 (inflate [67,50,42,66,47,66,58,67,10,67,45,50,47,58,55,42,39]) (by decide +kernel)
def s11 := no s9 (single 26)
def s12 := yes B s11 38
theorem p12 : ¬Good B s12 := packet B s12 (inflate [68,52,58,42,68,13,67,50,13,59,58,42,31]) (by decide +kernel)
def s13 := no s11 (single 38)
theorem p13 : ¬Good B s13 := packet B s13 (inflate [67,37,55,67,13,67,37,13,38,55,31,68,10,42,66,52,67,52,45,42,37,26,67,59,55,67,37,28,13,66,38,67,38,28,13,66,47,67,47,63,66,45,38,34,68,47,63,59,67,47,13,10,67,50,34,66,28,10,66,63,0,10,67,13,59,50,47,38,26,55,42,31,58]) (by decide +kernel)
theorem p11 : ¬Good B s11 := divide B s11 38 (by decide) p12 p13
theorem p9 : ¬Good B s9 := divide B s9 26 (by decide) p10 p11
def s14 := no s8 (single 21)
def s15 := yes B s14 22
theorem p15 : ¬Good B s15 := packet B s15 (inflate [66,43,66,50,66,59,68,50,47,59,54,43,38,66,50,67,13,67,13,59,58,47,43,66,59,68,28,50,27,54,67,59,43,67,39,54,68,37,28,13,68,39,28,13,66,58,0,39,67,60,58,66,13,11,66,37,0,11,66,13,58,39,27,54,43,59,50,47,38,26]) (by decide +kernel)
def s16 := no s14 (single 22)
def s17 := yes B s16 25
theorem p17 : ¬Good B s17 := packet B s17 (inflate [68,52,54,38,68,13,67,50,13,55,54,38,31,67,41,59,67,13,67,41,13,42,59,31,67,52,41,66,6,67,52,45,41,38,66,55,67,41,24,13,67,24,13,68,47,63,55,67,47,13,6,67,50,34,66,24,6,66,63,0,6,67,13,55,50,47,42,59,38,31,54,43]) (by decide +kernel)
def s18 := no s16 (single 25)
def s19 := yes B s18 26
theorem p19 : ¬Good B s19 := packet B s19 (inflate [66,50,67,13,67,13,55,54,47,39,68,24,50,58,67,55,39,67,43,58,68,41,24,13,67,24,13,67,56,54,66,13,7,66,41,0,7,66,13,54,43,58,39,55,50,47,42]) (by decide +kernel)
def s20 := no s18 (single 26)
def s21 := yes B s20 30
def s22 := yes B s21 38
theorem p22 : ¬Good B s22 := packet B s22 (inflate [68,41,59,42,68,52,50,6,67,52,50,66,6,66,52,67,58,52,41,50,43,42,54]) (by decide +kernel)
def s23 := no s21 (single 38)
def s24 := yes B s23 42
theorem p24 : ¬Good B s24 := packet B s24 (inflate [67,55,38,67,50,10,66,10,66,52,67,54,52,37,50,38,58]) (by decide +kernel)
def s25 := no s23 (single 42)
theorem p25 : ¬Good B s25 := packet B s25 (inflate [68,42,10,58,67,10,67,45,42,59,58,47,67,38,6,66,6,67,45,38,55,47,68,47,50,18,67,55,42,68,52,50,66,47,42,41,18,10,68,47,50,18,66,59,67,47,37,18,6,67,55,10,66,59,66,55,10,6,66,10,66,10,6,66,6,67,37,59,55,50,47,42,38,58,54]) (by decide +kernel)
theorem p23 : ¬Good B s23 := divide B s23 42 (by decide) p24 p25
theorem p21 : ¬Good B s21 := divide B s21 38 (by decide) p22 p23
def s26 := no s20 (single 30)
def s27 := yes B s26 37
theorem p27 : ¬Good B s27 := packet B s27 (inflate [69,52,50,58,55,68,13,55,47,67,42,24,66,13,66,63,66,50,18,66,63,0,10,67,13,59,50,42,55,47,58,43]) (by decide +kernel)
def s28 := no s26 (single 37)
def s29 := yes B s28 38
theorem p29 : ¬Good B s29 := packet B s29 (inflate [67,59,54,66,59,66,54,67,41,13,66,52,66,24,0,11,66,13,58,43,54,59,50,42]) (by decide +kernel)
def s30 := no s28 (single 38)
theorem p30 : ¬Good B s30 := packet B s30 (inflate [68,13,59,47,66,28,67,63,0,6,67,13,55,50,59,47,54,67,58,66,13,66,28,0,7,66,13,54,58,55,50,66,58,69,59,55,50,58,54,67,59,55,66,45,66,45,67,28,13,58,59,67,59,58,67,24,13,68,24,13,59,58,55,54,50,47,43,42]) (by decide +kernel)
theorem p28 : ¬Good B s28 := divide B s28 38 (by decide) p29 p30
theorem p26 : ¬Good B s26 := divide B s26 37 (by decide) p27 p28
theorem p20 : ¬Good B s20 := divide B s20 30 (by decide) p21 p26
theorem p18 : ¬Good B s18 := divide B s18 26 (by decide) p19 p20
theorem p16 : ¬Good B s16 := divide B s16 25 (by decide) p17 p18
theorem p14 : ¬Good B s14 := divide B s14 22 (by decide) p15 p16
theorem p8 : ¬Good B s8 := divide B s8 21 (by decide) p9 p14
theorem p0 : ¬Good B s0 := divide B s0 14 (by decide) p1 p8
theorem done : ¬normalized 8 := by
  intro h
  apply p0
  change Possible 15 (remaining 2 0 3 (repA 8) (repB 8)) (anchorPool 0 3) (needs 0 3 (repA 8) (repB 8)) (Symmetry.band 2) at h
  have hd : remaining 2 0 3 (repA 8) (repB 8) = 0x4eea57724ee25660 := by decide +kernel
  have hw : needs 0 3 (repA 8) (repB 8) = [[0xa005a005a005a005],[0x1111888811118888]] := by decide +kernel
  rw [hd,hw,band2] at h
  exact h
end PrivateMatch.CompactRoot8

namespace PrivateMatch.CompactRoot9
open Packing Replay Symmetry Classify VerifiedBands
abbrev B := maskBand2
def s0 : State := ⟨15,0xff00ff00ff00660,anchorPool 0 3,[[0xa005a005a005a005],[0x500a500a500a500a]]⟩
theorem p0 : ¬Good B s0 := packet B s0 (inflate [69,25,66,25,67,38,26,55,42,58,39,27,69,25,66,25,67,39,27,54,43,59,38,26,68,21,67,42,59,38,54,43,68,21,67,43,58,39,55,42,68,55,58,43,68,54,59,42,67,59,54,67,58,55,0,43,42,39,38,27,26,23,22]) (by decide +kernel)
theorem done : ¬normalized 9 := by
  intro h
  apply p0
  change Possible 15 (remaining 2 0 3 (repA 9) (repB 9)) (anchorPool 0 3) (needs 0 3 (repA 9) (repB 9)) (Symmetry.band 2) at h
  have hd : remaining 2 0 3 (repA 9) (repB 9) = 0xff00ff00ff00660 := by decide +kernel
  have hw : needs 0 3 (repA 9) (repB 9) = [[0xa005a005a005a005],[0x500a500a500a500a]] := by decide +kernel
  rw [hd,hw,band2] at h
  exact h
end PrivateMatch.CompactRoot9

namespace PrivateMatch.CompactRoot10
open Packing Replay Symmetry Classify VerifiedBands
abbrev B := maskBand2
def s0 : State := ⟨15,0xfaa55f00fa25460,anchorPool 0 3,[[0xa005a005a005a005],[0x50500a0a50500a0a]]⟩
def s1 := yes B s0 14
theorem p1 : ¬Good B s1 := packet B s1 (inflate [66,58,68,59,58,39,38,68,43,59,38,67,59,58,66,39,66,54,66,41,39,67,54,24,67,28,25,66,25,66,58,54,43,39,27,59,38,26,22]) (by decide +kernel)
def s2 := no s0 (single 14)
def s3 := yes B s2 21
theorem p3 : ¬Good B s3 := packet B s3 (inflate [68,47,58,39,67,59,58,66,38,66,47,66,45,38,67,47,13,67,28,25,66,25,66,59,50,47,38,26,58,39,27]) (by decide +kernel)
def s4 := no s2 (single 21)
def s5 := yes B s4 25
theorem p5 : ¬Good B s5 := packet B s5 (inflate [67,54,38,66,59,66,13,67,50,66,24,6,66,50,47,59,38,54,43]) (by decide +kernel)
def s6 := no s4 (single 25)
def s7 := yes B s6 26
theorem p7 : ¬Good B s7 := packet B s7 (inflate [67,50,58,66,39,66,13,67,54,0,7,66,54,43,58,39,50,47]) (by decide +kernel)
def s8 := no s6 (single 26)
theorem p8 : ¬Good B s8 := packet B s8 (inflate [66,58,66,47,66,24,66,41,67,13,59,50,47,58,43,66,59,67,13,67,58,43,54,59,50,68,25,0,7,66,13,54,58,50,67,59,58,67,25,66,24,6,67,24,59,50,58,54,67,24,59,68,13,58,59,66,13,68,24,13,59,58,54,50,47,43,39,38]) (by decide +kernel)
theorem p6 : ¬Good B s6 := divide B s6 26 (by decide) p7 p8
theorem p4 : ¬Good B s4 := divide B s4 25 (by decide) p5 p6
theorem p2 : ¬Good B s2 := divide B s2 21 (by decide) p3 p4
theorem p0 : ¬Good B s0 := divide B s0 14 (by decide) p1 p2
theorem done : ¬normalized 10 := by
  intro h
  apply p0
  change Possible 15 (remaining 2 0 3 (repA 10) (repB 10)) (anchorPool 0 3) (needs 0 3 (repA 10) (repB 10)) (Symmetry.band 2) at h
  have hd : remaining 2 0 3 (repA 10) (repB 10) = 0xfaa55f00fa25460 := by decide +kernel
  have hw : needs 0 3 (repA 10) (repB 10) = [[0xa005a005a005a005],[0x50500a0a50500a0a]] := by decide +kernel
  rw [hd,hw,band2] at h
  exact h
end PrivateMatch.CompactRoot10

namespace PrivateMatch.CompactRoot11
open Packing Replay Symmetry Classify VerifiedBands
abbrev B := maskBand2
def s0 : State := ⟨15,0xaaa5ff25ff25440,anchorPool 0 3,[[0xa005a005a005a005],[0x555500000000aaaa]]⟩
def s1 := yes B s0 14
def s2 := yes B s1 21
theorem p2 : ¬Good B s2 := packet B s2 (inflate [67,58,67,58,27,67,37,27,68,37,27,26,58,39,38,42]) (by decide +kernel)
def s3 := no s1 (single 21)
def s4 := yes B s3 25
theorem p4 : ¬Good B s4 := packet B s4 (inflate [69,54,23,67,41,23,67,41,23,54,43,42,38]) (by decide +kernel)
def s5 := no s3 (single 25)
def s6 := yes B s5 37
theorem p6 : ¬Good B s6 := packet B s6 (inflate [67,58,43,67,24,21,68,42,24,21,58,23]) (by decide +kernel)
def s7 := no s5 (single 37)
def s8 := yes B s7 41
theorem p8 : ¬Good B s8 := packet B s8 (inflate [67,54,39,67,28,25,67,28,25,54,27]) (by decide +kernel)
def s9 := no s7 (single 41)
theorem p9 : ¬Good B s9 := packet B s9 (inflate [68,43,60,58,68,54,60,58,67,60,58,66,54,66,25,66,58,54,43,40,39,37,66,41,66,21,66,21,58,54,66,54,66,54,67,54,44,43,41,39,67,60,58,66,58,66,41,66,58,54,24,21,66,54,67,54,28,25,66,41,67,41,28,25,67,24,21,67,24,21,58,54,43,39,27,23]) (by decide +kernel)
theorem p7 : ¬Good B s7 := divide B s7 41 (by decide) p8 p9
theorem p5 : ¬Good B s5 := divide B s5 37 (by decide) p6 p7
theorem p3 : ¬Good B s3 := divide B s3 25 (by decide) p4 p5
theorem p1 : ¬Good B s1 := divide B s1 21 (by decide) p2 p3
def s10 := no s0 (single 14)
def s11 := yes B s10 21
def s12 := yes B s11 26
theorem p12 : ¬Good B s12 := packet B s12 (inflate [67,50,42,66,47,66,47,67,52,50,67,45,50,47,58,42,39]) (by decide +kernel)
def s13 := no s11 (single 26)
def s14 := yes B s13 38
theorem p14 : ¬Good B s14 := packet B s14 (inflate [68,52,58,42,67,13,67,50,13,58,42,31]) (by decide +kernel)
def s15 := no s13 (single 38)
theorem p15 : ¬Good B s15 := packet B s15 (inflate [67,40,37,66,13,68,40,37,13,38,31,67,52,45,67,52,42,66,42,68,52,45,42,40,37,26,66,28,68,37,28,25,13,67,45,47,67,13,47,67,50,0,47,45,38,34,67,52,66,60,47,13,67,34,50,66,50,66,60,66,50,34,28,25,67,28,25,68,28,25,13,50,47,38,26,42,31,58]) (by decide +kernel)
theorem p13 : ¬Good B s13 := divide B s13 38 (by decide) p14 p15
theorem p11 : ¬Good B s11 := divide B s11 26 (by decide) p12 p13
def s16 := no s10 (single 21)
def s17 := yes B s16 22
def s18 := yes B s17 25
theorem p18 : ¬Good B s18 := packet B s18 (inflate [66,43,66,50,66,47,67,52,50,67,45,50,47,54,43,38]) (by decide +kernel)
def s19 := no s17 (single 25)
theorem p19 : ¬Good B s19 := packet B s19 (inflate [66,50,66,58,66,13,67,50,13,58,47,43,67,28,25,66,50,68,28,25,50,27,54,68,25,27,43,66,54,68,37,28,25,13,66,39,68,39,28,25,13,67,45,39,66,58,0,11,67,40,37,66,13,11,67,25,13,58,39,27,54,43,50,47,38]) (by decide +kernel)
theorem p17 : ¬Good B s17 := divide B s17 25 (by decide) p18 p19
def s20 := no s16 (single 22)
def s21 := yes B s20 25
theorem p21 : ¬Good B s21 := packet B s21 (inflate [68,52,54,38,67,13,67,50,13,54,38,31,67,44,41,66,13,68,44,41,13,42,31,66,41,66,52,68,52,45,44,41,38,68,24,21,13,67,52,66,56,47,13,67,34,50,66,50,66,56,66,50,34,24,21,67,24,21,68,24,21,13,50,47,42,38,31,54,43]) (by decide +kernel)
def s22 := no s20 (single 25)
def s23 := yes B s22 26
theorem p23 : ¬Good B s23 := packet B s23 (inflate [66,50,66,54,66,13,67,50,13,54,47,39,66,21,68,24,21,50,58,67,21,39,68,24,21,13,67,21,13,66,54,0,7,67,44,41,66,13,7,67,21,13,54,43,58,39,50,47,42]) (by decide +kernel)
def s24 := no s22 (single 26)
def s25 := yes B s24 30
def s26 := yes B s25 38
theorem p26 : ¬Good B s26 := packet B s26 (inflate [68,44,41,42,67,52,50,67,52,50,66,41,66,52,67,52,44,41,50,43,42,54]) (by decide +kernel)
def s27 := no s25 (single 38)
theorem p27 : ¬Good B s27 := packet B s27 (inflate [67,37,38,67,52,50,66,37,66,52,67,52,40,37,50,38,58,67,42,58,68,45,42,58,47,66,38,67,45,38,47,68,44,41,42,66,50,66,50,67,47,44,42,41,18,67,40,37,66,50,67,47,40,37,18,67,60,56,67,40,37,66,44,67,41,40,37,50,47,42,38,58,54,43]) (by decide +kernel)
theorem p25 : ¬Good B s25 := divide B s25 38 (by decide) p26 p27
def s28 := no s24 (single 30)
def s29 := yes B s28 37
theorem p29 : ¬Good B s29 := packet B s29 (inflate [68,29,50,58,68,21,13,47,68,29,24,21,66,29,66,29,18,67,41,29,68,24,21,13,50,42,47,58,43]) (by decide +kernel)
def s30 := no s28 (single 37)
def s31 := yes B s30 38
theorem p31 : ¬Good B s31 := packet B s31 (inflate [68,29,50,54,66,43,68,41,29,13,66,29,67,24,21,66,13,11,67,21,13,58,43,54,50,42]) (by decide +kernel)
def s32 := no s30 (single 38)
theorem p32 : ¬Good B s32 := packet B s32 (inflate [68,25,13,47,67,28,25,67,37,29,68,28,25,13,50,47,54,68,29,13,67,28,25,66,13,7,67,25,13,54,58,50,67,29,58,66,29,67,24,21,66,28,67,25,24,21,50,58,54,67,24,21,66,29,68,28,25,13,58,68,24,21,13,67,28,67,25,24,21,13,58,54,50,47,43,42]) (by decide +kernel)
theorem p30 : ¬Good B s30 := divide B s30 38 (by decide) p31 p32
theorem p28 : ¬Good B s28 := divide B s28 37 (by decide) p29 p30
theorem p24 : ¬Good B s24 := divide B s24 30 (by decide) p25 p28
theorem p22 : ¬Good B s22 := divide B s22 26 (by decide) p23 p24
theorem p20 : ¬Good B s20 := divide B s20 25 (by decide) p21 p22
theorem p16 : ¬Good B s16 := divide B s16 22 (by decide) p17 p20
theorem p10 : ¬Good B s10 := divide B s10 21 (by decide) p11 p16
theorem p0 : ¬Good B s0 := divide B s0 14 (by decide) p1 p10
theorem done : ¬normalized 11 := by
  intro h
  apply p0
  change Possible 15 (remaining 2 0 3 (repA 11) (repB 11)) (anchorPool 0 3) (needs 0 3 (repA 11) (repB 11)) (Symmetry.band 2) at h
  have hd : remaining 2 0 3 (repA 11) (repB 11) = 0xaaa5ff25ff25440 := by decide +kernel
  have hw : needs 0 3 (repA 11) (repB 11) = [[0xa005a005a005a005],[0x555500000000aaaa]] := by decide +kernel
  rw [hd,hw,band2] at h
  exact h
end PrivateMatch.CompactRoot11

namespace PrivateMatch.CompactRoot12
open Packing Replay Symmetry Classify VerifiedBands
abbrev B := maskBand2
def s0 : State := ⟨15,0x4ff24ff24ff24660,anchorPool 0 3,[[0xa005a005a005a005],[0x300c300c300c300c]]⟩
def s1 := yes B s0 14
def s2 := yes B s1 21
theorem p2 : ¬Good B s2 := packet B s2 (inflate [69,59,55,39,27,67,38,27,68,26,10,58,69,58,57,27,59,67,37,27,66,10,69,40,37,27,26,59,58,39,38,55,42]) (by decide +kernel)
def s3 := no s1 (single 21)
def s4 := yes B s3 25
theorem p4 : ¬Good B s4 := packet B s4 (inflate [68,55,43,23,66,23,67,6,54,69,54,53,23,55,67,41,23,69,44,41,23,55,54,43,42,59,38]) (by decide +kernel)
def s5 := no s3 (single 25)
def s6 := yes B s5 37
theorem p6 : ¬Good B s6 := packet B s6 (inflate [70,58,57,43,59,67,24,21,66,10,66,57,66,57,67,43,42,24,21,59,58,23,55]) (by decide +kernel)
def s7 := no s5 (single 37)
def s8 := yes B s7 41
theorem p8 : ¬Good B s8 := packet B s8 (inflate [70,54,53,39,55,67,28,25,67,53,67,39,28,25,55,54,27,59]) (by decide +kernel)
def s9 := no s7 (single 41)
def s10 := yes B s9 54
theorem p10 : ¬Good B s10 := packet B s10 (inflate [68,44,43,41,67,28,25,66,41,66,41,67,44,41,28,25,43,27]) (by decide +kernel)
def s11 := no s9 (single 54)
def s12 := yes B s11 58
theorem p12 : ¬Good B s12 := packet B s12 (inflate [68,40,39,37,67,24,21,66,37,67,37,24,21,39,23]) (by decide +kernel)
def s13 := no s11 (single 58)
def s14 := yes B s13 22
theorem p14 : ¬Good B s14 := packet B s14 (inflate [70,25,43,60,57,58,71,27,6,54,60,57,58,68,60,57,58,68,25,58,54,67,28,25,67,6,66,60,58,57,54,43,40,39,37]) (by decide +kernel)
def s15 := no s13 (single 22)
def s16 := yes B s15 26
theorem p16 : ¬Good B s16 := packet B s16 (inflate [66,41,66,21,66,41,67,41,24,21,58,54,68,56,53,54,69,58,56,53,54,67,53,54,67,10,66,56,54,53,44,43,41,39]) (by decide +kernel)
def s17 := no s15 (single 26)
theorem p17 : ¬Good B s17 := packet B s17 (inflate [69,41,60,57,58,68,60,57,58,67,44,41,67,6,66,60,58,57,54,24,21,68,56,53,54,67,53,54,67,10,66,56,54,53,28,25,67,44,41,68,44,41,28,25,66,37,67,37,24,21,67,57,40,66,37,66,25,24,21,58,54,43,39]) (by decide +kernel)
theorem p15 : ¬Good B s15 := divide B s15 26 (by decide) p16 p17
theorem p13 : ¬Good B s13 := divide B s13 22 (by decide) p14 p15
theorem p11 : ¬Good B s11 := divide B s11 58 (by decide) p12 p13
theorem p9 : ¬Good B s9 := divide B s9 54 (by decide) p10 p11
theorem p7 : ¬Good B s7 := divide B s7 41 (by decide) p8 p9
theorem p5 : ¬Good B s5 := divide B s5 37 (by decide) p6 p7
theorem p3 : ¬Good B s3 := divide B s3 25 (by decide) p4 p5
theorem p1 : ¬Good B s1 := divide B s1 21 (by decide) p2 p3
def s18 := no s0 (single 14)
def s19 := yes B s18 21
def s20 := yes B s19 26
theorem p20 : ¬Good B s20 := packet B s20 (inflate [67,50,42,66,47,66,58,66,58,55,42,39]) (by decide +kernel)
def s21 := no s19 (single 26)
def s22 := yes B s21 38
theorem p22 : ¬Good B s22 := packet B s22 (inflate [66,42,69,50,59,58,42,31]) (by decide +kernel)
def s23 := no s21 (single 38)
def s24 := yes B s23 57
theorem p24 : ¬Good B s24 := packet B s24 (inflate [66,55,68,63,0,37,38,55,31]) (by decide +kernel)
def s25 := no s23 (single 57)
def s26 := yes B s25 30
theorem p26 : ¬Good B s26 := packet B s26 (inflate [70,60,57,10,42,68,60,10,42,69,60,57,55,42,40,37,26]) (by decide +kernel)
def s27 := no s25 (single 30)
theorem p27 : ¬Good B s27 := packet B s27 (inflate [67,55,47,66,47,66,59,66,40,37,28,25,66,50,68,50,38,28,25,66,47,67,47,63,66,47,38,34,68,47,63,59,67,60,57,67,59,57,47,10,69,59,57,50,34,67,34,50,66,50,66,34,28,25,10,67,59,63,66,63,66,28,25,10,67,25,59,50,47,38,26,55,42]) (by decide +kernel)
theorem p25 : ¬Good B s25 := divide B s25 30 (by decide) p26 p27
theorem p23 : ¬Good B s23 := divide B s23 57 (by decide) p24 p25
theorem p21 : ¬Good B s21 := divide B s21 38 (by decide) p22 p23
theorem p19 : ¬Good B s19 := divide B s19 26 (by decide) p20 p21
def s28 := no s18 (single 21)
def s29 := yes B s28 22
def s30 := yes B s29 25
theorem p30 : ¬Good B s30 := packet B s30 (inflate [66,43,66,50,66,59,66,59,54,43,38]) (by decide +kernel)
def s31 := no s29 (single 25)
def s32 := yes B s31 37
theorem p32 : ¬Good B s32 := packet B s32 (inflate [66,50,69,50,59,58,47,43]) (by decide +kernel)
def s33 := no s31 (single 37)
def s34 := yes B s33 46
theorem p34 : ¬Good B s34 := packet B s34 (inflate [68,28,25,59,68,25,6,66,6,66,6,66,58,28,25,50,27,54]) (by decide +kernel)
def s35 := no s33 (single 46)
theorem p35 : ¬Good B s35 := packet B s35 (inflate [67,28,25,68,6,66,28,25,27,59,43,67,39,54,67,37,54,66,54,66,58,66,40,37,28,25,66,60,68,57,39,28,25,66,58,0,39,68,60,57,58,67,58,57,11,67,40,37,66,37,11,66,37,66,28,25,58,39,27,54,43,59,50]) (by decide +kernel)
theorem p33 : ¬Good B s33 := divide B s33 46 (by decide) p34 p35
theorem p31 : ¬Good B s31 := divide B s31 37 (by decide) p32 p33
theorem p29 : ¬Good B s29 := divide B s29 25 (by decide) p30 p31
def s36 := no s28 (single 22)
def s37 := yes B s36 25
def s38 := yes B s37 42
theorem p38 : ¬Good B s38 := packet B s38 (inflate [66,38,69,50,55,54,38,31]) (by decide +kernel)
def s39 := no s37 (single 42)
def s40 := yes B s39 53
theorem p40 : ¬Good B s40 := packet B s40 (inflate [66,59,68,63,0,41,42,59,31]) (by decide +kernel)
def s41 := no s39 (single 53)
theorem p41 : ¬Good B s41 := packet B s41 (inflate [66,41,68,56,53,6,67,56,6,66,59,67,59,56,53,44,41,38,67,59,47,66,47,67,44,41,24,21,66,50,67,42,24,21,68,47,63,55,67,56,53,67,55,53,47,6,69,55,53,50,34,67,34,50,66,50,66,34,24,21,6,67,55,63,66,63,66,24,21,6,67,21,55,50,47,42,59,38,31]) (by decide +kernel)
theorem p39 : ¬Good B s39 := divide B s39 53 (by decide) p40 p41
theorem p37 : ¬Good B s37 := divide B s37 42 (by decide) p38 p39
def s42 := no s36 (single 25)
def s43 := yes B s42 26
theorem p43 : ¬Good B s43 := packet B s43 (inflate [66,50,69,50,55,54,47,39,67,21,55,67,21,10,66,10,66,10,66,54,24,21,50,58,66,21,67,10,66,24,21,55,39,67,43,58,67,41,58,66,58,67,44,41,24,21,66,56,67,43,24,21,68,56,53,54,67,54,53,7,67,44,41,66,41,7,66,41,66,24,21,54,43,58,39,55,50,47,42]) (by decide +kernel)
def s44 := no s42 (single 26)
def s45 := yes B s44 30
def s46 := yes B s45 38
theorem p46 : ¬Good B s46 := packet B s46 (inflate [69,44,41,59,42,67,50,6,66,50,67,41,6,66,6,66,6,66,58,44,41,50,43,42,54]) (by decide +kernel)
def s47 := no s45 (single 38)
def s48 := yes B s47 42
theorem p48 : ¬Good B s48 := packet B s48 (inflate [68,37,55,38,67,50,10,67,37,10,66,10,66,10,66,54,40,37,50,38,58]) (by decide +kernel)
def s49 := no s47 (single 42)
def s50 := yes B s49 53
theorem p50 : ¬Good B s50 := packet B s50 (inflate [69,57,42,10,58,69,57,42,59,58,47]) (by decide +kernel)
def s51 := no s49 (single 53)
def s52 := yes B s51 57
theorem p52 : ¬Good B s52 := packet B s52 (inflate [68,53,38,6,68,53,38,55,47]) (by decide +kernel)
def s53 := no s51 (single 57)
def s54 := yes B s53 37
theorem p54 : ¬Good B s54 := packet B s54 (inflate [70,59,57,47,50,18,68,41,55,42,67,55,50,66,50,66,50,66,55,0,47,44,42,41,18,10]) (by decide +kernel)
def s55 := no s53 (single 37)
def s56 := yes B s55 41
theorem p56 : ¬Good B s56 := packet B s56 (inflate [70,55,53,47,50,18,67,37,59,67,59,50,66,50,66,59,0,47,40,37,18,6]) (by decide +kernel)
def s57 := no s55 (single 41)
theorem p57 : ¬Good B s57 := packet B s57 (inflate [70,50,56,53,55,10,69,50,60,57,59,67,57,59,67,57,59,66,59,66,57,56,55,53,10,6,69,44,41,55,10,68,40,37,59,67,44,41,67,41,40,37,10,6,66,18,0,6,66,18,0,10,67,18,0,10,44,66,41,0,40,37,59,55,50,47]) (by decide +kernel)
theorem p55 : ¬Good B s55 := divide B s55 41 (by decide) p56 p57
theorem p53 : ¬Good B s53 := divide B s53 37 (by decide) p54 p55
theorem p51 : ¬Good B s51 := divide B s51 57 (by decide) p52 p53
theorem p49 : ¬Good B s49 := divide B s49 53 (by decide) p50 p51
theorem p47 : ¬Good B s47 := divide B s47 42 (by decide) p48 p49
theorem p45 : ¬Good B s45 := divide B s45 38 (by decide) p46 p47
def s58 := no s44 (single 30)
def s59 := yes B s58 37
theorem p59 : ¬Good B s59 := packet B s59 (inflate [67,58,55,67,55,47,67,57,10,66,10,68,57,55,42,24,21,67,44,41,66,18,67,59,63,66,63,66,44,41,10,68,24,21,59,50,42,55,47,58,43]) (by decide +kernel)
def s60 := no s58 (single 37)
def s61 := yes B s60 38
theorem p61 : ¬Good B s61 := packet B s61 (inflate [67,59,54,68,41,43,59,66,54,68,57,44,41,68,24,21,66,21,11,66,57,67,41,24,21,58,43,54,59,50,42]) (by decide +kernel)
def s62 := no s60 (single 38)
def s63 := yes B s62 41
theorem p63 : ¬Good B s63 := packet B s63 (inflate [67,59,47,67,53,6,66,6,67,56,53,28,25,66,37,67,55,63,66,63,66,40,37,6,68,28,25,55,50,59,47,54]) (by decide +kernel)
def s64 := no s62 (single 41)
def s65 := yes B s64 42
theorem p65 : ¬Good B s65 := packet B s65 (inflate [67,37,55,66,58,67,40,37,67,28,25,66,25,7,66,53,67,37,28,25,54,58,55,50]) (by decide +kernel)
def s66 := no s64 (single 42)
def s67 := yes B s66 46
theorem p67 : ¬Good B s67 := packet B s67 (inflate [68,57,59,58,67,53,55,69,28,25,55,10,68,24,21,59,67,28,25,67,25,24,21,10,6,66,34,0,6,66,34,0,10,67,34,0,10,28,66,25,0,24,21,59,55,50,58,54]) (by decide +kernel)
def s68 := no s66 (single 46)
theorem p68 : ¬Good B s68 := packet B s68 (inflate [69,40,0,10,28,66,25,0,24,21,59,55,69,41,0,7,44,66,41,66,41,28,25,58,59,69,28,25,59,58,67,37,0,11,40,66,37,66,37,24,21,67,24,21,68,57,40,28,67,37,25,66,44,0,25,24,21,59,58,55,54,50]) (by decide +kernel)
theorem p66 : ¬Good B s66 := divide B s66 46 (by decide) p67 p68
theorem p64 : ¬Good B s64 := divide B s64 42 (by decide) p65 p66
theorem p62 : ¬Good B s62 := divide B s62 41 (by decide) p63 p64
theorem p60 : ¬Good B s60 := divide B s60 38 (by decide) p61 p62
theorem p58 : ¬Good B s58 := divide B s58 37 (by decide) p59 p60
theorem p44 : ¬Good B s44 := divide B s44 30 (by decide) p45 p58
theorem p42 : ¬Good B s42 := divide B s42 26 (by decide) p43 p44
theorem p36 : ¬Good B s36 := divide B s36 25 (by decide) p37 p42
theorem p28 : ¬Good B s28 := divide B s28 22 (by decide) p29 p36
theorem p18 : ¬Good B s18 := divide B s18 21 (by decide) p19 p28
theorem p0 : ¬Good B s0 := divide B s0 14 (by decide) p1 p18
theorem done : ¬normalized 12 := by
  intro h
  apply p0
  change Possible 15 (remaining 2 0 3 (repA 12) (repB 12)) (anchorPool 0 3) (needs 0 3 (repA 12) (repB 12)) (Symmetry.band 2) at h
  have hd : remaining 2 0 3 (repA 12) (repB 12) = 0x4ff24ff24ff24660 := by decide +kernel
  have hw : needs 0 3 (repA 12) (repB 12) = [[0xa005a005a005a005],[0x300c300c300c300c]] := by decide +kernel
  rw [hd,hw,band2] at h
  exact h
end PrivateMatch.CompactRoot12

namespace PrivateMatch.CompactRoot13
open Packing Replay Symmetry Classify VerifiedBands
abbrev B := maskBand2
def s0 : State := ⟨15,0x4fca53f24fc25260,anchorPool 0 3,[[0xa005a005a005a005],[0x30300c0c30300c0c]]⟩
def s1 := yes B s0 14
def s2 := yes B s1 25
theorem p2 : ¬Good B s2 := packet B s2 (inflate [66,23,67,6,68,41,23,55,42,59,38]) (by decide +kernel)
def s3 := no s1 (single 25)
def s4 := yes B s3 37
theorem p4 : ¬Good B s4 := packet B s4 (inflate [69,58,57,59,66,24,68,42,24,59,58,23,55]) (by decide +kernel)
def s5 := no s3 (single 37)
theorem p5 : ¬Good B s5 := packet B s5 (inflate [67,55,68,28,25,55,27,59,67,41,67,41,28,25,27,67,39,37,67,24,39,23,67,57,58,69,6,60,57,58,66,58,67,6,66,60,58,57,40,39,37,67,24,58,67,56,41,39,66,58,67,58,57,24,67,37,24,66,37,67,28,25,24,58,39,27,23,59,55,42]) (by decide +kernel)
theorem p3 : ¬Good B s3 := divide B s3 37 (by decide) p4 p5
theorem p1 : ¬Good B s1 := divide B s1 25 (by decide) p2 p3
def s6 := no s0 (single 14)
def s7 := yes B s6 22
theorem p7 : ¬Good B s7 := packet B s7 (inflate [68,6,67,45,50,47,59,38,67,13,68,50,13,59,58,47,66,50,66,6,66,52,67,52,28,25,50,27,69,28,25,27,59,67,13,39,67,13,58,67,52,45,39,66,58,67,58,57,13,67,37,13,66,40,67,28,25,13,58,39,27,59,50,47,38,26]) (by decide +kernel)
def s8 := no s6 (single 22)
def s9 := yes B s8 25
theorem p9 : ¬Good B s9 := packet B s9 (inflate [67,52,41,66,6,66,59,67,56,52,45,41,38,66,55,67,41,24,13,67,24,13,68,47,63,55,66,55,67,55,47,13,6,67,50,34,67,34,24,6,66,63,66,24,6,67,13,55,50,47,42,59,38,31]) (by decide +kernel)
def s10 := no s8 (single 25)
def s11 := yes B s10 26
theorem p11 : ¬Good B s11 := packet B s11 (inflate [67,52,66,13,67,50,13,55,47,39,67,10,67,52,24,50,58,68,24,55,39,67,13,58,67,24,13,66,13,66,24,67,41,24,13,58,39,55,50,47,42]) (by decide +kernel)
def s12 := no s10 (single 26)
def s13 := yes B s12 30
def s14 := yes B s13 38
theorem p14 : ¬Good B s14 := packet B s14 (inflate [68,52,50,6,67,41,6,66,52,68,59,58,52,41,50,42]) (by decide +kernel)
def s15 := no s13 (single 38)
def s16 := yes B s15 57
theorem p16 : ¬Good B s16 := packet B s16 (inflate [68,55,38,6,67,38,6,68,56,45,38,55,47]) (by decide +kernel)
def s17 := no s15 (single 57)
def s18 := yes B s17 37
theorem p18 : ¬Good B s18 := packet B s18 (inflate [69,52,47,50,18,68,41,55,42,69,47,52,50,66,55,66,50,47,42,41,18,10]) (by decide +kernel)
def s19 := no s17 (single 37)
def s20 := yes B s19 41
theorem p20 : ¬Good B s20 := packet B s20 (inflate [70,55,52,47,50,18,68,40,37,59,67,52,50,66,50,66,59,66,50,47,40,37,18,6]) (by decide +kernel)
def s21 := no s19 (single 41)
theorem p21 : ¬Good B s21 := packet B s21 (inflate [69,50,56,55,10,68,60,57,59,67,57,59,67,57,56,55,10,6,68,41,55,10,67,37,59,67,40,37,10,6,67,45,18,67,57,59,66,45,18,6,66,18,0,10,66,52,67,41,40,37,59,55,50,47]) (by decide +kernel)
theorem p19 : ¬Good B s19 := divide B s19 41 (by decide) p20 p21
theorem p17 : ¬Good B s17 := divide B s17 37 (by decide) p18 p19
theorem p15 : ¬Good B s15 := divide B s15 57 (by decide) p16 p17
theorem p13 : ¬Good B s13 := divide B s13 38 (by decide) p14 p15
def s22 := no s12 (single 30)
def s23 := yes B s22 37
theorem p23 : ¬Good B s23 := packet B s23 (inflate [68,13,55,47,66,10,67,52,42,24,67,41,13,67,59,63,66,63,66,52,50,18,67,59,63,66,41,10,68,24,13,59,50,42,55,47,58]) (by decide +kernel)
def s24 := no s22 (single 37)
def s25 := yes B s24 38
theorem p25 : ¬Good B s25 := packet B s25 (inflate [67,50,59,66,59,67,13,67,24,13,58,59,50,42]) (by decide +kernel)
def s26 := no s24 (single 38)
def s27 := yes B s26 41
theorem p27 : ¬Good B s27 := packet B s27 (inflate [66,6,67,52,28,25,66,13,67,55,63,66,37,6,66,18,0,6,67,25,13,55,50,59,47]) (by decide +kernel)
def s28 := no s26 (single 41)
theorem p28 : ¬Good B s28 := packet B s28 (inflate [67,56,55,67,55,10,66,59,66,24,10,6,66,34,66,59,0,34,6,68,25,24,59,55,50,58,66,25,68,25,24,59,55,66,45,68,25,13,59,58,66,24,67,37,24,13,66,13,67,28,24,66,25,67,28,25,24,13,59,58,55,50,47]) (by decide +kernel)
theorem p26 : ¬Good B s26 := divide B s26 41 (by decide) p27 p28
theorem p24 : ¬Good B s24 := divide B s24 38 (by decide) p25 p26
theorem p22 : ¬Good B s22 := divide B s22 37 (by decide) p23 p24
theorem p12 : ¬Good B s12 := divide B s12 30 (by decide) p13 p22
theorem p10 : ¬Good B s10 := divide B s10 26 (by decide) p11 p12
theorem p8 : ¬Good B s8 := divide B s8 25 (by decide) p9 p10
theorem p6 : ¬Good B s6 := divide B s6 22 (by decide) p7 p8
theorem p0 : ¬Good B s0 := divide B s0 14 (by decide) p1 p6
theorem done : ¬normalized 13 := by
  intro h
  apply p0
  change Possible 15 (remaining 2 0 3 (repA 13) (repB 13)) (anchorPool 0 3) (needs 0 3 (repA 13) (repB 13)) (Symmetry.band 2) at h
  have hd : remaining 2 0 3 (repA 13) (repB 13) = 0x4fca53f24fc25260 := by decide +kernel
  have hw : needs 0 3 (repA 13) (repB 13) = [[0xa005a005a005a005],[0x30300c0c30300c0c]] := by decide +kernel
  rw [hd,hw,band2] at h
  exact h
end PrivateMatch.CompactRoot13

namespace PrivateMatch.CompactRoot14
open Packing Replay Symmetry Classify VerifiedBands
abbrev B := maskBand2
def s0 : State := ⟨15,0x4cc85ff25ff21220,anchorPool 0 3,[[0xa005a005a005a005],[0x333300000000cccc]]⟩
def s1 := yes B s0 21
def s2 := yes B s1 26
theorem p2 : ¬Good B s2 := packet B s2 (inflate [67,13,42,66,47,66,13,66,10,67,52,45,47,55,42,39]) (by decide +kernel)
def s3 := no s1 (single 26)
def s4 := yes B s3 38
theorem p4 : ¬Good B s4 := packet B s4 (inflate [67,52,42,67,13,67,60,13,59,42,31]) (by decide +kernel)
def s5 := no s3 (single 38)
theorem p5 : ¬Good B s5 := packet B s5 (inflate [66,45,67,10,42,66,42,68,52,45,42,40,37,26,66,55,68,37,28,25,13,66,38,68,38,28,25,13,68,59,63,47,66,63,67,47,45,38,34,68,47,63,59,67,47,13,10,68,59,52,34,67,28,25,10,67,37,34,66,13,10,68,28,25,13,59,47,38,26,55,42,31]) (by decide +kernel)
theorem p3 : ¬Good B s3 := divide B s3 38 (by decide) p4 p5
theorem p1 : ¬Good B s1 := divide B s1 26 (by decide) p2 p3
def s6 := no s0 (single 21)
def s7 := yes B s6 22
theorem p7 : ¬Good B s7 := packet B s7 (inflate [66,43,66,13,67,6,67,52,45,47,59,43,38,66,13,67,13,67,60,13,59,47,43,67,52,67,52,28,25,27,68,37,13,39,67,40,28,66,52,68,40,37,28,25,13,67,52,13,67,52,45,39,67,60,13,66,40,66,45,67,37,28,25,13,39,27,43,59,47,38,26]) (by decide +kernel)
def s8 := no s6 (single 22)
def s9 := yes B s8 25
theorem p9 : ¬Good B s9 := packet B s9 (inflate [67,52,38,67,13,67,56,13,55,38,31,67,44,41,66,6,68,52,45,44,41,38,68,24,21,13,68,24,21,13,68,47,63,55,67,47,13,6,68,55,52,34,67,24,21,6,67,41,34,66,13,6,68,24,21,13,55,47,42,59,38,31,43]) (by decide +kernel)
def s10 := no s8 (single 25)
def s11 := yes B s10 26
theorem p11 : ¬Good B s11 := packet B s11 (inflate [66,13,67,13,67,56,13,55,47,39,66,52,67,52,24,21,68,41,13,43,66,24,66,52,67,41,24,21,13,67,56,13,66,44,66,45,67,41,24,21,13,43,39,55,47,42]) (by decide +kernel)
def s12 := no s10 (single 26)
def s13 := yes B s12 30
def s14 := yes B s13 38
theorem p14 : ¬Good B s14 := packet B s14 (inflate [67,52,6,66,52,67,6,52,66,52,67,59,52,44,41,43,42]) (by decide +kernel)
def s15 := no s13 (single 38)
theorem p15 : ¬Good B s15 := packet B s15 (inflate [67,52,10,67,10,52,66,52,67,55,52,40,37,38,68,52,47,18,68,41,55,42,67,52,66,44,42,41,18,10,68,52,47,18,67,37,59,67,40,37,18,6,67,55,10,66,59,66,55,10,6,66,18,66,59,0,18,6,66,18,0,10,66,44,67,41,40,37,59,55,47,42,38,43]) (by decide +kernel)
theorem p13 : ¬Good B s13 := divide B s13 38 (by decide) p14 p15
def s16 := no s12 (single 30)
def s17 := yes B s16 37
theorem p17 : ¬Good B s17 := packet B s17 (inflate [68,52,29,55,66,10,67,29,24,21,67,29,13,67,59,63,66,29,18,67,21,18,66,13,10,68,24,21,13,59,42,55,47,43]) (by decide +kernel)
def s18 := no s16 (single 37)
def s19 := yes B s18 38
theorem p19 : ¬Good B s19 := packet B s19 (inflate [68,52,29,59,67,21,13,67,52,29,66,24,66,41,67,29,24,21,13,43,59,42]) (by decide +kernel)
def s20 := no s18 (single 38)
theorem p20 : ¬Good B s20 := packet B s20 (inflate [67,28,25,66,13,67,25,18,66,13,6,68,28,25,13,55,59,47,67,25,13,66,28,66,37,67,29,28,25,13,55,66,34,66,29,6,66,34,0,10,66,28,67,25,24,21,59,55,66,34,0,18,68,28,25,13,59,68,24,21,13,67,28,24,67,40,28,66,25,67,28,25,24,21,13,59,55,47,43,42]) (by decide +kernel)
theorem p18 : ¬Good B s18 := divide B s18 38 (by decide) p19 p20
theorem p16 : ¬Good B s16 := divide B s16 37 (by decide) p17 p18
theorem p12 : ¬Good B s12 := divide B s12 30 (by decide) p13 p16
theorem p10 : ¬Good B s10 := divide B s10 26 (by decide) p11 p12
theorem p8 : ¬Good B s8 := divide B s8 25 (by decide) p9 p10
theorem p6 : ¬Good B s6 := divide B s6 22 (by decide) p7 p8
theorem p0 : ¬Good B s0 := divide B s0 21 (by decide) p1 p6
theorem done : ¬normalized 14 := by
  intro h
  apply p0
  change Possible 15 (remaining 2 0 3 (repA 14) (repB 14)) (anchorPool 0 3) (needs 0 3 (repA 14) (repB 14)) (Symmetry.band 2) at h
  have hd : remaining 2 0 3 (repA 14) (repB 14) = 0x4cc85ff25ff21220 := by decide +kernel
  have hw : needs 0 3 (repA 14) (repB 14) = [[0xa005a005a005a005],[0x333300000000cccc]] := by decide +kernel
  rw [hd,hw,band2] at h
  exact h
end PrivateMatch.CompactRoot14

end PEqualNP.Outside.L_lib_26053_aux

open PEqualNP.Outside.L_lib_26053_aux

theorem PEqualNP.Outside.L_lib_26053 : (
  ¬ (∃ (Cl : List (List ℕ)),
    let m : ℕ := Cl.length
    let len : ℕ → ℕ := fun c => (Cl.getD c []).length
    let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
    let nae : (ℕ → Bool) → ℕ → Prop := fun A c =>
      ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
        (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))
    (∀ c : ℕ, c < m → ((len c = 2 ∨ len c = 3) ∧
       (∀ p : ℕ, p < len c → (lit c p / 2 < 7 ∧ (∀ q : ℕ, q < p → lit c q / 2 ≠ lit c p / 2))))) ∧
    (¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < m → nae A c) ∧
    (∀ c : ℕ, c < m → ∃ A : ℕ → Bool, ∀ d : ℕ, d < m → d ≠ c → nae A d) ∧
    17 ≤ m)
  ) := by
  rintro ⟨F,h⟩
  obtain ⟨bounds,unsat,minimal,wide⟩ := h
  have pp := PrivateMatch.Symmetry.extracted wide (fun c hc => (bounds c hc).1)
    (fun c hc j hj => ((bounds c hc).2 j hj).1) unsat minimal
  obtain ⟨k,hk⟩ := PrivateMatch.Symmetry.classify_private pp
  fin_cases k
  · exact PrivateMatch.CompactRoot0.done hk
  · exact PrivateMatch.CompactRoot1.done hk
  · exact PrivateMatch.CompactRoot2.done hk
  · exact PrivateMatch.CompactRoot3.done hk
  · exact PrivateMatch.CompactRoot4.done hk
  · exact PrivateMatch.CompactRoot5.done hk
  · exact PrivateMatch.CompactRoot6.done hk
  · exact PrivateMatch.CompactRoot7.done hk
  · exact PrivateMatch.CompactRoot8.done hk
  · exact PrivateMatch.CompactRoot9.done hk
  · exact PrivateMatch.CompactRoot10.done hk
  · exact PrivateMatch.CompactRoot11.done hk
  · exact PrivateMatch.CompactRoot12.done hk
  · exact PrivateMatch.CompactRoot13.done hk
  · exact PrivateMatch.CompactRoot14.done hk

