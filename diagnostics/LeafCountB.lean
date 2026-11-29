import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9822.Pivots
abbrev V := Fin 10
abbrev Literal := V × Bool
def fn (x : V → Bool) := (x 1 && x 2) || (x 3 && x 4) || (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 6) || (x 2 && x 7) || (x 3 && x 8) || (x 4 && x 9) || (x 5 && x 7) || (x 7 && x 9) || (x 6 && x 9) || (x 6 && x 8) || (x 5 && x 8)
def bit (n : Nat) (i : V) := n.testBit i.val
def win (n : Nat) := fn (bit n)
def lit (p : Literal) (x : Nat) := if p.2 then bit x p.1 else !bit x p.1
def sole (p n : Nat) (i : V) : Prop :=
  win p=true ∧ win n=false ∧ ∀ c : Literal, lit c p=true → lit c n=false → c=(i,true)
instance (p n : Nat) (i : V) : Decidable (sole p n i) := by unfold sole; infer_instance
structure Square where
  i : V
  j : V
  yes : Nat
  no : Nat
  ni : Nat
  nj : Nat
  pi : Nat
  pj : Nat
def board : Fin 13 → Square := ![⟨1,2,6,192,4,2,194,196⟩,⟨3,4,24,257,16,8,265,273⟩,⟨0,4,17,40,16,1,41,56⟩,⟨0,5,33,144,32,1,145,176⟩,⟨1,6,66,260,64,2,262,324⟩,⟨2,7,132,34,128,4,38,162⟩,⟨3,8,264,48,256,8,56,304⟩,⟨4,9,528,65,512,16,81,577⟩,⟨5,7,160,5,128,32,37,133⟩,⟨7,9,640,20,512,128,148,532⟩,⟨6,9,576,18,512,64,82,530⟩,⟨6,8,320,10,256,64,74,266⟩,⟨5,8,288,9,256,32,41,265⟩]
theorem squares : ∀ e : Fin 13,
    sole (board e).yes (board e).ni (board e).i ∧ sole (board e).pi (board e).no (board e).i ∧
    sole (board e).yes (board e).nj (board e).j ∧ sole (board e).pj (board e).no (board e).j ∧
    (board e).i ≠ (board e).j := by decide +kernel
theorem allUsed : ∀ i : V, ∃ e : Fin 13, (board e).i=i ∨ (board e).j=i := by decide +kernel
theorem coverCost : ∀ s : Finset V, (∀ e : Fin 13, (board e).i ∈ s ∨ (board e).j ∈ s) → 6 ≤ s.card := by decide +kernel

-- A formula routes every positive/negative pair to a labeled leaf. Equal
-- routes remain equal if the first row and second column are crossed.
structure Protocol (T : Type) where
  label : T → Literal
  route : Nat → Nat → T
  valid : ∀ p n,win p=true → win n=false →
    lit (label (route p n)) p=true ∧ lit (label (route p n)) n=false
  rect : ∀ p n q m,route p n=route q m → route p m=route p n

variable {T : Type} [Fintype T] [DecidableEq T]
def parts (P : Protocol T) (i : V) := Finset.univ.filter (fun t => P.label t=(i,true))
theorem owner (P : Protocol T) {p n i} (h : sole p n i) : P.route p n ∈ parts P i := by
  have sep := P.valid p n h.1 h.2.1
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.2.2 _ sep.1 sep.2⟩
theorem allParts (P : Protocol T) (i : V) : 1 ≤ (parts P i).card := by
  obtain ⟨e,he⟩ := allUsed i
  obtain ⟨a,_,c,_,_⟩ := squares e
  apply Finset.card_pos.mpr
  rcases he with h|h
  · exact ⟨_,h ▸ owner P a⟩
  · exact ⟨_,h ▸ owner P c⟩
theorem deepCover (P : Protocol T) (e : Fin 13) :
    2 ≤ (parts P (board e).i).card ∨ 2 ≤ (parts P (board e).j).card := by
  by_contra! small
  obtain ⟨a,b,c,d,ne⟩ := squares e
  have same {i : V} {x y : T} (size : (parts P i).card < 2)
      (l : x ∈ parts P i) (r : y ∈ parts P i) : x=y := by
    apply (Finset.card_le_one.mp (by omega : (parts P i).card ≤ 1)) x l y r
  have wi := P.rect _ _ _ _ (same small.1 (owner P a) (owner P b))
  have wj := P.rect _ _ _ _ (same small.2 (owner P c) (owner P d))
  have l := (Finset.mem_filter.mp (owner P a)).2
  have r := (Finset.mem_filter.mp (owner P c)).2
  rw [←wi] at l
  rw [←wj] at r
  exact ne (Prod.mk.inj (l.symm.trans r)).1

def positive (P : Protocol T) := Finset.univ.filter (fun t => (P.label t).2=true)
theorem positive16 (P : Protocol T) : 16 ≤ (positive P).card := by
  classical
  let S := Finset.univ.filter (fun i : V => 2 ≤ (parts P i).card)
  have floor := coverCost S (by
    intro e
    rcases deepCover P e with h|h
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  have localCount (i : V) : 1 + (if i∈S then 1 else 0) ≤ (parts P i).card := by
    by_cases hi : i∈S
    · have h := (Finset.mem_filter.mp hi).2
      simp only [hi,if_true]; omega
    · simpa [hi] using allParts P i
  have low := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => localCount i)
  have count : (∑ i : V, if i∈S then 1 else 0 : Nat) = S.card := by simp
  simp only [Finset.sum_add_distrib,count,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at low
  have disj : ((Finset.univ : Finset V) : Set V).PairwiseDisjoint (parts P) := by
    intro i _ j _ h
    apply Finset.disjoint_left.mpr
    intro t hi hj
    exact h (Prod.mk.inj (((Finset.mem_filter.mp hi).2).symm.trans (Finset.mem_filter.mp hj).2)).1
  have covered : (Finset.univ.biUnion (parts P)) ⊆ positive P := by
    intro t ht
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg Prod.snd (Finset.mem_filter.mp hi).2⟩
  have big := Finset.card_le_card covered
  rw [Finset.card_biUnion disj] at big
  omega
inductive Signed
  | leaf : Literal → Signed
  | both : Signed → Signed → Signed
  | either : Signed → Signed → Signed
def Tag : Signed → Type
  | .leaf _ => Unit
  | .both a b | .either a b => Sum (Tag a) (Tag b)
noncomputable def finiteTag (t : Signed) : Fintype (Tag t) := by
  induction t with
  | leaf => exact inferInstanceAs (Fintype Unit)
  | both a b ia ib | either a b ia ib =>
    letI : Fintype (Tag a) := ia
    letI : Fintype (Tag b) := ib
    exact inferInstanceAs (Fintype (Sum (Tag a) (Tag b)))
attribute [instance] finiteTag

def labelAt : (t : Signed) → Tag t → Literal
  | .leaf x, _ => x
  | .both a _, .inl i | .either a _, .inl i => labelAt a i
  | .both _ b, .inr j | .either _ b, .inr j => labelAt b j
def value : Signed → Nat → Bool
  | .leaf l,x => lit l x
  | .both a b,x => value a x && value b x
  | .either a b,x => value a x || value b x
def locate : (t : Signed) → Nat → Nat → Tag t
  | .leaf _,_,_ => ()
  | .both a b,p,n => if value a n then .inr (locate b p n) else .inl (locate a p n)
  | .either a b,p,n => if value a p then .inl (locate a p n) else .inr (locate b p n)

theorem rectangle (t : Signed) (p n q m : Nat) (h : locate t p n=locate t q m) :
    locate t p m=locate t p n := by
  induction t with
  | leaf => rfl
  | both a b ia ib =>
    cases e : value a n <;> cases f : value a m <;> simp [locate,e,f] at h ⊢
    all_goals first
      | exact congrArg Sum.inl (ia (Sum.inl.inj h))
      | exact congrArg Sum.inr (ib (Sum.inr.inj h))
      | exact ia (Sum.inl.inj h)
      | exact ib (Sum.inr.inj h)
      | exact ia h
      | exact ib h
  | either a b ia ib =>
    cases e : value a p <;> cases f : value a q <;> simp [locate,e,f] at h ⊢
    all_goals first
      | exact congrArg Sum.inl (ia (Sum.inl.inj h))
      | exact congrArg Sum.inr (ib (Sum.inr.inj h))
      | exact ia (Sum.inl.inj h)
      | exact ib (Sum.inr.inj h)
      | exact ia h
      | exact ib h
theorem correctLeaf (t : Signed) (p n : Nat) (hp : value t p=true) (hn : value t n=false) :
    lit (labelAt t (locate t p n)) p=true ∧ lit (labelAt t (locate t p n)) n=false := by
  induction t with
  | leaf => exact ⟨hp,hn⟩
  | both a b ia ib =>
    cases e : value a n
    · have left : value a p=true := by have h := hp; simp [value] at h; exact h.1
      simpa [locate,e,labelAt] using ia left e
    · have bp : value b p=true := by have h := hp; simp [value] at h; exact h.2
      have bn : value b n=false := by simpa [value,e] using hn
      simpa [locate,e,labelAt] using ib bp bn
  | either a b ia ib =>
    cases e : value a p
    · have bp : value b p=true := by simpa [value,e] using hp
      have bn : value b n=false := by cases h : value b n <;> simp_all [value]
      simpa [locate,e,labelAt] using ib bp bn
    · have an : value a n=false := by cases h : value a n <;> simp_all [value]
      simpa [locate,e,labelAt] using ia e an

theorem formulaPositive (t : Signed) (correct : ∀ x,value t x=win x) :
    16 ≤ ((Finset.univ : Finset (Tag t)).filter (fun i => (labelAt t i).2=true)).card := by
  classical
  let P : Protocol (Tag t) := ⟨labelAt t,locate t,fun p n hp hn => correctLeaf t p n
      ((correct p).trans hp) ((correct n).trans hn),rectangle t⟩
  exact positive16 P

end PEqualNP.Outside.L_meta_9822.Pivots
namespace PEqualNP.Outside.L_meta_9822.ProtocolBill
open Pivots Finset
variable {T A B : Type} [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
def rows (P : Protocol T) (a : A → Nat) (b : B → Nat) (t : T) :=
  univ.filter (fun i => ∃ j, P.route (a i) (b j) = t)
def cols (P : Protocol T) (a : A → Nat) (b : B → Nat) (t : T) :=
  univ.filter (fun j => ∃ i, P.route (a i) (b j) = t)
def total (w : A → B → Int) (X : Finset A) (Y : Finset B) := ∑ j ∈ Y, ∑ i ∈ X, w i j
theorem tile (P : Protocol T) (a : A → Nat) (b : B → Nat) (t : T) (i : A) (j : B) :
   i ∈ rows P a b t ∧ j ∈ cols P a b t ↔ P.route (a i) (b j) = t := by
  constructor
  · rintro ⟨x,y⟩
    obtain ⟨k,hk⟩ := (Finset.mem_filter.mp x).2
    obtain ⟨l,hl⟩ := (Finset.mem_filter.mp y).2
    exact (P.rect _ _ _ _ (hk.trans hl.symm)).trans hk
  · intro h
    exact ⟨Finset.mem_filter.mpr ⟨mem_univ _,j,h⟩,Finset.mem_filter.mpr ⟨mem_univ _,i,h⟩⟩

theorem allocation (P : Protocol T) (a : A → Nat) (b : B → Nat) (w : A → B → Int)
    (pay : T → Int) (bound : ∀ t, total w (rows P a b t) (cols P a b t) ≤ pay t) :
    total w univ univ ≤ ∑ t, pay t := by
  classical
  have same (t : T) : total w (rows P a b t) (cols P a b t) =
      ∑ j : B, ∑ i : A, if P.route (a i) (b j) = t then w i j else 0 := by
    unfold total
    calc
      _ = ∑ j : B, ∑ i : A, if i ∈ rows P a b t ∧ j ∈ cols P a b t then w i j else 0 := by
        have collapse (j : B) : (∑ i : A, if i ∈ rows P a b t ∧ j ∈ cols P a b t then w i j else 0) =
            if j ∈ cols P a b t then ∑ i ∈ rows P a b t,w i j else 0 := by
          by_cases hy : j ∈ cols P a b t
          · simp [hy, ← Finset.sum_filter]
          · simp [hy]
        simp_rw [collapse]
        simp [← Finset.sum_filter]
      _ = _ := by simp_rw [tile]
  have charge := Finset.sum_le_sum (s := (univ : Finset T)) (fun t _ => bound t)
  simp_rw [same] at charge
  rw [Finset.sum_comm] at charge
  conv_lhs at charge => enter [2,j]; rw [Finset.sum_comm]
  simpa [total] using charge

theorem price (P : Protocol T) (a : A → Nat) (b : B → Nat) (w : A → B → Int)
    (yes : ∀ i, win (a i)=true) (no : ∀ j, win (b j)=false) (pay : Literal → Int)
    (localBound : ∀ t (X : Finset A) (Y : Finset B),
      (∀ i∈X, lit (P.label t) (a i)=true) → (∀ j∈Y, lit (P.label t) (b j)=false) →
      total w X Y ≤ pay (P.label t)) : total w univ univ ≤ ∑ t,pay (P.label t) := by
  apply allocation P a b
  intro t
  apply localBound
  · intro i hi
    obtain ⟨j,h⟩ := (Finset.mem_filter.mp hi).2
    exact h ▸ (P.valid _ _ (yes i) (no j)).1
  · intro j hj
    obtain ⟨i,h⟩ := (Finset.mem_filter.mp hj).2
    exact h ▸ (P.valid _ _ (yes i) (no j)).2
end PEqualNP.Outside.L_meta_9822.ProtocolBill
namespace KWFees9822
set_option maxRecDepth 20000
abbrev R := Fin 21
abbrev C := Fin 20
abbrev V := Fin 10
abbrev K := Fin 11
def fn (x : Nat) := (x.testBit 1 && x.testBit 2) || (x.testBit 3 && x.testBit 4) || (x.testBit 0 && x.testBit 4) || (x.testBit 0 && x.testBit 5) || (x.testBit 1 && x.testBit 6) || (x.testBit 2 && x.testBit 7) || (x.testBit 3 && x.testBit 8) || (x.testBit 4 && x.testBit 9) || (x.testBit 5 && x.testBit 7) || (x.testBit 7 && x.testBit 9) || (x.testBit 6 && x.testBit 9) || (x.testBit 6 && x.testBit 8) || (x.testBit 5 && x.testBit 8)
structure Data where
  p : Array Nat
  n : Array Nat
  w : Array Int
  mask : Array Nat
  cap : Nat
  demand : Nat
deriving Inhabited
def book : Array Data := #[
⟨#[6,7,17,24,33,66,67,132,133,160,264,265,288,320,321,528,576,577,640,641,6],#[50,77,108,116,138,139,200,201,208,276,387,402,523,525,554,556,770,771,772,773],#[0,0,1,0,0,0,-1,0,0,0,0,1,0,0,1,0,0,0,1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,2,0,0,0,-1,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,1,0,0,0,1,-1,0,0,0,0,0,1,0,0,1,0,0,0,0,0,-1,0,0,0,1,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,1,0,0,1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,1,0,0,-1,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,1,0,0,1,0,0,0,-1,0,0,0,0,-1,0,0,1,0,0,0,0,1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,1,0,0,0,1,0,0,-1,0,0,0,0,1,0,0,1,0,0,0,1,0,0,0,0,1,0,0,1,0,0,0,0,1,0,0,-2,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,1,0,1,0,0,0,1,1,0,0,0,0,0,1,0,0,0,1,0,0,0,0,-1,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,1,0,0,-1,0,1,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[2326,35,385,3080,32780,4624,73760,262784,13312,360448],2,35⟩,
⟨#[6,17,19,24,26,33,35,66,132,160,162,264,266,288,290,320,528,530,576,640,642],#[50,77,108,116,139,201,208,276,385,387,400,402,523,525,554,556,771,773,50,50],#[0,0,0,4,0,0,-16,6,0,20,0,0,0,0,0,0,0,10,0,0,0,0,0,12,0,2,0,0,7,0,8,0,0,0,0,-12,0,10,0,0,0,0,0,-4,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,10,0,10,0,10,0,0,0,0,0,0,0,10,0,-10,0,0,0,0,0,0,0,0,0,-6,0,0,0,6,0,0,0,0,0,0,0,0,0,8,0,8,0,5,0,0,0,0,-8,0,0,0,0,12,0,8,0,0,4,0,0,-4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,16,0,0,0,0,0,0,0,10,0,0,-10,0,0,0,8,0,8,0,0,16,2,0,0,0,0,0,0,0,-10,0,2,0,0,0,-5,0,10,0,5,8,-2,0,0,8,0,0,0,0,10,0,-10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,-10,0,5,0,10,0,0,0,0,0,0,0,10,0,10,0,0,0,0,0,0,0,0,0,-4,0,0,0,4,0,0,0,0,0,0,0,0,0,-8,0,10,0,-5,-8,2,0,0,8,0,0,0,0,10,0,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,10,0,0,8,0,0,0,10,0,0,0,0,-10,0,10,0,0,0,0,0,10,0,-10,0,0,-7,0,10,0,0,0,0,10,0,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,8,0,10,0,0,0,0,-10,0,0,0,0,10,0,10,0,0,0,-2,0,-10,0,3,0,0,7,0,10,0,0,0,0,10,0,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[102,4309,257,6168,65546,8736,295040,525056,43008,851968],21,344⟩,
⟨#[6,17,21,24,28,33,37,66,132,160,264,268,288,292,320,324,528,532,576,580,640],#[50,77,104,108,112,116,139,201,208,276,387,402,523,525,554,556,771,773,50,50],#[1,0,0,0,0,0,0,-2,0,0,0,0,0,2,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,1,0,0,-1,0,1,0,0,0,-1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,1,0,0,1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,-1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,1,0,0,0,2,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,1,0,0,1,0,-1,0,0,0,0,0,0,0,-1,0,0,1,0,0,0,1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,-2,0,0,0,1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,1,0,0,-1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,-1,0,0,-1,1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,-1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,1,1,0,0,1,0,1,0,0,0],#[38,129,261,1032,65546,4640,278656,1049344,21504,1376256],2,34⟩,
⟨#[6,14,17,24,33,41,66,74,132,140,160,168,264,288,320,528,576,584,640,648,6],#[50,69,77,108,116,139,193,201,208,276,387,402,523,525,546,548,554,556,771,773],#[0,0,0,0,1,0,0,0,-1,0,0,1,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0,-1,0,0,0,1,0,0,0,0,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,1,0,0,1,0,1,0,0,0,0,-1,0,0,0,1,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,1,0,0,1,0,0,1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,1,0,0,1,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,1,0,0,0,0,1,0,0,1,0,0,0,0,1,0,-1,0,0,0,0,1,0,0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0,1,0,0,0,0,-1,0,0,0,0,1,0,0,0,0,1,0,-1,0,0,1,0,0,0,0,0,1,0,0,0,1,0,0,0,0,1,0,1,0,0,-1,0,-1,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,1,0,0,0,0,1,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[52,65,257,4136,32780,9232,81984,263424,28672,360448],2,35⟩,
⟨#[6,17,22,24,33,66,82,132,148,160,176,264,288,304,320,336,528,576,640,6,6],#[50,77,108,116,139,201,208,276,387,402,523,525,554,556,771,773,50,50,50,50],#[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,0,-1,2,0,1,0,0,0,0,0,0,-1,0,1,0,0,0,0,0,0,0,0,1,0,-1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,2,0,1,0,0,0,0,0,0,0,0,-2,0,0,0,0,0,0,0,1,0,0,1,0,0,-1,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,1,2,0,0,1,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,2,0,0,0,0,0,0,-1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,1,1,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,1,0,0,-1,0,0,1,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,-1,1,0,0,1,0,0,0,-1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,1,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,1,0,0,-1,0,0,0,1,0,0,1,0,0,0,0,0,0,-1,0,0,1,0,0,1,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[18,37,133,2056,65550,4624,147488,262784,22528,458752],2,34⟩,
⟨#[6,17,24,33,38,56,66,98,132,160,264,288,320,528,560,576,608,640,6,6,6],#[50,77,84,108,116,139,201,208,276,387,402,523,525,554,556,771,773,50,50,50],#[0,0,0,0,0,1,-1,0,1,0,0,0,0,0,0,4,4,0,0,0,0,2,0,0,0,2,0,2,2,0,4,0,-4,0,0,4,0,0,0,0,0,0,2,0,0,2,2,4,0,0,2,0,4,0,0,-4,-2,0,0,0,0,0,0,0,8,1,3,-2,-2,0,-4,0,0,0,0,0,4,0,0,0,0,0,0,0,3,-1,-3,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,8,0,0,2,2,2,0,0,0,0,-4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,1,7,0,0,0,0,0,0,0,0,-4,4,0,0,0,0,0,0,0,0,1,3,2,0,0,2,0,0,0,4,0,-4,0,0,0,0,0,-2,0,0,2,2,0,0,0,2,4,0,0,0,4,2,0,0,0,0,0,0,3,0,-1,-3,0,2,0,2,0,0,0,0,0,4,0,0,0,0,3,2,0,0,-2,3,0,2,2,0,-4,0,0,0,0,4,0,0,0,0,-2,4,0,0,-2,-2,0,2,0,2,0,4,0,0,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,4,0,0,0,2,0,-2,-2,-2,4,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-4,0,0,2,2,0,0,2,2,0,0,0,0,4,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[10,81,273,1060,8198,2616,36928,131840,7168,172032],8,137⟩,
⟨#[6,17,24,33,66,81,88,97,132,160,196,224,264,288,320,528,576,640,6,6,6],#[50,52,77,108,116,139,201,208,276,387,402,523,525,554,556,771,773,50,50,50],#[0,0,0,0,0,0,0,0,2,0,0,2,0,2,2,0,0,0,0,0,0,0,0,0,0,2,0,0,2,2,2,0,0,-2,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,-2,4,0,0,2,0,0,-2,0,0,0,2,0,0,0,0,0,0,0,0,0,-2,1,1,2,0,0,2,0,0,0,0,0,0,0,4,0,0,0,-2,0,2,1,0,1,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,4,0,-2,0,-2,0,0,2,0,0,0,0,2,0,0,0,2,0,0,0,0,2,0,0,2,0,0,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,2,0,1,1,0,0,0,2,0,0,0,3,0,0,0,0,-2,0,0,0,0,2,-1,-1,1,0,0,2,0,0,0,0,0,0,0,0,0,1,0,2,0,2,-1,0,-1,0,0,0,0,0,0,0,2,0,0,0,-2,0,0,0,0,2,0,0,2,0,0,2,0,0,0,0,0,0,0,0,0,2,0,0,0,-2,1,0,1,2,0,0,0,0,0,0,-2,0,0,0,2,0,0,0,0,2,2,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[10,17,257,4100,32774,8712,81936,131840,28672,229376],4,69⟩,
⟨#[6,17,24,33,66,132,145,152,160,194,264,288,320,392,448,528,576,640,6,6,6],#[50,77,108,116,139,201,208,274,276,387,402,523,525,554,556,771,773,50,50,50],#[2,0,0,0,0,0,0,0,2,0,0,2,0,0,0,0,2,0,0,0,0,2,-2,4,0,0,0,0,0,0,0,0,0,-2,0,2,0,0,0,0,2,2,2,2,0,0,0,0,0,0,0,0,0,0,0,-2,0,0,0,0,0,2,2,0,0,0,0,0,0,0,0,1,1,2,0,0,0,0,0,0,0,0,0,4,0,0,0,2,-2,0,0,0,0,2,0,0,-2,0,0,0,-2,0,0,2,0,0,0,0,0,0,4,-2,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,2,0,1,0,0,0,0,0,0,-1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,0,0,0,0,0,0,0,1,1,2,0,4,0,0,0,0,0,-2,0,2,0,0,0,0,0,0,0,-1,-1,2,0,3,1,0,0,0,0,2,0,2,0,0,0,2,2,0,0,0,0,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,0,2,0,0,0,2,0,0,0,0,0,2,0,2,0,0,0,0,0,2,0,2,0,0,0,-2,0,0,0,0,0,2,0,0,2,0,0,0,0,0,0,-2,0,0,0,0,0,0,2,2,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[10,17,33,1028,32774,2312,69648,131360,7168,229376],4,69⟩,
⟨#[6,17,24,33,66,132,160,262,264,273,288,320,388,528,576,640,784,896,6,6,6],#[50,77,108,116,139,146,201,208,276,387,402,523,525,554,556,771,773,50,50,50],#[0,1,0,0,1,0,0,-1,0,0,0,0,0,4,4,0,0,0,0,0,4,2,0,2,2,2,0,0,0,0,0,0,4,0,-6,0,0,0,0,0,0,0,0,8,2,0,2,0,0,0,0,0,-4,0,4,0,0,0,0,0,0,1,0,2,0,-2,2,0,0,0,0,2,3,0,6,0,0,0,0,0,0,1,0,0,0,4,6,1,0,0,0,0,0,4,-4,0,0,0,0,0,0,1,2,2,0,4,3,1,0,0,0,0,3,-4,0,0,0,0,0,0,0,-1,2,2,0,5,3,0,0,0,0,-2,-3,4,0,0,0,0,0,0,0,-1,0,0,0,0,-3,0,4,0,3,0,0,0,0,0,0,0,0,0,0,1,0,-8,0,0,3,0,8,0,0,0,0,4,0,0,0,0,0,0,0,0,0,-2,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,4,0,0,-3,0,3,0,0,0,0,4,0,0,0,0,0,0,0,1,0,4,0,0,3,0,0,4,0,0,0,-4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,0,4,-2,4,-2,0,0,0,0,0,4,0,4,0,0,0,0,0,0,2,2,2,0,-4,2,0,0,0,0,0,0,4,4,0,0,0,0,0,0,0,-2,-4,2,4,2,0,0,0,0,2,2,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[522,145,161,260,8198,1096,18448,32864,3968,57344],8,137⟩,
⟨#[6,17,24,33,66,132,160,264,288,320,518,528,545,576,640,776,800,6,6,6,6],#[42,50,77,108,116,139,201,208,261,276,387,402,523,525,554,556,771,773,42,42],#[0,2,0,0,2,0,-2,0,0,2,0,2,0,0,0,0,0,0,0,0,-1,0,0,-1,2,0,2,0,1,0,1,2,0,0,0,0,0,0,0,0,1,0,0,1,2,0,1,0,-1,0,-1,2,0,0,0,0,0,0,0,0,1,0,2,1,2,0,0,0,2,0,0,-2,0,0,0,0,0,0,0,0,2,0,0,0,2,0,2,0,0,-2,0,2,0,0,0,0,0,0,0,0,0,-2,0,0,2,0,2,0,2,0,0,2,0,0,0,0,0,0,0,0,0,2,0,0,2,2,0,0,-2,0,0,2,0,0,0,0,0,0,0,0,2,0,0,0,-2,2,0,0,1,0,1,2,0,0,0,0,0,0,0,0,2,0,-2,0,2,-2,0,0,2,0,0,2,0,0,0,0,0,0,0,0,-2,0,2,0,2,0,0,0,0,2,0,2,0,0,0,0,0,0,0,0,0,0,0,0,-2,0,0,0,0,0,0,-2,0,0,0,0,2,2,0,0,0,0,0,-1,2,0,-2,0,0,0,-1,2,0,0,0,0,0,3,0,0,0,0,0,0,-2,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,1,2,0,1,0,0,0,0,-2,0,0,0,0,0,2,0,0,0,0,0,0,-2,0,1,0,0,0,1,2,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[4106,1041,1057,32900,2054,328,8720,16480,896,64512],4,68⟩,
⟨#[6,17,24,33,66,132,160,264,288,320,528,576,640,6,6,6,6,6,6,6,6],#[50,77,108,116,139,201,208,276,387,402,523,525,554,556,771,773,50,50,50,50],#[1,0,0,0,0,0,0,1,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,1,0,0,0,-1,0,1,0,0,0,0,0,0,1,1,0,0,1,0,0,0,0,0,0,1,0,-1,0,0,0,0,0,0,0,1,1,0,0,0,0,-1,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,2,0,-1,0,1,0,0,1,-1,0,0,0,0,0,0,-1,0,0,1,0,0,2,0,0,0,0,0,-1,0,0,1,0,0,0,0,1,0,0,1,0,1,0,0,0,1,0,0,0,0,0,-1,0,0,0,0,0,0,0,-1,1,0,0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,1,-1,-1,0,0,0,1,0,0,1,0,0,1,0,0,0,0,0,0,0,1,0,1,0,1,0,1,0,0,-1,0,0,0,0,0,0,0,0,0,-1,1,0,0,0,0,-1,1,0,0,0,1,0,1,0,0,0,0,0,0,1,1,0,0,0,0,0,-1,0,0,1,1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,1,1,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[10,17,33,132,1030,328,2576,4192,896,7168],2,36⟩]
def d (k : K) := book[k.val]!
def pos (k : K) (a : R) := (d k).p[a.val]!
def neg (k : K) (b : C) := (d k).n[b.val]!
def w (k : K) (a : R) (b : C) := (d k).w[a.val*20+b.val]!
def active (k : K) (i : V) : Finset R := Finset.univ.filter fun a : R => ((d k).mask[i.val]!).testBit a.val
def cold (k : K) (i : V) : Finset C := Finset.univ.filter fun b : C => !(neg k b).testBit i.val
def col (k : K) (X : Finset R) (b : C) : Int := ∑ a∈X,w k a b
def score (k : K) (X : Finset R) (Y : Finset C) : Int := ∑ b∈Y,col k X b
def limit (k : K) (i : V) (X : Finset R) := ∑ b∈cold k i,max (col k X b) 0
def bad (k : K) (i : V) := ((active k i).powerset.filter (fun X => ((d k).cap:Int) < limit k i X)).card
def transparent (k : K) (i : V) : Prop := ∀ (a : R) (b : C),
  ((pos k a).testBit i.val = true → (neg k b).testBit i.val = false → a ∉ active k i → w k a b=0) ∧
  (i.val=k.val → (pos k a).testBit i.val = false → (neg k b).testBit i.val = true → w k a b=0)
instance (k : K) (i : V) : Decidable (transparent k i) := by unfold transparent; infer_instance
def dataOK (k : K) : Prop := (∀ a, fn (pos k a)=true) ∧ (∀ b, fn (neg k b)=false) ∧
  score k Finset.univ Finset.univ = (d k).demand ∧ 16*(d k).cap < (d k).demand ∧
  (k.val=10 → 17*(d k).cap < (d k).demand)
instance (k : K) : Decidable (dataOK k) := by unfold dataOK; infer_instance
end KWFees9822
namespace KWFees9822
open Finset PEqualNP.Outside.L_meta_9822.Pivots PEqualNP.Outside.L_meta_9822.ProtocolBill
theorem posBound (k : K) (i : V)
    (checked : transparent k i ∧ bad k i = 0) (X : Finset R) (Y : Finset C)
    (xp : ∀ a∈X,(pos k a).testBit i.val = true)
    (yn : ∀ b∈Y,(neg k b).testBit i.val = false) :
    score k X Y ≤ ((d k).cap : Int) := by
  classical
  let Z := X ∩ active k i
  have cz (b : C) (hb : b ∈ Y) : col k X b = col k Z b := by
    unfold col
    symm
    apply Finset.sum_subset (Finset.inter_subset_left)
    intro a ha out
    exact (checked.1 a b).1 (xp a ha) (yn b hb) (fun active => out (Finset.mem_inter.mpr ⟨ha,active⟩))
  have yz : Y ⊆ cold k i := by
    intro b hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [yn b hb]⟩
  have zbound : limit k i Z ≤ ((d k).cap : Int) := by
    by_contra! over
    have mem : Z ∈ (active k i).powerset.filter (fun s => ((d k).cap : Int) < limit k i s) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,over⟩
    have size := Finset.card_pos.mpr ⟨Z,mem⟩
    change 0 < bad k i at size
    exact (Nat.ne_of_gt size) checked.2
  calc
    score k X Y = ∑ b∈Y,col k Z b := Finset.sum_congr rfl cz
    _ ≤ ∑ b∈Y,max (col k Z b) 0 := Finset.sum_le_sum (fun b _ => le_max_left _ _)
    _ ≤ limit k i Z := Finset.sum_le_sum_of_subset_of_nonneg yz (fun b _ _ => le_max_right _ _)
    _ ≤ _ := zbound

theorem negBound (k : K) (i : V) (checked : transparent k i) (eq : i.val = k.val)
    (X : Finset R) (Y : Finset C) (xp : ∀ a∈X,(pos k a).testBit i.val = false)
    (yn : ∀ b∈Y,(neg k b).testBit i.val = true) : score k X Y = 0 := by
  apply Finset.sum_eq_zero
  intro b hb
  apply Finset.sum_eq_zero
  intro a ha
  exact (checked a b).2 eq (xp a ha) (yn b hb)

theorem netPrice {T : Type} [Fintype T] [DecidableEq T] (P : Protocol T) (k : K)
    (numeral : dataOK k) (checks : ∀ i, transparent k i ∧ bad k i=0)
    (mono : ∀ t, (P.label t).2=false → (P.label t).1.val=k.val) :
    (d k).demand ≤ (positive P).card * (d k).cap := by
  classical
  let fee : Literal → Int := fun l => if l.2 then ((d k).cap : Int) else 0
  have b := price P (pos k) (neg k) (w k)
    (fun i => numeral.1 i) (fun j => numeral.2.1 j) fee (by
      intro t X Y pa nb
      have chosen :=  checks (P.label t).1
      cases e : (P.label t).2 with
      | true =>
        change score k X Y ≤ fee (P.label t)
        simpa [fee,e] using posBound k _ chosen X Y
          (fun a ha => by simpa [lit,bit,e] using pa a ha)
          (fun b hb => by simpa [lit,bit,e] using nb b hb)
      | false =>
        have zero := negBound k _ chosen.1 (mono t e) X Y
          (fun a ha => by simpa [lit,bit,e] using pa a ha)
          (fun b hb => by simpa [lit,bit,e] using nb b hb)
        change score k X Y ≤ fee (P.label t)
        simp [zero,fee,e])
  change score k univ univ ≤ _ at b
  rw [numeral.2.2.1] at b
  have result : (∑ t, fee (P.label t)) = ((positive P).card : Int) * ((d k).cap : Int) := by
    simp [fee,positive,Finset.sum_ite,Finset.sum_const,nsmul_eq_mul]
  rw [result] at b
  exact_mod_cast b
end KWFees9822
namespace KWFees9822
open Finset PEqualNP.Outside.L_meta_9822.Pivots
theorem leaves {T : Type} [Fintype T] [DecidableEq T] (P : Protocol T)
    (numeric : ∀ k, dataOK k) (cells : ∀ k i, transparent k i ∧ bad k i=0) : 18 ≤ Fintype.card T := by
  classical
  by_contra! small
  have many := positive16 P
  let N := Finset.univ.filter (fun t : T => (P.label t).2=false)
  have separate : Disjoint (positive P) N := by
    apply Finset.disjoint_left.mpr
    intro i a b
    exact Bool.noConfusion (((Finset.mem_filter.mp a).2).symm.trans (Finset.mem_filter.mp b).2)
  have room := Finset.card_le_univ (positive P ∪ N)
  rw [Finset.card_union_of_disjoint separate] at room
  by_cases has : N.Nonempty
  · obtain ⟨t,ht⟩ := has
    have count := Finset.card_pos.mpr ⟨t,ht⟩
    let k : K := Fin.ofNat 11 (P.label t).1.val
    have ident : (P.label t).1.val = k.val := by
      dsimp [k]
      exact (Nat.mod_eq_of_lt (by have h:=(P.label t).1.isLt; omega)).symm
    have price := netPrice P k (numeric k) (cells k) (by
      intro s neg
      have hs : s∈N := Finset.mem_filter.mpr ⟨Finset.mem_univ _,neg⟩
      have eq : s=t := (Finset.card_le_one.mp (by omega : N.card ≤ 1)) s hs t ht
      simpa only [eq] using ident)
    have limited : (positive P).card ≤ 16 := by omega
    have mul := Nat.mul_le_mul_right (d k).cap limited
    have strict := (numeric k).2.2.2.1
    omega
  · have price := netPrice P 10 (numeric 10) (cells 10) (by
      intro s neg
      exact (has ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,neg⟩⟩).elim)
    have limited : (positive P).card ≤ 17 := by omega
    have mul := Nat.mul_le_mul_right (d 10).cap limited
    have strict := (numeric 10).2.2.2.2 rfl
    omega
theorem signedBound (t : Signed) (correct : ∀ x, value t x=win x)
    (numeric : ∀ k, dataOK k) (cells : ∀ k i, transparent k i ∧ bad k i=0) : 18 ≤ Fintype.card (Tag t) := by
  classical
  let P : Protocol (Tag t) := ⟨labelAt t,locate t,fun p n hp hn => correctLeaf t p n
      ((correct p).trans hp) ((correct n).trans hn),rectangle t⟩
  exact leaves P numeric cells
end KWFees9822
