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
