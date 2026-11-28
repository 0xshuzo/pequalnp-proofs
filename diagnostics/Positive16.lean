import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9755.Pivots
abbrev V := Fin 10
abbrev Literal := V × Bool
def fn (x : V → Bool) := (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 2) || (x 1 && x 6) || (x 2 && x 3) || (x 2 && x 7) || (x 3 && x 4) || (x 3 && x 8) || (x 4 && x 9) || (x 5 && x 7) || (x 5 && x 8) || (x 6 && x 8) || (x 6 && x 9) || (x 7 && x 9)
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
def board : Fin 14 → Square := ![⟨0,4,17,40,16,1,41,56⟩,⟨0,5,33,144,32,1,145,176⟩,⟨1,2,6,72,4,2,74,76⟩,⟨1,6,66,260,64,2,262,324⟩,⟨2,3,12,18,8,4,22,26⟩,⟨2,7,132,34,128,4,38,162⟩,⟨3,4,24,5,16,8,13,21⟩,⟨3,8,264,36,256,8,44,292⟩,⟨4,9,528,65,512,16,81,577⟩,⟨5,7,160,5,128,32,37,133⟩,⟨5,8,288,9,256,32,41,265⟩,⟨6,8,320,10,256,64,74,266⟩,⟨6,9,576,18,512,64,82,530⟩,⟨7,9,640,20,512,128,148,532⟩]
theorem squares : ∀ e : Fin 14,
    sole (board e).yes (board e).ni (board e).i ∧ sole (board e).pi (board e).no (board e).i ∧
    sole (board e).yes (board e).nj (board e).j ∧ sole (board e).pj (board e).no (board e).j ∧
    (board e).i ≠ (board e).j := by decide +kernel
theorem allUsed : ∀ i : V, ∃ e : Fin 14, (board e).i=i ∨ (board e).j=i := by decide +kernel
theorem coverCost : ∀ s : Finset V, (∀ e : Fin 14, (board e).i ∈ s ∨ (board e).j ∈ s) → 6 ≤ s.card := by decide +kernel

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
theorem deepCover (P : Protocol T) (e : Fin 14) :
    2 ≤ (parts P (board e).i).card ∨ 2 ≤ (parts P (board e).j).card := by
  by_contra! small
  obtain ⟨a,b,c,d,ne⟩ := squares e
  have same {i : V} {x y : T} (size : (parts P i).card < 2)
      (l : x ∈ parts P i) (r : y ∈ parts P i) : x=y := by
    apply (Finset.card_le_one.mp (by omega : (parts P i).card ≤ 1)) l r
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
  have disj : (Finset.univ : Finset V).toSet.PairwiseDisjoint (parts P) := by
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
end PEqualNP.Outside.L_meta_9755.Pivots
