import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_166.CrossQuery
open PEqualNP.ProofComplexity

variable {V : Type} [DecidableEq V] {F : Set (Clause V)}

def fails (s : V → Bool) (C : Clause V) := ∀ l ∈ C, s l.1 ≠ l.2

structure Book (V : Type) [DecidableEq V] (F : Set (Clause V)) where
  term : Nat → Clause V
  leaf : Set Nat
  pivot : Nat → V
  left : Nat → Nat
  right : Nat → Nat
  axiomAt : ∀ i ∈ leaf, term i ∈ F
  leftLt : ∀ i ∉ leaf, left i < i
  rightLt : ∀ i ∉ leaf, right i < i
  stepAt : ∀ i ∉ leaf, term i =
    (term (left i)).erase (pivot i,true) ∪ (term (right i)).erase (pivot i,false)

end PEqualNP.Outside.L_pcx_166.CrossQuery

namespace PEqualNP.Outside.L_pcx_166.PositiveGate
open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_166.CrossQuery
variable {V : Type} [DecidableEq V] {F : Set (Clause V)}

def fence (x : V) (K : Set V) (C : Clause V) : Prop :=
  ∀ l ∈ C, l=(x,false) ∨ l.2=true ∧ l.1∈K

def positive (K : Set V) (C : Clause V) : Prop :=
  ∀ l ∈ C, l.2=true ∧ l.1∈K

theorem cross (B : Book V F) (x : V) (K : Set V)
    (raw : ∀ c∈F, (x,false)∈c → ¬fence x K c)
    (i : Nat) (start : fence x K (B.term i)) :
    (∃j≤i, positive K (B.term j)) ∨
    (∃j≤i, j∉B.leaf ∧ (x,false)∈B.term j ∧ fence x K (B.term j) ∧ B.pivot j∉K) := by
  classical
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases mark : (x,false) ∈ B.term i
    · by_cases leaf : i∈B.leaf
      · exact False.elim (raw _ (B.axiomAt i leaf) mark start)
      by_cases inside : B.pivot i∈K
      · have parent : fence x K (B.term (B.left i)) := by
          intro l hl
          by_cases eq : l=(B.pivot i,true)
          · subst l
            exact Or.inr ⟨rfl,inside⟩
          · apply start
            rw [B.stepAt i leaf]
            exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq,hl⟩)
        have lt := B.leftLt i leaf
        rcases ih _ lt parent with ⟨j,hj,h⟩|⟨j,hj,h⟩
        · exact Or.inl ⟨j,hj.trans (Nat.le_of_lt lt),h⟩
        · exact Or.inr ⟨j,hj.trans (Nat.le_of_lt lt),h⟩
      · exact Or.inr ⟨i,le_rfl,leaf,mark,start,inside⟩
    · left
      refine ⟨i,le_rfl,?_⟩
      intro l m
      rcases start l m with eq|h
      · subst l
        exact False.elim (mark m)
      · exact h

abbrev Cell := Fin 5 × Fin 4

theorem rawGate (x : Cell) (K : Set Cell) (C : Clause Cell) (raw : C ∈ PHP 5 4)
    (contains : (x,false)∈C) : ¬ fence x K C := by
  rcases raw with ⟨p,rfl⟩|⟨p,q,h,ne,rfl⟩
  · obtain ⟨j,_,eq⟩ := Finset.mem_image.mp contains
    cases eq
  · intro f
    have a := f ((p,h),false) (by simp)
    have b := f ((q,h),false) (by simp)
    have ae : (((p,h) : Cell),false)=(x,false) := a.elim id (fun z=>by cases z.1)
    have be : (((q,h) : Cell),false)=(x,false) := b.elim id (fun z=>by cases z.1)
    exact ne (congrArg (fun l : Cell × Bool=>l.1.1) (ae.trans be.symm))

theorem unitGate (B : Book Cell (PHP 5 4)) (x : Cell) (K : Set Cell) (i : Nat)
    (unit : B.term i={(x,false)}) :
    (∃j≤i, positive K (B.term j)) ∨
    (∃j≤i, j∉B.leaf ∧ (x,false)∈B.term j ∧ fence x K (B.term j) ∧ B.pivot j∉K) := by
  apply cross B x K (rawGate x K) i
  intro l m
  exact Or.inl (Finset.mem_singleton.mp (unit ▸ m))

end PEqualNP.Outside.L_pcx_166.PositiveGate
