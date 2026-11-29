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

theorem leftFails (B : Book V F) {i : Nat} (h : i ∉ B.leaf)
    {s : V → Bool} (bad : fails s (B.term i)) (sel : s (B.pivot i) = false) :
    fails s (B.term (B.left i)) := by
  intro l mem
  by_cases e : l = (B.pivot i,true)
  · subst l
    simpa using sel
  · apply bad
    rw [B.stepAt i h]
    exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e,mem⟩)

theorem rightFails (B : Book V F) {i : Nat} (h : i ∉ B.leaf)
    {s : V → Bool} (bad : fails s (B.term i)) (sel : s (B.pivot i) = true) :
    fails s (B.term (B.right i)) := by
  intro l mem
  by_cases e : l = (B.pivot i,false)
  · subst l
    simpa using sel
  · apply bad
    rw [B.stepAt i h]
    exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨e,mem⟩)

theorem probe (B : Book V F) (v : V) (s t : V → Bool)
    (diff : ∀ w, w ≠ v → s w = t w)
    (apart : ∀ A ∈ F, ¬ (fails s A ∧ fails t A)) (i : Nat)
    (hs : fails s (B.term i)) (ht : fails t (B.term i)) :
    ∃ j ≤ i, j ∉ B.leaf ∧ B.pivot j = v ∧ fails s (B.term j) ∧ fails t (B.term j) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases leaf : i ∈ B.leaf
    · exact False.elim (apart _ (B.axiomAt i leaf) ⟨hs,ht⟩)
    by_cases e : B.pivot i = v
    · exact ⟨i,le_rfl,leaf,e,hs,ht⟩
    have same := diff _ e
    cases sel : s (B.pivot i) with
    | false =>
      have lt := B.leftLt i leaf
      obtain ⟨j,hj,rest⟩ := ih _ lt (leftFails B leaf hs sel) (leftFails B leaf ht (same.symm.trans sel))
      exact ⟨j,Nat.le_trans hj (Nat.le_of_lt lt),rest⟩
    | true =>
      have lt := B.rightLt i leaf
      obtain ⟨j,hj,rest⟩ := ih _ lt (rightFails B leaf hs sel) (rightFails B leaf ht (same.symm.trans sel))
      exact ⟨j,Nat.le_trans hj (Nat.le_of_lt lt),rest⟩

def uniqueBefore (B : Book V F) (v : V) (last site : Nat) :=
  ∀ j ≤ last, j ∉ B.leaf → B.pivot j = v → j = site

theorem rightProbe (B : Book V F) (v : V) (s t : V → Bool)
    (diff : ∀ w, w ≠ v → s w = t w) (apart : ∀ A ∈ F, ¬ (fails s A ∧ fails t A))
    (last site : Nat) (u : uniqueBefore B v last site) (one : t v = true)
    (hs : fails s (B.term last)) (ht : fails t (B.term last)) :
    site ∉ B.leaf ∧ B.right site < site ∧ fails t (B.term (B.right site)) := by
  obtain ⟨j,hj,branch,val,_,bt⟩ := probe B v s t diff apart last hs ht
  obtain rfl := u _ hj branch val
  exact ⟨branch,B.rightLt _ branch,rightFails B branch bt (by simpa only [val] using one)⟩

end PEqualNP.Outside.L_pcx_166.CrossQuery
