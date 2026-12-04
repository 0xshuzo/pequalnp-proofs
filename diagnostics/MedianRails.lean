import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9755_aux.MedianRails

variable {α : Type*} [DecidableEq α]

def meets (s n : Finset α) : Prop := ∃ i ∈ s, i ∈ n
def increasing (a : Finset α → Prop) : Prop := ∀ s t, s ⊆ t → a s → a t

private theorem orient (L A B : Finset α → Prop) (n : Finset α) (v : α)
    (nv : v ∈ n) (a0 : A {v}) (aUp : increasing A) (bUp : increasing B)
    (low : ∀ s, L s ↔ A s ∧ B s) (high : ∀ s, L s ∨ meets s n ↔ A s ∨ B s)
    (pair : ∀ i ∈ n, ¬ L {v,i}) :
    ∀ s, (A s ↔ L s ∨ meets s n) ∧ (B s ↔ L s) := by
  have one (i : α) (hi : i ∈ n) : A {i} := by
    have av : A {v,i} := aUp _ _ (by simp) a0
    have nb : ¬B {i} := by
      intro bi
      exact pair i hi ((low _).2 ⟨av,bUp _ _ (by simp) bi⟩)
    have existsI : meets {i} n := ⟨i,by simp,hi⟩
    exact ((high _).1 (Or.inr existsI)).resolve_right nb
  intro s
  have touch (m : meets s n) : A s := by
    obtain ⟨i,his,hin⟩ := m
    exact aUp _ _ (by simpa using his) (one i hin)
  have ofHigh : L s ∨ meets s n → A s := by
    rintro (l|m)
    · exact ((low _).1 l).1
    · exact touch m
  exact ⟨⟨fun a => (high _).2 (Or.inl a),ofHigh⟩,
    ⟨fun b => (low _).2 ⟨ofHigh ((high _).2 (Or.inr b)),b⟩,
     fun l => ((low _).1 l).2⟩⟩

/-- At a triangle-free vertex the sensitive independent contexts are connected through
singleton neighbors. Any two increasing rails for a majority decoder are the cofactors. -/
theorem forced (L A B : Finset α → Prop) (n : Finset α) (v : α)
    (nv : v ∈ n) (aUp : increasing A) (bUp : increasing B)
    (low : ∀ s, L s ↔ A s ∧ B s) (high : ∀ s, L s ∨ meets s n ↔ A s ∨ B s)
    (pair : ∀ i ∈ n, ¬ L {v,i}) :
    (∀ s, (A s ↔ L s ∨ meets s n) ∧ (B s ↔ L s)) ∨
    (∀ s, (B s ↔ L s ∨ meets s n) ∧ (A s ↔ L s)) := by
  have touched : meets {v} n := ⟨v,by simp,nv⟩
  rcases (high _).1 (Or.inr touched) with av|bv
  · exact Or.inl (orient L A B n v nv av aUp bUp low high pair)
  · apply Or.inr
    exact orient L B A n v nv bv bUp aUp (fun s => (low s).trans and_comm)
      (fun s => (high s).trans or_comm) pair

end PEqualNP.Outside.L_meta_9755_aux.MedianRails
