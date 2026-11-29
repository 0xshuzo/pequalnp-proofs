import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9341.PairObligation

abbrev V := Fin 21
abbrev Cell := V × V
abbrev Box := Finset V × Finset V
def hits (b : Box) (x : Cell) : Prop := x.1 ∈ b.1 ∧ x.2 ∈ b.2
def legal (z : Cell → Prop) (b : Box) : Prop :=
  ∀ i ∈ b.1, ∀ j ∈ b.2, z (i, j)
def conflict (z : Cell → Prop) (x y : Cell) : Prop :=
  ¬ z (x.1, y.2) ∨ ¬ z (y.1, x.2)

theorem oneBox (z : Cell → Prop) {b : Box} (hb : legal z b)
    {x y : Cell} (h : conflict z x y) (hx : hits b x) (hy : hits b y) : False := by
  rcases h with h|h
  · exact h (hb _ hx.1 _ hy.2)
  · exact h (hb _ hy.1 _ hx.2)

theorem physicalPair {n : Nat} (z : Cell → Prop) (sup : Fin n → Box) (endBox : Box)
    (hend : legal z endBox) (x y : Cell) (h : conflict z x y)
    (hx : hits endBox x ∨ ∃ i, hits (sup i) x)
    (hy : hits endBox y ∨ ∃ i, hits (sup i) y) :
    ∃ i, hits (sup i) x ∨ hits (sup i) y := by
  rcases hx with hx|⟨i,hi⟩
  · rcases hy with hy|⟨i,hi⟩
    · exact (oneBox z hend h hx hy).elim
    · exact ⟨i, Or.inr hi⟩
  · exact ⟨i, Or.inl hi⟩

theorem packing {n k : Nat} (z : Cell → Prop) (sup : Fin n → Box) (endBox : Box)
    (hend : legal z endBox) (x y : Fin k → Cell)
    (hc : ∀ j, conflict z (x j) (y j))
    (hx : ∀ j, hits endBox (x j) ∨ ∃ i, hits (sup i) (x j))
    (hy : ∀ j, hits endBox (y j) ∨ ∃ i, hits (sup i) (y j))
    (distinct : ∀ i a b, (hits (sup i) (x a) ∨ hits (sup i) (y a)) →
        (hits (sup i) (x b) ∨ hits (sup i) (y b)) → a = b) : k ≤ n := by
  classical
  have h := fun (j : Fin k) => physicalPair z sup endBox hend (x j) (y j) (hc j) (hx j) (hy j)
  let f : Fin k → Fin n := fun j => Classical.choose (h j)
  have spec (j : Fin k) : hits (sup (f j)) (x j) ∨ hits (sup (f j)) (y j) :=
    Classical.choose_spec (h j)
  have inj : Function.Injective f := by
    intro a b hab
    have ha := spec a
    rw [hab] at ha
    exact distinct (f b) a b ha (spec b)
  simpa using Fintype.card_le_of_injective f inj

end PEqualNP.Outside.L_meta_9341.PairObligation
