import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_33605

theorem permanent_support {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I Nat) :
    0 < A.permanent ↔ ∃ p : Equiv.Perm I, ∀ i, 0 < A (p i) i := by
  classical
  have eq : A.permanent = Fintype.card (Σ p : Equiv.Perm I, ∀ i, Fin (A (p i) i)) := by
    simp only [Matrix.permanent, Fintype.card_sigma, Fintype.card_pi, Fintype.card_fin]
  rw [eq,Fintype.card_pos_iff]
  constructor
  · rintro ⟨⟨p,w⟩⟩
    exact ⟨p,fun i => Nat.zero_lt_of_lt (w i).isLt⟩
  · rintro ⟨p,h⟩
    exact ⟨⟨p,fun i => ⟨0,h i⟩⟩⟩

end PEqualNP.Outside.L_meta_33605
