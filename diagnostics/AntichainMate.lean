import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9822_aux.AntichainMate

section
variable {V : Type} {f : Set V → Prop} {lo hi : Set (Set V)}
    {h r : Set V → Bool} {dec : Set V → Bool → Prop}

def Up (r : Set V → Bool) := ∀ ⦃X Y : Set V⦄, X ⊆ Y → r X = true → r Y = true

def DecoderUp (dec : Set V → Bool → Prop) :=
  ∀ ⦃X Y : Set V⦄ ⦃a b : Bool⦄, X ⊆ Y → (a = true → b = true) → dec X a → dec Y b

theorem replace (D : DecoderUp dec) (R : Up r)
    (orig : ∀ X, dec X (!(h X)) ↔ f X)
    (low : ∀ X, f X → ∃ E ∈ lo, E ⊆ X ∧ f E)
    (high : ∀ X, ¬ f X → ∃ I ∈ hi, X ⊆ I ∧ ¬ f I)
    (p : ∀ E ∈ lo, h E = false → r E = true)
    (q : ∀ I ∈ hi, h I = true → r I = false)
    (X : Set V) : dec X (r X) ↔ f X := by
  constructor
  · intro d
    by_contra no
    obtain ⟨I, hI, XI, bad⟩ := high X no
    apply bad
    apply (orig I).mp
    apply D XI _ d
    intro rx
    cases e : h I with
    | false => rfl
    | true =>
        have := R XI rx
        rw [q I hI e] at this
        contradiction
  · intro yes
    obtain ⟨E, hE, EX, good⟩ := low X yes
    apply D EX _ ((orig E).mpr good)
    intro ne
    cases eqh : h E with
    | false => exact R EX (p E hE eqh)
    | true => simp [eqh] at ne

end
end PEqualNP.Outside.L_meta_9822_aux.AntichainMate
