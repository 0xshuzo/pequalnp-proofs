import PEqualNP.Defs

namespace Saturated9822
abbrev Code := Bool × Bool

def FourChain (v : Fin 4 → Code) := v 0 ≤ v 1 ∧ v 1 ≤ v 2 ∧ v 2 ≤ v 3
def Apart (v : Fin 4 → Code) := ∀ i j, v i=v j → i=j
theorem height : ∀ v : Fin 4 → Code, FourChain v → ¬Apart v := by
  unfold FourChain Apart
  decide +kernel

def Shape (v : Fin 4 → Code) : Prop :=
  v 0=(false,false) ∧ v 3=(true,true) ∧
  ((v 1=(false,true) ∧ v 2=(true,false)) ∨ (v 1=(true,false) ∧ v 2=(false,true)))

theorem withReceiver : ∀ v : Fin 4 → Code,
    (∀ i j, v i ≤ v j → i ≤ j) → Shape v := by
  unfold Shape
  decide +kernel

theorem fixesBoundaries {B : Type} (f : Fin 4 → B → Prop) (v : Fin 4 → Code)
    (receiver : Code → B → Prop) (rep : ∀ i b, f i b ↔ receiver (v i) b)
    (order : ∀ i j, (∀ b, f i b → f j b) → i ≤ j)
    (up : ∀ p q, p ≤ q → ∀ b, receiver p b → receiver q b) : Shape v := by
  apply withReceiver
  intro i j h
  apply order
  intro b hi
  exact (rep j b).mpr (up _ _ h b ((rep i b).mp hi))

theorem incomparableMiddle {v : Fin 4 → Code} (hs : Shape v) : ¬v 1 ≤ v 2 := by
  rcases hs.2.2 with ⟨one,two⟩|⟨one,two⟩ <;> rw [one,two] <;> decide

end Saturated9822
