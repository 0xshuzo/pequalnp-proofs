import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_19159
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def board (u v : Fin 5) : Bool := (7722878 : Nat).testBit (5*u.val+v.val)
def witness : Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [14, 16]⟩, ⟨.and, [17, 12]⟩, ⟨.not, [18]⟩, ⟨.or, [17, 12]⟩, ⟨.and, [19, 20]⟩],21⟩

theorem smallSigned : FanInTwo witness ∧ witness.size = 12 ∧ Represents board witness := by
  refine ⟨?_,rfl,by decide +kernel⟩
  simp [FanInTwo,witness]

theorem sufficient (lower : ¬ RepSizeAtMost board 17) :
    ¬ (∀ (n s : ℕ) (A : Fin n → Fin n → Bool) (C : Circuit), 3 ≤ n →
      FanInTwo C → C.size ≤ s → Represents A C → RepSizeAtMost A (s+(2*n-5))) := by
  intro law
  exact lower (law 5 12 board witness (by decide) smallSigned.1 smallSigned.2.1.le smallSigned.2.2)

end PEqualNP.Outside.L_meta_19159
