import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166107

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 3]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.or, [1, 8]⟩,
    ⟨GateOp.and, [2, 7]⟩,
    ⟨GateOp.or, [10, 5]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.or, [11, 12]⟩], 13⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem tableCorrect : ∀ assignment : Fin 6 → Bool,
    witness.eval (List.ofFn assignment) =
      (18446744069703201008 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex assignment) := by
  intro assignment
  have asTuple : assignment =
      ![assignment 0, assignment 1, assignment 2, assignment 3, assignment 4, assignment 5] := by
    funext index
    fin_cases index <;> rfl
  rw [asTuple]
  generalize assignment 0 = bitZero
  generalize assignment 1 = bitOne
  generalize assignment 2 = bitTwo
  generalize assignment 3 = bitThree
  generalize assignment 4 = bitFour
  generalize assignment 5 = bitFive
  cases bitZero <;> cases bitOne <;> cases bitTwo <;>
    cases bitThree <;> cases bitFour <;> cases bitFive <;> rfl

end PEqualNP.Outside.L_meta_166107

theorem PEqualNP.Outside.L_meta_166107 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069703201008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_166107.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166107.witness],
    by decide, PEqualNP.Outside.L_meta_166107.tableCorrect⟩
