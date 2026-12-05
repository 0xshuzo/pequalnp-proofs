import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156917

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 2]⟩,
    ⟨GateOp.and, [6, 5]⟩,
    ⟨GateOp.and, [4, 1]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [8, 9]⟩], 10⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem tableCorrect : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) =
      (16131717256185905151 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  intro input
  have asTuple : input = ![input 0, input 1, input 2, input 3, input 4, input 5] := by
    funext index
    fin_cases index <;> rfl
  rw [asTuple]
  generalize input 0 = bitZero
  generalize input 1 = bitOne
  generalize input 2 = bitTwo
  generalize input 3 = bitThree
  generalize input 4 = bitFour
  generalize input 5 = bitFive
  cases bitZero <;> cases bitOne <;> cases bitTwo <;>
    cases bitThree <;> cases bitFour <;> cases bitFive <;> rfl

end PEqualNP.Outside.L_meta_156917

theorem PEqualNP.Outside.L_meta_156917 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16131717256185905151 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_156917.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156917.witness],
    by decide, PEqualNP.Outside.L_meta_156917.tableCorrect⟩
