import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156333

open PEqualNP.CircuitLowerBounds

def witnessFiveR109 : Circuit :=
  ⟨[⟨GateOp.and, [2, 3]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.and, [7, 5]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [6, 9]⟩], 10⟩

theorem fanInTwoR109 : PEqualNP.MetaComplexity.FanInTwo witnessFiveR109 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witnessFiveR109]

theorem sizeFiveR109 : witnessFiveR109.size = 5 := by
  rfl

theorem oneNotR109 : PEqualNP.NotBracket.notCount witnessFiveR109 = 1 := by
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem tableCorrectR109 : ∀ x : Fin 6 → Bool,
    witnessFiveR109.eval (List.ofFn x) =
      (87964956815360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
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

theorem upperFiveR109 : PEqualNP.MetaComplexity.HasCircuitSize 6
    (fun x : Fin 6 → Bool =>
      (87964956815360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨witnessFiveR109, fanInTwoR109, by decide, tableCorrectR109⟩

end PEqualNP.Outside.L_meta_156333

theorem PEqualNP.Outside.L_meta_156333 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (87964956815360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_156333.witnessFiveR109,
    PEqualNP.Outside.L_meta_156333.fanInTwoR109, by decide,
    PEqualNP.Outside.L_meta_156333.tableCorrectR109⟩
