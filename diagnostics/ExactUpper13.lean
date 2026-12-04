import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16769_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [1, 3]⟩, ⟨.not, [1]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [7, 13]⟩, ⟨.and, [11, 12]⟩, ⟨.not, [14]⟩, ⟨.and, [10, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩

theorem upper13 : HasCircuitSize 6
    (fun x : Fin 6 → Bool => (18374418473423784960 : ℕ).testBit (tableIndex x)) 13 := by
  refine ⟨witness, ?_, by decide, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel

end PEqualNP.Outside.L_lib_16769_aux
