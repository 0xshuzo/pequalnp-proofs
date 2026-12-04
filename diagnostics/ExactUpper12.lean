import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16395_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [5]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [11, 14]⟩, ⟨.not, [15]⟩, ⟨.and, [13, 16]⟩], 17⟩

theorem upper12 : HasCircuitSize 6
    (fun x : Fin 6 → Bool => (1152649858519660784 : ℕ).testBit (tableIndex x)) 12 := by
  refine ⟨witness, ?_, by decide, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel

end PEqualNP.Outside.L_lib_16395_aux
