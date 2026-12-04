import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16331_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [6, 10]⟩, ⟨.not, [9]⟩, ⟨.not, [10]⟩, ⟨.and, [7, 13]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [8, 16]⟩], 17⟩

theorem upper12 : HasCircuitSize 6
    (fun x : Fin 6 → Bool => (2450070640322701896 : ℕ).testBit (tableIndex x)) 12 := by
  refine ⟨witness, ?_, by decide, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel

end PEqualNP.Outside.L_lib_16331_aux
