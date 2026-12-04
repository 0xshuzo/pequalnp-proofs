import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17185_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [6, 10]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 11]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 14]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩

theorem upper12 : HasCircuitSize 6
    (fun x : Fin 6 → Bool => (911992841807876096 : ℕ).testBit (tableIndex x)) 12 := by
  refine ⟨witness, ?_, by decide, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel

end PEqualNP.Outside.L_lib_17185_aux
