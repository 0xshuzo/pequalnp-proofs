import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139117_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [3, 2]⟩, ⟨.not, [11]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [14]⟩, ⟨.and, [10, 13]⟩, ⟨.and, [15, 16]⟩], 17⟩

theorem upper12 : HasCircuitSize 6
    (fun x : Fin 6 → Bool => (227585215744752 : ℕ).testBit (tableIndex x)) 12 := by
  refine ⟨witness, ?_, by decide, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel

end PEqualNP.Outside.L_meta_139117_aux
