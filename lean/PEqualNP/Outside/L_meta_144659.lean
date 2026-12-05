import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144659

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [1, 4]⟩,
   ⟨.and, [4, 6]⟩,
   ⟨.or, [7, 5]⟩,
   ⟨.and, [0, 8]⟩,
   ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_144659

theorem PEqualNP.Outside.L_meta_144659 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914691809214463 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_144659.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144659.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
