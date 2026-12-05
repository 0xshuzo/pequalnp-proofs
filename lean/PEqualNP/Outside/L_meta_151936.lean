import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151936

open PEqualNP.CircuitLowerBounds

def circuit : Circuit :=
  ⟨[⟨.and, [0, 4]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [7]⟩,
    ⟨.or, [2, 3]⟩, ⟨.and, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_151936

theorem PEqualNP.Outside.L_meta_151936 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8606660296166146032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨L_meta_151936.circuit, ?_, by decide, ?_⟩
  · simp [MetaComplexity.FanInTwo, L_meta_151936.circuit]
  · decide +kernel
