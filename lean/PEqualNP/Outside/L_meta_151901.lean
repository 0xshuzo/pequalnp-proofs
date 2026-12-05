import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151901

open PEqualNP.CircuitLowerBounds

def circuit : Circuit :=
  ⟨[⟨.not, [2]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [9, 1]⟩], 10⟩

end PEqualNP.Outside.L_meta_151901

open PEqualNP.Outside.L_meta_151901

theorem PEqualNP.Outside.L_meta_151901 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10127619779746332672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨circuit, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
  · decide +kernel
