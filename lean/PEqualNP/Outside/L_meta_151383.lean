import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151383

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [8, 6]⟩,
    ⟨.or, [9, 3]⟩], 10⟩

end PEqualNP.Outside.L_meta_151383

open PEqualNP.Outside.L_meta_151383 PEqualNP.MetaComplexity in
theorem PEqualNP.Outside.L_meta_151383 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967443530514176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨witness, by simp [FanInTwo, witness], by decide, ?_⟩
  decide +kernel
