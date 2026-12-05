import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147681 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71776806272696320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  let witness : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [0, 5]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 4]⟩,
      ⟨.not, [3]⟩, ⟨.and, [8, 9]⟩], 10⟩
  refine ⟨witness, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]
