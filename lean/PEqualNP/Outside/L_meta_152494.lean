import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152494 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294087143130460400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.not, [5]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [4]⟩,
      ⟨.and, [0, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [10, 2]⟩], 11⟩
  exact ⟨c, by simp [c, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
