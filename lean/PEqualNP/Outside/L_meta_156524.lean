import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156524 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17289040805968937731 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [0, 1]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [6, 7]⟩,
      ⟨.or, [1, 2]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 10]⟩], 11⟩
  exact ⟨c, by simp [c, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
