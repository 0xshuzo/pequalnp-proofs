import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168095 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17072301679968059340 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [0, 5]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [4]⟩,
      ⟨.and, [8, 3]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [10, 1]⟩], 11⟩
  exact ⟨c, by simp [c, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
