import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170515 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229482698558406656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [2, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [7]⟩,
      ⟨.and, [8, 6]⟩, ⟨.and, [9, 4]⟩], 10⟩
  exact ⟨c, by simp [c, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
