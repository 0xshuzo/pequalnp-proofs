import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167197 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8576541464333778693 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [0, 1]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [3]⟩, ⟨.or, [7, 8]⟩,
      ⟨.or, [0, 2]⟩, ⟨.and, [9, 10]⟩, ⟨.not, [11]⟩], 12⟩
  exact ⟨c, by simp [c, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
