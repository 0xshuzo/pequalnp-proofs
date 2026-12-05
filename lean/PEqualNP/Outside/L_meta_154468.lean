import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154468 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (24203536582966525 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [2, 1]⟩, ⟨.not, [4]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 0]⟩,
      ⟨.or, [3, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [11, 12]⟩], 13⟩
  exact ⟨c, by simp [c, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
