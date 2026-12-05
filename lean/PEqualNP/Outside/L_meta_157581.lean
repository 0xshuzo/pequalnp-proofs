import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157581 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72038825046503150 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [4, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 5]⟩,
      ⟨.or, [1, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [7, 10]⟩], 11⟩
  exact ⟨c, by simp [c, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
