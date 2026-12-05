import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170808 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073424273408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.not, [3]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [7, 6]⟩,
      ⟨.and, [8, 4]⟩, ⟨.or, [9, 5]⟩], 10⟩
  exact ⟨c, by simp [c, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
