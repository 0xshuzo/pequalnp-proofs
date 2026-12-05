import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151654 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (48038393178750975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [4, 3]⟩, ⟨.not, [6]⟩, ⟨.not, [5]⟩,
      ⟨.or, [8, 0]⟩, ⟨.and, [9, 7]⟩], 10⟩
  exact ⟨c, by simp [c, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
