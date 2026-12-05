import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159168 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18230005034517528575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [0, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [7]⟩,
      ⟨.or, [1, 2]⟩, ⟨.or, [8, 9]⟩], 10⟩
  exact ⟨c, by simp [c, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
