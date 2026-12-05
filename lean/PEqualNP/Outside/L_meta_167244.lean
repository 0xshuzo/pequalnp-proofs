import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167244 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18067028531921027072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.not, [1]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 2]⟩,
      ⟨.or, [0, 8]⟩, ⟨.and, [9, 5]⟩], 10⟩
  exact ⟨c, by simp [c, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
