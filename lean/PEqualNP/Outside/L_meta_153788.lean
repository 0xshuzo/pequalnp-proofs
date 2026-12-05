import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153788 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18082228416818707443 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [1, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 7]⟩,
      ⟨.and, [3, 0]⟩, ⟨.or, [8, 9]⟩], 10⟩
  exact ⟨c, by simp [c, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
