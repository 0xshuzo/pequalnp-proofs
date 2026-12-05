import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153407 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2814792969096970 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [5, 3]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [7]⟩,
      ⟨.or, [3, 0]⟩, ⟨.and, [8, 9]⟩], 10⟩
  exact ⟨c, by simp [c, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
