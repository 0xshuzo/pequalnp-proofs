import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168553 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18086169126673252094 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [0, 2]⟩, ⟨.and, [5, 3]⟩, ⟨.not, [7]⟩,
      ⟨.and, [8, 1]⟩, ⟨.or, [9, 6]⟩], 10⟩
  exact ⟨c, by simp [c, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
