import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167908 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699974312165690368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.not, [4]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [7, 2]⟩,
      ⟨.or, [8, 3]⟩, ⟨.and, [9, 1]⟩], 10⟩
  exact ⟨c, by simp [c, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
