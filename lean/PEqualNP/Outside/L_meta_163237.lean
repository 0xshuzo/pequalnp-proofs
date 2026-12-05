import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_163237 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229782938318869845 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [2, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [1, 7]⟩,
      ⟨.or, [8, 0]⟩, ⟨.not, [9]⟩], 10⟩
  exact ⟨c, by simp [c, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
