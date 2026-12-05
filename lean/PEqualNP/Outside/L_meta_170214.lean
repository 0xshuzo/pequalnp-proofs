import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170214 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16929007840468658927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [2, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 2]⟩,
      ⟨.or, [0, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩
  exact ⟨c, by simp [c, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
