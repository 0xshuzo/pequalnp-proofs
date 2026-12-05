import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144557 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2004318071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [7, 8]⟩], 8⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
