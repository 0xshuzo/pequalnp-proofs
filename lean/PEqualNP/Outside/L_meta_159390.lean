import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159390 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14829735428437116165 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [1, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [0, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
