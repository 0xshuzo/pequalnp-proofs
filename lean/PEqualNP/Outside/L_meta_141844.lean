import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141844 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (270432615855605 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
