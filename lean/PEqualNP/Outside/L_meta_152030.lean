import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152030 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687848292666588 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [0, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [9, 10]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
