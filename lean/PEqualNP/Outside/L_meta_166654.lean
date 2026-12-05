import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166654 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085044313157334003 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [0, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [9, 10]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
