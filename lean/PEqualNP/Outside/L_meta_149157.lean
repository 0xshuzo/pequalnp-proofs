import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149157 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217017219979345923 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.not, [4]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [9, 10]⟩, ⟨.not, [11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
