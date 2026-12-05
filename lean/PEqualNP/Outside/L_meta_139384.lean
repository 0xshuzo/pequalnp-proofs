import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139384 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229726866615107583 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.or, [1, 2]⟩, ⟨.not, [4]⟩, ⟨.or, [6, 7]⟩], 8⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
