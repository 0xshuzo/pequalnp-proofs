import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155962 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868082074056933183 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [1, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [7, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
