import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150888 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777214277943295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
