import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139773 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777214294589440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.or, [4, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [0, 9]⟩], 8⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
