import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167018 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967734732639436 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [3, 5]⟩, ⟨.not, [4]⟩, ⟨.not, [1]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [9, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
