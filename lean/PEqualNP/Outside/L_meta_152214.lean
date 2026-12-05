import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152214 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361376563528990960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [3, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [2, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
