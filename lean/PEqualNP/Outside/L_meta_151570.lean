import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151570 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3679228755098681103 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [3, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.not, [1]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [8, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
