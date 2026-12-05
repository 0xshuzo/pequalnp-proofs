import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152181 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14106121772558648067 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.and, [1, 2]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
