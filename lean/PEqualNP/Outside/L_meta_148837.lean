import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148837 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297820551885529762 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.not, [1]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [0, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
