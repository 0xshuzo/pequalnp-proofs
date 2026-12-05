import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164527 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398881598113054720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [0]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [5, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
