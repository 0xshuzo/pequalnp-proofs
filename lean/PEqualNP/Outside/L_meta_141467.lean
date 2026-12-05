import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141467 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899635894321100 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [9, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
