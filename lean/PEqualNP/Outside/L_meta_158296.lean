import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158296 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859431346090 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [5]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [3, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
