import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139859 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14738029782860562432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [0, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [8, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
