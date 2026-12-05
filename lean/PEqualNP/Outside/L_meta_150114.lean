import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150114 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12288259086654408704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.or, [1, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
