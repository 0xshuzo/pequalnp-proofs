import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139739 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608536861867485866 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [0, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
