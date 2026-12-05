import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169626 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249978590619238400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [4]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [0, 11]⟩, ⟨.and, [5, 12]⟩], 13⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
