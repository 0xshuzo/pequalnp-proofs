import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157891 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9799982322739611648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.and, [0, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [4]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
