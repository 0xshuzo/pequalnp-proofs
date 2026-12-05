import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154726 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57421723318665408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.and, [3, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
