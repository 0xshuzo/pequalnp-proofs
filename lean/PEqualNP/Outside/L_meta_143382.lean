import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143382 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699960293392433152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.or, [2, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [1, 3]⟩], 8⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
