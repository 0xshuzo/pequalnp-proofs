import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141396 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521678474969024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.or, [1, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [0]⟩], 8⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
