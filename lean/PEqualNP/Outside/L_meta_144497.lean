import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144497 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777215150240767 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.or, [1, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 8]⟩], 8⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
