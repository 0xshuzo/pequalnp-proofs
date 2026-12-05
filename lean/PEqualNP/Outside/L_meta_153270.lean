import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153270 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13907046379027218636 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
