import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155690 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723554723717344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.or, [1, 2]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [6, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
