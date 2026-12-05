import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148952 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (720856298832330492 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.or, [1, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.not, [4]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [10, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
