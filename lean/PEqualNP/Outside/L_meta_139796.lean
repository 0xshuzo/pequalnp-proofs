import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139796 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18052829228214814856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [6, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
