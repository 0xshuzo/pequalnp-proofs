import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139805 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470681804960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [9, 5]⟩, ⟨.not, [4]⟩, ⟨.and, [11, 10]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
