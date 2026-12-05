import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171056 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196766167416198655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [0, 3]⟩, ⟨.not, [4]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
