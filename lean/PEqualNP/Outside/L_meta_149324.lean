import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149324 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9223090564025483264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.and, [1, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
