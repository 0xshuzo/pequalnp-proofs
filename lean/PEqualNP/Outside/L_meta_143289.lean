import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143289 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6144035792785506304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.and, [3, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [0]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
