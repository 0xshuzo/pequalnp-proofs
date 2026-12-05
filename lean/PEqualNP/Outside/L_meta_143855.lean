import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143855 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (191965934161362944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [1, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [4, 10]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
