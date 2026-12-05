import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152670

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_152670

theorem PEqualNP.Outside.L_meta_152670 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348818177831935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.not, [4]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.not, [9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
