import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148403

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_148403

theorem PEqualNP.Outside.L_meta_148403 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859414961962 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [4, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [3, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
