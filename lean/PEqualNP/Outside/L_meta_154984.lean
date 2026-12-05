import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154984

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_154984

theorem PEqualNP.Outside.L_meta_154984 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388629411135488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.and, [1, 5]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [6, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
