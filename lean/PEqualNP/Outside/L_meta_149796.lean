import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149796

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_149796

theorem PEqualNP.Outside.L_meta_149796 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249977906276630528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.or, [4, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [8, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
