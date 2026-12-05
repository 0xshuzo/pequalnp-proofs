import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155504

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_155504

theorem PEqualNP.Outside.L_meta_155504 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18440832862974050248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.and, [1, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [9, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
