import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165165_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_165165_aux

theorem PEqualNP.Outside.L_meta_165165 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67835400667791360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_165165_aux.witness,
   by simp [PEqualNP.Outside.L_meta_165165_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
