import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153554_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_153554_aux

theorem PEqualNP.Outside.L_meta_153554 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297830554999106491 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_153554_aux.witness,
   by simp [PEqualNP.Outside.L_meta_153554_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
