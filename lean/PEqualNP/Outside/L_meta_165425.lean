import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165425_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.not, [3]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_165425_aux

theorem PEqualNP.Outside.L_meta_165425 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12681856173862748160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_165425_aux.witness,
   by simp [PEqualNP.Outside.L_meta_165425_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
