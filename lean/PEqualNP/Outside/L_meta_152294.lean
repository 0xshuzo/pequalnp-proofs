import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152294_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_152294_aux

theorem PEqualNP.Outside.L_meta_152294 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6151730171159205375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_152294_aux.witness,
   by simp [PEqualNP.Outside.L_meta_152294_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
