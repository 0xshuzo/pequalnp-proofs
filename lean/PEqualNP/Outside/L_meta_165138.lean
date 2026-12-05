import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165138_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [1, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_165138_aux

theorem PEqualNP.Outside.L_meta_165138 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18172301783773019388 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_165138_aux.witness,
   by simp [PEqualNP.Outside.L_meta_165138_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
