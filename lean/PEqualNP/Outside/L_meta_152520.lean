import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152520_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_152520_aux

theorem PEqualNP.Outside.L_meta_152520 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787213827045085248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_152520_aux.witness,
   by simp [PEqualNP.Outside.L_meta_152520_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
