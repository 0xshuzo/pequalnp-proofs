import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152283_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_152283_aux

theorem PEqualNP.Outside.L_meta_152283 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4785293652984063 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_152283_aux.witness,
   by simp [PEqualNP.Outside.L_meta_152283_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
