import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168459_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [6, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_168459_aux

theorem PEqualNP.Outside.L_meta_168459 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9840365183808045055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_168459_aux.witness,
   by simp [PEqualNP.Outside.L_meta_168459_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
