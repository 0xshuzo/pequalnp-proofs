import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170676_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.not, [2]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_170676_aux

theorem PEqualNP.Outside.L_meta_170676 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1081161882531856641 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_170676_aux.witness,
   by simp [PEqualNP.Outside.L_meta_170676_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
