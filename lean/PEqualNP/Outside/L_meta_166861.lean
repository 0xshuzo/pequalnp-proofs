import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166861_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [2, 9]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_166861_aux

theorem PEqualNP.Outside.L_meta_166861 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557642821821005823 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_166861_aux.witness,
   by simp [PEqualNP.Outside.L_meta_166861_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
