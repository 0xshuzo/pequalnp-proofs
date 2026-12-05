import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166168_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_166168_aux

theorem PEqualNP.Outside.L_meta_166168 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16131893861198856191 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_166168_aux.witness,
   by simp [PEqualNP.Outside.L_meta_166168_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
