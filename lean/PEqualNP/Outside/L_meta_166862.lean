import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166862_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [7, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_166862_aux

theorem PEqualNP.Outside.L_meta_166862 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699749187478618112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_166862_aux.witness,
   by simp [PEqualNP.Outside.L_meta_166862_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
