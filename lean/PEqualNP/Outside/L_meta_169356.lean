import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169356_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [9, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_169356_aux

theorem PEqualNP.Outside.L_meta_169356 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18410979713523708032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_169356_aux.witness,
   by simp [PEqualNP.Outside.L_meta_169356_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
