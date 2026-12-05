import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155294_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [4, 11]⟩, ⟨.and, [8, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_155294_aux

theorem PEqualNP.Outside.L_meta_155294 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373560583974813696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_155294_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155294_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
