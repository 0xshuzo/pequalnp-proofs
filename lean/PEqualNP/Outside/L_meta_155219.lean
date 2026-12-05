import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155219_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [7, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_155219_aux

theorem PEqualNP.Outside.L_meta_155219 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18440809917828475562 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_155219_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155219_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
