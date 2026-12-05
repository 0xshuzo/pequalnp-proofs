import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169001_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [8, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_169001_aux

theorem PEqualNP.Outside.L_meta_169001 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8607504785520984063 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_169001_aux.witness,
   by simp [PEqualNP.Outside.L_meta_169001_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
