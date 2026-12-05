import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153059_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.not, [5]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_153059_aux

theorem PEqualNP.Outside.L_meta_153059 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4080268083 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_153059_aux.witness,
   by simp [PEqualNP.Outside.L_meta_153059_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
