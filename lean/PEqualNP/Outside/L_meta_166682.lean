import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166682_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [7, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_166682_aux

theorem PEqualNP.Outside.L_meta_166682 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18360329937250745548 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_166682_aux.witness,
   by simp [PEqualNP.Outside.L_meta_166682_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
