import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169326_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.not, [5]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [9, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_169326_aux

theorem PEqualNP.Outside.L_meta_169326 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369897887489326284 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_169326_aux.witness,
   by simp [PEqualNP.Outside.L_meta_169326_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
