import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155449_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [9, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_155449_aux

theorem PEqualNP.Outside.L_meta_155449 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446532142489545258 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_155449_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155449_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
