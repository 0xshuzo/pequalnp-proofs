import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153077_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [7, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_153077_aux

theorem PEqualNP.Outside.L_meta_153077 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446648042535755936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_153077_aux.witness,
   by simp [PEqualNP.Outside.L_meta_153077_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
