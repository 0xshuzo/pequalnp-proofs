import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153055_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [6, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_153055_aux

theorem PEqualNP.Outside.L_meta_153055 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (22518341739499600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_153055_aux.witness,
   by simp [PEqualNP.Outside.L_meta_153055_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
