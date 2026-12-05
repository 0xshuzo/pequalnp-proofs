import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164974_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [8, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_164974_aux

theorem PEqualNP.Outside.L_meta_164974 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441958788650958798 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_164974_aux.witness,
   by simp [PEqualNP.Outside.L_meta_164974_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
