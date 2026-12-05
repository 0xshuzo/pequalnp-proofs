import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169342_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [0, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [8, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_169342_aux

theorem PEqualNP.Outside.L_meta_169342 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2242604964614460757 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_169342_aux.witness,
   by simp [PEqualNP.Outside.L_meta_169342_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
