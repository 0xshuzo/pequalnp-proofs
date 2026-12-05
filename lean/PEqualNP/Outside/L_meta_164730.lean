import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164730_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.not, [5]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [6, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_164730_aux

theorem PEqualNP.Outside.L_meta_164730 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445336677350703098 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_164730_aux.witness,
   by simp [PEqualNP.Outside.L_meta_164730_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
