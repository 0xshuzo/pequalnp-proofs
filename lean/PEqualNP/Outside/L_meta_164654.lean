import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164654_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [2, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_164654_aux

theorem PEqualNP.Outside.L_meta_164654 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18230005034467062005 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_164654_aux.witness,
   by simp [PEqualNP.Outside.L_meta_164654_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
