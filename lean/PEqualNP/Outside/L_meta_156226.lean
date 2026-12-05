import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156226_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_156226_aux

theorem PEqualNP.Outside.L_meta_156226 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (723390690281127936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_156226_aux.witness,
   by simp [PEqualNP.Outside.L_meta_156226_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
