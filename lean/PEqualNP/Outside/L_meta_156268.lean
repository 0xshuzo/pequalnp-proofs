import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156268_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.not, [4]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_156268_aux

theorem PEqualNP.Outside.L_meta_156268 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (280375465143808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_156268_aux.witness,
   by simp [PEqualNP.Outside.L_meta_156268_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
