import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152756_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_152756_aux

theorem PEqualNP.Outside.L_meta_152756 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818627657990092 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_152756_aux.witness,
   by simp [PEqualNP.Outside.L_meta_152756_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
