import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152451_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_152451_aux

theorem PEqualNP.Outside.L_meta_152451 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527612319575013239 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_152451_aux.witness,
   by simp [PEqualNP.Outside.L_meta_152451_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
