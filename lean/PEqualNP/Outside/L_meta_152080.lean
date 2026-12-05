import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152080_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [2, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_152080_aux

theorem PEqualNP.Outside.L_meta_152080 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889313185719173312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_152080_aux.witness,
   by simp [PEqualNP.Outside.L_meta_152080_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
