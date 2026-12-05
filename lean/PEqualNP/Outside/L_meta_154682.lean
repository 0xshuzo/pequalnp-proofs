import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154682_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_154682_aux

theorem PEqualNP.Outside.L_meta_154682 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374873400674877440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_154682_aux.witness,
   by simp [PEqualNP.Outside.L_meta_154682_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
