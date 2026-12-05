import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171218_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [2, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_171218_aux

theorem PEqualNP.Outside.L_meta_171218 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521884616621296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_171218_aux.witness,
   by simp [PEqualNP.Outside.L_meta_171218_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
