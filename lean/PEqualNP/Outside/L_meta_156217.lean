import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156217_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_156217_aux

theorem PEqualNP.Outside.L_meta_156217 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927589402102726656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_156217_aux.witness,
   by simp [PEqualNP.Outside.L_meta_156217_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
