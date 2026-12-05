import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156193_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [3, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_156193_aux

theorem PEqualNP.Outside.L_meta_156193 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699973487548747008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_156193_aux.witness,
   by simp [PEqualNP.Outside.L_meta_156193_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
