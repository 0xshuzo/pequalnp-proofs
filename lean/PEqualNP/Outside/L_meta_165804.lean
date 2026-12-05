import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165804_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [7, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_165804_aux

theorem PEqualNP.Outside.L_meta_165804 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2863311370 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_165804_aux.witness,
   by simp [PEqualNP.Outside.L_meta_165804_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
