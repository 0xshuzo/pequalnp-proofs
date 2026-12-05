import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153083_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [8, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_153083_aux

theorem PEqualNP.Outside.L_meta_153083 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687776888802508 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_153083_aux.witness,
   by simp [PEqualNP.Outside.L_meta_153083_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
