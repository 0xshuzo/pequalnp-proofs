import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153526_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_153526_aux

theorem PEqualNP.Outside.L_meta_153526 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446739679907478528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_153526_aux.witness,
   by simp [PEqualNP.Outside.L_meta_153526_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
