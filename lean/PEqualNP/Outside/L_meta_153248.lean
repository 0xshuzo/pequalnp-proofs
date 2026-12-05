import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153248_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [6, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_153248_aux

theorem PEqualNP.Outside.L_meta_153248 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742969902951146 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_153248_aux.witness,
   by simp [PEqualNP.Outside.L_meta_153248_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
