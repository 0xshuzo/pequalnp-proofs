import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153604_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.not, [5]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_153604_aux

theorem PEqualNP.Outside.L_meta_153604 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12295013903992160000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_153604_aux.witness,
   by simp [PEqualNP.Outside.L_meta_153604_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
