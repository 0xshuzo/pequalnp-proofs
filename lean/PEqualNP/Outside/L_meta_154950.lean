import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154950_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [0, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_154950_aux

theorem PEqualNP.Outside.L_meta_154950 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12682136549243660970 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_154950_aux.witness,
   by simp [PEqualNP.Outside.L_meta_154950_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
