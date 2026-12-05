import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154874_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.not, [3]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [6, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_154874_aux

theorem PEqualNP.Outside.L_meta_154874 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1130139276039622415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_154874_aux.witness,
   by simp [PEqualNP.Outside.L_meta_154874_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
