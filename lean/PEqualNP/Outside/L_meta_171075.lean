import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171075_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.not, [5]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [0, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_171075_aux

theorem PEqualNP.Outside.L_meta_171075 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829383904689918 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_171075_aux.witness,
   by simp [PEqualNP.Outside.L_meta_171075_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
