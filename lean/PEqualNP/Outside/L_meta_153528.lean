import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153528_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [2, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_153528_aux

theorem PEqualNP.Outside.L_meta_153528 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229710309516374256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_153528_aux.witness,
   by simp [PEqualNP.Outside.L_meta_153528_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
