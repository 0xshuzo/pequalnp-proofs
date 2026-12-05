import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153552_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_153552_aux

theorem PEqualNP.Outside.L_meta_153552 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829456919134207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_153552_aux.witness,
   by simp [PEqualNP.Outside.L_meta_153552_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
