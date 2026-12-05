import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152689_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [3, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_152689_aux

theorem PEqualNP.Outside.L_meta_152689 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18377218693597298568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_152689_aux.witness,
   by simp [PEqualNP.Outside.L_meta_152689_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
