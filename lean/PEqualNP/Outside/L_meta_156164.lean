import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156164_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_156164_aux

theorem PEqualNP.Outside.L_meta_156164 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1239615794581602303 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_156164_aux.witness,
   by simp [PEqualNP.Outside.L_meta_156164_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
