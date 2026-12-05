import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166703_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.not, [4]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_166703_aux

theorem PEqualNP.Outside.L_meta_166703 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085142329608581939 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_166703_aux.witness,
   by simp [PEqualNP.Outside.L_meta_166703_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
