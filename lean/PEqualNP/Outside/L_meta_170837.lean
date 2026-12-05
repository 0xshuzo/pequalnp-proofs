import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170837_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_170837_aux

theorem PEqualNP.Outside.L_meta_170837 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14747824233583922176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_170837_aux.witness,
   by simp [PEqualNP.Outside.L_meta_170837_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
