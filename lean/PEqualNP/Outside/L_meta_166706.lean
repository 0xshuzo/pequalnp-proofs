import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166706_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_166706_aux

theorem PEqualNP.Outside.L_meta_166706 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14251025087167057871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_166706_aux.witness,
   by simp [PEqualNP.Outside.L_meta_166706_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
