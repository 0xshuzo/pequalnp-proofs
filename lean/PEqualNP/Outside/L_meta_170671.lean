import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170671_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_170671_aux

theorem PEqualNP.Outside.L_meta_170671 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3690474766188622655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_170671_aux.witness,
   by simp [PEqualNP.Outside.L_meta_170671_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
