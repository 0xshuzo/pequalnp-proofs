import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166310_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [1]⟩, ⟨.not, [2]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [6, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_166310_aux

theorem PEqualNP.Outside.L_meta_166310 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4265818363272575795 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_166310_aux.witness,
   by simp [PEqualNP.Outside.L_meta_166310_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
