import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164717_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [3, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_164717_aux

theorem PEqualNP.Outside.L_meta_164717 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374779942438199040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_164717_aux.witness,
   by simp [PEqualNP.Outside.L_meta_164717_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
