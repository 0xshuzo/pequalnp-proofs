import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164525_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [5, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_164525_aux

theorem PEqualNP.Outside.L_meta_164525 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15958467307781488640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_164525_aux.witness,
   by simp [PEqualNP.Outside.L_meta_164525_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
