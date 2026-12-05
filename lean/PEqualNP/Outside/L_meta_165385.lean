import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165385_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_165385_aux

theorem PEqualNP.Outside.L_meta_165385 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446736347063349360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_165385_aux.witness,
   by simp [PEqualNP.Outside.L_meta_165385_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
