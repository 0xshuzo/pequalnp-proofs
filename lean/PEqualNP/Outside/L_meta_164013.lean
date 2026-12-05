import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164013_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [8, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_164013_aux

theorem PEqualNP.Outside.L_meta_164013 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148913587429900288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_164013_aux.witness,
   by simp [PEqualNP.Outside.L_meta_164013_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
