import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166692_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [4, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_166692_aux

theorem PEqualNP.Outside.L_meta_166692 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446463715424272384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_166692_aux.witness,
   by simp [PEqualNP.Outside.L_meta_166692_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
