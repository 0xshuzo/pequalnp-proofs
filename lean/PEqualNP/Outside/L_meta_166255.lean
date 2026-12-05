import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166255_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_166255_aux

theorem PEqualNP.Outside.L_meta_166255 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073353620168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_166255_aux.witness,
   by simp [PEqualNP.Outside.L_meta_166255_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
