import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164523_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [7, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_164523_aux

theorem PEqualNP.Outside.L_meta_164523 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699960293325324288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_164523_aux.witness,
   by simp [PEqualNP.Outside.L_meta_164523_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
