import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164024_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.not, [5]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [8, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_164024_aux

theorem PEqualNP.Outside.L_meta_164024 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4283498320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_164024_aux.witness,
   by simp [PEqualNP.Outside.L_meta_164024_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
