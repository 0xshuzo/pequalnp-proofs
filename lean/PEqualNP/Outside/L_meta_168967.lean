import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168967_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [6, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_168967_aux

theorem PEqualNP.Outside.L_meta_168967 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3311436759811 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_168967_aux.witness,
   by simp [PEqualNP.Outside.L_meta_168967_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
