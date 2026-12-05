import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152154_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [0, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_152154_aux

theorem PEqualNP.Outside.L_meta_152154 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11719107999734735008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_152154_aux.witness,
   by simp [PEqualNP.Outside.L_meta_152154_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
