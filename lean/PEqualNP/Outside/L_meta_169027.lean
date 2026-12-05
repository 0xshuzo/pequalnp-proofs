import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169027_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [8, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_169027_aux

theorem PEqualNP.Outside.L_meta_169027 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445896337359171824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_169027_aux.witness,
   by simp [PEqualNP.Outside.L_meta_169027_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
