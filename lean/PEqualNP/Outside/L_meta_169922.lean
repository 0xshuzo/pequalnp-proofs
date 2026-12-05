import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169922_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [1, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_169922_aux

theorem PEqualNP.Outside.L_meta_169922 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757390809381519552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_169922_aux.witness,
   by simp [PEqualNP.Outside.L_meta_169922_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
