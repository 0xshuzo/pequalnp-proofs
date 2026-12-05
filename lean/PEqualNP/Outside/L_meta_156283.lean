import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156283_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [5, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_156283_aux

theorem PEqualNP.Outside.L_meta_156283 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687981436665856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_156283_aux.witness,
   by simp [PEqualNP.Outside.L_meta_156283_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
