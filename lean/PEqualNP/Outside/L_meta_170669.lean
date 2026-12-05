import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170669_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [3, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [8, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_170669_aux

theorem PEqualNP.Outside.L_meta_170669 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757170444058493013 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_170669_aux.witness,
   by simp [PEqualNP.Outside.L_meta_170669_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
