import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169020_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [1, 5]⟩, ⟨.not, [5]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [9]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [8, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_169020_aux

theorem PEqualNP.Outside.L_meta_169020 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757183328960380927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_169020_aux.witness,
   by simp [PEqualNP.Outside.L_meta_169020_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
