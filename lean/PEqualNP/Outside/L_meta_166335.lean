import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166335_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [2, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_166335_aux

theorem PEqualNP.Outside.L_meta_166335 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835305035776434336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_166335_aux.witness,
   by simp [PEqualNP.Outside.L_meta_166335_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
