import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166372_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [6, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_166372_aux

theorem PEqualNP.Outside.L_meta_166372 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446726408761708303 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_166372_aux.witness,
   by simp [PEqualNP.Outside.L_meta_166372_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
