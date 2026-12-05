import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155284_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [11, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_155284_aux

theorem PEqualNP.Outside.L_meta_155284 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361588496535421056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_155284_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155284_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
