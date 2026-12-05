import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164729_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [1, 10]⟩, ⟨.and, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_164729_aux

theorem PEqualNP.Outside.L_meta_164729 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757394966909864072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_164729_aux.witness,
   by simp [PEqualNP.Outside.L_meta_164729_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
