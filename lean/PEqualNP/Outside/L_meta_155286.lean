import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155286_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [4, 8]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [7, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_155286_aux

theorem PEqualNP.Outside.L_meta_155286 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17362220992738295808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_155286_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155286_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
