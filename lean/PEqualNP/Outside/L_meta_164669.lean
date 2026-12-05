import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164669_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.not, [5]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [3, 10]⟩, ⟨.and, [9, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_164669_aux

theorem PEqualNP.Outside.L_meta_164669 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294033679613492992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_164669_aux.witness,
   by simp [PEqualNP.Outside.L_meta_164669_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
