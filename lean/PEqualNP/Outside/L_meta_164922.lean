import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164922_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.not, [5]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [4, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_164922_aux

theorem PEqualNP.Outside.L_meta_164922 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446709855705100014 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_164922_aux.witness,
   by simp [PEqualNP.Outside.L_meta_164922_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
