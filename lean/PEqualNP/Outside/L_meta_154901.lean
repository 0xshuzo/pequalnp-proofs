import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154901_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_154901_aux

theorem PEqualNP.Outside.L_meta_154901 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388629424548556 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_154901_aux.witness,
   by simp [PEqualNP.Outside.L_meta_154901_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
