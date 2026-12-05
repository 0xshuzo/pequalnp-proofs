import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165829_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [8, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_165829_aux

theorem PEqualNP.Outside.L_meta_165829 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742967039644756 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_165829_aux.witness,
   by simp [PEqualNP.Outside.L_meta_165829_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
