import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140307_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [8, 6]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140307_aux

theorem PEqualNP.Outside.L_meta_140307 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3679778519502631697 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_140307_aux.witness, PEqualNP.Outside.L_meta_140307_aux.basis, by decide, ?_⟩
  decide +kernel
