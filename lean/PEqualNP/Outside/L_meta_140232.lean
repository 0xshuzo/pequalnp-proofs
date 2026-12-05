import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140232_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140232_aux

theorem PEqualNP.Outside.L_meta_140232 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12613086166825742090 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_140232_aux.witness, PEqualNP.Outside.L_meta_140232_aux.basis, by decide, ?_⟩
  decide +kernel
