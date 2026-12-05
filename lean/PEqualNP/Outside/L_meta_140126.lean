import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140126_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.not, [8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140126_aux

theorem PEqualNP.Outside.L_meta_140126 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6160736820649743743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140126_aux.witness, PEqualNP.Outside.L_meta_140126_aux.basis, by decide, ?_⟩
  decide +kernel
