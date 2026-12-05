import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147253_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147253_aux

theorem PEqualNP.Outside.L_meta_147253 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3996724182850207743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_147253_aux.witness, PEqualNP.Outside.L_meta_147253_aux.basis, by decide, ?_⟩
  decide +kernel
