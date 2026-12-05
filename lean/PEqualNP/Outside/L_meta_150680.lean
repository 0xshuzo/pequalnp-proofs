import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150680_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150680_aux

theorem PEqualNP.Outside.L_meta_150680 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432283850828456064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_150680_aux.witness, PEqualNP.Outside.L_meta_150680_aux.basis, by decide, ?_⟩
  decide +kernel
