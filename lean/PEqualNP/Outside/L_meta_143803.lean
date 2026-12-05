import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143803_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143803_aux

theorem PEqualNP.Outside.L_meta_143803 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9836011669514354688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_143803_aux.witness, PEqualNP.Outside.L_meta_143803_aux.basis, by decide, ?_⟩
  decide +kernel
