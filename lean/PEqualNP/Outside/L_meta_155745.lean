import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155745_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [9, 12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155745_aux

theorem PEqualNP.Outside.L_meta_155745 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445336677350833914 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_155745_aux.witness, PEqualNP.Outside.L_meta_155745_aux.basis, by decide, ?_⟩
  decide +kernel
