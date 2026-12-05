import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165355_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 4]⟩, ⟨.not, [1]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [4, 10]⟩, ⟨.not, [12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165355_aux

theorem PEqualNP.Outside.L_meta_165355 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4991677233854021631 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_165355_aux.witness, PEqualNP.Outside.L_meta_165355_aux.basis, by decide, ?_⟩
  decide +kernel
