import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147082_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147082_aux

theorem PEqualNP.Outside.L_meta_147082 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18083635813160450805 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_147082_aux.witness, PEqualNP.Outside.L_meta_147082_aux.basis, by decide, ?_⟩
  decide +kernel
