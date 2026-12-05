import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144865_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144865_aux

theorem PEqualNP.Outside.L_meta_144865 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2305596715387797503 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_144865_aux.witness, PEqualNP.Outside.L_meta_144865_aux.basis, by decide, ?_⟩
  decide +kernel
