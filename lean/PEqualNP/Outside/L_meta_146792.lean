import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146792_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [7, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146792_aux

theorem PEqualNP.Outside.L_meta_146792 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432107378959712256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_146792_aux.witness, PEqualNP.Outside.L_meta_146792_aux.basis, by decide, ?_⟩
  decide +kernel
