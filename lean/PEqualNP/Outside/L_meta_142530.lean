import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142530

def C0 : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [1, 2]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [8]⟩], 9⟩

theorem fit : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142530

theorem PEqualNP.Outside.L_meta_142530 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1519214273221711189 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_142530.C0, PEqualNP.Outside.L_meta_142530.fit, by decide, by decide +kernel⟩
