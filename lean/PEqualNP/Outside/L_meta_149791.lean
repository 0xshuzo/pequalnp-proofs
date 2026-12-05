import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149791_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [3, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149791_aux

theorem PEqualNP.Outside.L_meta_149791 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17149931685358390272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_149791_aux.C0, PEqualNP.Outside.L_meta_149791_aux.fan, by decide, by decide +kernel⟩
