import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147004_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [4]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [5, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147004_aux

theorem PEqualNP.Outside.L_meta_147004 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12295108453403197440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_147004_aux.C0, PEqualNP.Outside.L_meta_147004_aux.fan, by decide, by decide +kernel⟩
