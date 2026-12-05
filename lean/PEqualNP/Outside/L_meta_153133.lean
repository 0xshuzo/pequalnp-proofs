import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153133_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.not, [1]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [2, 9]⟩, ⟨.and, [4, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153133_aux

theorem PEqualNP.Outside.L_meta_153133 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574251045028626432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_153133_aux.C0, PEqualNP.Outside.L_meta_153133_aux.fan, by decide, by decide +kernel⟩
