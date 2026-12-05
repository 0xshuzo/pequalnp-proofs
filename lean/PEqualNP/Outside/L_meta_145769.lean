import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145769_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145769_aux

theorem PEqualNP.Outside.L_meta_145769 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3684507446000353280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_145769_aux.C0, PEqualNP.Outside.L_meta_145769_aux.fan, by decide, by decide +kernel⟩
