import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148548_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.not, [5]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148548_aux

theorem PEqualNP.Outside.L_meta_148548 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859431673736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_148548_aux.C0, PEqualNP.Outside.L_meta_148548_aux.fan, by decide, by decide +kernel⟩
