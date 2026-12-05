import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148568_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [0, 3]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148568_aux

theorem PEqualNP.Outside.L_meta_148568 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249983811856674815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_148568_aux.C0, PEqualNP.Outside.L_meta_148568_aux.fan, by decide, by decide +kernel⟩
