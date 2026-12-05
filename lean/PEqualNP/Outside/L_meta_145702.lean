import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145702_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 0]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145702_aux

theorem PEqualNP.Outside.L_meta_145702 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153113714446862472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_145702_aux.C0, PEqualNP.Outside.L_meta_145702_aux.fan, by decide, by decide +kernel⟩
