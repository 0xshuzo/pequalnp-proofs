import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148459_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [10, 5]⟩, ⟨.and, [11, 8]⟩, ⟨.and, [12, 9]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148459_aux

theorem PEqualNP.Outside.L_meta_148459 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16141112170728390656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_148459_aux.C0, PEqualNP.Outside.L_meta_148459_aux.fan, by decide, by decide +kernel⟩
