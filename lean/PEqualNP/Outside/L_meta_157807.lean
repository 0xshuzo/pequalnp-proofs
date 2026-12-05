import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157807_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [10, 1]⟩, ⟨.and, [11, 2]⟩, ⟨.and, [12, 4]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157807_aux

theorem PEqualNP.Outside.L_meta_157807 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889101250823192576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_157807_aux.C0, PEqualNP.Outside.L_meta_157807_aux.fan, by decide, by decide +kernel⟩
