import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148798_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [11, 4]⟩, ⟨.not, [12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148798_aux

theorem PEqualNP.Outside.L_meta_148798 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (244087286420991 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_148798_aux.C0, PEqualNP.Outside.L_meta_148798_aux.fan, by decide, by decide +kernel⟩
