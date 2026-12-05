import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148393_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 2]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148393_aux

theorem PEqualNP.Outside.L_meta_148393 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17434546811543221235 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_148393_aux.C0, PEqualNP.Outside.L_meta_148393_aux.fan, by decide, by decide +kernel⟩
