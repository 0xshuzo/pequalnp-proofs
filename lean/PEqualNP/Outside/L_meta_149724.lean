import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149724_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149724_aux

theorem PEqualNP.Outside.L_meta_149724 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (280594508480511 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_149724_aux.C0, PEqualNP.Outside.L_meta_149724_aux.fan, by decide, by decide +kernel⟩
