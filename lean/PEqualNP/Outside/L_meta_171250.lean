import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171250_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [10, 5]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171250_aux

theorem PEqualNP.Outside.L_meta_171250 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073456888490 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_171250_aux.C0, PEqualNP.Outside.L_meta_171250_aux.fan, by decide, by decide +kernel⟩
