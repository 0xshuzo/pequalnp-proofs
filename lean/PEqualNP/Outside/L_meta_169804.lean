import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169804_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [11, 8]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169804_aux

theorem PEqualNP.Outside.L_meta_169804 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446638524871516160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_169804_aux.C0, PEqualNP.Outside.L_meta_169804_aux.fan, by decide, by decide +kernel⟩
