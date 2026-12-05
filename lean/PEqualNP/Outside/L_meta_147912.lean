import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147912_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [9, 4]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147912_aux

theorem PEqualNP.Outside.L_meta_147912 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744030759878640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_147912_aux.C0, PEqualNP.Outside.L_meta_147912_aux.fan, by decide, by decide +kernel⟩
