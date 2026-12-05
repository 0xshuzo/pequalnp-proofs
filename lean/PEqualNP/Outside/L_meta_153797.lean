import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153797_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [9, 0]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153797_aux

theorem PEqualNP.Outside.L_meta_153797 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18427584718518873770 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_153797_aux.C0, PEqualNP.Outside.L_meta_153797_aux.fan, by decide, by decide +kernel⟩
