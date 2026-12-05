import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152738_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 6]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152738_aux

theorem PEqualNP.Outside.L_meta_152738 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872211966012620895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_152738_aux.C0, PEqualNP.Outside.L_meta_152738_aux.fan, by decide, by decide +kernel⟩
