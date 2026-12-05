import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145557_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 4]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145557_aux

theorem PEqualNP.Outside.L_meta_145557 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446732348448789845 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_145557_aux.C0, PEqualNP.Outside.L_meta_145557_aux.fan, by decide, by decide +kernel⟩
