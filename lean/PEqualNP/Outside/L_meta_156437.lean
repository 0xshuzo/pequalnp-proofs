import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156437_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [0, 9]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156437_aux

theorem PEqualNP.Outside.L_meta_156437 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1426083840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_156437_aux.C0, PEqualNP.Outside.L_meta_156437_aux.fan, by decide, by decide +kernel⟩
