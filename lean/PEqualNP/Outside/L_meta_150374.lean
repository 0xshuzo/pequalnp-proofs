import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150374_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [0, 8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150374_aux

theorem PEqualNP.Outside.L_meta_150374 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321755120571230890 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_150374_aux.C0, PEqualNP.Outside.L_meta_150374_aux.fan, by decide, by decide +kernel⟩
