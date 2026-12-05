import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156812_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156812_aux

theorem PEqualNP.Outside.L_meta_156812 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743343312466000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_156812_aux.C0, PEqualNP.Outside.L_meta_156812_aux.fan, by decide, by decide +kernel⟩
