import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152434_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [0]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [7, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152434_aux

theorem PEqualNP.Outside.L_meta_152434 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398798773952512000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_152434_aux.C0, PEqualNP.Outside.L_meta_152434_aux.fan, by decide, by decide +kernel⟩
