import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145134_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.not, [2]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145134_aux

theorem PEqualNP.Outside.L_meta_145134 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374703041065455375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_145134_aux.C0, PEqualNP.Outside.L_meta_145134_aux.fan, by decide, by decide +kernel⟩
