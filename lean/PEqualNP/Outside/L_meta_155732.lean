import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155732_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [4, 0]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [6, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155732_aux

theorem PEqualNP.Outside.L_meta_155732 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57421754242433024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_155732_aux.C0, PEqualNP.Outside.L_meta_155732_aux.fan, by decide, by decide +kernel⟩
