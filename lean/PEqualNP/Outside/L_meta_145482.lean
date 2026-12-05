import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145482_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145482_aux

theorem PEqualNP.Outside.L_meta_145482 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (50532111 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_145482_aux.C0, PEqualNP.Outside.L_meta_145482_aux.fan, by decide, by decide +kernel⟩
