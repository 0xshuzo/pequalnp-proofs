import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158025_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158025_aux

theorem PEqualNP.Outside.L_meta_158025 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18347944849327586976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_158025_aux.C0, PEqualNP.Outside.L_meta_158025_aux.fan, by decide, by decide +kernel⟩
