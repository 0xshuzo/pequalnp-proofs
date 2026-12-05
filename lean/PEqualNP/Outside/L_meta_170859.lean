import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170859_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 0]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170859_aux

theorem PEqualNP.Outside.L_meta_170859 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (35783202 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_170859_aux.C0, PEqualNP.Outside.L_meta_170859_aux.fan, by decide, by decide +kernel⟩
