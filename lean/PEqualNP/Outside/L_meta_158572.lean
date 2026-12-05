import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158572_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158572_aux

theorem PEqualNP.Outside.L_meta_158572 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699749187160637440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_158572_aux.C0, PEqualNP.Outside.L_meta_158572_aux.fan, by decide, by decide +kernel⟩

