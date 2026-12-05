import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148508_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [4]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [5, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148508_aux

theorem PEqualNP.Outside.L_meta_148508 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073420996607 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_148508_aux.C0, PEqualNP.Outside.L_meta_148508_aux.fan, by decide, by decide +kernel⟩
