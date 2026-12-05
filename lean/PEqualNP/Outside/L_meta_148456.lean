import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148456_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [1]⟩, ⟨.or, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148456_aux

theorem PEqualNP.Outside.L_meta_148456 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743778215801651 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_148456_aux.C0, PEqualNP.Outside.L_meta_148456_aux.fan, by decide, by decide +kernel⟩
