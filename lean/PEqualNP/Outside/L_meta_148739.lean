import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148739_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [9, 1]⟩, ⟨.not, [0]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148739_aux

theorem PEqualNP.Outside.L_meta_148739 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148895926523282500 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_148739_aux.C0, PEqualNP.Outside.L_meta_148739_aux.fan, by decide, by decide +kernel⟩
