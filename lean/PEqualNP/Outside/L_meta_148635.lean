import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148635_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 2]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148635_aux

theorem PEqualNP.Outside.L_meta_148635 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16195120184569143296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_148635_aux.C0, PEqualNP.Outside.L_meta_148635_aux.fan, by decide, by decide +kernel⟩
