import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149475_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149475_aux

theorem PEqualNP.Outside.L_meta_149475 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743802065502400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_149475_aux.C0, PEqualNP.Outside.L_meta_149475_aux.fan, by decide, by decide +kernel⟩
