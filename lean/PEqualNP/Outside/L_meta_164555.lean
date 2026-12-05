import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164555_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [11, 2]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164555_aux

theorem PEqualNP.Outside.L_meta_164555 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521884448847088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_164555_aux.C0, PEqualNP.Outside.L_meta_164555_aux.fan, by decide, by decide +kernel⟩
