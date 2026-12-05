import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164496_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [12, 11]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164496_aux

theorem PEqualNP.Outside.L_meta_164496 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4899991162527433984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_164496_aux.C0, PEqualNP.Outside.L_meta_164496_aux.fan, by decide, by decide +kernel⟩
