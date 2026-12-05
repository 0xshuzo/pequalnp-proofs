import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170982_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170982_aux

theorem PEqualNP.Outside.L_meta_170982 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650249276555264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_170982_aux.C0, PEqualNP.Outside.L_meta_170982_aux.fan, by decide, by decide +kernel⟩
