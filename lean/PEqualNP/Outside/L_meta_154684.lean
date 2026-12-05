import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154684_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [11, 7]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154684_aux

theorem PEqualNP.Outside.L_meta_154684 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743708379443360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_154684_aux.C0, PEqualNP.Outside.L_meta_154684_aux.fan, by decide, by decide +kernel⟩
