import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165557_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [9, 1]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 4]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165557_aux

theorem PEqualNP.Outside.L_meta_165557 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462676042186803 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165557_aux.C0, PEqualNP.Outside.L_meta_165557_aux.fan, by decide, by decide +kernel⟩
