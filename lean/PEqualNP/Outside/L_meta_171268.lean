import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171268_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [11, 3]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171268_aux

theorem PEqualNP.Outside.L_meta_171268 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743030032498687 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_171268_aux.C0, PEqualNP.Outside.L_meta_171268_aux.fan, by decide, by decide +kernel⟩
