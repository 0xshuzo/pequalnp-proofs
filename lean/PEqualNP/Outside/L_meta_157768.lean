import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157768_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [11, 8]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157768_aux

theorem PEqualNP.Outside.L_meta_157768 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521883202682880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_157768_aux.C0, PEqualNP.Outside.L_meta_157768_aux.fan, by decide, by decide +kernel⟩
