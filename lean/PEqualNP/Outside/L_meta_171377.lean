import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171377_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [1, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 8]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171377_aux

theorem PEqualNP.Outside.L_meta_171377 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18414092478178393859 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_171377_aux.C0, PEqualNP.Outside.L_meta_171377_aux.fan, by decide, by decide +kernel⟩
