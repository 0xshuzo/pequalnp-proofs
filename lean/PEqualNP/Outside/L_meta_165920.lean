import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165920_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [9, 5]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165920_aux

theorem PEqualNP.Outside.L_meta_165920 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073421123278 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_165920_aux.C0, PEqualNP.Outside.L_meta_165920_aux.fan, by decide, by decide +kernel⟩

