import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169453_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [10, 4]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169453_aux

theorem PEqualNP.Outside.L_meta_169453 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446686903399861384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_169453_aux.C0, PEqualNP.Outside.L_meta_169453_aux.fan, by decide, by decide +kernel⟩
