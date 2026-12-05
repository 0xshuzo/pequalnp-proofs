import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155290_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [3, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155290_aux

theorem PEqualNP.Outside.L_meta_155290 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9799982325021310976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_155290_aux.C0, PEqualNP.Outside.L_meta_155290_aux.fan, by decide, by decide +kernel⟩
