import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157197_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [9, 4]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157197_aux

theorem PEqualNP.Outside.L_meta_157197 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446741878981250048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_157197_aux.C0, PEqualNP.Outside.L_meta_157197_aux.fan, by decide, by decide +kernel⟩
