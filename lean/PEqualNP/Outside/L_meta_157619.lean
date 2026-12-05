import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157619_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 4]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157619_aux

theorem PEqualNP.Outside.L_meta_157619 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557361348781211648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_157619_aux.C0, PEqualNP.Outside.L_meta_157619_aux.fan, by decide, by decide +kernel⟩
