import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145709_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.and, [3, 0]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [10, 1]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145709_aux

theorem PEqualNP.Outside.L_meta_145709 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432367740129692876 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_145709_aux.C0, PEqualNP.Outside.L_meta_145709_aux.fan, by decide, by decide +kernel⟩
