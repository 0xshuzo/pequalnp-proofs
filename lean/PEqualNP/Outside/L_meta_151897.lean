import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151897_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151897_aux

theorem PEqualNP.Outside.L_meta_151897 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422761530373881856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_151897_aux.C0, PEqualNP.Outside.L_meta_151897_aux.fan, by decide, by decide +kernel⟩
