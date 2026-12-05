import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151768_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [5, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151768_aux

theorem PEqualNP.Outside.L_meta_151768 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073693036303 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_151768_aux.C0, PEqualNP.Outside.L_meta_151768_aux.fan, by decide, by decide +kernel⟩
