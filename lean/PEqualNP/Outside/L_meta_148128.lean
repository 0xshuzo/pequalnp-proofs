import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148128_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [10, 1]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148128_aux

theorem PEqualNP.Outside.L_meta_148128 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446723100525251788 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148128_aux.C0, PEqualNP.Outside.L_meta_148128_aux.fan, by decide, by decide +kernel⟩
