import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151390_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [5, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151390_aux

theorem PEqualNP.Outside.L_meta_151390 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148633210533183488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_151390_aux.C0, PEqualNP.Outside.L_meta_151390_aux.fan, by decide, by decide +kernel⟩
