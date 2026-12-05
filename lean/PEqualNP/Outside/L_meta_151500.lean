import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151500_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151500_aux

theorem PEqualNP.Outside.L_meta_151500 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742961296047868 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_151500_aux.C0, PEqualNP.Outside.L_meta_151500_aux.fan, by decide, by decide +kernel⟩
