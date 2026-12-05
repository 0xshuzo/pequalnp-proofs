import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151024_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [9, 1]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151024_aux

theorem PEqualNP.Outside.L_meta_151024 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10126498280243760264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_151024_aux.C0, PEqualNP.Outside.L_meta_151024_aux.fan, by decide, by decide +kernel⟩
