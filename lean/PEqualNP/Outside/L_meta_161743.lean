import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_161743_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [2, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [6, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_161743_aux

theorem PEqualNP.Outside.L_meta_161743 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709496874 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_161743_aux.C0, PEqualNP.Outside.L_meta_161743_aux.fan, by decide, by decide +kernel⟩
