import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151875_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 5]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151875_aux

theorem PEqualNP.Outside.L_meta_151875 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (432081677141934080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_151875_aux.C0, PEqualNP.Outside.L_meta_151875_aux.fan, by decide, by decide +kernel⟩
