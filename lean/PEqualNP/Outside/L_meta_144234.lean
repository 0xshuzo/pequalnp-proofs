import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144234_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [10, 8]⟩, ⟨.and, [11, 9]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144234_aux

theorem PEqualNP.Outside.L_meta_144234 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13871297961763323904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_144234_aux.C0, PEqualNP.Outside.L_meta_144234_aux.fan, by decide, by decide +kernel⟩
