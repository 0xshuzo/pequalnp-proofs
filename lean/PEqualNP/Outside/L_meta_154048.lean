import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154048_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [9, 2]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154048_aux

theorem PEqualNP.Outside.L_meta_154048 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085120253476732927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_154048_aux.C0, PEqualNP.Outside.L_meta_154048_aux.fan, by decide, by decide +kernel⟩
