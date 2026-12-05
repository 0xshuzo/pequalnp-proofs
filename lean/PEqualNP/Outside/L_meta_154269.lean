import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154269_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154269_aux

theorem PEqualNP.Outside.L_meta_154269 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (244087286455807 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_154269_aux.C0, PEqualNP.Outside.L_meta_154269_aux.fan, by decide, by decide +kernel⟩
