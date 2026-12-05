import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154983_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.not, [0]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [5, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154983_aux

theorem PEqualNP.Outside.L_meta_154983 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073675800060 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_154983_aux.C0, PEqualNP.Outside.L_meta_154983_aux.fan, by decide, by decide +kernel⟩
