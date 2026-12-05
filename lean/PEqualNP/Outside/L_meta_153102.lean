import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153102_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [4]⟩, ⟨.and, [1, 9]⟩, ⟨.not, [8]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153102_aux

theorem PEqualNP.Outside.L_meta_153102 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (51539659980 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_153102_aux.C0, PEqualNP.Outside.L_meta_153102_aux.fan, by decide, by decide +kernel⟩
