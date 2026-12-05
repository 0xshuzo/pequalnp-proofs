import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159009_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [2, 0]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [7, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159009_aux

theorem PEqualNP.Outside.L_meta_159009 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072421094195 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_159009_aux.C0, PEqualNP.Outside.L_meta_159009_aux.fan, by decide, by decide +kernel⟩
