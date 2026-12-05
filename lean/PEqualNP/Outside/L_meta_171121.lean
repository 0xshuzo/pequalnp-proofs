import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171121_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [3]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171121_aux

theorem PEqualNP.Outside.L_meta_171121 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446740770896412927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_171121_aux.C0, PEqualNP.Outside.L_meta_171121_aux.fan, by decide, by decide +kernel⟩
