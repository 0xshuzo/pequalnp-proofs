import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168680_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [0]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168680_aux

theorem PEqualNP.Outside.L_meta_168680 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743851516576836 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_168680_aux.C0, PEqualNP.Outside.L_meta_168680_aux.fan, by decide, by decide +kernel⟩
