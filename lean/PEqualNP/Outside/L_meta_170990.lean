import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170990_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 4]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170990_aux

theorem PEqualNP.Outside.L_meta_170990 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446463706834338563 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_170990_aux.C0, PEqualNP.Outside.L_meta_170990_aux.fan, by decide, by decide +kernel⟩
