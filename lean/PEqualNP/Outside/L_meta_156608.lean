import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156608_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156608_aux

theorem PEqualNP.Outside.L_meta_156608 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744056529682363 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_156608_aux.C0, PEqualNP.Outside.L_meta_156608_aux.fan, by decide, by decide +kernel⟩
