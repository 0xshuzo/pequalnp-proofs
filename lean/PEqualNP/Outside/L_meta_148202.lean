import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148202_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.not, [3]⟩, ⟨.or, [5, 0]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148202_aux

theorem PEqualNP.Outside.L_meta_148202 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687997184870570 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_148202_aux.C0, PEqualNP.Outside.L_meta_148202_aux.fan, by decide, by decide +kernel⟩
