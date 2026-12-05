import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148962_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148962_aux

theorem PEqualNP.Outside.L_meta_148962 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294102947252185600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_148962_aux.C0, PEqualNP.Outside.L_meta_148962_aux.fan, by decide, by decide +kernel⟩
