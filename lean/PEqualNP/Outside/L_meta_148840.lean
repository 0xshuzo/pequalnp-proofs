import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148840

def circuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [5]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [3, 7]⟩,
    ⟨.or, [2, 8]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_148840

theorem PEqualNP.Outside.L_meta_148840 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (364515656823930895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨L_meta_148840.circuit, ?_, by decide, ?_⟩
  · intro g hg
    simp [L_meta_148840.circuit] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · have rows : ∀ a b c d e f : Bool,
        let x : Fin 6 → Bool := ![a, b, c, d, e, f]
        L_meta_148840.circuit.eval (List.ofFn x) =
          (364515656823930895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
      decide +kernel
    intro x
    have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
      funext i
      fin_cases i <;> rfl
    exact hx ▸ rows (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
