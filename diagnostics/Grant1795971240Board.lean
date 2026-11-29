import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18053.Board
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm PEqualNP.EdgeOwnership

abbrev Row := Fin 26
abbrev Rel (x3 x4 : Row) : Prop := ∃ (x5 : Fin (13 : ℕ)) (x6 : Fin (13 : ℕ)), (x5 = x6 ∨ x5 = x6 + (1 : Fin (13 : ℕ)) ∨ x5 = x6 + (3 : Fin (13 : ℕ)) ∨ x5 = x6 + (9 : Fin (13 : ℕ))) ∧ (x3 = Fin.castAdd (13 : ℕ) x5 ∧ x4 = Fin.natAdd (13 : ℕ) x6 ∨ x4 = Fin.castAdd (13 : ℕ) x5 ∧ x3 = Fin.natAdd (13 : ℕ) x6)

open PEqualNP.EdgeOwnership in
lemma pairInput_true {n : ℕ} (u v w : Fin n) : pairInput u v w = true ↔ w = u ∨ w = v := by
  simp [pairInput]

open PEqualNP.EdgeOwnership in
lemma graphFun_pair {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) :
    graphFun G ∅ (pairInput u v) = true ↔ G.Adj u v := by
  simp only [graphFun, Finset.notMem_empty, false_and, exists_false, decide_false,
    Bool.false_or, decide_eq_true_eq, pairInput_true]
  constructor
  · rintro ⟨a, b, hab, ha, hb⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (G.irrefl hab).elim
    · exact hab
    · exact hab.symm
    · exact (G.irrefl hab).elim
  · intro h
    exact ⟨u, v, h, Or.inl rfl, Or.inr rfl⟩


abbrev marked (v : Row) : Prop := v = 0 ∨ v = 1 ∨ v = 14
instance (p q : Row) : Decidable (Rel p q) := by unfold Rel; infer_instance
instance (v : Row) : Decidable (marked v) := by unfold marked; infer_instance

lemma representative_false : ∀ v : Row, marked v → ¬Rel 0 v := by decide +kernel

lemma noEdge (G : SimpleGraph Row) [DecidableRel G.Adj] (board : ∀ u v, G.Adj u v ↔ Rel u v)
    {v : Row} (hv : marked v) : graphFun G ∅ (pairInput 0 v) = false := by
  cases he : graphFun G ∅ (pairInput 0 v) with
  | false => rfl
  | true => exact (representative_false v hv ((board 0 v).mp ((graphFun_pair G 0 v).mp he))).elim

lemma marked_below (G : SimpleGraph Row) [DecidableRel G.Adj]
    (board : ∀ u v, G.Adj u v ↔ Rel u v) (C : Circuit) (j : Nat)
    (below : BelowF G C j) {v : Row} (hv : marked v) :
    gateVal 26 C j (pairInput 0 v) = false := by
  cases hh : gateVal 26 C j (pairInput 0 v) with
  | false => rfl
  | true =>
    have h := below (pairInput 0 v) hh
    rw [noEdge G board hv] at h
    contradiction

end PEqualNP.Outside.L_meta_18053.Board
