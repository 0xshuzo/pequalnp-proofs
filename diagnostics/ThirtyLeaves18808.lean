import PEqualNP.Defs
import Mathlib.Tactic
namespace PEqualNP.Outside.L_meta_18808.Window
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def F : DMFormula 14 := (.or (.or (.or (.or (.or (.or (.and (.and (.lit 0 true) (.or (.lit 0 true) (.lit 7 true))) (.or (.or (.lit 7 true) (.lit 11 true)) (.lit 13 true))) (.and (.lit 1 true) (.or (.or (.lit 7 true) (.lit 8 true)) (.lit 12 true)))) (.and (.lit 2 true) (.or (.or (.lit 8 true) (.lit 9 true)) (.lit 13 true)))) (.and (.lit 3 true) (.or (.or (.lit 7 true) (.lit 9 true)) (.lit 10 true)))) (.and (.lit 4 true) (.or (.or (.lit 8 true) (.lit 10 true)) (.lit 11 true)))) (.and (.lit 5 true) (.or (.or (.lit 9 true) (.lit 11 true)) (.lit 12 true)))) (.and (.lit 6 true) (.or (.or (.lit 10 true) (.lit 12 true)) (.lit 13 true))))
def edges : List (Fin 7 × Fin 7) := [
  (0,0), (0,4), (0,6), (1,0), (1,1), (1,5), (2,1), (2,2), (2,6), (3,0), (3,2), (3,3), (4,1), (4,3), (4,4), (5,2), (5,4), (5,5), (6,3), (6,5), (6,6)]

theorem outputCorrect (x : Fin 14 → Bool) : F.eval x = true ↔
    ∃ p l : Fin 7, p ∈ fanoLines l ∧ x (Fin.castAdd 7 p) = true ∧ x (Fin.natAdd 7 l) = true := by
  have memEdge : ∀ p l : Fin 7, (p,l) ∈ edges ↔ p ∈ fanoLines l := by decide
  have he : F.eval x =
      edges.any (fun e => x (Fin.castAdd 7 e.1) && x (Fin.natAdd 7 e.2)) := by
    simp [F, edges, DMFormula.eval] <;> bv_decide
  rw [he,List.any_eq_true]
  constructor
  · rintro ⟨⟨p,l⟩,m,h⟩
    exact ⟨p,l,(memEdge p l).mp m,by simpa using h⟩
  · rintro ⟨p,l,m,h⟩
    exact ⟨(p,l),(memEdge p l).mpr m,by simpa using h⟩

theorem twoLeafRelaxation : have x1 : PEqualNP.MetaComplexity.DMFormula (14 : ℕ) → PEqualNP.MetaComplexity.DMFormula (14 : ℕ) → Prop → Prop → Prop := fun (x1 x2 : PEqualNP.MetaComplexity.DMFormula (14 : ℕ)) (x3 x4 : Prop) => x3 ∧ x4 ∧ ¬∃ (x5 : Fin (14 : ℕ)), x1 = PEqualNP.MetaComplexity.DMFormula.lit x5 Bool.true ∧ x2 = PEqualNP.MetaComplexity.DMFormula.lit x5 Bool.true; have x2 : PEqualNP.MetaComplexity.DMFormula (14 : ℕ) → Prop := fun (x2 : PEqualNP.MetaComplexity.DMFormula (14 : ℕ)) => PEqualNP.MetaComplexity.DMFormula.rec (fun (x3 : Fin (14 : ℕ)) (x4 : Bool) => x4 = Bool.true) x1 x1 x2; have x3 : ℕ → PEqualNP.MetaComplexity.DMFormula (14 : ℕ) → ℕ := fun (x3 : ℕ) (x4 : PEqualNP.MetaComplexity.DMFormula (14 : ℕ)) => PEqualNP.MetaComplexity.DMFormula.rec (fun (x5 : Fin (14 : ℕ)) (x6 : Bool) => if ↑x5 = x3 then (1 : ℕ) else (0 : ℕ)) (fun (x5 x6 : PEqualNP.MetaComplexity.DMFormula (14 : ℕ)) (x7 x8 : ℕ) => x7 + x8) (fun (x5 x6 : PEqualNP.MetaComplexity.DMFormula (14 : ℕ)) (x7 x8 : ℕ) => Max.max x7 x8) x4; ∀ (x4 : PEqualNP.CircuitLowerBounds.Circuit), x4.size ≤ (27 : ℕ) → PEqualNP.TopForm.IsAO2 (14 : ℕ) x4 → (∀ x7 ∈ x4.gates, x7.inputs.Nodup) → (∀ (x8 : Fin (14 : ℕ) → Bool), x4.eval (List.ofFn x8) = Bool.true ↔ ∃ (x9 : Fin (7 : ℕ)) (x10 : Fin (7 : ℕ)), x9 ∈ PEqualNP.CircuitLowerBounds.fanoLines x10 ∧ x8 (Fin.castAdd (7 : ℕ) x9) = Bool.true ∧ x8 (Fin.natAdd (7 : ℕ) x10) = Bool.true) → (2 : ℕ) ≤ x4.lineDeg (14 : ℕ) {(0 : ℕ)} → (2 : ℕ) ≤ x4.lineDeg (14 : ℕ) {(7 : ℕ)} → ∃ (x11 : PEqualNP.MetaComplexity.DMFormula (14 : ℕ)), x2 x11 ∧ x11.leaves ≤ (30 : ℕ) ∧ (∀ (x12 : Fin (14 : ℕ) → Bool), x11.eval x12 = x4.eval (List.ofFn x12)) ∧ (2 : ℕ) ≤ x3 (0 : ℕ) x11 ∧ (2 : ℕ) ≤ x3 (7 : ℕ) x11 := by
  intro clean good deg C _ _ _ ev _ _
  refine ⟨F, ?_, by decide, ?_, ?_, ?_⟩
  · dsimp [good,clean,F]
    all_goals simp
  · intro x
    exact Bool.eq_iff_iff.mpr ((outputCorrect x).trans (ev x).symm)
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.L_meta_18808.Window
