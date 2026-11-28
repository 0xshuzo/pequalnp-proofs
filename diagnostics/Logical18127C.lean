import PEqualNP.Outside.L_meta_2225
import PEqualNP.Outside.L_meta_18125

namespace Fano18127
open PEqualNP.CircuitLowerBounds

private theorem repeated (n : Nat) (xs : List Nat)
    (bad : ¬ (xs.filter (fun a => decide (n ≤ a))).Nodup) :
    ∃ w, n ≤ w ∧ 2 ≤ xs.count w := by
  induction xs with
  | nil => simp at bad
  | cons a xs ih =>
    by_cases keep : n ≤ a
    · by_cases present : a ∈ xs
      · have cp : 0 < xs.count a := List.count_pos_iff.mpr present
        exact ⟨a,keep,by simpa using (show 2 ≤ xs.count a + 1 by omega)⟩
      · have tail : ¬ (xs.filter (fun b => decide (n ≤ b))).Nodup := by
          intro good
          apply bad
          simp only [List.filter_cons,keep,decide_true,if_true,List.nodup_cons]
          exact ⟨fun h => present (List.mem_filter.mp h).1,good⟩
        obtain ⟨w,hw,hc⟩ := ih tail
        exact ⟨w,hw,by simp only [List.count_cons]; split <;> omega⟩
    · have tail : ¬ (xs.filter (fun b => decide (n ≤ b))).Nodup := by
        simpa [List.filter_cons,keep] using bad
      obtain ⟨w,hw,hc⟩ := ih tail
      exact ⟨w,hw,by simp only [List.count_cons]; split <;> omega⟩

def Posted : Prop := have x1 : Fin (7 : ℕ) → Fin (7 : ℕ) → Prop := fun (x1 x2 : Fin (7 : ℕ)) => x1 = x2 ∨ x1 = x2 + (1 : Fin (7 : ℕ)) ∨ x1 = x2 + (3 : Fin (7 : ℕ)); have x2 : PEqualNP.CircuitLowerBounds.Circuit → Prop := fun (x2 : PEqualNP.CircuitLowerBounds.Circuit) => x2.size ≤ (27 : ℕ) ∧ (∀ (x3 : ℕ) (x4 : PEqualNP.CircuitLowerBounds.Gate), x2.gates[x3]? = Option.some x4 → (x4.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ x4.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ ∃ (x6 : ℕ) (x7 : ℕ), x4.inputs = [x6, x7] ∧ x6 ≠ x7 ∧ x6 < (14 : ℕ) + x3 ∧ x7 < (14 : ℕ) + x3) ∧ ∀ (x3 : Fin (14 : ℕ) → Bool), x2.eval (List.ofFn x3) = Bool.true ↔ ∃ (x4 : Fin (7 : ℕ)) (x5 : Fin (7 : ℕ)), x1 x4 x5 ∧ x3 (Fin.castAdd (7 : ℕ) x4) = Bool.true ∧ x3 (Fin.natAdd (7 : ℕ) x5) = Bool.true; have x3 : PEqualNP.CircuitLowerBounds.Circuit → Prop := fun (x3 : PEqualNP.CircuitLowerBounds.Circuit) => (List.filter (fun (x4 : ℕ) => Decidable.decide ((14 : ℕ) ≤ x4)) (x3.output :: List.flatMap PEqualNP.CircuitLowerBounds.Gate.inputs x3.gates)).Nodup; ∀ (x4 : PEqualNP.CircuitLowerBounds.Circuit), x2 x4 → ¬x3 x4 → (∃ (x7 : ℕ), (14 : ℕ) ≤ x7 ∧ x7 ≠ x4.output ∧ (2 : ℕ) ≤ List.count x7 (List.flatMap PEqualNP.CircuitLowerBounds.Gate.inputs x4.gates)) → (2 : ℕ) ≤ x4.lineDeg (14 : ℕ) {(0 : ℕ)} → (2 : ℕ) ≤ x4.lineDeg (14 : ℕ) {(7 : ℕ)} → ∃ (x10 : PEqualNP.CircuitLowerBounds.Circuit), x2 x10 ∧ x3 x10 ∧ (2 : ℕ) ≤ x10.lineDeg (14 : ℕ) {(0 : ℕ)} ∧ (2 : ℕ) ≤ x10.lineDeg (14 : ℕ) {(7 : ℕ)}

theorem exact_reduction : Posted ↔ (have x1 : Fin (7 : ℕ) → Fin (7 : ℕ) → Prop := fun (x1 x2 : Fin (7 : ℕ)) => x1 = x2 ∨ x1 = x2 + (1 : Fin (7 : ℕ)) ∨ x1 = x2 + (3 : Fin (7 : ℕ)); have x2 : PEqualNP.CircuitLowerBounds.Circuit → Prop := fun (x2 : PEqualNP.CircuitLowerBounds.Circuit) => x2.size ≤ (27 : ℕ) ∧ (∀ (x3 : ℕ) (x4 : PEqualNP.CircuitLowerBounds.Gate), x2.gates[x3]? = Option.some x4 → (x4.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ x4.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ ∃ (x6 : ℕ) (x7 : ℕ), x4.inputs = [x6, x7] ∧ x6 ≠ x7 ∧ x6 < (14 : ℕ) + x3 ∧ x7 < (14 : ℕ) + x3) ∧ ∀ (x3 : Fin (14 : ℕ) → Bool), x2.eval (List.ofFn x3) = Bool.true ↔ ∃ (x4 : Fin (7 : ℕ)) (x5 : Fin (7 : ℕ)), x1 x4 x5 ∧ x3 (Fin.castAdd (7 : ℕ) x4) = Bool.true ∧ x3 (Fin.natAdd (7 : ℕ) x5) = Bool.true; have x3 : PEqualNP.CircuitLowerBounds.Circuit → Prop := fun (x3 : PEqualNP.CircuitLowerBounds.Circuit) => (List.filter (fun (x4 : ℕ) => Decidable.decide ((14 : ℕ) ≤ x4)) (x3.output :: List.flatMap PEqualNP.CircuitLowerBounds.Gate.inputs x3.gates)).Nodup; ∀ C, x2 C →
    ¬ (2 ≤ C.lineDeg 14 {0} ∧ 2 ≤ C.lineDeg 14 {7})) := by
  dsimp only [Posted]
  let noFormula (C : Circuit) (good : C.size ≤ (27 : ℕ) ∧ (∀ (x3 : ℕ) (x4 : PEqualNP.CircuitLowerBounds.Gate), C.gates[x3]? = Option.some x4 → (x4.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ x4.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ ∃ (x6 : ℕ) (x7 : ℕ), x4.inputs = [x6, x7] ∧ x6 ≠ x7 ∧ x6 < (14 : ℕ) + x3 ∧ x7 < (14 : ℕ) + x3) ∧ ∀ (x3 : Fin (14 : ℕ) → Bool), C.eval (List.ofFn x3) = Bool.true ↔ ∃ (x4 : Fin (7 : ℕ)) (x5 : Fin (7 : ℕ)), (x4 = x5 ∨ x4 = x5 + 1 ∨ x4 = x5 + 3) ∧ x3 (Fin.castAdd (7 : ℕ) x4) = Bool.true ∧ x3 (Fin.natAdd (7 : ℕ) x5) = Bool.true) (form : (List.filter (fun w : Nat => decide (14 ≤ w)) (C.output :: C.gates.flatMap Gate.inputs)).Nodup)
      (p : 2 ≤ C.lineDeg 14 {0}) (l : 2 ≤ C.lineDeg 14 {7}) : False := by
    have z := PEqualNP.Outside.L_meta_2225 C (0 : Fin 7) (0 : Fin 7) good form (Or.inl rfl)
    rcases z with z | z
    · change C.lineDeg 14 {0} ≤ 1 at z
      omega
    · change C.lineDeg 14 {7} ≤ 1 at z
      omega
  constructor
  · intro original C good marks
    rcases marks with ⟨p,l⟩
    have nf := fun h => noFormula C good h p l
    obtain ⟨w,hw,rep⟩ := repeated 14 (C.output :: C.gates.flatMap Gate.inputs) nf
    let Result : Circuit → Prop := fun C => C.size ≤ (27 : ℕ) ∧ (∀ (x3 : ℕ) (x4 : PEqualNP.CircuitLowerBounds.Gate), C.gates[x3]? = Option.some x4 → (x4.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ x4.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ ∃ (x6 : ℕ) (x7 : ℕ), x4.inputs = [x6, x7] ∧ x6 ≠ x7 ∧ x6 < (14 : ℕ) + x3 ∧ x7 < (14 : ℕ) + x3) ∧ ∀ (x3 : Fin (14 : ℕ) → Bool), C.eval (List.ofFn x3) = Bool.true ↔ ∃ (x4 : Fin (7 : ℕ)) (x5 : Fin (7 : ℕ)), (x4 = x5 ∨ x4 = x5 + 1 ∨ x4 = x5 + 3) ∧ x3 (Fin.castAdd (7 : ℕ) x4) = Bool.true ∧ x3 (Fin.natAdd (7 : ℕ) x5) = Bool.true
    rcases (show ∃ D, Result D ∧ (List.filter (fun w => decide (14 ≤ w)) (D.output :: D.gates.flatMap Gate.inputs)).Nodup ∧ 2 ≤ D.lineDeg 14 {0} ∧ 2 ≤ D.lineDeg 14 {7} from (by
      by_cases same : w = C.output
      · subst w
        have hp : 0 < (C.gates.flatMap Gate.inputs).count C.output := by
          have ct : (C.output :: C.gates.flatMap Gate.inputs).count C.output =
              (C.gates.flatMap Gate.inputs).count C.output+1 := by simp
          rw [ct] at rep
          omega
        exact PEqualNP.Outside.L_meta_18125 C good nf hw (List.count_pos_iff.mp hp) p l
      · have rr : 2 ≤ (C.gates.flatMap Gate.inputs).count w := by
          simpa [List.count_cons,same,Ne.symm same] using rep
        exact original C good nf ⟨w,hw,same,rr⟩ p l)) with ⟨D,hD,on,dp,dl⟩
    exact noFormula D hD on dp dl
  · intro impossible C good _ _ p l
    exact (impossible C good ⟨p,l⟩).elim
end Fano18127
