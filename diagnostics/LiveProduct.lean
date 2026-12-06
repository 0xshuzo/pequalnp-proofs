import PEqualNP.Defs

namespace CliqueMarginal
open scoped BigOperators
variable {V A B : Type} [Fintype V] [Fintype A] [Fintype B]

/-- Project independent coordinates to any live subtype with their joint law preserved. -/
theorem project (S : Finset V) (p : V → A → ℝ) (norm : ∀ i,∑ a,p i a=1)
    (F : (↥S → A) → ℝ) :
    (∑ x : V → A, (∏ i,p i (x i)) * F (fun i => x i.val)) =
    ∑ y : ↥S → A, (∏ i,p i.val (y i)) * F y := by
  classical
  let r := fun (x : V → A) (i : ↥S) => x i.val
  let w := fun (y : ↥S → A) (i : V) (a : A) =>
    if h : i∈S then if a=y ⟨i,h⟩ then p i a else 0 else p i a
  have factor (x : V → A) (y : ↥S → A) :
      (∏ i,w y i (x i)) = if r x=y then ∏ i,p i (x i) else 0 := by
    split_ifs with same
    · subst y
      apply Finset.prod_congr rfl; intro i _
      by_cases h : i∈S <;> simp [w,h,r]
    · have witness : ∃ i : ↥S, x i.val≠y i := by
        by_contra! h; exact same (funext h)
      obtain ⟨i,ne⟩ := witness
      apply Finset.prod_eq_zero (Finset.mem_univ i.val)
      simp [w,i.property,ne]
  have marginal (y : ↥S → A) :
      (∏ i,∑ a,w y i a) = ∏ i : ↥S,p i.val (y i) := by
    let v := fun i : V => if h : i∈S then p i (y ⟨i,h⟩) else 1
    calc
      _ = ∏ i,v i := by
        apply Finset.prod_congr rfl; intro i _
        by_cases h : i∈S <;> simp [v,w,h,norm]
      _ = ∏ i ∈ S,v i :=
        (Finset.prod_subset (Finset.subset_univ S) (fun i _ hn => by simp [v,hn])).symm
      _ = _ := by
        apply Finset.prod_bij (fun i hi => (⟨i,hi⟩ : ↥S))
        · intros; exact Finset.mem_univ _
        · intro i hi j hj eq; exact congrArg Subtype.val eq
        · intro j _; exact ⟨j.val,j.property,rfl⟩
        · intro i hi; simp [v,hi]
  calc
    _ = ∑ x : V → A, ∑ y : ↥S → A, (∏ i,w y i (x i))*F y := by
      apply Finset.sum_congr rfl; intro x _
      simp_rw [factor]
      simp [ite_mul,r]
    _ = ∑ y : ↥S → A, (∏ i,∑ a,w y i a)*F y := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y _
      rw [←Finset.sum_mul,Fintype.prod_sum]
    _ = _ := by simp_rw [marginal]

/-- Push a complete product law through possibly different coordinate maps. -/
theorem push [DecidableEq B] (f : V → A → B) (p : V → A → ℝ) (F : (V → B) → ℝ) :
    (∑ x : V → A, (∏ i,p i (x i)) * F (fun i => f i (x i))) =
    ∑ y : V → B, (∏ i,∑ a,if f i a=y i then p i a else 0) * F y := by
  classical
  let r := fun (x : V → A) i => f i (x i)
  let w := fun (y : V → B) i a => if f i a=y i then p i a else 0
  have factor (x : V → A) (y : V → B) :
      (∏ i,w y i (x i)) = if r x=y then ∏ i,p i (x i) else 0 := by
    split_ifs with same
    · subst y; simp [r,w]
    · have witness : ∃ i, f i (x i)≠y i := by by_contra! h; exact same (funext h)
      obtain ⟨i,ne⟩ := witness
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [w,ne]
  calc
    _ = ∑ x : V → A, ∑ y : V → B, (∏ i,w y i (x i))*F y := by
      apply Finset.sum_congr rfl; intro x _
      simp_rw [factor]
      simp [ite_mul,r]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y _
      rw [←Finset.sum_mul,Fintype.prod_sum]

end CliqueMarginal
