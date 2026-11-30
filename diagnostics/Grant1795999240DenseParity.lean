import PEqualNP.Outside.L_meta_10006

namespace DenseParity
open Finset PEqualNP.Outside.L_meta_10006
open scoped BigOperators

def minCaps (a b : ℕ) : Prop :=
  (a=1 → b≤25) ∧ (a=2 → b≤20) ∧ (a=3 → b≤16) ∧ (a=4 → b≤13) ∧ (a=5 → b≤11)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem data : ∀ a b : Fin 32, minCaps a.val b.val → minCaps b.val a.val →
    56 ≤ a.val*b.val → a.val*b.val ≤ 60 →
    a.val*(b.val % 2) ≤ 2*(60-a.val*b.val) := by
  unfold minCaps
  decide +kernel

theorem parityFee (A B : Finset V) (good : Area.Moments.EmptyRectangle matrix A B)
    (large : 56 ≤ A.card*B.card) : A.card*(B.card%2) ≤ 2*(60-A.card*B.card) := by
  have get {I : V → V → Bool} (X Y : Finset V) (deg : Area.Moments.rowDegree I)
      (join : Area.Moments.uniqueJoin I) (rect : Area.Moments.EmptyRectangle I X Y) :
      minCaps X.card Y.card := by
    obtain ⟨a,b,c,d,e,_⟩ := Area.Moments.cap_small I X Y deg join rect
    exact ⟨a,b,c,d,e⟩
  have smallA : A.card < 32 := by have := Finset.card_le_univ A; simpa using (Nat.lt_succ_of_le this)
  have smallB : B.card < 32 := by have := Finset.card_le_univ B; simpa using (Nat.lt_succ_of_le this)
  exact data ⟨A.card,smallA⟩ ⟨B.card,smallB⟩
    (get A B Area.matrix_row_degree Area.matrix_row_join good)
    (get B A Area.matrix_col_degree Area.matrix_col_join (fun i hi j hj => good j hj i hi))
    large (Area.matrix_area_le_60 A B good)

theorem dense {k : ℕ} (R : Fin k → Box) (cap : k ≤ 17) (good : ∀ t, plain (R t))
    (covers : ∀ i j, matrix i j = false → ∃ t, i ∈ (R t).1 ∧ j ∈ (R t).2)
    (high : 241 ≤ ∑ i, rowLoad matrix R i) : evenCount matrix R ≤ 8 := by
  have total := total_deficit R good
  have load := row_total_load R good covers row_counts
  have budget : (∑ t, deficit (boxSize (R t))) ≤ 4 := by omega
  have fees (t : Fin k) : (R t).1.card*((R t).2.card%2) ≤ 2*deficit (boxSize (R t)) := by
    have b := Finset.single_le_sum (f:=fun u => deficit (boxSize (R u))) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    change 60-(R t).1.card*(R t).2.card ≤ _ at b
    exact parityFee _ _ (good t) (by omega)
  have sumFee := Finset.sum_le_sum (s:=univ) (fun t _ => fees t)
  rw [← Finset.mul_sum] at sumFee
  have bound := even_count_le matrix R (row_load R good covers row_counts)
  omega
end DenseParity
