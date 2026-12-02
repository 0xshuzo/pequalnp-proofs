import PEqualNP.Outside.L_meta_10006

namespace PEqualNP.Outside.L_meta_10008.TripleFloor
open PEqualNP.Outside.L_meta_10006 Finset
open scoped BigOperators

def twos (f : V → Nat) := (univ.filter fun j => f j = 2).card
def hasTwo (f : V → Nat) : Nat := if twos f = 0 then 0 else 1
def cost (s : Nat) : Int := 385000 + 78000*s
def rowCost (d h : Nat) : Int := 357000 + 3510*d + 229000*h

set_option maxRecDepth 10000 in
theorem finitePrice : ∀ (d : Fin 63) (s : Fin 32),
    fits d.val (d.val+2*s.val) (cost s.val) = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem finiteRowPrice : ∀ (d : Fin 63) (h : Fin 2),
    fits d.val ((1+h.val)*d.val) (rowCost d.val h.val) = true := by decide +kernel

theorem limits (f : V → Nat) (small : ∀ j, f j ≤ 2) :
    (∑ j, f j) < 63 ∧ twos f < 32 ∧ hasTwo f < 2 ∧
    (∑ j, (f j)^2) ≤ (∑ j, f j) + 2 * twos f ∧
    (∑ j, (f j)^2) ≤ (1+hasTwo f)*(∑ j, f j) := by
  have d := sum_le_sum (s:=(univ : Finset V)) (fun j _ => small j)
  simp at d
  have t := (univ.filter fun j => f j = 2).card_le_univ
  simp only [Fintype.card_fin] at t
  have h : hasTwo f ≤ 1 := by unfold hasTwo; split <;> decide
  have one (j : V) : (f j)^2 ≤ f j + 2*(if f j=2 then 1 else 0) := by
    have := small j
    rcases (by omega : f j = 0 ∨ f j = 1 ∨ f j = 2) with e|e|e <;> simp [e]
  have z := sum_le_sum (s:=(univ : Finset V)) (fun j _ => one j)
  rw [sum_add_distrib,←mul_sum,←Finset.card_filter] at z
  have two (j : V) : (f j)^2 ≤ (1+hasTwo f)*(f j) := by
    have u := small j
    by_cases e : f j = 2
    · have hp : 0 < twos f := Finset.card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,e⟩⟩
      simp [hasTwo,Nat.ne_of_gt hp,e]
    · rcases (by omega : f j = 0 ∨ f j = 1) with g|g <;> simp [g]
  have zz := sum_le_sum (s:=(univ : Finset V)) (fun j _ => two j)
  rw [←mul_sum] at zz
  exact ⟨by omega,by unfold twos; omega,by omega,z,zz⟩

set_option maxHeartbeats 2000000 in
theorem physical_floor {k : Nat} (R : Fin k → Box) (budget : k ≤ 17)
    (good : ∀ t, Area.Moments.EmptyRectangle matrix (R t).1 (R t).2)
    (covers : ∀ i j, matrix i j = false → ∃ t, i ∈ (R t).1 ∧ j ∈ (R t).2)
    (cap : ∀ i j, multiplicity R i j ≤ 3) :
    (27 ≤ ∑ i, twos (extra matrix R i)) ∧ (10 ≤ ∑ i, hasTwo (extra matrix R i)) := by
  have goodT (t : Fin k) : Area.Moments.EmptyRectangle (transposeMatrix matrix) (flip R t).1 (flip R t).2 :=
    fun j hj i hi => good t i hi j hj
  have coverT (j i : V) (h : transposeMatrix matrix j i = false) :
      ∃ t, j ∈ (flip R t).1 ∧ i ∈ (flip R t).2 := by
    obtain ⟨t,hi,hj⟩ := covers i j h
    exact ⟨t,hj,hi⟩
  have onesT (j i : V) (h : transposeMatrix matrix j i = false) : code i j = 1 := by
    change matrix i j = false at h
    simp [PEqualNP.Outside.L_meta_10006.code,h]
  obtain ⟨den,proj⟩ := row_loss_data R (fun j i => code i j) goodT coverT row_counts onesT signedData_transpose
  have caps (i j : V) : extra matrix R i j ≤ 2 := by
    cases eq : matrix i j with
    | true => rw [extra_eq_zero_of_incident matrix R good eq]; decide
    | false =>
        have h := cap i j
        simp [extra,zeroEntry,eq]
        omega
  have localPrice (i : V) :
      1000000 * projectionLoss (rowLoad matrix R i) (∑ j, (extra matrix R i j)^2) ≤
          (385000 : ℝ) + 78000 * twos (extra matrix R i) ∧
      1000000 * projectionLoss (rowLoad matrix R i) (∑ j, (extra matrix R i j)^2) ≤
          (357000 : ℝ) + 3510 * rowLoad matrix R i + 229000 * hasTwo (extra matrix R i) := by
    let f := extra matrix R i
    let d := ∑ j, f j
    let u := ∑ j, (f j)^2
    obtain ⟨hd,hs,hh,hu,hhu⟩ := limits f (caps i)
    have pos := den i
    have pn : (0 : ℤ) ≤ rationalDenom d u := by
      have h : (0 : ℝ) ≤ (rationalDenom d u : ℝ) := by rw [rationalDenom_real]; exact pos.le
      exact_mod_cast h
    have x := loss_of_numeric_bound d u (cost (twos f))
      (fits_sound (finitePrice ⟨d,hd⟩ ⟨twos f,hs⟩) hu (le_refl _) pn) pos
    have y := loss_of_numeric_bound d u (rowCost d (hasTwo f))
      (fits_sound (finiteRowPrice ⟨d,hd⟩ ⟨hasTwo f,hh⟩) hhu (le_refl _) pn) pos
    constructor
    · change 1000000 * projectionLoss d u ≤ (385000 : ℝ) + 78000 * twos f
      simpa only [cost,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat] using x
    · change 1000000 * projectionLoss d u ≤ (357000 : ℝ) + 3510 * d + 229000 * hasTwo f
      simpa only [rowCost,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat] using y
  have a := sum_le_sum (s:=(univ : Finset V)) (fun i _ => (localPrice i).1)
  have b := sum_le_sum (s:=(univ : Finset V)) (fun i _ => (localPrice i).2)
  rw [←mul_sum,sum_add_distrib,←mul_sum] at a
  rw [←mul_sum,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum] at b
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at a b
  have tot := row_total_load R good covers row_counts
  have area := sum_le_sum (s:=(univ : Finset (Fin k))) (fun t _ => Area.matrix_area_le_60 (R t).1 (R t).2 (good t))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at area
  have totalArea : (∑ t, (R t).1.card * (R t).2.card) ≤ k*60 := by simpa using area
  have capArea : (∑ t, (R t).1.card * (R t).2.card) ≤ 17*60 :=
    totalArea.trans (Nat.mul_le_mul_right 60 budget)
  have pay : 775 + (∑ i, rowLoad matrix R i) ≤ 1020 := tot.le.trans capArea
  have nn : (∑ i, rowLoad matrix R i) ≤ 245 := by omega
  have dd : (∑ i, (rowLoad matrix R i : ℝ)) ≤ 245 := by exact_mod_cast nn
  have kk : (k : ℝ) ≤ 17 := by exact_mod_cast budget
  constructor
  · by_contra fail
    have nn : (∑ i, twos (extra matrix R i)) ≤ 26 := by omega
    have bound : (∑ i, (twos (extra matrix R i) : ℝ)) ≤ 26 := by exact_mod_cast nn
    linarith
  · by_contra fail
    have nn : (∑ i, hasTwo (extra matrix R i)) ≤ 9 := by omega
    have bound : (∑ i, (hasTwo (extra matrix R i) : ℝ)) ≤ 9 := by exact_mod_cast nn
    linarith

end PEqualNP.Outside.L_meta_10008.TripleFloor
