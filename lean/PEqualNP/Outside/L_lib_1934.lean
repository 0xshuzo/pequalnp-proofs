import PEqualNP.Defs
import Mathlib.Combinatorics.SetFamily.FourFunctions

namespace PEqualNP.Outside.L_lib_1934

private theorem crossBound {U : Type} [DecidableEq U] (w : Finset U → Nat)
    (hw : ∀ S T, w S * w T ≤ w (S ∩ T) * w (S ∪ T))
    (A B C D : Finset (Finset U))
    (hc : ∀ S ∈ A, ∀ T ∈ B, S ∩ T ∈ C)
    (hd : ∀ S ∈ A, ∀ T ∈ B, S ∪ T ∈ D) :
    A.sum w * B.sum w ≤ C.sum w * D.sum w := by
  have h0 : 0 ≤ w := fun _ => Nat.zero_le _
  apply (four_functions_theorem w w w w h0 h0 h0 h0 hw A B).trans
  apply Nat.mul_le_mul <;> apply Finset.sum_le_sum_of_subset
  · intro s hs
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_infs.mp hs
    exact hc a ha b hb
  · intro s hs
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sups.mp hs
    exact hd a ha b hb

private theorem traceSum {X Q : Type} [Fintype X] [Inhabited X]
    (P : Q → X → ℚ) (legal : Q → Prop)
    (hn : ∀ q, legal q → ∑ a, P q a = 1)
    (n : Nat) (f : Fin n → (Fin n → X) → Q)
    (hl : ∀ i t, legal (f i t))
    (hc : ∀ i s t, (∀ j, j < i → s j = t j) → f i s = f i t) :
    ∑ t, ∏ i, P (f i t) (t i) = 1 := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => X)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    let q := f 0 (fun _ => default)
    have hq (t : Fin (n+1) → X) : f 0 t = q :=
      hc _ _ _ (fun j hj => (Fin.not_lt_zero j hj).elim)
    simp_rw [hq, ← Finset.mul_sum]
    have tail (a : X) : (∑ t : Fin n → X, ∏ i, P (f i.succ (Fin.cons a t)) (t i)) = 1 := by
      apply ih (fun i t => f i.succ (Fin.cons a t)) (fun _ _ => hl _ _)
      intro i s t h
      apply hc
      intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp
      · intro hk
        simpa using h k (Fin.succ_lt_succ_iff.mp hk)
    simp_rw [tail, mul_one]
    exact hn _ (hl _ _)

private theorem traceDist {X Q : Type} [Fintype X] [Inhabited X]
    (P R : Q → X → ℚ) (legal : Q → Prop) (c : ℚ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hP : ∀ q a, 0 ≤ P q a) (hR : ∀ q a, 0 ≤ R q a)
    (nP : ∀ q, legal q → ∑ a, P q a = 1) (nR : ∀ q, legal q → ∑ a, R q a = 1)
    (lo : ∀ q, legal q → ∀ a, c * R q a ≤ P q a)
    (n : Nat) [tr : Fintype (Fin n → X)] (f : Fin n → (Fin n → X) → Q) (hl : ∀ i t, legal (f i t))
    (hc : ∀ i s t, (∀ j, j < i → s j = t j) → f i s = f i t) :
    let d := (∑ t, |(∏ i, P (f i t) (t i)) - (∏ i, R (f i t) (t i))|) / 2
    d ≤ 1-c^n ∧ ((∀ i t, R (f i t) (t i) ≠ 0 →
      P (f i t) (t i) = c * R (f i t) (t i)) → d = 1-c^n) := by
  classical
  have ht : tr = @Pi.instFintype (Fin n) (fun _ => X) (instDecidableEqFin n) _ (fun _ => inferInstance) :=
    Subsingleton.elim _ _
  subst tr
  let A := fun t : Fin n → X => ∏ i, P (f i t) (t i)
  let B := fun t : Fin n → X => ∏ i, R (f i t) (t i)
  have a0 t : 0 ≤ A t := Finset.prod_nonneg fun _ _ => hP _ _
  have b0 t : 0 ≤ B t := Finset.prod_nonneg fun _ _ => hR _ _
  have hscale t : (∏ i, c * R (f i t) (t i)) = c^n * B t := by
    simp [Finset.prod_mul_distrib, B]
  have ab t : c^n * B t ≤ A t := by
    rw [← hscale]
    exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg hc0 (hR _ _))
      (fun i _ => lo _ (hl i t) _)
  have bb t : c^n * B t ≤ B t := mul_le_of_le_one_left (b0 t) (pow_le_one₀ hc0 hc1)
  let E := fun t => A t + B t - 2 * (c^n * B t)
  have es : ∑ t, E t = 2 * (1-c^n) := by
    simp only [E, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show ∑ t, A t = 1 from traceSum P legal nP n f hl hc,
      show ∑ t, B t = 1 from traceSum R legal nR n f hl hc]
    ring
  change (∑ t, |A t - B t|) / 2 ≤ _ ∧ (_ → (∑ t, |A t - B t|) / 2 = _)
  constructor
  · have le : (∑ t, |A t - B t|) ≤ ∑ t, E t := by
      apply Finset.sum_le_sum
      intro t _
      dsimp only [E]
      exact abs_le.mpr ⟨by linarith [ab t], by linarith [bb t]⟩
    linarith
  · intro he
    have eq : (∑ t, |A t - B t|) = ∑ t, E t := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases hb : B t = 0
      · simp [E, hb, abs_of_nonneg (a0 t)]
      · have ha : A t = c^n * B t := by
          rw [← hscale]
          exact Finset.prod_congr rfl fun i hi => he i t ((Finset.prod_ne_zero_iff.mp hb) i hi)
        rw [abs_of_nonpos (by linarith [bb t] : A t - B t ≤ 0)]
        dsimp only [E]
        linarith
    linarith

end PEqualNP.Outside.L_lib_1934

theorem PEqualNP.Outside.L_lib_1934 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ p : Nat,
let U := Fin p
let Mask := Finset U
let all : Finset Mask := Finset.univ
let Query := Finset Mask
∀ (V : Mask) (x y : U), x ∈ V → y ∈ V → x ≠ y →
∀ w : Mask → Nat, 0 < w ∅ → 0 < w Finset.univ →
(∀ S T, w S * w T ≤ w (S ∩ T) * w (S ∪ T)) →
let bad := fun S : Mask => x ∈ S ∧ y ∉ S
let qx := all.filter (fun S => x ∈ S)
let qy := all.filter (fun S => y ∉ S)
let legal := fun q : Query => q.Nonempty ∧
  (∀ S T : Mask, S ∩ V = T ∩ V → (S ∈ q ↔ T ∈ q)) ∧
  ((∀ S ∈ q, ∀ T : Mask, S ⊆ T → T ∈ q) ∨
   (∀ S ∈ q, ∀ T : Mask, T ⊆ S → T ∈ q))
let mass := fun (cut : Bool) (S : Mask) => if cut = true ∧ bad S then 0 else w S
let P := fun (cut : Bool) (q : Query) (a : Mask) =>
  (((q.filter (fun S => S ∩ V = a)).sum (mass cut) : Nat) : ℚ) /
  ((q.sum (mass cut) : Nat) : ℚ)
let b := ((all.filter bad).sum w : Nat)
let α := (b : ℚ) / ((min (qx.sum w) (qy.sum w) : Nat) : ℚ)
∃ best : Query, (best = qx ∨ best = qy) ∧ legal best ∧
∀ n : Nat,
let Trace := Fin n → Mask
let Plan := Fin n → Trace → Query
let dist := fun (f : Plan) =>
  ((Finset.univ : Finset Trace).sum (fun t =>
    |(Finset.univ.prod fun i => P false (f i t) (t i)) -
      (Finset.univ.prod fun i => P true (f i t) (t i))|)) / 2
let D := 1-(1-α)^n
dist (fun _ _ => best) = D ∧
∀ f : Plan, (∀ i t, legal (f i t)) →
  (∀ (i : Fin n) (s t : Trace), (∀ j : Fin n, j < i → s j = t j) → f i s = f i t) →
  dist f ≤ D) := by
  classical
  intro p U Mask all Query V x y hx hy hxy w we wu hw
  intro bad qx qy legal mass P b α
  letI : DecidableEq U := fun _ _ => Classical.propDecidable _
  letI : DecidableEq Mask := fun _ _ => Classical.propDecidable _
  letI : DecidablePred bad := fun _ => Classical.propDecidable _
  let F := all.filter bad
  let H := fun q : Query => q.filter bad
  let M := fun q : Query => q.sum w
  let G := fun q : Query => q.sum (mass true)
  let m := min (M qx) (M qy)
  have mx (s : Mask) : s ∈ qx ↔ x ∈ s := by simp [qx, all]
  have my (s : Mask) : s ∈ qy ↔ y ∉ s := by simp [qy, all]
  have mf (s : Mask) : s ∈ F ↔ bad s := by simp [F, all]
  have vis (z : U) (hz : z ∈ V) (s t : Mask) (h : s ∩ V = t ∩ V) :
      z ∈ s ↔ z ∈ t := by
    constructor
    · intro hs
      exact (Finset.mem_inter.mp (h ▸ Finset.mem_inter.mpr ⟨hs, hz⟩ : z ∈ t ∩ V)).1
    · intro ht
      exact (Finset.mem_inter.mp (h ▸ Finset.mem_inter.mpr ⟨ht, hz⟩ : z ∈ s ∩ V)).1
  have lx : legal qx := by
    refine ⟨⟨Finset.univ, (mx _).2 (Finset.mem_univ _)⟩, ?_, Or.inl ?_⟩
    · intro s t h
      exact (mx _).trans ((vis x hx s t h).trans (mx _).symm)
    · intro s hs t ht
      exact (mx _).2 (ht ((mx _).1 hs))
  have ly : legal qy := by
    refine ⟨⟨∅, (my _).2 (Finset.notMem_empty _)⟩, ?_, Or.inr ?_⟩
    · intro s t h
      exact (my _).trans ((vis y hy s t h).not.trans (my _).symm)
    · intro s hs t ht
      exact (my _).2 (fun h => (my _).1 hs (ht h))
  obtain ⟨best, hbest, lb, mb⟩ :
      ∃ best, (best = qx ∨ best = qy) ∧ legal best ∧ M best = m := by
    by_cases h : M qx ≤ M qy
    · exact ⟨qx, Or.inl rfl, lx, (min_eq_left h).symm⟩
    · exact ⟨qy, Or.inr rfl, ly, (min_eq_right (le_of_not_ge h)).symm⟩
  refine ⟨best, hbest, lb, ?_⟩
  have hfb : H best = F := by
    ext s
    rw [mf]
    change s ∈ best.filter bad ↔ bad s
    rw [Finset.mem_filter]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    rcases hbest with rfl | rfl
    · exact (mx _).2 h.1
    · exact (my _).2 h.2
  have splitMass (q : Query) : (H q).sum w + G q = M q := by
    convert q.sum_filter_add_sum_filter_not bad w using 1
    rw [Finset.sum_filter (fun s => ¬ bad s)]
    apply congrArg ((H q).sum w + ·)
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : bad s <;> simp [mass, h]
  have posG (q : Query) (lq : legal q) : 0 < G q := by
    obtain ⟨⟨s, hs⟩, _, up | dn⟩ := lq
    · have ht := up s hs Finset.univ (Finset.subset_univ _)
      have hk := Finset.single_le_sum (f := mass true) (fun _ _ => Nat.zero_le _) ht
      have hu : mass true Finset.univ = w Finset.univ := if_neg (fun h => h.2.2 (Finset.mem_univ _))
      exact lt_of_lt_of_le wu (hu ▸ hk)
    · have ht := dn s hs ∅ (Finset.empty_subset _)
      have hk := Finset.single_le_sum (f := mass true) (fun _ _ => Nat.zero_le _) ht
      have he : mass true ∅ = w ∅ := if_neg (fun h => Finset.notMem_empty _ h.2.1)
      exact lt_of_lt_of_le we (he ▸ hk)
  have posM q (lq : legal q) : 0 < M q := by
    rw [← splitMass q]
    exact (posG q lq).trans_le (Nat.le_add_left _ _)
  have bestSplit : b + G best = m := by simpa only [hfb, mb] using splitMass best
  have cross (q : Query) (lq : legal q) : (H q).sum w * m ≤ b * M q := by
    rcases lq.2.2 with up | dn
    · apply (Nat.mul_le_mul_left _ (min_le_left _ _)).trans
      apply PEqualNP.Outside.L_lib_1934.crossBound w hw (H q) qx F q
      · intro s hs t ht
        obtain ⟨_, h⟩ := Finset.mem_filter.mp hs
        exact (mf _).2 ⟨Finset.mem_inter.mpr ⟨h.1, (mx _).1 ht⟩,
          fun hy' => h.2 (Finset.mem_inter.mp hy').1⟩
      · intro s hs t _
        exact up s (Finset.mem_filter.mp hs).1 _ Finset.subset_union_left
    · apply (Nat.mul_le_mul_left _ (min_le_right _ _)).trans
      rw [Nat.mul_comm b]
      apply PEqualNP.Outside.L_lib_1934.crossBound w hw (H q) qy q F
      · intro s hs t _
        exact dn s (Finset.mem_filter.mp hs).1 _ Finset.inter_subset_left
      · intro s hs t ht
        obtain ⟨_, h⟩ := Finset.mem_filter.mp hs
        exact (mf _).2 ⟨Finset.mem_union_left _ h.1,
          fun hy' => (Finset.mem_union.mp hy').elim h.2 ((my _).1 ht)⟩
  have pm : (0 : ℚ) < m := by exact_mod_cast mb ▸ posM best lb
  have cEq : 1-α = (G best : ℚ) / m := by
    change 1 - (b : ℚ) / m = _
    have hs : (b : ℚ) + G best = m := by exact_mod_cast bestSplit
    field_simp
    linarith
  have c0 : 0 ≤ 1-α := by rw [cEq]; positivity
  have c1 : 1-α ≤ 1 := by
    change 1 - (b : ℚ) / m ≤ 1
    have : (0 : ℚ) ≤ (b : ℚ) / m := by positivity
    linarith
  have scale (q : Query) (lq : legal q) : (1-α) * M q ≤ (G q : ℚ) := by
    have hh : (((H q).sum w : Nat) : ℚ) * m ≤ (b : ℚ) * M q := by exact_mod_cast cross q lq
    have hs : (((H q).sum w : Nat) : ℚ) + G q = M q := by exact_mod_cast splitMass q
    change (1 - (b : ℚ) / m) * M q ≤ _
    rw [sub_mul, one_mul, div_mul_eq_mul_div, sub_le_iff_le_add, ← sub_le_iff_le_add']
    apply (le_div_iff₀ pm).2
    nlinarith
  let fiber := fun (q : Query) (a : Mask) => q.filter (fun S => S ∩ V = a)
  have pf (q : Query) (a : Mask) :
      P false q a = (M (fiber q a) : ℚ) / M q := by simp [P, mass, M, fiber]
  have pt (q : Query) (a : Mask) :
      P true q a = (G (fiber q a) : ℚ) / G q := rfl
  have norm (cut : Bool) (q : Query) (lq : legal q) : ∑ a, P cut q a = 1 := by
    have hp : 0 < q.sum (mass cut) := by
      cases cut
      · simpa [mass, M] using posM q lq
      · exact posG q lq
    simp only [P, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum]
    have hsum : (∑ a : Mask, (fiber q a).sum (mass cut)) = q.sum (mass cut) :=
      Finset.sum_fiberwise_of_maps_to (g := fun s : Mask => s ∩ V)
        (fun _ _ => Finset.mem_univ _) (mass cut)
    rw [hsum]
    exact mul_inv_cancel₀ (by exact_mod_cast hp.ne')
  have fibreGood (q : Query) (a : Mask) (hn : P true q a ≠ 0) :
      G (fiber q a) = M (fiber q a) := by
    have equiv (s : Mask) (hs : s ∈ fiber q a) : bad s ↔ bad a := by
      have ha := (Finset.mem_filter.mp hs).2
      change s ∩ V = a at ha
      rw [← ha]
      exact and_congr (Finset.mem_inter.trans (and_iff_left hx)).symm
        (Finset.mem_inter.trans (and_iff_left hy)).symm.not
    by_cases h : bad a
    · have hz : G (fiber q a) = 0 := by
        apply Finset.sum_eq_zero
        intro s hs
        simp [mass, (equiv s hs).2 h]
      exact (hn (by rw [pt, hz]; simp)).elim
    · apply Finset.sum_congr rfl
      intro s hs
      exact if_neg (fun hh => h ((equiv s hs).1 hh.2))
  have p0 cut q a : 0 ≤ P cut q a := by dsimp only [P]; positivity
  have lower q (lq : legal q) a : (1-α) * P true q a ≤ P false q a := by
    by_cases hn : P true q a = 0
    · simpa [hn] using p0 false q a
    rw [pf, pt, fibreGood q a hn, ← mul_div_assoc]
    have hg : (0 : ℚ) < G q := by exact_mod_cast posG q lq
    have hm : (0 : ℚ) < M q := by exact_mod_cast posM q lq
    apply (div_le_div_iff₀ hg hm).2
    nlinarith [mul_le_mul_of_nonneg_left (scale q lq) (Nat.cast_nonneg (α := ℚ) (M (fiber q a)))]
  intro n
  letI : DecidableEq (Fin n) := fun _ _ => Classical.propDecidable _
  constructor
  · have tight (a : Mask) (hn : P true best a ≠ 0) : P false best a = (1-α) * P true best a := by
      rw [pf, pt, fibreGood best _ hn, cEq, mb]
      have hg : (G best : ℚ) ≠ 0 := by exact_mod_cast (posG best lb).ne'
      field_simp
    exact (PEqualNP.Outside.L_lib_1934.traceDist _ _ legal _ c0 c1 (p0 false) (p0 true)
      (norm false) (norm true) lower n (fun _ _ => best) (fun _ _ => lb)
      (fun _ _ _ _ => rfl)).2 (fun i t => tight (t i))
  · intro f hl hc
    exact (PEqualNP.Outside.L_lib_1934.traceDist _ _ legal _ c0 c1 (p0 false) (p0 true)
      (norm false) (norm true) lower n f hl hc).1
