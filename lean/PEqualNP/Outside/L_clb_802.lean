import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds
open PEqualNP.UniformTemplate

namespace PEqualNP.Outside.L_clb_802

private lemma pairIdx_comm (u v : ℕ) : pairIdx u v = pairIdx v u := by
  unfold pairIdx; rw [min_comm, max_comm]

private lemma pairIdx_lt {i j N : ℕ} (hij : i < j) (hjN : j < N) :
    pairIdx i j < N * (N - 1) / 2 := by
  unfold pairIdx
  rw [min_eq_left (le_of_lt hij), max_eq_right (le_of_lt hij)]
  have h1 : j * (j - 1) / 2 + j = (j + 1) * j / 2 := by
    have h2 : j * (j - 1) + 2 * j = (j + 1) * j := by
      cases j with
      | zero => omega
      | succ k => simp [Nat.mul_add, Nat.add_mul]; ring
    have h3 : (j * (j - 1) + 2 * j) / 2 = j * (j - 1) / 2 + j := by
      rw [Nat.add_mul_div_left _ _ (by norm_num)]
    rw [← h3, h2]
  have h2 : (j + 1) * j / 2 ≤ N * (N - 1) / 2 := by
    apply Nat.div_le_div_right
    exact Nat.mul_le_mul (by omega) (by omega)
  have h3 : j * (j - 1) / 2 + i < (j + 1) * j / 2 := by rw [← h1]; omega
  exact lt_of_lt_of_le h3 h2

private lemma pairIdx_lt_ne {i j N : ℕ} (hne : i ≠ j) (hiN : i < N) (hjN : j < N) :
    pairIdx i j < N * (N - 1) / 2 := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact pairIdx_lt h hjN
  · rw [pairIdx_comm]; exact pairIdx_lt h hiN

private lemma pairIdx_eq_of_lt {i j : ℕ} (hij : i < j) :
    pairIdx i j = j * (j - 1) / 2 + i := by
  unfold pairIdx
  rw [min_eq_left (le_of_lt hij), max_eq_right (le_of_lt hij)]

private lemma pairIdx_inj {i1 j1 i2 j2 : ℕ} (h1 : i1 < j1) (h2 : i2 < j2)
    (heq : pairIdx i1 j1 = pairIdx i2 j2) : i1 = i2 ∧ j1 = j2 := by
  have hlt : ∀ a b c d : ℕ, a < b → c < d → b < d → pairIdx a b < pairIdx c d := by
    intro a b c d hab hcd hbd
    have h := pairIdx_lt hab hbd
    rw [pairIdx_eq_of_lt hcd]
    omega
  by_cases hj : j1 = j2
  · subst hj
    rw [pairIdx_eq_of_lt h1, pairIdx_eq_of_lt h2] at heq
    exact ⟨by omega, rfl⟩
  · rcases lt_or_gt_of_ne hj with hlt12 | hgt12
    · exact absurd heq (ne_of_lt (hlt i1 j1 i2 j2 h1 h2 hlt12))
    · exact absurd heq.symm (ne_of_lt (hlt i2 j2 i1 j1 h2 h1 hgt12))

private lemma pairIdx_surj {N e : ℕ} (he : e < N * (N - 1) / 2) :
    ∃ u v : Fin N, u.val < v.val ∧ pairIdx u.val v.val = e := by
  let S := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1.val < p.2.val)
  have hsub : S.image (fun p => pairIdx p.1.val p.2.val) ⊆ Finset.range (N * (N - 1) / 2) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
    exact Finset.mem_range.mpr (pairIdx_lt (Finset.mem_filter.mp hp).2 p.2.isLt)
  have hinj : Set.InjOn (fun p : Fin N × Fin N => pairIdx p.1.val p.2.val) (S : Set _) := by
    intro p1 hp1 p2 hp2 heq
    rcases pairIdx_inj (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2 heq with ⟨ha, hb⟩
    exact Prod.ext (Fin.ext ha) (Fin.ext hb)
  have hcardS : S.card = N * (N - 1) / 2 := by
    have hbij : S.card = (Finset.univ.powersetCard 2 : Finset (Finset (Fin N))).card := by
      refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
      · intro p hp
        have hlt : p.1.val < p.2.val := (Finset.mem_filter.mp hp).2
        have hne : p.1 ≠ p.2 := fun h => by rw [h] at hlt; omega
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hne⟩
      · intro p1 hp1 p2 hp2 heq
        have h1 : p1.1.val < p1.2.val := (Finset.mem_filter.mp hp1).2
        have h2 : p2.1.val < p2.2.val := (Finset.mem_filter.mp hp2).2
        have h1a : p1.1 ∈ ({p2.1, p2.2} : Finset (Fin N)) := by rw [← heq]; simp
        have h1b : p1.2 ∈ ({p2.1, p2.2} : Finset (Fin N)) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1a h1b
        rcases h1a with ha | ha <;> rcases h1b with hb | hb
        · rw [ha, hb] at h1; omega
        · exact Prod.ext ha hb
        · rw [ha, hb] at h1; omega
        · rw [ha, hb] at h1; omega
      · intro s hs
        rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2 with ⟨a, b, hab, rfl⟩
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right]
  have heq_img : S.image (fun p => pairIdx p.1.val p.2.val) = Finset.range (N * (N - 1) / 2) := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, hcardS]
  have hmem : e ∈ S.image (fun p => pairIdx p.1.val p.2.val) := by
    rw [heq_img]; exact Finset.mem_range.mpr he
  rcases Finset.mem_image.mp hmem with ⟨⟨u, v⟩, hp, hpe⟩
  exact ⟨u, v, (Finset.mem_filter.mp hp).2, hpe⟩

private noncomputable def pairDecode {N e : ℕ} (he : e < N * (N - 1) / 2) : Fin N × Fin N :=
  (Classical.choose (pairIdx_surj he), Classical.choose (Classical.choose_spec (pairIdx_surj he)))

private lemma pairDecode_spec {N e : ℕ} (he : e < N * (N - 1) / 2) :
    (pairDecode he).1.val < (pairDecode he).2.val ∧
    pairIdx (pairDecode he).1.val (pairDecode he).2.val = e :=
  Classical.choose_spec (Classical.choose_spec (pairIdx_surj he))

private lemma pairDecode_eq {N : ℕ} {u v : Fin N} (huv : u.val < v.val)
    (he : pairIdx u.val v.val < N * (N - 1) / 2) :
    pairDecode he = (u, v) := by
  have hspec := pairDecode_spec he
  rcases pairIdx_inj hspec.1 huv hspec.2 with ⟨h1, h2⟩
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

private noncomputable def actVec {N : ℕ} (π : Equiv.Perm (Fin N))
    (y : Fin (N * (N - 1) / 2) → Bool) : Fin (N * (N - 1) / 2) → Bool := fun e =>
  let pr := pairDecode e.isLt
  let u := π.symm pr.1
  let v := π.symm pr.2
  y ⟨pairIdx u.val v.val, pairIdx_lt_ne (fun h => by
    have hspec := pairDecode_spec e.isLt
    have hlt := hspec.1
    have heq : u = v := Fin.ext h
    have h1 : pr.1 = pr.2 := π.symm.injective heq
    have h2 : pr.1.val = pr.2.val := congrArg Fin.val h1
    dsimp only [pr] at h2
    omega) u.isLt v.isLt⟩

private lemma actVec_pair {N : ℕ} (π : Equiv.Perm (Fin N)) (y : Fin (N * (N - 1) / 2) → Bool)
    {u v : Fin N} (hne : u ≠ v) :
    actVec π y ⟨pairIdx (π u).val (π v).val, pairIdx_lt_ne (fun h => hne (π.injective (Fin.ext h)))
      (π u).isLt (π v).isLt⟩ =
    y ⟨pairIdx u.val v.val, pairIdx_lt_ne (Fin.val_ne_of_ne hne) u.isLt v.isLt⟩ := by
  have hlt := pairIdx_lt_ne (fun h => hne (π.injective (Fin.ext h))) (π u).isLt (π v).isLt
  unfold actVec
  dsimp only
  congr 1
  apply Fin.ext
  dsimp only
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (fun h => hne (π.injective h))) with hlt' | hgt'
  · rw [pairDecode_eq hlt' hlt]
    simp only [Equiv.symm_apply_apply]
  · have hcomm : pairIdx (π u).val (π v).val = pairIdx (π v).val (π u).val := pairIdx_comm _ _
    have hdec : pairDecode hlt = (π v, π u) := by
      have hspec := pairDecode_spec hlt
      rcases pairIdx_inj hspec.1 hgt' (hspec.2.trans hcomm) with ⟨h1, h2⟩
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    rw [hdec]
    simp only [Equiv.symm_apply_apply]
    exact pairIdx_comm v.val u.val

private lemma actVec_one {N : ℕ} (y : Fin (N * (N - 1) / 2) → Bool) :
    actVec (1 : Equiv.Perm (Fin N)) y = y := by
  funext e
  rcases pairIdx_surj e.isLt with ⟨u, v, huv, he⟩
  have heq : e = ⟨pairIdx u.val v.val, pairIdx_lt huv v.isLt⟩ := Fin.ext he.symm
  rw [heq]
  have hne : u ≠ v := fun h => by rw [h] at huv; omega
  simpa using actVec_pair (1 : Equiv.Perm (Fin N)) y hne

private lemma actVec_mul {N : ℕ} (π₁ π₂ : Equiv.Perm (Fin N)) (y : Fin (N * (N - 1) / 2) → Bool) :
    actVec (π₁ * π₂) y = actVec π₁ (actVec π₂ y) := by
  funext e
  rcases pairIdx_surj e.isLt with ⟨a, b, hab, he⟩
  have hne : a ≠ b := fun h => by rw [h] at hab; omega
  let u := (π₁ * π₂).symm a
  let v := (π₁ * π₂).symm b
  have huv : u ≠ v := fun h => hne ((π₁ * π₂).symm.injective h)
  have h1 : (π₁ * π₂) u = a := Equiv.apply_symm_apply _ _
  have h2 : (π₁ * π₂) v = b := Equiv.apply_symm_apply _ _
  have heq : e = ⟨pairIdx ((π₁ * π₂) u).val ((π₁ * π₂) v).val,
      pairIdx_lt_ne (fun h => huv ((π₁ * π₂).injective (Fin.ext h)))
        ((π₁ * π₂) u).isLt ((π₁ * π₂) v).isLt⟩ :=
    Fin.ext (by show e.val = pairIdx ((π₁ * π₂) u).val ((π₁ * π₂) v).val; rw [h1, h2]; exact he.symm)
  rw [heq, actVec_pair (π₁ * π₂) y huv]
  have hπ2 : π₂ u ≠ π₂ v := fun h => huv (π₂.injective h)
  have hstep1 := actVec_pair π₁ (actVec π₂ y) hπ2
  have hstep2 := actVec_pair π₂ y huv
  simpa [Equiv.Perm.mul_apply] using (hstep1.trans hstep2).symm

private noncomputable def actFun {N : ℕ} (π : Equiv.Perm (Fin N))
    (f : (Fin (N * (N - 1) / 2) → Bool) → Bool) : (Fin (N * (N - 1) / 2) → Bool) → Bool :=
  fun y => f (actVec π⁻¹ y)

private lemma actFun_one {N : ℕ} (f : (Fin (N * (N - 1) / 2) → Bool) → Bool) :
    actFun (1 : Equiv.Perm (Fin N)) f = f := by
  funext y; simp [actFun, actVec_one]

private lemma actFun_mul {N : ℕ} (π₁ π₂ : Equiv.Perm (Fin N))
    (f : (Fin (N * (N - 1) / 2) → Bool) → Bool) :
    actFun (π₁ * π₂) f = actFun π₁ (actFun π₂ f) := by
  funext y; simp [actFun, mul_inv_rev, actVec_mul]

private def prodSwaps {N : ℕ} (L : List (Fin N × Fin N)) : Equiv.Perm (Fin N) :=
  L.foldr (fun p acc => Equiv.swap p.1 p.2 * acc) 1

private lemma prodSwaps_apply_not_mem {N : ℕ} (L : List (Fin N × Fin N)) (x : Fin N)
    (hnot : ∀ p ∈ L, x ≠ p.1 ∧ x ≠ p.2) : prodSwaps L x = x := by
  induction L with
  | nil => rfl
  | cons p ps ih =>
      simp only [prodSwaps, List.foldr_cons, Equiv.Perm.mul_apply]
      have hps : prodSwaps ps x = x := ih (fun q hq => hnot q (List.mem_cons_of_mem _ hq))
      change (Equiv.swap p.1 p.2) (prodSwaps ps x) = x
      rw [hps]
      have hp := hnot p (List.mem_cons_self ..)
      exact Equiv.swap_apply_of_ne_of_ne hp.1 hp.2

private def pairDisjoint {N : ℕ} (p q : Fin N × Fin N) : Prop :=
  p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

private lemma swap_comm_disjoint {N : ℕ} {p q : Fin N × Fin N} (hd : pairDisjoint p q) :
    Equiv.swap p.1 p.2 * Equiv.swap q.1 q.2 = Equiv.swap q.1 q.2 * Equiv.swap p.1 p.2 := by
  refine Equiv.ext fun x => ?_
  simp only [Equiv.Perm.mul_apply]
  by_cases h1 : x = p.1
  · subst h1
    rw [Equiv.swap_apply_of_ne_of_ne hd.1 hd.2.1, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hd.2.2.1 hd.2.2.2]
  · by_cases h2 : x = p.2
    · subst h2
      rw [Equiv.swap_apply_of_ne_of_ne hd.2.2.1 hd.2.2.2, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne hd.1 hd.2.1]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      by_cases h3 : x = q.1
      · subst h3
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hd.2.1.symm hd.2.2.2.symm]
      · by_cases h4 : x = q.2
        · subst h4
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hd.1.symm hd.2.2.1.symm]
        · rw [Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_of_ne_of_ne h1 h2]

private def subProd {N r : ℕ} (P : Fin r → Fin N × Fin N) (I : Finset (Fin r)) : Equiv.Perm (Fin N) :=
  (List.finRange r).foldr (fun i acc => if i ∈ I then Equiv.swap (P i).1 (P i).2 * acc else acc) 1

private lemma subProd_comm_swap {N r : ℕ} (P : Fin r → Fin N × Fin N) (I : Finset (Fin r))
    (a b : Fin N) (hdisj : ∀ i : Fin r, pairDisjoint (a, b) (P i)) :
    Equiv.swap a b * subProd P I = subProd P I * Equiv.swap a b := by
  unfold subProd
  have hgen : ∀ (L : List (Fin r)),
      Equiv.swap a b * L.foldr (fun i acc => if i ∈ I then Equiv.swap (P i).1 (P i).2 * acc else acc) 1 =
      L.foldr (fun i acc => if i ∈ I then Equiv.swap (P i).1 (P i).2 * acc else acc) 1 * Equiv.swap a b := by
    intro L
    induction L with
    | nil => simp
    | cons i is ih =>
        simp only [List.foldr_cons]
        split_ifs
        · rw [← mul_assoc, swap_comm_disjoint (hdisj i), mul_assoc, ih, mul_assoc]
        · exact ih
  exact hgen _

private lemma subProd_mul_symmDiff {N r : ℕ} (P : Fin r → Fin N × Fin N)
    (hdisj : ∀ i j : Fin r, i ≠ j → pairDisjoint (P i) (P j))
    (I J : Finset (Fin r)) :
    subProd P I * subProd P J = subProd P (symmDiff I J) := by
  unfold subProd
  have hgen : ∀ (L : List (Fin r)), L.Nodup →
      L.foldr (fun i acc => if i ∈ I then Equiv.swap (P i).1 (P i).2 * acc else acc) 1 *
      L.foldr (fun i acc => if i ∈ J then Equiv.swap (P i).1 (P i).2 * acc else acc) 1 =
      L.foldr (fun i acc => if i ∈ symmDiff I J then Equiv.swap (P i).1 (P i).2 * acc else acc) 1 := by
    intro L hnd
    induction L with
    | nil => simp
    | cons i is ih =>
        rcases List.nodup_cons.mp hnd with ⟨hinot, hnd_is⟩
        have hcomm_is : ∀ (K : Finset (Fin r)),
            Equiv.swap (P i).1 (P i).2 *
              is.foldr (fun j acc => if j ∈ K then Equiv.swap (P j).1 (P j).2 * acc else acc) 1 =
            is.foldr (fun j acc => if j ∈ K then Equiv.swap (P j).1 (P j).2 * acc else acc) 1 *
              Equiv.swap (P i).1 (P i).2 := by
          intro K
          clear ih hnd hnd_is
          induction is with
          | nil => simp
          | cons j js ihj =>
              simp only [List.foldr_cons]
              have hne : i ≠ j := fun h => hinot (by rw [h]; exact List.mem_cons_self ..)
              have hinot' : i ∉ js := fun h => hinot (List.mem_cons_of_mem _ h)
              split_ifs
              · rw [← mul_assoc, swap_comm_disjoint (hdisj i j hne), mul_assoc, ihj hinot', mul_assoc]
              · exact ihj hinot'
        simp only [List.foldr_cons]
        have hih := ih hnd_is
        by_cases hI : i ∈ I <;> by_cases hJ : i ∈ J
        · have hnot : i ∉ symmDiff I J := by simp [Finset.mem_symmDiff, hI, hJ]
          simp only [if_pos hI, if_pos hJ, if_neg hnot]
          rw [mul_assoc, ← mul_assoc _ (Equiv.swap (P i).1 (P i).2), ← hcomm_is I,
              ← mul_assoc, ← mul_assoc (Equiv.swap (P i).1 (P i).2), Equiv.swap_mul_self, one_mul, hih]
        · have hmem : i ∈ symmDiff I J := by simp [Finset.mem_symmDiff, hI, hJ]
          simp only [if_pos hI, if_neg hJ, if_pos hmem, mul_assoc, hih]
        · have hmem : i ∈ symmDiff I J := by simp [Finset.mem_symmDiff, hI, hJ]
          simp only [if_neg hI, if_pos hJ, if_pos hmem]
          rw [← mul_assoc, ← hcomm_is I, mul_assoc, hih]
        · have hnot : i ∉ symmDiff I J := by simp [Finset.mem_symmDiff, hI, hJ]
          simp only [if_neg hI, if_neg hJ, if_neg hnot, hih]
  exact hgen (List.finRange r) (List.nodup_finRange r)

private lemma subProd_inv {N r : ℕ} (P : Fin r → Fin N × Fin N)
    (hdisj : ∀ i j : Fin r, i ≠ j → pairDisjoint (P i) (P j)) (I : Finset (Fin r)) :
    (subProd P I)⁻¹ = subProd P I := by
  rw [inv_eq_iff_mul_eq_one, subProd_mul_symmDiff P hdisj, symmDiff_self]
  unfold subProd
  have : ∀ L : List (Fin r), L.foldr (fun i acc => if i ∈ (∅ : Finset (Fin r)) then Equiv.swap (P i).1 (P i).2 * acc else acc) 1 = 1 := by
    intro L; induction L with | nil => rfl | cons _ _ ih => simp [ih]
  exact this _

private lemma swap_commutator_eq {N : ℕ} {u v w : Fin N} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    Equiv.swap u v * Equiv.swap v w * Equiv.swap u v * Equiv.swap v w =
    Equiv.swap v w * Equiv.swap u v := by
  ext x
  simp only [Equiv.Perm.mul_apply]
  by_cases hx1 : x = u
  · subst hx1
    simp [Equiv.swap_apply_of_ne_of_ne huv huw, Equiv.swap_apply_of_ne_of_ne huw.symm hvw.symm,
      Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne huv.symm hvw]
  · by_cases hx2 : x = v
    · subst hx2
      simp [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne huw.symm hvw.symm, Equiv.swap_apply_of_ne_of_ne huv huw]
    · by_cases hx3 : x = w
      · subst hx3
        simp [Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne huw.symm hvw.symm, Equiv.swap_apply_of_ne_of_ne huv huw]
      · simp [Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne hx2 hx3]

private lemma support_three_cycles {N s : ℕ} (hs : 1 ≤ s)
    (H : Subgroup (Equiv.Perm (Fin N)))
    (hidx : ∀ (T : Finset (Equiv.Perm (Fin N))),
      (∀ g ∈ T, ∀ h ∈ T, g ≠ h → g⁻¹ * h ∉ H) → T.card ≤ s) :
    ∃ S : Finset (Fin N), S.card ≤ 2 * Nat.log 2 s ∧
      ∀ a b c : Fin N, a ∉ S → b ∉ S → c ∉ S → a ≠ b → b ≠ c → a ≠ c →
        Equiv.swap a b * Equiv.swap b c ∈ H := by
  classical

  let Good (r : ℕ) : Prop :=
    ∃ P : Fin r → Fin N × Fin N,
      (∀ i, (P i).1 ≠ (P i).2) ∧
      (∀ i j, i ≠ j → pairDisjoint (P i) (P j)) ∧
      (∀ I : Finset (Fin r), I.Nonempty → subProd P I ∉ H)
  have hGood0 : Good 0 := ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
    fun I hI => by rcases hI with ⟨i, _⟩; exact Fin.elim0 i⟩
  have hGood_le : ∀ r, Good r → 2 ^ r ≤ s := by
    intro r ⟨P, hne, hdisj, hnotH⟩
    let T := (Finset.univ : Finset (Finset (Fin r))).image (subProd P)
    have hinj : Set.InjOn (subProd P) (Finset.univ : Finset (Finset (Fin r))) := by
      intro I _ J _ heq
      by_contra hIJ
      have hne_sd : (symmDiff I J).Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
        intro hemp; exact hIJ (symmDiff_eq_bot.mp hemp))
      have h1 : subProd P (symmDiff I J) = 1 := by
        rw [← subProd_mul_symmDiff P hdisj, ← heq]
        nth_rw 1 [← subProd_inv P hdisj I]
        exact inv_mul_cancel _
      apply hnotH (symmDiff I J) hne_sd
      rw [h1]; exact H.one_mem
    have hsep : ∀ g ∈ T, ∀ h ∈ T, g ≠ h → g⁻¹ * h ∉ H := by
      intro g hg h hh hgh
      rcases Finset.mem_image.mp hg with ⟨I, _, rfl⟩
      rcases Finset.mem_image.mp hh with ⟨J, _, rfl⟩
      have hIJ : I ≠ J := fun heq => hgh (by rw [heq])
      have hne_sd : (symmDiff I J).Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
        intro hemp; exact hIJ (symmDiff_eq_bot.mp hemp))
      rw [subProd_inv P hdisj, subProd_mul_symmDiff P hdisj]
      exact hnotH _ hne_sd
    have hcardT : T.card = 2 ^ r := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    have := hidx T hsep; omega
  have hGood_bdd : ∀ r, Good r → r ≤ Nat.log 2 s := by
    intro r hr
    have hpow := hGood_le r hr
    exact Nat.le_log_of_pow_le (by norm_num) hpow

  let Rs := (Finset.range (Nat.log 2 s + 1)).filter (fun r => Good r)
  have hRs_ne : Rs.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hGood0⟩⟩
  let r := Rs.max' hRs_ne
  have hr_mem : r ∈ Rs := Finset.max'_mem Rs hRs_ne
  have hr_good : Good r := (Finset.mem_filter.mp hr_mem).2
  have hr_le : r ≤ Nat.log 2 s := hGood_bdd r hr_good
  have hr_max : ¬ Good (r + 1) := by
    intro hgood1
    have hle1 : r + 1 ≤ Nat.log 2 s := hGood_bdd (r + 1) hgood1
    have hmem1 : r + 1 ∈ Rs := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgood1⟩
    have := Finset.le_max' Rs (r + 1) hmem1; omega
  rcases hr_good with ⟨P, hPne, hPdisj, hPnotH⟩
  let S : Finset (Fin N) := (Finset.univ : Finset (Fin r)).biUnion (fun i => {(P i).1, (P i).2})
  have hS_card : S.card ≤ 2 * Nat.log 2 s := by
    calc S.card ≤ ∑ i : Fin r, ({(P i).1, (P i).2} : Finset (Fin N)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin r, 2 := Finset.sum_le_sum (fun _ _ => Finset.card_le_two)
      _ = r * 2 := by simp
      _ ≤ 2 * Nat.log 2 s := by omega

  have hpair_in_H : ∀ u v : Fin N, u ∉ S → v ∉ S → u ≠ v →
      ∃ I : Finset (Fin r), Equiv.swap u v * subProd P I ∈ H := by
    intro u v hu hv huv
    have hdisj_uv : ∀ i : Fin r, pairDisjoint (u, v) (P i) := by
      intro i
      have hu1 : u ≠ (P i).1 := fun h => hu (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp [h]⟩)
      have hu2 : u ≠ (P i).2 := fun h => hu (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp [h]⟩)
      have hv1 : v ≠ (P i).1 := fun h => hv (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp [h]⟩)
      have hv2 : v ≠ (P i).2 := fun h => hv (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp [h]⟩)
      exact ⟨hu1, hu2, hv1, hv2⟩
    let P' : Fin (r + 1) → Fin N × Fin N := Fin.cases (u, v) P
    have hP'ne : ∀ i : Fin (r + 1), (P' i).1 ≠ (P' i).2 := by
      intro i; refine Fin.cases ?_ ?_ i
      · exact huv
      · intro j; exact hPne j
    have hP'disj : ∀ i j : Fin (r + 1), i ≠ j → pairDisjoint (P' i) (P' j) := by
      intro i
      refine Fin.cases ?_ ?_ i
      · intro j
        refine Fin.cases (fun h => absurd rfl h) (fun j' _ => hdisj_uv j') j
      · intro i' j
        refine Fin.cases ?_ ?_ j
        · intro _
          have hd := hdisj_uv i'
          exact ⟨hd.1.symm, hd.2.2.1.symm, hd.2.1.symm, hd.2.2.2.symm⟩
        · intro j' h
          exact hPdisj i' j' (fun h' => h (by rw [h']))
    have hex : ∃ J : Finset (Fin (r + 1)), J.Nonempty ∧ subProd P' J ∈ H := by
      by_contra hno
      push_neg at hno
      exact hr_max ⟨P', hP'ne, hP'disj, hno⟩
    rcases hex with ⟨J, hJne, hJH⟩
    let I : Finset (Fin r) := Finset.univ.filter (fun i => i.succ ∈ J)
    have hsub_eq : subProd P' J = (if (0 : Fin (r + 1)) ∈ J then Equiv.swap u v else 1) * subProd P I := by
      unfold subProd
      rw [List.finRange_succ, List.foldr_cons]
      have hmap : ∀ (L : List (Fin r)),
          (L.map Fin.succ).foldr (fun i acc => if i ∈ J then Equiv.swap (P' i).1 (P' i).2 * acc else acc) 1 =
          L.foldr (fun i acc => if i ∈ I then Equiv.swap (P i).1 (P i).2 * acc else acc) 1 := by
        intro L; induction L with
        | nil => rfl
        | cons i is ih =>
            simp only [List.map_cons, List.foldr_cons, ih, P', Fin.cases_succ, I, Finset.mem_filter,
              Finset.mem_univ, true_and]
      rw [hmap]
      by_cases h0 : (0 : Fin (r + 1)) ∈ J
      · simp [h0, P']
      · simp [h0]
    by_cases h0 : (0 : Fin (r + 1)) ∈ J
    · rw [hsub_eq, if_pos h0] at hJH
      exact ⟨I, hJH⟩
    · rw [hsub_eq, if_neg h0, one_mul] at hJH
      have hIne : I.Nonempty := by
        rcases hJne with ⟨j, hj⟩
        refine Fin.cases (fun h => absurd h h0) (fun j' h => ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩) j hj
      exact absurd hJH (hPnotH I hIne)
  refine ⟨S, hS_card, ?_⟩
  intro a b c ha hb hc hab hbc hac
  rcases hpair_in_H b c hb hc hbc with ⟨I1, h1⟩
  rcases hpair_in_H a b ha hb hab with ⟨I2, h2⟩
  have hcomm_ab : ∀ I, Equiv.swap a b * subProd P I = subProd P I * Equiv.swap a b := fun I =>
    subProd_comm_swap P I a b (fun i =>
      ⟨fun h => ha (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by dsimp only at h; rw [h]; simp⟩),
       fun h => ha (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by dsimp only at h; rw [h]; simp⟩),
       fun h => hb (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by dsimp only at h; rw [h]; simp⟩),
       fun h => hb (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by dsimp only at h; rw [h]; simp⟩)⟩)
  have hcomm_bc : ∀ I, Equiv.swap b c * subProd P I = subProd P I * Equiv.swap b c := fun I =>
    subProd_comm_swap P I b c (fun i =>
      ⟨fun h => hb (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by dsimp only at h; rw [h]; simp⟩),
       fun h => hb (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by dsimp only at h; rw [h]; simp⟩),
       fun h => hc (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by dsimp only at h; rw [h]; simp⟩),
       fun h => hc (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by dsimp only at h; rw [h]; simp⟩)⟩)
  have hcomm_I : subProd P I1 * subProd P I2 = subProd P I2 * subProd P I1 := by
    rw [subProd_mul_symmDiff P hPdisj, subProd_mul_symmDiff P hPdisj, symmDiff_comm]

  have hmem : (Equiv.swap b c * subProd P I1) * (Equiv.swap a b * subProd P I2) *
      (Equiv.swap b c * subProd P I1) * (Equiv.swap a b * subProd P I2) ∈ H :=
    H.mul_mem (H.mul_mem (H.mul_mem h1 h2) h1) h2
  have hcalc : (Equiv.swap b c * subProd P I1) * (Equiv.swap a b * subProd P I2) *
      (Equiv.swap b c * subProd P I1) * (Equiv.swap a b * subProd P I2) =
      Equiv.swap a b * Equiv.swap b c := by
    have hτ1 : subProd P I1 * subProd P I1 = 1 := by
      nth_rw 1 [← subProd_inv P hPdisj I1]; exact inv_mul_cancel _
    have hτ2 : subProd P I2 * subProd P I2 = 1 := by
      nth_rw 1 [← subProd_inv P hPdisj I2]; exact inv_mul_cancel _
    calc (Equiv.swap b c * subProd P I1) * (Equiv.swap a b * subProd P I2) *
          (Equiv.swap b c * subProd P I1) * (Equiv.swap a b * subProd P I2)
        = Equiv.swap b c * (subProd P I1 * Equiv.swap a b) * (subProd P I2 * Equiv.swap b c) *
          (subProd P I1 * Equiv.swap a b) * subProd P I2 := by group
      _ = Equiv.swap b c * (Equiv.swap a b * subProd P I1) * (Equiv.swap b c * subProd P I2) *
          (Equiv.swap a b * subProd P I1) * subProd P I2 := by
            rw [← hcomm_ab I1, ← hcomm_bc I2]
      _ = Equiv.swap b c * Equiv.swap a b * (subProd P I1 * Equiv.swap b c) *
          (subProd P I2 * Equiv.swap a b) * (subProd P I1 * subProd P I2) := by group
      _ = Equiv.swap b c * Equiv.swap a b * (Equiv.swap b c * subProd P I1) *
          (Equiv.swap a b * subProd P I2) * (subProd P I1 * subProd P I2) := by
            rw [← hcomm_bc I1, ← hcomm_ab I2]
      _ = Equiv.swap b c * Equiv.swap a b * Equiv.swap b c * (subProd P I1 * Equiv.swap a b) *
          subProd P I2 * subProd P I1 * subProd P I2 := by group
      _ = Equiv.swap b c * Equiv.swap a b * Equiv.swap b c * (Equiv.swap a b * subProd P I1) *
          subProd P I2 * subProd P I1 * subProd P I2 := by rw [← hcomm_ab I1]
      _ = (Equiv.swap b c * Equiv.swap a b * Equiv.swap b c * Equiv.swap a b) *
          ((subProd P I1 * subProd P I2) * (subProd P I1 * subProd P I2)) := by group
      _ = (Equiv.swap b c * Equiv.swap a b * Equiv.swap b c * Equiv.swap a b) * 1 := by
            congr 1
            rw [mul_assoc (subProd P I1), ← mul_assoc (subProd P I2), hcomm_I.symm,
                ← mul_assoc (subProd P I1), ← mul_assoc (subProd P I1), hτ1, one_mul, hτ2]
      _ = Equiv.swap c b * Equiv.swap b a * Equiv.swap c b * Equiv.swap b a := by
            rw [mul_one, Equiv.swap_comm b c, Equiv.swap_comm a b]
      _ = Equiv.swap b a * Equiv.swap c b := swap_commutator_eq hbc.symm hab.symm hac.symm
      _ = Equiv.swap a b * Equiv.swap b c := by rw [Equiv.swap_comm b a, Equiv.swap_comm c b]
  rwa [hcalc] at hmem

private lemma even_perm_mem_of_three_cycles {N : ℕ} (S : Finset (Fin N))
    (H : Subgroup (Equiv.Perm (Fin N)))
    (h3 : ∀ a b c : Fin N, a ∉ S → b ∉ S → c ∉ S → a ≠ b → b ≠ c → a ≠ c →
      Equiv.swap a b * Equiv.swap b c ∈ H)
    (π : Equiv.Perm (Fin N)) (hfix : ∀ x ∈ S, π x = x) (heven : Equiv.Perm.sign π = 1) :
    π ∈ H := by

  have hdecomp : ∀ (m : ℕ) (σ : Equiv.Perm (Fin N)),
      (Finset.univ.filter (fun x : Fin N => σ x ≠ x)).card ≤ m →
      (∀ x ∈ S, σ x = x) →
      ∃ L : List (Fin N × Fin N),
        (∀ p ∈ L, p.1 ∉ S ∧ p.2 ∉ S ∧ p.1 ≠ p.2) ∧ σ = prodSwaps L := by
    intro m
    induction m with
    | zero =>
        intro σ hm _
        have hemp : Finset.univ.filter (fun x : Fin N => σ x ≠ x) = ∅ :=
          Finset.card_eq_zero.mp (by omega)
        refine ⟨[], by simp, ?_⟩
        refine Equiv.ext fun x => ?_
        by_contra hne
        have hne' : σ x ≠ x := hne
        have : x ∈ Finset.univ.filter (fun x : Fin N => σ x ≠ x) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩
        rw [hemp] at this; exact Finset.notMem_empty _ this
    | succ m ih =>
        intro σ hm hσS
        by_cases h1 : σ = 1
        · exact ⟨[], by simp, h1⟩
        · have hex : ∃ x : Fin N, σ x ≠ x := by
            by_contra hall; push_neg at hall; exact h1 (Equiv.ext hall)
          rcases hex with ⟨x, hxn⟩
          let y := σ x
          have hxS : x ∉ S := fun h => hxn (hσS x h)
          have hyS : y ∉ S := fun h => by
            have h1' := hσS y h
            have h2' : σ x = y := rfl
            have h3' : x = y := σ.injective (h2'.trans h1'.symm)
            exact hxn (h2'.trans h3'.symm)
          let σ' := Equiv.swap x y * σ
          have hσ'S : ∀ z ∈ S, σ' z = z := by
            intro z hz
            have hz1 : z ≠ x := fun h => hxS (h ▸ hz)
            have hz2 : z ≠ y := fun h => hyS (h ▸ hz)
            simp only [σ', Equiv.Perm.mul_apply, hσS z hz, Equiv.swap_apply_of_ne_of_ne hz1 hz2]
          have hsub : Finset.univ.filter (fun z : Fin N => σ' z ≠ z) ⊆
              (Finset.univ.filter (fun z : Fin N => σ z ≠ z)).erase x := by
            intro z hz
            have hzne : σ' z ≠ z := (Finset.mem_filter.mp hz).2
            have hzx : z ≠ x := by
              intro rfl; apply hzne; simp [σ', y]
            refine Finset.mem_erase.mpr ⟨hzx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            intro hfixz
            apply hzne
            simp only [σ', Equiv.Perm.mul_apply, hfixz]
            have hzy : z ≠ y := fun h => by
              subst h
              have h2' : σ x = y := rfl
              have h3' : x = y := σ.injective (h2'.trans hfixz.symm)
              exact hxn (h2'.trans h3'.symm)
            exact Equiv.swap_apply_of_ne_of_ne hzx hzy
          have hcard' : (Finset.univ.filter (fun z : Fin N => σ' z ≠ z)).card ≤ m := by
            have hle := Finset.card_le_card hsub
            have hx_in : x ∈ Finset.univ.filter (fun z : Fin N => σ z ≠ z) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxn⟩
            rw [Finset.card_erase_of_mem hx_in] at hle
            omega
          rcases ih σ' hcard' hσ'S with ⟨L, hL, hσ'eq⟩
          refine ⟨(x, y) :: L, ?_, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hpL
            · exact ⟨hxS, hyS, hxn.symm⟩
            · exact hL p hpL
          · show σ = Equiv.swap x y * prodSwaps L
            rw [← hσ'eq]
            simp only [σ', ← mul_assoc, Equiv.swap_mul_self, one_mul]
  rcases hdecomp N π ((Finset.card_le_univ _).trans (by simp)) hfix with ⟨L, hL, hπeq⟩

  have hsign : ∀ (L : List (Fin N × Fin N)), (∀ p ∈ L, p.1 ≠ p.2) →
      Equiv.Perm.sign (prodSwaps L) = (-1 : ℤˣ) ^ L.length := by
    intro L hne
    induction L with
    | nil => simp [prodSwaps]
    | cons p ps ih =>
        have hstep : prodSwaps (p :: ps) = Equiv.swap p.1 p.2 * prodSwaps ps := rfl
        rw [hstep, map_mul, Equiv.Perm.sign_swap (hne p (List.mem_cons_self ..)),
            ih (fun q hq => hne q (List.mem_cons_of_mem _ hq)), List.length_cons, pow_succ']
  have heven_len : L.length % 2 = 0 := by
    have h1 := hsign L (fun p hp => (hL p hp).2.2)
    rw [← hπeq, heven] at h1
    by_contra hodd
    have hmod : L.length % 2 = 1 := by omega
    have hpow : (-1 : ℤˣ) ^ L.length = -1 := by
      rw [← Nat.div_add_mod L.length 2, hmod, pow_add, pow_mul]; norm_num
    rw [hpow] at h1; exact absurd h1 (by decide)

  have hpair_prod : ∀ a b c d : Fin N,
      a ∉ S → b ∉ S → c ∉ S → d ∉ S → a ≠ b → c ≠ d →
      Equiv.swap a b * Equiv.swap c d ∈ H := by
    intro a b c d ha hb hc hd hab hcd
    by_cases hac : a = c
    · subst hac
      by_cases hbd : b = d
      · subst hbd; rw [Equiv.swap_mul_self]; exact H.one_mem
      · rw [Equiv.swap_comm a b]; exact h3 b a d hb ha hd hab.symm hcd hbd
    · by_cases had : a = d
      · subst had
        by_cases hbc : b = c
        · subst hbc; rw [Equiv.swap_comm a b, Equiv.swap_mul_self]; exact H.one_mem
        · rw [Equiv.swap_comm a b, Equiv.swap_comm c a]; exact h3 b a c hb ha hc hab.symm hcd.symm hbc
      · by_cases hbc : b = c
        · subst hbc; exact h3 a b d ha hb hd hab hcd had
        · by_cases hbd : b = d
          · subst hbd; rw [Equiv.swap_comm c b]; exact h3 a b c ha hb hc hab hcd.symm hac
          · have hsplit : Equiv.swap a b * Equiv.swap c d =
                (Equiv.swap a b * Equiv.swap b c) * (Equiv.swap b c * Equiv.swap c d) := by
              rw [mul_assoc, ← mul_assoc (Equiv.swap b c), Equiv.swap_mul_self, one_mul]
            rw [hsplit]
            exact H.mul_mem (h3 a b c ha hb hc hab hbc hac) (h3 b c d hb hc hd hbc hcd hbd)

  have hlist_mem : ∀ (k : ℕ) (L : List (Fin N × Fin N)), L.length = 2 * k →
      (∀ p ∈ L, p.1 ∉ S ∧ p.2 ∉ S ∧ p.1 ≠ p.2) → prodSwaps L ∈ H := by
    intro k
    induction k with
    | zero =>
        intro L hlen _
        have : L = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst this; exact H.one_mem
    | succ k ihk =>
        intro L hlen hmem
        match L with
        | [] => simp at hlen
        | [_] => simp at hlen; omega
        | p :: q :: rest =>
            have hp := hmem p (List.mem_cons_self ..)
            have hq := hmem q (List.mem_cons_of_mem _ (List.mem_cons_self ..))
            have hrest : prodSwaps rest ∈ H := ihk rest (by simp at hlen; omega)
              (fun r hr => hmem r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
            have h1 : prodSwaps (p :: q :: rest) = (Equiv.swap p.1 p.2 * Equiv.swap q.1 q.2) * prodSwaps rest := by
              change Equiv.swap p.1 p.2 * (Equiv.swap q.1 q.2 * prodSwaps rest) = _
              group
            rw [h1]
            exact H.mul_mem (hpair_prod p.1 p.2 q.1 q.2 hp.1 hp.2.1 hq.1 hq.2.1 hp.2.2 hq.2.2) hrest
  rw [hπeq]; exact hlist_mem (L.length / 2) L (by omega) hL

private lemma exists_even_perm_map_finset {N : ℕ} (S A A' : Finset (Fin N))
    (hcard : A.card = A'.card) (hinter : A ∩ S = A' ∩ S) (hge2 : 2 ≤ (A \ S).card) :
    ∃ π : Equiv.Perm (Fin N), (∀ x ∈ S, π x = x) ∧ Equiv.Perm.sign π = 1 ∧ A.image π = A' := by
  classical
  let A1 := A \ S
  let A1' := A' \ S
  let B1 := (Finset.univ : Finset (Fin N)) \ (S ∪ A)
  let B1' := (Finset.univ : Finset (Fin N)) \ (S ∪ A')
  have hA1_card : A1.card = A1'.card := by
    have h1 : A1.card + (A ∩ S).card = A.card := Finset.card_sdiff_add_card_inter A S
    have h2 : A1'.card + (A' ∩ S).card = A'.card := Finset.card_sdiff_add_card_inter A' S
    rw [hinter] at h1; omega
  have hB1_card : B1.card = B1'.card := by
    have h1 : (S ∪ A).card + (S ∩ A).card = S.card + A.card := Finset.card_union_add_card_inter S A
    have h2 : (S ∪ A').card + (S ∩ A').card = S.card + A'.card := Finset.card_union_add_card_inter S A'
    have hinter' : S ∩ A = S ∩ A' := by rw [Finset.inter_comm S A, Finset.inter_comm S A', hinter]
    have hun_eq : (S ∪ A).card = (S ∪ A').card := by rw [hinter'] at h1; omega
    simp only [B1, B1', Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  let eA : {x // x ∈ A1} ≃ {x // x ∈ A1'} := Fintype.equivOfCardEq (by simp [hA1_card])
  let eB : {x // x ∈ B1} ≃ {x // x ∈ B1'} := Fintype.equivOfCardEq (by simp [hB1_card])
  let fwd : Fin N → Fin N := fun x =>
    if hxS : x ∈ S then x
    else if hxA : x ∈ A1 then (eA ⟨x, hxA⟩).val
    else (eB ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun h => by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact hxS h1
      · exact hxA (Finset.mem_sdiff.mpr ⟨h2, hxS⟩)⟩⟩).val
  let bwd : Fin N → Fin N := fun x =>
    if hxS : x ∈ S then x
    else if hxA : x ∈ A1' then (eA.symm ⟨x, hxA⟩).val
    else (eB.symm ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun h => by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact hxS h1
      · exact hxA (Finset.mem_sdiff.mpr ⟨h2, hxS⟩)⟩⟩).val
  have hli : Function.LeftInverse bwd fwd := by
    intro x
    by_cases hxS : x ∈ S
    · simp [fwd, bwd, hxS]
    · by_cases hxA : x ∈ A1
      · have hyA : (eA ⟨x, hxA⟩).val ∈ A1' := (eA ⟨x, hxA⟩).property
        have hyS : (eA ⟨x, hxA⟩).val ∉ S := (Finset.mem_sdiff.mp hyA).2
        simp [fwd, bwd, hxS, hxA, hyS, hyA]
      · have hxB : x ∈ B1 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun h => by
          rcases Finset.mem_union.mp h with h1 | h2
          · exact hxS h1
          · exact hxA (Finset.mem_sdiff.mpr ⟨h2, hxS⟩)⟩
        have hyB : (eB ⟨x, hxB⟩).val ∈ B1' := (eB ⟨x, hxB⟩).property
        have hyNot : (eB ⟨x, hxB⟩).val ∉ S ∪ A' := (Finset.mem_sdiff.mp hyB).2
        have hyS : (eB ⟨x, hxB⟩).val ∉ S := fun h => hyNot (Finset.mem_union_left _ h)
        have hyA : (eB ⟨x, hxB⟩).val ∉ A1' := fun h => hyNot (Finset.mem_union_right _ (Finset.mem_sdiff.mp h).1)
        simp [fwd, bwd, hxS, hxA, hyS, hyA]
  have hri : Function.RightInverse bwd fwd := by
    intro x
    by_cases hxS : x ∈ S
    · simp [fwd, bwd, hxS]
    · by_cases hxA : x ∈ A1'
      · have hyA : (eA.symm ⟨x, hxA⟩).val ∈ A1 := (eA.symm ⟨x, hxA⟩).property
        have hyS : (eA.symm ⟨x, hxA⟩).val ∉ S := (Finset.mem_sdiff.mp hyA).2
        simp [fwd, bwd, hxS, hxA, hyS, hyA]
      · have hxB : x ∈ B1' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun h => by
          rcases Finset.mem_union.mp h with h1 | h2
          · exact hxS h1
          · exact hxA (Finset.mem_sdiff.mpr ⟨h2, hxS⟩)⟩
        have hyB : (eB.symm ⟨x, hxB⟩).val ∈ B1 := (eB.symm ⟨x, hxB⟩).property
        have hyNot : (eB.symm ⟨x, hxB⟩).val ∉ S ∪ A := (Finset.mem_sdiff.mp hyB).2
        have hyS : (eB.symm ⟨x, hxB⟩).val ∉ S := fun h => hyNot (Finset.mem_union_left _ h)
        have hyA : (eB.symm ⟨x, hxB⟩).val ∉ A1 := fun h => hyNot (Finset.mem_union_right _ (Finset.mem_sdiff.mp h).1)
        simp [fwd, bwd, hxS, hxA, hyS, hyA]
  let π0 : Equiv.Perm (Fin N) := ⟨fwd, bwd, hli, hri⟩
  have hπ0_fix : ∀ x ∈ S, π0 x = x := fun x hx => by simp [π0, fwd, hx]
  have hπ0_img : A.image π0 = A' := by
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hxA, rfl⟩
      by_cases hxS : x ∈ S
      · rw [hπ0_fix x hxS]
        have : x ∈ A' ∩ S := by rw [← hinter]; exact Finset.mem_inter.mpr ⟨hxA, hxS⟩
        exact (Finset.mem_inter.mp this).1
      · have hxA1 : x ∈ A1 := Finset.mem_sdiff.mpr ⟨hxA, hxS⟩
        have hyA1' : π0 x ∈ A1' := by simp [π0, fwd, hxS, hxA1]
        exact (Finset.mem_sdiff.mp hyA1').1
    · intro hyA'
      refine ⟨π0.symm y, ?_, Equiv.apply_symm_apply _ _⟩
      by_cases hyS : y ∈ S
      · have : π0.symm y = y := by simp [π0, bwd, hyS]
        rw [this]
        have : y ∈ A ∩ S := by rw [hinter]; exact Finset.mem_inter.mpr ⟨hyA', hyS⟩
        exact (Finset.mem_inter.mp this).1
      · have hyA1' : y ∈ A1' := Finset.mem_sdiff.mpr ⟨hyA', hyS⟩
        have hxA1 : π0.symm y ∈ A1 := by simp [π0, bwd, hyS, hyA1']
        exact (Finset.mem_sdiff.mp hxA1).1
  by_cases hsgn : Equiv.Perm.sign π0 = 1
  · exact ⟨π0, hπ0_fix, hsgn, hπ0_img⟩
  · have hneg : Equiv.Perm.sign π0 = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π0) with h | h
      · exact absurd h hsgn
      · exact h
    rcases Finset.one_lt_card.mp (by change 1 < (A \ S).card; omega : 1 < A1.card) with ⟨u, hu, v, hv, huv⟩
    let π := π0 * Equiv.swap u v
    refine ⟨π, ?_, ?_, ?_⟩
    · intro x hx
      have hxu : x ≠ u := fun h => (Finset.mem_sdiff.mp hu).2 (h ▸ hx)
      have hxv : x ≠ v := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ hx)
      simp [π, Equiv.swap_apply_of_ne_of_ne hxu hxv, hπ0_fix x hx]
    · simp [π, map_mul, hneg, Equiv.Perm.sign_swap huv]
    · have hswA : A.image (Equiv.swap u v) = A := by
        ext x; simp only [Finset.mem_image]
        have huA : u ∈ A := (Finset.mem_sdiff.mp hu).1
        have hvA : v ∈ A := (Finset.mem_sdiff.mp hv).1
        constructor
        · rintro ⟨z, hzA, rfl⟩
          by_cases hzu : z = u
          · subst hzu; rwa [Equiv.swap_apply_left]
          · by_cases hzv : z = v
            · subst hzv; rwa [Equiv.swap_apply_right]
            · rwa [Equiv.swap_apply_of_ne_of_ne hzu hzv]
        · intro hxA
          refine ⟨Equiv.swap u v x, ?_, Equiv.swap_apply_self u v x⟩
          by_cases hxu : x = u
          · subst hxu; rwa [Equiv.swap_apply_left]
          · by_cases hxv : x = v
            · subst hxv; rwa [Equiv.swap_apply_right]
            · rwa [Equiv.swap_apply_of_ne_of_ne hxu hxv]
      have hcomp : A.image π = (A.image (Equiv.swap u v)).image π0 := by
        rw [Finset.image_image]; rfl
      rw [hcomp, hswA, hπ0_img]

private lemma wires_len (gs : List Gate) (x : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x).length =
      x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih => rw [List.foldl_cons, ih]; simp; omega

private lemma wires_getD_lt (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) x).getD i false =
      x.getD i false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
      rw [List.foldl_cons, ih _ (by simp; omega)]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hi,
          ← List.getD_eq_getElem _ _ hi]

private lemma wires_gate_val (gs : List Gate) (x : List Bool) (j : ℕ) (hj : j < gs.length)
    (hacyc : ∀ a ∈ gs[j].inputs, a < x.length + j) :
    let w := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) x
    w.getD (x.length + j) false = gs[j].op.eval (gs[j].inputs.map fun k => w.getD k false) := by
  induction gs generalizing x j with
  | nil => simp at hj
  | cons g gs ih =>
      cases j with
      | zero =>
          dsimp only
          rw [Nat.add_zero, List.foldl_cons, wires_getD_lt gs _ x.length (by simp)]
          rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]
          simp only [Nat.sub_self, List.getElem_singleton, List.getElem_cons_zero]
          congr 1
          apply List.map_congr_left
          intro a ha
          have halt : a < x.length := by simpa using hacyc a ha
          have hlt_app : a < (x ++ [g.op.eval (g.inputs.map fun k => x.getD k false)]).length := by
            rw [List.length_append, List.length_singleton]; omega
          rw [wires_getD_lt gs _ a hlt_app, List.getD_eq_getElem _ _ hlt_app,
              List.getElem_append_left halt, ← List.getD_eq_getElem _ _ halt]
      | succ j =>
          dsimp only
          have h1 := ih (x ++ [g.op.eval (g.inputs.map fun k => x.getD k false)]) j
            (by rw [List.length_cons] at hj; omega) (by
              intro a ha; have := hacyc a ha
              rw [List.length_append, List.length_singleton]; omega)
          simpa [List.foldl_cons, List.length_append, Nat.add_assoc, Nat.add_comm 1 j] using h1

private def stepEdges : List (Fin 22 × Fin 22) :=
  [ (7, 6), (7, 2),
    (8, 3), (9, 7), (8, 9), (8, 10), (9, 10), (10, 2),
    (11, 10), (11, 2),
    (12, 10), (12, 1),
    (13, 4), (13, 1), (14, 5), (14, 2), (15, 13), (15, 14), (15, 10),
    (16, 4), (16, 2), (17, 5), (17, 0), (18, 16), (18, 17), (18, 11),
    (19, 4), (19, 0), (20, 5), (20, 1), (21, 19), (21, 20), (21, 12) ]

private def stepEval (s_in a b s_out : Fin 3) (f : Fin 15 → Fin 3) : Fin 22 → Fin 3
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => s_in
  | ⟨4, _⟩ => a
  | ⟨5, _⟩ => b
  | ⟨6, _⟩ => s_out
  | ⟨k + 7, h⟩ => f ⟨k, by omega⟩

private def stepValid (s_in a b s_out : Fin 3) (f : Fin 15 → Fin 3) : Bool :=
  stepEdges.all (fun e => decide (stepEval s_in a b s_out f e.1 ≠ stepEval s_in a b s_out f e.2))

private def stepWitness (s_in a b s_out : Fin 3) : Fin 15 → Fin 3 :=
  match s_in, a, b, s_out with
  | 0, 0, 0, 0 => ![1, 2, 0, 1, 0, 0, 2, 1, 0, 1, 1, 2, 2, 2, 1]
  | 0, 0, 1, 0 => ![1, 1, 2, 0, 1, 2, 2, 0, 1, 1, 2, 0, 1, 2, 0]
  | 0, 0, 2, 0 => ![1, 1, 2, 0, 1, 2, 2, 0, 1, 1, 1, 0, 2, 0, 1]
  | 0, 1, 0, 0 => ![1, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 2, 2, 0]
  | 0, 1, 1, 0 => ![1, 2, 0, 1, 0, 0, 0, 0, 2, 0, 2, 1, 2, 0, 1]
  | 0, 1, 2, 0 => ![1, 1, 2, 0, 1, 2, 0, 0, 1, 0, 1, 2, 2, 0, 1]
  | 0, 2, 0, 0 => ![1, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 1, 2, 0]
  | 0, 2, 1, 0 => ![1, 1, 2, 0, 1, 2, 0, 0, 1, 1, 2, 0, 1, 2, 0]
  | 0, 2, 2, 0 => ![1, 2, 0, 1, 0, 0, 0, 0, 2, 0, 1, 2, 1, 0, 2]
  | 0, 0, 1, 1 => ![0, 1, 2, 0, 1, 2, 2, 0, 1, 1, 2, 0, 1, 2, 0]
  | 0, 0, 2, 1 => ![0, 1, 2, 0, 1, 2, 2, 0, 1, 1, 1, 0, 2, 0, 1]
  | 0, 1, 0, 1 => ![0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 2, 2, 0]
  | 0, 1, 2, 1 => ![0, 1, 2, 0, 1, 2, 0, 0, 1, 0, 1, 2, 2, 0, 1]
  | 0, 2, 0, 1 => ![0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 1, 2, 0]
  | 0, 2, 1, 1 => ![0, 1, 2, 0, 1, 2, 0, 0, 1, 1, 2, 0, 1, 2, 0]
  | 1, 0, 0, 1 => ![0, 0, 2, 1, 0, 0, 2, 1, 0, 1, 1, 2, 2, 2, 1]
  | 1, 0, 1, 1 => ![0, 2, 1, 0, 1, 2, 2, 0, 1, 1, 2, 0, 1, 2, 0]
  | 1, 0, 2, 1 => ![0, 2, 1, 0, 1, 2, 2, 0, 1, 1, 1, 0, 2, 0, 1]
  | 1, 1, 0, 1 => ![0, 2, 1, 0, 1, 2, 0, 1, 2, 0, 1, 2, 2, 2, 0]
  | 1, 1, 1, 1 => ![0, 0, 2, 1, 0, 0, 0, 0, 2, 0, 2, 1, 2, 0, 1]
  | 1, 1, 2, 1 => ![0, 2, 1, 0, 1, 2, 0, 0, 1, 0, 1, 2, 2, 0, 1]
  | 1, 2, 0, 1 => ![0, 2, 1, 0, 1, 2, 0, 1, 2, 0, 1, 2, 1, 2, 0]
  | 1, 2, 1, 1 => ![0, 2, 1, 0, 1, 2, 0, 0, 1, 1, 2, 0, 1, 2, 0]
  | 1, 2, 2, 1 => ![0, 0, 2, 1, 0, 0, 0, 0, 2, 0, 1, 2, 1, 0, 2]
  | _, _, _, _ => fun _ => 0

private lemma stepWitness_ok :
    ∀ s_in a b s_out : Fin 3,
      ((s_in = 0 ∧ s_out = 0) ∨ (s_in = 1 ∧ s_out = 1) ∨ (s_in = 0 ∧ s_out = 1 ∧ a ≠ b)) →
      stepValid s_in a b s_out (stepWitness s_in a b s_out) = true := by
  decide

private lemma step_forbid_01_eq (a : Fin 3) (f : Fin 15 → Fin 3)
    (h : ∀ e ∈ stepEdges, stepEval 0 a a 1 f e.1 ≠ stepEval 0 a a 1 f e.2) : False := by
  have he : ∀ u v : Fin 22, (u, v) ∈ stepEdges → stepEval 0 a a 1 f u ≠ stepEval 0 a a 1 f v :=
    fun u v hmem => h (u, v) hmem
  have h7_6 := he 7 6 (by decide)
  have h7_2 := he 7 2 (by decide)
  have h7 : f 0 = 0 := by
    simp only [stepEval] at h7_6 h7_2
    generalize hf0 : f 0 = v0 at *; fin_cases v0 <;> simp_all
  have h8_3 := he 8 3 (by decide)
  have h9_7 := he 9 7 (by decide)
  have h8_9 := he 8 9 (by decide)
  have h8_10 := he 8 10 (by decide)
  have h9_10 := he 9 10 (by decide)
  have h10_2 := he 10 2 (by decide)
  have h10 : f 3 = 0 := by
    simp only [stepEval, h7] at h8_3 h9_7 h8_9 h8_10 h9_10 h10_2
    generalize hf1 : f 1 = v1 at *; generalize hf2 : f 2 = v2 at *; generalize hf3 : f 3 = v3 at *
    fin_cases v1 <;> fin_cases v2 <;> fin_cases v3 <;> simp_all
  have h11_10 := he 11 10 (by decide)
  have h11_2 := he 11 2 (by decide)
  have h11 : f 4 = 1 := by
    simp only [stepEval, h10] at h11_10 h11_2
    generalize hf4 : f 4 = v4 at *; fin_cases v4 <;> simp_all
  have h12_10 := he 12 10 (by decide)
  have h12_1 := he 12 1 (by decide)
  have h12 : f 5 = 2 := by
    simp only [stepEval, h10] at h12_10 h12_1
    generalize hf5 : f 5 = v5 at *; fin_cases v5 <;> simp_all
  fin_cases a
  · have h1 := he 13 4 (by decide); have h2 := he 13 1 (by decide)
    have h3 := he 14 5 (by decide); have h4 := he 14 2 (by decide)
    have h5 := he 15 13 (by decide); have h6 := he 15 14 (by decide); have h7' := he 15 10 (by decide)
    simp only [stepEval, h10] at h1 h2 h3 h4 h5 h6 h7'
    generalize hu : f 6 = u at *; generalize hv : f 7 = v at *; generalize hw : f 8 = w at *
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all
  · have h1 := he 16 4 (by decide); have h2 := he 16 2 (by decide)
    have h3 := he 17 5 (by decide); have h4 := he 17 0 (by decide)
    have h5 := he 18 16 (by decide); have h6 := he 18 17 (by decide); have h7' := he 18 11 (by decide)
    simp only [stepEval, h11] at h1 h2 h3 h4 h5 h6 h7'
    generalize hu : f 9 = u at *; generalize hv : f 10 = v at *; generalize hw : f 11 = w at *
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all
  · have h1 := he 19 4 (by decide); have h2 := he 19 0 (by decide)
    have h3 := he 20 5 (by decide); have h4 := he 20 1 (by decide)
    have h5 := he 21 19 (by decide); have h6 := he 21 20 (by decide); have h7' := he 21 12 (by decide)
    simp only [stepEval, h12] at h1 h2 h3 h4 h5 h6 h7'
    generalize hu : f 12 = u at *; generalize hv : f 13 = v at *; generalize hw : f 14 = w at *
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all

private def opIdx (q u v : ℕ) : ℕ :=
  u * (q - 1) + (if v < u then v else v - 1)

private def opDecode (q e : ℕ) : ℕ × ℕ :=
  let u := e / (q - 1)
  let r := e % (q - 1)
  (u, if r < u then r else r + 1)

private lemma opIdx_lt {q u v : ℕ} (hu : u < q) (hv : v < q) (hne : u ≠ v) :
    opIdx q u v < q * (q - 1) := by
  unfold opIdx
  have h1 : (if v < u then v else v - 1) < q - 1 := by split_ifs <;> omega
  have h2 : (u + 1) * (q - 1) ≤ q * (q - 1) := Nat.mul_le_mul_right (q - 1) (by omega)
  nlinarith

private lemma opDecode_opIdx {q u v : ℕ} (hu : u < q) (hv : v < q) (hne : u ≠ v) :
    opDecode q (opIdx q u v) = (u, v) := by
  unfold opDecode opIdx
  have hq1 : 0 < q - 1 := by omega
  have hr_lt : (if v < u then v else v - 1) < q - 1 := by split_ifs <;> omega
  have hdiv : (u * (q - 1) + (if v < u then v else v - 1)) / (q - 1) = u := by
    rw [mul_comm u (q - 1), Nat.mul_add_div hq1, Nat.div_eq_of_lt hr_lt, Nat.add_zero]
  have hmod : (u * (q - 1) + (if v < u then v else v - 1)) % (q - 1) = (if v < u then v else v - 1) := by
    rw [mul_comm u (q - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
  dsimp only
  rw [hdiv, hmod]
  refine Prod.ext rfl (by dsimp only; split_ifs <;> omega)

private lemma opDecode_spec {q e : ℕ} (hq : 2 ≤ q) (he : e < q * (q - 1)) :
    (opDecode q e).1 < q ∧ (opDecode q e).2 < q ∧ (opDecode q e).1 ≠ (opDecode q e).2 ∧
    opIdx q (opDecode q e).1 (opDecode q e).2 = e := by
  unfold opDecode opIdx
  have hq1 : 0 < q - 1 := by omega
  have hu : e / (q - 1) < q := (Nat.div_lt_iff_lt_mul hq1).mpr he
  have hr : e % (q - 1) < q - 1 := Nat.mod_lt e hq1
  have hdm : e / (q - 1) * (q - 1) + e % (q - 1) = e := by
    have := Nat.div_add_mod e (q - 1); rw [mul_comm]; exact this
  dsimp only
  refine ⟨hu, by split_ifs <;> omega, by split_ifs <;> omega, ?_⟩
  have hif : (if (if e % (q - 1) < e / (q - 1) then e % (q - 1) else e % (q - 1) + 1) < e / (q - 1)
      then (if e % (q - 1) < e / (q - 1) then e % (q - 1) else e % (q - 1) + 1)
      else (if e % (q - 1) < e / (q - 1) then e % (q - 1) else e % (q - 1) + 1) - 1) = e % (q - 1) := by
    split_ifs <;> omega
  rw [hif, hdm]

private lemma budget_34_le {t q N : ℕ} (ht : 2 ≤ t) (hq : 4 ≤ q)
    (hN : q * t + q * (q - 1) / 2 * t * 34 ≤ N) :
    q * t + 3 + q * (q - 1) * t * 16 ≤ N := by
  have heven : q * (q - 1) / 2 * 2 = q * (q - 1) := by
    have hmod : q * (q - 1) % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one q with h | h
      · rw [Nat.mul_mod, h]; simp
      · have h1 : (q - 1) % 2 = 0 := by omega
        rw [Nat.mul_mod, h1]; simp
    omega
  have hmul : q * (q - 1) / 2 * t * 34 = q * (q - 1) * t * 17 := by
    have h1 : q * (q - 1) / 2 * t * 34 = (q * (q - 1) / 2 * 2) * (t * 17) := by ring
    rw [h1, heven]; ring
  have hge3 : 3 ≤ q * (q - 1) * t := by
    have hq1 : 3 ≤ q - 1 := by omega
    have h1 : 12 ≤ q * (q - 1) := by nlinarith
    nlinarith
  have hsplit : q * (q - 1) * t * 17 = q * (q - 1) * t * 16 + q * (q - 1) * t := by ring
  omega

private def vNode (t : ℕ) (u r : ℕ) : ℕ := u * t + r
private def palNode (q t c : ℕ) : ℕ := q * t + c
private def blkBase (q t e r : ℕ) : ℕ := q * t + 3 + (e * t + r) * 16
private def sNode (q t e r : ℕ) : ℕ :=
  if r = 0 then palNode q t 0
  else if r = t then palNode q t 1
  else blkBase q t e (r - 1)
private def intNode (q t e r k : ℕ) : ℕ := blkBase q t e r + 1 + k

private def stepVertex (q t u v e r : ℕ) : Fin 22 → ℕ
  | ⟨0, _⟩ => palNode q t 0
  | ⟨1, _⟩ => palNode q t 1
  | ⟨2, _⟩ => palNode q t 2
  | ⟨3, _⟩ => sNode q t e r
  | ⟨4, _⟩ => vNode t u r
  | ⟨5, _⟩ => vNode t v r
  | ⟨6, _⟩ => sNode q t e (r + 1)
  | ⟨k + 7, _⟩ => intNode q t e r k

private lemma stepVertex_lt (t q N : ℕ) (ht : 2 ≤ t) (hq : 4 ≤ q)
    (hB : q * t + 3 + q * (q - 1) * t * 16 ≤ N)
    {u v r : ℕ} (hu : u < q) (hv : v < q) (hne : u ≠ v) (hr : r < t) (m : Fin 22) :
    stepVertex q t u v (opIdx q u v) r m < N := by
  have he : opIdx q u v < q * (q - 1) := opIdx_lt hu hv hne
  have her : opIdx q u v * t + r + 1 ≤ q * (q - 1) * t := by
    have : (opIdx q u v + 1) * t ≤ q * (q - 1) * t := Nat.mul_le_mul_right t (by omega)
    nlinarith
  have hut : u * t + r < q * t := by nlinarith
  have hvt : v * t + r < q * t := by nlinarith
  match m with
  | ⟨0, _⟩ => dsimp [stepVertex, palNode]; omega
  | ⟨1, _⟩ => dsimp [stepVertex, palNode]; omega
  | ⟨2, _⟩ => dsimp [stepVertex, palNode]; omega
  | ⟨3, _⟩ =>
      dsimp [stepVertex, sNode]
      split_ifs <;> dsimp [palNode, blkBase] <;> omega
  | ⟨4, _⟩ => dsimp [stepVertex, vNode]; omega
  | ⟨5, _⟩ => dsimp [stepVertex, vNode]; omega
  | ⟨6, _⟩ =>
      dsimp [stepVertex, sNode]
      split_ifs <;> dsimp [palNode, blkBase] <;> omega
  | ⟨k + 7, hk⟩ =>
      dsimp [stepVertex, intNode, blkBase]
      omega

private lemma stepVertex_pair_max_in_blk {t q u v e r : ℕ} (hu : u < q) (hv : v < q) (hr : r < t)
    {p : Fin 22 × Fin 22} (hp : p ∈ stepEdges) :
    let a := stepVertex q t u v e r p.1
    let b := stepVertex q t u v e r p.2
    a ≠ b ∧ blkBase q t e r ≤ max a b ∧ max a b < blkBase q t e r + 16 := by
  have huv_lt : u * t + r < q * t ∧ v * t + r < q * t := ⟨by nlinarith, by nlinarith⟩
  simp only [stepEdges, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  all_goals
    dsimp [stepVertex, palNode, vNode, sNode, intNode, blkBase]
    try split_ifs
    all_goals try dsimp [palNode, blkBase]
    all_goals refine ⟨by omega, by omega, by omega⟩

private def edgeClass (t q : ℕ) (i j : ℕ) : Option (Option (Fin q × Fin q)) :=
  if i < j ∧ q * t ≤ i ∧ j < q * t + 3 then some none
  else if _h1 : i < j ∧ q * t + 3 ≤ j ∧ j < q * t + 3 + q * (q - 1) * t * 16 ∧ 2 ≤ t ∧ 2 ≤ q then
    let idx := (j - (q * t + 3)) / 16
    let e := idx / t
    let r := idx % t
    if he : e < q * (q - 1) then
      let pr := opDecode q e
      have hspec := opDecode_spec _h1.2.2.2.2 he
      if (r + 1 < t ∧ i = palNode q t 2 ∧ j = blkBase q t e r) ∨
         stepEdges.any (fun p =>
           let a := stepVertex q t pr.1 pr.2 e r p.1
           let b := stepVertex q t pr.1 pr.2 e r p.2
           decide ((a = i ∧ b = j) ∨ (a = j ∧ b = i)))
      then some (some (⟨pr.1, hspec.1⟩, ⟨pr.2, hspec.2.1⟩))
      else none
    else none
  else none

private def edgeClassSym (t q : ℕ) (i j : ℕ) : Option (Option (Fin q × Fin q)) :=
  edgeClass t q (min i j) (max i j)

private lemma edgeClass_step_eq (t q : ℕ) (ht : 2 ≤ t) (hq : 2 ≤ q) {u v : Fin q} (hne : u ≠ v)
    {r : ℕ} (hr : r < t) {p : Fin 22 × Fin 22} (hp : p ∈ stepEdges) :
    let a := stepVertex q t u.val v.val (opIdx q u.val v.val) r p.1
    let b := stepVertex q t u.val v.val (opIdx q u.val v.val) r p.2
    edgeClass t q (min a b) (max a b) = some (some (u, v)) := by
  dsimp only
  set e := opIdx q u.val v.val
  have huv_ne : u.val ≠ v.val := Fin.val_ne_of_ne hne
  have he : e < q * (q - 1) := opIdx_lt u.isLt v.isLt huv_ne
  rcases stepVertex_pair_max_in_blk u.isLt v.isLt hr hp with ⟨hneq, hlo, hhi⟩
  set a := stepVertex q t u.val v.val e r p.1
  set b := stepVertex q t u.val v.val e r p.2
  have hmin_lt : min a b < max a b := by omega
  have hmax_lt_bound : max a b < q * t + 3 + q * (q - 1) * t * 16 := by
    unfold blkBase at hhi
    have : e * t + r + 1 ≤ q * (q - 1) * t := by
      have : (e + 1) * t ≤ q * (q - 1) * t := Nat.mul_le_mul_right t (by omega)
      nlinarith
    omega
  have hidx : (max a b - (q * t + 3)) / 16 = e * t + r := by unfold blkBase at hlo hhi; omega
  have he_eq : (e * t + r) / t = e := by
    rw [mul_comm e t, Nat.mul_add_div (by omega : 0 < t), Nat.div_eq_of_lt hr, Nat.add_zero]
  have hr_eq : (e * t + r) % t = r := by
    rw [mul_comm e t, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  unfold edgeClass
  rw [if_neg (by unfold blkBase at hlo; omega)]
  have hcond1 : min a b < max a b ∧ q * t + 3 ≤ max a b ∧
      max a b < q * t + 3 + q * (q - 1) * t * 16 ∧ 2 ≤ t ∧ 2 ≤ q :=
    ⟨hmin_lt, by unfold blkBase at hlo; omega, hmax_lt_bound, ht, hq⟩
  rw [dif_pos hcond1]
  have hdec : opDecode q e = (u.val, v.val) := opDecode_opIdx u.isLt v.isLt huv_ne
  simp only [hidx, he_eq, hr_eq, dif_pos he, hdec]
  have hany : stepEdges.any (fun q' =>
      let a' := stepVertex q t u.val v.val e r q'.1
      let b' := stepVertex q t u.val v.val e r q'.2
      decide ((a' = min a b ∧ b' = max a b) ∨ (a' = max a b ∧ b' = min a b))) = true := by
    rw [List.any_eq_true]
    refine ⟨p, hp, ?_⟩
    simp only [decide_eq_true_eq]
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · left; exact ⟨(min_eq_left (le_of_lt hlt)).symm, (max_eq_right (le_of_lt hlt)).symm⟩
    · right; exact ⟨(max_eq_left (le_of_lt hgt)).symm, (min_eq_right (le_of_lt hgt)).symm⟩
  simp only [hany, or_true, ↓reduceIte, Fin.eta]

private lemma edgeClass_sNode_pal2 (t q : ℕ) (ht : 2 ≤ t) (hq : 2 ≤ q) {u v : Fin q} (hne : u ≠ v)
    {r : ℕ} (hr : r + 1 < t) :
    edgeClass t q (palNode q t 2) (blkBase q t (opIdx q u.val v.val) r) = some (some (u, v)) := by
  set e := opIdx q u.val v.val
  have huv_ne : u.val ≠ v.val := Fin.val_ne_of_ne hne
  have he : e < q * (q - 1) := opIdx_lt u.isLt v.isLt huv_ne
  have hlt : palNode q t 2 < blkBase q t e r := by unfold palNode blkBase; omega
  have hmax_lt : blkBase q t e r < q * t + 3 + q * (q - 1) * t * 16 := by
    unfold blkBase
    have : e * t + r < q * (q - 1) * t := by
      have : (e + 1) * t ≤ q * (q - 1) * t := Nat.mul_le_mul_right t (by omega)
      nlinarith
    omega
  have hidx : (blkBase q t e r - (q * t + 3)) / 16 = e * t + r := by unfold blkBase; omega
  have he_eq : (e * t + r) / t = e := by
    rw [mul_comm e t, Nat.mul_add_div (by omega : 0 < t), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hr_eq : (e * t + r) % t = r := by
    rw [mul_comm e t, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  unfold edgeClass
  rw [if_neg (by unfold blkBase; omega)]
  rw [dif_pos ⟨hlt, by unfold blkBase; omega, hmax_lt, ht, hq⟩]
  have hdec : opDecode q e = (u.val, v.val) := opDecode_opIdx u.isLt v.isLt huv_ne
  simp only [hidx, he_eq, hr_eq, dif_pos he, hdec, hr, true_and, true_or, ↓reduceIte, Fin.eta]

private noncomputable def projVec (t q N : ℕ) (adj : Fin q → Fin q → Bool) :
    Fin (N * (N - 1) / 2) → Bool := fun idx =>
  let pr := pairDecode idx.isLt
  match edgeClass t q pr.1.val pr.2.val with
  | none => false
  | some none => true
  | some (some (a, b)) => adj a b

private lemma projVec_at (t q N : ℕ) (adj : Fin q → Fin q → Bool)
    {i j : Fin N} (hij : i.val < j.val) :
    (List.ofFn (projVec t q N adj)).getD (pairIdx i.val j.val) false =
      match edgeClass t q i.val j.val with
      | none => false
      | some none => true
      | some (some (a, b)) => adj a b := by
  have hlt : pairIdx i.val j.val < N * (N - 1) / 2 := pairIdx_lt hij j.isLt
  rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_ofFn]
  simp only [projVec, pairDecode_eq hij hlt]

private lemma fin3_cover : ∀ c0 c1 c2 z : Fin 3,
    c0 ≠ c1 → c0 ≠ c2 → c1 ≠ c2 → z = c0 ∨ z = c1 ∨ z = c2 := by
  decide

private lemma proj_colorable_imp (t q N : ℕ) (ht : 2 ≤ t) (hq : 4 ≤ q)
    (hB : q * t + 3 + q * (q - 1) * t * 16 ≤ N) (adj : Fin q → Fin q → Bool)
    (col : Fin N → Fin 3)
    (hcol : ∀ i j : Fin N, i.val < j.val →
      (List.ofFn (projVec t q N adj)).getD (pairIdx i.val j.val) false = true → col i ≠ col j) :
    ∃ c : Fin q → Fin t → Fin 3, ∀ u v : Fin q, u ≠ v → adj u v = true → c u ≠ c v := by
  have hp_lt : ∀ k : Fin 3, palNode q t k.val < N := fun k => by unfold palNode; omega
  let P0 : Fin N := ⟨palNode q t 0, hp_lt 0⟩
  let P1 : Fin N := ⟨palNode q t 1, hp_lt 1⟩
  let P2 : Fin N := ⟨palNode q t 2, hp_lt 2⟩
  have hpal_ne : ∀ a b : Fin 3, a.val < b.val →
      col ⟨palNode q t a.val, hp_lt a⟩ ≠ col ⟨palNode q t b.val, hp_lt b⟩ := by
    intro a b hab
    have hlt_ab : palNode q t a.val < palNode q t b.val := by unfold palNode; omega
    apply hcol ⟨palNode q t a.val, hp_lt a⟩ ⟨palNode q t b.val, hp_lt b⟩ hlt_ab
    rw [projVec_at t q N adj hlt_ab]
    dsimp only [edgeClass]
    rw [if_pos (by unfold palNode; omega)]
  have h01 : col P0 ≠ col P1 := hpal_ne 0 1 (by decide)
  have h02 : col P0 ≠ col P2 := hpal_ne 0 2 (by decide)
  have h12 : col P1 ≠ col P2 := hpal_ne 1 2 (by decide)
  let perm : Fin 3 → Fin 3 := fun x =>
    if x = col P0 then 0 else if x = col P1 then 1 else 2
  have hperm_inj : Function.Injective perm := by
    intro x y hxy
    rcases fin3_cover (col P0) (col P1) (col P2) x h01 h02 h12 with rfl | rfl | rfl <;>
      rcases fin3_cover (col P0) (col P1) (col P2) y h01 h02 h12 with rfl | rfl | rfl <;>
      simp [perm, h01, h02, h12, h01.symm, h02.symm, h12.symm] at hxy ⊢
  let col' : Fin N → Fin 3 := fun x => perm (col x)
  have hcol'_ne : ∀ i j : Fin N, i.val < j.val →
      (List.ofFn (projVec t q N adj)).getD (pairIdx i.val j.val) false = true → col' i ≠ col' j :=
    fun i j hij h => fun heq => hcol i j hij h (hperm_inj heq)
  have hcol'_pal0 : col' P0 = 0 := by simp [col', perm]
  have hcol'_pal1 : col' P1 = 1 := by simp [col', perm, h01.symm]
  have hcol'_pal2 : col' P2 = 2 := by simp [col', perm, h02.symm, h12.symm]
  refine ⟨fun u r => col' ⟨vNode t u.val r.val, by
    unfold vNode
    have hlt : u.val * t + r.val < q * t := by nlinarith [u.isLt, r.isLt]
    omega⟩, ?_⟩
  intro u v hne hadj hceq
  set e := opIdx q u.val v.val
  have huv_ne : u.val ≠ v.val := Fin.val_ne_of_ne hne
  have hs_lt : ∀ r ≤ t, sNode q t e r < N := by
    intro r hr
    by_cases hr0 : r = 0
    · simp only [sNode, if_pos hr0]; exact hp_lt 0
    · by_cases hrt : r = t
      · simp only [sNode, if_neg hr0, if_pos hrt]; exact hp_lt 1
      · have h := stepVertex_lt t q N ht hq hB u.isLt v.isLt huv_ne (r := r - 1) (by omega) 6
        simpa [stepVertex, sNode, hr0, hrt, Nat.sub_add_cancel (by omega : 1 ≤ r)] using h
  have hzero : ∀ r (hr : r ≤ t), col' ⟨sNode q t e r, hs_lt r hr⟩ = 0 := by
    intro r
    induction r with
    | zero => intro _; simpa [sNode, P0] using hcol'_pal0
    | succ r ih =>
        intro hr1
        have hr_lt : r < t := by omega
        have hr0 : col' ⟨sNode q t e r, hs_lt r (by omega)⟩ = 0 := ih (by omega)
        have hstep_ne : ∀ p ∈ stepEdges,
            col' ⟨stepVertex q t u.val v.val e r p.1,
              stepVertex_lt t q N ht hq hB u.isLt v.isLt huv_ne hr_lt p.1⟩ ≠
            col' ⟨stepVertex q t u.val v.val e r p.2,
              stepVertex_lt t q N ht hq hB u.isLt v.isLt huv_ne hr_lt p.2⟩ := by
          intro p hp
          set a := stepVertex q t u.val v.val e r p.1
          set b := stepVertex q t u.val v.val e r p.2
          have ha_lt := stepVertex_lt t q N ht hq hB u.isLt v.isLt huv_ne hr_lt p.1
          have hb_lt := stepVertex_lt t q N ht hq hB u.isLt v.isLt huv_ne hr_lt p.2
          have hne_ab := (stepVertex_pair_max_in_blk (e := e) u.isLt v.isLt hr_lt hp).1
          have hec := edgeClass_step_eq t q ht (by omega) hne hr_lt hp
          rcases lt_or_gt_of_ne hne_ab with hlt | hgt
          · have hmin : min a b = a := min_eq_left (le_of_lt hlt)
            have hmax : max a b = b := max_eq_right (le_of_lt hlt)
            have hec' : edgeClass t q a b = some (some (u, v)) := by
              change edgeClass t q (min a b) (max a b) = some (some (u, v)) at hec
              rwa [hmin, hmax] at hec
            apply hcol'_ne ⟨a, ha_lt⟩ ⟨b, hb_lt⟩ hlt
            rw [projVec_at t q N adj hlt]
            dsimp only
            rw [hec']; exact hadj
          · have hmin : min a b = b := min_eq_right (le_of_lt hgt)
            have hmax : max a b = a := max_eq_left (le_of_lt hgt)
            have hec' : edgeClass t q b a = some (some (u, v)) := by
              change edgeClass t q (min a b) (max a b) = some (some (u, v)) at hec
              rwa [hmin, hmax] at hec
            exact Ne.symm (hcol'_ne ⟨b, hb_lt⟩ ⟨a, ha_lt⟩ hgt (by
              rw [projVec_at t q N adj hgt]
              dsimp only
              rw [hec']; exact hadj))
        have hs_ne2 : col' ⟨sNode q t e (r + 1), hs_lt (r + 1) hr1⟩ ≠ 2 := by
          by_cases hrt : r + 1 = t
          · have : (⟨sNode q t e (r + 1), hs_lt (r + 1) hr1⟩ : Fin N) = P1 :=
              Fin.ext (by simp only [sNode, if_neg (Nat.succ_ne_zero r), if_pos hrt, P1])
            rw [this, hcol'_pal1]; decide
          · have hec := edgeClass_sNode_pal2 t q ht (by omega) hne (by omega : r + 1 < t)
            have hlt : palNode q t 2 < blkBase q t e r := by unfold palNode blkBase; omega
            have hs_eq : sNode q t e (r + 1) = blkBase q t e r := by
              simp only [sNode, if_neg (Nat.succ_ne_zero r), if_neg hrt, Nat.add_sub_cancel]
            have hne2 := hcol'_ne P2 ⟨sNode q t e (r + 1), hs_lt (r + 1) hr1⟩
              (by show palNode q t 2 < sNode q t e (r + 1); rw [hs_eq]; exact hlt) (by
                rw [projVec_at t q N adj (by show palNode q t 2 < sNode q t e (r + 1); rw [hs_eq]; exact hlt)]
                change (match edgeClass t q (palNode q t 2) (sNode q t e (r + 1)) with
                  | none => false | some none => true | some (some (a, b)) => adj a b) = true
                rw [hs_eq, hec]; exact hadj)
            rw [hcol'_pal2] at hne2; exact Ne.symm hne2
        have hs_ne1 : col' ⟨sNode q t e (r + 1), hs_lt (r + 1) hr1⟩ ≠ 1 := by
          intro hs1
          let aCol := col' ⟨vNode t u.val r, by
            unfold vNode
            have hlt : u.val * t + r < q * t := by nlinarith [u.isLt]
            omega⟩
          have hbCol : col' ⟨vNode t v.val r, by
              unfold vNode
              have hlt : v.val * t + r < q * t := by nlinarith [v.isLt]
              omega⟩ = aCol := by
            exact (congrFun hceq ⟨r, hr_lt⟩).symm
          let fInt : Fin 15 → Fin 3 := fun k =>
            col' ⟨intNode q t e r k.val,
              stepVertex_lt t q N ht hq hB u.isLt v.isLt huv_ne hr_lt ⟨k.val + 7, by omega⟩⟩
          have heval : ∀ m : Fin 22,
              col' ⟨stepVertex q t u.val v.val e r m,
                stepVertex_lt t q N ht hq hB u.isLt v.isLt huv_ne hr_lt m⟩ =
              stepEval 0 aCol aCol 1 fInt m := by
            intro m
            match m with
            | ⟨0, _⟩ => exact hcol'_pal0
            | ⟨1, _⟩ => exact hcol'_pal1
            | ⟨2, _⟩ => exact hcol'_pal2
            | ⟨3, _⟩ => exact hr0
            | ⟨4, _⟩ => rfl
            | ⟨5, _⟩ => exact hbCol
            | ⟨6, _⟩ => exact hs1
            | ⟨k + 7, _⟩ => rfl
          exact step_forbid_01_eq aCol fInt (fun p hp => by
            rw [← heval p.1, ← heval p.2]; exact hstep_ne p hp)
        generalize hcv : col' ⟨sNode q t e (r + 1), hs_lt (r + 1) hr1⟩ = cv at hs_ne1 hs_ne2 ⊢
        fin_cases cv <;> simp_all
  have ht0 := hzero t le_rfl
  have hteq : (⟨sNode q t e t, hs_lt t le_rfl⟩ : Fin N) = P1 :=
    Fin.ext (by show sNode q t e t = palNode q t 1; unfold sNode; rw [if_neg (by omega : t ≠ 0), if_pos rfl])
  rw [hteq, hcol'_pal1] at ht0
  exact absurd ht0 (by decide)

private lemma colorable_imp_proj (t q N : ℕ) (ht : 2 ≤ t) (hq : 4 ≤ q)
    (hB : q * t + 3 + q * (q - 1) * t * 16 ≤ N) (adj : Fin q → Fin q → Bool)
    (c : Fin q → Fin t → Fin 3)
    (hc : ∀ u v : Fin q, u ≠ v → adj u v = true → c u ≠ c v) :
    ∃ col : Fin N → Fin 3, ∀ i j : Fin N, i.val < j.val →
      (List.ofFn (projVec t q N adj)).getD (pairIdx i.val j.val) false = true → col i ≠ col j := by
  classical
  let r0Of : ∀ e : ℕ, e < q * (q - 1) → ℕ := fun e he =>
    let pr := opDecode q e
    have hspec := opDecode_spec (by omega : 2 ≤ q) he
    let u : Fin q := ⟨pr.1, hspec.1⟩
    let v : Fin q := ⟨pr.2, hspec.2.1⟩
    if hdiff : ∃ r : Fin t, c u r ≠ c v r then
      Nat.find (show ∃ r : ℕ, ∃ hr : r < t, c u ⟨r, hr⟩ ≠ c v ⟨r, hr⟩ by
        rcases hdiff with ⟨r, hr⟩; exact ⟨r.val, r.isLt, hr⟩)
    else 0
  let col : Fin N → Fin 3 := fun x =>
    if hx1 : x.val < q * t then
      c ⟨x.val / t, (Nat.div_lt_iff_lt_mul (by omega : 0 < t)).mpr hx1⟩
        ⟨x.val % t, Nat.mod_lt _ (by omega)⟩
    else if hx2 : x.val < q * t + 3 then
      ⟨x.val - q * t, by omega⟩
    else if hx3 : x.val < q * t + 3 + q * (q - 1) * t * 16 then
      let idx := (x.val - (q * t + 3)) / 16
      let off := (x.val - (q * t + 3)) % 16
      let e := idx / t
      let r := idx % t
      if he : e < q * (q - 1) then
        let pr := opDecode q e
        have hspec := opDecode_spec (by omega : 2 ≤ q) he
        let u : Fin q := ⟨pr.1, hspec.1⟩
        let v : Fin q := ⟨pr.2, hspec.2.1⟩
        let r0 := r0Of e he
        if off = 0 then
          if r < r0 then 0 else 1
        else
          let s_in : Fin 3 := if r ≤ r0 then 0 else 1
          let s_out : Fin 3 := if r < r0 then 0 else 1
          stepWitness s_in (c u ⟨r, Nat.mod_lt _ (by omega)⟩)
            (c v ⟨r, Nat.mod_lt _ (by omega)⟩) s_out ⟨off - 1, by omega⟩
      else 0
    else 0
  refine ⟨col, ?_⟩
  intro i j hij hedge
  rw [projVec_at t q N adj hij] at hedge
  dsimp only [edgeClass] at hedge
  by_cases hpal : i.val < j.val ∧ q * t ≤ i.val ∧ j.val < q * t + 3
  · have hi1 : ¬ i.val < q * t := by omega
    have hj1 : ¬ j.val < q * t := by omega
    have hi2 : i.val < q * t + 3 := by omega
    have hj2 : j.val < q * t + 3 := by omega
    simp only [col, dif_neg hi1, dif_neg hj1, dif_pos hi2, dif_pos hj2]
    intro heq; have := congrArg Fin.val heq; simp at this; omega
  · rw [if_neg hpal] at hedge
    by_cases hblk : i.val < j.val ∧ q * t + 3 ≤ j.val ∧
        j.val < q * t + 3 + q * (q - 1) * t * 16 ∧ 2 ≤ t ∧ 2 ≤ q
    swap
    · rw [dif_neg hblk] at hedge; cases hedge
    rw [dif_pos hblk] at hedge
    set idx := (j.val - (q * t + 3)) / 16
    set e := idx / t
    set r := idx % t
    by_cases he : e < q * (q - 1)
    swap
    · rw [dif_neg he] at hedge; cases hedge
    rw [dif_pos he] at hedge
    set pr := opDecode q e
    have hspec := opDecode_spec (by omega : 2 ≤ q) he
    let u : Fin q := ⟨pr.1, hspec.1⟩
    let v : Fin q := ⟨pr.2, hspec.2.1⟩
    have huv_ne : u ≠ v := fun h => hspec.2.2.1 (congrArg Fin.val h)
    by_cases hmatch : (r + 1 < t ∧ i.val = palNode q t 2 ∧ j.val = blkBase q t e r) ∨
        stepEdges.any (fun p =>
          let a := stepVertex q t pr.1 pr.2 e r p.1
          let b := stepVertex q t pr.1 pr.2 e r p.2
          decide ((a = i.val ∧ b = j.val) ∨ (a = j.val ∧ b = i.val))) = true
    swap
    · rw [if_neg hmatch] at hedge; cases hedge
    rw [if_pos hmatch] at hedge
    dsimp only at hedge
    have hcu_ne_cv : c u ≠ c v := hc u v huv_ne hedge
    have hdiff : ∃ r' : Fin t, c u r' ≠ c v r' := by
      by_contra hall; apply hcu_ne_cv; funext r'; by_contra hne; exact hall ⟨r', hne⟩
    set r0 := r0Of e he
    have hr0_spec : ∃ hr : r0 < t, c u ⟨r0, hr⟩ ≠ c v ⟨r0, hr⟩ := by
      have hexN : ∃ r' : ℕ, ∃ hr : r' < t, c u ⟨r', hr⟩ ≠ c v ⟨r', hr⟩ := by
        rcases hdiff with ⟨r', hr'⟩; exact ⟨r'.val, r'.isLt, hr'⟩
      have hr0_eq : r0 = Nat.find hexN := by
        dsimp only [r0, r0Of, u, v, pr]
        rw [dif_pos hdiff]
      rw [hr0_eq]
      exact Nat.find_spec hexN
    rcases hr0_spec with ⟨hr0_lt, hr0_ne⟩
    have hr_lt : r < t := Nat.mod_lt _ (by omega)
    rcases hmatch with ⟨hr1, hi_pal, hj_blk⟩ | hany
    · have hi_val : col i = 2 := by
        simp only [col, hi_pal, palNode, dif_neg (by omega : ¬ q * t + 2 < q * t),
          dif_pos (by omega : q * t + 2 < q * t + 3)]
        exact Fin.ext (by show q * t + 2 - q * t = 2; omega)
      have hj_val : col j = (if r < r0 then 0 else 1) := by
        have h1 : ¬ j.val < q * t := by rw [hj_blk]; unfold blkBase; omega
        have h2 : ¬ j.val < q * t + 3 := by rw [hj_blk]; unfold blkBase; omega
        have h3 : j.val < q * t + 3 + q * (q - 1) * t * 16 := hblk.2.2.1
        have hdiv : (j.val - (q * t + 3)) / 16 = e * t + r := by rw [hj_blk]; unfold blkBase; omega
        have hmod : (j.val - (q * t + 3)) % 16 = 0 := by rw [hj_blk]; unfold blkBase; omega
        have he' : (e * t + r) / t = e := by
          rw [mul_comm e t, Nat.mul_add_div (by omega : 0 < t), Nat.div_eq_of_lt hr_lt, Nat.add_zero]
        have hr' : (e * t + r) % t = r := by rw [mul_comm e t, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
        simp only [col, dif_neg h1, dif_neg h2, dif_pos h3, hdiv, hmod, he', hr', dif_pos he, ↓reduceIte]
        rfl
      rw [hi_val, hj_val]; split_ifs <;> decide
    · rw [List.any_eq_true] at hany
      rcases hany with ⟨p, hp, hpmatch⟩
      simp only [decide_eq_true_eq] at hpmatch
      let s_in : Fin 3 := if r ≤ r0 then 0 else 1
      let s_out : Fin 3 := if r < r0 then 0 else 1
      let ca := c u ⟨r, hr_lt⟩
      let cb := c v ⟨r, hr_lt⟩
      have hcond_step : (s_in = 0 ∧ s_out = 0) ∨ (s_in = 1 ∧ s_out = 1) ∨
          (s_in = 0 ∧ s_out = 1 ∧ ca ≠ cb) := by
        by_cases hlt : r < r0
        · left; simp [s_in, s_out, hlt, le_of_lt hlt]
        · by_cases heq : r = r0
          · right; right
            refine ⟨by simp [s_in, heq], by simp [s_out, heq], ?_⟩
            have hfin : (⟨r, hr_lt⟩ : Fin t) = ⟨r0, hr0_lt⟩ := Fin.ext heq
            dsimp only [ca, cb]; rw [hfin]; exact hr0_ne
          · right; left; simp [s_in, s_out, show ¬ r ≤ r0 by omega, hlt]
      have hval_ok := List.all_eq_true.mp (stepWitness_ok s_in ca cb s_out hcond_step) p hp
      simp only [decide_eq_true_eq] at hval_ok
      have hcol_sv : ∀ (m : Fin 22) (x : Fin N), x.val = stepVertex q t pr.1 pr.2 e r m →
          col x = stepEval s_in ca cb s_out (stepWitness s_in ca cb s_out) m := by
        intro m x hx
        have hblk_lt_N : ∀ r' < t, ∀ off < 16,
            blkBase q t e r' + off < q * t + 3 + q * (q - 1) * t * 16 := by
          intro r' hr' off hoff
          unfold blkBase
          have : e * t + r' + 1 ≤ q * (q - 1) * t := by
            have : (e + 1) * t ≤ q * (q - 1) * t := Nat.mul_le_mul_right t (by omega)
            nlinarith
          omega
        match m with
        | ⟨0, _⟩ =>
          simp only [stepVertex, palNode] at hx
          simp only [col, stepEval, hx, dif_neg (by omega : ¬ q * t + 0 < q * t),
            dif_pos (by omega : q * t + 0 < q * t + 3)]
          exact Fin.ext (by show q * t + 0 - q * t = 0; omega)
        | ⟨1, _⟩ =>
          simp only [stepVertex, palNode] at hx
          simp only [col, stepEval, hx, dif_neg (by omega : ¬ q * t + 1 < q * t),
            dif_pos (by omega : q * t + 1 < q * t + 3)]
          exact Fin.ext (by show q * t + 1 - q * t = 1; omega)
        | ⟨2, _⟩ =>
          simp only [stepVertex, palNode] at hx
          simp only [col, stepEval, hx, dif_neg (by omega : ¬ q * t + 2 < q * t),
            dif_pos (by omega : q * t + 2 < q * t + 3)]
          exact Fin.ext (by show q * t + 2 - q * t = 2; omega)
        | ⟨3, _⟩ =>
          simp only [stepVertex, sNode] at hx
          by_cases hr0' : r = 0
          · simp only [hr0', ↓reduceIte, palNode] at hx
            simp only [col, stepEval, hx, dif_neg (by omega : ¬ q * t + 0 < q * t),
              dif_pos (by omega : q * t + 0 < q * t + 3), s_in, hr0', Nat.zero_le, ↓reduceIte]
            exact Fin.ext (by show q * t + 0 - q * t = 0; omega)
          · have hrt' : r ≠ t := by omega
            simp only [hr0', hrt', ↓reduceIte] at hx
            have h3 := hblk_lt_N (r - 1) (by omega) 0 (by omega)
            have hx3 : x.val < q * t + 3 + q * (q - 1) * t * 16 := by rw [hx]; omega
            have h1 : ¬ x.val < q * t := by rw [hx]; unfold blkBase; omega
            have h2 : ¬ x.val < q * t + 3 := by rw [hx]; unfold blkBase; omega
            have hdiv : (x.val - (q * t + 3)) / 16 = e * t + (r - 1) := by rw [hx]; unfold blkBase; omega
            have hmod : (x.val - (q * t + 3)) % 16 = 0 := by rw [hx]; unfold blkBase; omega
            have he' : (e * t + (r - 1)) / t = e := by
              rw [mul_comm e t, Nat.mul_add_div (by omega : 0 < t), Nat.div_eq_of_lt (by omega), Nat.add_zero]
            have hr' : (e * t + (r - 1)) % t = r - 1 := by
              rw [mul_comm e t, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            simp only [col, stepEval, dif_neg h1, dif_neg h2, dif_pos hx3,
              hdiv, hmod, he', hr', dif_pos he, ↓reduceIte]
            change (if r - 1 < r0 then (0 : Fin 3) else 1) = (if r ≤ r0 then 0 else 1)
            have hiff : r - 1 < r0 ↔ r ≤ r0 := by omega
            simp only [hiff]
        | ⟨4, _⟩ =>
          simp only [stepVertex, vNode] at hx
          have hlt_qt : pr.1 * t + r < q * t := by nlinarith [hspec.1]
          have hdiv : (pr.1 * t + r) / t = pr.1 := by
            rw [mul_comm pr.1 t, Nat.mul_add_div (by omega : 0 < t), Nat.div_eq_of_lt hr_lt, Nat.add_zero]
          have hmod : (pr.1 * t + r) % t = r := by rw [mul_comm pr.1 t, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
          simp only [col, stepEval, hx, dif_pos hlt_qt, hdiv, hmod]; rfl
        | ⟨5, _⟩ =>
          simp only [stepVertex, vNode] at hx
          have hlt_qt : pr.2 * t + r < q * t := by nlinarith [hspec.2.1]
          have hdiv : (pr.2 * t + r) / t = pr.2 := by
            rw [mul_comm pr.2 t, Nat.mul_add_div (by omega : 0 < t), Nat.div_eq_of_lt hr_lt, Nat.add_zero]
          have hmod : (pr.2 * t + r) % t = r := by rw [mul_comm pr.2 t, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
          simp only [col, stepEval, hx, dif_pos hlt_qt, hdiv, hmod]; rfl
        | ⟨6, _⟩ =>
          simp only [stepVertex, sNode] at hx
          have hr1_ne0 : r + 1 ≠ 0 := by omega
          by_cases hrt' : r + 1 = t
          · rw [if_neg hr1_ne0, if_pos hrt'] at hx
            dsimp only [palNode] at hx
            have hnotlt : ¬ r < r0 := by omega
            simp only [col, stepEval, hx, dif_neg (by omega : ¬ q * t + 1 < q * t),
              dif_pos (by omega : q * t + 1 < q * t + 3), s_out, hnotlt, ↓reduceIte]
            exact Fin.ext (by show q * t + 1 - q * t = 1; omega)
          · simp only [hr1_ne0, hrt', ↓reduceIte, Nat.add_sub_cancel] at hx
            have h3 := hblk_lt_N r hr_lt 0 (by omega)
            have hx3 : x.val < q * t + 3 + q * (q - 1) * t * 16 := by rw [hx]; omega
            have h1 : ¬ x.val < q * t := by rw [hx]; unfold blkBase; omega
            have h2 : ¬ x.val < q * t + 3 := by rw [hx]; unfold blkBase; omega
            have hdiv : (x.val - (q * t + 3)) / 16 = e * t + r := by rw [hx]; unfold blkBase; omega
            have hmod : (x.val - (q * t + 3)) % 16 = 0 := by rw [hx]; unfold blkBase; omega
            have he' : (e * t + r) / t = e := by
              rw [mul_comm e t, Nat.mul_add_div (by omega : 0 < t), Nat.div_eq_of_lt hr_lt, Nat.add_zero]
            have hr' : (e * t + r) % t = r := by rw [mul_comm e t, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
            simp only [col, stepEval, dif_neg h1, dif_neg h2, dif_pos hx3,
              hdiv, hmod, he', hr', dif_pos he, ↓reduceIte]; rfl
        | ⟨k + 7, hk⟩ =>
          simp only [stepVertex, intNode] at hx
          have hk15 : k < 15 := by omega
          have h3 := hblk_lt_N r hr_lt (1 + k) (by omega)
          have hx3 : x.val < q * t + 3 + q * (q - 1) * t * 16 := by rw [hx]; omega
          have h1 : ¬ x.val < q * t := by rw [hx]; unfold blkBase; omega
          have h2 : ¬ x.val < q * t + 3 := by rw [hx]; unfold blkBase; omega
          have hdiv : (x.val - (q * t + 3)) / 16 = e * t + r := by rw [hx]; unfold blkBase; omega
          have hmod : (x.val - (q * t + 3)) % 16 = 1 + k := by rw [hx]; unfold blkBase; omega
          have hmod_ne : (1 + k : ℕ) ≠ 0 := by omega
          have hsub1 : (1 + k) - 1 = k := by omega
          have he' : (e * t + r) / t = e := by
            rw [mul_comm e t, Nat.mul_add_div (by omega : 0 < t), Nat.div_eq_of_lt hr_lt, Nat.add_zero]
          have hr' : (e * t + r) % t = r := by rw [mul_comm e t, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
          simp only [col, stepEval, dif_neg h1, dif_neg h2, dif_pos hx3,
            hdiv, hmod, hmod_ne, hsub1, he', hr', dif_pos he, ↓reduceIte]
          rfl
      rcases hpmatch with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [hcol_sv p.1 i ha.symm, hcol_sv p.2 j hb.symm]; exact hval_ok
      · rw [hcol_sv p.2 i hb.symm, hcol_sv p.1 j ha.symm]; exact Ne.symm hval_ok

private def liftVal (t q : ℕ) (ht : 2 ≤ t) (hq : 2 ≤ q) (π : Equiv.Perm (Fin q)) (x : ℕ) : ℕ :=
  if hx1 : x < q * t then
    vNode t (π ⟨x / t, (Nat.div_lt_iff_lt_mul (by omega : 0 < t)).mpr hx1⟩).val (x % t)
  else if hx2 : q * t + 3 ≤ x ∧ x < q * t + 3 + q * (q - 1) * t * 16 then
    let rel := x - (q * t + 3)
    let idx := rel / 16
    let off := rel % 16
    let e := idx / t
    let r := idx % t
    have he : e < q * (q - 1) := by
      have hidx : idx < q * (q - 1) * t := by omega
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < t)).mpr hidx
    have hspec := opDecode_spec hq he
    let u' := π ⟨(opDecode q e).1, hspec.1⟩
    let v' := π ⟨(opDecode q e).2, hspec.2.1⟩
    blkBase q t (opIdx q u'.val v'.val) r + off
  else x

private lemma liftVal_vNode (t q : ℕ) (ht : 2 ≤ t) (hq : 2 ≤ q) (π : Equiv.Perm (Fin q))
    (u : Fin q) {r : ℕ} (hr : r < t) :
    liftVal t q ht hq π (vNode t u.val r) = vNode t (π u).val r := by
  have hlt : vNode t u.val r < q * t := by unfold vNode; nlinarith [u.isLt]
  have hdiv : (u.val * t + r) / t = u.val := by
    rw [mul_comm u.val t, Nat.mul_add_div (by omega : 0 < t), Nat.div_eq_of_lt hr, Nat.add_zero]
  have hmod : (u.val * t + r) % t = r := by rw [mul_comm u.val t, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  unfold liftVal
  rw [dif_pos hlt]
  simp only [vNode, hdiv, hmod, Fin.eta]

private lemma liftVal_pal (t q : ℕ) (ht : 2 ≤ t) (hq : 2 ≤ q) (π : Equiv.Perm (Fin q))
    {c : ℕ} (hc : c < 3) :
    liftVal t q ht hq π (palNode q t c) = palNode q t c := by
  unfold liftVal palNode
  rw [dif_neg (by omega), dif_neg (by omega)]

private lemma liftVal_blk (t q : ℕ) (ht : 2 ≤ t) (hq : 2 ≤ q) (π : Equiv.Perm (Fin q))
    {u v : Fin q} (hne : u ≠ v) {r off : ℕ} (hr : r < t) (hoff : off < 16) :
    liftVal t q ht hq π (blkBase q t (opIdx q u.val v.val) r + off) =
      blkBase q t (opIdx q (π u).val (π v).val) r + off := by
  set e := opIdx q u.val v.val
  have huv_ne : u.val ≠ v.val := Fin.val_ne_of_ne hne
  have he : e < q * (q - 1) := opIdx_lt u.isLt v.isLt huv_ne
  have hlt_blk : blkBase q t e r + off < q * t + 3 + q * (q - 1) * t * 16 := by
    unfold blkBase
    have : e * t + r + 1 ≤ q * (q - 1) * t := by
      have : (e + 1) * t ≤ q * (q - 1) * t := Nat.mul_le_mul_right t (by omega)
      nlinarith
    omega
  have hnot1 : ¬ blkBase q t e r + off < q * t := by unfold blkBase; omega
  have hcond2 : q * t + 3 ≤ blkBase q t e r + off ∧
      blkBase q t e r + off < q * t + 3 + q * (q - 1) * t * 16 := ⟨by unfold blkBase; omega, hlt_blk⟩
  have hdiv16 : (blkBase q t e r + off - (q * t + 3)) / 16 = e * t + r := by unfold blkBase; omega
  have hmod16 : (blkBase q t e r + off - (q * t + 3)) % 16 = off := by unfold blkBase; omega
  have he_eq : (e * t + r) / t = e := by
    rw [mul_comm e t, Nat.mul_add_div (by omega : 0 < t), Nat.div_eq_of_lt hr, Nat.add_zero]
  have hr_eq : (e * t + r) % t = r := by rw [mul_comm e t, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hdec : opDecode q e = (u.val, v.val) := opDecode_opIdx u.isLt v.isLt huv_ne
  unfold liftVal
  rw [dif_neg hnot1, dif_pos hcond2]
  simp only [hdiv16, hmod16, he_eq, hr_eq, hdec, Fin.eta]

private lemma liftVal_lt (t q N : ℕ) (ht : 2 ≤ t) (hq : 2 ≤ q)
    (hB : q * t + 3 + q * (q - 1) * t * 16 ≤ N) (π : Equiv.Perm (Fin q))
    {x : ℕ} (hx : x < N) : liftVal t q ht hq π x < N := by
  unfold liftVal
  split_ifs with hx1 hx2
  · unfold vNode
    have hdiv_lt : x / t < q := (Nat.div_lt_iff_lt_mul (by omega : 0 < t)).mpr hx1
    have h1 : (π ⟨x / t, hdiv_lt⟩).val * t + x % t < q * t := by
      have hmod : x % t < t := Nat.mod_lt x (by omega)
      nlinarith [(π ⟨x / t, hdiv_lt⟩).isLt]
    omega
  · unfold blkBase
    set rel := x - (q * t + 3)
    set idx := rel / 16
    set off := rel % 16
    set e := idx / t
    set r := idx % t
    have he : e < q * (q - 1) := (Nat.div_lt_iff_lt_mul (by omega : 0 < t)).mpr (by omega)
    have hspec := opDecode_spec hq he
    let u' := π ⟨(opDecode q e).1, hspec.1⟩
    let v' := π ⟨(opDecode q e).2, hspec.2.1⟩
    have huv' : u'.val ≠ v'.val := by
      intro h; have := π.injective (Fin.ext h)
      exact hspec.2.2.1 (congrArg Fin.val this)
    have he' : opIdx q u'.val v'.val < q * (q - 1) := opIdx_lt u'.isLt v'.isLt huv'
    have hr' : r < t := Nat.mod_lt idx (by omega)
    have hoff' : off < 16 := Nat.mod_lt rel (by omega)
    have hle : opIdx q u'.val v'.val * t + r + 1 ≤ q * (q - 1) * t := by
      have : (opIdx q u'.val v'.val + 1) * t ≤ q * (q - 1) * t := Nat.mul_le_mul_right t (by omega)
      nlinarith
    have hle16 : (opIdx q u'.val v'.val * t + r) * 16 + off < q * (q - 1) * t * 16 := by nlinarith
    change q * t + 3 + (opIdx q u'.val v'.val * t + r) * 16 + off < N
    omega
  · exact hx

private lemma liftVal_comp (t q : ℕ) (ht : 2 ≤ t) (hq : 2 ≤ q)
    (π1 π2 : Equiv.Perm (Fin q)) (x : ℕ) :
    liftVal t q ht hq π1 (liftVal t q ht hq π2 x) = liftVal t q ht hq (π1 * π2) x := by
  by_cases hx1 : x < q * t
  · have hdiv : x = vNode t (x / t) (x % t) := by
      unfold vNode; have := Nat.div_add_mod x t; rw [mul_comm]; exact this.symm
    let u : Fin q := ⟨x / t, (Nat.div_lt_iff_lt_mul (by omega : 0 < t)).mpr hx1⟩
    have hr : x % t < t := Nat.mod_lt x (by omega)
    rw [hdiv, liftVal_vNode t q ht hq π2 u hr, liftVal_vNode t q ht hq π1 (π2 u) hr,
        liftVal_vNode t q ht hq (π1 * π2) u hr]
    rfl
  · by_cases hx2 : q * t + 3 ≤ x ∧ x < q * t + 3 + q * (q - 1) * t * 16
    · set rel := x - (q * t + 3)
      set idx := rel / 16
      set off := rel % 16
      set e := idx / t
      set r := idx % t
      have he : e < q * (q - 1) := (Nat.div_lt_iff_lt_mul (by omega : 0 < t)).mpr (by omega)
      have hspec := opDecode_spec hq he
      let u : Fin q := ⟨(opDecode q e).1, hspec.1⟩
      let v : Fin q := ⟨(opDecode q e).2, hspec.2.1⟩
      have hne : u ≠ v := fun h => hspec.2.2.1 (congrArg Fin.val h)
      have hr : r < t := Nat.mod_lt idx (by omega)
      have hoff : off < 16 := Nat.mod_lt rel (by omega)
      have hx_eq : x = blkBase q t (opIdx q u.val v.val) r + off := by
        unfold blkBase
        rw [hspec.2.2.2]
        have h1 : e * t + r = idx := by
          have := Nat.div_add_mod idx t; rw [mul_comm]; exact this
        have h2 : idx * 16 + off = rel := by
          have := Nat.div_add_mod rel 16; rw [mul_comm]; exact this
        rw [h1, Nat.add_assoc (q * t + 3), h2]; omega
      have hne2 : π2 u ≠ π2 v := fun h => hne (π2.injective h)
      rw [hx_eq, liftVal_blk t q ht hq π2 hne hr hoff, liftVal_blk t q ht hq π1 hne2 hr hoff,
          liftVal_blk t q ht hq (π1 * π2) hne hr hoff]
      rfl
    · have hfx : liftVal t q ht hq π2 x = x := by unfold liftVal; rw [dif_neg hx1, dif_neg hx2]
      have hfx1 : liftVal t q ht hq π1 x = x := by unfold liftVal; rw [dif_neg hx1, dif_neg hx2]
      have hfx12 : liftVal t q ht hq (π1 * π2) x = x := by unfold liftVal; rw [dif_neg hx1, dif_neg hx2]
      rw [hfx, hfx1, hfx12]

private lemma liftVal_one (t q : ℕ) (ht : 2 ≤ t) (hq : 2 ≤ q) (x : ℕ) :
    liftVal t q ht hq 1 x = x := by
  by_cases hx1 : x < q * t
  · have hdiv : x = vNode t (x / t) (x % t) := by
      unfold vNode; have := Nat.div_add_mod x t; rw [mul_comm]; exact this.symm
    let u : Fin q := ⟨x / t, (Nat.div_lt_iff_lt_mul (by omega : 0 < t)).mpr hx1⟩
    have hr : x % t < t := Nat.mod_lt x (by omega)
    conv_lhs => rw [hdiv]
    rw [liftVal_vNode t q ht hq 1 u hr]
    exact hdiv.symm
  · by_cases hx2 : q * t + 3 ≤ x ∧ x < q * t + 3 + q * (q - 1) * t * 16
    · set rel := x - (q * t + 3)
      set idx := rel / 16
      set off := rel % 16
      set e := idx / t
      set r := idx % t
      have he : e < q * (q - 1) := (Nat.div_lt_iff_lt_mul (by omega : 0 < t)).mpr (by omega)
      have hspec := opDecode_spec hq he
      let u : Fin q := ⟨(opDecode q e).1, hspec.1⟩
      let v : Fin q := ⟨(opDecode q e).2, hspec.2.1⟩
      have hne : u ≠ v := fun h => hspec.2.2.1 (congrArg Fin.val h)
      have hr : r < t := Nat.mod_lt idx (by omega)
      have hoff : off < 16 := Nat.mod_lt rel (by omega)
      have hx_eq : x = blkBase q t (opIdx q u.val v.val) r + off := by
        unfold blkBase
        rw [hspec.2.2.2]
        have h1 : e * t + r = idx := by have := Nat.div_add_mod idx t; rw [mul_comm]; exact this
        have h2 : idx * 16 + off = rel := by have := Nat.div_add_mod rel 16; rw [mul_comm]; exact this
        rw [h1, Nat.add_assoc (q * t + 3), h2]; omega
      conv_lhs => rw [hx_eq]
      rw [liftVal_blk t q ht hq 1 hne hr hoff]
      exact hx_eq.symm
    · unfold liftVal; rw [dif_neg hx1, dif_neg hx2]

private def liftPerm (t q N : ℕ) (ht : 2 ≤ t) (hq : 2 ≤ q)
    (hB : q * t + 3 + q * (q - 1) * t * 16 ≤ N) (π : Equiv.Perm (Fin q)) : Equiv.Perm (Fin N) where
  toFun x := ⟨liftVal t q ht hq π x.val, liftVal_lt t q N ht hq hB π x.isLt⟩
  invFun x := ⟨liftVal t q ht hq π⁻¹ x.val, liftVal_lt t q N ht hq hB π⁻¹ x.isLt⟩
  left_inv x := Fin.ext (by
    show liftVal t q ht hq π⁻¹ (liftVal t q ht hq π x.val) = x.val
    rw [liftVal_comp, inv_mul_cancel, liftVal_one])
  right_inv x := Fin.ext (by
    show liftVal t q ht hq π (liftVal t q ht hq π⁻¹ x.val) = x.val
    rw [liftVal_comp, mul_inv_cancel, liftVal_one])

private lemma liftVal_stepVertex (t q : ℕ) (ht : 2 ≤ t) (hq : 2 ≤ q) (π : Equiv.Perm (Fin q))
    {u v : Fin q} (hne : u ≠ v) {r : ℕ} (hr : r < t) (m : Fin 22) :
    liftVal t q ht hq π (stepVertex q t u.val v.val (opIdx q u.val v.val) r m) =
      stepVertex q t (π u).val (π v).val (opIdx q (π u).val (π v).val) r m := by
  match m with
  | ⟨0, _⟩ => exact liftVal_pal t q ht hq π (by omega)
  | ⟨1, _⟩ => exact liftVal_pal t q ht hq π (by omega)
  | ⟨2, _⟩ => exact liftVal_pal t q ht hq π (by omega)
  | ⟨3, _⟩ =>
      dsimp only [stepVertex, sNode]
      by_cases hr0 : r = 0
      · rw [if_pos hr0, if_pos hr0]; exact liftVal_pal t q ht hq π (by omega)
      · have hrt : r ≠ t := by omega
        rw [if_neg hr0, if_neg hr0, if_neg hrt, if_neg hrt]
        have h := liftVal_blk t q ht hq π hne (r := r - 1) (off := 0) (by omega) (by omega)
        simpa using h
  | ⟨4, _⟩ => exact liftVal_vNode t q ht hq π u hr
  | ⟨5, _⟩ => exact liftVal_vNode t q ht hq π v hr
  | ⟨6, _⟩ =>
      dsimp only [stepVertex, sNode]
      have hr1 : r + 1 ≠ 0 := by omega
      by_cases hrt : r + 1 = t
      · rw [if_neg hr1, if_neg hr1, if_pos hrt, if_pos hrt]; exact liftVal_pal t q ht hq π (by omega)
      · rw [if_neg hr1, if_neg hr1, if_neg hrt, if_neg hrt, Nat.add_sub_cancel]
        have h := liftVal_blk t q ht hq π hne (r := r) (off := 0) hr (by omega)
        simpa using h
  | ⟨k + 7, hk⟩ =>
      dsimp only [stepVertex, intNode]
      have h := liftVal_blk t q ht hq π hne (r := r) (off := 1 + k) hr (by omega)
      simpa [Nat.add_assoc] using h

private lemma edgeClassSym_lift_some (t q : ℕ) (ht : 2 ≤ t) (hq : 2 ≤ q) (π : Equiv.Perm (Fin q))
    {i j : ℕ} {val_ec : Option (Fin q × Fin q)}
    (hec : edgeClassSym t q i j = some val_ec) :
    edgeClassSym t q (liftVal t q ht hq π i) (liftVal t q ht hq π j) =
      some (val_ec.map (fun p => (π p.1, π p.2))) := by
  set a := min i j
  set b := max i j
  have h1 : edgeClass t q a b = some val_ec := hec
  unfold edgeClass at h1
  by_cases hpal : a < b ∧ q * t ≤ a ∧ b < q * t + 3
  · rw [if_pos hpal] at h1
    injection h1 with hval
    subst hval
    have ha_eq : a = palNode q t (a - q * t) := by unfold palNode; omega
    have hb_eq : b = palNode q t (b - q * t) := by unfold palNode; omega
    have hli : liftVal t q ht hq π i = i := by
      rcases min_choice i j with hmin | hmin
      · have hia : i = a := hmin.symm
        have : i = palNode q t (i - q * t) := by unfold palNode; omega
        rw [this, liftVal_pal t q ht hq π (by omega)]
      · have hib : i = b := by omega
        have : i = palNode q t (i - q * t) := by unfold palNode; omega
        rw [this, liftVal_pal t q ht hq π (by omega)]
    have hlj : liftVal t q ht hq π j = j := by
      rcases min_choice i j with hmin | hmin
      · have hjb : j = b := by omega
        have : j = palNode q t (j - q * t) := by unfold palNode; omega
        rw [this, liftVal_pal t q ht hq π (by omega)]
      · have hja : j = a := hmin.symm
        have : j = palNode q t (j - q * t) := by unfold palNode; omega
        rw [this, liftVal_pal t q ht hq π (by omega)]
    unfold edgeClassSym edgeClass
    rw [hli, hlj]
    rw [if_pos hpal]
    rfl
  · rw [if_neg hpal] at h1
    by_cases hblk : a < b ∧ q * t + 3 ≤ b ∧ b < q * t + 3 + q * (q - 1) * t * 16 ∧ 2 ≤ t ∧ 2 ≤ q
    swap
    · rw [dif_neg hblk] at h1; cases h1
    rw [dif_pos hblk] at h1
    set idx := (b - (q * t + 3)) / 16
    set e := idx / t
    set r := idx % t
    by_cases he : e < q * (q - 1)
    swap
    · rw [dif_neg he] at h1; cases h1
    rw [dif_pos he] at h1
    set pr := opDecode q e
    have hspec := opDecode_spec hq he
    let u : Fin q := ⟨pr.1, hspec.1⟩
    let v : Fin q := ⟨pr.2, hspec.2.1⟩
    have hne : u ≠ v := fun h => hspec.2.2.1 (congrArg Fin.val h)
    have hr : r < t := Nat.mod_lt idx (by omega)
    have he_op : opIdx q u.val v.val = e := hspec.2.2.2
    have hne' : π u ≠ π v := fun h => hne (π.injective h)
    by_cases hmatch : (r + 1 < t ∧ a = palNode q t 2 ∧ b = blkBase q t e r) ∨
        stepEdges.any (fun p =>
          let x1 := stepVertex q t pr.1 pr.2 e r p.1
          let x2 := stepVertex q t pr.1 pr.2 e r p.2
          decide ((x1 = a ∧ x2 = b) ∨ (x1 = b ∧ x2 = a))) = true
    swap
    · rw [if_neg hmatch] at h1; cases h1
    rw [if_pos hmatch] at h1
    injection h1 with hval
    subst hval
    have hpair_eq : ∀ (x y : ℕ), (x = a ∧ y = b) ∨ (x = b ∧ y = a) →
        (min (liftVal t q ht hq π i) (liftVal t q ht hq π j) =
          min (liftVal t q ht hq π x) (liftVal t q ht hq π y) ∧
         max (liftVal t q ht hq π i) (liftVal t q ht hq π j) =
          max (liftVal t q ht hq π x) (liftVal t q ht hq π y)) := by
      intro x y hxy
      rcases le_total i j with hij | hij
      · have ha : a = i := min_eq_left hij
        have hb : b = j := max_eq_right hij
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [ha, hb]; exact ⟨rfl, rfl⟩
        · rw [ha, hb, min_comm, max_comm]; exact ⟨rfl, rfl⟩
      · have ha : a = j := min_eq_right hij
        have hb : b = i := max_eq_left hij
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [ha, hb, min_comm, max_comm]; exact ⟨rfl, rfl⟩
        · rw [ha, hb]; exact ⟨rfl, rfl⟩
    rcases hmatch with ⟨hr1, ha_pal, hb_blk⟩ | hany
    · rcases hpair_eq (palNode q t 2) (blkBase q t e r) (Or.inl ⟨ha_pal.symm, hb_blk.symm⟩) with ⟨hmn, hmx⟩
      unfold edgeClassSym
      rw [hmn, hmx, liftVal_pal t q ht hq π (by omega), ← he_op]
      have hlb : liftVal t q ht hq π (blkBase q t (opIdx q u.val v.val) r) =
          blkBase q t (opIdx q (π u).val (π v).val) r := by
        simpa using liftVal_blk t q ht hq π hne (r := r) (off := 0) hr (by omega)
      rw [hlb]
      have hlt2 : palNode q t 2 ≤ blkBase q t (opIdx q (π u).val (π v).val) r := by
        unfold palNode blkBase; omega
      rw [min_eq_left hlt2, max_eq_right hlt2]
      exact edgeClass_sNode_pal2 t q ht hq hne' hr1
    · rw [List.any_eq_true] at hany
      rcases hany with ⟨p, hp, hpm⟩
      simp only [decide_eq_true_eq] at hpm
      rcases hpair_eq (stepVertex q t pr.1 pr.2 e r p.1) (stepVertex q t pr.1 pr.2 e r p.2) hpm with ⟨hmn, hmx⟩
      unfold edgeClassSym
      rw [hmn, hmx, ← he_op]
      rw [liftVal_stepVertex t q ht hq π hne hr p.1, liftVal_stepVertex t q ht hq π hne hr p.2]
      exact edgeClass_step_eq t q ht hq hne' hr hp

private lemma edgeClassSym_lift (t q : ℕ) (ht : 2 ≤ t) (hq : 2 ≤ q) (π : Equiv.Perm (Fin q))
    (i j : ℕ) :
    edgeClassSym t q (liftVal t q ht hq π i) (liftVal t q ht hq π j) =
      (edgeClassSym t q i j).map (Option.map (fun p => (π p.1, π p.2))) := by
  cases hec : edgeClassSym t q i j with
  | some v =>
      exact edgeClassSym_lift_some t q ht hq π hec
  | none =>
      simp only [Option.map_none]
      cases h2 : edgeClassSym t q (liftVal t q ht hq π i) (liftVal t q ht hq π j) with
      | none => rfl
      | some w =>
          have hback := edgeClassSym_lift_some t q ht hq π⁻¹ h2
          rw [liftVal_comp, liftVal_comp, inv_mul_cancel, liftVal_one, liftVal_one, hec] at hback
          cases hback

private noncomputable def projClique (t q N : ℕ) (A : Finset (Fin q)) :
    Fin (N * (N - 1) / 2) → Bool :=
  projVec t q N (fun u v => decide (u ∈ A ∧ v ∈ A))

private lemma actVec_projClique (t q N : ℕ) (ht : 2 ≤ t) (hq : 2 ≤ q)
    (hB : q * t + 3 + q * (q - 1) * t * 16 ≤ N)
    (π : Equiv.Perm (Fin q)) (A : Finset (Fin q)) :
    actVec (liftPerm t q N ht hq hB π) (projClique t q N A) =
      projClique t q N (A.image π) := by
  let P := liftPerm t q N ht hq hB π
  funext e
  rcases pairIdx_surj e.isLt with ⟨a, b, hab, he⟩
  have hne : a ≠ b := fun h => by rw [h] at hab; omega
  let i := P.symm a
  let j := P.symm b
  have hij : i ≠ j := fun h => hne (P.symm.injective h)
  have h1 : P i = a := Equiv.apply_symm_apply _ _
  have h2 : P j = b := Equiv.apply_symm_apply _ _
  have heq : e = ⟨pairIdx (P i).val (P j).val,
      pairIdx_lt_ne (fun h => hij (P.injective (Fin.ext h))) (P i).isLt (P j).isLt⟩ :=
    Fin.ext (by show e.val = pairIdx (P i).val (P j).val; rw [h1, h2]; exact he.symm)
  rw [heq, actVec_pair P (projClique t q N A) hij]
  unfold projClique projVec
  dsimp only
  have hec_at : ∀ (x y : Fin N) (hxy : x ≠ y) (hlt' : pairIdx x.val y.val < N * (N - 1) / 2),
      edgeClass t q (pairDecode hlt').1.val (pairDecode hlt').2.val = edgeClassSym t q x.val y.val := by
    intro x y hxy hlt'
    unfold edgeClassSym
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with h | h
    · rw [pairDecode_eq h hlt', min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]
    · have hdec : pairDecode hlt' = (y, x) := by
        have hspec := pairDecode_spec hlt'
        rcases pairIdx_inj hspec.1 h (hspec.2.trans (pairIdx_comm _ _)) with ⟨ha', hb'⟩
        exact Prod.ext (Fin.ext ha') (Fin.ext hb')
      rw [hdec, min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]
  rw [hec_at i j hij _, hec_at (P i) (P j) (fun h => hij (P.injective h)) _]
  have hPi : (P i).val = liftVal t q ht hq π i.val := rfl
  have hPj : (P j).val = liftVal t q ht hq π j.val := rfl
  rw [hPi, hPj, edgeClassSym_lift t q ht hq π i.val j.val]
  cases edgeClassSym t q i.val j.val with
  | none => rfl
  | some opt =>
      cases opt with
      | none => rfl
      | some p =>
          dsimp only [Option.map]
          rw [decide_eq_decide]
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨h1', h2'⟩; exact ⟨⟨p.1, h1', rfl⟩, ⟨p.2, h2', rfl⟩⟩
          · rintro ⟨⟨u', hu', hu''⟩, ⟨v', hv', hv''⟩⟩
            rw [← π.injective hu'', ← π.injective hv'']; exact ⟨hu', hv'⟩

private def qActFun {q : ℕ} (π : Equiv.Perm (Fin q)) (f : Finset (Fin q) → Bool) :
    Finset (Fin q) → Bool :=
  fun A => f (A.image π.symm)

private lemma qActFun_one {q : ℕ} (f : Finset (Fin q) → Bool) : qActFun 1 f = f := by
  funext A
  simp only [qActFun]
  have : A.image (1 : Equiv.Perm (Fin q)).symm = A := by
    ext x
    simp only [Finset.mem_image]
    exact ⟨fun ⟨y, hy, h⟩ => by simpa using h ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  rw [this]

private lemma qActFun_mul {q : ℕ} (π1 π2 : Equiv.Perm (Fin q)) (f : Finset (Fin q) → Bool) :
    qActFun (π1 * π2) f = qActFun π1 (qActFun π2 f) := by
  funext A
  simp only [qActFun, Finset.image_image]
  rfl

end PEqualNP.Outside.L_clb_802

theorem PEqualNP.Outside.L_clb_802 :
∃ g : ℕ, ∀ (t q N : ℕ),
  let n := N * (N - 1) / 2
  let op := fun (D : PEqualNP.CircuitLowerBounds.Circuit) (w : ℕ) => (D.gates.map PEqualNP.CircuitLowerBounds.Gate.op).getD (w - n) PEqualNP.CircuitLowerBounds.GateOp.and
  let rd := fun (D : PEqualNP.CircuitLowerBounds.Circuit) (w : ℕ) => (D.gates.map PEqualNP.CircuitLowerBounds.Gate.inputs).getD (w - n) []
  let Earlier := fun (D : PEqualNP.CircuitLowerBounds.Circuit) => ∀ w : ℕ, n ≤ w → w < n + D.gates.length → ∀ r ∈ rd D w, r < w
  let Plain := fun (D : PEqualNP.CircuitLowerBounds.Circuit) => ∀ w : ℕ, n ≤ w → w < n + D.gates.length → op D w ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or, PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧ (op D w = PEqualNP.CircuitLowerBounds.GateOp.not → (rd D w).length = 1)
  let Sym := fun (D : PEqualNP.CircuitLowerBounds.Circuit) (π : Equiv.Perm (Fin N)) => ∃ σ : ℕ → ℕ,
    (∀ i j : Fin N, i < j → σ (PEqualNP.UniformTemplate.pairIdx (i : ℕ) (j : ℕ)) = PEqualNP.UniformTemplate.pairIdx ((π i : Fin N) : ℕ) ((π j : Fin N) : ℕ)) ∧
    (∀ w : ℕ, n ≤ w → w < n + D.gates.length → n ≤ σ w ∧ σ w < n + D.gates.length ∧ op D (σ w) = op D w ∧
      (rd D (σ w)).toFinset = (rd D w).toFinset.image σ) ∧
    (∀ w w' : ℕ, w < n + D.gates.length → w' < n + D.gates.length → σ w = σ w' → w = w') ∧
    σ D.output = D.output
  let edge := fun (y : Fin n → Bool) (i j : Fin N) => (List.ofFn y).getD (PEqualNP.UniformTemplate.pairIdx (i : ℕ) (j : ℕ)) false
  ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
    2 ≤ t → 2 * 3 ^ t + 1 ≤ q → q * t + q * (q - 1) / 2 * t * g ≤ N →
    Earlier C → Plain C → (∀ π : Equiv.Perm (Fin N), Sym C π) →
    (∀ y : Fin n → Bool, C.eval (List.ofFn y) = true ↔
      ∃ col : Fin N → Fin 3, ∀ i j : Fin N, i < j → edge y i j = true → col i ≠ col j) →
    2 ^ (3 ^ t / 4 + 1) ≤ C.size + 1 := by
  classical
  refine ⟨34, ?_⟩
  intro t q N n op rd Earlier Plain Sym edge C ht hq hN hEar hPl hSym hCol
  by_contra hlt_size
  have hs_lt : C.size < 2 ^ (3 ^ t / 4 + 1) := by omega
  have h3t_ge9 : 9 ≤ 3 ^ t := by
    have : 3 ^ 2 ≤ 3 ^ t := Nat.pow_le_pow_right (by norm_num) ht
    omega
  have hq4 : 4 ≤ q := by omega
  have hB : q * t + 3 + q * (q - 1) * t * 16 ≤ N :=
    PEqualNP.Outside.L_clb_802.budget_34_le ht hq4 hN
  have hC_pos : 1 ≤ C.size := by
    by_contra h0
    have hgates0 : C.gates = [] := List.eq_nil_of_length_eq_zero (by simp only [Circuit.size] at h0; omega)
    let y0 : Fin n → Bool := fun _ => false
    have h0_true : C.eval (List.ofFn y0) = true := (hCol y0).mpr ⟨fun _ => 0, by
      intro i j hij hedge
      dsimp only [edge] at hedge
      have hlt : PEqualNP.UniformTemplate.pairIdx i.val j.val < n :=
        PEqualNP.Outside.L_clb_802.pairIdx_lt hij j.isLt
      rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_ofFn] at hedge
      cases hedge⟩
    have h0_false : C.eval (List.ofFn y0) = false := by
      simp only [Circuit.eval, Circuit.wires, hgates0, List.foldl_nil]
      by_cases hlt : C.output < n
      · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_ofFn]
      · rw [List.getD_eq_default _ _ (by simp; omega)]
    rw [h0_false] at h0_true; cases h0_true

  let val : ℕ → (Fin n → Bool) → Bool := fun w y => (C.wires (List.ofFn y)).getD w false
  have hop_eq : ∀ (w : ℕ) (hnw : n ≤ w) (hw : w < n + C.gates.length),
      op C w = (C.gates[w - n]'(by omega)).op := by
    intro w hnw hw
    dsimp only [op]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
  have hrd_eq : ∀ (w : ℕ) (hnw : n ≤ w) (hw : w < n + C.gates.length),
      rd C w = (C.gates[w - n]'(by omega)).inputs := by
    intro w hnw hw
    dsimp only [rd]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
  have hval_input : ∀ (w : ℕ) (hw : w < n) (y : Fin n → Bool), val w y = y ⟨w, hw⟩ := by
    intro w hw y
    simp only [val, Circuit.wires]
    rw [PEqualNP.Outside.L_clb_802.wires_getD_lt C.gates (List.ofFn y) w (by simp [hw])]
    rw [List.getD_eq_getElem _ _ (by simp [hw]), List.getElem_ofFn]
  have hval_gate : ∀ (w : ℕ) (hnw : n ≤ w) (hw : w < n + C.gates.length) (y : Fin n → Bool),
      val w y = (op C w).eval ((rd C w).map (fun r => val r y)) := by
    intro w hnw hw y
    have hacyc : ∀ a ∈ C.gates[w - n].inputs, a < (List.ofFn y).length + (w - n) := by
      intro a ha
      rw [List.length_ofFn]
      have := hEar w hnw hw a (by rwa [hrd_eq w hnw hw])
      omega
    have hgv := PEqualNP.Outside.L_clb_802.wires_gate_val C.gates (List.ofFn y) (w - n) (by omega) hacyc
    have hidx_eq : (List.ofFn y).length + (w - n) = w := by rw [List.length_ofFn]; omega
    rw [hidx_eq] at hgv
    rw [hop_eq w hnw hw, hrd_eq w hnw hw]
    exact hgv

  have hsym_val : ∀ (π : Equiv.Perm (Fin N)) (σ : ℕ → ℕ),
      (∀ i j : Fin N, i < j → σ (pairIdx i.val j.val) = pairIdx (π i).val (π j).val) →
      (∀ w : ℕ, n ≤ w → w < n + C.gates.length → n ≤ σ w ∧ σ w < n + C.gates.length ∧
        op C (σ w) = op C w ∧ (rd C (σ w)).toFinset = (rd C w).toFinset.image σ) →
      ∀ (w : ℕ), w < n + C.gates.length → ∀ (y : Fin n → Bool),
        val (σ w) (PEqualNP.Outside.L_clb_802.actVec π y) = val w y := by
    intro π σ hσ_in hσ_gt w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
        intro hw y
        by_cases hlt : w < n
        · rcases PEqualNP.Outside.L_clb_802.pairIdx_surj hlt with ⟨u, v, huv, heq⟩
          have huv_lt : u < v := huv
          have hσw : σ w = pairIdx (π u).val (π v).val := by rw [← heq]; exact hσ_in u v huv_lt
          have hne : u ≠ v := fun h => by rw [h] at huv; omega
          have hσw_lt : σ w < n := by
            rw [hσw]
            exact PEqualNP.Outside.L_clb_802.pairIdx_lt_ne (fun h => hne (π.injective (Fin.ext h)))
              (π u).isLt (π v).isLt
          rw [hval_input (σ w) hσw_lt, hval_input w hlt]
          have h1 : (⟨σ w, hσw_lt⟩ : Fin n) = ⟨pairIdx (π u).val (π v).val,
              PEqualNP.Outside.L_clb_802.pairIdx_lt_ne (fun h => hne (π.injective (Fin.ext h)))
                (π u).isLt (π v).isLt⟩ := Fin.ext hσw
          have h2 : (⟨w, hlt⟩ : Fin n) = ⟨pairIdx u.val v.val,
              PEqualNP.Outside.L_clb_802.pairIdx_lt_ne (Fin.val_ne_of_ne hne) u.isLt v.isLt⟩ :=
            Fin.ext heq.symm
          rw [h1, h2]
          exact PEqualNP.Outside.L_clb_802.actVec_pair π y hne
        · have hnw : n ≤ w := by omega
          rcases hσ_gt w hnw hw with ⟨hσn, hσlt, hσop, hσrd⟩
          rw [hval_gate (σ w) hσn hσlt, hval_gate w hnw hw, hσop]
          have hpl := hPl w hnw hw
          have hop_mem := hpl.1
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop_mem
          rcases hop_mem with hop_and | hop_or | hop_not
          · rw [hop_and, Bool.eq_iff_iff]
            simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq,
              forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
            constructor
            · intro h r hr
              have hσr : σ r ∈ rd C (σ w) := by
                rw [← List.mem_toFinset, hσrd]
                exact Finset.mem_image_of_mem σ (List.mem_toFinset.mpr hr)
              have hrlt : r < w := hEar w hnw hw r hr
              have hres := h (σ r) hσr
              rwa [ih r hrlt (by omega) y] at hres
            · intro h r' hr'
              have hmem : r' ∈ (rd C w).toFinset.image σ := by
                rw [← hσrd]; exact List.mem_toFinset.mpr hr'
              rcases Finset.mem_image.mp hmem with ⟨r, hr, rfl⟩
              have hr'l : r ∈ rd C w := List.mem_toFinset.mp hr
              have hrlt : r < w := hEar w hnw hw r hr'l
              rw [ih r hrlt (by omega) y]; exact h r hr'l
          · rw [hop_or, Bool.eq_iff_iff]
            simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
            constructor
            · rintro ⟨_, ⟨r', hr', rfl⟩, htrue⟩
              have hmem : r' ∈ (rd C w).toFinset.image σ := by
                rw [← hσrd]; exact List.mem_toFinset.mpr hr'
              rcases Finset.mem_image.mp hmem with ⟨r, hr, rfl⟩
              have hr'l : r ∈ rd C w := List.mem_toFinset.mp hr
              have hrlt : r < w := hEar w hnw hw r hr'l
              rw [ih r hrlt (by omega) y] at htrue
              exact ⟨val r y, ⟨r, hr'l, rfl⟩, htrue⟩
            · rintro ⟨_, ⟨r, hr, rfl⟩, htrue⟩
              have hσr : σ r ∈ rd C (σ w) := by
                rw [← List.mem_toFinset, hσrd]
                exact Finset.mem_image_of_mem σ (List.mem_toFinset.mpr hr)
              have hrlt : r < w := hEar w hnw hw r hr
              exact ⟨val (σ r) (PEqualNP.Outside.L_clb_802.actVec π y), ⟨σ r, hσr, rfl⟩,
                by rw [ih r hrlt (by omega) y]; exact htrue⟩
          · have hlen1 : (rd C w).length = 1 := hpl.2 hop_not
            have hlen2 : (rd C (σ w)).length = 1 := (hPl (σ w) hσn hσlt).2 (by rw [hσop, hop_not])
            rcases List.length_eq_one_iff.mp hlen1 with ⟨r1, hr1⟩
            rcases List.length_eq_one_iff.mp hlen2 with ⟨r2, hr2⟩
            have hr2_eq : r2 = σ r1 := by
              have hmem : r2 ∈ ({σ r1} : Finset ℕ) := by
                have : (rd C (σ w)).toFinset = {r2} := by rw [hr2]; simp
                have h2 : (rd C w).toFinset.image σ = {σ r1} := by rw [hr1]; simp
                rw [← h2, ← hσrd, this]; exact Finset.mem_singleton_self r2
              exact Finset.mem_singleton.mp hmem
            have hr1_lt : r1 < w := hEar w hnw hw r1 (by rw [hr1]; simp)
            rw [hop_not, hr1, hr2, hr2_eq]
            simp only [GateOp.eval, List.map_cons, List.map_nil, List.headD_cons]
            rw [ih r1 hr1_lt (by omega) y]

  let projClique : Finset (Fin q) → Fin n → Bool := PEqualNP.Outside.L_clb_802.projClique t q N
  let liftP : Equiv.Perm (Fin q) → Equiv.Perm (Fin N) :=
    PEqualNP.Outside.L_clb_802.liftPerm t q N ht (by omega) hB

  let b := max 2 (2 * Nat.log 2 C.size)
  have hb_ge2 : 2 ≤ b := le_max_left _ _
  have hlog_le : Nat.log 2 C.size ≤ 3 ^ t / 4 := by
    have hlt2 : Nat.log 2 C.size < 3 ^ t / 4 + 1 :=
      (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hs_lt
    omega
  have h2b_le : 2 * b ≤ 3 ^ t := by
    have hb_le : b ≤ 2 * (3 ^ t / 4) := max_le (by omega) (by omega)
    omega
  have h4b : 4 * b ≤ q - 1 := by omega

  have hgate_supp : ∀ w, n ≤ w → w < n + C.gates.length →
      ∃ S : Finset (Fin q), S.card ≤ b ∧
        ∀ π : Equiv.Perm (Fin q), (∀ x ∈ S, π x = x) → Equiv.Perm.sign π = 1 →
          PEqualNP.Outside.L_clb_802.qActFun π (fun B => val w (projClique B)) =
            (fun B => val w (projClique B)) := by
    intro w hnw hw
    let fw : Finset (Fin q) → Bool := fun B => val w (projClique B)
    let H : Subgroup (Equiv.Perm (Fin q)) :=
      { carrier := {π | PEqualNP.Outside.L_clb_802.qActFun π fw = fw}
        mul_mem' := fun {a b} ha hb => by
          show PEqualNP.Outside.L_clb_802.qActFun (a * b) fw = fw
          rw [PEqualNP.Outside.L_clb_802.qActFun_mul, hb, ha]
        one_mem' := PEqualNP.Outside.L_clb_802.qActFun_one fw
        inv_mem' := fun {a} ha => by
          show PEqualNP.Outside.L_clb_802.qActFun a⁻¹ fw = fw
          have h1 := congrArg (PEqualNP.Outside.L_clb_802.qActFun a⁻¹) ha
          rw [← PEqualNP.Outside.L_clb_802.qActFun_mul, inv_mul_cancel,
              PEqualNP.Outside.L_clb_802.qActFun_one] at h1
          exact h1.symm }
    have hidx : ∀ (T : Finset (Equiv.Perm (Fin q))),
        (∀ g ∈ T, ∀ h ∈ T, g ≠ h → g⁻¹ * h ∉ H) → T.card ≤ C.size := by
      intro T hT
      have hinj : Set.InjOn (fun g => PEqualNP.Outside.L_clb_802.qActFun g fw) (T : Set _) := by
        intro g hg h hh heq
        dsimp only at heq
        by_contra hgh
        apply hT g hg h hh hgh
        show PEqualNP.Outside.L_clb_802.qActFun (g⁻¹ * h) fw = fw
        rw [PEqualNP.Outside.L_clb_802.qActFun_mul, ← heq, ← PEqualNP.Outside.L_clb_802.qActFun_mul,
            inv_mul_cancel, PEqualNP.Outside.L_clb_802.qActFun_one]
      have hsub : T.image (fun g => PEqualNP.Outside.L_clb_802.qActFun g fw) ⊆
          (Finset.Ico n (n + C.gates.length)).image (fun u B => val u (projClique B)) := by
        intro f hf
        rcases Finset.mem_image.mp hf with ⟨g, _, rfl⟩
        rcases hSym (liftP g) with ⟨σ, hσ_in, hσ_gt, _, _⟩
        have hσw := hσ_gt w hnw hw
        refine Finset.mem_image.mpr ⟨σ w, Finset.mem_Ico.mpr ⟨hσw.1, hσw.2.1⟩, ?_⟩
        funext B
        have h1 := hsym_val (liftP g) σ hσ_in hσ_gt w hw (projClique (B.image g.symm))
        have h2 : PEqualNP.Outside.L_clb_802.actVec (liftP g) (projClique (B.image g.symm)) = projClique B := by
          rw [PEqualNP.Outside.L_clb_802.actVec_projClique, Finset.image_image]
          have : (⇑g ∘ ⇑g.symm) = id := by funext x; simp
          rw [this, Finset.image_id]
        rw [h2] at h1
        exact h1
      calc T.card = (T.image (fun g => PEqualNP.Outside.L_clb_802.qActFun g fw)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((Finset.Ico n (n + C.gates.length)).image (fun u B => val u (projClique B))).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.Ico n (n + C.gates.length)).card := Finset.card_image_le
        _ = C.size := by rw [Nat.card_Ico]; simp [Circuit.size]
    rcases PEqualNP.Outside.L_clb_802.support_three_cycles hC_pos H hidx with ⟨S, hScard, h3⟩
    refine ⟨S, hScard.trans (le_max_right _ _), ?_⟩
    intro π hfix heven
    exact PEqualNP.Outside.L_clb_802.even_perm_mem_of_three_cycles S H h3 π hfix heven

  let suppOf : ∀ w, w < n + C.gates.length → Finset (Fin q) := fun w hw =>
    if hlt : w < n then
      let pr := PEqualNP.Outside.L_clb_802.pairDecode hlt
      match PEqualNP.Outside.L_clb_802.edgeClass t q pr.1.val pr.2.val with
      | some (some (u, v)) => {u, v}
      | _ => ∅
    else
      Classical.choose (hgate_supp w (by omega) hw)
  have hsupp_card : ∀ w hw, (suppOf w hw).card ≤ b := by
    intro w hw
    dsimp only [suppOf]
    split_ifs with hlt
    · cases PEqualNP.Outside.L_clb_802.edgeClass t q
        (PEqualNP.Outside.L_clb_802.pairDecode hlt).1.val
        (PEqualNP.Outside.L_clb_802.pairDecode hlt).2.val with
      | none => simp
      | some opt =>
          cases opt with
          | none => simp
          | some p => exact Finset.card_le_two.trans hb_ge2
    · exact (Classical.choose_spec (hgate_supp w (by omega) hw)).1
  have hsupp_inv : ∀ w hw (π : Equiv.Perm (Fin q)), (∀ x ∈ suppOf w hw, π x = x) →
      Equiv.Perm.sign π = 1 →
      ∀ B : Finset (Fin q), val w (projClique (B.image π.symm)) = val w (projClique B) := by
    intro w hw π hfix heven B
    by_cases hlt : w < n
    · rw [hval_input w hlt, hval_input w hlt]
      dsimp only [projClique, PEqualNP.Outside.L_clb_802.projClique, PEqualNP.Outside.L_clb_802.projVec]
      dsimp only [suppOf] at hfix
      rw [dif_pos hlt] at hfix
      cases hec : PEqualNP.Outside.L_clb_802.edgeClass t q
          (PEqualNP.Outside.L_clb_802.pairDecode hlt).1.val
          (PEqualNP.Outside.L_clb_802.pairDecode hlt).2.val with
      | none => rfl
      | some opt =>
          cases opt with
          | none => rfl
          | some p =>
              rw [hec] at hfix
              have hpu : π p.1 = p.1 := hfix p.1 (by simp)
              have hpv : π p.2 = p.2 := hfix p.2 (by simp)
              have hpu' : π.symm p.1 = p.1 := (Equiv.symm_apply_eq π).mpr hpu.symm
              have hpv' : π.symm p.2 = p.2 := (Equiv.symm_apply_eq π).mpr hpv.symm
              rw [decide_eq_decide]
              simp only [Finset.mem_image]
              constructor
              · rintro ⟨⟨a, ha, ha'⟩, ⟨b', hb, hb'⟩⟩
                have ha1 : a = p.1 := by have := congrArg π ha'; simp [hpu] at this; exact this
                have hb1 : b' = p.2 := by have := congrArg π hb'; simp [hpv] at this; exact this
                rw [ha1] at ha; rw [hb1] at hb; exact ⟨ha, hb⟩
              · rintro ⟨ha, hb⟩
                exact ⟨⟨p.1, ha, hpu'⟩, ⟨p.2, hb, hpv'⟩⟩
    · have hspec := (Classical.choose_spec (hgate_supp w (by omega) hw)).2 π (by
        intro x hx; apply hfix x; dsimp only [suppOf]; rw [dif_neg hlt]; exact hx) heven
      exact congrFun hspec B

  have hsame_card : ∀ (w : ℕ) (hw : w < n + C.gates.length) (A A' : Finset (Fin q)),
      2 * b ≤ A.card → A.card = A'.card → A ∩ suppOf w hw = A' ∩ suppOf w hw →
      val w (projClique A) = val w (projClique A') := by
    intro w hw A A' hA2b hceq hinter
    have hge2 : 2 ≤ (A \ suppOf w hw).card := by
      have h1 := Finset.card_sdiff_add_card_inter A (suppOf w hw)
      have h2 : (A ∩ suppOf w hw).card ≤ b := (Finset.card_le_card Finset.inter_subset_right).trans (hsupp_card w hw)
      omega
    rcases PEqualNP.Outside.L_clb_802.exists_even_perm_map_finset (suppOf w hw) A A' hceq hinter hge2 with
      ⟨π, hfix, heven, himg⟩
    have h1 := hsupp_inv w hw π hfix heven A'
    have h2 : A'.image π.symm = A := by
      rw [← himg, Finset.image_image]
      have : (⇑π.symm ∘ ⇑π) = id := by funext x; simp
      rw [this, Finset.image_id]
    rw [h2] at h1
    exact h1

  have hband : ∀ (w : ℕ) (hw : w < n + C.gates.length) (A A' : Finset (Fin q)),
      2 * b ≤ A.card → A.card ≤ q - 2 * b →
      2 * b ≤ A'.card → A'.card ≤ q - 2 * b →
      A ∩ suppOf w hw = A' ∩ suppOf w hw →
      val w (projClique A) = val w (projClique A') := by
    intro w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
        intro hw
        have hstep : ∀ (A : Finset (Fin q)) (z : Fin q),
            2 * b ≤ A.card → A.card + 1 ≤ q - 2 * b → z ∉ A → z ∉ suppOf w hw →
            val w (projClique A) = val w (projClique (insert z A)) := by
          intro A z hA_lo hA_hi hzA hzS
          let A' := insert z A
          have hA'_card : A'.card = A.card + 1 := Finset.card_insert_of_notMem hzA
          have hA'_inter : A' ∩ suppOf w hw = A ∩ suppOf w hw := by
            ext x; simp only [A', Finset.mem_inter, Finset.mem_insert]
            exact ⟨fun ⟨h1, h2⟩ => ⟨by rcases h1 with rfl | h; exact absurd h2 hzS; exact h, h2⟩,
              fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
          by_cases hlt : w < n
          · rw [hval_input w hlt, hval_input w hlt]
            dsimp only [projClique, PEqualNP.Outside.L_clb_802.projClique, PEqualNP.Outside.L_clb_802.projVec]
            dsimp only [suppOf] at hzS
            rw [dif_pos hlt] at hzS
            cases hec : PEqualNP.Outside.L_clb_802.edgeClass t q
                (PEqualNP.Outside.L_clb_802.pairDecode hlt).1.val
                (PEqualNP.Outside.L_clb_802.pairDecode hlt).2.val with
            | none => rfl
            | some opt =>
                cases opt with
                | none => rfl
                | some p =>
                    rw [hec] at hzS
                    have hzu : p.1 ≠ z := fun h => hzS (by simp [h])
                    have hzv : p.2 ≠ z := fun h => hzS (by simp [h])
                    simp [A', hzu, hzv]

          ·
            have hnw : n ≤ w := by omega
            have hpl := hPl w hnw hw
            have hop_mem := hpl.1
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop_mem

            have hex_add : ∀ (r : ℕ) (hr : r < n + C.gates.length),
                ∃ z' : Fin q, z' ∉ A ∧ z' ∉ suppOf w hw ∧ z' ∉ suppOf r hr := by
              intro r hr
              have hcard_u : (A ∪ (suppOf w hw ∪ suppOf r hr)).card < q := by
                calc (A ∪ (suppOf w hw ∪ suppOf r hr)).card
                    ≤ A.card + (suppOf w hw ∪ suppOf r hr).card := Finset.card_union_le _ _
                  _ ≤ A.card + ((suppOf w hw).card + (suppOf r hr).card) :=
                      Nat.add_le_add_left (Finset.card_union_le _ _) _
                  _ ≤ A.card + (b + b) := Nat.add_le_add_left (Nat.add_le_add (hsupp_card w hw) (hsupp_card r hr)) _
                  _ < q := by omega
              have hne : ((Finset.univ : Finset (Fin q)) \ (A ∪ (suppOf w hw ∪ suppOf r hr))).Nonempty := by
                apply Finset.card_pos.mp
                rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
                omega
              rcases hne with ⟨z', hz'⟩
              have hnot := (Finset.mem_sdiff.mp hz').2
              exact ⟨z', fun h => hnot (Finset.mem_union_left _ h),
                fun h => hnot (Finset.mem_union_right _ (Finset.mem_union_left _ h)),
                fun h => hnot (Finset.mem_union_right _ (Finset.mem_union_right _ h))⟩

            have hex_del : ∀ (r : ℕ) (hr : r < n + C.gates.length),
                ∃ y : Fin q, y ∈ A' ∧ y ∉ suppOf w hw ∧ y ∉ suppOf r hr := by
              intro r hr
              have hne : (A' \ (suppOf w hw ∪ suppOf r hr)).Nonempty := by
                apply Finset.card_pos.mp
                have h1 := Finset.card_sdiff_add_card_inter A' (suppOf w hw ∪ suppOf r hr)
                have h2 : (A' ∩ (suppOf w hw ∪ suppOf r hr)).card ≤ 2 * b := by
                  calc (A' ∩ (suppOf w hw ∪ suppOf r hr)).card
                      ≤ (suppOf w hw ∪ suppOf r hr).card := Finset.card_le_card Finset.inter_subset_right
                    _ ≤ (suppOf w hw).card + (suppOf r hr).card := Finset.card_union_le _ _
                    _ ≤ b + b := Nat.add_le_add (hsupp_card w hw) (hsupp_card r hr)
                    _ = 2 * b := by ring
                omega
              rcases hne with ⟨y, hy⟩
              rcases Finset.mem_sdiff.mp hy with ⟨hyA', hynot⟩
              exact ⟨y, hyA', fun h => hynot (Finset.mem_union_left _ h),
                fun h => hynot (Finset.mem_union_right _ h)⟩
            by_contra hdiff
            rcases hop_mem with hop_and | hop_or | hop_not
            ·
              have hval_and : ∀ y, val w y = true ↔ ∀ r ∈ rd C w, val r y = true := fun y => by
                rw [hval_gate w hnw hw y, hop_and]
                simp [GateOp.eval]
              cases hA_val : val w (projClique A)
              · have hA'_val : val w (projClique A') = true := by
                  cases h : val w (projClique A'); exact absurd (hA_val.trans h.symm) hdiff; rfl
                have hnot_all : ¬ ∀ r ∈ rd C w, val r (projClique A) = true := by
                  intro hall; rw [(hval_and _).mpr hall] at hA_val; cases hA_val
                push_neg at hnot_all
                rcases hnot_all with ⟨r, hr_mem, hr_ne⟩
                have hr_lt : r < w := hEar w hnw hw r hr_mem
                rcases hex_add r (by omega) with ⟨z', hz'A, hz'Sw, hz'Sr⟩
                let A'' := insert z' A
                have hA''_eq : val w (projClique A'') = true := by
                  rw [← hA'_val]
                  apply hsame_card w hw A'' A' (by rw [Finset.card_insert_of_notMem hz'A]; omega)
                    (by rw [Finset.card_insert_of_notMem hz'A, hA'_card])
                  rw [hA'_inter]; ext x; simp only [A'', Finset.mem_inter, Finset.mem_insert]
                  exact ⟨fun ⟨h1, h2⟩ => ⟨by rcases h1 with rfl | h; exact absurd h2 hz'Sw; exact h, h2⟩,
                    fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
                have hr_A'' : val r (projClique A'') = true :=
                  (hval_and _).mp hA''_eq r hr_mem
                have hr_eq := ih r hr_lt (by omega) A A'' hA_lo (by omega)
                  (by rw [Finset.card_insert_of_notMem hz'A]; omega)
                  (by rw [Finset.card_insert_of_notMem hz'A]; omega) (by
                    ext x; simp only [A'', Finset.mem_inter, Finset.mem_insert]
                    exact ⟨fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩,
                      fun ⟨h1, h2⟩ => ⟨by rcases h1 with rfl | h; exact absurd h2 hz'Sr; exact h, h2⟩⟩)
                exact hr_ne (hr_eq.trans hr_A'')
              · have hA'_val : val w (projClique A') = false := by
                  cases h : val w (projClique A'); rfl; exact absurd (hA_val.trans h.symm) hdiff
                have hnot_all : ¬ ∀ r ∈ rd C w, val r (projClique A') = true := by
                  intro hall; rw [(hval_and _).mpr hall] at hA'_val; cases hA'_val
                push_neg at hnot_all
                rcases hnot_all with ⟨r, hr_mem, hr_ne⟩
                have hr_lt : r < w := hEar w hnw hw r hr_mem
                rcases hex_del r (by omega) with ⟨y, hyA', hySw, hySr⟩
                let B := A'.erase y
                have hB_card : B.card = A.card := by rw [Finset.card_erase_of_mem hyA', hA'_card]; omega
                have hB_eq : val w (projClique B) = true := by
                  rw [← hA_val]
                  apply hsame_card w hw B A (by omega) hB_card
                  rw [← hA'_inter]; ext x; simp only [B, Finset.mem_inter, Finset.mem_erase]
                  exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩,
                    fun ⟨h1, h2⟩ => ⟨⟨fun heq => hySw (heq ▸ h2), h1⟩, h2⟩⟩
                have hr_B : val r (projClique B) = true :=
                  (hval_and _).mp hB_eq r hr_mem
                have hr_eq := ih r hr_lt (by omega) B A' (by omega) (by omega) (by omega) (by omega) (by
                  ext x; simp only [B, Finset.mem_inter, Finset.mem_erase]
                  exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩,
                    fun ⟨h1, h2⟩ => ⟨⟨fun heq => hySr (heq ▸ h2), h1⟩, h2⟩⟩)
                exact hr_ne (hr_eq.symm.trans hr_B)
            ·
              have hval_or : ∀ y, val w y = true ↔ ∃ r ∈ rd C w, val r y = true := fun y => by
                rw [hval_gate w hnw hw y, hop_or]
                simp [GateOp.eval]
              cases hA_val : val w (projClique A)
              · have hA'_val : val w (projClique A') = true := by
                  cases h : val w (projClique A'); exact absurd (hA_val.trans h.symm) hdiff; rfl
                rcases (hval_or _).mp hA'_val with ⟨r, hr_mem, hr_A'⟩
                have hr_lt : r < w := hEar w hnw hw r hr_mem
                rcases hex_del r (by omega) with ⟨y, hyA', hySw, hySr⟩
                let B := A'.erase y
                have hB_card : B.card = A.card := by rw [Finset.card_erase_of_mem hyA', hA'_card]; omega
                have hB_eq : val w (projClique B) = false := by
                  rw [← hA_val]
                  apply hsame_card w hw B A (by omega) hB_card
                  rw [← hA'_inter]; ext x; simp only [B, Finset.mem_inter, Finset.mem_erase]
                  exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩,
                    fun ⟨h1, h2⟩ => ⟨⟨fun heq => hySw (heq ▸ h2), h1⟩, h2⟩⟩
                have hr_eq := ih r hr_lt (by omega) B A' (by omega) (by omega) (by omega) (by omega) (by
                  ext x; simp only [B, Finset.mem_inter, Finset.mem_erase]
                  exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩,
                    fun ⟨h1, h2⟩ => ⟨⟨fun heq => hySr (heq ▸ h2), h1⟩, h2⟩⟩)
                have hB_true : val w (projClique B) = true :=
                  (hval_or _).mpr ⟨r, hr_mem, hr_eq.trans hr_A'⟩
                rw [hB_eq] at hB_true; cases hB_true
              · have hA'_val : val w (projClique A') = false := by
                  cases h : val w (projClique A'); rfl; exact absurd (hA_val.trans h.symm) hdiff
                rcases (hval_or _).mp hA_val with ⟨r, hr_mem, hr_A⟩
                have hr_lt : r < w := hEar w hnw hw r hr_mem
                rcases hex_add r (by omega) with ⟨z', hz'A, hz'Sw, hz'Sr⟩
                let A'' := insert z' A
                have hA''_eq : val w (projClique A'') = false := by
                  rw [← hA'_val]
                  apply hsame_card w hw A'' A' (by rw [Finset.card_insert_of_notMem hz'A]; omega)
                    (by rw [Finset.card_insert_of_notMem hz'A, hA'_card])
                  rw [hA'_inter]; ext x; simp only [A'', Finset.mem_inter, Finset.mem_insert]
                  exact ⟨fun ⟨h1, h2⟩ => ⟨by rcases h1 with rfl | h; exact absurd h2 hz'Sw; exact h, h2⟩,
                    fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
                have hr_eq := ih r hr_lt (by omega) A A'' hA_lo (by omega)
                  (by rw [Finset.card_insert_of_notMem hz'A]; omega)
                  (by rw [Finset.card_insert_of_notMem hz'A]; omega) (by
                    ext x; simp only [A'', Finset.mem_inter, Finset.mem_insert]
                    exact ⟨fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩,
                      fun ⟨h1, h2⟩ => ⟨by rcases h1 with rfl | h; exact absurd h2 hz'Sr; exact h, h2⟩⟩)
                have hA''_true : val w (projClique A'') = true :=
                  (hval_or _).mpr ⟨r, hr_mem, hr_eq.symm.trans hr_A⟩
                rw [hA''_eq] at hA''_true; cases hA''_true
            ·
              rcases List.length_eq_one_iff.mp (hpl.2 hop_not) with ⟨r, hr_eq_list⟩
              have hr_lt : r < w := hEar w hnw hw r (by rw [hr_eq_list]; simp)
              have hval_not : ∀ y, val w y = !(val r y) := fun y => by
                rw [hval_gate w hnw hw y, hop_not, hr_eq_list]; simp [GateOp.eval]
              rcases hex_add r (by omega) with ⟨z', hz'A, hz'Sw, hz'Sr⟩
              let A'' := insert z' A
              have hA''_eq : val w (projClique A'') =
                  val w (projClique A') := by
                apply hsame_card w hw A'' A' (by rw [Finset.card_insert_of_notMem hz'A]; omega)
                  (by rw [Finset.card_insert_of_notMem hz'A, hA'_card])
                rw [hA'_inter]; ext x; simp only [A'', Finset.mem_inter, Finset.mem_insert]
                exact ⟨fun ⟨h1, h2⟩ => ⟨by rcases h1 with rfl | h; exact absurd h2 hz'Sw; exact h, h2⟩,
                  fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
              have hr_eq := ih r hr_lt (by omega) A A'' hA_lo (by omega)
                (by rw [Finset.card_insert_of_notMem hz'A]; omega)
                (by rw [Finset.card_insert_of_notMem hz'A]; omega) (by
                  ext x; simp only [A'', Finset.mem_inter, Finset.mem_insert]
                  exact ⟨fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩,
                    fun ⟨h1, h2⟩ => ⟨by rcases h1 with rfl | h; exact absurd h2 hz'Sr; exact h, h2⟩⟩)
              apply hdiff
              rw [← hA''_eq, hval_not, hval_not, hr_eq]

        have hstep_le : ∀ (d : ℕ) (A A' : Finset (Fin q)),
            2 * b ≤ A.card → A.card ≤ q - 2 * b →
            2 * b ≤ A'.card → A'.card ≤ q - 2 * b →
            A'.card = A.card + d →
            A ∩ suppOf w hw = A' ∩ suppOf w hw →
            val w (projClique A) = val w (projClique A') := by
          intro d
          induction d with
          | zero =>
              intro A A' h1 _ _ _ hd hinter
              exact hsame_card w hw A A' h1 (by omega) hinter
          | succ d ihd =>
              intro A A' h1 h2 h3 h4 hd hinter

              have hne : ((Finset.univ : Finset (Fin q)) \ (A ∪ suppOf w hw)).Nonempty := by
                apply Finset.card_pos.mp
                rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
                have hle : (A ∪ suppOf w hw).card ≤ A.card + b :=
                  (Finset.card_union_le _ _).trans (Nat.add_le_add_left (hsupp_card w hw) _)
                omega
              rcases hne with ⟨z, hz⟩
              have hz_not := (Finset.mem_sdiff.mp hz).2
              have hzA : z ∉ A := fun h => hz_not (Finset.mem_union_left _ h)
              have hzS : z ∉ suppOf w hw := fun h => hz_not (Finset.mem_union_right _ h)
              have h1step := hstep A z h1 (by omega) hzA hzS
              have hrest := ihd (insert z A) A' (by rw [Finset.card_insert_of_notMem hzA]; omega)
                (by rw [Finset.card_insert_of_notMem hzA]; omega) h3 h4
                (by rw [Finset.card_insert_of_notMem hzA]; omega) (by
                  rw [← hinter]; ext x; simp only [Finset.mem_inter, Finset.mem_insert]
                  exact ⟨fun ⟨h1', h2'⟩ => ⟨by rcases h1' with rfl | h; exact absurd h2' hzS; exact h, h2'⟩,
                    fun ⟨h1', h2'⟩ => ⟨Or.inr h1', h2'⟩⟩)
              exact h1step.trans hrest
        intro A A' h1 h2 h3 h4 hinter
        by_cases hle : A.card ≤ A'.card
        · exact hstep_le (A'.card - A.card) A A' h1 h2 h3 h4 (by omega) hinter
        · exact (hstep_le (A.card - A'.card) A' A h3 h4 h1 h2 (by omega) hinter.symm).symm

  by_cases hout : C.output < n + C.gates.length
  · let R := (Finset.univ : Finset (Fin q)) \ suppOf C.output hout
    have hR_card : 3 ^ t + 1 ≤ R.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have := hsupp_card C.output hout; omega
    rcases Finset.exists_subset_card_eq (by omega : 3 ^ t ≤ R.card) with ⟨A, hAR, hAc⟩
    rcases Finset.exists_subset_card_eq hR_card with ⟨A', hA'R, hA'c⟩
    have hA_disj : A ∩ suppOf C.output hout = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      exact (Finset.mem_sdiff.mp (hAR (Finset.mem_inter.mp hx).1)).2 (Finset.mem_inter.mp hx).2
    have hA'_disj : A' ∩ suppOf C.output hout = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      exact (Finset.mem_sdiff.mp (hA'R (Finset.mem_inter.mp hx).1)).2 (Finset.mem_inter.mp hx).2
    have heq_out : C.eval (List.ofFn (projClique A)) = C.eval (List.ofFn (projClique A')) :=
      hband C.output hout A A' (by omega) (by omega) (by omega) (by omega) (by rw [hA_disj, hA'_disj])

    have hA_true : C.eval (List.ofFn (projClique A)) = true := by
      apply (hCol (projClique A)).mpr
      have hcard_eq : Fintype.card {x : Fin q // x ∈ A} = Fintype.card (Fin t → Fin 3) := by
        simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin]
        exact hAc
      let eqv : {x : Fin q // x ∈ A} ≃ (Fin t → Fin 3) := Fintype.equivOfCardEq hcard_eq
      let c : Fin q → Fin t → Fin 3 := fun u =>
        if hu : u ∈ A then eqv ⟨u, hu⟩ else fun _ => 0
      exact PEqualNP.Outside.L_clb_802.colorable_imp_proj t q N ht hq4 hB
        (fun u v => decide (u ∈ A ∧ v ∈ A)) c (by
          intro u v hne hadj
          simp only [decide_eq_true_eq] at hadj
          simp only [c, dif_pos hadj.1, dif_pos hadj.2]
          intro hceq
          have := eqv.injective hceq
          exact hne (congrArg Subtype.val this))
    have hA'_true : C.eval (List.ofFn (projClique A')) = true := heq_out.symm.trans hA_true

    rcases (hCol (projClique A')).mp hA'_true with ⟨col, hcol⟩
    rcases PEqualNP.Outside.L_clb_802.proj_colorable_imp t q N ht hq4 hB
        (fun u v => decide (u ∈ A' ∧ v ∈ A')) col hcol with ⟨c, hc⟩
    have hlt_card : Fintype.card (Fin t → Fin 3) < Fintype.card {x : Fin q // x ∈ A'} := by
      simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin]
      omega
    rcases Fintype.exists_ne_map_eq_of_card_lt (fun x : {u : Fin q // u ∈ A'} => c x.1) hlt_card with
      ⟨x, y, hxy, hceq⟩
    have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    exact hc x.1 y.1 hne (by simp [x.2, y.2]) hceq
  · have hfalse : C.eval (List.ofFn (fun _ : Fin n => false)) = false := by
      simp only [Circuit.eval, Circuit.wires]
      rw [List.getD_eq_default _ _ (by rw [PEqualNP.Outside.L_clb_802.wires_len, List.length_ofFn]; omega)]
    have htrue : C.eval (List.ofFn (fun _ : Fin n => false)) = true :=
      (hCol (fun _ => false)).mpr ⟨fun _ => 0, by
        intro i j hij hedge
        dsimp only [edge] at hedge
        have hlt : PEqualNP.UniformTemplate.pairIdx i.val j.val < n :=
          PEqualNP.Outside.L_clb_802.pairIdx_lt hij j.isLt
        rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_ofFn] at hedge
        cases hedge⟩
    rw [hfalse] at htrue; cases htrue
