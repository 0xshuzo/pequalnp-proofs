import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds
open PEqualNP.UniformTemplate

namespace PEqualNP.Outside.L_clb_795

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

private noncomputable def cliqueVec {N : ℕ} (A : Finset (Fin N)) : Fin (N * (N - 1) / 2) → Bool :=
  fun e =>
    let pr := pairDecode e.isLt
    decide (pr.1 ∈ A ∧ pr.2 ∈ A)

private lemma actVec_cliqueVec {N : ℕ} (π : Equiv.Perm (Fin N)) (A : Finset (Fin N)) :
    actVec π (cliqueVec A) = cliqueVec (A.image π) := by
  funext e
  rcases pairIdx_surj e.isLt with ⟨a, b, hab, he⟩
  have hne : a ≠ b := fun h => by rw [h] at hab; omega
  let u := π.symm a
  let v := π.symm b
  have huv : u ≠ v := fun h => hne (π.symm.injective h)
  have h1 : π u = a := Equiv.apply_symm_apply _ _
  have h2 : π v = b := Equiv.apply_symm_apply _ _
  have heq : e = ⟨pairIdx (π u).val (π v).val,
      pairIdx_lt_ne (fun h => huv (π.injective (Fin.ext h))) (π u).isLt (π v).isLt⟩ :=
    Fin.ext (by show e.val = pairIdx (π u).val (π v).val; rw [h1, h2]; exact he.symm)
  rw [heq, actVec_pair π (cliqueVec A) huv]
  unfold cliqueVec
  dsimp only
  have hmem1 : ∀ hlt1' : pairIdx u.val v.val < N * (N - 1) / 2,
      ((pairDecode hlt1').1 ∈ A ∧ (pairDecode hlt1').2 ∈ A) ↔ (u ∈ A ∧ v ∈ A) := by
    intro hlt1'
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with h | h
    · rw [pairDecode_eq h hlt1']
    · have hdec : pairDecode hlt1' = (v, u) := by
        have hspec := pairDecode_spec hlt1'
        rcases pairIdx_inj hspec.1 h (hspec.2.trans (pairIdx_comm _ _)) with ⟨ha', hb'⟩
        exact Prod.ext (Fin.ext ha') (Fin.ext hb')
      rw [hdec]; exact and_comm
  have hmem2 : ∀ hlt2' : pairIdx (π u).val (π v).val < N * (N - 1) / 2,
      ((pairDecode hlt2').1 ∈ A.image π ∧ (pairDecode hlt2').2 ∈ A.image π) ↔
      (π u ∈ A.image π ∧ π v ∈ A.image π) := by
    intro hlt2'
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (fun h => huv (π.injective h))) with h | h
    · rw [pairDecode_eq h hlt2']
    · have hdec : pairDecode hlt2' = (π v, π u) := by
        have hspec := pairDecode_spec hlt2'
        rcases pairIdx_inj hspec.1 h (hspec.2.trans (pairIdx_comm _ _)) with ⟨ha', hb'⟩
        exact Prod.ext (Fin.ext ha') (Fin.ext hb')
      rw [hdec]; exact and_comm
  rw [decide_eq_decide, hmem1 _, hmem2 _]
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨huA, hvA⟩; exact ⟨⟨u, huA, rfl⟩, ⟨v, hvA, rfl⟩⟩
  · rintro ⟨⟨u', hu', hu''⟩, ⟨v', hv', hv''⟩⟩
    rw [← π.injective hu'', ← π.injective hv'']; exact ⟨hu', hv'⟩

private lemma count_cliqueVec {N : ℕ} (A : Finset (Fin N)) :
    (List.ofFn (cliqueVec A)).count true = A.card.choose 2 := by
  have hcnt : ∀ {m : ℕ} (z : Fin m → Bool),
      (List.ofFn z).count true = (Finset.univ.filter (fun i : Fin m => z i = true)).card := by
    intro m; induction m with
    | zero => intro z; simp
    | succ m ih =>
        intro z
        rw [List.ofFn_succ, List.count_cons, ih (fun i => z i.succ),
          Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
        cases z 0 <;> simp [add_comm]
  rw [hcnt]
  have hbij : (Finset.univ.filter (fun e : Fin (N * (N - 1) / 2) => cliqueVec A e = true)).card =
      (A.powersetCard 2).card := by
    refine Finset.card_bij (fun e _ => {(pairDecode e.isLt).1, (pairDecode e.isLt).2}) ?_ ?_ ?_
    · intro e he
      have hspec := pairDecode_spec e.isLt
      have hne : (pairDecode e.isLt).1 ≠ (pairDecode e.isLt).2 := fun h => by rw [h] at hspec; omega
      have hcl := (Finset.mem_filter.mp he).2
      simp only [cliqueVec, decide_eq_true_eq] at hcl
      exact Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hcl.1 (Finset.singleton_subset_iff.mpr hcl.2),
        Finset.card_pair hne⟩
    · intro e1 _ e2 _ heq
      have hs1 := pairDecode_spec e1.isLt
      have hs2 := pairDecode_spec e2.isLt
      have h1a : (pairDecode e1.isLt).1 ∈ ({(pairDecode e2.isLt).1, (pairDecode e2.isLt).2} : Finset (Fin N)) := by
        rw [← heq]; simp
      have h1b : (pairDecode e1.isLt).2 ∈ ({(pairDecode e2.isLt).1, (pairDecode e2.isLt).2} : Finset (Fin N)) := by
        rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1a h1b
      have hpair_eq : (pairDecode e1.isLt).1 = (pairDecode e2.isLt).1 ∧
          (pairDecode e1.isLt).2 = (pairDecode e2.isLt).2 := by
        rcases h1a with ha | ha <;> rcases h1b with hb | hb
        · rw [ha, hb] at hs1; omega
        · exact ⟨ha, hb⟩
        · rw [ha, hb] at hs1; omega
        · rw [ha, hb] at hs1; omega
      apply Fin.ext
      rw [← hs1.2, ← hs2.2, hpair_eq.1, hpair_eq.2]
    · intro s hs
      rcases Finset.mem_powersetCard.mp hs with ⟨hsA, hscard⟩
      rcases Finset.card_eq_two.mp hscard with ⟨a, b, hab, rfl⟩
      have haA : a ∈ A := hsA (by simp)
      have hbA : b ∈ A := hsA (by simp)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
      · refine ⟨⟨pairIdx a.val b.val, pairIdx_lt hlt b.isLt⟩, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [cliqueVec, pairDecode_eq hlt (pairIdx_lt hlt b.isLt), haA, hbA, and_self, decide_true]
        · simp [pairDecode_eq hlt (pairIdx_lt hlt b.isLt)]
      · refine ⟨⟨pairIdx b.val a.val, pairIdx_lt hgt a.isLt⟩, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [cliqueVec, pairDecode_eq hgt (pairIdx_lt hgt a.isLt), haA, hbA, and_self, decide_true]
        · simp [pairDecode_eq hgt (pairIdx_lt hgt a.isLt), Finset.pair_comm]
  rw [hbij, Finset.card_powersetCard]

end PEqualNP.Outside.L_clb_795

theorem PEqualNP.Outside.L_clb_795 :
∀ (N : ℕ),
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
  ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  10 ≤ N →
  Earlier C → Plain C →
  (∀ π : Equiv.Perm (Fin N), Sym C π) →
  (∀ y : Fin n → Bool, C.eval (List.ofFn y) = true ↔ (List.ofFn y).count true % 2 = 1) →
  2 ^ ((N - 2) / 8 + 1) ≤ C.size := by
  classical
  intro N n op rd Earlier Plain Sym C hN10 hEar hPl hSym hPar
  by_contra hlt_size
  have hs_lt : C.size < 2 ^ ((N - 2) / 8 + 1) := by omega
  have hC_pos : 1 ≤ C.size := by
    by_contra h0
    have hgates0 : C.gates = [] := List.eq_nil_of_length_eq_zero (by simp only [Circuit.size] at h0; omega)
    have hn_ge2 : 2 ≤ n := by
      have h1 : 90 ≤ N * (N - 1) := by
        have := Nat.mul_le_mul hN10 (by omega : 9 ≤ N - 1); omega
      have h2 : 90 / 2 ≤ N * (N - 1) / 2 := Nat.div_le_div_right h1
      dsimp only [n]; omega

    let e0 : Fin n := if C.output = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have he0_ne : e0.val ≠ C.output := by
      change (if C.output = 0 then (⟨1, by omega⟩ : Fin n) else ⟨0, by omega⟩).val ≠ C.output
      by_cases h : C.output = 0
      · rw [if_pos h]; simp [h]
      · rw [if_neg h]; simp [Ne.symm h]
    let y1 : Fin n → Bool := fun i => decide (i = e0)
    have hcnt1 : (List.ofFn y1).count true = 1 := by
      have h1 : ∀ {m : ℕ} (z : Fin m → Bool),
          (List.ofFn z).count true = (Finset.univ.filter (fun i : Fin m => z i = true)).card := by
        intro m; induction m with
        | zero => intro z; simp
        | succ m ih =>
            intro z
            rw [List.ofFn_succ, List.count_cons, ih (fun i => z i.succ),
              Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
            cases z 0 <;> simp [add_comm]
      rw [h1]
      have hflt : Finset.univ.filter (fun i : Fin n => y1 i = true) = {e0} := by
        ext i; simp [y1]
      rw [hflt, Finset.card_singleton]
    have h1_true : C.eval (List.ofFn y1) = true := (hPar y1).mpr (by rw [hcnt1])
    have h1_false : C.eval (List.ofFn y1) = false := by
      simp only [Circuit.eval, Circuit.wires, hgates0, List.foldl_nil]
      by_cases hlt : C.output < n
      · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_ofFn]
        simp only [y1, decide_eq_false_iff_not]
        intro h; exact he0_ne (congrArg Fin.val h).symm
      · rw [List.getD_eq_default _ _ (by simp; omega)]
    rw [h1_false] at h1_true; cases h1_true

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
    rw [PEqualNP.Outside.L_clb_795.wires_getD_lt C.gates (List.ofFn y) w (by simp [hw])]
    rw [List.getD_eq_getElem _ _ (by simp [hw]), List.getElem_ofFn]
  have hval_gate : ∀ (w : ℕ) (hnw : n ≤ w) (hw : w < n + C.gates.length) (y : Fin n → Bool),
      val w y = (op C w).eval ((rd C w).map (fun r => val r y)) := by
    intro w hnw hw y
    have hacyc : ∀ a ∈ C.gates[w - n].inputs, a < (List.ofFn y).length + (w - n) := by
      intro a ha
      rw [List.length_ofFn]
      have := hEar w hnw hw a (by rwa [hrd_eq w hnw hw])
      omega
    have hgv := PEqualNP.Outside.L_clb_795.wires_gate_val C.gates (List.ofFn y) (w - n) (by omega) hacyc
    have hidx_eq : (List.ofFn y).length + (w - n) = w := by rw [List.length_ofFn]; omega
    rw [hidx_eq] at hgv
    rw [hop_eq w hnw hw, hrd_eq w hnw hw]
    exact hgv

  have hsym_val : ∀ (π : Equiv.Perm (Fin N)) (σ : ℕ → ℕ),
      (∀ i j : Fin N, i < j → σ (pairIdx i.val j.val) = pairIdx (π i).val (π j).val) →
      (∀ w : ℕ, n ≤ w → w < n + C.gates.length → n ≤ σ w ∧ σ w < n + C.gates.length ∧
        op C (σ w) = op C w ∧ (rd C (σ w)).toFinset = (rd C w).toFinset.image σ) →
      ∀ (w : ℕ), w < n + C.gates.length → ∀ (y : Fin n → Bool),
        val (σ w) (PEqualNP.Outside.L_clb_795.actVec π y) = val w y := by
    intro π σ hσ_in hσ_gt w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
        intro hw y
        by_cases hlt : w < n
        · rcases PEqualNP.Outside.L_clb_795.pairIdx_surj hlt with ⟨u, v, huv, heq⟩
          have huv_lt : u < v := huv
          have hσw : σ w = pairIdx (π u).val (π v).val := by rw [← heq]; exact hσ_in u v huv_lt
          have hne : u ≠ v := fun h => by rw [h] at huv; omega
          have hσw_lt : σ w < n := by
            rw [hσw]
            exact PEqualNP.Outside.L_clb_795.pairIdx_lt_ne (fun h => hne (π.injective (Fin.ext h)))
              (π u).isLt (π v).isLt
          rw [hval_input (σ w) hσw_lt, hval_input w hlt]
          have h1 : (⟨σ w, hσw_lt⟩ : Fin n) = ⟨pairIdx (π u).val (π v).val,
              PEqualNP.Outside.L_clb_795.pairIdx_lt_ne (fun h => hne (π.injective (Fin.ext h)))
                (π u).isLt (π v).isLt⟩ := Fin.ext hσw
          have h2 : (⟨w, hlt⟩ : Fin n) = ⟨pairIdx u.val v.val,
              PEqualNP.Outside.L_clb_795.pairIdx_lt_ne (Fin.val_ne_of_ne hne) u.isLt v.isLt⟩ :=
            Fin.ext heq.symm
          rw [h1, h2]
          exact PEqualNP.Outside.L_clb_795.actVec_pair π y hne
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
              exact ⟨val (σ r) (PEqualNP.Outside.L_clb_795.actVec π y), ⟨σ r, hσr, rfl⟩,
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

  let b := max 2 (2 * Nat.log 2 C.size)
  have hb_ge2 : 2 ≤ b := le_max_left _ _
  have hlog_le : Nat.log 2 C.size ≤ (N - 2) / 8 := by
    have hlt2 : Nat.log 2 C.size < (N - 2) / 8 + 1 :=
      (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hs_lt
    omega
  have h4b : 4 * b ≤ N - 2 := by
    have hdiv : 1 ≤ (N - 2) / 8 := by omega
    have hb_le : b ≤ 2 * ((N - 2) / 8) := max_le (by omega) (by omega)
    omega

  have hwire_supp : ∀ w < n + C.gates.length,
      ∃ S : Finset (Fin N), S.card ≤ b ∧
        ∀ π : Equiv.Perm (Fin N), (∀ x ∈ S, π x = x) → Equiv.Perm.sign π = 1 →
          PEqualNP.Outside.L_clb_795.actFun π (val w) = val w := by
    intro w hw
    by_cases hlt : w < n
    · rcases PEqualNP.Outside.L_clb_795.pairIdx_surj hlt with ⟨u, v, huv, heq⟩
      refine ⟨{u, v}, (Finset.card_le_two).trans hb_ge2, ?_⟩
      intro π hfix _
      funext y
      simp only [PEqualNP.Outside.L_clb_795.actFun]
      rw [hval_input w hlt, hval_input w hlt]
      have hne : u ≠ v := fun h => by rw [h] at huv; omega
      have hπu : π⁻¹ u = u := by
        have := hfix u (by simp); exact (Equiv.symm_apply_eq π).mpr this.symm
      have hπv : π⁻¹ v = v := by
        have := hfix v (by simp); exact (Equiv.symm_apply_eq π).mpr this.symm
      have h2 : (⟨w, hlt⟩ : Fin n) = ⟨pairIdx (π⁻¹ u).val (π⁻¹ v).val,
          PEqualNP.Outside.L_clb_795.pairIdx_lt_ne (fun h => hne (π⁻¹.injective (Fin.ext h)))
            (π⁻¹ u).isLt (π⁻¹ v).isLt⟩ :=
        Fin.ext (by show w = pairIdx (π⁻¹ u).val (π⁻¹ v).val; rw [hπu, hπv]; exact heq.symm)
      nth_rw 1 [h2]
      rw [PEqualNP.Outside.L_clb_795.actVec_pair π⁻¹ y hne]
      congr 1; exact Fin.ext (by show pairIdx u.val v.val = w; exact heq)
    · have hnw : n ≤ w := by omega

      let H : Subgroup (Equiv.Perm (Fin N)) :=
        { carrier := {π | PEqualNP.Outside.L_clb_795.actFun π (val w) = val w}
          mul_mem' := fun {a b} ha hb => by
            show PEqualNP.Outside.L_clb_795.actFun (a * b) (val w) = val w
            rw [PEqualNP.Outside.L_clb_795.actFun_mul, hb, ha]
          one_mem' := PEqualNP.Outside.L_clb_795.actFun_one (val w)
          inv_mem' := fun {a} ha => by
            show PEqualNP.Outside.L_clb_795.actFun a⁻¹ (val w) = val w
            have h1 := congrArg (PEqualNP.Outside.L_clb_795.actFun a⁻¹) ha
            rw [← PEqualNP.Outside.L_clb_795.actFun_mul, inv_mul_cancel,
                PEqualNP.Outside.L_clb_795.actFun_one] at h1
            exact h1.symm }
      have hidx : ∀ (T : Finset (Equiv.Perm (Fin N))),
          (∀ g ∈ T, ∀ h ∈ T, g ≠ h → g⁻¹ * h ∉ H) → T.card ≤ C.size := by
        intro T hT

        have hinj : Set.InjOn (fun g => PEqualNP.Outside.L_clb_795.actFun g (val w)) (T : Set _) := by
          intro g hg h hh heq
          dsimp only at heq
          by_contra hgh
          apply hT g hg h hh hgh
          show PEqualNP.Outside.L_clb_795.actFun (g⁻¹ * h) (val w) = val w
          rw [PEqualNP.Outside.L_clb_795.actFun_mul, ← heq, ← PEqualNP.Outside.L_clb_795.actFun_mul,
              inv_mul_cancel, PEqualNP.Outside.L_clb_795.actFun_one]
        have hsub : T.image (fun g => PEqualNP.Outside.L_clb_795.actFun g (val w)) ⊆
            (Finset.Ico n (n + C.gates.length)).image val := by
          intro f hf
          rcases Finset.mem_image.mp hf with ⟨g, _, rfl⟩
          rcases hSym g with ⟨σ, hσ_in, hσ_gt, _, _⟩
          have hσw := hσ_gt w hnw hw
          refine Finset.mem_image.mpr ⟨σ w, Finset.mem_Ico.mpr ⟨hσw.1, hσw.2.1⟩, ?_⟩
          funext y
          have h1 := hsym_val g σ hσ_in hσ_gt w hw (PEqualNP.Outside.L_clb_795.actVec g⁻¹ y)
          rw [← PEqualNP.Outside.L_clb_795.actVec_mul, mul_inv_cancel,
              PEqualNP.Outside.L_clb_795.actVec_one] at h1
          exact h1
        calc T.card = (T.image (fun g => PEqualNP.Outside.L_clb_795.actFun g (val w))).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ ((Finset.Ico n (n + C.gates.length)).image val).card := Finset.card_le_card hsub
          _ ≤ (Finset.Ico n (n + C.gates.length)).card := Finset.card_image_le
          _ = C.size := by rw [Nat.card_Ico]; simp [Circuit.size]
      rcases PEqualNP.Outside.L_clb_795.support_three_cycles hC_pos H hidx with ⟨S, hScard, h3⟩
      refine ⟨S, hScard.trans (le_max_right _ _), ?_⟩
      intro π hfix heven
      exact PEqualNP.Outside.L_clb_795.even_perm_mem_of_three_cycles S H h3 π hfix heven

  let suppOf : ∀ w, w < n + C.gates.length → Finset (Fin N) := fun w hw =>
    Classical.choose (hwire_supp w hw)
  have hsupp_card : ∀ w hw, (suppOf w hw).card ≤ b := fun w hw =>
    (Classical.choose_spec (hwire_supp w hw)).1
  have hsupp_inv : ∀ w hw (π : Equiv.Perm (Fin N)), (∀ x ∈ suppOf w hw, π x = x) →
      Equiv.Perm.sign π = 1 → PEqualNP.Outside.L_clb_795.actFun π (val w) = val w :=
    fun w hw => (Classical.choose_spec (hwire_supp w hw)).2

  have hsame_card : ∀ (w : ℕ) (hw : w < n + C.gates.length) (A A' : Finset (Fin N)),
      2 * b ≤ A.card → A.card = A'.card → A ∩ suppOf w hw = A' ∩ suppOf w hw →
      val w (PEqualNP.Outside.L_clb_795.cliqueVec A) = val w (PEqualNP.Outside.L_clb_795.cliqueVec A') := by
    intro w hw A A' hA2b hceq hinter
    have hge2 : 2 ≤ (A \ suppOf w hw).card := by
      have h1 := Finset.card_sdiff_add_card_inter A (suppOf w hw)
      have h2 : (A ∩ suppOf w hw).card ≤ b := (Finset.card_le_card Finset.inter_subset_right).trans (hsupp_card w hw)
      omega
    rcases PEqualNP.Outside.L_clb_795.exists_even_perm_map_finset (suppOf w hw) A A' hceq hinter hge2 with
      ⟨π, hfix, heven, himg⟩
    have hstab := hsupp_inv w hw π hfix heven
    have h1 := congrFun hstab (PEqualNP.Outside.L_clb_795.cliqueVec A')
    simp only [PEqualNP.Outside.L_clb_795.actFun] at h1
    have h2 : PEqualNP.Outside.L_clb_795.actVec π⁻¹ (PEqualNP.Outside.L_clb_795.cliqueVec A') =
        PEqualNP.Outside.L_clb_795.cliqueVec A := by
      rw [← himg, PEqualNP.Outside.L_clb_795.actVec_cliqueVec, Finset.image_image]
      have : (⇑π⁻¹ ∘ ⇑π) = id := by funext x; simp
      rw [this, Finset.image_id]
    rw [h2] at h1
    exact h1

  have hband : ∀ (w : ℕ) (hw : w < n + C.gates.length) (A A' : Finset (Fin N)),
      2 * b ≤ A.card → A.card ≤ N - 2 * b →
      2 * b ≤ A'.card → A'.card ≤ N - 2 * b →
      A ∩ suppOf w hw = A' ∩ suppOf w hw →
      val w (PEqualNP.Outside.L_clb_795.cliqueVec A) = val w (PEqualNP.Outside.L_clb_795.cliqueVec A') := by
    intro w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
        intro hw

        have hstep : ∀ (A : Finset (Fin N)) (z : Fin N),
            2 * b ≤ A.card → A.card + 1 ≤ N - 2 * b → z ∉ A → z ∉ suppOf w hw →
            val w (PEqualNP.Outside.L_clb_795.cliqueVec A) =
              val w (PEqualNP.Outside.L_clb_795.cliqueVec (insert z A)) := by
          intro A z hA_lo hA_hi hzA hzS
          let A' := insert z A
          have hA'_card : A'.card = A.card + 1 := Finset.card_insert_of_notMem hzA
          have hA'_inter : A' ∩ suppOf w hw = A ∩ suppOf w hw := by
            ext x; simp only [A', Finset.mem_inter, Finset.mem_insert]
            exact ⟨fun ⟨h1, h2⟩ => ⟨by rcases h1 with rfl | h; exact absurd h2 hzS; exact h, h2⟩,
              fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
          by_cases hlt : w < n
          ·

            rcases PEqualNP.Outside.L_clb_795.pairIdx_surj hlt with ⟨u, v, huv, heq⟩
            have hval_uv : ∀ B : Finset (Fin N),
                val w (PEqualNP.Outside.L_clb_795.cliqueVec B) = decide (u ∈ B ∧ v ∈ B) := by
              intro B
              rw [hval_input w hlt]
              have h1 : (⟨w, hlt⟩ : Fin n) = ⟨pairIdx u.val v.val, PEqualNP.Outside.L_clb_795.pairIdx_lt huv v.isLt⟩ :=
                Fin.ext heq.symm
              rw [h1]
              simp only [PEqualNP.Outside.L_clb_795.cliqueVec,
                PEqualNP.Outside.L_clb_795.pairDecode_eq huv (PEqualNP.Outside.L_clb_795.pairIdx_lt huv v.isLt)]

            have huv_in_S : u ∈ suppOf w hw ∧ v ∈ suppOf w hw := by
              have hne : u ≠ v := fun h => by rw [h] at huv; omega
              have hN_sub : 3 ≤ ((Finset.univ : Finset (Fin N)) \ suppOf w hw).card := by
                rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
                have := hsupp_card w hw; omega
              have hmem_of_val : ∀ x y : Fin N, x ≠ y →
                  (∀ B : Finset (Fin N), val w (PEqualNP.Outside.L_clb_795.cliqueVec B) = decide (x ∈ B ∧ y ∈ B)) →
                  x ∈ suppOf w hw := by
                intro x y hxy hvalxy
                by_contra hxnot

                have hcard_rem : 2 ≤ (((Finset.univ : Finset (Fin N)) \ suppOf w hw).erase x |>.erase y).card := by
                  have h1 := Finset.pred_card_le_card_erase (s := (Finset.univ : Finset (Fin N)) \ suppOf w hw) (a := x)
                  have h2 := Finset.pred_card_le_card_erase (s := ((Finset.univ : Finset (Fin N)) \ suppOf w hw).erase x) (a := y)
                  have h3 := hsupp_card w hw
                  have h4 : ((Finset.univ : Finset (Fin N)) \ suppOf w hw).card = N - (suppOf w hw).card := by
                    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
                  omega
                rcases Finset.one_lt_card.mp (by omega : 1 < (((Finset.univ : Finset (Fin N)) \ suppOf w hw).erase x |>.erase y).card) with
                  ⟨p1, hp1, p2, hp2, hp12⟩
                have hp1_ne_y : p1 ≠ y := (Finset.mem_erase.mp hp1).1
                have hp1_ne_x : p1 ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hp1).2).1
                have hp1_notS : p1 ∉ suppOf w hw := (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp1).2).2).2
                have hp2_ne_y : p2 ≠ y := (Finset.mem_erase.mp hp2).1
                have hp2_ne_x : p2 ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hp2).2).1
                have hp2_notS : p2 ∉ suppOf w hw := (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp2).2).2).2

                let π := Equiv.swap x p1 * Equiv.swap p1 p2
                have hπ_fix : ∀ q ∈ suppOf w hw, π q = q := by
                  intro q hq
                  have hqx : q ≠ x := fun h => hxnot (h ▸ hq)
                  have hqp1 : q ≠ p1 := fun h => hp1_notS (h ▸ hq)
                  have hqp2 : q ≠ p2 := fun h => hp2_notS (h ▸ hq)
                  simp [π, Equiv.swap_apply_of_ne_of_ne hqp1 hqp2, Equiv.swap_apply_of_ne_of_ne hqx hqp1]
                have hπ_even : Equiv.Perm.sign π = 1 := by
                  simp [π, map_mul, Equiv.Perm.sign_swap hp1_ne_x.symm, Equiv.Perm.sign_swap hp12]
                have hstab := congrFun (hsupp_inv w hw π hπ_fix hπ_even)
                  (PEqualNP.Outside.L_clb_795.cliqueVec (({x, y} : Finset (Fin N)).image π))
                simp only [PEqualNP.Outside.L_clb_795.actFun] at hstab
                have hact : PEqualNP.Outside.L_clb_795.actVec π⁻¹
                    (PEqualNP.Outside.L_clb_795.cliqueVec (({x, y} : Finset (Fin N)).image π)) =
                    PEqualNP.Outside.L_clb_795.cliqueVec {x, y} := by
                  rw [PEqualNP.Outside.L_clb_795.actVec_cliqueVec, Finset.image_image]
                  have : (⇑π⁻¹ ∘ ⇑π) = id := by funext z; simp
                  rw [this, Finset.image_id]
                rw [hact, hvalxy, hvalxy] at hstab
                have hπx : π x = p1 := by
                  simp [π, Equiv.swap_apply_of_ne_of_ne hp1_ne_x.symm hp2_ne_x.symm, Equiv.swap_apply_left]
                have hπy : π y = y := by
                  simp [π, Equiv.swap_apply_of_ne_of_ne hp1_ne_y.symm hp2_ne_y.symm,
                    Equiv.swap_apply_of_ne_of_ne hxy.symm hp1_ne_y.symm]
                have hnotx : x ∉ ({x, y} : Finset (Fin N)).image π := by
                  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
                  rintro ⟨z, rfl | rfl, hz⟩
                  · rw [hπx] at hz; exact hp1_ne_x hz
                  · rw [hπy] at hz; exact hxy hz.symm
                have hl : decide (x ∈ ({x, y} : Finset (Fin N)) ∧ y ∈ ({x, y} : Finset (Fin N))) = true := by simp
                have hr : decide (x ∈ (({x, y} : Finset (Fin N)).image π) ∧ y ∈ (({x, y} : Finset (Fin N)).image π)) = false := by
                  rw [decide_eq_false_iff_not]; exact fun h => hnotx h.1
                rw [hl, hr] at hstab
                cases hstab
              exact ⟨hmem_of_val u v hne hval_uv, hmem_of_val v u hne.symm (fun B => by rw [hval_uv B]; simp only [decide_eq_decide, and_comm])⟩
            rw [hval_uv A, hval_uv A']
            have hzu : u ≠ z := fun h => hzS (h ▸ huv_in_S.1)
            have hzv : v ≠ z := fun h => hzS (h ▸ huv_in_S.2)
            simp [A', hzu, hzv]
          ·
            have hnw : n ≤ w := by omega
            have hpl := hPl w hnw hw
            have hop_mem := hpl.1
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop_mem

            have hex_add : ∀ (r : ℕ) (hr : r < n + C.gates.length),
                ∃ z' : Fin N, z' ∉ A ∧ z' ∉ suppOf w hw ∧ z' ∉ suppOf r hr := by
              intro r hr
              have hcard_u : (A ∪ (suppOf w hw ∪ suppOf r hr)).card < N := by
                calc (A ∪ (suppOf w hw ∪ suppOf r hr)).card
                    ≤ A.card + (suppOf w hw ∪ suppOf r hr).card := Finset.card_union_le _ _
                  _ ≤ A.card + ((suppOf w hw).card + (suppOf r hr).card) :=
                      Nat.add_le_add_left (Finset.card_union_le _ _) _
                  _ ≤ A.card + (b + b) := Nat.add_le_add_left (Nat.add_le_add (hsupp_card w hw) (hsupp_card r hr)) _
                  _ < N := by omega
              have hne : ((Finset.univ : Finset (Fin N)) \ (A ∪ (suppOf w hw ∪ suppOf r hr))).Nonempty := by
                apply Finset.card_pos.mp
                rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
                omega
              rcases hne with ⟨z', hz'⟩
              have hnot := (Finset.mem_sdiff.mp hz').2
              exact ⟨z', fun h => hnot (Finset.mem_union_left _ h),
                fun h => hnot (Finset.mem_union_right _ (Finset.mem_union_left _ h)),
                fun h => hnot (Finset.mem_union_right _ (Finset.mem_union_right _ h))⟩

            have hex_del : ∀ (r : ℕ) (hr : r < n + C.gates.length),
                ∃ y : Fin N, y ∈ A' ∧ y ∉ suppOf w hw ∧ y ∉ suppOf r hr := by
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
              cases hA_val : val w (PEqualNP.Outside.L_clb_795.cliqueVec A)
              · have hA'_val : val w (PEqualNP.Outside.L_clb_795.cliqueVec A') = true := by
                  cases h : val w (PEqualNP.Outside.L_clb_795.cliqueVec A'); exact absurd (hA_val.trans h.symm) hdiff; rfl
                have hnot_all : ¬ ∀ r ∈ rd C w, val r (PEqualNP.Outside.L_clb_795.cliqueVec A) = true := by
                  intro hall; rw [(hval_and _).mpr hall] at hA_val; cases hA_val
                push_neg at hnot_all
                rcases hnot_all with ⟨r, hr_mem, hr_ne⟩
                have hr_lt : r < w := hEar w hnw hw r hr_mem
                rcases hex_add r (by omega) with ⟨z', hz'A, hz'Sw, hz'Sr⟩
                let A'' := insert z' A
                have hA''_eq : val w (PEqualNP.Outside.L_clb_795.cliqueVec A'') = true := by
                  rw [← hA'_val]
                  apply hsame_card w hw A'' A' (by rw [Finset.card_insert_of_notMem hz'A]; omega)
                    (by rw [Finset.card_insert_of_notMem hz'A, hA'_card])
                  rw [hA'_inter]; ext x; simp only [A'', Finset.mem_inter, Finset.mem_insert]
                  exact ⟨fun ⟨h1, h2⟩ => ⟨by rcases h1 with rfl | h; exact absurd h2 hz'Sw; exact h, h2⟩,
                    fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
                have hr_A'' : val r (PEqualNP.Outside.L_clb_795.cliqueVec A'') = true :=
                  (hval_and _).mp hA''_eq r hr_mem
                have hr_eq := ih r hr_lt (by omega) A A'' hA_lo (by omega)
                  (by rw [Finset.card_insert_of_notMem hz'A]; omega)
                  (by rw [Finset.card_insert_of_notMem hz'A]; omega) (by
                    ext x; simp only [A'', Finset.mem_inter, Finset.mem_insert]
                    exact ⟨fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩,
                      fun ⟨h1, h2⟩ => ⟨by rcases h1 with rfl | h; exact absurd h2 hz'Sr; exact h, h2⟩⟩)
                exact hr_ne (hr_eq.trans hr_A'')
              · have hA'_val : val w (PEqualNP.Outside.L_clb_795.cliqueVec A') = false := by
                  cases h : val w (PEqualNP.Outside.L_clb_795.cliqueVec A'); rfl; exact absurd (hA_val.trans h.symm) hdiff
                have hnot_all : ¬ ∀ r ∈ rd C w, val r (PEqualNP.Outside.L_clb_795.cliqueVec A') = true := by
                  intro hall; rw [(hval_and _).mpr hall] at hA'_val; cases hA'_val
                push_neg at hnot_all
                rcases hnot_all with ⟨r, hr_mem, hr_ne⟩
                have hr_lt : r < w := hEar w hnw hw r hr_mem
                rcases hex_del r (by omega) with ⟨y, hyA', hySw, hySr⟩
                let B := A'.erase y
                have hB_card : B.card = A.card := by rw [Finset.card_erase_of_mem hyA', hA'_card]; omega
                have hB_eq : val w (PEqualNP.Outside.L_clb_795.cliqueVec B) = true := by
                  rw [← hA_val]
                  apply hsame_card w hw B A (by omega) hB_card
                  rw [← hA'_inter]; ext x; simp only [B, Finset.mem_inter, Finset.mem_erase]
                  exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩,
                    fun ⟨h1, h2⟩ => ⟨⟨fun heq => hySw (heq ▸ h2), h1⟩, h2⟩⟩
                have hr_B : val r (PEqualNP.Outside.L_clb_795.cliqueVec B) = true :=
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
              cases hA_val : val w (PEqualNP.Outside.L_clb_795.cliqueVec A)
              · have hA'_val : val w (PEqualNP.Outside.L_clb_795.cliqueVec A') = true := by
                  cases h : val w (PEqualNP.Outside.L_clb_795.cliqueVec A'); exact absurd (hA_val.trans h.symm) hdiff; rfl
                rcases (hval_or _).mp hA'_val with ⟨r, hr_mem, hr_A'⟩
                have hr_lt : r < w := hEar w hnw hw r hr_mem
                rcases hex_del r (by omega) with ⟨y, hyA', hySw, hySr⟩
                let B := A'.erase y
                have hB_card : B.card = A.card := by rw [Finset.card_erase_of_mem hyA', hA'_card]; omega
                have hB_eq : val w (PEqualNP.Outside.L_clb_795.cliqueVec B) = false := by
                  rw [← hA_val]
                  apply hsame_card w hw B A (by omega) hB_card
                  rw [← hA'_inter]; ext x; simp only [B, Finset.mem_inter, Finset.mem_erase]
                  exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩,
                    fun ⟨h1, h2⟩ => ⟨⟨fun heq => hySw (heq ▸ h2), h1⟩, h2⟩⟩
                have hr_eq := ih r hr_lt (by omega) B A' (by omega) (by omega) (by omega) (by omega) (by
                  ext x; simp only [B, Finset.mem_inter, Finset.mem_erase]
                  exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩,
                    fun ⟨h1, h2⟩ => ⟨⟨fun heq => hySr (heq ▸ h2), h1⟩, h2⟩⟩)
                have hB_true : val w (PEqualNP.Outside.L_clb_795.cliqueVec B) = true :=
                  (hval_or _).mpr ⟨r, hr_mem, hr_eq.trans hr_A'⟩
                rw [hB_eq] at hB_true; cases hB_true
              · have hA'_val : val w (PEqualNP.Outside.L_clb_795.cliqueVec A') = false := by
                  cases h : val w (PEqualNP.Outside.L_clb_795.cliqueVec A'); rfl; exact absurd (hA_val.trans h.symm) hdiff
                rcases (hval_or _).mp hA_val with ⟨r, hr_mem, hr_A⟩
                have hr_lt : r < w := hEar w hnw hw r hr_mem
                rcases hex_add r (by omega) with ⟨z', hz'A, hz'Sw, hz'Sr⟩
                let A'' := insert z' A
                have hA''_eq : val w (PEqualNP.Outside.L_clb_795.cliqueVec A'') = false := by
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
                have hA''_true : val w (PEqualNP.Outside.L_clb_795.cliqueVec A'') = true :=
                  (hval_or _).mpr ⟨r, hr_mem, hr_eq.symm.trans hr_A⟩
                rw [hA''_eq] at hA''_true; cases hA''_true
            ·
              rcases List.length_eq_one_iff.mp (hpl.2 hop_not) with ⟨r, hr_eq_list⟩
              have hr_lt : r < w := hEar w hnw hw r (by rw [hr_eq_list]; simp)
              have hval_not : ∀ y, val w y = !(val r y) := fun y => by
                rw [hval_gate w hnw hw y, hop_not, hr_eq_list]; simp [GateOp.eval]
              rcases hex_add r (by omega) with ⟨z', hz'A, hz'Sw, hz'Sr⟩
              let A'' := insert z' A
              have hA''_eq : val w (PEqualNP.Outside.L_clb_795.cliqueVec A'') =
                  val w (PEqualNP.Outside.L_clb_795.cliqueVec A') := by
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

        have hstep_le : ∀ (d : ℕ) (A A' : Finset (Fin N)),
            2 * b ≤ A.card → A.card ≤ N - 2 * b →
            2 * b ≤ A'.card → A'.card ≤ N - 2 * b →
            A'.card = A.card + d →
            A ∩ suppOf w hw = A' ∩ suppOf w hw →
            val w (PEqualNP.Outside.L_clb_795.cliqueVec A) = val w (PEqualNP.Outside.L_clb_795.cliqueVec A') := by
          intro d
          induction d with
          | zero =>
              intro A A' h1 _ _ _ hd hinter
              exact hsame_card w hw A A' h1 (by omega) hinter
          | succ d ihd =>
              intro A A' h1 h2 h3 h4 hd hinter

              have hne : ((Finset.univ : Finset (Fin N)) \ (A ∪ suppOf w hw)).Nonempty := by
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
  ·
    let R := (Finset.univ : Finset (Fin N)) \ suppOf C.output hout
    have hR_card : 2 * b + 2 ≤ R.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have := hsupp_card C.output hout; omega
    rcases Finset.exists_subset_card_eq (by omega : 2 * b ≤ R.card) with ⟨A, hAR, hAc⟩
    rcases Finset.exists_subset_card_eq hR_card with ⟨A', hA'R, hA'c⟩
    have hA_disj : A ∩ suppOf C.output hout = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have h1 := hAR (Finset.mem_inter.mp hx).1
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp hx).2
    have hA'_disj : A' ∩ suppOf C.output hout = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have h1 := hA'R (Finset.mem_inter.mp hx).1
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp hx).2
    have heq_out : C.eval (List.ofFn (PEqualNP.Outside.L_clb_795.cliqueVec A)) =
        C.eval (List.ofFn (PEqualNP.Outside.L_clb_795.cliqueVec A')) :=
      hband C.output hout A A' (by omega) (by omega) (by omega) (by omega) (by rw [hA_disj, hA'_disj])
    have hiff : (List.ofFn (PEqualNP.Outside.L_clb_795.cliqueVec A)).count true % 2 = 1 ↔
        (List.ofFn (PEqualNP.Outside.L_clb_795.cliqueVec A')).count true % 2 = 1 := by
      rw [← hPar, ← hPar, heq_out]
    rw [PEqualNP.Outside.L_clb_795.count_cliqueVec, PEqualNP.Outside.L_clb_795.count_cliqueVec,
        hAc, hA'c] at hiff
    have hch1 : (2 * b).choose 2 = b * (2 * b - 1) := by
      rw [Nat.choose_two_right]
      have hmul : 2 * b * (2 * b - 1) = 2 * (b * (2 * b - 1)) := by ring
      rw [hmul, Nat.mul_div_cancel_left _ (by norm_num)]
    have hch2 : (2 * b + 2).choose 2 = (b + 1) * (2 * b + 1) := by
      rw [Nat.choose_two_right]
      have hsub : 2 * b + 2 - 1 = 2 * b + 1 := by omega
      rw [hsub]
      have hmul : (2 * b + 2) * (2 * b + 1) = 2 * ((b + 1) * (2 * b + 1)) := by ring
      rw [hmul, Nat.mul_div_cancel_left _ (by norm_num)]
    have hpar_diff : (b * (2 * b - 1)) % 2 ≠ ((b + 1) * (2 * b + 1)) % 2 := by
      have hdiff_eq : (b + 1) * (2 * b + 1) = b * (2 * b - 1) + 4 * b + 1 := by
        cases b with
        | zero => omega
        | succ k => simp [Nat.mul_add, Nat.add_mul]; ring
      omega
    rw [hch1, hch2] at hiff
    omega
  ·
    have hfalse : ∀ y : Fin n → Bool, C.eval (List.ofFn y) = false := fun y => by
      simp only [Circuit.eval, Circuit.wires]
      rw [List.getD_eq_default _ _ (by rw [PEqualNP.Outside.L_clb_795.wires_len, List.length_ofFn]; omega)]
    have hn_pos : 0 < n := by
      have : 10 * 9 ≤ N * (N - 1) := Nat.mul_le_mul hN10 (by omega)
      dsimp only [n]; omega
    let y1 : Fin n → Bool := fun i => decide (i = ⟨0, hn_pos⟩)
    have hcnt1 : (List.ofFn y1).count true = 1 := by
      have h1 : ∀ {m : ℕ} (z : Fin m → Bool),
          (List.ofFn z).count true = (Finset.univ.filter (fun i : Fin m => z i = true)).card := by
        intro m; induction m with
        | zero => intro z; simp
        | succ m ih =>
            intro z
            rw [List.ofFn_succ, List.count_cons, ih (fun i => z i.succ),
              Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
            cases z 0 <;> simp [add_comm]
      rw [h1]
      have hflt : Finset.univ.filter (fun i : Fin n => y1 i = true) = {⟨0, hn_pos⟩} := by
        ext i; simp [y1]
      rw [hflt, Finset.card_singleton]
    have ht := (hPar y1).mpr (by rw [hcnt1])
    rw [hfalse y1] at ht; cases ht
