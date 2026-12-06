import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1746

section Poset

variable {p : Nat} (r : Fin p → Fin p → Prop)

def idealDef (X : Finset (Fin p)) : Prop :=
  ∀ i j : Fin p, r i j → j ∈ X → i ∈ X

def JSet [DecidablePred (idealDef r)] : Finset (Finset (Fin p)) :=
  Finset.univ.filter (idealDef r)

def maxElts [DecidableRel r] (A : Finset (Fin p)) : Finset (Fin p) :=
  A.filter (fun i => ∀ j ∈ A, ¬ r i j)

def slotsDef [DecidableRel r] (A : Finset (Fin p)) : Nat :=
  2 ^ (maxElts r A).card

lemma exists_max_above [DecidableRel r]
    (hr_irrefl : ∀ i, ¬ r i i)
    (hr_trans : ∀ i j k, r i j → r j k → r i k)
    (A : Finset (Fin p)) :
    ∀ x ∈ A, ∃ y ∈ maxElts r A, y = x ∨ r x y := by
  have hmain : ∀ m : Nat, ∀ x ∈ A, (A.filter (fun z => r x z)).card = m →
      ∃ y ∈ maxElts r A, y = x ∨ r x y := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro x hx hm
      by_cases hmax : ∀ j ∈ A, ¬ r x j
      · refine ⟨x, ?_, Or.inl rfl⟩
        exact Finset.mem_filter.mpr ⟨hx, hmax⟩
      · push Not at hmax
        rcases hmax with ⟨j, hjA, hxj⟩
        have hss : A.filter (fun z => r j z) ⊂ A.filter (fun z => r x z) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · intro z hz
            rw [Finset.mem_filter] at hz ⊢
            exact ⟨hz.1, hr_trans x j z hxj hz.2⟩
          · intro heq
            have hj1 : j ∈ A.filter (fun z => r x z) := Finset.mem_filter.mpr ⟨hjA, hxj⟩
            rw [← heq, Finset.mem_filter] at hj1
            exact hr_irrefl j hj1.2
        have hlt : (A.filter (fun z => r j z)).card < m := by
          rw [← hm]
          exact Finset.card_lt_card hss
        rcases ih _ hlt j hjA rfl with ⟨y, hyM, rfl | hjy⟩
        · exact ⟨y, hyM, Or.inr hxj⟩
        · exact ⟨y, hyM, Or.inr (hr_trans x j y hxj hjy)⟩
  intro x hx
  exact hmain _ x hx rfl

lemma ideal_eq_of_maxElts_subset [DecidableRel r]
    (hr_irrefl : ∀ i, ¬ r i i)
    (hr_trans : ∀ i j k, r i j → r j k → r i k)
    {A B : Finset (Fin p)}
    (hB_ideal : idealDef r B)
    (hBA : B ⊆ A)
    (hmax : maxElts r A ⊆ B) : B = A := by
  apply Finset.Subset.antisymm hBA
  intro x hxA
  rcases exists_max_above r hr_irrefl hr_trans A x hxA with ⟨y, hyM, rfl | hxy⟩
  · exact hmax hyM
  · exact hB_ideal x y hxy (hmax hyM)

lemma ideal_sdiff_of_subset_maxElts [DecidableRel r]
    {A M : Finset (Fin p)}
    (hA : idealDef r A)
    (hM : M ⊆ maxElts r A) : idealDef r (A \ M) := by
  intro i j hij hj
  rw [Finset.mem_sdiff] at hj ⊢
  refine ⟨hA i j hij hj.1, ?_⟩
  intro hiM
  have hiMax := hM hiM
  rw [maxElts, Finset.mem_filter] at hiMax
  exact hiMax.2 j hj.1 hij

lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (S : Finset α) :
    S.powerset.sum (fun M => (-1 : ℤ) ^ M.card) = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert a T ha ih =>
    rw [Finset.powerset_insert]
    have hdisj : Disjoint T.powerset (T.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro M hM1 hM2
      rw [Finset.mem_powerset] at hM1
      rw [Finset.mem_image] at hM2
      rcases hM2 with ⟨N, _, rfl⟩
      exact ha (hM1 (Finset.mem_insert_self a N))
    rw [Finset.sum_union hdisj]
    have hinj : Set.InjOn (insert a) (T.powerset : Set (Finset α)) := by
      intro M1 hM1 M2 hM2 heq
      have h1 : a ∉ M1 := fun h => ha (Finset.mem_powerset.mp hM1 h)
      have h2 : a ∉ M2 := fun h => ha (Finset.mem_powerset.mp hM2 h)
      have := congrArg (fun X => X.erase a) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    rw [Finset.sum_image hinj]
    have hneg : T.powerset.sum (fun M => (-1 : ℤ) ^ (insert a M).card) =
        -(T.powerset.sum (fun M => (-1 : ℤ) ^ M.card)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro M hM
      have haM : a ∉ M := fun h => ha (Finset.mem_powerset.mp hM h)
      rw [Finset.card_insert_of_notMem haM, pow_succ]
      ring
    rw [hneg, add_neg_cancel]
    simp [Finset.insert_ne_empty]

lemma mobius_recovery [DecidableRel r] [DecidablePred (idealDef r)]
    (hr_irrefl : ∀ i, ¬ r i i)
    (hr_trans : ∀ i j k, r i j → r j k → r i k)
    (u g : Finset (Fin p) → ℤ)
    (hg : ∀ X ∈ JSet r, ((JSet r).filter (fun B => B ⊆ X)).sum u = g X) :
    ∀ A ∈ JSet r,
      u A = (maxElts r A).powerset.sum (fun M => (-1 : ℤ) ^ M.card * g (A \ M)) := by
  intro A hA
  have hA_ideal : idealDef r A := (Finset.mem_filter.mp hA).2
  have hstep1 :
      (maxElts r A).powerset.sum (fun M => (-1 : ℤ) ^ M.card * g (A \ M)) =
      (maxElts r A).powerset.sum (fun M =>
        ((JSet r).filter (fun B => B ⊆ A)).sum (fun B =>
          if B ⊆ A \ M then (-1 : ℤ) ^ M.card * u B else 0)) := by
    refine Finset.sum_congr rfl ?_
    intro M hM
    have hMsub : M ⊆ maxElts r A := Finset.mem_powerset.mp hM
    have hAM_J : A \ M ∈ JSet r :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ideal_sdiff_of_subset_maxElts r hA_ideal hMsub⟩
    rw [← hg (A \ M) hAM_J, Finset.mul_sum]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext B
    simp only [Finset.mem_filter]
    constructor
    · intro ⟨hBJ, hBAM⟩
      exact ⟨⟨hBJ, Finset.Subset.trans hBAM Finset.sdiff_subset⟩, hBAM⟩
    · intro ⟨⟨hBJ, _⟩, hBAM⟩
      exact ⟨hBJ, hBAM⟩
  rw [hstep1, Finset.sum_comm]
  have hstep2 :
      ((JSet r).filter (fun B => B ⊆ A)).sum (fun B =>
        (maxElts r A).powerset.sum (fun M =>
          if B ⊆ A \ M then (-1 : ℤ) ^ M.card * u B else 0)) =
      ((JSet r).filter (fun B => B ⊆ A)).sum (fun B =>
        if B = A then u B else 0) := by
    refine Finset.sum_congr rfl ?_
    intro B hB
    have hBJ : B ∈ JSet r := (Finset.mem_filter.mp hB).1
    have hBA : B ⊆ A := (Finset.mem_filter.mp hB).2
    have hB_ideal : idealDef r B := (Finset.mem_filter.mp hBJ).2
    have hfilt :
        (maxElts r A).powerset.filter (fun M => B ⊆ A \ M) = (maxElts r A \ B).powerset := by
      ext M
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff]
      constructor
      · intro ⟨hM, _, hdisj⟩
        exact ⟨hM, hdisj.symm⟩
      · intro ⟨hM, hdisj⟩
        exact ⟨hM, hBA, hdisj.symm⟩
    rw [← Finset.sum_filter, hfilt, ← Finset.sum_mul, sum_powerset_neg_one_pow]
    by_cases hBAeq : B = A
    · subst hBAeq
      have hemp : maxElts r B \ B = ∅ := by
        rw [Finset.sdiff_eq_empty_iff_subset]
        exact Finset.filter_subset _ _
      simp [hemp]
    · have hne : maxElts r A \ B ≠ ∅ := by
        intro hemp
        rw [Finset.sdiff_eq_empty_iff_subset] at hemp
        exact hBAeq (ideal_eq_of_maxElts_subset r hr_irrefl hr_trans hB_ideal hBA hemp)
      simp [hne, hBAeq]
  rw [hstep2]
  have hAin : A ∈ (JSet r).filter (fun B => B ⊆ A) :=
    Finset.mem_filter.mpr ⟨hA, Finset.Subset.refl A⟩
  rw [Finset.sum_ite_eq' _ A u]
  simp [hAin]

def deltaDef [DecidableRel r] (h : Finset (Fin p) → ℤ) (A : Finset (Fin p)) : ℤ :=
  (maxElts r A).powerset.sum (fun M => (-1 : ℤ) ^ M.card * h (A \ M))

lemma mobius_delta_sum [DecidableRel r] [DecidablePred (idealDef r)]
    (hr_irrefl : ∀ i, ¬ r i i)
    (hr_trans : ∀ i j k, r i j → r j k → r i k)
    (h : Finset (Fin p) → ℤ) :
    ∀ X ∈ JSet r, ((JSet r).filter (fun A => A ⊆ X)).sum (deltaDef r h) = h X := by
  let g : Finset (Fin p) → ℤ := fun Y => ((JSet r).filter (fun A => A ⊆ Y)).sum (deltaDef r h)
  have hmain : ∀ m : Nat, ∀ X ∈ JSet r, X.card = m → g X = h X := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro X hX hm
      have hX_ideal : idealDef r X := (Finset.mem_filter.mp hX).2
      have hrec := mobius_recovery r hr_irrefl hr_trans (deltaDef r h) g (fun _ _ => rfl) X hX
      have heq :
          (maxElts r X).powerset.sum (fun M => (-1 : ℤ) ^ M.card * g (X \ M)) =
          (maxElts r X).powerset.sum (fun M => (-1 : ℤ) ^ M.card * h (X \ M)) :=
        hrec.symm
      have hemp : (∅ : Finset (Fin p)) ∈ (maxElts r X).powerset := Finset.empty_mem_powerset _
      rw [← Finset.add_sum_erase _ _ hemp, ← Finset.add_sum_erase _ _ hemp] at heq
      have hrest :
          ((maxElts r X).powerset.erase ∅).sum (fun M => (-1 : ℤ) ^ M.card * g (X \ M)) =
          ((maxElts r X).powerset.erase ∅).sum (fun M => (-1 : ℤ) ^ M.card * h (X \ M)) := by
        refine Finset.sum_congr rfl ?_
        intro M hM
        rw [Finset.mem_erase, Finset.mem_powerset] at hM
        have hMsub : M ⊆ maxElts r X := hM.2
        have hMne : M.Nonempty := Finset.nonempty_iff_ne_empty.mpr hM.1
        have hXM_J : X \ M ∈ JSet r :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ideal_sdiff_of_subset_maxElts r hX_ideal hMsub⟩
        have hlt : (X \ M).card < m := by
          rw [← hm]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.sdiff_subset, ?_⟩
          intro hs
          rcases hMne with ⟨x, hxM⟩
          have hxX : x ∈ X := (Finset.filter_subset _ _) (hMsub hxM)
          have : x ∈ X \ M := by rw [hs]; exact hxX
          exact (Finset.mem_sdiff.mp this).2 hxM
        rw [ih _ hlt (X \ M) hXM_J rfl]
      rw [hrest] at heq
      have h0 := add_right_cancel heq
      simpa using h0
  intro X hX
  exact hmain _ X hX rfl

lemma powerset_even_odd_counts {α : Type*} [DecidableEq α] (S : Finset α) :
    (S.powerset.filter (fun M => M.card % 2 = 0)).card +
      (S.powerset.filter (fun M => M.card % 2 = 1)).card = 2 ^ S.card ∧
    (S.powerset.filter (fun M => M.card % 2 = 1)).card = (2 ^ S.card) / 2 := by
  set E := S.powerset.filter (fun M => M.card % 2 = 0)
  set O := S.powerset.filter (fun M => M.card % 2 = 1)
  have hdisj : Disjoint E O := by
    rw [Finset.disjoint_left]
    intro M h1 h2
    rw [Finset.mem_filter] at h1 h2
    omega
  have hunion : E ∪ O = S.powerset := by
    ext M
    simp only [E, O, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      rcases h with ⟨hM, _⟩ | ⟨hM, _⟩ <;> exact hM
    · intro hM
      have hmod : M.card % 2 = 0 ∨ M.card % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · exact Or.inl ⟨hM, h0⟩
      · exact Or.inr ⟨hM, h1⟩
  have hsum : E.card + O.card = 2 ^ S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_powerset]
  have hdiff : (E.card : ℤ) - (O.card : ℤ) = if S = ∅ then 1 else 0 := by
    rw [← sum_powerset_neg_one_pow S, ← hunion, Finset.sum_union hdisj]
    have hE : E.sum (fun M => (-1 : ℤ) ^ M.card) = (E.card : ℤ) := by
      have : E.sum (fun M => (-1 : ℤ) ^ M.card) = E.sum (fun _ => (1 : ℤ)) := by
        refine Finset.sum_congr rfl ?_
        intro M hM
        have hm : M.card % 2 = 0 := (Finset.mem_filter.mp hM).2
        exact Even.neg_one_pow (Nat.even_iff.mpr hm)
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hO : O.sum (fun M => (-1 : ℤ) ^ M.card) = -(O.card : ℤ) := by
      have : O.sum (fun M => (-1 : ℤ) ^ M.card) = O.sum (fun _ => (-1 : ℤ)) := by
        refine Finset.sum_congr rfl ?_
        intro M hM
        have hm : M.card % 2 = 1 := (Finset.mem_filter.mp hM).2
        exact Odd.neg_one_pow (Nat.odd_iff.mpr hm)
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    rw [hE, hO, sub_eq_add_neg]
  refine ⟨hsum, ?_⟩
  by_cases hS : S = ∅
  · subst hS
    simp only [Finset.card_empty, pow_zero] at hsum hdiff ⊢
    omega
  · simp only [hS, ite_false] at hdiff
    omega

lemma delta_bit_bounds [DecidableRel r] (f : Finset (Fin p) → Bool) (A : Finset (Fin p)) :
    let h : Finset (Fin p) → ℤ := fun X => if f X then 1 else 0
    0 ≤ ((slotsDef r A / 2 : Nat) : ℤ) + deltaDef r h A ∧
    ((slotsDef r A / 2 : Nat) : ℤ) + deltaDef r h A ≤ (slotsDef r A : ℤ) := by
  intro h
  set S := maxElts r A
  set E := S.powerset.filter (fun M => M.card % 2 = 0)
  set O := S.powerset.filter (fun M => M.card % 2 = 1)
  have hcounts := powerset_even_odd_counts S
  have hdisj : Disjoint E O := by
    rw [Finset.disjoint_left]
    intro M h1 h2
    rw [Finset.mem_filter] at h1 h2
    omega
  have hunion : E ∪ O = S.powerset := by
    ext M
    simp only [E, O, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hm
      rcases hm with ⟨hM, _⟩ | ⟨hM, _⟩ <;> exact hM
    · intro hM
      have hmod : M.card % 2 = 0 ∨ M.card % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · exact Or.inl ⟨hM, h0⟩
      · exact Or.inr ⟨hM, h1⟩
  have hdelta : deltaDef r h A =
      E.sum (fun M => h (A \ M)) - O.sum (fun M => h (A \ M)) := by
    unfold deltaDef
    rw [← hunion, Finset.sum_union hdisj]
    have hE : E.sum (fun M => (-1 : ℤ) ^ M.card * h (A \ M)) = E.sum (fun M => h (A \ M)) := by
      refine Finset.sum_congr rfl ?_
      intro M hM
      have hm : M.card % 2 = 0 := (Finset.mem_filter.mp hM).2
      rw [Even.neg_one_pow (Nat.even_iff.mpr hm), one_mul]
    have hO : O.sum (fun M => (-1 : ℤ) ^ M.card * h (A \ M)) = -(O.sum (fun M => h (A \ M))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro M hM
      have hm : M.card % 2 = 1 := (Finset.mem_filter.mp hM).2
      rw [Odd.neg_one_pow (Nat.odd_iff.mpr hm), neg_one_mul]
    rw [hE, hO, sub_eq_add_neg]
  have hE0 : 0 ≤ E.sum (fun M => h (A \ M)) := by
    refine Finset.sum_nonneg ?_
    intro M _
    dsimp only [h]
    split_ifs <;> norm_num
  have hE1 : E.sum (fun M => h (A \ M)) ≤ (E.card : ℤ) := by
    calc E.sum (fun M => h (A \ M)) ≤ E.sum (fun _ => (1 : ℤ)) := by
          refine Finset.sum_le_sum ?_
          intro M _
          dsimp only [h]
          split_ifs <;> norm_num
      _ = (E.card : ℤ) := by simp
  have hO0 : 0 ≤ O.sum (fun M => h (A \ M)) := by
    refine Finset.sum_nonneg ?_
    intro M _
    dsimp only [h]
    split_ifs <;> norm_num
  have hO1 : O.sum (fun M => h (A \ M)) ≤ (O.card : ℤ) := by
    calc O.sum (fun M => h (A \ M)) ≤ O.sum (fun _ => (1 : ℤ)) := by
          refine Finset.sum_le_sum ?_
          intro M _
          dsimp only [h]
          split_ifs <;> norm_num
      _ = (O.card : ℤ) := by simp
  have hslots : slotsDef r A = 2 ^ S.card := rfl
  have hOeq : (O.card : ℤ) = ((slotsDef r A / 2 : Nat) : ℤ) := by
    rw [hslots, hcounts.2]
  have hEO : (E.card : ℤ) + (O.card : ℤ) = (slotsDef r A : ℤ) := by
    rw [hslots, ← hcounts.1]
    norm_cast
  rw [hdelta]
  omega

lemma sum_powerset_two_pow {α : Type*} [DecidableEq α] (U : Finset α) :
    U.powerset.sum (fun A => 2 ^ A.card) = 3 ^ U.card := by
  induction U using Finset.induction_on with
  | empty =>
    simp
  | @insert a T ha ih =>
    rw [Finset.powerset_insert]
    have hdisj : Disjoint T.powerset (T.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro M hM1 hM2
      rw [Finset.mem_powerset] at hM1
      rw [Finset.mem_image] at hM2
      rcases hM2 with ⟨N, _, rfl⟩
      exact ha (hM1 (Finset.mem_insert_self a N))
    rw [Finset.sum_union hdisj]
    have hinj : Set.InjOn (insert a) (T.powerset : Set (Finset α)) := by
      intro M1 hM1 M2 hM2 heq
      have h1 : a ∉ M1 := fun h => ha (Finset.mem_powerset.mp hM1 h)
      have h2 : a ∉ M2 := fun h => ha (Finset.mem_powerset.mp hM2 h)
      have := congrArg (fun X => X.erase a) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    rw [Finset.sum_image hinj]
    have hmul : T.powerset.sum (fun M => 2 ^ (insert a M).card) =
        2 * T.powerset.sum (fun M => 2 ^ M.card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro M hM
      have haM : a ∉ M := fun h => ha (Finset.mem_powerset.mp hM h)
      rw [Finset.card_insert_of_notMem haM, pow_succ']
    rw [hmul, ih, Finset.card_insert_of_notMem ha, pow_succ']
    ring

lemma W_le_three_pow [DecidableRel r] [DecidablePred (idealDef r)] :
    (JSet r).sum (slotsDef r) ≤ 3 ^ p := by
  calc (JSet r).sum (slotsDef r)
      ≤ (JSet r).sum (fun A => 2 ^ A.card) := by
        refine Finset.sum_le_sum ?_
        intro A _
        exact Nat.pow_le_pow_right (by norm_num) (Finset.card_le_card (Finset.filter_subset _ _))
    _ ≤ (Finset.univ : Finset (Finset (Fin p))).sum (fun A => 2 ^ A.card) := by
        exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = (Finset.univ : Finset (Fin p)).powerset.sum (fun A => 2 ^ A.card) := by
        rw [Finset.powerset_univ]
    _ = 3 ^ p := by
        rw [sum_powerset_two_pow, Finset.card_univ, Fintype.card_fin]

lemma part2_lower_bound [DecidableRel r] [DecidablePred (idealDef r)]
    (hr_irrefl : ∀ i, ¬ r i i)
    (hr_trans : ∀ i j k, r i j → r j k → r i k)
    (b cap : Finset (Fin p) → Nat)
    (hcap : ∀ f : Finset (Fin p) → Bool, ∃ t : Finset (Fin p) → Nat,
      (∀ A ∈ JSet r, t A ≤ cap A) ∧
      ∀ X ∈ JSet r, ((JSet r).filter (fun A => A ⊆ X)).sum t = b X + if f X then 1 else 0) :
    ∀ A ∈ JSet r, slotsDef r A ≤ cap A := by
  intro A hA
  let fMax : Finset (Fin p) → Bool := fun X => decide ((A \ X).card % 2 = 0)
  let fMin : Finset (Fin p) → Bool := fun X => decide ((A \ X).card % 2 = 1)
  rcases hcap fMax with ⟨tMax, htMaxCap, htMaxSum⟩
  rcases hcap fMin with ⟨tMin, _, htMinSum⟩
  have hrecMax := mobius_recovery r hr_irrefl hr_trans
    (fun B => (tMax B : ℤ))
    (fun X => (b X : ℤ) + (if fMax X then 1 else 0))
    (fun X hX => by
      have h := htMaxSum X hX
      have hz : ((((JSet r).filter (fun B => B ⊆ X)).sum tMax : Nat) : ℤ) =
          (b X : ℤ) + (if fMax X then (1 : ℤ) else 0) := by
        rw [h]
        split_ifs <;> push_cast <;> rfl
      rw [Nat.cast_sum] at hz
      exact hz)
    A hA
  have hrecMin := mobius_recovery r hr_irrefl hr_trans
    (fun B => (tMin B : ℤ))
    (fun X => (b X : ℤ) + (if fMin X then 1 else 0))
    (fun X hX => by
      have h := htMinSum X hX
      have hz : ((((JSet r).filter (fun B => B ⊆ X)).sum tMin : Nat) : ℤ) =
          (b X : ℤ) + (if fMin X then (1 : ℤ) else 0) := by
        rw [h]
        split_ifs <;> push_cast <;> rfl
      rw [Nat.cast_sum] at hz
      exact hz)
    A hA
  have hsub : (tMax A : ℤ) - (tMin A : ℤ) =
      (maxElts r A).powerset.sum (fun M =>
        (-1 : ℤ) ^ M.card * ((if fMax (A \ M) then (1 : ℤ) else 0) -
          (if fMin (A \ M) then (1 : ℤ) else 0))) := by
    rw [hrecMax, hrecMin, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro M _
    ring
  have hterm : ∀ M ∈ (maxElts r A).powerset,
      (-1 : ℤ) ^ M.card * ((if fMax (A \ M) then (1 : ℤ) else 0) -
        (if fMin (A \ M) then (1 : ℤ) else 0)) = 1 := by
    intro M hM
    have hMA : M ⊆ A := Finset.Subset.trans (Finset.mem_powerset.mp hM) (Finset.filter_subset _ _)
    have hAA : A \ (A \ M) = M := Finset.sdiff_sdiff_eq_self hMA
    have hmod : M.card % 2 = 0 ∨ M.card % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · have hf1 : fMax (A \ M) = true := by simp [fMax, hAA, h0]
      have hf2 : fMin (A \ M) = false := by simp [fMin, hAA, h0]
      rw [hf1, hf2, Even.neg_one_pow (Nat.even_iff.mpr h0)]
      norm_num
    · have hf1 : fMax (A \ M) = false := by simp [fMax, hAA, h1]
      have hf2 : fMin (A \ M) = true := by simp [fMin, hAA, h1]
      rw [hf1, hf2, Odd.neg_one_pow (Nat.odd_iff.mpr h1)]
      norm_num
  have hdiffEq : (tMax A : ℤ) - (tMin A : ℤ) = (slotsDef r A : ℤ) := by
    rw [hsub, Finset.sum_congr rfl hterm]
    simp [slotsDef]
  have hle : (slotsDef r A : ℤ) ≤ (cap A : ℤ) := by
    have hcapA : (tMax A : ℤ) ≤ (cap A : ℤ) := by exact_mod_cast htMaxCap A hA
    have hnonneg : (0 : ℤ) ≤ (tMin A : ℤ) := Nat.cast_nonneg _
    omega
  exact_mod_cast hle

end Poset

section Graph

variable {p W : Nat}

def sV (i : Fin p) : Fin (2 * (p + W)) :=
  ⟨i.val, by omega⟩

def lV (k : Fin W) : Fin (2 * (p + W)) :=
  ⟨p + k.val, by omega⟩

def s'V (i : Fin p) : Fin (2 * (p + W)) :=
  ⟨p + W + i.val, by omega⟩

def dV (k : Fin W) : Fin (2 * (p + W)) :=
  ⟨2 * p + W + k.val, by omega⟩

lemma sV_inj : Function.Injective (@sV p W) := by
  intro i j h
  ext
  simpa [sV] using congrArg Fin.val h

lemma lV_inj : Function.Injective (@lV p W) := by
  intro i j h
  ext
  simpa [lV] using congrArg Fin.val h

lemma s'V_inj : Function.Injective (@s'V p W) := by
  intro i j h
  ext
  simpa [s'V] using congrArg Fin.val h

lemma dV_inj : Function.Injective (@dV p W) := by
  intro i j h
  ext
  simpa [dV] using congrArg Fin.val h

lemma sV_ne_lV (i : Fin p) (k : Fin W) : sV i ≠ lV k := by
  intro h; have := congrArg Fin.val h; simp [sV, lV] at this; omega

lemma sV_ne_s'V (i j : Fin p) : sV (W := W) i ≠ s'V (W := W) j := by
  intro h; have := congrArg Fin.val h; simp [sV, s'V] at this; omega

lemma sV_ne_dV (i : Fin p) (k : Fin W) : sV i ≠ dV k := by
  intro h; have := congrArg Fin.val h; simp [sV, dV] at this; omega

lemma lV_ne_s'V (k : Fin W) (i : Fin p) : lV k ≠ s'V i := by
  intro h; have := congrArg Fin.val h; simp [lV, s'V] at this; omega

lemma lV_ne_dV (k1 k2 : Fin W) : lV (p := p) k1 ≠ dV (p := p) k2 := by
  intro h; have := congrArg Fin.val h; simp [lV, dV] at this; omega

lemma s'V_ne_dV (i : Fin p) (k : Fin W) : s'V i ≠ dV k := by
  intro h; have := congrArg Fin.val h; simp [s'V, dV] at this; omega

def wV (a : Fin p → Nat) (v : Fin (2 * (p + W))) : Nat :=
  if h1 : v.val < p then a ⟨v.val, h1⟩
  else if h2 : v.val < p + W then 1
  else if h3 : v.val < 2 * p + W then a ⟨v.val - (p + W), by omega⟩
  else 1

lemma wV_s (a : Fin p → Nat) (i : Fin p) : wV (W := W) a (sV i) = a i := by
  unfold wV sV
  simp [i.isLt]

lemma wV_l (a : Fin p → Nat) (k : Fin W) : wV (p := p) a (lV k) = 1 := by
  unfold wV lV
  have h1 : ¬ (p + k.val < p) := by omega
  have h2 : p + k.val < p + W := by omega
  simp [h1, h2]

lemma wV_s' (a : Fin p → Nat) (i : Fin p) : wV (W := W) a (s'V i) = a i := by
  unfold wV s'V
  have h1 : ¬ (p + W + i.val < p) := by omega
  have h2 : ¬ (p + W + i.val < p + W) := by omega
  have h3 : p + W + i.val < 2 * p + W := by omega
  simp [h1, h2, h3]

lemma wV_d (a : Fin p → Nat) (k : Fin W) : wV (p := p) a (dV k) = 1 := by
  unfold wV dV
  have h1 : ¬ (2 * p + W + k.val < p) := by omega
  have h2 : ¬ (2 * p + W + k.val < p + W) := by omega
  have h3 : ¬ (2 * p + W + k.val < 2 * p + W) := by omega
  simp [h1, h2, h3]

lemma wV_pos (a : Fin p → Nat) (ha : ∀ i, 0 < a i) (v : Fin (2 * (p + W))) : 0 < wV a v := by
  unfold wV
  split_ifs with h1 h2 h3
  · exact ha _
  · omega
  · exact ha _
  · omega

lemma sum_univ_four (g : Fin (2 * (p + W)) → Nat) :
    Finset.univ.sum g =
      Finset.univ.sum (fun i : Fin p => g (sV i) + g (s'V i)) +
      Finset.univ.sum (fun k : Fin W => g (lV k) + g (dV k)) := by
  set Us : Finset (Fin (2 * (p + W))) := Finset.univ.image sV
  set Ul : Finset (Fin (2 * (p + W))) := Finset.univ.image lV
  set Us' : Finset (Fin (2 * (p + W))) := Finset.univ.image s'V
  set Ud : Finset (Fin (2 * (p + W))) := Finset.univ.image dV
  have hunion : Us ∪ Ul ∪ Us' ∪ Ud = Finset.univ := by
    ext v
    simp only [Us, Ul, Us', Ud, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    by_cases h1 : v.val < p
    · exact Or.inl (Or.inl (Or.inl ⟨⟨v.val, h1⟩, Fin.ext rfl⟩))
    · by_cases h2 : v.val < p + W
      · exact Or.inl (Or.inl (Or.inr ⟨⟨v.val - p, by omega⟩, Fin.ext (by simp [lV]; omega)⟩))
      · by_cases h3 : v.val < 2 * p + W
        · exact Or.inl (Or.inr ⟨⟨v.val - (p + W), by omega⟩, Fin.ext (by simp [s'V]; omega)⟩)
        · exact Or.inr ⟨⟨v.val - (2 * p + W), by omega⟩, Fin.ext (by simp [dV]; omega)⟩
  have hd1 : Disjoint Us Ul := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨k, _, hk⟩
    exact sV_ne_lV i k hk.symm
  have hd2 : Disjoint (Us ∪ Ul) Us' := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
    rcases Finset.mem_union.mp h1 with h1a | h1b
    · rcases Finset.mem_image.mp h1a with ⟨i, _, hi⟩
      exact sV_ne_s'V i j hi
    · rcases Finset.mem_image.mp h1b with ⟨k, _, hk⟩
      exact lV_ne_s'V k j hk
  have hd3 : Disjoint (Us ∪ Ul ∪ Us') Ud := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    rcases Finset.mem_image.mp h2 with ⟨k2, _, rfl⟩
    rcases Finset.mem_union.mp h1 with h1ab | h1c
    · rcases Finset.mem_union.mp h1ab with h1a | h1b
      · rcases Finset.mem_image.mp h1a with ⟨i, _, hi⟩
        exact sV_ne_dV i k2 hi
      · rcases Finset.mem_image.mp h1b with ⟨k1, _, hk⟩
        exact lV_ne_dV k1 k2 hk
    · rcases Finset.mem_image.mp h1c with ⟨i, _, hi⟩
      exact s'V_ne_dV i k2 hi
  rw [← hunion, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
  rw [Finset.sum_image (fun x _ y _ h => sV_inj h)]
  rw [Finset.sum_image (fun x _ y _ h => lV_inj h)]
  rw [Finset.sum_image (fun x _ y _ h => s'V_inj h)]
  rw [Finset.sum_image (fun x _ y _ h => dV_inj h)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  omega

def makeCover (X : Finset (Fin p)) (K : Finset (Fin W)) : Finset (Fin (2 * (p + W))) :=
  (Finset.univ.filter (fun i : Fin p => i ∉ X)).image sV ∪
  X.image s'V ∪
  (Finset.univ.filter (fun k : Fin W => k ∉ K)).image lV ∪
  K.image dV

lemma sV_mem_makeCover (X : Finset (Fin p)) (K : Finset (Fin W)) (i : Fin p) :
    sV i ∈ makeCover X K ↔ i ∉ X := by
  simp only [makeCover, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    rcases h with ((⟨j, hj, hjeq⟩ | ⟨j, _, hjeq⟩) | ⟨k, _, hkeq⟩) | ⟨k, _, hkeq⟩
    · rw [← sV_inj hjeq]; exact hj
    · exact absurd hjeq.symm (sV_ne_s'V i j)
    · exact absurd hkeq.symm (sV_ne_lV i k)
    · exact absurd hkeq.symm (sV_ne_dV i k)
  · intro hi
    exact Or.inl (Or.inl (Or.inl ⟨i, hi, rfl⟩))

lemma s'V_mem_makeCover (X : Finset (Fin p)) (K : Finset (Fin W)) (i : Fin p) :
    s'V i ∈ makeCover X K ↔ i ∈ X := by
  simp only [makeCover, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    rcases h with ((⟨j, _, hjeq⟩ | ⟨j, hj, hjeq⟩) | ⟨k, _, hkeq⟩) | ⟨k, _, hkeq⟩
    · exact absurd hjeq (sV_ne_s'V j i)
    · rw [← s'V_inj hjeq]; exact hj
    · exact absurd hkeq (lV_ne_s'V k i)
    · exact absurd hkeq.symm (s'V_ne_dV i k)
  · intro hi
    exact Or.inl (Or.inl (Or.inr ⟨i, hi, rfl⟩))

lemma lV_mem_makeCover (X : Finset (Fin p)) (K : Finset (Fin W)) (k : Fin W) :
    lV k ∈ makeCover X K ↔ k ∉ K := by
  simp only [makeCover, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    rcases h with ((⟨j, _, hjeq⟩ | ⟨j, _, hjeq⟩) | ⟨k', hk', hkeq⟩) | ⟨k', _, hkeq⟩
    · exact absurd hjeq (sV_ne_lV j k)
    · exact absurd hjeq.symm (lV_ne_s'V k j)
    · rw [← lV_inj hkeq]; exact hk'
    · exact absurd hkeq.symm (lV_ne_dV k k')
  · intro hk
    exact Or.inl (Or.inr ⟨k, hk, rfl⟩)

lemma dV_mem_makeCover (X : Finset (Fin p)) (K : Finset (Fin W)) (k : Fin W) :
    dV k ∈ makeCover X K ↔ k ∈ K := by
  simp only [makeCover, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    rcases h with ((⟨j, _, hjeq⟩ | ⟨j, _, hjeq⟩) | ⟨k', _, hkeq⟩) | ⟨k', hk', hkeq⟩
    · exact absurd hjeq (sV_ne_dV j k)
    · exact absurd hjeq (s'V_ne_dV j k)
    · exact absurd hkeq (lV_ne_dV k' k)
    · rw [← dV_inj hkeq]; exact hk'
  · intro hk
    exact Or.inr ⟨k, hk, rfl⟩

lemma cover_ext_four {C1 C2 : Finset (Fin (2 * (p + W)))}
    (hs : ∀ i : Fin p, sV i ∈ C1 ↔ sV i ∈ C2)
    (hs' : ∀ i : Fin p, s'V i ∈ C1 ↔ s'V i ∈ C2)
    (hl : ∀ k : Fin W, lV k ∈ C1 ↔ lV k ∈ C2)
    (hd : ∀ k : Fin W, dV k ∈ C1 ↔ dV k ∈ C2) : C1 = C2 := by
  ext v
  by_cases h1 : v.val < p
  · have hv : v = sV ⟨v.val, h1⟩ := Fin.ext rfl
    rw [hv]; exact hs _
  · by_cases h2 : v.val < p + W
    · have hv : v = lV ⟨v.val - p, by omega⟩ := Fin.ext (by simp [lV]; omega)
      rw [hv]; exact hl _
    · by_cases h3 : v.val < 2 * p + W
      · have hv : v = s'V ⟨v.val - (p + W), by omega⟩ := Fin.ext (by simp [s'V]; omega)
        rw [hv]; exact hs' _
      · have hv : v = dV ⟨v.val - (2 * p + W), by omega⟩ := Fin.ext (by simp [dV]; omega)
        rw [hv]; exact hd _

def setS (p W : Nat) : Finset (Fin (2 * (p + W))) :=
  Finset.univ.filter (fun v => v.val < p + W)

def setD (p W : Nat) : Finset (Fin (2 * (p + W))) :=
  Finset.univ.image (@dV p W)

def graphG (r : Fin p → Fin p → Prop) [DecidableRel r]
    (owner : Fin W → Finset (Fin p)) :
    Finset (Fin (2 * (p + W)) × Fin (2 * (p + W))) :=
  Finset.univ.image (fun i : Fin p => (sV i, s'V i)) ∪
  Finset.univ.image (fun k : Fin W => (lV k, dV k)) ∪
  ((Finset.univ ×ˢ Finset.univ).filter (fun ij : Fin p × Fin p => r ij.1 ij.2)).image
    (fun ij => (sV ij.2, s'V ij.1)) ∪
  ((Finset.univ ×ˢ Finset.univ).filter (fun ki : Fin W × Fin p => ki.2 ∈ owner ki.1)).image
    (fun ki => (lV ki.1, s'V ki.2))

lemma graphG_bip (r : Fin p → Fin p → Prop) [DecidableRel r]
    (owner : Fin W → Finset (Fin p)) :
    ∀ e ∈ graphG r owner, e.1 < e.2 ∧ (e.1 ∈ setS p W ↔ e.2 ∉ setS p W) := by
  have hbip : ∀ u v : Fin (2 * (p + W)), u.val < p + W → p + W ≤ v.val →
      u < v ∧ (u ∈ setS p W ↔ v ∉ setS p W) := by
    intro u v hu hv
    refine ⟨Fin.lt_def.mpr (by omega), ?_⟩
    simp only [setS, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  intro e he
  simp only [graphG, Finset.mem_union, Finset.mem_image] at he
  rcases he with ((⟨i, _, rfl⟩ | ⟨k, _, rfl⟩) | ⟨ij, _, rfl⟩) | ⟨ki, _, rfl⟩
  · exact hbip _ _ (by dsimp [sV]; omega) (by dsimp [s'V]; omega)
  · exact hbip _ _ (by dsimp [lV]; omega) (by dsimp [dV]; omega)
  · exact hbip _ _ (by dsimp [sV]; omega) (by dsimp [s'V]; omega)
  · exact hbip _ _ (by dsimp [lV]; omega) (by dsimp [s'V]; omega)

lemma cost_decomp (a : Fin p → Nat)
    (R : Finset (Fin (2 * (p + W)))) (hRD : R ⊆ setD p W)
    (C : Finset (Fin (2 * (p + W)))) :
    C.sum (fun v => wV (W := W) a v + if v ∈ R then 1 else 0) =
      Finset.univ.sum (fun i : Fin p =>
        (if sV i ∈ C then a i else 0) + (if s'V i ∈ C then a i else 0)) +
      Finset.univ.sum (fun k : Fin W =>
        (if lV k ∈ C then 1 else 0) +
        (if dV k ∈ C then 1 + if dV k ∈ R then 1 else 0 else 0)) := by
  have hs_not_R : ∀ i : Fin p, sV (W := W) i ∉ R := by
    intro i hi
    rcases Finset.mem_image.mp (hRD hi) with ⟨k, _, hk⟩
    exact sV_ne_dV i k hk.symm
  have hs'_not_R : ∀ i : Fin p, s'V (W := W) i ∉ R := by
    intro i hi
    rcases Finset.mem_image.mp (hRD hi) with ⟨k, _, hk⟩
    exact s'V_ne_dV i k hk.symm
  have hl_not_R : ∀ k : Fin W, lV (p := p) k ∉ R := by
    intro k hk
    rcases Finset.mem_image.mp (hRD hk) with ⟨k', _, hk'⟩
    exact lV_ne_dV k k' hk'.symm
  have h1 : C.sum (fun v => wV (W := W) a v + if v ∈ R then 1 else 0) =
      Finset.univ.sum (fun v => if v ∈ C then wV (W := W) a v + if v ∈ R then 1 else 0 else 0) := by
    rw [← Finset.sum_filter]
    congr 1
    ext v
    simp
  rw [h1, sum_univ_four]
  congr 1
  · refine Finset.sum_congr rfl ?_
    intro i _
    simp [wV_s, wV_s', hs_not_R i, hs'_not_R i]
  · refine Finset.sum_congr rfl ?_
    intro k _
    simp [wV_l, wV_d, hl_not_R k]

lemma pairS_ge (r : Fin p → Fin p → Prop) [DecidableRel r]
    (owner : Fin W → Finset (Fin p)) (a : Fin p → Nat)
    (C : Finset (Fin (2 * (p + W))))
    (hC : ∀ e ∈ graphG r owner, e.1 ∈ C ∨ e.2 ∈ C) (i : Fin p) :
    a i ≤ (if sV i ∈ C then a i else 0) + (if s'V i ∈ C then a i else 0) := by
  have hedge : (sV i, s'V i) ∈ graphG r owner := by
    simp only [graphG, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
  rcases hC _ hedge with h1 | h2
  · simp [h1]
  · simp [h2]

lemma pairL_ge (r : Fin p → Fin p → Prop) [DecidableRel r]
    (owner : Fin W → Finset (Fin p))
    (R C : Finset (Fin (2 * (p + W))))
    (hC : ∀ e ∈ graphG r owner, e.1 ∈ C ∨ e.2 ∈ C) (k : Fin W) :
    1 ≤ (if lV k ∈ C then 1 else 0) +
        (if dV k ∈ C then 1 + if dV k ∈ R then 1 else 0 else 0) := by
  have hedge : (lV k, dV k) ∈ graphG r owner := by
    simp only [graphG, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inr (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)))
  rcases hC _ hedge with h1 | h2
  · simp [h1]
  · simp [h2]; omega

lemma floorCost_le_cost (r : Fin p → Fin p → Prop) [DecidableRel r]
    (owner : Fin W → Finset (Fin p)) (a : Fin p → Nat)
    (R : Finset (Fin (2 * (p + W)))) (hRD : R ⊆ setD p W)
    (C : Finset (Fin (2 * (p + W))))
    (hC : ∀ e ∈ graphG r owner, e.1 ∈ C ∨ e.2 ∈ C) :
    Finset.univ.sum a + W ≤ C.sum (fun v => wV (W := W) a v + if v ∈ R then 1 else 0) := by
  rw [cost_decomp a R hRD C]
  have hS_le : Finset.univ.sum a ≤
      Finset.univ.sum (fun i : Fin p =>
        (if sV i ∈ C then a i else 0) + (if s'V i ∈ C then a i else 0)) :=
    Finset.sum_le_sum (fun i _ => pairS_ge r owner a C hC i)
  have hL_le : W ≤
      Finset.univ.sum (fun k : Fin W =>
        (if lV k ∈ C then 1 else 0) +
        (if dV k ∈ C then 1 + if dV k ∈ R then 1 else 0 else 0)) := by
    calc W = Finset.univ.sum (fun _ : Fin W => 1) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun k _ => pairL_ge r owner R C hC k)
  omega

lemma cover_char (r : Fin p → Fin p → Prop) [DecidableRel r]
    (owner : Fin W → Finset (Fin p)) (a : Fin p → Nat) (ha : ∀ i, 0 < a i)
    (R : Finset (Fin (2 * (p + W)))) (hRD : R ⊆ setD p W)
    (X : Finset (Fin p)) (C : Finset (Fin (2 * (p + W)))) :
    ((∀ e ∈ graphG r owner, e.1 ∈ C ∨ e.2 ∈ C) ∧
      C.sum (fun v => wV (W := W) a v + if v ∈ R then 1 else 0) = Finset.univ.sum a + W ∧
      Finset.univ.filter (fun i : Fin p => sV (W := W) i ∉ C) = X) ↔
    (idealDef r X ∧
      (∀ i : Fin p, sV i ∈ C ↔ i ∉ X) ∧
      (∀ i : Fin p, s'V i ∈ C ↔ i ∈ X) ∧
      (∀ k : Fin W, lV k ∈ C ↔ dV k ∉ C) ∧
      (∀ k : Fin W, dV k ∈ C → k ∈ Finset.univ.filter (fun k : Fin W => owner k ⊆ X ∧ dV k ∉ R))) := by
  set free : Finset (Fin W) := Finset.univ.filter (fun k : Fin W => owner k ⊆ X ∧ dV k ∉ R)
  constructor
  · rintro ⟨hC, hcostEq, hXeq⟩
    have hS_le : Finset.univ.sum a ≤
        Finset.univ.sum (fun i : Fin p =>
          (if sV i ∈ C then a i else 0) + (if s'V i ∈ C then a i else 0)) :=
      Finset.sum_le_sum (fun i _ => pairS_ge r owner a C hC i)
    have hL_le : Finset.univ.sum (fun _ : Fin W => 1) ≤
        Finset.univ.sum (fun k : Fin W =>
          (if lV k ∈ C then 1 else 0) +
          (if dV k ∈ C then 1 + if dV k ∈ R then 1 else 0 else 0)) :=
      Finset.sum_le_sum (fun k _ => pairL_ge r owner R C hC k)
    rw [cost_decomp a R hRD C] at hcostEq
    have hL_sum : Finset.univ.sum (fun _ : Fin W => 1) = W := by simp
    have hS_eq : Finset.univ.sum (fun i : Fin p =>
        (if sV i ∈ C then a i else 0) + (if s'V i ∈ C then a i else 0)) =
        Finset.univ.sum a := by omega
    have hL_eq : Finset.univ.sum (fun k : Fin W =>
        (if lV k ∈ C then 1 else 0) +
        (if dV k ∈ C then 1 + if dV k ∈ R then 1 else 0 else 0)) =
        Finset.univ.sum (fun _ : Fin W => 1) := by omega
    have hS_pt : ∀ i : Fin p,
        (if sV i ∈ C then a i else 0) + (if s'V i ∈ C then a i else 0) = a i := by
      have := (Finset.sum_eq_sum_iff_of_le (fun i _ => pairS_ge r owner a C hC i)).mp hS_eq.symm
      intro i
      exact (this i (Finset.mem_univ i)).symm
    have hL_pt : ∀ k : Fin W,
        (if lV k ∈ C then 1 else 0) +
        (if dV k ∈ C then 1 + if dV k ∈ R then 1 else 0 else 0) = 1 := by
      have := (Finset.sum_eq_sum_iff_of_le (fun k _ => pairL_ge r owner R C hC k)).mp hL_eq.symm
      intro k
      exact (this k (Finset.mem_univ k)).symm
    have hs_iff : ∀ i : Fin p, sV i ∈ C ↔ i ∉ X := by
      intro i
      rw [← hXeq, Finset.mem_filter]
      simp
    have hs'_iff : ∀ i : Fin p, s'V i ∈ C ↔ i ∈ X := by
      intro i
      have hpt := hS_pt i
      have hai := ha i
      have hsi := hs_iff i
      by_cases h1 : sV i ∈ C <;> by_cases h2 : s'V i ∈ C <;> simp [h1, h2] at hpt
      · omega
      · exact ⟨fun h => absurd h h2, fun hi => absurd hi (hsi.mp h1)⟩
      · exact ⟨fun _ => by_contra (fun hni => h1 (hsi.mpr hni)), fun _ => h2⟩
      · omega
    have hl_iff : ∀ k : Fin W, lV k ∈ C ↔ dV k ∉ C := by
      intro k
      have hpt := hL_pt k
      by_cases h1 : lV k ∈ C <;> by_cases h2 : dV k ∈ C <;> simp [h1, h2] at hpt ⊢
    have hd_not_R : ∀ k : Fin W, dV k ∈ C → dV k ∉ R := by
      intro k hdk hdr
      have hpt := hL_pt k
      by_cases h1 : lV k ∈ C <;> simp [h1, hdk, hdr] at hpt
    have hideal : idealDef r X := by
      intro i j hij hjX
      have hedge : (sV j, s'V i) ∈ graphG r owner := by
        simp only [graphG, Finset.mem_union]
        exact Or.inl (Or.inr (Finset.mem_image.mpr
          ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij⟩, rfl⟩))
      rcases hC _ hedge with hsj | hs'i
      · exact absurd hjX ((hs_iff j).mp hsj)
      · exact (hs'_iff i).mp hs'i
    have hdk_free : ∀ k : Fin W, dV k ∈ C → k ∈ free := by
      intro k hdk
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hd_not_R k hdk⟩
      intro i hi
      have hedge : (lV k, s'V i) ∈ graphG r owner := by
        simp only [graphG, Finset.mem_union]
        exact Or.inr (Finset.mem_image.mpr
          ⟨(k, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hi⟩, rfl⟩)
      rcases hC _ hedge with hlk | hs'i
      · exact absurd hdk ((hl_iff k).mp hlk)
      · exact (hs'_iff i).mp hs'i
    exact ⟨hideal, hs_iff, hs'_iff, hl_iff, hdk_free⟩
  · rintro ⟨hideal, hs_iff, hs'_iff, hl_iff, hdk_free⟩
    have hhitC : ∀ e ∈ graphG r owner, e.1 ∈ C ∨ e.2 ∈ C := by
      intro e he
      simp only [graphG, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_univ, true_and] at he
      rcases he with ((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨ij, hij, rfl⟩) | ⟨ki, hki, rfl⟩
      · by_cases hi : i ∈ X
        · exact Or.inr ((hs'_iff i).mpr hi)
        · exact Or.inl ((hs_iff i).mpr hi)
      · by_cases hk : dV k ∈ C
        · exact Or.inr hk
        · exact Or.inl ((hl_iff k).mpr hk)
      · by_cases hj : ij.2 ∈ X
        · exact Or.inr ((hs'_iff ij.1).mpr (hideal ij.1 ij.2 hij hj))
        · exact Or.inl ((hs_iff ij.2).mpr hj)
      · by_cases hk : dV ki.1 ∈ C
        · have hkf := Finset.mem_filter.mp (hdk_free ki.1 hk)
          exact Or.inr ((hs'_iff ki.2).mpr (hkf.2.1 hki))
        · exact Or.inl ((hl_iff ki.1).mpr hk)
    have hcostC : C.sum (fun v => wV (W := W) a v + if v ∈ R then 1 else 0) =
        Finset.univ.sum a + W := by
      rw [cost_decomp a R hRD C]
      have hS : Finset.univ.sum (fun i : Fin p =>
          (if sV i ∈ C then a i else 0) + (if s'V i ∈ C then a i else 0)) =
          Finset.univ.sum a := by
        refine Finset.sum_congr rfl ?_
        intro i _
        by_cases hi : i ∈ X
        · have h1 : sV i ∉ C := fun h => (hs_iff i).mp h hi
          have h2 : s'V i ∈ C := (hs'_iff i).mpr hi
          simp [h1, h2]
        · have h1 : sV i ∈ C := (hs_iff i).mpr hi
          have h2 : s'V i ∉ C := fun h => hi ((hs'_iff i).mp h)
          simp [h1, h2]
      have hL : Finset.univ.sum (fun k : Fin W =>
          (if lV k ∈ C then 1 else 0) +
          (if dV k ∈ C then 1 + if dV k ∈ R then 1 else 0 else 0)) = W := by
        calc Finset.univ.sum (fun k : Fin W =>
              (if lV k ∈ C then 1 else 0) +
              (if dV k ∈ C then 1 + if dV k ∈ R then 1 else 0 else 0))
            = Finset.univ.sum (fun _ : Fin W => 1) := by
              refine Finset.sum_congr rfl ?_
              intro k _
              by_cases hk : dV k ∈ C
              · have h1 : lV k ∉ C := fun h => (hl_iff k).mp h hk
                have h2 : dV k ∉ R := (Finset.mem_filter.mp (hdk_free k hk)).2.2
                simp [hk, h1, h2]
              · have h1 : lV k ∈ C := (hl_iff k).mpr hk
                simp [hk, h1]
          _ = W := by simp
      rw [hS, hL]
    have hXeqC : Finset.univ.filter (fun i : Fin p => sV (W := W) i ∉ C) = X := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs_iff i, not_not]
    exact ⟨hhitC, hcostC, hXeqC⟩

lemma cover_card_eq (r : Fin p → Fin p → Prop) [DecidableRel r] [DecidablePred (idealDef r)]
    (owner : Fin W → Finset (Fin p)) (a : Fin p → Nat) (ha : ∀ i, 0 < a i)
    (R : Finset (Fin (2 * (p + W)))) (hRD : R ⊆ setD p W)
    (X : Finset (Fin p)) :
    (Finset.univ.filter (fun C : Finset (Fin (2 * (p + W))) =>
      (∀ e ∈ graphG r owner, e.1 ∈ C ∨ e.2 ∈ C) ∧
      C.sum (fun v => wV (W := W) a v + if v ∈ R then 1 else 0) = Finset.univ.sum a + W ∧
      Finset.univ.filter (fun i : Fin p => sV (W := W) i ∉ C) = X)).card =
    if idealDef r X then
      2 ^ (Finset.univ.filter (fun k : Fin W => owner k ⊆ X ∧ dV k ∉ R)).card
    else 0 := by
  set free : Finset (Fin W) := Finset.univ.filter (fun k : Fin W => owner k ⊆ X ∧ dV k ∉ R)
  by_cases hX_ideal : idealDef r X
  · simp only [hX_ideal, ite_true]
    rw [← Finset.card_powerset]
    refine Finset.card_bij (fun C _ => Finset.univ.filter (fun k : Fin W => dV k ∈ C)) ?_ ?_ ?_
    · intro C hC
      have hc := (cover_char r owner a ha R hRD X C).mp (Finset.mem_filter.mp hC).2
      rw [Finset.mem_powerset]
      intro k hk
      exact hc.2.2.2.2 k (Finset.mem_filter.mp hk).2
    · intro C1 hC1 C2 hC2 heq
      have hc1 := (cover_char r owner a ha R hRD X C1).mp (Finset.mem_filter.mp hC1).2
      have hc2 := (cover_char r owner a ha R hRD X C2).mp (Finset.mem_filter.mp hC2).2
      have hd_iff : ∀ k : Fin W, dV k ∈ C1 ↔ dV k ∈ C2 := by
        intro k
        have := Finset.ext_iff.mp heq k
        simpa using this
      exact cover_ext_four
        (fun i => (hc1.2.1 i).trans (hc2.2.1 i).symm)
        (fun i => (hc1.2.2.1 i).trans (hc2.2.2.1 i).symm)
        (fun k => (hc1.2.2.2.1 k).trans ((not_congr (hd_iff k)).trans (hc2.2.2.2.1 k).symm))
        hd_iff
    · intro K hK
      rw [Finset.mem_powerset] at hK
      refine ⟨makeCover X K, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (cover_char r owner a ha R hRD X _).mpr ?_⟩
        refine ⟨hX_ideal,
          sV_mem_makeCover X K,
          s'V_mem_makeCover X K,
          fun k => by rw [lV_mem_makeCover, dV_mem_makeCover],
          fun k hk => hK ((dV_mem_makeCover X K k).mp hk)⟩
      · ext k
        simp [dV_mem_makeCover]
  · simp only [hX_ideal, ite_false]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro C _ hC
    exact hX_ideal ((cover_char r owner a ha R hRD X C).mp hC).1

lemma part1_exists (r : Fin p → Fin p → Prop) [DecidableRel r] [DecidablePred (idealDef r)]
    (a : Fin p → Nat) (ha : ∀ i, 0 < a i)
    (hr_irrefl : ∀ i, ¬ r i i)
    (hr_trans : ∀ i j k, r i j → r j k → r i k) :
    let W := (JSet r).sum (slotsDef r)
    let base := fun (X : Finset (Fin p)) => ((JSet r).filter (fun A => A ⊆ X)).sum (fun A => slotsDef r A / 2)
    let bit := fun (f : Finset (Fin p) → Bool) (X : Finset (Fin p)) => if f X then 1 else 0
    ∃ (n : Nat) (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
      (w : Fin n → Nat) (S D : Finset (Fin n)),
      n = 2 * (p + W) ∧ W ≤ 3 ^ p ∧ D.card = W ∧ Function.Injective s ∧
      (∀ i, w (s i) = a i ∧ s i ∈ S) ∧ (∀ t ∈ D, w t = 1 ∧ t ∉ S) ∧
      (∀ t, 0 < w t) ∧ (∀ e ∈ G, e.1 < e.2 ∧ (e.1 ∈ S ↔ e.2 ∉ S)) ∧
      ∀ f : Finset (Fin p) → Bool, ∃ R : Finset (Fin n), R ⊆ D ∧
        let cost := fun (C : Finset (Fin n)) => C.sum (fun i => w i + if i ∈ R then 1 else 0)
        let floorCost := Finset.univ.sum a + W
        let hit := fun (C : Finset (Fin n)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
        (∀ C, hit C → floorCost ≤ cost C) ∧
        ∀ X : Finset (Fin p), (Finset.univ.filter (fun C : Finset (Fin n) =>
          hit C ∧ cost C = floorCost ∧ Finset.univ.filter (fun i => s i ∉ C) = X)).card =
          if idealDef r X then 2 ^ (base X + bit f X) else 0 := by
  intro W base bit
  let SlotSet : Finset ((A : Finset (Fin p)) × Nat) :=
    (JSet r).sigma (fun A => Finset.range (slotsDef r A))
  have hSlotCard : Fintype.card (Fin W) = Fintype.card {x // x ∈ SlotSet} := by
    rw [Fintype.card_fin, Fintype.card_coe]
    simp [SlotSet, Finset.card_sigma, W]
  let eW : Fin W ≃ {x // x ∈ SlotSet} := Fintype.equivOfCardEq hSlotCard
  let owner : Fin W → Finset (Fin p) := fun k => (eW k).val.1
  let slotIdx : Fin W → Nat := fun k => (eW k).val.2
  have howner_J : ∀ k : Fin W, owner k ∈ JSet r :=
    fun k => (Finset.mem_sigma.mp (eW k).property).1
  refine ⟨2 * (p + W), graphG r owner, sV, wV a, setS p W, setD p W, rfl, W_le_three_pow r, ?_,
    sV_inj, ?_, ?_, wV_pos a ha, graphG_bip r owner, ?_⟩
  · simp only [setD]
    rw [Finset.card_image_of_injective _ dV_inj, Finset.card_univ, Fintype.card_fin]
  · intro i
    refine ⟨wV_s a i, ?_⟩
    simp only [setS, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp [sV]
    omega
  · intro t ht
    rcases Finset.mem_image.mp ht with ⟨k, _, rfl⟩
    refine ⟨wV_d a k, ?_⟩
    simp only [setS, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp [dV]
    omega
  · intro f
    let hInt : Finset (Fin p) → ℤ := fun X => if f X then 1 else 0
    let tInt : Finset (Fin p) → ℤ := fun A =>
      ((slotsDef r A / 2 : Nat) : ℤ) + deltaDef r hInt A
    let tNat : Finset (Fin p) → Nat := fun A => (tInt A).toNat
    have htNat_cast : ∀ A, (tNat A : ℤ) = tInt A :=
      fun A => Int.toNat_of_nonneg (delta_bit_bounds r f A).1
    have htNat_le : ∀ A, tNat A ≤ slotsDef r A := by
      intro A
      have hle := (delta_bit_bounds r f A).2
      have hcast : (tNat A : ℤ) ≤ (slotsDef r A : ℤ) := by
        rw [htNat_cast A]
        exact hle
      exact_mod_cast hcast
    have htNat_sum : ∀ X ∈ JSet r,
        ((JSet r).filter (fun A => A ⊆ X)).sum tNat = base X + bit f X := by
      intro X hX
      have hdelta := mobius_delta_sum r hr_irrefl hr_trans hInt X hX
      have hz : ((((JSet r).filter (fun A => A ⊆ X)).sum tNat : Nat) : ℤ) =
          (base X : ℤ) + (bit f X : ℤ) := by
        rw [Nat.cast_sum]
        calc ((JSet r).filter (fun A => A ⊆ X)).sum (fun A => (tNat A : ℤ))
            = ((JSet r).filter (fun A => A ⊆ X)).sum tInt :=
              Finset.sum_congr rfl (fun A _ => htNat_cast A)
          _ = ((JSet r).filter (fun A => A ⊆ X)).sum (fun A => ((slotsDef r A / 2 : Nat) : ℤ)) +
              ((JSet r).filter (fun A => A ⊆ X)).sum (deltaDef r hInt) :=
              Finset.sum_add_distrib
          _ = (base X : ℤ) + (bit f X : ℤ) := by
              rw [hdelta]
              congr 1
              · dsimp only [base]
                rw [Nat.cast_sum]
              · dsimp only [hInt, bit]
                split_ifs <;> rfl
      exact_mod_cast hz
    let R_idx : Finset (Fin W) := Finset.univ.filter (fun k : Fin W => tNat (owner k) ≤ slotIdx k)
    let R : Finset (Fin (2 * (p + W))) := R_idx.image dV
    have hRD : R ⊆ setD p W := Finset.image_subset_image (Finset.subset_univ _)
    have hd_mem_R : ∀ k : Fin W, dV k ∈ R ↔ tNat (owner k) ≤ slotIdx k := by
      intro k
      simp only [R, R_idx, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k', hk', hkeq⟩
        rw [← dV_inj hkeq]
        exact hk'
      · intro hk
        exact ⟨k, hk, rfl⟩
    refine ⟨R, hRD, floorCost_le_cost r owner a R hRD, ?_⟩
    intro X
    rw [cover_card_eq r owner a ha R hRD X]
    by_cases hX_ideal : idealDef r X
    · simp only [hX_ideal, ite_true]
      congr 1
      have hXJ : X ∈ JSet r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX_ideal⟩
      let Target : Finset ((A : Finset (Fin p)) × Nat) :=
        ((JSet r).filter (fun A => A ⊆ X)).sigma (fun A => Finset.range (tNat A))
      have hcard_eq :
          (Finset.univ.filter (fun k : Fin W => owner k ⊆ X ∧ dV k ∉ R)).card = Target.card := by
        refine Finset.card_bij (fun k _ => (eW k).val) ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_filter] at hk
          have hk_lt : slotIdx k < tNat (owner k) := by
            have hnot := hk.2.2
            rw [hd_mem_R k] at hnot
            omega
          refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨howner_J k, hk.2.1⟩, ?_⟩
          exact Finset.mem_range.mpr hk_lt
        · intro k1 _ k2 _ heq
          exact eW.injective (Subtype.ext heq)
        · intro x hx
          rcases Finset.mem_sigma.mp hx with ⟨hxJ, hxM⟩
          rcases Finset.mem_filter.mp hxJ with ⟨hAJ, hAX⟩
          have hxSlot : x ∈ SlotSet := by
            refine Finset.mem_sigma.mpr ⟨hAJ, ?_⟩
            exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hxM) (htNat_le x.1))
          refine ⟨eW.symm ⟨x, hxSlot⟩, ?_, by simp⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · simp only [owner, Equiv.apply_symm_apply]
            exact hAX
          · rw [hd_mem_R]
            simp only [owner, slotIdx, Equiv.apply_symm_apply]
            have := Finset.mem_range.mp hxM
            omega
      rw [hcard_eq]
      simp only [Target, Finset.card_sigma, Finset.card_range]
      exact htNat_sum X hXJ
    · simp only [hX_ideal, ite_false]

end Graph

end PEqualNP.Outside.L_lib_1746

theorem PEqualNP.Outside.L_lib_1746 : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (p : Nat) (a : Fin p → Nat), (∀ i, 0 < a i) →
  let V := Fin p
  let Mask := Finset V
  ∀ r : V → V → Prop, (∀ i, ¬ r i i) →
  (∀ i j k, r i j → r j k → r i k) →
  let ideal := fun (X : Mask) => ∀ i j : V, r i j → j ∈ X → i ∈ X
  let J := Finset.univ.filter ideal
  let slots := fun (A : Mask) => 2^((A.filter (fun i => ∀ j ∈ A, ¬ r i j)).card)
  let W := J.sum slots
  let base := fun (X : Mask) => (J.filter (fun A => A ⊆ X)).sum (fun A => slots A / 2)
  let bit := fun (f : Mask → Bool) (X : Mask) => if f X then 1 else 0
  (∃ (n : Nat) (G : Finset (Fin n × Fin n)) (s : V → Fin n)
      (w : Fin n → Nat) (S D : Finset (Fin n)),
    n = 2*(p+W) ∧ W ≤ 3^p ∧ D.card = W ∧ Function.Injective s ∧
    (∀ i, w (s i) = a i ∧ s i ∈ S) ∧ (∀ t ∈ D, w t = 1 ∧ t ∉ S) ∧
    (∀ t, 0 < w t) ∧ (∀ e ∈ G, e.1 < e.2 ∧ (e.1 ∈ S ↔ e.2 ∉ S)) ∧
    ∀ f : Mask → Bool, ∃ R : Finset (Fin n), R ⊆ D ∧
      let cost := fun (C : Finset (Fin n)) => C.sum (fun i => w i + if i ∈ R then 1 else 0)
      let floorCost := Finset.univ.sum a + W
      let hit := fun (C : Finset (Fin n)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
      (∀ C, hit C → floorCost ≤ cost C) ∧
      ∀ X : Mask, (Finset.univ.filter (fun C : Finset (Fin n) =>
        hit C ∧ cost C = floorCost ∧ Finset.univ.filter (fun i => s i ∉ C) = X)).card =
        if ideal X then 2^(base X + bit f X) else 0) ∧
  (∀ (b cap : Mask → Nat),
    (∀ f : Mask → Bool, ∃ t : Mask → Nat, (∀ A ∈ J, t A ≤ cap A) ∧
      ∀ X ∈ J, (J.filter (fun A => A ⊆ X)).sum t = b X + bit f X) →
    ∀ A ∈ J, slots A ≤ cap A)
  ) := by
  intro p a ha V Mask r hr_irrefl hr_trans ideal J slots W base bit
  classical
  have hideal_eq : ∀ X : Finset (Fin p), ideal X ↔ PEqualNP.Outside.L_lib_1746.idealDef r X :=
    fun _ => Iff.rfl
  have hJ_eq : J = PEqualNP.Outside.L_lib_1746.JSet r := by
    ext X
    simp only [J, PEqualNP.Outside.L_lib_1746.JSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hideal_eq X
  have hslots_eq : ∀ A : Finset (Fin p), slots A = PEqualNP.Outside.L_lib_1746.slotsDef r A := by
    intro A
    dsimp only [slots, PEqualNP.Outside.L_lib_1746.slotsDef, PEqualNP.Outside.L_lib_1746.maxElts]
    congr 1
    exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
  have hW_eq : W = (PEqualNP.Outside.L_lib_1746.JSet r).sum (PEqualNP.Outside.L_lib_1746.slotsDef r) := by
    dsimp only [W]
    rw [hJ_eq]
    exact Finset.sum_congr rfl (fun A _ => hslots_eq A)
  have hbase_eq : ∀ X : Finset (Fin p),
      base X = ((PEqualNP.Outside.L_lib_1746.JSet r).filter (fun A => A ⊆ X)).sum
        (fun A => PEqualNP.Outside.L_lib_1746.slotsDef r A / 2) := by
    intro X
    dsimp only [base]
    rw [hJ_eq]
    have hfilt : (PEqualNP.Outside.L_lib_1746.JSet r).filter (fun A => A ⊆ X) =
        (PEqualNP.Outside.L_lib_1746.JSet r).filter (fun A => A ⊆ X) := by
      exact Finset.filter_congr_decidable _ _ _
    refine Finset.sum_congr (Finset.filter_congr_decidable _ _ _) ?_
    intro A _
    rw [hslots_eq A]
  constructor
  · rcases PEqualNP.Outside.L_lib_1746.part1_exists r a ha hr_irrefl hr_trans with
      ⟨n, G, s, w, S, D, hn, hW3, hDcard, hsinj, hws, hwd, hwpos, hGbip, hR⟩
    refine ⟨n, G, s, w, S, D, by rwa [hW_eq], by rwa [hW_eq], by rwa [hW_eq], hsinj,
      hws, hwd, hwpos, hGbip, ?_⟩
    intro f
    rcases hR f with ⟨R, hRD, hlower, hcount⟩
    refine ⟨R, hRD, ?_, ?_⟩
    · intro C hC
      have h := hlower C hC
      rw [← hW_eq] at h
      convert h using 1
      refine Finset.sum_congr rfl ?_
      intro i _
      congr 1
      by_cases hi : i ∈ R <;> simp [hi]
    · intro X
      have h := hcount X
      dsimp only at h ⊢
      trans (if PEqualNP.Outside.L_lib_1746.idealDef r X then
          2 ^ (((PEqualNP.Outside.L_lib_1746.JSet r).filter (fun A => A ⊆ X)).sum
            (fun A => PEqualNP.Outside.L_lib_1746.slotsDef r A / 2) +
            if f X = true then 1 else 0)
        else 0)
      · rw [← h]
        congr 1
        ext C
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hW_eq]
        constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, ?_, ?_⟩
        · convert h2 using 2
          congr 1
          split_ifs <;> rfl
        · rw [← h3]; ext i; simp
        · convert h2 using 2
          congr 1
          split_ifs <;> rfl
        · rw [← h3]; ext i; simp
      · rw [hbase_eq X]
        by_cases hX : ideal X
        · have hX' : PEqualNP.Outside.L_lib_1746.idealDef r X := (hideal_eq X).mp hX
          simp only [hX, hX', ite_true, bit]
          congr 2
          cases f X <;> simp
        · have hX' : ¬ PEqualNP.Outside.L_lib_1746.idealDef r X := fun h => hX ((hideal_eq X).mpr h)
          simp only [hX, hX', ite_false]
  · intro b cap hcap A hA
    rw [hslots_eq A]
    have hAJ : A ∈ PEqualNP.Outside.L_lib_1746.JSet r := by rwa [← hJ_eq]
    refine PEqualNP.Outside.L_lib_1746.part2_lower_bound r hr_irrefl hr_trans b cap ?_ A hAJ
    intro f
    rcases hcap f with ⟨t, htCap, htSum⟩
    refine ⟨t, fun B hB => htCap B (by rwa [hJ_eq]), fun X hX => ?_⟩
    have hXJ : X ∈ J := by rwa [hJ_eq]
    have hsum := htSum X hXJ
    dsimp only [bit] at hsum
    convert hsum using 1
    · congr 1
      ext B
      simp [hJ_eq]
    · congr 1
      cases f X <;> simp
