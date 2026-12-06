import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3292_aux

open scoped Classical

section Prob

variable {α : Type*}

noncomputable def prob (E : Finset α) (p : ℝ) (P : Finset α → Prop) : ℝ :=
  E.powerset.sum (fun h => if P h then p ^ h.card * (1 - p) ^ (E.card - h.card) else 0)

lemma weight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k n : ℕ) :
    0 ≤ p ^ k * (1 - p) ^ n := by
  have h1 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

lemma prob_nonneg (E : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P : Finset α → Prop) :
    0 ≤ prob E p P := by
  unfold prob
  apply Finset.sum_nonneg
  intro h _
  split_ifs
  · exact weight_nonneg hp0 hp1 _ _
  · exact le_rfl

lemma prob_mono (E : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {P Q : Finset α → Prop}
    (hPQ : ∀ h ∈ E.powerset, P h → Q h) :
    prob E p P ≤ prob E p Q := by
  unfold prob
  apply Finset.sum_le_sum
  intro h hh
  split_ifs with hP hQ hQ
  · exact le_rfl
  · exact absurd (hPQ h hh hP) hQ
  · exact weight_nonneg hp0 hp1 _ _
  · exact le_rfl

lemma prob_true (E : Finset α) (p : ℝ) :
    prob E p (fun _ => True) = 1 := by
  unfold prob
  simp only [↓reduceIte]
  induction E using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert]
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro h h1 h2
      rw [Finset.mem_powerset] at h1
      rw [Finset.mem_image] at h2
      rcases h2 with ⟨t, _, rfl⟩
      exact ha (h1 (Finset.mem_insert_self a t))
    rw [Finset.sum_union hdisj]
    have hcard_ins : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
    have hsum1 : ∑ h ∈ s.powerset, p ^ h.card * (1 - p) ^ ((insert a s).card - h.card) =
        (1 - p) * ∑ h ∈ s.powerset, p ^ h.card * (1 - p) ^ (s.card - h.card) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h hh
      rw [Finset.mem_powerset] at hh
      have hle : h.card ≤ s.card := Finset.card_le_card hh
      rw [hcard_ins, show s.card + 1 - h.card = (s.card - h.card) + 1 by omega, pow_succ]
      ring
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset α)) := by
      intro t1 ht1 t2 ht2 hEq
      rw [Finset.mem_coe, Finset.mem_powerset] at ht1 ht2
      have h1 : a ∉ t1 := fun h => ha (ht1 h)
      have h2 : a ∉ t2 := fun h => ha (ht2 h)
      have := congrArg (fun u => u.erase a) hEq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    have hsum2 : ∑ h ∈ s.powerset.image (insert a),
          p ^ h.card * (1 - p) ^ ((insert a s).card - h.card) =
        p * ∑ h ∈ s.powerset, p ^ h.card * (1 - p) ^ (s.card - h.card) := by
      rw [Finset.sum_image hinj, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h hh
      rw [Finset.mem_powerset] at hh
      have hna : a ∉ h := fun ha' => ha (hh ha')
      rw [Finset.card_insert_of_notMem hna, hcard_ins,
        show s.card + 1 - (h.card + 1) = s.card - h.card by omega, pow_succ]
      ring
    rw [hsum1, hsum2, ih]
    ring

lemma prob_add_compl (E : Finset α) (p : ℝ) (P : Finset α → Prop) :
    prob E p P + prob E p (fun h => ¬ P h) = 1 := by
  unfold prob
  rw [← Finset.sum_add_distrib]
  trans (∑ h ∈ E.powerset, p ^ h.card * (1 - p) ^ (E.card - h.card))
  · apply Finset.sum_congr rfl
    intro h _
    by_cases hP : P h <;> simp [hP]
  · simpa [prob] using prob_true E p

lemma prob_le_one (E : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P : Finset α → Prop) :
    prob E p P ≤ 1 := by
  have h := prob_add_compl E p P
  have h0 := prob_nonneg E hp0 hp1 (fun h => ¬ P h)
  linarith

lemma prob_or_le (E : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P Q : Finset α → Prop) :
    prob E p (fun h => P h ∨ Q h) ≤ prob E p P + prob E p Q := by
  unfold prob
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro h _
  have hw := weight_nonneg hp0 hp1 h.card (E.card - h.card)
  by_cases hP : P h
  · by_cases hQ : Q h
    · simp [hP, hQ]; linarith
    · simp [hP, hQ]
  · by_cases hQ : Q h
    · simp [hP, hQ]
    · simp [hP, hQ]

lemma prob_exists_le {ι : Type*} (E : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (I : Finset ι) (P : ι → Finset α → Prop) :
    prob E p (fun h => ∃ i ∈ I, P i h) ≤ ∑ i ∈ I, prob E p (P i) := by
  induction I using Finset.induction_on with
  | empty =>
    simp [prob]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hle : prob E p (fun h => ∃ i ∈ insert a s, P i h) ≤
        prob E p (fun h => P a h ∨ ∃ i ∈ s, P i h) := by
      apply prob_mono E hp0 hp1
      intro h _ ⟨i, hi, hPi⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact Or.inl hPi
      · exact Or.inr ⟨i, his, hPi⟩
    exact le_trans hle (le_trans (prob_or_le E hp0 hp1 _ _) (add_le_add le_rfl ih))

lemma prob_cylinder (E A B : Finset α) (p : ℝ) (hA : A ⊆ E) (hB : B ⊆ E) (hAB : Disjoint A B) :
    prob E p (fun h => A ⊆ h ∧ Disjoint B h) = p ^ A.card * (1 - p) ^ B.card := by
  unfold prob
  set R := E \ (A ∪ B)
  have hAB_sub : A ∪ B ⊆ E := Finset.union_subset hA hB
  have hE_card : E.card = R.card + A.card + B.card := by
    have h1 : R.card + (A ∪ B).card = E.card := Finset.card_sdiff_add_card_eq_card hAB_sub
    have h2 : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hAB
    omega
  have hfilt : ∑ h ∈ E.powerset,
      (if A ⊆ h ∧ Disjoint B h then p ^ h.card * (1 - p) ^ (E.card - h.card) else 0) =
      ∑ h ∈ E.powerset.filter (fun h => A ⊆ h ∧ Disjoint B h),
        p ^ h.card * (1 - p) ^ (E.card - h.card) := by
    rw [Finset.sum_filter]
  have hbij : ∑ h ∈ E.powerset.filter (fun h => A ⊆ h ∧ Disjoint B h),
        p ^ h.card * (1 - p) ^ (E.card - h.card) =
      ∑ t ∈ R.powerset,
        (p ^ A.card * (1 - p) ^ B.card) * (p ^ t.card * (1 - p) ^ (R.card - t.card)) := by
    refine (Finset.sum_nbij (fun t => t ∪ A) ?_ ?_ ?_ ?_).symm
    · intro t ht
      rw [Finset.mem_powerset] at ht
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.union_subset (ht.trans Finset.sdiff_subset) hA,
        Finset.subset_union_right, ?_⟩
      rw [Finset.disjoint_union_right]
      refine ⟨?_, hAB.symm⟩
      rw [Finset.disjoint_left]
      intro x hxB hxt
      exact (Finset.mem_sdiff.mp (ht hxt)).2 (Finset.mem_union_right A hxB)
    · intro t1 ht1 t2 ht2 hEq
      rw [Finset.mem_coe, Finset.mem_powerset] at ht1 ht2
      have hd1 : Disjoint t1 A := by
        rw [Finset.disjoint_left]
        intro x hx1 hxA
        exact (Finset.mem_sdiff.mp (ht1 hx1)).2 (Finset.mem_union_left B hxA)
      have hd2 : Disjoint t2 A := by
        rw [Finset.disjoint_left]
        intro x hx2 hxA
        exact (Finset.mem_sdiff.mp (ht2 hx2)).2 (Finset.mem_union_left B hxA)
      have := congrArg (fun u => u \ A) hEq
      simpa [Finset.union_sdiff_cancel_right hd1, Finset.union_sdiff_cancel_right hd2] using this
    · intro h hh
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hh
      rcases hh with ⟨hE, hAh, hBh⟩
      refine ⟨h \ A, ?_, Finset.sdiff_union_of_subset hAh⟩
      rw [Finset.mem_coe, Finset.mem_powerset]
      intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      refine ⟨hE hx.1, ?_⟩
      rw [Finset.mem_union]
      rintro (hxA | hxB)
      · exact hx.2 hxA
      · exact Finset.disjoint_left.mp hBh hxB hx.1
    · intro t ht
      rw [Finset.mem_powerset] at ht
      have hdA : Disjoint t A := by
        rw [Finset.disjoint_left]
        intro x hxt hxA
        exact (Finset.mem_sdiff.mp (ht hxt)).2 (Finset.mem_union_left B hxA)
      have htR : t.card ≤ R.card := Finset.card_le_card ht
      rw [Finset.card_union_of_disjoint hdA, hE_card,
        show R.card + A.card + B.card - (t.card + A.card) = (R.card - t.card) + B.card by omega,
        pow_add, pow_add]
      ring
  trans (∑ h ∈ E.powerset.filter (fun h => A ⊆ h ∧ Disjoint B h),
      p ^ h.card * (1 - p) ^ (E.card - h.card))
  · rw [← hfilt]
    apply Finset.sum_congr rfl
    intro h _
    by_cases hc : A ⊆ h ∧ Disjoint B h <;> simp [hc]
  · rw [hbij, ← Finset.mul_sum]
    have hR : ∑ t ∈ R.powerset, p ^ t.card * (1 - p) ^ (R.card - t.card) = 1 := by
      simpa [prob] using prob_true R p
    rw [hR, mul_one]

lemma prob_disjoint (E B : Finset α) (p : ℝ) (hB : B ⊆ E) :
    prob E p (fun h => Disjoint B h) = (1 - p) ^ B.card := by
  have h := prob_cylinder E ∅ B p (Finset.empty_subset E) hB (Finset.disjoint_empty_left B)
  simpa using h

lemma prob_mem_disjoint (E B : Finset α) (p : ℝ) {e : α} (he : e ∈ E) (hB : B ⊆ E) (heB : e ∉ B) :
    prob E p (fun h => e ∈ h ∧ Disjoint B h) = p * (1 - p) ^ B.card := by
  have h := prob_cylinder E {e} B p (Finset.singleton_subset_iff.mpr he) hB
    (Finset.disjoint_singleton_left.mpr heB)
  simpa using h

end Prob

section Graph

abbrev V (q m : ℕ) := Fin q × Fin m
abbrev U (q m : ℕ) : Finset (V q m) := Finset.univ
abbrev Q (q : ℕ) : Finset (Fin q) := Finset.univ

def E (q m : ℕ) : Finset (V q m × V q m) :=
  (U q m ×ˢ U q m).filter (fun e => e.1.1 < e.2.1)

def proper {q m : ℕ} (h : Finset (V q m × V q m)) (f : V q m → Fin q) : Prop :=
  ∀ e ∈ h, f e.1 ≠ f e.2

noncomputable def available {q m : ℕ} (h : Finset (V q m × V q m)) (x : V q m) : Finset (Fin q) :=
  (Q q).filter (fun j => ∀ y ∈ U q m, y.1 = j → (x, y) ∉ h ∧ (y, x) ∉ h)

def Goal (q m : ℕ) (h : Finset (V q m × V q m)) : Prop :=
  (∀ x ∈ U q m, (available h x).card ≤ 2) ∧
  (∀ i ∈ Q q, ∃ x ∈ U q m, x.1 = i ∧ available h x = {i}) ∧
  (∀ f : V q m → Fin q, proper h f ↔
    ∃ σ : Equiv.Perm (Fin q), ∀ x ∈ U q m, σ (f x) ∈ available h x)

def edgeOf {q m : ℕ} (x y : V q m) : V q m × V q m :=
  if x.1 < y.1 then (x, y) else (y, x)

lemma edgeOf_mem_E {q m : ℕ} {x y : V q m} (hxy : x.1 ≠ y.1) :
    edgeOf x y ∈ E q m := by
  unfold edgeOf E
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
  split_ifs with h
  · exact h
  · exact lt_of_le_of_ne (not_lt.mp h) (Ne.symm hxy)

lemma not_mem_iff_edgeOf {q m : ℕ} {h : Finset (V q m × V q m)} (hsub : h ⊆ E q m)
    {x y : V q m} (hxy : x.1 ≠ y.1) :
    ((x, y) ∉ h ∧ (y, x) ∉ h) ↔ edgeOf x y ∉ h := by
  unfold edgeOf
  split_ifs with hlt
  · constructor
    · exact fun ⟨h1, _⟩ => h1
    · intro h1
      refine ⟨h1, fun h2 => ?_⟩
      have h2' := (Finset.mem_filter.mp (hsub h2)).2
      exact absurd (lt_trans hlt h2') (lt_irrefl _)
  · have hgt : y.1 < x.1 := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hxy)
    constructor
    · exact fun ⟨_, h2⟩ => h2
    · intro h2
      refine ⟨fun h1 => ?_, h2⟩
      have h1' := (Finset.mem_filter.mp (hsub h1)).2
      exact absurd (lt_trans hgt h1') (lt_irrefl _)

lemma edgeOf_inj_right {q m : ℕ} (x : V q m) (j : Fin q) :
    Function.Injective (fun r : Fin m => edgeOf x (j, r)) := by
  intro r1 r2 hEq
  unfold edgeOf at hEq
  dsimp only at hEq
  split_ifs at hEq
  · exact congrArg (fun e => e.2.2) hEq
  · exact congrArg (fun e => e.1.2) hEq

def star {q m : ℕ} (x : V q m) (j : Fin q) : Finset (V q m × V q m) :=
  (Finset.univ : Finset (Fin m)).image (fun r => edgeOf x (j, r))

lemma star_subset_E {q m : ℕ} (x : V q m) {j : Fin q} (hj : j ≠ x.1) :
    star x j ⊆ E q m := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨r, _, rfl⟩
  exact edgeOf_mem_E (Ne.symm hj)

lemma card_star {q m : ℕ} (x : V q m) (j : Fin q) :
    (star x j).card = m := by
  unfold star
  rw [Finset.card_image_of_injective _ (edgeOf_inj_right x j), Finset.card_univ, Fintype.card_fin]

lemma mem_available_self {q m : ℕ} {h : Finset (V q m × V q m)} (hsub : h ⊆ E q m) (x : V q m) :
    x.1 ∈ available h x := by
  unfold available
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun y _ hy => ?_⟩
  constructor
  · intro hxy
    have hlt := (Finset.mem_filter.mp (hsub hxy)).2
    exact absurd (hy ▸ hlt) (lt_irrefl _)
  · intro hyx
    have hlt := (Finset.mem_filter.mp (hsub hyx)).2
    exact absurd (hy ▸ hlt) (lt_irrefl _)

lemma mem_available_iff_disjoint_star {q m : ℕ} {h : Finset (V q m × V q m)} (hsub : h ⊆ E q m)
    (x : V q m) {j : Fin q} (hj : j ≠ x.1) :
    j ∈ available h x ↔ Disjoint (star x j) h := by
  unfold available star
  rw [Finset.mem_filter, Finset.disjoint_left]
  constructor
  · rintro ⟨_, h1⟩ e he
    rcases Finset.mem_image.mp he with ⟨r, _, rfl⟩
    exact (not_mem_iff_edgeOf hsub (Ne.symm hj)).mp (h1 (j, r) (Finset.mem_univ _) rfl)
  · intro h1
    refine ⟨Finset.mem_univ _, fun y _ hy => ?_⟩
    have hy' : y = (j, y.2) := Prod.ext hy rfl
    rw [hy']
    exact (not_mem_iff_edgeOf hsub (Ne.symm hj)).mpr (h1 (Finset.mem_image_of_mem _ (Finset.mem_univ y.2)))

lemma other_part_of_mem_star {q m : ℕ} {x : V q m} {j : Fin q} (hj : j ≠ x.1)
    {e : V q m × V q m} (he : e ∈ star x j) :
    (if e.1 = x then e.2.1 else e.1.1) = j := by
  rcases Finset.mem_image.mp he with ⟨r, _, rfl⟩
  unfold edgeOf
  dsimp only
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd rfl h2
  · exact absurd (congrArg Prod.fst h2) hj
  · rfl

lemma disjoint_star_of_ne {q m : ℕ} (x : V q m) {j1 j2 : Fin q}
    (hj1 : j1 ≠ x.1) (hj2 : j2 ≠ x.1) (hne : j1 ≠ j2) :
    Disjoint (star x j1) (star x j2) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  have h1 := other_part_of_mem_star hj1 he1
  have h2 := other_part_of_mem_star hj2 he2
  exact hne (h1.symm.trans h2)

lemma endpoint_in_part_of_mem_star {q m : ℕ} {i j : Fin q} (hj : j ≠ i) {r : Fin m}
    {e : V q m × V q m} (he : e ∈ star (i, r) j) :
    (if e.1.1 = i then e.1 else e.2) = (i, r) := by
  rcases Finset.mem_image.mp he with ⟨r', _, rfl⟩
  by_cases h1 : i < j <;> simp [edgeOf, h1, hj]

lemma disjoint_star_same_part {q m : ℕ} {i j1 j2 : Fin q} (hj1 : j1 ≠ i) (hj2 : j2 ≠ i)
    {r1 r2 : Fin m} (hr : r1 ≠ r2) :
    Disjoint (star (i, r1) j1) (star (i, r2) j2) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  have h1 := endpoint_in_part_of_mem_star hj1 he1
  have h2 := endpoint_in_part_of_mem_star hj2 he2
  have hEq : ((i, r1) : V q m) = (i, r2) := h1.symm.trans h2
  exact hr (congrArg Prod.snd hEq)

lemma parts_of_mem_star {q m : ℕ} {x : V q m} {j : Fin q} {e : V q m × V q m}
    (he : e ∈ star x j) :
    (e.1.1 = x.1 ∧ e.2.1 = j) ∨ (e.1.1 = j ∧ e.2.1 = x.1) := by
  rcases Finset.mem_image.mp he with ⟨r, _, rfl⟩
  unfold edgeOf
  dsimp only
  split_ifs
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

lemma disjoint_star_edge {q m : ℕ} {e : V q m × V q m} (he : e ∈ E q m)
    {j1 j2 : Fin q} (hj1a : j1 ≠ e.1.1) (hj1b : j1 ≠ e.2.1)
    (hj2b : j2 ≠ e.1.1) :
    e ∉ star e.1 j1 ∧ e ∉ star e.2 j2 ∧ Disjoint (star e.1 j1) (star e.2 j2) := by
  have he_lt : e.1.1 < e.2.1 := (Finset.mem_filter.mp he).2
  have he_ne : e.1.1 ≠ e.2.1 := ne_of_lt he_lt
  refine ⟨?_, ?_, ?_⟩
  · intro h1
    rcases parts_of_mem_star h1 with ⟨_, h⟩ | ⟨h, _⟩
    · exact hj1b h.symm
    · exact hj1a h.symm
  · intro h2
    rcases parts_of_mem_star h2 with ⟨h, _⟩ | ⟨h, _⟩
    · exact he_ne h
    · exact hj2b h.symm
  · rw [Finset.disjoint_left]
    intro e' h1 h2
    rcases parts_of_mem_star h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
    · rcases parts_of_mem_star h2 with ⟨ha2, _⟩ | ⟨_, hb2⟩
      · exact he_ne (ha1.symm.trans ha2)
      · exact hj1b (hb1.symm.trans hb2)
    · rcases parts_of_mem_star h2 with ⟨ha2, _⟩ | ⟨_, hb2⟩
      · exact hj1b (ha1.symm.trans ha2)
      · exact he_ne (hb1.symm.trans hb2)

def bipEdges {q m : ℕ} (i j : Fin q) (A B : Finset (Fin m)) : Finset (V q m × V q m) :=
  (A ×ˢ B).image (fun r => ((i, r.1), (j, r.2)))

lemma bipEdges_subset_E {q m : ℕ} {i j : Fin q} (hij : i < j) (A B : Finset (Fin m)) :
    bipEdges i j A B ⊆ E q m := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨r, _, rfl⟩
  unfold E
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij⟩

lemma card_bipEdges {q m : ℕ} (i j : Fin q) (A B : Finset (Fin m)) :
    (bipEdges i j A B).card = A.card * B.card := by
  unfold bipEdges
  rw [Finset.card_image_of_injective, Finset.card_product]
  intro r1 r2 hEq
  exact Prod.ext (congrArg (fun e => e.1.2) hEq) (congrArg (fun e => e.2.2) hEq)

def crossOut {q m : ℕ} (M : Finset (V q m)) (u : V q m) (j : Fin q) : Finset (V q m × V q m) :=
  ((Finset.univ : Finset (Fin m)).filter (fun r => (j, r) ∉ M)).image (fun r => edgeOf u (j, r))

lemma crossOut_subset_E {q m : ℕ} (M : Finset (V q m)) (u : V q m) {j : Fin q} (hj : j ≠ u.1) :
    crossOut M u j ⊆ E q m := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨r, _, rfl⟩
  exact edgeOf_mem_E (Ne.symm hj)

lemma card_crossOut_ge {q m : ℕ} (M : Finset (V q m)) (u : V q m) (j : Fin q) :
    m - M.card ≤ (crossOut M u j).card := by
  unfold crossOut
  rw [Finset.card_image_of_injective _ (edgeOf_inj_right u j)]
  have hsum : ((Finset.univ : Finset (Fin m)).filter (fun r => (j, r) ∈ M)).card +
      ((Finset.univ : Finset (Fin m)).filter (fun r => (j, r) ∉ M)).card = m := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun r => (j, r) ∈ M)
  have hle : ((Finset.univ : Finset (Fin m)).filter (fun r => (j, r) ∈ M)).card ≤ M.card := by
    have hinj : Function.Injective (fun r : Fin m => ((j, r) : V q m)) :=
      fun r1 r2 h => congrArg Prod.snd h
    rw [← Finset.card_image_of_injective _ hinj]
    apply Finset.card_le_card
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨r, hr, rfl⟩
    exact (Finset.mem_filter.mp hr).2
  omega

lemma endpoint_in_M_of_mem_crossOut {q m : ℕ} {M : Finset (V q m)} {u : V q m} (hu : u ∈ M)
    {j : Fin q} {e : V q m × V q m} (he : e ∈ crossOut M u j) :
    (e.1 ∈ M ∧ e.1 = u ∧ e.2 ∉ M) ∨ (e.2 ∈ M ∧ e.2 = u ∧ e.1 ∉ M) := by
  rcases Finset.mem_image.mp he with ⟨r, hr, rfl⟩
  have hrM : (j, r) ∉ M := (Finset.mem_filter.mp hr).2
  unfold edgeOf
  split_ifs
  · exact Or.inl ⟨hu, rfl, hrM⟩
  · exact Or.inr ⟨hu, rfl, hrM⟩

lemma disjoint_crossOut {q m : ℕ} {M : Finset (V q m)} {u1 u2 : V q m}
    (hu1 : u1 ∈ M) (hu2 : u2 ∈ M) (hne : u1 ≠ u2) (j1 j2 : Fin q) :
    Disjoint (crossOut M u1 j1) (crossOut M u2 j2) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  rcases endpoint_in_M_of_mem_crossOut hu1 he1 with ⟨h1a, h1b, h1c⟩ | ⟨h1a, h1b, h1c⟩
  · rcases endpoint_in_M_of_mem_crossOut hu2 he2 with ⟨_, h2b, _⟩ | ⟨h2a, _, _⟩
    · exact hne (h1b.symm.trans h2b)
    · exact h1c h2a
  · rcases endpoint_in_M_of_mem_crossOut hu2 he2 with ⟨h2a, _, _⟩ | ⟨_, h2b, _⟩
    · exact h1c h2a
    · exact hne (h1b.symm.trans h2b)

lemma not_mem_crossOut_of_both_mem {q m : ℕ} {M : Finset (V q m)} {u : V q m} (hu : u ∈ M)
    (j : Fin q) {e : V q m × V q m} (he1 : e.1 ∈ M) (he2 : e.2 ∈ M) :
    e ∉ crossOut M u j := by
  intro he
  rcases endpoint_in_M_of_mem_crossOut hu he with ⟨_, _, h⟩ | ⟨_, _, h⟩
  · exact h he2
  · exact h he1

end Graph

section Deterministic

def Tlo (m : ℕ) : ℕ := Nat.sqrt (Nat.sqrt m)

def Bad1 (q m : ℕ) (h : Finset (V q m × V q m)) : Prop :=
  ∃ x ∈ U q m, ∃ j1 ∈ Q q, ∃ j2 ∈ Q q,
    j1 ≠ x.1 ∧ j2 ≠ x.1 ∧ j1 ≠ j2 ∧ Disjoint (star x j1 ∪ star x j2) h

def Bad2 (q m : ℕ) (h : Finset (V q m × V q m)) : Prop :=
  ∃ i ∈ Q q, ∀ r : Fin m, ∃ j : Fin q, j ≠ i ∧ Disjoint (star (i, r) j) h

def Bad3 (q m : ℕ) (h : Finset (V q m × V q m)) : Prop :=
  ∃ e ∈ E q m, e ∈ h ∧
    (∃ j1 ∈ Q q, j1 ≠ e.1.1 ∧ j1 ≠ e.2.1 ∧ Disjoint (star e.1 j1) h) ∧
    (∃ j2 ∈ Q q, j2 ≠ e.2.1 ∧ j2 ≠ e.1.1 ∧ Disjoint (star e.2 j2) h)

def Bad4 (q m : ℕ) (h : Finset (V q m × V q m)) : Prop :=
  ∃ i ∈ Q q, ∃ j ∈ Q q, i < j ∧
    ∃ A ∈ (Finset.univ : Finset (Fin m)).powerset,
    ∃ B ∈ (Finset.univ : Finset (Fin m)).powerset,
      m ≤ 20 * q ^ 3 * A.card ∧ m ≤ 20 * q ^ 3 * B.card ∧ Disjoint (bipEdges i j A B) h

def Bad5 (q m : ℕ) (h : Finset (V q m × V q m)) : Prop :=
  ∃ t ∈ Finset.Icc (Tlo m) (m / 20),
    ∃ M ∈ (U q m).powersetCard t,
      ∃ k : M → Fin q, (∀ u : M, k u ≠ u.1.1) ∧ ∀ u : M, Disjoint (crossOut M u.1 (k u)) h

def Bad6 (q m : ℕ) (h : Finset (V q m × V q m)) : Prop :=
  ∃ t ∈ Finset.Icc 2 (Tlo m),
    ∃ M ∈ (U q m).powersetCard t,
      ∃ k : M → Fin q, (∀ u : M, k u ≠ u.1.1) ∧
        (∃ e ∈ (M ×ˢ M).filter (fun e => e.1.1 < e.2.1), e ∈ h) ∧
        ∀ u : M, Disjoint (crossOut M u.1 (k u)) h

lemma good_of_not_bad {q m : ℕ} (hq : 2 ≤ q) {h : Finset (V q m × V q m)} (hsub : h ⊆ E q m)
    (hb1 : ¬ Bad1 q m h) (hb2 : ¬ Bad2 q m h) (hb3 : ¬ Bad3 q m h)
    (hb4 : ¬ Bad4 q m h) (hb5 : ¬ Bad5 q m h) (hb6 : ¬ Bad6 q m h) :
    Goal q m h := by
  refine ⟨?_, ?_, ?_⟩
  ·
    intro x _
    by_contra hgt
    push Not at hgt
    have hself : x.1 ∈ available h x := mem_available_self hsub x
    have herase : 1 < ((available h x).erase x.1).card := by
      rw [Finset.card_erase_of_mem hself]
      omega
    rcases Finset.one_lt_card.mp herase with ⟨j1, hj1, j2, hj2, hne⟩
    have hj1_ne : j1 ≠ x.1 := (Finset.mem_erase.mp hj1).1
    have hj2_ne : j2 ≠ x.1 := (Finset.mem_erase.mp hj2).1
    have hd1 : Disjoint (star x j1) h :=
      (mem_available_iff_disjoint_star hsub x hj1_ne).mp (Finset.mem_erase.mp hj1).2
    have hd2 : Disjoint (star x j2) h :=
      (mem_available_iff_disjoint_star hsub x hj2_ne).mp (Finset.mem_erase.mp hj2).2
    exact hb1 ⟨x, Finset.mem_univ _, j1, Finset.mem_univ _, j2, Finset.mem_univ _,
      hj1_ne, hj2_ne, hne, Finset.disjoint_union_left.mpr ⟨hd1, hd2⟩⟩
  ·
    intro i _
    have hnot : ¬ ∀ r : Fin m, ∃ j : Fin q, j ≠ i ∧ Disjoint (star (i, r) j) h :=
      fun hall => hb2 ⟨i, Finset.mem_univ _, hall⟩
    push Not at hnot
    rcases hnot with ⟨r, hr⟩
    refine ⟨(i, r), Finset.mem_univ _, rfl, ?_⟩
    ext j
    rw [Finset.mem_singleton]
    constructor
    · intro hj
      by_contra hji
      exact hr j hji ((mem_available_iff_disjoint_star hsub (i, r) hji).mp hj)
    · intro hji
      rw [hji]
      exact mem_available_self hsub (i, r)
  ·
    intro f
    constructor
    ·
      intro hf
      let C : Fin q → Fin q → Finset (Fin m) :=
        fun i a => (Finset.univ : Finset (Fin m)).filter (fun r => f (i, r) = a)
      have hC_sum : ∀ i : Fin q, ∑ a : Fin q, (C i a).card = m := by
        intro i
        have h1 := Finset.card_eq_sum_card_fiberwise
          (f := fun r : Fin m => f (i, r))
          (s := (Finset.univ : Finset (Fin m)))
          (t := (Finset.univ : Finset (Fin q)))
          (fun _ _ => Finset.mem_univ _)
        simpa [C, Finset.card_univ, Fintype.card_fin] using h1.symm
      have hτ_ex : ∀ i : Fin q, ∃ a : Fin q, m ≤ q * (C i a).card := by
        intro i
        by_contra hall
        push Not at hall
        have hsum_lt : ∑ a : Fin q, q * (C i a).card < ∑ _a : Fin q, m := by
          apply Finset.sum_lt_sum_of_nonempty
          · exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          · intro a _
            exact hall a
        rw [← Finset.mul_sum, hC_sum i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul] at hsum_lt
        exact lt_irrefl _ hsum_lt
      choose τ hτ_card using hτ_ex
      have hno_bip : ∀ i j a : Fin q, i < j → Disjoint (bipEdges i j (C i a) (C j a)) h := by
        intro i j a _
        rw [Finset.disjoint_left]
        intro e he heh
        rcases Finset.mem_image.mp he with ⟨r, hr, rfl⟩
        rcases Finset.mem_product.mp hr with ⟨hr1, hr2⟩
        have hf1 : f (i, r.1) = a := (Finset.mem_filter.mp hr1).2
        have hf2 : f (j, r.2) = a := (Finset.mem_filter.mp hr2).2
        exact hf _ heh (hf1.trans hf2.symm)
      have hnot_large : ∀ i j a : Fin q, i ≠ j →
          ¬ (m ≤ 20 * q ^ 3 * (C i a).card ∧ m ≤ 20 * q ^ 3 * (C j a).card) := by
        intro i j a hij ⟨hi, hj⟩
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact hb4 ⟨i, Finset.mem_univ _, j, Finset.mem_univ _, hlt,
            C i a, Finset.mem_powerset.mpr (Finset.subset_univ _),
            C j a, Finset.mem_powerset.mpr (Finset.subset_univ _),
            hi, hj, hno_bip i j a hlt⟩
        · exact hb4 ⟨j, Finset.mem_univ _, i, Finset.mem_univ _, hgt,
            C j a, Finset.mem_powerset.mpr (Finset.subset_univ _),
            C i a, Finset.mem_powerset.mpr (Finset.subset_univ _),
            hj, hi, hno_bip j i a hgt⟩
      have hq_le : q ≤ 20 * q ^ 3 := by
        have h1 : 1 ≤ q ^ 2 := by nlinarith
        nlinarith [show q ^ 3 = q * q ^ 2 by ring]
      have hτ_inj : Function.Injective τ := by
        intro i j hij
        by_contra hne
        have hi : m ≤ 20 * q ^ 3 * (C i (τ i)).card :=
          le_trans (hτ_card i) (Nat.mul_le_mul_right _ hq_le)
        have hj : m ≤ 20 * q ^ 3 * (C j (τ i)).card := by
          rw [hij]
          exact le_trans (hτ_card j) (Nat.mul_le_mul_right _ hq_le)
        exact hnot_large i j (τ i) hne ⟨hi, hj⟩
      have hτ_bij : Function.Bijective τ := Finite.injective_iff_bijective.mp hτ_inj
      let σ : Equiv.Perm (Fin q) := (Equiv.ofBijective τ hτ_bij).symm
      have hτ_σ : ∀ a : Fin q, τ (σ a) = a := fun a =>
        (Equiv.ofBijective τ hτ_bij).apply_symm_apply a
      let M : Finset (V q m) := (U q m).filter (fun u => σ (f u) ≠ u.1)
      have hsmall : ∀ i j : Fin q, i ≠ j → 20 * q ^ 3 * (C i (τ j)).card < m := by
        intro i j hij
        by_contra hge
        push Not at hge
        have hj : m ≤ 20 * q ^ 3 * (C j (τ j)).card :=
          le_trans (hτ_card j) (Nat.mul_le_mul_right _ hq_le)
        exact hnot_large i j (τ j) hij ⟨hge, hj⟩
      have hM_le : 20 * M.card ≤ m := by
        have hM_sub : M ⊆ (Finset.univ : Finset (Fin q × Fin q)).biUnion
            (fun p => if p.1 ≠ p.2 then (C p.1 (τ p.2)).image (fun r => (p.1, r)) else ∅) := by
          intro u hu
          have hne : σ (f u) ≠ u.1 := (Finset.mem_filter.mp hu).2
          rw [Finset.mem_biUnion]
          refine ⟨(u.1, σ (f u)), Finset.mem_univ _, ?_⟩
          dsimp only
          split_ifs with hne'
          · rw [Finset.mem_image]
            exact ⟨u.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hτ_σ (f u)).symm⟩,
              Prod.ext rfl rfl⟩
          · exact absurd (Ne.symm hne) hne'
        have hM_card : M.card ≤ ∑ p : Fin q × Fin q,
            if p.1 ≠ p.2 then (C p.1 (τ p.2)).card else 0 := by
          refine le_trans (Finset.card_le_card hM_sub) ?_
          refine le_trans Finset.card_biUnion_le ?_
          apply Finset.sum_le_sum
          intro p _
          split_ifs
          · exact Finset.card_image_le
          · simp
        have hmul : 20 * q ^ 3 * M.card ≤ q ^ 2 * m := by
          calc 20 * q ^ 3 * M.card
              ≤ 20 * q ^ 3 * ∑ p : Fin q × Fin q,
                  if p.1 ≠ p.2 then (C p.1 (τ p.2)).card else 0 :=
                Nat.mul_le_mul_left _ hM_card
            _ = ∑ p : Fin q × Fin q,
                  if p.1 ≠ p.2 then 20 * q ^ 3 * (C p.1 (τ p.2)).card else 0 := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro p _
                split_ifs <;> simp
            _ ≤ ∑ _p : Fin q × Fin q, m := by
                apply Finset.sum_le_sum
                intro p _
                split_ifs with hp
                · exact le_of_lt (hsmall p.1 p.2 hp)
                · exact Nat.zero_le m
            _ = q ^ 2 * m := by
                simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
        have hq2_pos : 0 < q ^ 2 := by positivity
        have hmul2 : q ^ 2 * (20 * q * M.card) ≤ q ^ 2 * m := by
          have : q ^ 2 * (20 * q * M.card) = 20 * q ^ 3 * M.card := by ring
          omega
        have h20q : 20 * q * M.card ≤ m := Nat.le_of_mul_le_mul_left hmul2 hq2_pos
        nlinarith
      let k : M → Fin q := fun u => σ (f u.1)
      have hk_ne : ∀ u : M, k u ≠ u.1.1 := fun u => (Finset.mem_filter.mp u.2).2
      have hk_disj : ∀ u : M, Disjoint (crossOut M u.1 (k u)) h := by
        intro u
        rw [Finset.disjoint_left]
        intro e he heh
        rcases Finset.mem_image.mp he with ⟨r, hr, rfl⟩
        have hrM : (k u, r) ∉ M := (Finset.mem_filter.mp hr).2
        have hσ_eq : σ (f (k u, r)) = k u := by
          by_contra hne
          exact hrM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        have hf_eq : f (k u, r) = f u.1 := σ.injective hσ_eq
        unfold edgeOf at heh
        split_ifs at heh
        · exact hf _ heh hf_eq.symm
        · exact hf _ heh hf_eq
      have hM_lt : M.card < Tlo m := by
        by_contra hge
        push Not at hge
        have hIcc : M.card ∈ Finset.Icc (Tlo m) (m / 20) := by
          rw [Finset.mem_Icc]
          exact ⟨hge, by omega⟩
        exact hb5 ⟨M.card, hIcc, M, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
          k, hk_ne, hk_disj⟩
      have hM_no_edge : ∀ e ∈ h, ¬ (e.1 ∈ M ∧ e.2 ∈ M) := by
        intro e he ⟨he1, he2⟩
        have he_lt : e.1.1 < e.2.1 := (Finset.mem_filter.mp (hsub he)).2
        have he_ne : e.1 ≠ e.2 := fun hEq => ne_of_lt he_lt (congrArg Prod.fst hEq)
        have h2 : 2 ≤ M.card := by
          have hpair : ({e.1, e.2} : Finset (V q m)) ⊆ M := by
            intro v hv
            rcases Finset.mem_insert.mp hv with rfl | hv2
            · exact he1
            · rw [Finset.mem_singleton.mp hv2]; exact he2
          have hc := Finset.card_le_card hpair
          rwa [Finset.card_pair he_ne] at hc
        have hIcc : M.card ∈ Finset.Icc 2 (Tlo m) := by
          rw [Finset.mem_Icc]
          exact ⟨h2, le_of_lt hM_lt⟩
        have he_in : e ∈ (M ×ˢ M).filter (fun e => e.1.1 < e.2.1) := by
          rw [Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨he1, he2⟩, he_lt⟩
        exact hb6 ⟨M.card, hIcc, M, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
          k, hk_ne, ⟨e, he_in, he⟩, hk_disj⟩
      refine ⟨σ, fun u _ => ?_⟩
      by_cases huM : u ∈ M
      · unfold available
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun y _ hy => ?_⟩
        by_cases hyM : y ∈ M
        · exact ⟨fun h1 => hM_no_edge (u, y) h1 ⟨huM, hyM⟩,
                 fun h2 => hM_no_edge (y, u) h2 ⟨hyM, huM⟩⟩
        · have hσy : σ (f y) = y.1 := by
            by_contra hne
            exact hyM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          have hfyu : f y = f u := σ.injective (hσy.trans hy)
          exact ⟨fun h1 => hf (u, y) h1 hfyu.symm,
                 fun h2 => hf (y, u) h2 hfyu⟩
      · have hσu : σ (f u) = u.1 := by
          by_contra hne
          exact huM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        rw [hσu]
        exact mem_available_self hsub u
    ·
      rintro ⟨σ, hσ⟩ e he
      have heE : e ∈ E q m := hsub he
      have h1not : e.2.1 ∉ available h e.1 := by
        intro hmem
        have hcond := (Finset.mem_filter.mp hmem).2 e.2 (Finset.mem_univ _) rfl
        exact hcond.1 he
      have h2not : e.1.1 ∉ available h e.2 := by
        intro hmem
        have hcond := (Finset.mem_filter.mp hmem).2 e.1 (Finset.mem_univ _) rfl
        exact hcond.2 he
      have hor : available h e.1 = {e.1.1} ∨ available h e.2 = {e.2.1} := by
        by_contra hneither
        push Not at hneither
        rcases hneither with ⟨h1ne, h2ne⟩
        have hex1 : ∃ j1 ∈ available h e.1, j1 ≠ e.1.1 := by
          by_contra hall
          push Not at hall
          apply h1ne
          ext j
          rw [Finset.mem_singleton]
          exact ⟨hall j, fun hj => hj ▸ mem_available_self hsub e.1⟩
        have hex2 : ∃ j2 ∈ available h e.2, j2 ≠ e.2.1 := by
          by_contra hall
          push Not at hall
          apply h2ne
          ext j
          rw [Finset.mem_singleton]
          exact ⟨hall j, fun hj => hj ▸ mem_available_self hsub e.2⟩
        rcases hex1 with ⟨j1, hj1, hj1_ne⟩
        rcases hex2 with ⟨j2, hj2, hj2_ne⟩
        have hj1_ne2 : j1 ≠ e.2.1 := fun hEq => h1not (hEq ▸ hj1)
        have hj2_ne1 : j2 ≠ e.1.1 := fun hEq => h2not (hEq ▸ hj2)
        exact hb3 ⟨e, heE, he,
          ⟨j1, Finset.mem_univ _, hj1_ne, hj1_ne2,
            (mem_available_iff_disjoint_star hsub e.1 hj1_ne).mp hj1⟩,
          ⟨j2, Finset.mem_univ _, hj2_ne, hj2_ne1,
            (mem_available_iff_disjoint_star hsub e.2 hj2_ne).mp hj2⟩⟩
      intro hfeq
      rcases hor with h1eq | h2eq
      · have hσ1 : σ (f e.1) = e.1.1 := by
          have hm := hσ e.1 (Finset.mem_univ _)
          rwa [h1eq, Finset.mem_singleton] at hm
        have hm2 := hσ e.2 (Finset.mem_univ _)
        rw [← hfeq, hσ1] at hm2
        exact h2not hm2
      · have hσ2 : σ (f e.2) = e.2.1 := by
          have hm := hσ e.2 (Finset.mem_univ _)
          rwa [h2eq, Finset.mem_singleton] at hm
        have hm1 := hσ e.1 (Finset.mem_univ _)
        rw [hfeq, hσ2] at hm1
        exact h1not hm1

end Deterministic

section FiniteBounds

lemma one_sub_pow_le_exp {p : ℝ} (hp1 : p ≤ 1) (n : ℕ) :
    (1 - p) ^ n ≤ Real.exp (- (n : ℝ) * p) := by
  have h1 : 1 - p ≤ Real.exp (-p) := by
    have := Real.add_one_le_exp (-p)
    linarith
  have h2 : (1 - p) ^ n ≤ (Real.exp (-p)) ^ n :=
    pow_le_pow_left₀ (sub_nonneg.mpr hp1) h1 n
  rwa [← Real.exp_nat_mul, mul_neg, ← neg_mul] at h2

lemma prob_Bad1_le (q m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    prob (E q m) p (Bad1 q m) ≤ (q : ℝ) ^ 3 * (m : ℝ) * (1 - p) ^ (2 * m) := by
  have hle : prob (E q m) p (Bad1 q m) ≤
      prob (E q m) p (fun h => ∃ t ∈ U q m ×ˢ (Q q ×ˢ Q q),
        t.2.1 ≠ t.1.1 ∧ t.2.2 ≠ t.1.1 ∧ t.2.1 ≠ t.2.2 ∧
        Disjoint (star t.1 t.2.1 ∪ star t.1 t.2.2) h) := by
    apply prob_mono (E q m) hp0 hp1
    intro h _ ⟨x, hx, j1, hj1, j2, hj2, h1, h2, h3, hd⟩
    exact ⟨(x, j1, j2), Finset.mem_product.mpr ⟨hx, Finset.mem_product.mpr ⟨hj1, hj2⟩⟩,
      h1, h2, h3, hd⟩
  refine le_trans hle ?_
  refine le_trans (prob_exists_le (E q m) hp0 hp1 _ _) ?_
  have hterm : ∀ t ∈ U q m ×ˢ (Q q ×ˢ Q q),
      prob (E q m) p (fun h => t.2.1 ≠ t.1.1 ∧ t.2.2 ≠ t.1.1 ∧ t.2.1 ≠ t.2.2 ∧
        Disjoint (star t.1 t.2.1 ∪ star t.1 t.2.2) h) ≤ (1 - p) ^ (2 * m) := by
    intro ⟨x, j1, j2⟩ _
    by_cases hc : j1 ≠ x.1 ∧ j2 ≠ x.1 ∧ j1 ≠ j2
    · rcases hc with ⟨h1, h2, h3⟩
      have hsub : star x j1 ∪ star x j2 ⊆ E q m :=
        Finset.union_subset (star_subset_E x h1) (star_subset_E x h2)
      have hcard : (star x j1 ∪ star x j2).card = 2 * m := by
        rw [Finset.card_union_of_disjoint (disjoint_star_of_ne x h1 h2 h3),
          card_star, card_star]
        ring
      have hmono : prob (E q m) p (fun h => j1 ≠ x.1 ∧ j2 ≠ x.1 ∧ j1 ≠ j2 ∧
            Disjoint (star x j1 ∪ star x j2) h) ≤
          prob (E q m) p (fun h => Disjoint (star x j1 ∪ star x j2) h) :=
        prob_mono (E q m) hp0 hp1 fun _ _ ⟨_, _, _, hd⟩ => hd
      rw [prob_disjoint (E q m) _ p hsub, hcard] at hmono
      exact hmono
    · have hzero : prob (E q m) p (fun h => j1 ≠ x.1 ∧ j2 ≠ x.1 ∧ j1 ≠ j2 ∧
            Disjoint (star x j1 ∪ star x j2) h) = 0 := by
        unfold prob
        apply Finset.sum_eq_zero
        intro h _
        split_ifs with h'
        · exact absurd ⟨h'.1, h'.2.1, h'.2.2.1⟩ hc
        · rfl
      rw [hzero]
      have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
      positivity
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (U q m ×ˢ (Q q ×ˢ Q q)).card = q ^ 3 * m := by
    simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hcard]
  push_cast
  exact le_rfl

lemma prob_Bad2_le (q m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    prob (E q m) p (Bad2 q m) ≤ (q : ℝ) * ((q : ℝ) * (1 - p) ^ m) ^ m := by
  refine le_trans (prob_exists_le (E q m) hp0 hp1 (Q q) _) ?_
  have hi : ∀ i ∈ Q q,
      prob (E q m) p (fun h => ∀ r : Fin m, ∃ j : Fin q, j ≠ i ∧ Disjoint (star (i, r) j) h) ≤
      ((q : ℝ) * (1 - p) ^ m) ^ m := by
    intro i _
    have hle : prob (E q m) p (fun h => ∀ r : Fin m, ∃ j : Fin q, j ≠ i ∧ Disjoint (star (i, r) j) h) ≤
        prob (E q m) p (fun h => ∃ g ∈ (Finset.univ : Finset (Fin m → Fin q)),
          (∀ r : Fin m, g r ≠ i) ∧
          Disjoint ((Finset.univ : Finset (Fin m)).biUnion (fun r => star (i, r) (g r))) h) := by
      apply prob_mono (E q m) hp0 hp1
      intro h _ hall
      choose g hg_ne hg_disj using hall
      refine ⟨g, Finset.mem_univ _, hg_ne, ?_⟩
      rw [Finset.disjoint_biUnion_left]
      intro r _
      exact hg_disj r
    refine le_trans hle ?_
    refine le_trans (prob_exists_le (E q m) hp0 hp1 _ _) ?_
    have hg : ∀ g ∈ (Finset.univ : Finset (Fin m → Fin q)),
        prob (E q m) p (fun h => (∀ r : Fin m, g r ≠ i) ∧
          Disjoint ((Finset.univ : Finset (Fin m)).biUnion (fun r => star (i, r) (g r))) h) ≤
        ((1 - p) ^ m) ^ m := by
      intro g _
      by_cases hgn : ∀ r : Fin m, g r ≠ i
      · set B := (Finset.univ : Finset (Fin m)).biUnion (fun r => star (i, r) (g r))
        have hBsub : B ⊆ E q m := by
          intro e he
          rcases Finset.mem_biUnion.mp he with ⟨r, _, her⟩
          exact star_subset_E (i, r) (hgn r) her
        have hBcard : B.card = m * m := by
          rw [Finset.card_biUnion]
          · simp [card_star]
          · intro r1 _ r2 _ hne
            exact disjoint_star_same_part (hgn r1) (hgn r2) hne
        have hmono : prob (E q m) p (fun h => (∀ r : Fin m, g r ≠ i) ∧ Disjoint B h) ≤
            prob (E q m) p (fun h => Disjoint B h) :=
          prob_mono (E q m) hp0 hp1 fun _ _ ⟨_, hd⟩ => hd
        rw [prob_disjoint (E q m) B p hBsub, hBcard, pow_mul] at hmono
        exact hmono
      · have hzero : prob (E q m) p (fun h => (∀ r : Fin m, g r ≠ i) ∧
            Disjoint ((Finset.univ : Finset (Fin m)).biUnion (fun r => star (i, r) (g r))) h) = 0 := by
          unfold prob
          apply Finset.sum_eq_zero
          intro h _
          split_ifs with h'
          · exact absurd h'.1 hgn
          · rfl
        rw [hzero]
        have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
        positivity
    refine le_trans (Finset.sum_le_sum hg) ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
    push_cast
    rw [← mul_pow]
  refine le_trans (Finset.sum_le_sum hi) ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]

lemma prob_Bad3_le (q m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    prob (E q m) p (Bad3 q m) ≤ (q : ℝ) ^ 4 * (m : ℝ) ^ 2 * p * (1 - p) ^ (2 * m) := by
  have hle : prob (E q m) p (Bad3 q m) ≤
      prob (E q m) p (fun h => ∃ t ∈ E q m ×ˢ (Q q ×ˢ Q q),
        t.2.1 ≠ t.1.1.1 ∧ t.2.1 ≠ t.1.2.1 ∧ t.2.2 ≠ t.1.2.1 ∧ t.2.2 ≠ t.1.1.1 ∧
        t.1 ∈ h ∧ Disjoint (star t.1.1 t.2.1 ∪ star t.1.2 t.2.2) h) := by
    apply prob_mono (E q m) hp0 hp1
    intro h _ ⟨e, he, heh, ⟨j1, hj1, h1a, h1b, hd1⟩, ⟨j2, hj2, h2a, h2b, hd2⟩⟩
    exact ⟨(e, j1, j2), Finset.mem_product.mpr ⟨he, Finset.mem_product.mpr ⟨hj1, hj2⟩⟩,
      h1a, h1b, h2a, h2b, heh, Finset.disjoint_union_left.mpr ⟨hd1, hd2⟩⟩
  refine le_trans hle ?_
  refine le_trans (prob_exists_le (E q m) hp0 hp1 _ _) ?_
  have hterm : ∀ t ∈ E q m ×ˢ (Q q ×ˢ Q q),
      prob (E q m) p (fun h =>
        t.2.1 ≠ t.1.1.1 ∧ t.2.1 ≠ t.1.2.1 ∧ t.2.2 ≠ t.1.2.1 ∧ t.2.2 ≠ t.1.1.1 ∧
        t.1 ∈ h ∧ Disjoint (star t.1.1 t.2.1 ∪ star t.1.2 t.2.2) h) ≤
      p * (1 - p) ^ (2 * m) := by
    intro ⟨e, j1, j2⟩ ht
    have heE : e ∈ E q m := (Finset.mem_product.mp ht).1
    by_cases hc : j1 ≠ e.1.1 ∧ j1 ≠ e.2.1 ∧ j2 ≠ e.2.1 ∧ j2 ≠ e.1.1
    · rcases hc with ⟨h1a, h1b, h2a, h2b⟩
      rcases disjoint_star_edge heE h1a h1b h2b with ⟨hn1, hn2, hdisj⟩
      have hBsub : star e.1 j1 ∪ star e.2 j2 ⊆ E q m :=
        Finset.union_subset (star_subset_E e.1 h1a) (star_subset_E e.2 h2a)
      have heB : e ∉ star e.1 j1 ∪ star e.2 j2 := by
        rw [Finset.mem_union]
        rintro (h1 | h2)
        · exact hn1 h1
        · exact hn2 h2
      have hBcard : (star e.1 j1 ∪ star e.2 j2).card = 2 * m := by
        rw [Finset.card_union_of_disjoint hdisj, card_star, card_star]
        ring
      have hmono : prob (E q m) p (fun h =>
            j1 ≠ e.1.1 ∧ j1 ≠ e.2.1 ∧ j2 ≠ e.2.1 ∧ j2 ≠ e.1.1 ∧
            e ∈ h ∧ Disjoint (star e.1 j1 ∪ star e.2 j2) h) ≤
          prob (E q m) p (fun h => e ∈ h ∧ Disjoint (star e.1 j1 ∪ star e.2 j2) h) :=
        prob_mono (E q m) hp0 hp1 fun _ _ ⟨_, _, _, _, h1, h2⟩ => ⟨h1, h2⟩
      rw [prob_mem_disjoint (E q m) _ p heE hBsub heB, hBcard] at hmono
      exact hmono
    · have hzero : prob (E q m) p (fun h =>
            j1 ≠ e.1.1 ∧ j1 ≠ e.2.1 ∧ j2 ≠ e.2.1 ∧ j2 ≠ e.1.1 ∧
            e ∈ h ∧ Disjoint (star e.1 j1 ∪ star e.2 j2) h) = 0 := by
        unfold prob
        apply Finset.sum_eq_zero
        intro h _
        split_ifs with h'
        · exact absurd ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1⟩ hc
        · rfl
      rw [hzero]
      have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
      positivity
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hEcard : (E q m).card ≤ (q * m) ^ 2 := by
    calc (E q m).card
        ≤ (U q m ×ˢ U q m).card := Finset.card_filter_le _ _
      _ = (q * m) ^ 2 := by
          simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
  have hcard : (E q m ×ˢ (Q q ×ˢ Q q)).card ≤ q ^ 4 * m ^ 2 := by
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    nlinarith [show (q * m) ^ 2 * (q * q) = q ^ 4 * m ^ 2 by ring]
  have hcardR : ((E q m ×ˢ (Q q ×ˢ Q q)).card : ℝ) ≤ (q : ℝ) ^ 4 * (m : ℝ) ^ 2 := by
    exact_mod_cast hcard
  have hnonneg : 0 ≤ p * (1 - p) ^ (2 * m) := by
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    positivity
  have hmul := mul_le_mul_of_nonneg_right hcardR hnonneg
  linarith

lemma prob_Bad4_le {q : ℕ} (hq : 2 ≤ q) (m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    prob (E q m) p (Bad4 q m) ≤
      (q : ℝ) ^ 2 * (4 : ℝ) ^ m * Real.exp (- ((m : ℝ) ^ 2 / (400 * (q : ℝ) ^ 6)) * p) := by
  let S := Q q ×ˢ (Q q ×ˢ ((Finset.univ : Finset (Fin m)).powerset ×ˢ
    (Finset.univ : Finset (Fin m)).powerset))
  have hle : prob (E q m) p (Bad4 q m) ≤
      prob (E q m) p (fun h => ∃ t ∈ S,
        t.1 < t.2.1 ∧ m ≤ 20 * q ^ 3 * t.2.2.1.card ∧ m ≤ 20 * q ^ 3 * t.2.2.2.card ∧
        Disjoint (bipEdges t.1 t.2.1 t.2.2.1 t.2.2.2) h) := by
    apply prob_mono (E q m) hp0 hp1
    intro h _ ⟨i, hi, j, hj, hij, A, hA, B, hB, hAc, hBc, hd⟩
    exact ⟨(i, j, A, B),
      Finset.mem_product.mpr ⟨hi, Finset.mem_product.mpr ⟨hj, Finset.mem_product.mpr ⟨hA, hB⟩⟩⟩,
      hij, hAc, hBc, hd⟩
  refine le_trans hle ?_
  refine le_trans (prob_exists_le (E q m) hp0 hp1 S _) ?_
  have hterm : ∀ t ∈ S,
      prob (E q m) p (fun h =>
        t.1 < t.2.1 ∧ m ≤ 20 * q ^ 3 * t.2.2.1.card ∧ m ≤ 20 * q ^ 3 * t.2.2.2.card ∧
        Disjoint (bipEdges t.1 t.2.1 t.2.2.1 t.2.2.2) h) ≤
      Real.exp (- ((m : ℝ) ^ 2 / (400 * (q : ℝ) ^ 6)) * p) := by
    intro ⟨i, j, A, B⟩ _
    by_cases hc : i < j ∧ m ≤ 20 * q ^ 3 * A.card ∧ m ≤ 20 * q ^ 3 * B.card
    · rcases hc with ⟨hij, hAc, hBc⟩
      have hmono : prob (E q m) p (fun h =>
            i < j ∧ m ≤ 20 * q ^ 3 * A.card ∧ m ≤ 20 * q ^ 3 * B.card ∧
            Disjoint (bipEdges i j A B) h) ≤
          prob (E q m) p (fun h => Disjoint (bipEdges i j A B) h) :=
        prob_mono (E q m) hp0 hp1 fun _ _ ⟨_, _, _, hd⟩ => hd
      rw [prob_disjoint (E q m) _ p (bipEdges_subset_E hij A B), card_bipEdges] at hmono
      refine le_trans hmono (le_trans (one_sub_pow_le_exp hp1 (A.card * B.card)) ?_)
      apply Real.exp_le_exp.mpr
      have hnat : m ^ 2 ≤ 400 * q ^ 6 * (A.card * B.card) := by
        have hmul := Nat.mul_le_mul hAc hBc
        have h1 : m * m = m ^ 2 := by ring
        have h2 : 20 * q ^ 3 * A.card * (20 * q ^ 3 * B.card) =
            400 * q ^ 6 * (A.card * B.card) := by ring
        omega
      have hreal : (m : ℝ) ^ 2 ≤ 400 * (q : ℝ) ^ 6 * ((A.card * B.card : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have hqpos : (0 : ℝ) < 400 * (q : ℝ) ^ 6 := by
        have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
        positivity
      have hdiv : (m : ℝ) ^ 2 / (400 * (q : ℝ) ^ 6) ≤ ((A.card * B.card : ℕ) : ℝ) :=
        (div_le_iff₀ hqpos).mpr (by linarith)
      nlinarith
    · have hzero : prob (E q m) p (fun h =>
            i < j ∧ m ≤ 20 * q ^ 3 * A.card ∧ m ≤ 20 * q ^ 3 * B.card ∧
            Disjoint (bipEdges i j A B) h) = 0 := by
        unfold prob
        apply Finset.sum_eq_zero
        intro h _
        split_ifs with h'
        · exact absurd ⟨h'.1, h'.2.1, h'.2.2.1⟩ hc
        · rfl
      rw [hzero]
      exact le_of_lt (Real.exp_pos _)
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hScard : S.card = q ^ 2 * 4 ^ m := by
    simp only [S, Finset.card_product, Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
    have h4 : (2 ^ m) * (2 ^ m) = 4 ^ m := by
      rw [← mul_pow]
      norm_num
    calc q * (q * (2 ^ m * 2 ^ m)) = (q * q) * (2 ^ m * 2 ^ m) := by ring
      _ = q ^ 2 * 4 ^ m := by rw [sq, h4]
  rw [hScard]
  push_cast
  exact le_rfl

lemma card_biUnion_crossOut_ge {q m : ℕ} (M : Finset (V q m)) (k : M → Fin q) :
    M.card * (m - M.card) ≤
      ((Finset.univ : Finset M).biUnion (fun u => crossOut M u.1 (k u))).card := by
  rw [Finset.card_biUnion]
  · calc M.card * (m - M.card)
        = ∑ _u : M, (m - M.card) := by simp [Finset.sum_const]
      _ ≤ ∑ u : M, (crossOut M u.1 (k u)).card :=
          Finset.sum_le_sum fun u _ => card_crossOut_ge M u.1 (k u)
  · intro u1 _ u2 _ hne
    exact disjoint_crossOut u1.2 u2.2 (fun h => hne (Subtype.ext h)) (k u1) (k u2)

lemma prob_Bad5_le (q m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    prob (E q m) p (Bad5 q m) ≤
      ∑ t ∈ Finset.Icc (Tlo m) (m / 20),
        (Nat.choose (q * m) t : ℝ) * (q : ℝ) ^ t * (1 - p) ^ (t * (m - t)) := by
  refine le_trans (prob_exists_le (E q m) hp0 hp1 (Finset.Icc (Tlo m) (m / 20)) _) ?_
  apply Finset.sum_le_sum
  intro t _
  refine le_trans (prob_exists_le (E q m) hp0 hp1 ((U q m).powersetCard t) _) ?_
  have hM : ∀ M ∈ (U q m).powersetCard t,
      prob (E q m) p (fun h => ∃ k : M → Fin q,
        (∀ u : M, k u ≠ u.1.1) ∧ ∀ u : M, Disjoint (crossOut M u.1 (k u)) h) ≤
      (q : ℝ) ^ t * (1 - p) ^ (t * (m - t)) := by
    intro M hM
    have hMcard : M.card = t := (Finset.mem_powersetCard.mp hM).2
    have hle : prob (E q m) p (fun h => ∃ k : M → Fin q,
          (∀ u : M, k u ≠ u.1.1) ∧ ∀ u : M, Disjoint (crossOut M u.1 (k u)) h) ≤
        prob (E q m) p (fun h => ∃ k ∈ (Finset.univ : Finset (M → Fin q)),
          (∀ u : M, k u ≠ u.1.1) ∧
          Disjoint ((Finset.univ : Finset M).biUnion (fun u => crossOut M u.1 (k u))) h) := by
      apply prob_mono (E q m) hp0 hp1
      intro h _ ⟨k, hkne, hkd⟩
      refine ⟨k, Finset.mem_univ _, hkne, ?_⟩
      rw [Finset.disjoint_biUnion_left]
      intro u _
      exact hkd u
    refine le_trans hle ?_
    refine le_trans (prob_exists_le (E q m) hp0 hp1 _ _) ?_
    have hk : ∀ k ∈ (Finset.univ : Finset (M → Fin q)),
        prob (E q m) p (fun h => (∀ u : M, k u ≠ u.1.1) ∧
          Disjoint ((Finset.univ : Finset M).biUnion (fun u => crossOut M u.1 (k u))) h) ≤
        (1 - p) ^ (t * (m - t)) := by
      intro k _
      by_cases hkn : ∀ u : M, k u ≠ u.1.1
      · set B := (Finset.univ : Finset M).biUnion (fun u => crossOut M u.1 (k u))
        have hBsub : B ⊆ E q m := by
          intro e he
          rcases Finset.mem_biUnion.mp he with ⟨u, _, heu⟩
          exact crossOut_subset_E M u.1 (hkn u) heu
        have hBge : t * (m - t) ≤ B.card := by
          rw [← hMcard]
          exact card_biUnion_crossOut_ge M k
        have hmono : prob (E q m) p (fun h => (∀ u : M, k u ≠ u.1.1) ∧ Disjoint B h) ≤
            prob (E q m) p (fun h => Disjoint B h) :=
          prob_mono (E q m) hp0 hp1 fun _ _ ⟨_, hd⟩ => hd
        rw [prob_disjoint (E q m) B p hBsub] at hmono
        exact le_trans hmono (pow_le_pow_of_le_one (sub_nonneg.mpr hp1) (by linarith) hBge)
      · have hzero : prob (E q m) p (fun h => (∀ u : M, k u ≠ u.1.1) ∧
            Disjoint ((Finset.univ : Finset M).biUnion (fun u => crossOut M u.1 (k u))) h) = 0 := by
          unfold prob
          apply Finset.sum_eq_zero
          intro h _
          split_ifs with h'
          · exact absurd h'.1 hkn
          · rfl
        rw [hzero]
        have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
        positivity
    refine le_trans (Finset.sum_le_sum hk) ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_fin, hMcard]
    push_cast
    exact le_rfl
  refine le_trans (Finset.sum_le_sum hM) ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_assoc]

lemma prob_Bad6_le (q m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    prob (E q m) p (Bad6 q m) ≤
      p * ∑ t ∈ Finset.Icc 2 (Tlo m),
        (Nat.choose (q * m) t : ℝ) * (q : ℝ) ^ t * (t : ℝ) ^ 2 * (1 - p) ^ (t * (m - t)) := by
  rw [Finset.mul_sum]
  refine le_trans (prob_exists_le (E q m) hp0 hp1 (Finset.Icc 2 (Tlo m)) _) ?_
  apply Finset.sum_le_sum
  intro t _
  refine le_trans (prob_exists_le (E q m) hp0 hp1 ((U q m).powersetCard t) _) ?_
  have hM : ∀ M ∈ (U q m).powersetCard t,
      prob (E q m) p (fun h => ∃ k : M → Fin q, (∀ u : M, k u ≠ u.1.1) ∧
        (∃ e ∈ (M ×ˢ M).filter (fun e => e.1.1 < e.2.1), e ∈ h) ∧
        ∀ u : M, Disjoint (crossOut M u.1 (k u)) h) ≤
      p * ((q : ℝ) ^ t * (t : ℝ) ^ 2 * (1 - p) ^ (t * (m - t))) := by
    intro M hM
    have hMcard : M.card = t := (Finset.mem_powersetCard.mp hM).2
    let EM := (M ×ˢ M).filter (fun e => e.1.1 < e.2.1)
    have hle : prob (E q m) p (fun h => ∃ k : M → Fin q, (∀ u : M, k u ≠ u.1.1) ∧
          (∃ e ∈ EM, e ∈ h) ∧ ∀ u : M, Disjoint (crossOut M u.1 (k u)) h) ≤
        prob (E q m) p (fun h => ∃ ke ∈ (Finset.univ : Finset (M → Fin q)) ×ˢ EM,
          (∀ u : M, ke.1 u ≠ u.1.1) ∧ ke.2 ∈ h ∧
          Disjoint ((Finset.univ : Finset M).biUnion (fun u => crossOut M u.1 (ke.1 u))) h) := by
      apply prob_mono (E q m) hp0 hp1
      intro h _ ⟨k, hkne, ⟨e, heEM, heh⟩, hkd⟩
      refine ⟨(k, e), Finset.mem_product.mpr ⟨Finset.mem_univ _, heEM⟩, hkne, heh, ?_⟩
      rw [Finset.disjoint_biUnion_left]
      intro u _
      exact hkd u
    refine le_trans hle ?_
    refine le_trans (prob_exists_le (E q m) hp0 hp1 _ _) ?_
    have hke : ∀ ke ∈ (Finset.univ : Finset (M → Fin q)) ×ˢ EM,
        prob (E q m) p (fun h => (∀ u : M, ke.1 u ≠ u.1.1) ∧ ke.2 ∈ h ∧
          Disjoint ((Finset.univ : Finset M).biUnion (fun u => crossOut M u.1 (ke.1 u))) h) ≤
        p * (1 - p) ^ (t * (m - t)) := by
      intro ⟨k, e⟩ hke
      have heEM : e ∈ EM := (Finset.mem_product.mp hke).2
      have he1M : e.1 ∈ M := (Finset.mem_product.mp (Finset.mem_filter.mp heEM).1).1
      have he2M : e.2 ∈ M := (Finset.mem_product.mp (Finset.mem_filter.mp heEM).1).2
      have heE : e ∈ E q m := by
        unfold E
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          (Finset.mem_filter.mp heEM).2⟩
      by_cases hkn : ∀ u : M, k u ≠ u.1.1
      · set B := (Finset.univ : Finset M).biUnion (fun u => crossOut M u.1 (k u))
        have hBsub : B ⊆ E q m := by
          intro e' he'
          rcases Finset.mem_biUnion.mp he' with ⟨u, _, heu⟩
          exact crossOut_subset_E M u.1 (hkn u) heu
        have heB : e ∉ B := by
          intro heB
          rcases Finset.mem_biUnion.mp heB with ⟨u, _, heu⟩
          exact not_mem_crossOut_of_both_mem u.2 (k u) he1M he2M heu
        have hBge : t * (m - t) ≤ B.card := by
          rw [← hMcard]
          exact card_biUnion_crossOut_ge M k
        have hmono : prob (E q m) p (fun h => (∀ u : M, k u ≠ u.1.1) ∧ e ∈ h ∧ Disjoint B h) ≤
            prob (E q m) p (fun h => e ∈ h ∧ Disjoint B h) :=
          prob_mono (E q m) hp0 hp1 fun _ _ ⟨_, h1, h2⟩ => ⟨h1, h2⟩
        rw [prob_mem_disjoint (E q m) B p heE hBsub heB] at hmono
        exact le_trans hmono
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (sub_nonneg.mpr hp1) (by linarith) hBge) hp0)
      · have hzero : prob (E q m) p (fun h => (∀ u : M, k u ≠ u.1.1) ∧ e ∈ h ∧
            Disjoint ((Finset.univ : Finset M).biUnion (fun u => crossOut M u.1 (k u))) h) = 0 := by
          unfold prob
          apply Finset.sum_eq_zero
          intro h _
          split_ifs with h'
          · exact absurd h'.1 hkn
          · rfl
        rw [hzero]
        have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
        positivity
    refine le_trans (Finset.sum_le_sum hke) ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_univ, Fintype.card_fun,
      Fintype.card_coe, Fintype.card_fin, hMcard]
    have hEMcard : EM.card ≤ t ^ 2 := by
      calc EM.card
          ≤ (M ×ˢ M).card := Finset.card_filter_le _ _
        _ = t ^ 2 := by rw [Finset.card_product, hMcard, sq]
    have hEMR : ((q ^ t * EM.card : ℕ) : ℝ) ≤ (q : ℝ) ^ t * (t : ℝ) ^ 2 := by
      have : q ^ t * EM.card ≤ q ^ t * t ^ 2 := Nat.mul_le_mul_left _ hEMcard
      exact_mod_cast this
    have hnonneg : 0 ≤ p * (1 - p) ^ (t * (m - t)) := by
      have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
      positivity
    have hmul := mul_le_mul_of_nonneg_right hEMR hnonneg
    linarith
  refine le_trans (Finset.sum_le_sum hM) ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  ring_nf
  exact le_rfl

end FiniteBounds

section Asymptotics

lemma tendsto_const_div_of_atTop {f : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (a : ℝ) : Filter.Tendsto (fun m => a / f m) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun m => (f m)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hf
  have h2 : Filter.Tendsto (fun m => a * (f m)⁻¹) Filter.atTop (nhds (a * 0)) :=
    h1.const_mul a
  simpa [div_eq_mul_inv] using h2

lemma choose_le_pow_div_factorial (n t : ℕ) :
    (n.choose t : ℝ) ≤ (n : ℝ) ^ t / (t.factorial : ℝ) := by
  have hfac_pos : (0 : ℝ) < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
  rw [le_div_iff₀ hfac_pos]
  have h1 : n.choose t * t.factorial ≤ n ^ t := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n t
  exact_mod_cast h1

lemma pow_le_three_pow_mul_factorial (t : ℕ) :
    (t : ℝ) ^ t ≤ (3 : ℝ) ^ t * (t.factorial : ℝ) := by
  induction t with
  | zero =>
    simp
  | succ k ih =>
    cases k with
    | zero =>
      norm_num
    | succ r =>
      set k := r + 1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hexp : ((k + 1 : ℝ) / (k : ℝ)) ^ k ≤ 3 := by
        have h1 : (k + 1 : ℝ) / (k : ℝ) = 1 / (k : ℝ) + 1 := by field_simp; ring
        rw [h1]
        have h2 : (1 / (k : ℝ) + 1) ^ k ≤ (Real.exp (1 / (k : ℝ))) ^ k :=
          pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (1 / (k : ℝ))) k
        rw [← Real.exp_nat_mul] at h2
        have h3 : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp
        rw [h3] at h2
        linarith [Real.exp_one_lt_d9]
      have hfac : ((k + 1).factorial : ℝ) = (k + 1 : ℝ) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hpow : ((k + 1 : ℕ) : ℝ) ^ (k + 1) =
          (k + 1 : ℝ) * (((k + 1 : ℝ) / (k : ℝ)) ^ k * (k : ℝ) ^ k) := by
        push_cast
        rw [pow_succ']
        congr 1
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero k (ne_of_gt hk_pos))]
      have hmul : ((k + 1 : ℝ) / (k : ℝ)) ^ k * (k : ℝ) ^ k ≤
          3 * ((3 : ℝ) ^ k * (k.factorial : ℝ)) :=
        mul_le_mul hexp ih (by positivity) (by norm_num)
      have hkp : (0 : ℝ) ≤ (k + 1 : ℝ) := by positivity
      calc ((k + 1 : ℕ) : ℝ) ^ (k + 1)
          = (k + 1 : ℝ) * (((k + 1 : ℝ) / (k : ℝ)) ^ k * (k : ℝ) ^ k) := hpow
        _ ≤ (k + 1 : ℝ) * (3 * ((3 : ℝ) ^ k * (k.factorial : ℝ))) :=
            mul_le_mul_of_nonneg_left hmul hkp
        _ = (3 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) := by
            rw [hfac, pow_succ']; ring

lemma sq_le_three_pow (t : ℕ) : (t : ℝ) ^ 2 ≤ (3 : ℝ) ^ t := by
  induction t with
  | zero => norm_num
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ r =>
      cases r with
      | zero => norm_num
      | succ s =>
        set k := s + 2
        have hk : (2 : ℝ) ≤ (k : ℝ) := by
          have : 2 ≤ k := by omega
          exact_mod_cast this
        have hsq : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 3 * (k : ℝ) ^ 2 := by
          push_cast
          nlinarith
        calc ((k + 1 : ℕ) : ℝ) ^ 2
            ≤ 3 * (k : ℝ) ^ 2 := hsq
          _ ≤ 3 * (3 : ℝ) ^ k := by linarith
          _ = (3 : ℝ) ^ (k + 1) := by ring

lemma sum_half_pow_range_le (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k ≤ 2 := by
  have h : ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h]
  have : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ n := by positivity
  linarith

lemma sum_half_pow_Icc_le (a b : ℕ) :
    ∑ t ∈ Finset.Icc a b, (1 / 2 : ℝ) ^ t ≤ 2 * (1 / 2 : ℝ) ^ a := by
  by_cases hab : a ≤ b
  · have heq : Finset.Icc a b = (Finset.range (b + 1 - a)).image (fun k => a + k) := by
      ext t
      rw [Finset.mem_Icc, Finset.mem_image]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨t - a, Finset.mem_range.mpr (by omega), by omega⟩
      · rintro ⟨k, hk, rfl⟩
        rw [Finset.mem_range] at hk
        omega
    rw [heq, Finset.sum_image]
    · calc ∑ k ∈ Finset.range (b + 1 - a), (1 / 2 : ℝ) ^ (a + k)
          = (1 / 2 : ℝ) ^ a * ∑ k ∈ Finset.range (b + 1 - a), (1 / 2 : ℝ) ^ k := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            rw [pow_add]
        _ ≤ (1 / 2 : ℝ) ^ a * 2 :=
            mul_le_mul_of_nonneg_left (sum_half_pow_range_le _) (by positivity)
        _ = 2 * (1 / 2 : ℝ) ^ a := by ring
    · intro x _ y _ h
      dsimp only at h
      omega
  · have hempty : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hempty, Finset.sum_empty]
    positivity

lemma tendsto_sqrt_atTop : Filter.Tendsto Nat.sqrt Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨b * b, fun n hn => ?_⟩
  exact Nat.le_sqrt.mpr hn

lemma tendsto_Tlo_atTop : Filter.Tendsto Tlo Filter.atTop Filter.atTop :=
  tendsto_sqrt_atTop.comp tendsto_sqrt_atTop

lemma lt_Tlo_succ_pow_four (m : ℕ) : m < (Tlo m + 1) ^ 4 := by
  have h1 : m < (Nat.sqrt m + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt m
    nlinarith
  have h2 : Nat.sqrt m < (Tlo m + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt (Nat.sqrt m)
    unfold Tlo
    nlinarith
  have h3 : Nat.sqrt m + 1 ≤ (Tlo m + 1) ^ 2 := h2
  have h4 : (Nat.sqrt m + 1) ^ 2 ≤ ((Tlo m + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h3 2
  calc m < (Nat.sqrt m + 1) ^ 2 := h1
    _ ≤ ((Tlo m + 1) ^ 2) ^ 2 := h4
    _ = (Tlo m + 1) ^ 4 := by ring

lemma log_le_four_mul_Tlo_succ {m : ℕ} (hm : 1 ≤ m) :
    Real.log (m : ℝ) ≤ 4 * ((Tlo m : ℝ) + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hlt : (m : ℝ) ≤ ((Tlo m : ℝ) + 1) ^ 4 := by
    have := le_of_lt (lt_Tlo_succ_pow_four m)
    exact_mod_cast this
  have h1 : Real.log (m : ℝ) ≤ Real.log (((Tlo m : ℝ) + 1) ^ 4) :=
    Real.log_le_log hm_pos hlt
  rw [Real.log_pow] at h1
  have h2 : Real.log ((Tlo m : ℝ) + 1) ≤ (Tlo m : ℝ) + 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (Tlo m : ℝ) + 1 by positivity)
    linarith
  push_cast at h1
  linarith

lemma tendsto_log_div_self :
    Filter.Tendsto (fun m : ℕ => Real.log (m : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) := by
  have hsqrt_cast : Filter.Tendsto (fun m : ℕ => (Nat.sqrt m : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_sqrt_atTop
  have hupper : Filter.Tendsto (fun m : ℕ => (8 : ℝ) / (Nat.sqrt m : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_of_atTop hsqrt_cast 8
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact div_nonneg (Real.log_nonneg hm1) (by linarith)
  · filter_upwards [Filter.eventually_ge_atTop 16] with m hm
    have hTlo1 : 1 ≤ Tlo m := by
      unfold Tlo
      have h1 : 4 ≤ Nat.sqrt m := Nat.le_sqrt.mpr (by omega)
      exact Nat.le_sqrt.mpr (by omega)
    have hTlo_le_sqrt : Tlo m ≤ Nat.sqrt m := Nat.sqrt_le_self _
    have hsqrt_pos : 0 < Nat.sqrt m := by omega
    have hsqrt_sq : (Nat.sqrt m : ℝ) * (Nat.sqrt m : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.sqrt_le m
    have hlog : Real.log (m : ℝ) ≤ 8 * (Nat.sqrt m : ℝ) := by
      have h1 := log_le_four_mul_Tlo_succ (by omega : 1 ≤ m)
      have h2 : (Tlo m : ℝ) + 1 ≤ 2 * (Tlo m : ℝ) := by
        have : (1 : ℝ) ≤ (Tlo m : ℝ) := by exact_mod_cast hTlo1
        linarith
      have h3 : (Tlo m : ℝ) ≤ (Nat.sqrt m : ℝ) := by exact_mod_cast hTlo_le_sqrt
      linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hsp : (0 : ℝ) < (Nat.sqrt m : ℝ) := by exact_mod_cast hsqrt_pos
    rw [div_le_div_iff₀ hm_pos hsp]
    nlinarith

lemma eventually_mp_bounds {p : ℕ → ℝ} {c : ℝ}
    (hp_lim : Filter.Tendsto (fun m : ℕ => (m : ℝ) * p m - Real.log (m : ℝ)) Filter.atTop (nhds c)) :
    ∀ᶠ m : ℕ in Filter.atTop,
      Real.log (m : ℝ) + c - 1 ≤ (m : ℝ) * p m ∧ (m : ℝ) * p m ≤ Real.log (m : ℝ) + c + 1 := by
  have hmem : Set.Ioo (c - 1) (c + 1) ∈ nhds c := Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [hp_lim.eventually hmem] with m hm
  rcases hm with ⟨h1, h2⟩
  constructor <;> linarith

lemma one_sub_pow_m_le {m : ℕ} (hm : 1 ≤ m) {pm c : ℝ} (hp1 : pm ≤ 1)
    (hlo : Real.log (m : ℝ) + c - 1 ≤ (m : ℝ) * pm) :
    (1 - pm) ^ m ≤ Real.exp (1 - c) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  refine le_trans (one_sub_pow_le_exp hp1 m) ?_
  have hexp : Real.exp (- (m : ℝ) * pm) ≤ Real.exp (1 - c - Real.log (m : ℝ)) := by
    apply Real.exp_le_exp.mpr
    linarith
  refine le_trans hexp ?_
  rw [Real.exp_sub, Real.exp_log hm_pos]

lemma tendsto_p_zero {p : ℕ → ℝ} (hp : ∀ m, 0 ≤ p m ∧ p m ≤ 1) {c : ℝ}
    (hp_lim : Filter.Tendsto (fun m : ℕ => (m : ℝ) * p m - Real.log (m : ℝ)) Filter.atTop (nhds c)) :
    Filter.Tendsto p Filter.atTop (nhds 0) := by
  have hupper : Filter.Tendsto (fun m : ℕ => Real.log (m : ℝ) / (m : ℝ) + (|c| + 1) / (m : ℝ))
      Filter.atTop (nhds 0) := by
    have h2 : Filter.Tendsto (fun m : ℕ => (|c| + 1) / (m : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_div_of_atTop tendsto_natCast_atTop_atTop (|c| + 1)
    simpa using tendsto_log_div_self.add h2
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards with m
    exact (hp m).1
  · filter_upwards [Filter.eventually_ge_atTop 1, eventually_mp_bounds hp_lim] with m hm ⟨_, hhi⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have h1 : (m : ℝ) * p m ≤ Real.log (m : ℝ) + (|c| + 1) := by
      linarith [le_abs_self c]
    rw [← add_div, le_div_iff₀ hm_pos]
    linarith

lemma tendsto_prob_Bad1 {q : ℕ} {p : ℕ → ℝ} (hp : ∀ m, 0 ≤ p m ∧ p m ≤ 1) {c : ℝ}
    (hp_lim : Filter.Tendsto (fun m : ℕ => (m : ℝ) * p m - Real.log (m : ℝ)) Filter.atTop (nhds c)) :
    Filter.Tendsto (fun m => prob (E q m) (p m) (Bad1 q m)) Filter.atTop (nhds 0) := by
  have hupper : Filter.Tendsto
      (fun m : ℕ => (q : ℝ) ^ 3 * (Real.exp (1 - c)) ^ 2 / (m : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_of_atTop tendsto_natCast_atTop_atTop ((q : ℝ) ^ 3 * (Real.exp (1 - c)) ^ 2)
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards with m
    exact prob_nonneg (E q m) (hp m).1 (hp m).2 _
  · filter_upwards [Filter.eventually_ge_atTop 1, eventually_mp_bounds hp_lim] with m hm ⟨hlo, _⟩
    refine le_trans (prob_Bad1_le q m (hp m).1 (hp m).2) ?_
    have h1 : (1 - p m) ^ (2 * m) = ((1 - p m) ^ m) ^ 2 := by rw [mul_comm, pow_mul]
    rw [h1]
    have h2 : (1 - p m) ^ m ≤ Real.exp (1 - c) / (m : ℝ) := one_sub_pow_m_le hm (hp m).2 hlo
    have h3 : ((1 - p m) ^ m) ^ 2 ≤ (Real.exp (1 - c) / (m : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr (hp m).2) m) h2 2
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have h4 : (q : ℝ) ^ 3 * (m : ℝ) * ((1 - p m) ^ m) ^ 2 ≤
        (q : ℝ) ^ 3 * (m : ℝ) * (Real.exp (1 - c) / (m : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    refine le_trans h4 ?_
    have heq : (q : ℝ) ^ 3 * (m : ℝ) * (Real.exp (1 - c) / (m : ℝ)) ^ 2 =
        (q : ℝ) ^ 3 * (Real.exp (1 - c)) ^ 2 / (m : ℝ) := by
      field_simp
    linarith

lemma tendsto_prob_Bad2 {q : ℕ} {p : ℕ → ℝ} (hp : ∀ m, 0 ≤ p m ∧ p m ≤ 1) {c : ℝ}
    (hp_lim : Filter.Tendsto (fun m : ℕ => (m : ℝ) * p m - Real.log (m : ℝ)) Filter.atTop (nhds c)) :
    Filter.Tendsto (fun m => prob (E q m) (p m) (Bad2 q m)) Filter.atTop (nhds 0) := by
  have hupper : Filter.Tendsto (fun m : ℕ => (q : ℝ) * (1 / 2 : ℝ) ^ m) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (q : ℝ)
  have hlim0 : Filter.Tendsto (fun m : ℕ => (q : ℝ) * Real.exp (1 - c) / (m : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_div_of_atTop tendsto_natCast_atTop_atTop ((q : ℝ) * Real.exp (1 - c))
  have hev_half : ∀ᶠ m : ℕ in Filter.atTop,
      (q : ℝ) * (Real.exp (1 - c) / (m : ℝ)) ≤ 1 / 2 := by
    filter_upwards [hlim0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with m hm
    rw [← mul_div_assoc]
    exact le_of_lt hm
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards with m
    exact prob_nonneg (E q m) (hp m).1 (hp m).2 _
  · filter_upwards [Filter.eventually_ge_atTop 1, eventually_mp_bounds hp_lim, hev_half] with
      m hm ⟨hlo, _⟩ hhalf
    refine le_trans (prob_Bad2_le q m (hp m).1 (hp m).2) ?_
    have h1 : (q : ℝ) * (1 - p m) ^ m ≤ 1 / 2 :=
      le_trans (mul_le_mul_of_nonneg_left (one_sub_pow_m_le hm (hp m).2 hlo) (by positivity)) hhalf
    have h0 : 0 ≤ (q : ℝ) * (1 - p m) ^ m := by
      have h1p : 0 ≤ 1 - p m := sub_nonneg.mpr (hp m).2
      positivity
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 m) (by positivity)

lemma tendsto_prob_Bad3 {q : ℕ} {p : ℕ → ℝ} (hp : ∀ m, 0 ≤ p m ∧ p m ≤ 1) {c : ℝ}
    (hp_lim : Filter.Tendsto (fun m : ℕ => (m : ℝ) * p m - Real.log (m : ℝ)) Filter.atTop (nhds c)) :
    Filter.Tendsto (fun m => prob (E q m) (p m) (Bad3 q m)) Filter.atTop (nhds 0) := by
  have hupper : Filter.Tendsto
      (fun m : ℕ => (q : ℝ) ^ 4 * (Real.exp (1 - c)) ^ 2 * p m) Filter.atTop (nhds 0) := by
    simpa using (tendsto_p_zero hp hp_lim).const_mul ((q : ℝ) ^ 4 * (Real.exp (1 - c)) ^ 2)
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards with m
    exact prob_nonneg (E q m) (hp m).1 (hp m).2 _
  · filter_upwards [Filter.eventually_ge_atTop 1, eventually_mp_bounds hp_lim] with m hm ⟨hlo, _⟩
    refine le_trans (prob_Bad3_le q m (hp m).1 (hp m).2) ?_
    have h1 : (1 - p m) ^ (2 * m) = ((1 - p m) ^ m) ^ 2 := by rw [mul_comm, pow_mul]
    rw [h1]
    have h2 : (1 - p m) ^ m ≤ Real.exp (1 - c) / (m : ℝ) := one_sub_pow_m_le hm (hp m).2 hlo
    have h3 : ((1 - p m) ^ m) ^ 2 ≤ (Real.exp (1 - c) / (m : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr (hp m).2) m) h2 2
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have h4 : (q : ℝ) ^ 4 * (m : ℝ) ^ 2 * p m * ((1 - p m) ^ m) ^ 2 ≤
        (q : ℝ) ^ 4 * (m : ℝ) ^ 2 * p m * (Real.exp (1 - c) / (m : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left h3 (by have := (hp m).1; positivity)
    refine le_trans h4 ?_
    have heq : (q : ℝ) ^ 4 * (m : ℝ) ^ 2 * p m * (Real.exp (1 - c) / (m : ℝ)) ^ 2 =
        (q : ℝ) ^ 4 * (Real.exp (1 - c)) ^ 2 * p m := by
      field_simp
    linarith

lemma tendsto_prob_Bad4 {q : ℕ} (hq : 2 ≤ q) {p : ℕ → ℝ} (hp : ∀ m, 0 ≤ p m ∧ p m ≤ 1) {c : ℝ}
    (hp_lim : Filter.Tendsto (fun m : ℕ => (m : ℝ) * p m - Real.log (m : ℝ)) Filter.atTop (nhds c)) :
    Filter.Tendsto (fun m => prob (E q m) (p m) (Bad4 q m)) Filter.atTop (nhds 0) := by
  have hexp1 : Real.exp (-1 : ℝ) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  have hupper : Filter.Tendsto
      (fun m : ℕ => (q : ℝ) ^ 2 * (Real.exp (-1 : ℝ)) ^ m) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt (Real.exp_pos _)) hexp1).const_mul
      ((q : ℝ) ^ 2)
  have hlog_inf : Filter.Tendsto (fun m : ℕ => Real.log (m : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_log : ∀ᶠ m : ℕ in Filter.atTop,
      400 * (q : ℝ) ^ 6 * (Real.log 4 + 1) + (1 - c) ≤ Real.log (m : ℝ) :=
    hlog_inf.eventually (Filter.eventually_ge_atTop _)
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards with m
    exact prob_nonneg (E q m) (hp m).1 (hp m).2 _
  · filter_upwards [Filter.eventually_ge_atTop 1, eventually_mp_bounds hp_lim, hev_log] with
      m hm ⟨hlo, _⟩ hlog
    refine le_trans (prob_Bad4_le hq m (hp m).1 (hp m).2) ?_
    have h4 : (4 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 4) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    have hcomb : (q : ℝ) ^ 2 * (4 : ℝ) ^ m *
          Real.exp (- ((m : ℝ) ^ 2 / (400 * (q : ℝ) ^ 6)) * p m) =
        (q : ℝ) ^ 2 *
          Real.exp ((m : ℝ) * Real.log 4 - ((m : ℝ) ^ 2 / (400 * (q : ℝ) ^ 6)) * p m) := by
      rw [h4, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hcomb, ← Real.exp_nat_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hqpos : (0 : ℝ) < 400 * (q : ℝ) ^ 6 := by
      have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
      positivity
    have hmp : (Real.log 4 + 1) * (400 * (q : ℝ) ^ 6) ≤ (m : ℝ) * p m := by linarith
    have hdiv : Real.log 4 + 1 ≤ ((m : ℝ) * p m) / (400 * (q : ℝ) ^ 6) :=
      (le_div_iff₀ hqpos).mpr hmp
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := by positivity
    have hmul : (m : ℝ) * (Real.log 4 + 1) ≤ (m : ℝ) * (((m : ℝ) * p m) / (400 * (q : ℝ) ^ 6)) :=
      mul_le_mul_of_nonneg_left hdiv hm_nonneg
    have heq : (m : ℝ) * (((m : ℝ) * p m) / (400 * (q : ℝ) ^ 6)) =
        ((m : ℝ) ^ 2 / (400 * (q : ℝ) ^ 6)) * p m := by
      field_simp
    linarith

lemma tendsto_prob_Bad5 {q : ℕ} (hq : 2 ≤ q) {p : ℕ → ℝ} (hp : ∀ m, 0 ≤ p m ∧ p m ≤ 1) {c : ℝ}
    (hp_lim : Filter.Tendsto (fun m : ℕ => (m : ℝ) * p m - Real.log (m : ℝ)) Filter.atTop (nhds c)) :
    Filter.Tendsto (fun m => prob (E q m) (p m) (Bad5 q m)) Filter.atTop (nhds 0) := by
  have hupper : Filter.Tendsto (fun m : ℕ => 2 * (1 / 2 : ℝ) ^ (Tlo m)) Filter.atTop (nhds 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).comp tendsto_Tlo_atTop
    simpa using h.const_mul (2 : ℝ)
  set C : ℝ := 3 * (q : ℝ) ^ 2 * Real.exp ((19 / 20 : ℝ) * (1 - c))
  have hC_pos : 0 < C := by
    have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    positivity
  have hev_m : ∀ᶠ m : ℕ in Filter.atTop,
      (2 * C) ^ 20 * (16 : ℝ) ^ 5 ≤ (m : ℝ) ^ 4 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (Filter.eventually_ge_atTop (max 1 ((2 * C) ^ 20 * (16 : ℝ) ^ 5)))] with m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := le_trans (le_max_left _ _) hm
    have hm2 : (2 * C) ^ 20 * (16 : ℝ) ^ 5 ≤ (m : ℝ) := le_trans (le_max_right _ _) hm
    have hm_le_pow : (m : ℝ) ≤ (m : ℝ) ^ 4 := by
      have h1 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ hm1
      nlinarith
    exact le_trans hm2 hm_le_pow
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards with m
    exact prob_nonneg (E q m) (hp m).1 (hp m).2 _
  · filter_upwards [Filter.eventually_ge_atTop 16, eventually_mp_bounds hp_lim, hev_m] with
      m hm ⟨hlo, _⟩ hbig
    refine le_trans (prob_Bad5_le q m (hp m).1 (hp m).2) ?_
    refine le_trans ?_ (sum_half_pow_Icc_le (Tlo m) (m / 20))
    apply Finset.sum_le_sum
    intro t ht
    rw [Finset.mem_Icc] at ht
    rcases ht with ⟨ht_lo, ht_hi⟩
    have hTlo1 : 1 ≤ Tlo m := by
      unfold Tlo
      have h1 : 4 ≤ Nat.sqrt m := Nat.le_sqrt.mpr (by omega)
      exact Nat.le_sqrt.mpr (by omega)
    have ht_pos : 0 < t := lt_of_lt_of_le (by omega) ht_lo
    have ht_posR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hchoose : (Nat.choose (q * m) t : ℝ) * (q : ℝ) ^ t ≤
        (3 * (q : ℝ) ^ 2 * (m : ℝ) / (t : ℝ)) ^ t := by
      have h1 := choose_le_pow_div_factorial (q * m) t
      have h2 := pow_le_three_pow_mul_factorial t
      have hfac_pos : (0 : ℝ) < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
      have h3 : (1 : ℝ) / (t.factorial : ℝ) ≤ (3 : ℝ) ^ t / (t : ℝ) ^ t := by
        rw [div_le_div_iff₀ hfac_pos (pow_pos ht_posR t)]
        linarith
      calc (Nat.choose (q * m) t : ℝ) * (q : ℝ) ^ t
          ≤ (((q * m : ℕ) : ℝ) ^ t / (t.factorial : ℝ)) * (q : ℝ) ^ t :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ((q : ℝ) ^ 2 * (m : ℝ)) ^ t * ((1 : ℝ) / (t.factorial : ℝ)) := by
            push_cast
            rw [mul_pow, mul_pow, pow_two]
            ring
        _ ≤ ((q : ℝ) ^ 2 * (m : ℝ)) ^ t * ((3 : ℝ) ^ t / (t : ℝ) ^ t) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (3 * (q : ℝ) ^ 2 * (m : ℝ) / (t : ℝ)) ^ t := by
            rw [div_pow, mul_pow, mul_pow]
            ring
    have hsub : (1 - p m) ^ (t * (m - t)) ≤
        (Real.exp ((19 / 20 : ℝ) * (1 - c)) * Real.exp (- (19 / 20 : ℝ) * Real.log (m : ℝ))) ^ t := by
      refine le_trans (one_sub_pow_le_exp (hp m).2 (t * (m - t))) ?_
      rw [← Real.exp_add, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have htm : t ≤ m := by omega
      have h20t : 20 * t ≤ m := by omega
      have hmtR : ((m - t : ℕ) : ℝ) = (m : ℝ) - (t : ℝ) := Nat.cast_sub htm
      have h19 : (19 / 20 : ℝ) * (m : ℝ) ≤ (m : ℝ) - (t : ℝ) := by
        have : (20 : ℝ) * (t : ℝ) ≤ (m : ℝ) := by exact_mod_cast h20t
        linarith
      have hmul_p : (19 / 20 : ℝ) * ((m : ℝ) * p m) ≤ ((m - t : ℕ) : ℝ) * p m := by
        rw [hmtR]
        nlinarith [(hp m).1]
      have hbound : (19 / 20 : ℝ) * (Real.log (m : ℝ) + c - 1) ≤ ((m - t : ℕ) : ℝ) * p m := by
        linarith
      have hfinal : (t : ℝ) * ((19 / 20 : ℝ) * (Real.log (m : ℝ) + c - 1)) ≤
          (t : ℝ) * (((m - t : ℕ) : ℝ) * p m) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
      push_cast
      linarith
    have hprod : (Nat.choose (q * m) t : ℝ) * (q : ℝ) ^ t * (1 - p m) ^ (t * (m - t)) ≤
        (C * Real.exp (Real.log (m : ℝ) / 20) / (t : ℝ)) ^ t := by
      have hstep := mul_le_mul hchoose hsub (pow_nonneg (sub_nonneg.mpr (hp m).2) _) (by positivity)
      refine le_trans hstep ?_
      rw [← mul_pow]
      have hbase : (3 * (q : ℝ) ^ 2 * (m : ℝ) / (t : ℝ)) *
            (Real.exp ((19 / 20 : ℝ) * (1 - c)) * Real.exp (- (19 / 20 : ℝ) * Real.log (m : ℝ))) =
          C * Real.exp (Real.log (m : ℝ) / 20) / (t : ℝ) := by
        have hm_exp : (m : ℝ) * Real.exp (- (19 / 20 : ℝ) * Real.log (m : ℝ)) =
            Real.exp (Real.log (m : ℝ) / 20) := by
          calc (m : ℝ) * Real.exp (- (19 / 20 : ℝ) * Real.log (m : ℝ))
              = Real.exp (Real.log (m : ℝ)) * Real.exp (- (19 / 20 : ℝ) * Real.log (m : ℝ)) := by
                rw [Real.exp_log hm_pos]
            _ = Real.exp (Real.log (m : ℝ) + - (19 / 20 : ℝ) * Real.log (m : ℝ)) := by
                rw [← Real.exp_add]
            _ = Real.exp (Real.log (m : ℝ) / 20) := by congr 1; ring
        simp only [C]
        calc (3 * (q : ℝ) ^ 2 * (m : ℝ) / (t : ℝ)) *
              (Real.exp ((19 / 20 : ℝ) * (1 - c)) * Real.exp (- (19 / 20 : ℝ) * Real.log (m : ℝ)))
            = (3 * (q : ℝ) ^ 2 * Real.exp ((19 / 20 : ℝ) * (1 - c))) *
                ((m : ℝ) * Real.exp (- (19 / 20 : ℝ) * Real.log (m : ℝ))) / (t : ℝ) := by ring
          _ = 3 * (q : ℝ) ^ 2 * Real.exp ((19 / 20 : ℝ) * (1 - c)) *
                Real.exp (Real.log (m : ℝ) / 20) / (t : ℝ) := by rw [hm_exp]
      rw [hbase]
    refine le_trans hprod ?_
    have hbase_le : C * Real.exp (Real.log (m : ℝ) / 20) / (t : ℝ) ≤ 1 / 2 := by
      have hTlo_pow4 : (m : ℝ) ≤ 16 * (t : ℝ) ^ 4 := by
        have h1 : m < (Tlo m + 1) ^ 4 := lt_Tlo_succ_pow_four m
        have h2 : Tlo m + 1 ≤ 2 * t := by omega
        have h3 : (Tlo m + 1) ^ 4 ≤ (2 * t) ^ 4 := Nat.pow_le_pow_left h2 4
        have h4 : m ≤ 16 * t ^ 4 := by
          have : (2 * t) ^ 4 = 16 * t ^ 4 := by ring
          omega
        exact_mod_cast h4
      have hpow20 : (2 * C * Real.exp (Real.log (m : ℝ) / 20)) ^ 20 ≤ (t : ℝ) ^ 20 := by
        have hexp20 : (Real.exp (Real.log (m : ℝ) / 20)) ^ 20 = (m : ℝ) := by
          rw [← Real.exp_nat_mul]
          have : ((20 : ℕ) : ℝ) * (Real.log (m : ℝ) / 20) = Real.log (m : ℝ) := by
            push_cast; ring
          rw [this, Real.exp_log hm_pos]
        rw [mul_pow, hexp20]
        have ht20 : (m : ℝ) ^ 5 ≤ (16 : ℝ) ^ 5 * (t : ℝ) ^ 20 := by
          have h5 := pow_le_pow_left₀ (le_of_lt hm_pos) hTlo_pow4 5
          rw [mul_pow] at h5
          have : ((t : ℝ) ^ 4) ^ 5 = (t : ℝ) ^ 20 := by ring
          linarith
        have hmul_m : (2 * C) ^ 20 * (16 : ℝ) ^ 5 * (m : ℝ) ≤ (m : ℝ) ^ 5 := by
          have h5 : (m : ℝ) ^ 4 * (m : ℝ) = (m : ℝ) ^ 5 := by ring
          nlinarith
        have h16pos : (0 : ℝ) < (16 : ℝ) ^ 5 := by positivity
        nlinarith
      have hroot : 2 * C * Real.exp (Real.log (m : ℝ) / 20) ≤ (t : ℝ) := by
        by_contra hgt
        push Not at hgt
        have hstrict : (t : ℝ) ^ 20 < (2 * C * Real.exp (Real.log (m : ℝ) / 20)) ^ 20 :=
          pow_lt_pow_left₀ hgt (le_of_lt ht_posR) (by norm_num)
        linarith
      rw [div_le_iff₀ ht_posR]
      linarith
    exact pow_le_pow_left₀ (by positivity) hbase_le t

lemma tendsto_prob_Bad6 {q : ℕ} {p : ℕ → ℝ} (hp : ∀ m, 0 ≤ p m ∧ p m ≤ 1) {c : ℝ}
    (hp_lim : Filter.Tendsto (fun m : ℕ => (m : ℝ) * p m - Real.log (m : ℝ)) Filter.atTop (nhds c)) :
    Filter.Tendsto (fun m => prob (E q m) (p m) (Bad6 q m)) Filter.atTop (nhds 0) := by
  set A : ℝ := (q : ℝ) ^ 2 * Real.exp (1 - c)
  have hA_nonneg : 0 ≤ A := by positivity
  set K : ℝ := Real.exp 1 * Real.exp (3 * A)
  have hupper : Filter.Tendsto (fun m : ℕ => p m * K) Filter.atTop (nhds 0) := by
    simpa using (tendsto_p_zero hp hp_lim).mul_const K
  have hsqrt_p_zero : Filter.Tendsto (fun m : ℕ => (Nat.sqrt m : ℝ) * p m) Filter.atTop (nhds 0) := by
    have hsqrt_cast : Filter.Tendsto (fun m : ℕ => (Nat.sqrt m : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp tendsto_sqrt_atTop
    have hTlo_cast : Filter.Tendsto (fun m : ℕ => (Tlo m : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp tendsto_Tlo_atTop
    have hbound : Filter.Tendsto
        (fun m : ℕ => (4 * ((Tlo m : ℝ) + 1) + |c| + 1) / (Nat.sqrt m : ℝ))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun m : ℕ => (Tlo m : ℝ) / (Nat.sqrt m : ℝ))
          Filter.atTop (nhds 0) := by
        have hu : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / (Tlo m : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_const_div_of_atTop hTlo_cast 1
        refine squeeze_zero' ?_ ?_ hu
        · filter_upwards with m
          positivity
        · filter_upwards [Filter.eventually_ge_atTop 16] with m hm
          have hT1 : 1 ≤ Tlo m := by
            unfold Tlo
            exact Nat.le_sqrt.mpr (Nat.le_sqrt.mpr (by omega))
          have hTpos : (0 : ℝ) < (Tlo m : ℝ) := by exact_mod_cast (show 0 < Tlo m by omega)
          have hSpos : (0 : ℝ) < (Nat.sqrt m : ℝ) := by
            exact_mod_cast (show 0 < Nat.sqrt m by exact Nat.le_sqrt.mpr (by omega))
          have hsq : (Tlo m : ℝ) * (Tlo m : ℝ) ≤ (Nat.sqrt m : ℝ) := by
            exact_mod_cast Nat.sqrt_le (Nat.sqrt m)
          rw [div_le_div_iff₀ hSpos hTpos]
          linarith
      have h2 : Filter.Tendsto (fun m : ℕ => (4 + |c| + 1) / (Nat.sqrt m : ℝ))
          Filter.atTop (nhds 0) :=
        tendsto_const_div_of_atTop hsqrt_cast (4 + |c| + 1)
      have hsum := (h1.const_mul 4).add h2
      have hEq : (fun m : ℕ => 4 * ((Tlo m : ℝ) / (Nat.sqrt m : ℝ)) +
            (4 + |c| + 1) / (Nat.sqrt m : ℝ)) =
          (fun m : ℕ => (4 * ((Tlo m : ℝ) + 1) + |c| + 1) / (Nat.sqrt m : ℝ)) := by
        ext m; ring
      rw [hEq] at hsum
      simpa using hsum
    refine squeeze_zero' ?_ ?_ hbound
    · filter_upwards with m
      have := (hp m).1
      positivity
    · filter_upwards [Filter.eventually_ge_atTop 16, eventually_mp_bounds hp_lim] with m hm ⟨_, hhi⟩
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hSpos : (0 : ℝ) < (Nat.sqrt m : ℝ) := by
        exact_mod_cast (show 0 < Nat.sqrt m by exact Nat.le_sqrt.mpr (by omega))
      have hsq : (Nat.sqrt m : ℝ) * (Nat.sqrt m : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast Nat.sqrt_le m
      have hlog := log_le_four_mul_Tlo_succ (by omega : 1 ≤ m)
      have hmp : (m : ℝ) * p m ≤ 4 * ((Tlo m : ℝ) + 1) + |c| + 1 := by
        linarith [le_abs_self c]
      rw [le_div_iff₀ hSpos]
      have hp0 := (hp m).1
      nlinarith
  have hev_sp : ∀ᶠ m : ℕ in Filter.atTop, (Nat.sqrt m : ℝ) * p m ≤ 1 := by
    filter_upwards [hsqrt_p_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with m hm
    exact le_of_lt hm
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards with m
    exact prob_nonneg (E q m) (hp m).1 (hp m).2 _
  · filter_upwards [Filter.eventually_ge_atTop 1, eventually_mp_bounds hp_lim, hev_sp] with
      m hm ⟨hlo, _⟩ hsp
    refine le_trans (prob_Bad6_le q m (hp m).1 (hp m).2) ?_
    apply mul_le_mul_of_nonneg_left _ (hp m).1
    have hterm : ∀ t ∈ Finset.Icc 2 (Tlo m),
        (Nat.choose (q * m) t : ℝ) * (q : ℝ) ^ t * (t : ℝ) ^ 2 * (1 - p m) ^ (t * (m - t)) ≤
        Real.exp 1 * ((3 * A) ^ t / (t.factorial : ℝ)) := by
      intro t ht
      rw [Finset.mem_Icc] at ht
      rcases ht with ⟨_, ht_hi⟩
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have htm : t ≤ m := le_trans ht_hi (le_trans (Nat.sqrt_le_self _) (Nat.sqrt_le_self _))
      have ht2_le_sqrt : (t : ℝ) ^ 2 ≤ (Nat.sqrt m : ℝ) := by
        have h1 : t * t ≤ Tlo m * Tlo m := Nat.mul_le_mul ht_hi ht_hi
        have h2 : Tlo m * Tlo m ≤ Nat.sqrt m := Nat.sqrt_le (Nat.sqrt m)
        have h3 : t ^ 2 ≤ Nat.sqrt m := by rw [sq]; exact le_trans h1 h2
        exact_mod_cast h3
      have h1sub : (1 - p m) ^ (t * (m - t)) ≤
          Real.exp 1 * (Real.exp (1 - c) / (m : ℝ)) ^ t := by
        refine le_trans (one_sub_pow_le_exp (hp m).2 (t * (m - t))) ?_
        have hmtR : ((m - t : ℕ) : ℝ) = (m : ℝ) - (t : ℝ) := Nat.cast_sub htm
        have hpow_exp : (Real.exp (1 - c) / (m : ℝ)) ^ t =
            Real.exp ((t : ℝ) * (1 - c - Real.log (m : ℝ))) := by
          have hdiv : Real.exp (1 - c) / (m : ℝ) = Real.exp (1 - c - Real.log (m : ℝ)) := by
            rw [Real.exp_sub (1 - c) (Real.log (m : ℝ)), Real.exp_log hm_pos]
          rw [hdiv, ← Real.exp_nat_mul]
        rw [hpow_exp, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have ht2p : (t : ℝ) ^ 2 * p m ≤ 1 := by
          have := mul_le_mul_of_nonneg_right ht2_le_sqrt (hp m).1
          linarith
        have htmp : (t : ℝ) * (Real.log (m : ℝ) + c - 1) ≤ (t : ℝ) * ((m : ℝ) * p m) :=
          mul_le_mul_of_nonneg_left hlo (by positivity)
        push_cast
        rw [hmtR]
        nlinarith
      have hch := choose_le_pow_div_factorial (q * m) t
      have hsq3 := sq_le_three_pow t
      have hmul1 : (Nat.choose (q * m) t : ℝ) * (q : ℝ) ^ t * (t : ℝ) ^ 2 ≤
          ((q : ℝ) ^ 2 * (m : ℝ)) ^ t * (3 : ℝ) ^ t / (t.factorial : ℝ) := by
        have h1 : (Nat.choose (q * m) t : ℝ) * (q : ℝ) ^ t * (t : ℝ) ^ 2 ≤
            (((q * m : ℕ) : ℝ) ^ t / (t.factorial : ℝ)) * (q : ℝ) ^ t * (3 : ℝ) ^ t := by
          have ha : (Nat.choose (q * m) t : ℝ) * (q : ℝ) ^ t ≤
              (((q * m : ℕ) : ℝ) ^ t / (t.factorial : ℝ)) * (q : ℝ) ^ t :=
            mul_le_mul_of_nonneg_right hch (by positivity)
          exact mul_le_mul ha hsq3 (by positivity) (by positivity)
        refine le_trans h1 ?_
        push_cast
        rw [mul_pow, mul_pow, pow_two]
        ring_nf
        exact le_rfl
      have hprod := mul_le_mul hmul1 h1sub (pow_nonneg (sub_nonneg.mpr (hp m).2) _) (by positivity)
      refine le_trans hprod ?_
      have heq : ((q : ℝ) ^ 2 * (m : ℝ)) ^ t * (3 : ℝ) ^ t / (t.factorial : ℝ) *
            (Real.exp 1 * (Real.exp (1 - c) / (m : ℝ)) ^ t) =
          Real.exp 1 * ((3 * A) ^ t / (t.factorial : ℝ)) := by
        simp only [A]
        rw [div_pow, mul_pow, mul_pow, mul_pow]
        have hmne : (m : ℝ) ^ t ≠ 0 := pow_ne_zero t (ne_of_gt hm_pos)
        field_simp
      linarith
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.exp_pos 1))
    have hsub_range : Finset.Icc 2 (Tlo m) ⊆ Finset.range (Tlo m + 1) := by
      intro t ht
      rw [Finset.mem_Icc] at ht
      rw [Finset.mem_range]
      omega
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_range
      (fun t _ _ => by positivity)) ?_
    exact Real.sum_le_exp_of_nonneg (by positivity) (Tlo m + 1)

lemma tendsto_prob_Goal {q : ℕ} (hq : 2 ≤ q) {p : ℕ → ℝ} (hp : ∀ m, 0 ≤ p m ∧ p m ≤ 1) {c : ℝ}
    (hp_lim : Filter.Tendsto (fun m : ℕ => (m : ℝ) * p m - Real.log (m : ℝ)) Filter.atTop (nhds c)) :
    Filter.Tendsto (fun m => prob (E q m) (p m) (Goal q m)) Filter.atTop (nhds 1) := by
  have hb1 := tendsto_prob_Bad1 (q := q) hp hp_lim
  have hb2 := tendsto_prob_Bad2 (q := q) hp hp_lim
  have hb3 := tendsto_prob_Bad3 (q := q) hp hp_lim
  have hb4 := tendsto_prob_Bad4 hq hp hp_lim
  have hb5 := tendsto_prob_Bad5 hq hp hp_lim
  have hb6 := tendsto_prob_Bad6 (q := q) hp hp_lim
  have hsum_zero : Filter.Tendsto (fun m : Nat =>
      prob (E q m) (p m) (Bad1 q m) + prob (E q m) (p m) (Bad2 q m) +
      prob (E q m) (p m) (Bad3 q m) + prob (E q m) (p m) (Bad4 q m) +
      prob (E q m) (p m) (Bad5 q m) + prob (E q m) (p m) (Bad6 q m))
      Filter.atTop (nhds 0) := by
    simpa using ((((hb1.add hb2).add hb3).add hb4).add hb5).add hb6
  have hlo_lim : Filter.Tendsto (fun m : Nat =>
      1 - (prob (E q m) (p m) (Bad1 q m) + prob (E q m) (p m) (Bad2 q m) +
      prob (E q m) (p m) (Bad3 q m) + prob (E q m) (p m) (Bad4 q m) +
      prob (E q m) (p m) (Bad5 q m) + prob (E q m) (p m) (Bad6 q m)))
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hsum_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
  · filter_upwards with m
    have hcompl := prob_add_compl (E q m) (p m) (Goal q m)
    have hnot : prob (E q m) (p m) (fun h => ¬ Goal q m h) ≤
        prob (E q m) (p m) (Bad1 q m) + prob (E q m) (p m) (Bad2 q m) +
        prob (E q m) (p m) (Bad3 q m) + prob (E q m) (p m) (Bad4 q m) +
        prob (E q m) (p m) (Bad5 q m) + prob (E q m) (p m) (Bad6 q m) := by
      have h1 : prob (E q m) (p m) (fun h => ¬ Goal q m h) ≤
          prob (E q m) (p m) (fun h => Bad1 q m h ∨ Bad2 q m h ∨ Bad3 q m h ∨
            Bad4 q m h ∨ Bad5 q m h ∨ Bad6 q m h) := by
        apply prob_mono (E q m) (hp m).1 (hp m).2
        intro h hh hng
        rw [Finset.mem_powerset] at hh
        by_contra hnb
        push Not at hnb
        rcases hnb with ⟨h1, h2, h3, h4, h5, h6⟩
        exact hng (good_of_not_bad hq hh h1 h2 h3 h4 h5 h6)
      have ho1 := prob_or_le (E q m) (hp m).1 (hp m).2 (Bad1 q m)
        (fun h => Bad2 q m h ∨ Bad3 q m h ∨ Bad4 q m h ∨ Bad5 q m h ∨ Bad6 q m h)
      have ho2 := prob_or_le (E q m) (hp m).1 (hp m).2 (Bad2 q m)
        (fun h => Bad3 q m h ∨ Bad4 q m h ∨ Bad5 q m h ∨ Bad6 q m h)
      have ho3 := prob_or_le (E q m) (hp m).1 (hp m).2 (Bad3 q m)
        (fun h => Bad4 q m h ∨ Bad5 q m h ∨ Bad6 q m h)
      have ho4 := prob_or_le (E q m) (hp m).1 (hp m).2 (Bad4 q m)
        (fun h => Bad5 q m h ∨ Bad6 q m h)
      have ho5 := prob_or_le (E q m) (hp m).1 (hp m).2 (Bad5 q m) (Bad6 q m)
      linarith
    linarith
  · filter_upwards with m
    exact prob_le_one (E q m) (hp m).1 (hp m).2 (Goal q m)

lemma ite_congr_any {α : Type*} {p q : Prop} {dp : Decidable p} {dq : Decidable q}
    {a b c d : α} (hpq : p ↔ q) (hac : a = c) (hbd : b = d) :
    @ite α p dp a b = @ite α q dq c d := by
  by_cases hp : p
  · have hq : q := hpq.mp hp
    simp [hp, hq, hac]
  · have hq : ¬ q := fun h => hp (hpq.mpr h)
    simp [hp, hq, hbd]

end Asymptotics

end PEqualNP.Outside.L_lib_3292_aux

theorem PEqualNP.Outside.L_lib_3292 : (
  letI : ∀ A : Prop, Decidable A := Classical.propDecidable
  ∀ q : Nat, 2 ≤ q → ∀ p : Nat → ℝ, (∀ m, 0 ≤ p m ∧ p m ≤ 1) →
    ∀ c : ℝ, Filter.Tendsto (fun m : Nat => (m : ℝ) * p m - Real.log (m : ℝ))
      Filter.atTop (nhds c) →
    Filter.Tendsto (fun m : Nat =>
      let V := Fin q × Fin m
      let U := (Finset.univ : Finset V)
      let Q := (Finset.univ : Finset (Fin q))
      let E := (U ×ˢ U).filter (fun e => e.1.1 < e.2.1)
      let proper := fun (h : Finset (V × V)) (f : V → Fin q) =>
        ∀ e ∈ h, f e.1 ≠ f e.2
      let prob := fun (P : Finset (V × V) → Prop) =>
        E.powerset.sum (fun h => if P h then (p m)^h.card * (1-p m)^(E.card-h.card) else 0)
      prob (fun h =>
        let available := fun (x : V) => Q.filter (fun j =>
          ∀ y ∈ U, y.1 = j → (x,y) ∉ h ∧ (y,x) ∉ h)
        (∀ x ∈ U, (available x).card ≤ 2) ∧
        (∀ i ∈ Q, ∃ x ∈ U, x.1 = i ∧ available x = {i}) ∧
        (∀ f : V → Fin q, proper h f ↔
          ∃ σ : Equiv.Perm (Fin q), ∀ x ∈ U, σ (f x) ∈ available x)))
      Filter.atTop (nhds 1)
  ) := by
  intro q hq p hp c hp_lim
  open PEqualNP.Outside.L_lib_3292_aux in
  refine Filter.Tendsto.congr (fun m => ?_) (tendsto_prob_Goal hq hp hp_lim)
  dsimp only
  unfold prob
  refine Finset.sum_congr ?_ ?_
  · congr 1
    ext e
    simp [E]
  · intro h _
    refine ite_congr_any ?_ ?_ rfl
    · unfold Goal proper
      refine and_congr ?_ (and_congr ?_ ?_)
      · refine forall₂_congr fun x _ => ?_
        have hx : ∀ s t : Finset (Fin q), s = t → (s.card ≤ 2 ↔ t.card ≤ 2) :=
          fun _ _ hst => hst ▸ Iff.rfl
        apply hx
        ext j
        simp [available]
      · refine forall₂_congr fun i _ =>
          exists_congr fun x => and_congr Iff.rfl (and_congr Iff.rfl ?_)
        have hx : ∀ s t : Finset (Fin q), s = t → (s = {i} ↔ t = {i}) :=
          fun _ _ hst => hst ▸ Iff.rfl
        apply hx
        ext j
        simp [available]
      · refine forall_congr' fun f =>
          iff_congr Iff.rfl (exists_congr fun σ => forall₂_congr fun x _ => ?_)
        have hx : ∀ s t : Finset (Fin q), s = t → (σ (f x) ∈ s ↔ σ (f x) ∈ t) :=
          fun _ _ hst => hst ▸ Iff.rfl
        apply hx
        ext j
        simp [available]
    · have hc : ∀ s t : Finset (V q m × V q m), s = t →
          p m ^ h.card * (1 - p m) ^ (s.card - h.card) =
          p m ^ h.card * (1 - p m) ^ (t.card - h.card) :=
        fun _ _ hst => hst ▸ rfl
      apply hc
      ext e
      simp [E]

