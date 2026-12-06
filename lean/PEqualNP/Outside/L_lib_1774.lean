import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma

namespace PEqualNP.Outside.L_lib_1774_aux

private lemma two_mul_lt {a b : Nat} (h : a < b) : 2 * a < 2 * b := by omega
private lemma two_mul_add_one_lt {a b : Nat} (h : a < b) : 2 * a + 1 < 2 * b := by omega
private lemma two_mul_div_two (a : Nat) : (2 * a) / 2 = a := by omega
private lemma two_mul_add_one_div_two (a : Nat) : (2 * a + 1) / 2 = a := by omega
private lemma mod_two_of_even {n k : Nat} (h : n = k + k) : n % 2 = 0 := by omega
private lemma mod_two_of_odd {n k : Nat} (h : n = 2 * k + 1) : n % 2 = 1 := by omega
private lemma sub_eq_of_add_min_eq {a b g : Nat} (h : a + min g b = b) : a = b - g := by omega
private lemma sub_le_of_add_inter {a b c g : Nat} (h1 : a + b = c) (h2 : b ≤ g) : c - g ≤ a := by omega
private lemma ne_zero_two_int : (2 : ℤ) ≠ 0 := by omega
private lemma ne_zero_neg_one_int : (-1 : ℤ) ≠ 0 := by omega

private lemma nat_prod_pos {α : Type*} (s : Finset α) (f : α → Nat)
    (hf : ∀ x ∈ s, 0 < f x) : 0 < s.prod f := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    exact Nat.mul_pos (hf a (Finset.mem_cons_self a s))
      (ih fun x hx => hf x (Finset.mem_cons_of_mem hx))

private lemma sdiff_union_of_disjoint {α : Type*} [DecidableEq α] {A X0 S : Finset α}
    (h : Disjoint X0 A) : A \ (X0 ∪ S) = A \ S := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union]
  constructor
  · intro ⟨hxA, hnot⟩
    exact ⟨hxA, fun hxS => hnot (Or.inr hxS)⟩
  · intro ⟨hxA, hxS⟩
    exact ⟨hxA, fun hx => hx.elim (fun hx0 => Finset.disjoint_left.mp h hx0 hxA) hxS⟩

private lemma union_insert_inter_of_notMem {α : Type*} [DecidableEq α] {X0 S P : Finset α} {x : α}
    (hxP : x ∉ P) : (X0 ∪ insert x S) ∩ P = (X0 ∪ S) ∩ P := by
  ext y
  simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert]
  constructor
  · intro ⟨hy, hyP⟩
    refine ⟨?_, hyP⟩
    rcases hy with hy0 | rfl | hyS
    · exact Or.inl hy0
    · exact absurd hyP hxP
    · exact Or.inr hyS
  · intro ⟨hy, hyP⟩
    exact ⟨hy.elim Or.inl (fun h => Or.inr (Or.inr h)), hyP⟩

private lemma union_erase_inter_of_notMem {α : Type*} [DecidableEq α] {X0 S P : Finset α} {x : α}
    (hxP : x ∉ P) : (X0 ∪ S.erase x) ∩ P = (X0 ∪ S) ∩ P := by
  ext y
  simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_erase]
  constructor
  · intro ⟨hy, hyP⟩
    exact ⟨hy.elim Or.inl (fun h => Or.inr h.2), hyP⟩
  · intro ⟨hy, hyP⟩
    refine ⟨?_, hyP⟩
    rcases hy with hy0 | hyS
    · exact Or.inl hy0
    · exact Or.inr ⟨fun h => hxP (h ▸ hyP), hyS⟩

private lemma card_sdiff_eq_card_sdiff_insert_add_one {α : Type*} [DecidableEq α]
    {A S : Finset α} {x : α} (hxA : x ∈ A) (hxS : x ∉ S) :
    (A \ S).card = (A \ insert x S).card + 1 := by
  have h1 : A \ S = insert x (A \ insert x S) := by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · intro ⟨hyA, hyS⟩
      by_cases hyx : y = x
      · exact Or.inl hyx
      · exact Or.inr ⟨hyA, fun h => h.elim hyx hyS⟩
    · rintro (rfl | ⟨hyA, hynot⟩)
      · exact ⟨hxA, hxS⟩
      · exact ⟨hyA, fun h => hynot (Or.inr h)⟩
  have hnot : x ∉ A \ insert x S := by simp
  rw [h1, Finset.card_insert_of_notMem hnot]

private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (K : Finset α) :
    (K.powerset.sum fun D => (-1 : ℤ) ^ D.card) = if K = ∅ then 1 else 0 := by
  induction K using Finset.induction_on with
  | empty => simp
  | @insert a s ha _ =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have h1 : (s.powerset.sum fun D => (-1 : ℤ) ^ (insert a D).card) =
            -(s.powerset.sum fun D => (-1 : ℤ) ^ D.card) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun D hD => ?_
          have haD : a ∉ D := fun h => ha (Finset.mem_powerset.mp hD h)
          rw [Finset.card_insert_of_notMem haD, pow_succ, mul_neg_one]
        rw [h1, add_neg_cancel]
        simp
      · intro D₁ hD₁ D₂ hD₂ hEq
        have ha₁ : a ∉ D₁ := fun h => ha (Finset.mem_powerset.mp hD₁ h)
        have ha₂ : a ∉ D₂ := fun h => ha (Finset.mem_powerset.mp hD₂ h)
        have h' := congrArg (fun t => t.erase a) hEq
        simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using h'
    · rw [Finset.disjoint_left]
      intro D hD1 hD2
      rcases Finset.mem_image.mp hD2 with ⟨D', _, rfl⟩
      exact ha (Finset.mem_powerset.mp hD1 (Finset.mem_insert_self a D'))

private lemma panel_card_ge {α : Type*} [DecidableEq α] :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ (J : Finset (Finset α)) (m l : Finset α → Nat)
      (A P : Finset α), A ⊆ P →
      (J.filter (fun X => A ⊆ X)).sum m ≠ (J.filter (fun X => A ⊆ X)).sum l →
      (∀ B : Finset α, B ⊂ A →
        (J.filter (fun X => B ⊆ X)).sum m = (J.filter (fun X => B ⊆ X)).sum l) →
      2 ^ A.card ≤ (P.powerset.filter (fun U =>
        (J.filter (fun X => X ∩ P = U)).sum m ≠ (J.filter (fun X => X ∩ P = U)).sum l)).card := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro J m l A P hAP hA hmin
  let Δ : Finset α → ℤ := fun X => (m X : ℤ) - (l X : ℤ)
  let f : Finset α → ℤ := fun U => (J.filter (fun X => X ∩ P = U)).sum Δ
  let g : Finset α → ℤ := fun B => (J.filter (fun X => B ⊆ X)).sum Δ
  let h : Finset α → ℤ := fun S => (P.powerset.filter (fun U => U ∩ A = S)).sum f
  have hg_def : ∀ B, g B = (((J.filter (fun X => B ⊆ X)).sum m : Nat) : ℤ) -
      (((J.filter (fun X => B ⊆ X)).sum l : Nat) : ℤ) := by
    intro B
    simp only [g, Δ, Finset.sum_sub_distrib, Nat.cast_sum]
  have hf_def : ∀ U, f U = (((J.filter (fun X => X ∩ P = U)).sum m : Nat) : ℤ) -
      (((J.filter (fun X => X ∩ P = U)).sum l : Nat) : ℤ) := by
    intro U
    simp only [f, Δ, Finset.sum_sub_distrib, Nat.cast_sum]
  have hgA : g A ≠ 0 := by
    rw [hg_def]
    intro h0
    exact hA (Nat.cast_injective (sub_eq_zero.mp h0))
  have hg_zero : ∀ B, B ⊂ A → g B = 0 := by
    intro B hB
    rw [hg_def, hmin B hB, sub_self]
  have hf_eq : ∀ B, B ⊆ P → (P.powerset.filter (fun U => B ⊆ U)).sum f = g B := by
    intro B hBP
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := J.filter (fun X => B ⊆ X))
      (t := P.powerset.filter (fun U => B ⊆ U))
      (g := fun X => X ∩ P)
      (f := Δ)
      (fun X hX => by
        rw [Finset.mem_filter] at hX ⊢
        exact ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
          Finset.subset_inter hX.2 hBP⟩)
    dsimp only [g]
    rw [← hfib]
    refine Finset.sum_congr rfl fun U hU => ?_
    rw [Finset.mem_filter] at hU
    dsimp only [f]
    congr 1
    ext X
    simp only [Finset.mem_filter]
    constructor
    · intro ⟨hXJ, hXU⟩
      exact ⟨⟨hXJ, hU.2.trans (hXU ▸ Finset.inter_subset_left)⟩, hXU⟩
    · intro ⟨⟨hXJ, _⟩, hXU⟩
      exact ⟨hXJ, hXU⟩
  have hh_eq : ∀ B, B ⊆ A → (A.powerset.filter (fun S => B ⊆ S)).sum h = g B := by
    intro B hBA
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := P.powerset.filter (fun U => B ⊆ U))
      (t := A.powerset.filter (fun S => B ⊆ S))
      (g := fun U => U ∩ A)
      (f := f)
      (fun U hU => by
        rw [Finset.mem_filter] at hU ⊢
        exact ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
          Finset.subset_inter hU.2 hBA⟩)
    rw [← hf_eq B (hBA.trans hAP), ← hfib]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.mem_filter] at hS
    dsimp only [h]
    congr 1
    ext U
    simp only [Finset.mem_filter]
    constructor
    · intro ⟨hUP, hUA⟩
      exact ⟨⟨hUP, hS.2.trans (hUA ▸ Finset.inter_subset_left)⟩, hUA⟩
    · intro ⟨⟨hUP, _⟩, hUA⟩
      exact ⟨hUP, hUA⟩
  have h_mobius : ∀ S, S ⊆ A →
      h S = (A.powerset.filter (fun B => S ⊆ B)).sum (fun B => (-1 : ℤ) ^ (B \ S).card * g B) := by
    intro S hSA
    have hstep1 :
        (A.powerset.filter (fun B => S ⊆ B)).sum (fun B => (-1 : ℤ) ^ (B \ S).card * g B) =
        A.powerset.sum (fun B => A.powerset.sum (fun W =>
          if S ⊆ B ∧ B ⊆ W then (-1 : ℤ) ^ (B \ S).card * h W else 0)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun B hB => ?_
      by_cases hSB : S ⊆ B
      · simp only [hSB, true_and, ↓reduceIte]
        rw [← hh_eq B (Finset.mem_powerset.mp hB), Finset.mul_sum, Finset.sum_filter]
      · simp [hSB]
    rw [hstep1, Finset.sum_comm]
    have hstep2 : ∀ W ∈ A.powerset,
        (A.powerset.sum fun B =>
          if S ⊆ B ∧ B ⊆ W then (-1 : ℤ) ^ (B \ S).card * h W else 0) =
        if W = S then h S else 0 := by
      intro W hW
      have hWA : W ⊆ A := Finset.mem_powerset.mp hW
      rw [← Finset.sum_filter, ← Finset.sum_mul]
      by_cases hSW : S ⊆ W
      · have hbij : (A.powerset.filter (fun B => S ⊆ B ∧ B ⊆ W)).sum
            (fun B => (-1 : ℤ) ^ (B \ S).card) =
            (W \ S).powerset.sum (fun D => (-1 : ℤ) ^ D.card) := by
          symm
          refine Finset.sum_bij (fun D _ => S ∪ D) ?_ ?_ ?_ ?_
          · intro D hD
            rw [Finset.mem_powerset] at hD
            rw [Finset.mem_filter, Finset.mem_powerset]
            have hDW : S ∪ D ⊆ W := Finset.union_subset hSW (hD.trans Finset.sdiff_subset)
            exact ⟨hDW.trans hWA, Finset.subset_union_left, hDW⟩
          · intro D₁ hD₁ D₂ hD₂ hEq
            rw [Finset.mem_powerset] at hD₁ hD₂
            have hd₁ : Disjoint S D₁ := Finset.disjoint_sdiff.mono_right hD₁
            have hd₂ : Disjoint S D₂ := Finset.disjoint_sdiff.mono_right hD₂
            have h' := congrArg (fun t => t \ S) hEq
            simpa [Finset.union_sdiff_cancel_left hd₁, Finset.union_sdiff_cancel_left hd₂] using h'
          · intro B hB
            rw [Finset.mem_filter] at hB
            refine ⟨B \ S, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hB.2.2 (Finset.Subset.refl _)), ?_⟩
            exact Finset.union_sdiff_of_subset hB.2.1
          · intro D hD
            rw [Finset.mem_powerset] at hD
            have hd : Disjoint S D := Finset.disjoint_sdiff.mono_right hD
            rw [Finset.union_sdiff_cancel_left hd]
        rw [hbij, sum_powerset_neg_one_pow]
        by_cases hWS : W = S
        · subst hWS
          simp
        · have hne : W \ S ≠ ∅ := by
            intro he
            exact hWS (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp he) hSW)
          simp [hWS, hne]
      · have hempty : A.powerset.filter (fun B => S ⊆ B ∧ B ⊆ W) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro B _ ⟨h1, h2⟩
          exact hSW (h1.trans h2)
        have hWS : W ≠ S := fun h => hSW (h ▸ Finset.Subset.refl _)
        simp [hempty, hWS]
    rw [Finset.sum_congr rfl hstep2]
    simp [Finset.mem_powerset.mpr hSA]
  have hh_ne : ∀ S ∈ A.powerset, h S ≠ 0 := by
    intro S hS
    have hSA : S ⊆ A := Finset.mem_powerset.mp hS
    rw [h_mobius S hSA]
    rw [Finset.sum_eq_single A]
    · exact mul_ne_zero (pow_ne_zero _ ne_zero_neg_one_int) hgA
    · intro B hB hBA
      rw [Finset.mem_filter, Finset.mem_powerset] at hB
      have hss : B ⊂ A := ssubset_iff_subset_ne.mpr ⟨hB.1, hBA⟩
      rw [hg_zero B hss, mul_zero]
    · intro hAn
      exfalso
      exact hAn (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hSA⟩)
  have hsub : A.powerset ⊆ (P.powerset.filter (fun U =>
      (J.filter (fun X => X ∩ P = U)).sum m ≠ (J.filter (fun X => X ∩ P = U)).sum l)).image
      (fun U => U ∩ A) := by
    intro S hS
    have hne := hh_ne S hS
    obtain ⟨U, hUmem, hfU⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [Finset.mem_filter] at hUmem
    rw [Finset.mem_image]
    refine ⟨U, ?_, hUmem.2⟩
    rw [Finset.mem_filter]
    refine ⟨hUmem.1, ?_⟩
    intro heq
    apply hfU
    change f U = 0
    rw [hf_def, heq, sub_self]
  calc 2 ^ A.card = A.powerset.card := (Finset.card_powerset A).symm
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le

private lemma exists_desc_list {α : Type*} [DecidableEq α] (s : Finset (Finset α)) :
    ∃ L : List (Finset α), L.Nodup ∧ (∀ X, X ∈ L ↔ X ∈ s) ∧
      L.Pairwise (fun A B => B.card ≤ A.card) := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s Finset.card hs
      have hcard : (s.erase m).card < k := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem hm
      obtain ⟨L', hnodup, hmem, hpair⟩ := ih (s.erase m).card hcard (s.erase m) rfl
      refine ⟨m :: L', ?_, ?_, ?_⟩
      · rw [List.nodup_cons]
        exact ⟨fun h => (Finset.notMem_erase m s) ((hmem m).mp h), hnodup⟩
      · intro X
        simp only [List.mem_cons, hmem, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨_, hXs⟩)
          · exact hm
          · exact hXs
        · intro hXs
          by_cases hXm : X = m
          · exact Or.inl hXm
          · exact Or.inr ⟨hXm, hXs⟩
      · rw [List.pairwise_cons]
        refine ⟨fun B hB => hmax B (Finset.mem_of_mem_erase ((hmem B).mp hB)), hpair⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨[], List.nodup_nil, by simp, List.Pairwise.nil⟩

private lemma exists_desc_enum {α : Type*} [DecidableEq α] (s : Finset (Finset α)) :
    ∃ Y : Fin s.card → Finset α, Function.Injective Y ∧
      (∀ c, Y c ∈ s) ∧ (∀ X ∈ s, ∃ c, Y c = X) ∧
      (∀ c₁ c₂ : Fin s.card, c₁ < c₂ → (Y c₂).card ≤ (Y c₁).card) := by
  obtain ⟨L, hnodup, hmem, hpair⟩ := exists_desc_list s
  have hlen : L.length = s.card := by
    have hto : L.toFinset = s := by
      ext X
      simp [hmem]
    rw [← hto, List.toFinset_card_of_nodup hnodup]
  refine ⟨fun c => L[c.val]'(by omega), ?_, ?_, ?_, ?_⟩
  · intro c₁ c₂ hEq
    have h1 : c₁.val < L.length := by omega
    have h2 : c₂.val < L.length := by omega
    have hval := (List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨c₁.val, h1⟩) (a₂ := ⟨c₂.val, h2⟩) hEq
    have hv : c₁.val = c₂.val := congrArg (fun x : Fin L.length => x.val) hval
    exact Fin.ext hv
  · intro c
    exact (hmem _).mp (List.getElem_mem (by omega))
  · intro X hX
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hmem X).mpr hX)
    exact ⟨⟨i, by omega⟩, rfl⟩
  · intro c₁ c₂ hlt
    exact List.pairwise_iff_getElem.mp hpair c₁.val c₂.val (by omega) (by omega) hlt

private lemma card_filter_val_lt (m t : Nat) (ht : t ≤ m) :
    (Finset.univ.filter (fun k : Fin m => k.val < t)).card = t := by
  have h := Finset.card_bij
    (s := Finset.univ.filter (fun k : Fin m => k.val < t))
    (t := Finset.range t)
    (i := fun k _ => k.val)
    (fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
    (fun _ _ _ _ hEq => Fin.ext hEq)
    (fun x hx => ⟨⟨x, by have := Finset.mem_range.mp hx; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩)
  rw [h, Finset.card_range]

private lemma fin_downward_closed_eq_lt {m : Nat} (D : Finset (Fin m))
    (hd : ∀ (k k' : Fin m), k.val + 1 = k'.val → k' ∈ D → k ∈ D) :
    ∀ k : Fin m, k ∈ D ↔ k.val < D.card := by
  have hmono : ∀ n (k₁ k₂ : Fin m), k₁.val + n = k₂.val → k₂ ∈ D → k₁ ∈ D := by
    intro n
    induction n with
    | zero =>
      intro k₁ k₂ hEq hk₂
      have : k₁ = k₂ := Fin.ext (by omega)
      rwa [this]
    | succ n ih =>
      intro k₁ k₂ hEq hk₂
      let km : Fin m := ⟨k₁.val + n, by omega⟩
      have hkm : km ∈ D := hd km k₂ (by omega) hk₂
      exact ih k₁ km rfl hkm
  intro k
  constructor
  · intro hk
    have hsub : Finset.univ.filter (fun j : Fin m => j.val < k.val + 1) ⊆ D := by
      intro j hj
      rw [Finset.mem_filter] at hj
      exact hmono (k.val - j.val) j k (by omega) hk
    have hc := Finset.card_le_card hsub
    rw [card_filter_val_lt m (k.val + 1) (by omega)] at hc
    omega
  · intro hlt
    by_contra hk
    have hsub : D ⊆ Finset.univ.filter (fun j : Fin m => j.val < k.val) := by
      intro j hj
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ j, ?_⟩
      by_contra hge
      exact hk (hmono (j.val - k.val) k j (by omega) hj)
    have hc := Finset.card_le_card hsub
    rw [card_filter_val_lt m k.val (by omega)] at hc
    omega

section BipHost

variable {p : Nat} (a : Fin p → Nat)
variable (r : Fin p → Fin p → Prop)
variable {K : Nat} (Y : Fin K → Finset (Fin p))

private abbrev idealProp (r : Fin p → Fin p → Prop) (X : Finset (Fin p)) : Prop :=
  ∀ i j : Fin p, r i j → j ∈ X → i ∈ X

private def Z (q : Fin (2 * K)) : Finset (Fin p) :=
  Y ⟨q.val / 2, by omega⟩

private abbrev nL (p K : Nat) : Nat := p + (2 * K - 1) + 2 * K

private abbrev nTot (p K : Nat) : Nat := nL p K + nL p K

private def vS (i : Fin p) : Fin (nTot p K) :=
  ⟨i.val, by dsimp [nTot, nL]; omega⟩

private def vX (k : Fin (2 * K - 1)) : Fin (nTot p K) :=
  ⟨p + k.val, by dsimp [nTot, nL]; omega⟩

private def vV (q : Fin (2 * K)) : Fin (nTot p K) :=
  ⟨p + (2 * K - 1) + q.val, by dsimp [nTot, nL]; omega⟩

private def vT (i : Fin p) : Fin (nTot p K) :=
  ⟨nL p K + i.val, by dsimp [nTot, nL]; omega⟩

private def vY (k : Fin (2 * K - 1)) : Fin (nTot p K) :=
  ⟨nL p K + (p + k.val), by dsimp [nTot, nL]; omega⟩

private def vU (q : Fin (2 * K)) : Fin (nTot p K) :=
  ⟨nL p K + (p + (2 * K - 1) + q.val), by dsimp [nTot, nL]; omega⟩

private def wHost (z : Fin (nTot p K)) : Nat :=
  if h1 : z.val < p then a ⟨z.val, h1⟩
  else if z.val < p + (2 * K - 1) then 1
  else if z.val < nL p K then 0
  else if h4 : z.val - nL p K < p then a ⟨z.val - nL p K, h4⟩
  else if z.val - nL p K < p + (2 * K - 1) then 1
  else 0

private lemma wHost_vS (i : Fin p) : wHost (K := K) a (vS i) = a i := by
  simp [wHost, vS]

private lemma wHost_vX (k : Fin (2 * K - 1)) : wHost (K := K) a (vX k) = 1 := by
  dsimp [wHost, vX]
  split_ifs <;> omega

private lemma wHost_vV (q : Fin (2 * K)) : wHost (K := K) a (vV q) = 0 := by
  dsimp [wHost, vV, nL]
  have h1 : ¬ (p + (2 * K - 1) + q.val < p) := by omega
  have h2 : ¬ (p + (2 * K - 1) + q.val < p + (2 * K - 1)) := by omega
  have h3 : p + (2 * K - 1) + q.val < p + (2 * K - 1) + 2 * K := by omega
  simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte]

private lemma wHost_vT (i : Fin p) : wHost (K := K) a (vT i) = a i := by
  dsimp [wHost, vT, nL]
  have h1 : ¬ (p + (2 * K - 1) + 2 * K + i.val < p) := by omega
  have h2 : ¬ (p + (2 * K - 1) + 2 * K + i.val < p + (2 * K - 1)) := by omega
  have h3 : ¬ (p + (2 * K - 1) + 2 * K + i.val < p + (2 * K - 1) + 2 * K) := by omega
  have h4 : p + (2 * K - 1) + 2 * K + i.val - (p + (2 * K - 1) + 2 * K) < p := by omega
  simp only [h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte]
  congr 1
  ext
  dsimp
  omega

private lemma wHost_vY (k : Fin (2 * K - 1)) : wHost (K := K) a (vY k) = 1 := by
  dsimp [wHost, vY, nL]
  have h1 : ¬ (p + (2 * K - 1) + 2 * K + (p + k.val) < p) := by omega
  have h2 : ¬ (p + (2 * K - 1) + 2 * K + (p + k.val) < p + (2 * K - 1)) := by omega
  have h3 : ¬ (p + (2 * K - 1) + 2 * K + (p + k.val) < p + (2 * K - 1) + 2 * K) := by omega
  have h4 : ¬ (p + (2 * K - 1) + 2 * K + (p + k.val) - (p + (2 * K - 1) + 2 * K) < p) := by omega
  have h5 : p + (2 * K - 1) + 2 * K + (p + k.val) - (p + (2 * K - 1) + 2 * K) < p + (2 * K - 1) := by omega
  simp only [h1, h2, h3, h4, h5, ↓reduceDIte, ↓reduceIte]

private lemma wHost_vU (q : Fin (2 * K)) : wHost (K := K) a (vU q) = 0 := by
  dsimp [wHost, vU, nL]
  have h1 : ¬ (p + (2 * K - 1) + 2 * K + (p + (2 * K - 1) + q.val) < p) := by omega
  have h2 : ¬ (p + (2 * K - 1) + 2 * K + (p + (2 * K - 1) + q.val) < p + (2 * K - 1)) := by omega
  have h3 : ¬ (p + (2 * K - 1) + 2 * K + (p + (2 * K - 1) + q.val) < p + (2 * K - 1) + 2 * K) := by omega
  have h4 : ¬ (p + (2 * K - 1) + 2 * K + (p + (2 * K - 1) + q.val) - (p + (2 * K - 1) + 2 * K) < p) := by omega
  have h5 : ¬ (p + (2 * K - 1) + 2 * K + (p + (2 * K - 1) + q.val) - (p + (2 * K - 1) + 2 * K) < p + (2 * K - 1)) := by omega
  simp only [h1, h2, h3, h4, h5, ↓reduceDIte, ↓reduceIte]

private def SHost (p K : Nat) : Finset (Fin (nTot p K)) :=
  Finset.univ.filter (fun z => z.val < nL p K)

private def edgeProp (σ : Fin (2 * K) → Bool) (e : Fin (nTot p K) × Fin (nTot p K)) : Prop :=
  (∃ i : Fin p, e = (vS i, vT i)) ∨
  (∃ i j : Fin p, r i j ∧ e = (vS j, vT i)) ∨
  (∃ k : Fin (2 * K - 1), e = (vX k, vY k)) ∨
  (∃ k k' : Fin (2 * K - 1), k.val + 1 = k'.val ∧ e = (vX k', vY k)) ∨
  (∃ (q : Fin (2 * K)) (i : Fin p), i ∈ Z Y q ∧ e = (vV q, vT i)) ∨
  (∃ (q : Fin (2 * K)) (k : Fin (2 * K - 1)), k.val + 1 = q.val ∧ e = (vV q, vY k)) ∨
  (∃ (q : Fin (2 * K)) (i : Fin p), i ∉ Z Y q ∧ e = (vS i, vU q)) ∨
  (∃ (q : Fin (2 * K)) (k : Fin (2 * K - 1)), k.val = q.val ∧ e = (vX k, vU q)) ∨
  (∃ q : Fin (2 * K), σ q = true ∧ e = (vV q, vU q))

private def validPair (σ : Fin (2 * K) → Bool) (X : Finset (Fin p))
    (b q : Fin (2 * K)) (pr : Bool × Bool) : Prop :=
  (pr.1 = false → q ≤ b ∧ Z Y q ⊆ X) ∧
  (pr.2 = false → b ≤ q ∧ X ⊆ Z Y q) ∧
  (σ q = true → pr.1 = true ∨ pr.2 = true)

private noncomputable def cntPair (σ : Fin (2 * K) → Bool) (X : Finset (Fin p))
    (b q : Fin (2 * K)) : Nat :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ.filter (validPair Y σ X b q)).card

private noncomputable def mOf (σ : Fin (2 * K) → Bool) (X : Finset (Fin p)) : Nat :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if idealProp r X then
    Finset.univ.sum (fun b : Fin (2 * K) => Finset.univ.prod (fun q : Fin (2 * K) => cntPair Y σ X b q))
  else 0

private lemma mOf_of_ideal {σ : Fin (2 * K) → Bool} {X : Finset (Fin p)} (hX : idealProp r X) :
    mOf r Y σ X = Finset.univ.sum (fun b : Fin (2 * K) =>
      Finset.univ.prod (fun q : Fin (2 * K) => cntPair Y σ X b q)) := by
  unfold mOf
  split_ifs
  rfl

private lemma cntPair_eq (σ : Fin (2 * K) → Bool) (X : Finset (Fin p))
    (b q : Fin (2 * K)) :
    cntPair Y σ X b q =
    if (q ≤ b ∧ Z Y q ⊆ X) then
      if (b ≤ q ∧ X ⊆ Z Y q) then (if σ q then 3 else 4) else 2
    else
      if (b ≤ q ∧ X ⊆ Z Y q) then 2 else 1 := by
  classical
  unfold cntPair validPair
  have huniv : (Finset.univ : Finset (Bool × Bool)) =
      {(true, true), (true, false), (false, true), (false, false)} := by decide
  rw [Finset.filter_congr_decidable, huniv]
  by_cases hA : q ≤ b ∧ Z Y q ⊆ X <;>
    by_cases hB : b ≤ q ∧ X ⊆ Z Y q <;>
    cases σ q <;>
    simp [hA, hB, Finset.filter_insert, Finset.filter_singleton]

private lemma cntPair_pos (σ : Fin (2 * K) → Bool) (X : Finset (Fin p))
    (b q : Fin (2 * K)) : 0 < cntPair Y σ X b q := by
  rw [cntPair_eq]
  split_ifs <;> omega

private lemma sum_wHost_eq (C : Finset (Fin (nTot p K))) :
    C.sum (wHost (K := K) a) =
    (Finset.univ.sum fun i : Fin p =>
      (if vS i ∈ C then a i else 0) + (if vT i ∈ C then a i else 0)) +
    (Finset.univ.sum fun k : Fin (2 * K - 1) =>
      (if vX k ∈ C then 1 else 0) + (if vY k ∈ C then 1 else 0)) := by
  have h1 : C.sum (wHost (K := K) a) =
      Finset.univ.sum (fun z : Fin (nTot p K) => if z ∈ C then wHost (K := K) a z else 0) := by
    rw [← Finset.sum_filter]
    congr 1
    ext z
    simp
  rw [h1]
  dsimp only [nTot]
  rw [Fin.sum_univ_add]
  have hL : (Finset.univ.sum fun z : Fin (nL p K) =>
      if Fin.castAdd (nL p K) z ∈ C then wHost (K := K) a (Fin.castAdd (nL p K) z) else 0) =
      (Finset.univ.sum fun i : Fin p => if vS i ∈ C then a i else 0) +
      (Finset.univ.sum fun k : Fin (2 * K - 1) => if vX k ∈ C then 1 else 0) := by
    dsimp only [nL]
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    have hV0 : (Finset.univ.sum fun q : Fin (2 * K) =>
        if Fin.castAdd (nL p K) (Fin.natAdd (p + (2 * K - 1)) q) ∈ C then
          wHost (K := K) a (Fin.castAdd (nL p K) (Fin.natAdd (p + (2 * K - 1)) q))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun q _ => ?_
      have heq : Fin.castAdd (nL p K) (Fin.natAdd (p + (2 * K - 1)) q) = vV q := by
        ext; simp [vV]
      rw [heq, wHost_vV]; simp
    rw [hV0, add_zero]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have heq : Fin.castAdd (nL p K) (Fin.castAdd (2 * K) (Fin.castAdd (2 * K - 1) i)) = vS i := by
        ext; simp [vS]
      rw [heq, wHost_vS]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have heq : Fin.castAdd (nL p K) (Fin.castAdd (2 * K) (Fin.natAdd p k)) = vX k := by
        ext; simp [vX]
      rw [heq, wHost_vX]
  have hR : (Finset.univ.sum fun z : Fin (nL p K) =>
      if Fin.natAdd (nL p K) z ∈ C then wHost (K := K) a (Fin.natAdd (nL p K) z) else 0) =
      (Finset.univ.sum fun i : Fin p => if vT i ∈ C then a i else 0) +
      (Finset.univ.sum fun k : Fin (2 * K - 1) => if vY k ∈ C then 1 else 0) := by
    dsimp only [nL]
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    have hU0 : (Finset.univ.sum fun q : Fin (2 * K) =>
        if Fin.natAdd (nL p K) (Fin.natAdd (p + (2 * K - 1)) q) ∈ C then
          wHost (K := K) a (Fin.natAdd (nL p K) (Fin.natAdd (p + (2 * K - 1)) q))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun q _ => ?_
      have heq : Fin.natAdd (nL p K) (Fin.natAdd (p + (2 * K - 1)) q) = vU q := by
        ext; simp [vU, nL]; omega
      rw [heq, wHost_vU]; simp
    rw [hU0, add_zero]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have heq : Fin.natAdd (nL p K) (Fin.castAdd (2 * K) (Fin.castAdd (2 * K - 1) i)) = vT i := by
        ext; simp [vT, nL]; omega
      rw [heq, wHost_vT]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have heq : Fin.natAdd (nL p K) (Fin.castAdd (2 * K) (Fin.natAdd p k)) = vY k := by
        ext; simp [vY, nL]; omega
      rw [heq, wHost_vY]
  rw [hL, hR, Finset.sum_add_distrib, Finset.sum_add_distrib]
  omega

private def mkCover (X : Finset (Fin p)) (b : Fin (2 * K))
    (f : Fin (2 * K) → Bool × Bool) : Finset (Fin (nTot p K)) :=
  Finset.univ.filter (fun z : Fin (nTot p K) =>
    if h1 : z.val < p then ⟨z.val, h1⟩ ∉ X
    else if h2 : z.val < p + (2 * K - 1) then b.val ≤ z.val - p
    else if h3 : z.val < nL p K then (f ⟨z.val - (p + (2 * K - 1)), by dsimp [nL] at h3; omega⟩).1 = true
    else if h4 : z.val - nL p K < p then ⟨z.val - nL p K, h4⟩ ∈ X
    else if h5 : z.val - nL p K < p + (2 * K - 1) then z.val - nL p K - p < b.val
    else (f ⟨z.val - nL p K - (p + (2 * K - 1)), by dsimp [nTot, nL] at *; omega⟩).2 = true)

private lemma mem_mkCover_vS (X : Finset (Fin p)) (b : Fin (2 * K))
    (f : Fin (2 * K) → Bool × Bool) (i : Fin p) :
    vS i ∈ mkCover X b f ↔ i ∉ X := by
  simp [mkCover, vS]

private lemma mem_mkCover_vX (X : Finset (Fin p)) (b : Fin (2 * K))
    (f : Fin (2 * K) → Bool × Bool) (k : Fin (2 * K - 1)) :
    vX k ∈ mkCover X b f ↔ b.val ≤ k.val := by
  dsimp [mkCover, vX]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h1 : ¬ (p + k.val < p) := by omega
  have h2 : p + k.val < p + (2 * K - 1) := by omega
  simp only [h1, h2, ↓reduceDIte]
  omega

private lemma mem_mkCover_vV (X : Finset (Fin p)) (b : Fin (2 * K))
    (f : Fin (2 * K) → Bool × Bool) (q : Fin (2 * K)) :
    vV q ∈ mkCover X b f ↔ (f q).1 = true := by
  dsimp [mkCover, vV, nL]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h1 : ¬ (p + (2 * K - 1) + q.val < p) := by omega
  have h2 : ¬ (p + (2 * K - 1) + q.val < p + (2 * K - 1)) := by omega
  have h3 : p + (2 * K - 1) + q.val < p + (2 * K - 1) + 2 * K := by omega
  simp only [h1, h2, h3, ↓reduceDIte]
  have hq : (⟨p + (2 * K - 1) + q.val - (p + (2 * K - 1)), by omega⟩ : Fin (2 * K)) = q := by
    ext; dsimp; omega
  rw [hq]

private lemma mem_mkCover_vT (X : Finset (Fin p)) (b : Fin (2 * K))
    (f : Fin (2 * K) → Bool × Bool) (i : Fin p) :
    vT i ∈ mkCover X b f ↔ i ∈ X := by
  dsimp [mkCover, vT, nL]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h1 : ¬ (p + (2 * K - 1) + 2 * K + i.val < p) := by omega
  have h2 : ¬ (p + (2 * K - 1) + 2 * K + i.val < p + (2 * K - 1)) := by omega
  have h3 : ¬ (p + (2 * K - 1) + 2 * K + i.val < p + (2 * K - 1) + 2 * K) := by omega
  have h4 : p + (2 * K - 1) + 2 * K + i.val - (p + (2 * K - 1) + 2 * K) < p := by omega
  simp only [h1, h2, h3, h4, ↓reduceDIte]
  have hi : (⟨p + (2 * K - 1) + 2 * K + i.val - (p + (2 * K - 1) + 2 * K), h4⟩ : Fin p) = i := by
    ext; dsimp; omega
  rw [hi]

private lemma mem_mkCover_vY (X : Finset (Fin p)) (b : Fin (2 * K))
    (f : Fin (2 * K) → Bool × Bool) (k : Fin (2 * K - 1)) :
    vY k ∈ mkCover X b f ↔ k.val < b.val := by
  dsimp [mkCover, vY, nL]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h1 : ¬ (p + (2 * K - 1) + 2 * K + (p + k.val) < p) := by omega
  have h2 : ¬ (p + (2 * K - 1) + 2 * K + (p + k.val) < p + (2 * K - 1)) := by omega
  have h3 : ¬ (p + (2 * K - 1) + 2 * K + (p + k.val) < p + (2 * K - 1) + 2 * K) := by omega
  have h4 : ¬ (p + (2 * K - 1) + 2 * K + (p + k.val) - (p + (2 * K - 1) + 2 * K) < p) := by omega
  have h5 : p + (2 * K - 1) + 2 * K + (p + k.val) - (p + (2 * K - 1) + 2 * K) < p + (2 * K - 1) := by omega
  simp only [h1, h2, h3, h4, h5, ↓reduceDIte]
  omega

private lemma mem_mkCover_vU (X : Finset (Fin p)) (b : Fin (2 * K))
    (f : Fin (2 * K) → Bool × Bool) (q : Fin (2 * K)) :
    vU q ∈ mkCover X b f ↔ (f q).2 = true := by
  dsimp [mkCover, vU, nL]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h1 : ¬ (p + (2 * K - 1) + 2 * K + (p + (2 * K - 1) + q.val) < p) := by omega
  have h2 : ¬ (p + (2 * K - 1) + 2 * K + (p + (2 * K - 1) + q.val) < p + (2 * K - 1)) := by omega
  have h3 : ¬ (p + (2 * K - 1) + 2 * K + (p + (2 * K - 1) + q.val) < p + (2 * K - 1) + 2 * K) := by omega
  have h4 : ¬ (p + (2 * K - 1) + 2 * K + (p + (2 * K - 1) + q.val) - (p + (2 * K - 1) + 2 * K) < p) := by omega
  have h5 : ¬ (p + (2 * K - 1) + 2 * K + (p + (2 * K - 1) + q.val) - (p + (2 * K - 1) + 2 * K) < p + (2 * K - 1)) := by omega
  simp only [h1, h2, h3, h4, h5, ↓reduceDIte]
  have hq : (⟨p + (2 * K - 1) + 2 * K + (p + (2 * K - 1) + q.val) - (p + (2 * K - 1) + 2 * K) -
      (p + (2 * K - 1)), by omega⟩ : Fin (2 * K)) = q := by
    ext; dsimp; omega
  rw [hq]

private lemma host_mOf (ha : ∀ i, 0 < a i) (hK : 0 < K) (σ : Fin (2 * K) → Bool) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (∀ X, 0 < mOf r Y σ X ↔ X ∈ Finset.univ.filter (idealProp r)) ∧
    ∃ (n : Nat) (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
      (w : Fin n → Nat) (S : Finset (Fin n)),
      Function.Injective s ∧ (∀ i, w (s i) = a i ∧ s i ∈ S) ∧
      (∀ e ∈ G, e.1 < e.2 ∧ (e.1 ∈ S ↔ e.2 ∉ S)) ∧
      ∀ X : Finset (Fin p),
        let hit := fun (C : Finset (Fin n)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
        (Finset.univ.filter (fun C : Finset (Fin n) =>
          hit C ∧ Finset.univ.filter (fun i => s i ∉ C) = X ∧
          ∀ Y', hit Y' → C.sum w ≤ Y'.sum w)).card = mOf r Y σ X := by
  classical
  constructor
  · intro X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold mOf
    by_cases hX : idealProp r X
    · split_ifs
      refine iff_of_true ?_ hX
      have hpos : ∀ b : Fin (2 * K), 0 < Finset.univ.prod (fun q : Fin (2 * K) => cntPair Y σ X b q) := by
        intro b
        exact nat_prod_pos Finset.univ _ fun q _ => cntPair_pos Y σ X b q
      exact Finset.sum_pos (fun b _ => hpos b) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    · split_ifs
      simp [hX]
  · let G : Finset (Fin (nTot p K) × Fin (nTot p K)) := Finset.univ.filter (edgeProp r Y σ)
    refine ⟨nTot p K, G, vS, wHost a, SHost p K, ?_, ?_, ?_, ?_⟩
    · intro i₁ i₂ hEq
      have hv : i₁.val = i₂.val := congrArg (fun x : Fin (nTot p K) => x.val) hEq
      exact Fin.ext hv
    · intro i
      refine ⟨wHost_vS a i, ?_⟩
      simp only [SHost, vS, nL, Finset.mem_filter, Finset.mem_univ, true_and]
      have := i.isLt
      omega
    · intro e he
      rw [Finset.mem_filter] at he
      have hside : e.1.val < nL p K ∧ nL p K ≤ e.2.val := by
        rcases he.2 with
          ⟨i, rfl⟩ | ⟨i, j, _, rfl⟩ | ⟨k, rfl⟩ | ⟨k, k', _, rfl⟩ |
          ⟨q, i, _, rfl⟩ | ⟨q, k, _, rfl⟩ | ⟨q, i, _, rfl⟩ | ⟨q, k, _, rfl⟩ |
          ⟨q, _, rfl⟩ <;>
          dsimp [vS, vX, vV, vT, vY, vU, nL] <;> omega
      refine ⟨?_, ?_⟩
      · exact Fin.lt_def.mpr (by omega)
      · simp only [SHost, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    · intro X
      dsimp only
      have hgoal_eq :
          (@Finset.filter (Finset (Fin (nTot p K)))
            (fun C => (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
              @Finset.filter (Fin p) (fun i => vS i ∉ C) (fun i => Classical.propDecidable _) Finset.univ = X ∧
              ∀ Y' : Finset (Fin (nTot p K)), (∀ e ∈ G, e.1 ∈ Y' ∨ e.2 ∈ Y') → C.sum (wHost a) ≤ Y'.sum (wHost a))
            (fun C => Classical.propDecidable _) Finset.univ).card =
          (Finset.univ.filter (fun C : Finset (Fin (nTot p K)) =>
            (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧ Finset.univ.filter (fun i => vS i ∉ C) = X ∧
            ∀ Y' : Finset (Fin (nTot p K)), (∀ e ∈ G, e.1 ∈ Y' ∨ e.2 ∈ Y') → C.sum (wHost a) ≤ Y'.sum (wHost a))).card := by
        congr 1
        ext C
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hsubf : @Finset.filter (Fin p) (fun i => vS i ∉ C) (fun i => Classical.propDecidable _) Finset.univ =
            Finset.univ.filter (fun i => vS i ∉ C) := Finset.filter_congr_decidable _ _ _
        rw [hsubf]
      rw [hgoal_eq]
      let hit : Finset (Fin (nTot p K)) → Prop := fun C => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
      let W0 : Nat := (Finset.univ.sum a) + (2 * K - 1)
      have hhit_ge : ∀ C, hit C → W0 ≤ C.sum (wHost (K := K) a) := by
        intro C hC
        rw [sum_wHost_eq a C]
        have h1 : Finset.univ.sum a ≤ Finset.univ.sum (fun i : Fin p =>
            (if vS i ∈ C then a i else 0) + (if vT i ∈ C then a i else 0)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hedge : (vS i, vT i) ∈ G :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨i, rfl⟩⟩
          rcases hC _ hedge with hS | hT
          · simp [hS]
          · simp [hT]
        have h2 : 2 * K - 1 ≤ Finset.univ.sum (fun k : Fin (2 * K - 1) =>
            (if vX k ∈ C then 1 else 0) + (if vY k ∈ C then 1 else 0)) := by
          calc 2 * K - 1 = Finset.univ.sum (fun _ : Fin (2 * K - 1) => (1 : Nat)) := by simp
            _ ≤ _ := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hedge : (vX k, vY k) ∈ G :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inl ⟨k, rfl⟩))⟩
              rcases hC _ hedge with hX | hY
              · simp [hX]
              · simp [hY]
        exact Nat.add_le_add h1 h2
      have hC0_hit : hit (mkCover ∅ ⟨0, by omega⟩ (fun _ => (true, true))) := by
        intro e he
        rw [Finset.mem_filter] at he
        rcases he.2 with
          ⟨i, rfl⟩ | ⟨i, j, _, rfl⟩ | ⟨k, rfl⟩ | ⟨k, k', _, rfl⟩ |
          ⟨q, i, _, rfl⟩ | ⟨q, k, _, rfl⟩ | ⟨q, i, _, rfl⟩ | ⟨q, k, _, rfl⟩ |
          ⟨q, _, rfl⟩
        · exact Or.inl ((mem_mkCover_vS _ _ _ _).mpr (Finset.notMem_empty _))
        · exact Or.inl ((mem_mkCover_vS _ _ _ _).mpr (Finset.notMem_empty _))
        · exact Or.inl ((mem_mkCover_vX _ _ _ _).mpr (Nat.zero_le _))
        · exact Or.inl ((mem_mkCover_vX _ _ _ _).mpr (Nat.zero_le _))
        · exact Or.inl ((mem_mkCover_vV _ _ _ _).mpr rfl)
        · exact Or.inl ((mem_mkCover_vV _ _ _ _).mpr rfl)
        · exact Or.inr ((mem_mkCover_vU _ _ _ _).mpr rfl)
        · exact Or.inr ((mem_mkCover_vU _ _ _ _).mpr rfl)
        · exact Or.inl ((mem_mkCover_vV _ _ _ _).mpr rfl)
      have hC0_w : (mkCover ∅ ⟨0, by omega⟩ (fun _ => (true, true))).sum (wHost (K := K) a) = W0 := by
        rw [sum_wHost_eq a]
        have h1 : (Finset.univ.sum fun i : Fin p =>
            (if vS i ∈ mkCover (K := K) ∅ ⟨0, by omega⟩ (fun _ => (true, true)) then a i else 0) +
            (if vT i ∈ mkCover (K := K) ∅ ⟨0, by omega⟩ (fun _ => (true, true)) then a i else 0)) =
            Finset.univ.sum a := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [mem_mkCover_vS, mem_mkCover_vT]
        have h2 : (Finset.univ.sum fun k : Fin (2 * K - 1) =>
            (if vX (p := p) k ∈ mkCover (p := p) (K := K) ∅ ⟨0, by omega⟩ (fun _ => (true, true)) then 1 else 0) +
            (if vY (p := p) k ∈ mkCover (p := p) (K := K) ∅ ⟨0, by omega⟩ (fun _ => (true, true)) then 1 else 0)) =
            2 * K - 1 := by
          trans (Finset.univ.sum fun _ : Fin (2 * K - 1) => (1 : Nat))
          · refine Finset.sum_congr rfl fun k _ => ?_
            simp [mem_mkCover_vX, mem_mkCover_vY]
          · simp
        rw [h1, h2]
      have hmin_iff : ∀ C, hit C →
          ((∀ Y', hit Y' → C.sum (wHost (K := K) a) ≤ Y'.sum (wHost (K := K) a)) ↔
            C.sum (wHost (K := K) a) = W0) := by
        intro C hC
        constructor
        · intro hmin
          exact Nat.le_antisymm (hC0_w ▸ hmin _ hC0_hit) (hhit_ge C hC)
        · intro hw Y' hY'
          rw [hw]
          exact hhit_ge Y' hY'
      have hW0_iff : ∀ C, hit C →
          (C.sum (wHost (K := K) a) = W0 ↔
            (∀ i : Fin p, vS i ∈ C ↔ vT i ∉ C) ∧
            (∀ k : Fin (2 * K - 1), vX k ∈ C ↔ vY k ∉ C)) := by
        intro C hC
        rw [sum_wHost_eq a C]
        have h1 : ∀ i : Fin p, a i ≤
            (if vS i ∈ C then a i else 0) + (if vT i ∈ C then a i else 0) := by
          intro i
          have hedge : (vS i, vT i) ∈ G :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨i, rfl⟩⟩
          rcases hC _ hedge with hS | hT
          · simp [hS]
          · simp [hT]
        have h2 : ∀ k : Fin (2 * K - 1), (1 : Nat) ≤
            (if vX k ∈ C then 1 else 0) + (if vY k ∈ C then 1 else 0) := by
          intro k
          have hedge : (vX k, vY k) ∈ G :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inl ⟨k, rfl⟩))⟩
          rcases hC _ hedge with hX | hY
          · simp [hX]
          · simp [hY]
        have hs1 : Finset.univ.sum a ≤ Finset.univ.sum (fun i : Fin p =>
            (if vS i ∈ C then a i else 0) + (if vT i ∈ C then a i else 0)) :=
          Finset.sum_le_sum fun i _ => h1 i
        have hs2 : 2 * K - 1 ≤ Finset.univ.sum (fun k : Fin (2 * K - 1) =>
            (if vX k ∈ C then 1 else 0) + (if vY k ∈ C then 1 else 0)) := by
          calc 2 * K - 1 = Finset.univ.sum (fun _ : Fin (2 * K - 1) => (1 : Nat)) := by simp
            _ ≤ _ := Finset.sum_le_sum fun k _ => h2 k
        constructor
        · intro heq
          have heq1 : Finset.univ.sum a = Finset.univ.sum (fun i : Fin p =>
              (if vS i ∈ C then a i else 0) + (if vT i ∈ C then a i else 0)) := by
            dsimp only [W0] at heq; omega
          have heq2 : Finset.univ.sum (fun _ : Fin (2 * K - 1) => (1 : Nat)) =
              Finset.univ.sum (fun k : Fin (2 * K - 1) =>
                (if vX k ∈ C then 1 else 0) + (if vY k ∈ C then 1 else 0)) := by
            dsimp only [W0] at heq; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one]; omega
          have hi_eq := (Finset.sum_eq_sum_iff_of_le (fun i _ => h1 i)).mp heq1
          have hk_eq := (Finset.sum_eq_sum_iff_of_le (fun k _ => h2 k)).mp heq2
          constructor
          · intro i
            have hi := hi_eq i (Finset.mem_univ i)
            have hai := ha i
            by_cases hS : vS i ∈ C <;> by_cases hT : vT i ∈ C <;> simp [hS, hT] at hi ⊢ <;> omega
          · intro k
            have hk := hk_eq k (Finset.mem_univ k)
            by_cases hX : vX k ∈ C <;> by_cases hY : vY k ∈ C <;> simp [hX, hY] at hk ⊢
        · intro ⟨hST, hXY⟩
          have heq1 : (Finset.univ.sum fun i : Fin p =>
              (if vS i ∈ C then a i else 0) + (if vT i ∈ C then a i else 0)) = Finset.univ.sum a := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hT : vT i ∈ C
            · have hS : vS i ∉ C := fun h => (hST i).mp h hT
              simp [hS, hT]
            · have hS : vS i ∈ C := (hST i).mpr hT
              simp [hS, hT]
          have heq2 : (Finset.univ.sum fun k : Fin (2 * K - 1) =>
              (if vX k ∈ C then 1 else 0) + (if vY k ∈ C then 1 else 0)) = 2 * K - 1 := by
            trans (Finset.univ.sum fun _ : Fin (2 * K - 1) => (1 : Nat))
            · refine Finset.sum_congr rfl fun k _ => ?_
              by_cases hY : vY k ∈ C
              · have hX : vX k ∉ C := fun h => (hXY k).mp h hY
                simp [hX, hY]
              · have hX : vX k ∈ C := (hXY k).mpr hY
                simp [hX, hY]
            · simp
          rw [heq1, heq2]
      by_cases hX : idealProp r X
      ·
        rw [mOf_of_ideal r Y hX]
        let Cfg := Σ b : Fin (2 * K), { f : Fin (2 * K) → Bool × Bool // ∀ q, validPair Y σ X b q (f q) }
        have hcard_cfg : Fintype.card Cfg =
            Finset.univ.sum (fun b : Fin (2 * K) =>
              Finset.univ.prod (fun q : Fin (2 * K) => cntPair Y σ X b q)) := by
          rw [Fintype.card_sigma]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun q pr => validPair Y σ X b q pr))]
          rw [Fintype.card_pi]
          refine Finset.prod_congr rfl fun q _ => ?_
          rw [Fintype.card_subtype]
          rfl
        rw [← hcard_cfg, ← Finset.card_univ]
        symm
        refine Finset.card_bij
          (fun (cfg : Cfg) _ => mkCover X cfg.1 cfg.2.1) ?_ ?_ ?_
        · intro ⟨b, ⟨f, hf⟩⟩ _
          dsimp only
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
          ·
            intro e he
            rw [Finset.mem_filter] at he
            rcases he.2 with
              ⟨i, rfl⟩ | ⟨i, j, hrij, rfl⟩ | ⟨k, rfl⟩ | ⟨k, k', hkk', rfl⟩ |
              ⟨q, i, hiZ, rfl⟩ | ⟨q, k, hkq, rfl⟩ | ⟨q, i, hiZ, rfl⟩ | ⟨q, k, hkq, rfl⟩ |
              ⟨q, hsq, rfl⟩
            · by_cases hi : i ∈ X
              · exact Or.inr ((mem_mkCover_vT _ _ _ _).mpr hi)
              · exact Or.inl ((mem_mkCover_vS _ _ _ _).mpr hi)
            · by_cases hj : j ∈ X
              · exact Or.inr ((mem_mkCover_vT _ _ _ _).mpr (hX i j hrij hj))
              · exact Or.inl ((mem_mkCover_vS _ _ _ _).mpr hj)
            · by_cases hk : k.val < b.val
              · exact Or.inr ((mem_mkCover_vY _ _ _ _).mpr hk)
              · exact Or.inl ((mem_mkCover_vX _ _ _ _).mpr (by omega))
            · by_cases hk : k.val < b.val
              · exact Or.inr ((mem_mkCover_vY _ _ _ _).mpr hk)
              · exact Or.inl ((mem_mkCover_vX _ _ _ _).mpr (by omega))
            · cases hfq : (f q).1
              · exact Or.inr ((mem_mkCover_vT _ _ _ _).mpr (((hf q).1 hfq).2 hiZ))
              · exact Or.inl ((mem_mkCover_vV _ _ _ _).mpr hfq)
            · cases hfq : (f q).1
              · exact Or.inr ((mem_mkCover_vY _ _ _ _).mpr (by have := Fin.le_def.mp ((hf q).1 hfq).1; omega))
              · exact Or.inl ((mem_mkCover_vV _ _ _ _).mpr hfq)
            · cases hfq : (f q).2
              · exact Or.inl ((mem_mkCover_vS _ _ _ _).mpr (fun hiX => hiZ (((hf q).2.1 hfq).2 hiX)))
              · exact Or.inr ((mem_mkCover_vU _ _ _ _).mpr hfq)
            · cases hfq : (f q).2
              · exact Or.inl ((mem_mkCover_vX _ _ _ _).mpr (by have := Fin.le_def.mp ((hf q).2.1 hfq).1; omega))
              · exact Or.inr ((mem_mkCover_vU _ _ _ _).mpr hfq)
            · rcases (hf q).2.2 hsq with h1 | h2
              · exact Or.inl ((mem_mkCover_vV _ _ _ _).mpr h1)
              · exact Or.inr ((mem_mkCover_vU _ _ _ _).mpr h2)
          ·
            ext i
            simp [mem_mkCover_vS]
          ·
            have hhitC : hit (mkCover X b f) := by
              intro e he
              rw [Finset.mem_filter] at he
              rcases he.2 with
                ⟨i, rfl⟩ | ⟨i, j, hrij, rfl⟩ | ⟨k, rfl⟩ | ⟨k, k', hkk', rfl⟩ |
                ⟨q, i, hiZ, rfl⟩ | ⟨q, k, hkq, rfl⟩ | ⟨q, i, hiZ, rfl⟩ | ⟨q, k, hkq, rfl⟩ |
                ⟨q, hsq, rfl⟩
              · by_cases hi : i ∈ X
                · exact Or.inr ((mem_mkCover_vT _ _ _ _).mpr hi)
                · exact Or.inl ((mem_mkCover_vS _ _ _ _).mpr hi)
              · by_cases hj : j ∈ X
                · exact Or.inr ((mem_mkCover_vT _ _ _ _).mpr (hX i j hrij hj))
                · exact Or.inl ((mem_mkCover_vS _ _ _ _).mpr hj)
              · by_cases hk : k.val < b.val
                · exact Or.inr ((mem_mkCover_vY _ _ _ _).mpr hk)
                · exact Or.inl ((mem_mkCover_vX _ _ _ _).mpr (by omega))
              · by_cases hk : k.val < b.val
                · exact Or.inr ((mem_mkCover_vY _ _ _ _).mpr hk)
                · exact Or.inl ((mem_mkCover_vX _ _ _ _).mpr (by omega))
              · cases hfq : (f q).1
                · exact Or.inr ((mem_mkCover_vT _ _ _ _).mpr (((hf q).1 hfq).2 hiZ))
                · exact Or.inl ((mem_mkCover_vV _ _ _ _).mpr hfq)
              · cases hfq : (f q).1
                · exact Or.inr ((mem_mkCover_vY _ _ _ _).mpr (by have := Fin.le_def.mp ((hf q).1 hfq).1; omega))
                · exact Or.inl ((mem_mkCover_vV _ _ _ _).mpr hfq)
              · cases hfq : (f q).2
                · exact Or.inl ((mem_mkCover_vS _ _ _ _).mpr (fun hiX => hiZ (((hf q).2.1 hfq).2 hiX)))
                · exact Or.inr ((mem_mkCover_vU _ _ _ _).mpr hfq)
              · cases hfq : (f q).2
                · exact Or.inl ((mem_mkCover_vX _ _ _ _).mpr (by have := Fin.le_def.mp ((hf q).2.1 hfq).1; omega))
                · exact Or.inr ((mem_mkCover_vU _ _ _ _).mpr hfq)
              · rcases (hf q).2.2 hsq with h1 | h2
                · exact Or.inl ((mem_mkCover_vV _ _ _ _).mpr h1)
                · exact Or.inr ((mem_mkCover_vU _ _ _ _).mpr h2)
            rw [hmin_iff _ hhitC, hW0_iff _ hhitC]
            constructor
            · intro i; simp [mem_mkCover_vS, mem_mkCover_vT]
            · intro k; simp only [mem_mkCover_vX, mem_mkCover_vY]; omega
        ·
          intro ⟨b₁, ⟨f₁, _⟩⟩ _ ⟨b₂, ⟨f₂, _⟩⟩ _ hEq
          have hb : b₁ = b₂ := by
            have hset : Finset.univ.filter (fun k : Fin (2 * K - 1) => k.val < b₁.val) =
                Finset.univ.filter (fun k : Fin (2 * K - 1) => k.val < b₂.val) := by
              ext k
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [← mem_mkCover_vY X b₁ f₁ k, ← mem_mkCover_vY X b₂ f₂ k, hEq]
            have hc := congrArg Finset.card hset
            rw [card_filter_val_lt (2 * K - 1) b₁.val (by omega),
                card_filter_val_lt (2 * K - 1) b₂.val (by omega)] at hc
            exact Fin.ext hc
          subst hb
          have hfEq : f₁ = f₂ := by
            funext q
            have h1 : (f₁ q).1 = (f₂ q).1 := by
              have hiff : (f₁ q).1 = true ↔ (f₂ q).1 = true := by
                rw [← mem_mkCover_vV X b₁ f₁ q, ← mem_mkCover_vV X b₁ f₂ q, hEq]
              cases h1a : (f₁ q).1 <;> cases h2a : (f₂ q).1 <;> simp_all
            have h2 : (f₁ q).2 = (f₂ q).2 := by
              have hiff : (f₁ q).2 = true ↔ (f₂ q).2 = true := by
                rw [← mem_mkCover_vU X b₁ f₁ q, ← mem_mkCover_vU X b₁ f₂ q, hEq]
              cases h1b : (f₁ q).2 <;> cases h2b : (f₂ q).2 <;> simp_all
            exact Prod.ext h1 h2
          cases hfEq
          rfl
        ·
          intro C hCmem
          rw [Finset.mem_filter] at hCmem
          rcases hCmem with ⟨_, hhitC, hCX, hminC⟩
          have hW0C := (hmin_iff C hhitC).mp hminC
          obtain ⟨hST, hXY⟩ := (hW0_iff C hhitC).mp hW0C
          let D : Finset (Fin (2 * K - 1)) := Finset.univ.filter (fun k => vY k ∈ C)
          have hD_down : ∀ (k k' : Fin (2 * K - 1)), k.val + 1 = k'.val → k' ∈ D → k ∈ D := by
            intro k k' hkk' hk'
            rw [Finset.mem_filter] at hk' ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            have hxk' : vX k' ∉ C := fun h => (hXY k').mp h hk'.2
            have hedge : (vX k', vY k) ∈ G :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inr (Or.inl ⟨k, k', hkk', rfl⟩)))⟩
            exact (hhitC _ hedge).resolve_left hxk'
          have hD_lt : ∀ k : Fin (2 * K - 1), vY k ∈ C ↔ k.val < D.card := by
            intro k
            have h := fin_downward_closed_eq_lt D hD_down k
            simpa [D] using h
          have hD_card_lt : D.card < 2 * K := by
            have hc : D.card ≤ (Finset.univ : Finset (Fin (2 * K - 1))).card := Finset.card_le_univ D
            simp only [Finset.card_univ, Fintype.card_fin] at hc
            omega
          let b : Fin (2 * K) := ⟨D.card, hD_card_lt⟩
          let f : Fin (2 * K) → Bool × Bool := fun q => (decide (vV q ∈ C), decide (vU q ∈ C))
          have hf_valid : ∀ q : Fin (2 * K), validPair Y σ X b q (f q) := by
            intro q
            refine ⟨?_, ?_, ?_⟩
            · intro hfq1
              have hvq : vV q ∉ C := by simpa [f] using hfq1
              constructor
              · by_cases hq0 : q.val = 0
                · exact Fin.le_def.mpr (by omega)
                · let k : Fin (2 * K - 1) := ⟨q.val - 1, by omega⟩
                  have hedge : (vV q, vY k) ∈ G :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, k, by dsimp [k]; omega, rfl⟩)))))⟩
                  have hyk : vY k ∈ C := (hhitC _ hedge).resolve_left hvq
                  have hklt := (hD_lt k).mp hyk
                  exact Fin.le_def.mpr (by dsimp [b, k] at hklt ⊢; omega)
              · intro i hiZ
                have hedge : (vV q, vT i) ∈ G :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, i, hiZ, rfl⟩))))⟩
                have hti : vT i ∈ C := (hhitC _ hedge).resolve_left hvq
                have hsi : vS i ∉ C := fun h => (hST i).mp h hti
                rw [← hCX, Finset.mem_filter]
                exact ⟨Finset.mem_univ _, hsi⟩
            · intro hfq2
              have huq : vU q ∉ C := by simpa [f] using hfq2
              constructor
              · by_cases hqlast : q.val < 2 * K - 1
                · let k : Fin (2 * K - 1) := ⟨q.val, hqlast⟩
                  have hedge : (vX k, vU q) ∈ G :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, k, rfl, rfl⟩)))))))⟩
                  have hxk : vX k ∈ C := (hhitC _ hedge).resolve_right huq
                  have hyk : vY k ∉ C := (hXY k).mp hxk
                  have hge : ¬ (k.val < D.card) := fun h => hyk ((hD_lt k).mpr h)
                  exact Fin.le_def.mpr (by dsimp [b, k] at hge ⊢; omega)
                · exact Fin.le_def.mpr (by dsimp [b]; omega)
              · intro i hiX
                by_contra hiZ
                have hedge : (vS i, vU q) ∈ G :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, i, hiZ, rfl⟩))))))⟩
                have hsi : vS i ∈ C := (hhitC _ hedge).resolve_right huq
                rw [← hCX, Finset.mem_filter] at hiX
                exact hiX.2 hsi
            · intro hsq
              have hedge : (vV q, vU q) ∈ G :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, hsq, rfl⟩)))))))⟩
              rcases hhitC _ hedge with h1 | h2
              · exact Or.inl (by simp [f, h1])
              · exact Or.inr (by simp [f, h2])
          refine ⟨⟨b, ⟨f, hf_valid⟩⟩, Finset.mem_univ _, ?_⟩
          ext z
          by_cases h1 : z.val < p
          · have hz : z = vS ⟨z.val, h1⟩ := Fin.ext rfl
            rw [hz, mem_mkCover_vS, ← hCX]
            simp
          · by_cases h2 : z.val < p + (2 * K - 1)
            · have hz : z = vX ⟨z.val - p, by omega⟩ := by ext; dsimp [vX]; omega
              rw [hz, mem_mkCover_vX, hXY, hD_lt]
              dsimp [b]
              omega
            · by_cases h3 : z.val < nL p K
              · have hz : z = vV ⟨z.val - (p + (2 * K - 1)), by dsimp [nL] at h3; omega⟩ := by
                  ext; dsimp [vV]; omega
                rw [hz, mem_mkCover_vV]
                simp [f]
              · by_cases h4 : z.val - nL p K < p
                · have hz : z = vT ⟨z.val - nL p K, h4⟩ := by ext; dsimp [vT]; omega
                  rw [hz, mem_mkCover_vT, ← hCX]
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  constructor
                  · intro hns; by_contra hnt; exact hns ((hST _).mpr hnt)
                  · intro ht hs; exact (hST _).mp hs ht
                · by_cases h5 : z.val - nL p K < p + (2 * K - 1)
                  · have hz : z = vY ⟨z.val - nL p K - p, by omega⟩ := by ext; dsimp [vY]; omega
                    rw [hz, mem_mkCover_vY, hD_lt]
                  · have hz : z = vU ⟨z.val - nL p K - (p + (2 * K - 1)), by dsimp [nTot, nL] at *; omega⟩ := by
                      ext; dsimp [vU]; omega
                    rw [hz, mem_mkCover_vU]
                    simp [f]
      ·
        unfold mOf
        split_ifs
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro C _ ⟨hhitC, hCX, hminC⟩
        have hW0C := (hmin_iff C hhitC).mp hminC
        obtain ⟨hST, _⟩ := (hW0_iff C hhitC).mp hW0C
        apply hX
        intro i j hrij hjX
        rw [← hCX, Finset.mem_filter] at hjX ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hedge : (vS j, vT i) ∈ G :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl ⟨i, j, hrij, rfl⟩)⟩
        have hti : vT i ∈ C := (hhitC _ hedge).resolve_left hjX.2
        exact fun hsi => (hST i).mp hsi hti

private def sigma0 (K : Nat) (q : Fin (2 * K)) : Bool :=
  decide (q.val % 2 = 0)

private lemma mOf_sub_sigma0
    (hY_inj : Function.Injective Y)
    (hY_mem : ∀ c, idealProp r (Y c))
    (hY_desc : ∀ c₁ c₂ : Fin K, c₁ < c₂ → (Y c₂).card ≤ (Y c₁).card)
    (σ : Fin (2 * K) → Bool) (c : Fin K) :
    let b0 : Fin (2 * K) := ⟨2 * c.val, by omega⟩
    let b1 : Fin (2 * K) := ⟨2 * c.val + 1, by omega⟩
    (mOf r Y σ (Y c) : ℤ) - (mOf r Y (sigma0 K) (Y c) : ℤ) =
    ((if σ b0 then (6 : ℤ) else 8) + (if σ b1 then (6 : ℤ) else 8)) - 14 := by
  classical
  intro b0 b1
  have hb0_ne_b1 : b0 ≠ b1 := by intro h; have := congrArg Fin.val h; dsimp [b0, b1] at this; omega
  have hZb0 : Z Y b0 = Y c := by
    simp only [Z, b0]; congr 1; ext; dsimp; omega
  have hZb1 : Z Y b1 = Y c := by
    simp only [Z, b1]; congr 1; ext; dsimp; omega
  have hprod_other : ∀ b : Fin (2 * K), b ≠ b0 → b ≠ b1 →
      Finset.univ.prod (fun q : Fin (2 * K) => cntPair Y σ (Y c) b q) =
      Finset.univ.prod (fun q : Fin (2 * K) => cntPair Y (sigma0 K) (Y c) b q) := by
    intro b hb0 hb1
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [cntPair_eq, cntPair_eq]
    have hnot : ¬ ((q ≤ b ∧ Z Y q ⊆ Y c) ∧ (b ≤ q ∧ Y c ⊆ Z Y q)) := by
      intro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      have hbq : b = q := le_antisymm h3 h1
      subst hbq
      have hZY : Z Y b = Y c := Finset.Subset.antisymm h2 h4
      have hdiv : b.val / 2 = c.val := congrArg (fun x : Fin K => x.val) (hY_inj hZY)
      have hb0v : b.val ≠ 2 * c.val := fun h => hb0 (Fin.ext h)
      have hb1v : b.val ≠ 2 * c.val + 1 := fun h => hb1 (Fin.ext h)
      omega
    by_cases hA : q ≤ b ∧ Z Y q ⊆ Y c <;>
      by_cases hB : b ≤ q ∧ Y c ⊆ Z Y q
    · exact absurd ⟨hA, hB⟩ hnot
    · simp [hA, hB]
    · simp [hA, hB]
    · simp [hA, hB]
  have hcnt_other : ∀ (τ : Fin (2 * K) → Bool) (b q : Fin (2 * K)),
      b.val / 2 = c.val → q.val / 2 ≠ c.val → cntPair Y τ (Y c) b q = 1 := by
    intro τ b q hb hq
    rw [cntPair_eq]
    have hA : ¬ (q ≤ b ∧ Z Y q ⊆ Y c) := by
      intro ⟨hql, hsub⟩
      have hqlv : q.val ≤ b.val := Fin.le_def.mp hql
      have hdivlt : q.val / 2 < c.val := by omega
      have hne : Z Y q ≠ Y c := by
        intro heq
        have hdiv : q.val / 2 = c.val := congrArg (fun x : Fin K => x.val) (hY_inj heq)
        omega
      have hcardlt : (Z Y q).card < (Y c).card :=
        Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
      have hcardge : (Y c).card ≤ (Z Y q).card :=
        hY_desc ⟨q.val / 2, by omega⟩ c (Fin.lt_def.mpr hdivlt)
      omega
    have hB : ¬ (b ≤ q ∧ Y c ⊆ Z Y q) := by
      intro ⟨hbl, hsub⟩
      have hblv : b.val ≤ q.val := Fin.le_def.mp hbl
      have hdivgt : c.val < q.val / 2 := by omega
      have hne : Y c ≠ Z Y q := by
        intro heq
        have hdiv : q.val / 2 = c.val := congrArg (fun x : Fin K => x.val) (hY_inj heq.symm)
        omega
      have hcardlt : (Y c).card < (Z Y q).card :=
        Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
      have hcardge : (Z Y q).card ≤ (Y c).card :=
        hY_desc c ⟨q.val / 2, by omega⟩ (Fin.lt_def.mpr hdivgt)
      omega
    simp [hA, hB]
  have hprod_b0 : ∀ τ : Fin (2 * K) → Bool,
      Finset.univ.prod (fun q : Fin (2 * K) => cntPair Y τ (Y c) b0 q) =
      if τ b0 then 6 else 8 := by
    intro τ
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b0)]
    have hb1_mem : b1 ∈ (Finset.univ : Finset (Fin (2 * K))).erase b0 := by
      simp [hb0_ne_b1.symm]
    rw [← Finset.mul_prod_erase _ _ hb1_mem]
    have hrest : (((Finset.univ : Finset (Fin (2 * K))).erase b0).erase b1).prod
        (fun q => cntPair Y τ (Y c) b0 q) = 1 := by
      refine Finset.prod_eq_one fun q hq => ?_
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hq
      have hqne : q.val / 2 ≠ c.val := by
        have h1 : q.val ≠ 2 * c.val + 1 := fun h => hq.1 (Fin.ext h)
        have h2 : q.val ≠ 2 * c.val := fun h => hq.2 (Fin.ext h)
        omega
      exact hcnt_other τ b0 q (by dsimp [b0]; omega) hqne
    rw [hrest, mul_one]
    have hc0 : cntPair Y τ (Y c) b0 b0 = if τ b0 then 3 else 4 := by
      rw [cntPair_eq]
      simp [hZb0]
    have hc1 : cntPair Y τ (Y c) b0 b1 = 2 := by
      rw [cntPair_eq]
      have h1 : ¬ (b1 ≤ b0 ∧ Z Y b1 ⊆ Y c) := fun h => by
        have := Fin.le_def.mp h.1; dsimp [b0, b1] at this; omega
      have h2 : b0 ≤ b1 ∧ Y c ⊆ Z Y b1 := ⟨Fin.le_def.mpr (by dsimp [b0, b1]; omega), by rw [hZb1]⟩
      simp [h1, h2]
    rw [hc0, hc1]
    cases τ b0 <;> rfl
  have hprod_b1 : ∀ τ : Fin (2 * K) → Bool,
      Finset.univ.prod (fun q : Fin (2 * K) => cntPair Y τ (Y c) b1 q) =
      if τ b1 then 6 else 8 := by
    intro τ
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b1)]
    have hb0_mem : b0 ∈ (Finset.univ : Finset (Fin (2 * K))).erase b1 := by
      simp [hb0_ne_b1]
    rw [← Finset.mul_prod_erase _ _ hb0_mem]
    have hrest : (((Finset.univ : Finset (Fin (2 * K))).erase b1).erase b0).prod
        (fun q => cntPair Y τ (Y c) b1 q) = 1 := by
      refine Finset.prod_eq_one fun q hq => ?_
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hq
      have hqne : q.val / 2 ≠ c.val := by
        have h1 : q.val ≠ 2 * c.val := fun h => hq.1 (Fin.ext h)
        have h2 : q.val ≠ 2 * c.val + 1 := fun h => hq.2 (Fin.ext h)
        omega
      exact hcnt_other τ b1 q (by dsimp [b1]; omega) hqne
    rw [hrest, mul_one]
    have hc1 : cntPair Y τ (Y c) b1 b1 = if τ b1 then 3 else 4 := by
      rw [cntPair_eq]
      simp [hZb1]
    have hc0 : cntPair Y τ (Y c) b1 b0 = 2 := by
      rw [cntPair_eq]
      have h1 : b0 ≤ b1 ∧ Z Y b0 ⊆ Y c := ⟨Fin.le_def.mpr (by dsimp [b0, b1]; omega), by rw [hZb0]⟩
      have h2 : ¬ (b1 ≤ b0 ∧ Y c ⊆ Z Y b0) := fun h => by
        have := Fin.le_def.mp h.1; dsimp [b0, b1] at this; omega
      simp [h1, h2]
    rw [hc1, hc0]
    cases τ b1 <;> rfl
  have hsum_split : ∀ τ : Fin (2 * K) → Bool,
      mOf r Y τ (Y c) =
      (if τ b0 then 6 else 8) + (if τ b1 then 6 else 8) +
      (((Finset.univ : Finset (Fin (2 * K))).erase b0).erase b1).sum
        (fun b => Finset.univ.prod (fun q => cntPair Y τ (Y c) b q)) := by
    intro τ
    rw [mOf_of_ideal r Y (hY_mem c)]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b0)]
    have hb1_mem : b1 ∈ (Finset.univ : Finset (Fin (2 * K))).erase b0 := by
      simp [hb0_ne_b1.symm]
    rw [← Finset.add_sum_erase _ _ hb1_mem, hprod_b0 τ, hprod_b1 τ]
    omega
  rw [hsum_split σ, hsum_split (sigma0 K)]
  have hrest_eq :
      (((Finset.univ : Finset (Fin (2 * K))).erase b0).erase b1).sum
        (fun b => Finset.univ.prod (fun q => cntPair Y σ (Y c) b q)) =
      (((Finset.univ : Finset (Fin (2 * K))).erase b0).erase b1).sum
        (fun b => Finset.univ.prod (fun q => cntPair Y (sigma0 K) (Y c) b q)) := by
    refine Finset.sum_congr rfl fun b hb => ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb
    exact hprod_other b hb.2 hb.1
  rw [hrest_eq]
  have hs0_b0 : sigma0 K b0 = true := by
    dsimp [sigma0, b0]; simp
  have hs0_b1 : sigma0 K b1 = false := by
    dsimp [sigma0, b1]; simp
  rw [hs0_b0, hs0_b1]
  cases σ b0 <;> cases σ b1 <;> simp

end BipHost

end PEqualNP.Outside.L_lib_1774_aux

open PEqualNP.Outside.L_lib_1774_aux in
theorem PEqualNP.Outside.L_lib_1774 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p : Nat) (a : Fin p → Nat), (∀ i, 0 < a i) →
let V := Fin p
let Mask := Finset V
∀ r : V → V → Prop, (∀ i, ¬ r i i) → (∀ i j k, r i j → r j k → r i k) →
let ideal := fun (X : Mask) => ∀ i j : V, r i j → j ∈ X → i ∈ X
let J := Finset.univ.filter ideal
let host := fun (m : Mask → Nat) =>
  (∀ X, 0 < m X ↔ X ∈ J) ∧
  ∃ (n : Nat) (G : Finset (Fin n × Fin n)) (s : V → Fin n)
    (w : Fin n → Nat) (S : Finset (Fin n)),
    Function.Injective s ∧ (∀ i, w (s i) = a i ∧ s i ∈ S) ∧
    (∀ e ∈ G, e.1 < e.2 ∧ (e.1 ∈ S ↔ e.2 ∉ S)) ∧
    ∀ X : Mask,
      let hit := fun (C : Finset (Fin n)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
      (Finset.univ.filter (fun C : Finset (Fin n) =>
        hit C ∧ Finset.univ.filter (fun i => s i ∉ C) = X ∧
        ∀ Y, hit Y → C.sum w ≤ Y.sum w)).card = m X
∀ (T : Finset Mask), T.Nonempty → (∀ A ∈ T, ∀ i ∈ A, ∀ j ∈ A, ¬ r i j) →
  (∀ A ∈ T, ∀ B : Mask, B ⊆ A → B ∈ T) →
∀ (N : Nat) (panel : Fin N → Mask),
let live := fun (A : Mask) (L : Finset (Fin N)) =>
  (Finset.univ.filter (fun j => j ∉ L ∧ A ⊆ panel j)).card
let moment := fun (m : Mask → Nat) (A : Mask) => (J.filter (fun X => A ⊆ X)).sum m
let cell := fun (m : Mask → Nat) (j : Fin N) (U : Mask) =>
  (J.filter (fun X => X ∩ panel j = U)).sum m
let distance := fun (m l : Mask → Nat) (L : Finset (Fin N)) =>
  (Finset.univ.filter (fun j => j ∉ L)).sum (fun j =>
    ((panel j).powerset.filter (fun U => cell m j U ≠ cell l j U)).card)
(∀ g d : Nat,
  (∀ m l, host m → host l → (∃ A ∈ T, moment m A ≠ moment l A) →
    ∀ L : Finset (Fin N), L.card ≤ g → d ≤ distance m l L) ↔
  ∀ A ∈ T, d ≤ 2^A.card * (live A ∅ - g)) ∧
(∃ m, host m ∧ ∀ A ∈ T, ∃ l, host l ∧ moment m A ≠ moment l A ∧
  ∀ L : Finset (Fin N), distance m l L = 2^A.card * live A L)) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro p a ha V Mask r hr_irref hr_trans ideal J host T hTne hTanti hTdown N panel live moment cell distance
  dsimp only [Mask] at *

  have hconj2 : ∃ m, host m ∧ ∀ A ∈ T, ∃ l, host l ∧ moment m A ≠ moment l A ∧
      ∀ L : Finset (Fin N), distance m l L = 2 ^ A.card * live A L := by
    have hJ_pos : 0 < J.card := by
      refine Finset.card_pos.mpr ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro i j _ hj
      exact absurd hj (Finset.notMem_empty _)
    obtain ⟨Y, hY_inj, hY_memJ, hY_surj, hY_desc⟩ := exists_desc_enum J
    have hY_mem : ∀ c, idealProp r (Y c) := fun c => (Finset.mem_filter.mp (hY_memJ c)).2
    let m0 : Finset V → Nat := mOf r Y (sigma0 J.card)
    refine ⟨m0, host_mOf a r Y ha hJ_pos (sigma0 J.card), ?_⟩
    intro A hAT
    let X0 : Finset V := Finset.univ.filter (fun i => ∃ j ∈ A, r i j)
    have hdisj : Disjoint X0 A := by
      rw [Finset.disjoint_left]
      intro i hiX hiA
      rcases (Finset.mem_filter.mp hiX).2 with ⟨j, hjA, hrij⟩
      exact hTanti A hAT i hiA j hjA hrij
    have hunion_memJ : ∀ S : Finset V, S ⊆ A → X0 ∪ S ∈ J := by
      intro S hSA
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun i j hrij hj => ?_⟩
      rw [Finset.mem_union] at hj ⊢
      rcases hj with hjX0 | hjS
      · rcases (Finset.mem_filter.mp hjX0).2 with ⟨k, hkA, hrjk⟩
        exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨k, hkA, hr_trans i j k hrij hrjk⟩⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hSA hjS, hrij⟩⟩)
    let σA : Fin (2 * J.card) → Bool := fun q =>
      let X : Finset V := Z Y q
      if X0 ⊆ X ∧ X ⊆ X0 ∪ A then
        decide ((A \ X).card % 2 = 1)
      else
        sigma0 J.card q
    let lA : Finset V → Nat := mOf r Y σA
    have hdiff_val : ∀ X ∈ J,
        (lA X : ℤ) - (m0 X : ℤ) =
        if X0 ⊆ X ∧ X ⊆ X0 ∪ A then 2 * (-1 : ℤ) ^ (A \ X).card else 0 := by
      intro X hXJ
      obtain ⟨c, rfl⟩ := hY_surj X hXJ
      have hsub := mOf_sub_sigma0 r Y hY_inj hY_mem hY_desc σA c
      dsimp only [lA, m0]
      rw [hsub]
      have hZb0 : Z Y ⟨2 * c.val, two_mul_lt c.isLt⟩ = Y c := by
        simp only [Z]; congr 1; exact Fin.ext (two_mul_div_two c.val)
      have hZb1 : Z Y ⟨2 * c.val + 1, two_mul_add_one_lt c.isLt⟩ = Y c := by
        simp only [Z]; congr 1; exact Fin.ext (two_mul_add_one_div_two c.val)
      by_cases hcond : X0 ⊆ Y c ∧ Y c ⊆ X0 ∪ A
      · simp only [σA, hZb0, hZb1, hcond]
        rcases Nat.even_or_odd (A \ Y c).card with ⟨k, hk⟩ | ⟨k, hk⟩
        · have hmod : (A \ Y c).card % 2 = 0 := mod_two_of_even hk
          have hpow : (-1 : ℤ) ^ (A \ Y c).card = 1 := by
            rw [hk, ← two_mul, pow_mul]; simp
          simp [hmod, hpow]
        · have hmod : (A \ Y c).card % 2 = 1 := mod_two_of_odd hk
          have hpow : (-1 : ℤ) ^ (A \ Y c).card = -1 := by
            rw [hk, pow_add, pow_mul]; simp
          simp [hmod, hpow]
      · simp only [σA, hZb0, hZb1, hcond, ↓reduceIte]
        have hs0 : sigma0 J.card ⟨2 * c.val, two_mul_lt c.isLt⟩ = true := by dsimp [sigma0]; simp
        have hs1 : sigma0 J.card ⟨2 * c.val + 1, two_mul_add_one_lt c.isLt⟩ = false := by dsimp [sigma0]; simp
        simp [hs0, hs1]
    have hdiff_sub : ∀ (F : Finset (Finset V)), F ⊆ J →
        (((F.sum lA : Nat) : ℤ) - ((F.sum m0 : Nat) : ℤ)) =
        (A.powerset.filter (fun S => X0 ∪ S ∈ F)).sum (fun S => 2 * (-1 : ℤ) ^ (A \ S).card) := by
      intro F hFJ
      rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
      have h1 : F.sum (fun X => (lA X : ℤ) - (m0 X : ℤ)) =
          (F.filter (fun X => X0 ⊆ X ∧ X ⊆ X0 ∪ A)).sum (fun X => 2 * (-1 : ℤ) ^ (A \ X).card) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun X hXF => hdiff_val X (hFJ hXF)
      rw [h1]
      symm
      refine Finset.sum_bij (fun S _ => X0 ∪ S) ?_ ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powerset] at hS
        rw [Finset.mem_filter]
        exact ⟨hS.2, Finset.subset_union_left, Finset.union_subset_union_right hS.1⟩
      · intro S₁ hS₁ S₂ hS₂ hEq
        rw [Finset.mem_filter, Finset.mem_powerset] at hS₁ hS₂
        have hd₁ : Disjoint X0 S₁ := hdisj.mono_right hS₁.1
        have hd₂ : Disjoint X0 S₂ := hdisj.mono_right hS₂.1
        have h' := congrArg (fun t => t \ X0) hEq
        simpa [Finset.union_sdiff_cancel_left hd₁, Finset.union_sdiff_cancel_left hd₂] using h'
      · intro X hX
        rw [Finset.mem_filter] at hX
        refine ⟨X ∩ A, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨Finset.inter_subset_right, ?_⟩
          have hEqX : X0 ∪ (X ∩ A) = X := by
            ext x
            simp only [Finset.mem_union, Finset.mem_inter]
            constructor
            · rintro (hx0 | ⟨hxX, _⟩)
              · exact hX.2.1 hx0
              · exact hxX
            · intro hxX
              rcases Finset.mem_union.mp (hX.2.2 hxX) with hx0 | hxA
              · exact Or.inl hx0
              · exact Or.inr ⟨hxX, hxA⟩
          rw [hEqX]
          exact hX.1
        · ext x
          simp only [Finset.mem_union, Finset.mem_inter]
          constructor
          · rintro (hx0 | ⟨hxX, _⟩)
            · exact hX.2.1 hx0
            · exact hxX
          · intro hxX
            rcases Finset.mem_union.mp (hX.2.2 hxX) with hx0 | hxA
            · exact Or.inl hx0
            · exact Or.inr ⟨hxX, hxA⟩
      · intro S _
        rw [sdiff_union_of_disjoint hdisj]
    refine ⟨lA, host_mOf a r Y ha hJ_pos σA, ?_, ?_⟩
    ·
      intro hmeq
      have hsub := hdiff_sub (J.filter (fun X => A ⊆ X)) (Finset.filter_subset _ _)
      have hzero : (((J.filter (fun X => A ⊆ X)).sum lA : Nat) : ℤ) -
          (((J.filter (fun X => A ⊆ X)).sum m0 : Nat) : ℤ) = 0 := by
        dsimp only [moment] at hmeq
        rw [hmeq, sub_self]
      rw [hzero] at hsub
      have hfilt : A.powerset.filter (fun S => X0 ∪ S ∈ J.filter (fun X => A ⊆ X)) = {A} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
        constructor
        · intro ⟨hSA, _, hAS⟩
          refine Finset.Subset.antisymm hSA (fun x hxA => ?_)
          rcases Finset.mem_union.mp (hAS hxA) with hx0 | hxS
          · exact absurd hxA (Finset.disjoint_left.mp hdisj hx0)
          · exact hxS
        · rintro rfl
          exact ⟨Finset.Subset.refl _, hunion_memJ _ (Finset.Subset.refl _), Finset.subset_union_right⟩
      rw [hfilt, Finset.sum_singleton, Finset.sdiff_self, Finset.card_empty, pow_zero, mul_one] at hsub
      exact ne_zero_two_int hsub.symm
    ·
      intro L
      have hpanel : ∀ j : Fin N,
          ((panel j).powerset.filter (fun U => cell m0 j U ≠ cell lA j U)).card =
          if A ⊆ panel j then 2 ^ A.card else 0 := by
        intro j
        set P := panel j
        by_cases hAP : A ⊆ P
        · simp only [hAP, ↓reduceIte]
          have hfilt : P.powerset.filter (fun U => cell m0 j U ≠ cell lA j U) =
              A.powerset.image (fun S => (X0 ∩ P) ∪ S) := by
            ext U
            simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
            constructor
            · intro ⟨hUP, hne⟩
              have hsub := hdiff_sub (J.filter (fun X => X ∩ P = U)) (Finset.filter_subset _ _)
              have hneZ : (((J.filter (fun X => X ∩ P = U)).sum lA : Nat) : ℤ) -
                  (((J.filter (fun X => X ∩ P = U)).sum m0 : Nat) : ℤ) ≠ 0 := by
                intro h0
                exact hne (Nat.cast_injective (sub_eq_zero.mp h0)).symm
              rw [hsub] at hneZ
              obtain ⟨S, hSmem, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hneZ
              rw [Finset.mem_filter, Finset.mem_powerset] at hSmem
              have hSU : (X0 ∪ S) ∩ P = U := (Finset.mem_filter.mp hSmem.2).2
              refine ⟨S, hSmem.1, ?_⟩
              rw [← hSU, Finset.union_inter_distrib_right,
                Finset.inter_eq_left.mpr (hSmem.1.trans hAP)]
            · rintro ⟨S, hSA, rfl⟩
              refine ⟨Finset.mem_powerset.mpr (Finset.union_subset Finset.inter_subset_right (hSA.trans hAP)), ?_⟩
              intro hceq
              have hsub := hdiff_sub (J.filter (fun X => X ∩ P = (X0 ∩ P) ∪ S))
                (Finset.filter_subset _ _)
              have hzero : (((J.filter (fun X => X ∩ P = (X0 ∩ P) ∪ S)).sum lA : Nat) : ℤ) -
                  (((J.filter (fun X => X ∩ P = (X0 ∩ P) ∪ S)).sum m0 : Nat) : ℤ) = 0 := by
                dsimp only [cell] at hceq
                rw [hceq, sub_self]
              rw [hzero] at hsub
              have hsing : A.powerset.filter (fun S' =>
                  X0 ∪ S' ∈ J.filter (fun X => X ∩ P = (X0 ∩ P) ∪ S)) = {S} := by
                ext S'
                simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
                constructor
                · intro ⟨hS'A, _, hEq⟩
                  rw [Finset.union_inter_distrib_right,
                    Finset.inter_eq_left.mpr (hS'A.trans hAP)] at hEq
                  have hd1 : Disjoint (X0 ∩ P) S' :=
                    (hdisj.mono_left Finset.inter_subset_left).mono_right hS'A
                  have hd2 : Disjoint (X0 ∩ P) S :=
                    (hdisj.mono_left Finset.inter_subset_left).mono_right hSA
                  have h' := congrArg (fun t => t \ (X0 ∩ P)) hEq
                  simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using h'
                · rintro rfl
                  refine ⟨hSA, hunion_memJ _ hSA, ?_⟩
                  rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr (hSA.trans hAP)]
              rw [hsing, Finset.sum_singleton] at hsub
              exact mul_ne_zero ne_zero_two_int (pow_ne_zero _ ne_zero_neg_one_int) hsub.symm
          rw [hfilt, Finset.card_image_of_injOn, Finset.card_powerset]
          intro S₁ hS₁ S₂ hS₂ hEq
          have hS₁A : S₁ ⊆ A := Finset.mem_powerset.mp hS₁
          have hS₂A : S₂ ⊆ A := Finset.mem_powerset.mp hS₂
          have hd1 : Disjoint (X0 ∩ P) S₁ :=
            (hdisj.mono_left Finset.inter_subset_left).mono_right hS₁A
          have hd2 : Disjoint (X0 ∩ P) S₂ :=
            (hdisj.mono_left Finset.inter_subset_left).mono_right hS₂A
          have h' := congrArg (fun t => t \ (X0 ∩ P)) hEq
          simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using h'
        · simp only [hAP, ↓reduceIte]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro U _
          rw [not_not]
          obtain ⟨x, hxA, hxP⟩ := Finset.not_subset.mp hAP
          have hsub := hdiff_sub (J.filter (fun X => X ∩ P = U)) (Finset.filter_subset _ _)
          let F := A.powerset.filter (fun S => X0 ∪ S ∈ J.filter (fun X => X ∩ P = U))
          have hsum0 : F.sum (fun S => 2 * (-1 : ℤ) ^ (A \ S).card) = 0 := by
            rw [← Finset.sum_filter_add_sum_filter_not F (fun S => x ∈ S)]
            have hbij : (F.filter (fun S => x ∈ S)).sum (fun S => 2 * (-1 : ℤ) ^ (A \ S).card) =
                (F.filter (fun S => x ∉ S)).sum (fun S => -(2 * (-1 : ℤ) ^ (A \ S).card)) := by
              symm
              refine Finset.sum_bij (fun S _ => insert x S) ?_ ?_ ?_ ?_
              · intro S hS
                rw [Finset.mem_filter] at hS ⊢
                rcases hS with ⟨hSF, hxS⟩
                rw [Finset.mem_filter, Finset.mem_powerset] at hSF
                refine ⟨?_, Finset.mem_insert_self x S⟩
                rw [Finset.mem_filter, Finset.mem_powerset]
                have hinsA : insert x S ⊆ A := Finset.insert_subset hxA hSF.1
                refine ⟨hinsA, Finset.mem_filter.mpr ⟨hunion_memJ _ hinsA, ?_⟩⟩
                have hXU : (X0 ∪ S) ∩ P = U := (Finset.mem_filter.mp hSF.2).2
                rw [union_insert_inter_of_notMem hxP, hXU]
              · intro S₁ hS₁ S₂ hS₂ hEq
                have hx1 : x ∉ S₁ := (Finset.mem_filter.mp hS₁).2
                have hx2 : x ∉ S₂ := (Finset.mem_filter.mp hS₂).2
                have h' := congrArg (fun t => t.erase x) hEq
                simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using h'
              · intro S hS
                rw [Finset.mem_filter] at hS
                rcases hS with ⟨hSF, hxS⟩
                rw [Finset.mem_filter, Finset.mem_powerset] at hSF
                refine ⟨S.erase x, ?_, Finset.insert_erase hxS⟩
                rw [Finset.mem_filter]
                refine ⟨?_, Finset.notMem_erase x S⟩
                rw [Finset.mem_filter, Finset.mem_powerset]
                have herA : S.erase x ⊆ A := (Finset.erase_subset x S).trans hSF.1
                refine ⟨herA, Finset.mem_filter.mpr ⟨hunion_memJ _ herA, ?_⟩⟩
                have hXU : (X0 ∪ S) ∩ P = U := (Finset.mem_filter.mp hSF.2).2
                rw [union_erase_inter_of_notMem hxP, hXU]
              · intro S hS
                rw [Finset.mem_filter] at hS
                have hxS : x ∉ S := hS.2
                have hcard := card_sdiff_eq_card_sdiff_insert_add_one hxA hxS
                rw [hcard, pow_succ, mul_neg_one, mul_neg, neg_neg]
            rw [hbij, Finset.sum_neg_distrib, neg_add_cancel]
          rw [hsum0] at hsub
          exact (Nat.cast_injective (sub_eq_zero.mp hsub)).symm
      dsimp only [distance, live]
      rw [Finset.sum_congr rfl (fun j _ => hpanel j)]
      rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      congr 1
      exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
  refine ⟨?_, hconj2⟩

  intro g d
  constructor
  · intro hlhs A hAT
    obtain ⟨m, hm, hfor⟩ := hconj2
    obtain ⟨l, hl, hmom, hdist⟩ := hfor A hAT
    let SA : Finset (Fin N) := Finset.univ.filter (fun j => A ⊆ panel j)
    have hSA_card : SA.card = live A ∅ := by
      dsimp only [SA, live]
      congr 1
      ext j
      simp
    obtain ⟨L, hLsub, hLcard⟩ := Finset.exists_subset_card_eq (Nat.min_le_right g SA.card)
    have hL_le : L.card ≤ g := by rw [hLcard]; exact Nat.min_le_left g SA.card
    have hd_le := hlhs m l hm hl ⟨A, hAT, hmom⟩ L hL_le
    rw [hdist L] at hd_le
    have hliveL : live A L = live A ∅ - g := by
      have hfilt : Finset.univ.filter (fun j => j ∉ L ∧ A ⊆ panel j) = SA \ L := by
        ext j
        simp [SA, and_comm]
      rw [← hSA_card]
      dsimp only [live]
      rw [hfilt]
      have hsdiff := Finset.card_sdiff_add_card_eq_card hLsub
      rw [hLcard] at hsdiff
      exact sub_eq_of_add_min_eq hsdiff
    rwa [hliveL] at hd_le
  · intro hrhs m l _ _ ⟨A0, hA0T, hA0ne⟩ L hLg
    let Sdiff : Finset (Finset V) := T.filter (fun A => moment m A ≠ moment l A)
    have hSdiff_ne : Sdiff.Nonempty := ⟨A0, Finset.mem_filter.mpr ⟨hA0T, hA0ne⟩⟩
    obtain ⟨A, hAmem, hAmin⟩ := Finset.exists_min_image Sdiff Finset.card hSdiff_ne
    rw [Finset.mem_filter] at hAmem
    rcases hAmem with ⟨hAT, hAne⟩
    have hmin_sub : ∀ B : Finset V, B ⊂ A → moment m B = moment l B := by
      intro B hBA
      by_contra hBne
      have hBT : B ∈ T := hTdown A hAT B hBA.subset
      have hBmem : B ∈ Sdiff := Finset.mem_filter.mpr ⟨hBT, hBne⟩
      have hle := hAmin B hBmem
      have hlt := Finset.card_lt_card hBA
      exact Nat.not_lt.mpr hle hlt
    have hdist_ge : 2 ^ A.card * live A L ≤ distance m l L := by
      dsimp only [distance, live]
      have hsub : Finset.univ.filter (fun j => j ∉ L ∧ A ⊆ panel j) ⊆
          Finset.univ.filter (fun j => j ∉ L) := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨hj.1, hj.2.1⟩
      calc 2 ^ A.card * (Finset.univ.filter (fun j => j ∉ L ∧ A ⊆ panel j)).card
          = (Finset.univ.filter (fun j => j ∉ L ∧ A ⊆ panel j)).sum (fun _ => 2 ^ A.card) := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ (Finset.univ.filter (fun j => j ∉ L ∧ A ⊆ panel j)).sum (fun j =>
            ((panel j).powerset.filter (fun U => cell m j U ≠ cell l j U)).card) := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [Finset.mem_filter] at hj
            exact panel_card_ge J m l A (panel j) hj.2.2 hAne hmin_sub
        _ ≤ _ := Finset.sum_le_sum_of_subset hsub
    have hlive_ge : live A ∅ - g ≤ live A L := by
      let SA : Finset (Fin N) := Finset.univ.filter (fun j => A ⊆ panel j)
      have hSA_card : SA.card = live A ∅ := by
        dsimp only [SA, live]; congr 1; ext j; simp
      have hfilt : Finset.univ.filter (fun j => j ∉ L ∧ A ⊆ panel j) = SA \ L := by
        ext j; simp [SA, and_comm]
      rw [← hSA_card]
      dsimp only [live]
      rw [hfilt]
      have hsdiff := Finset.card_sdiff_add_card_inter SA L
      have hinter : (SA ∩ L).card ≤ L.card := Finset.card_le_card Finset.inter_subset_right
      exact sub_le_of_add_inter hsdiff (le_trans hinter hLg)
    exact le_trans (hrhs A hAT) (le_trans (Nat.mul_le_mul_left _ hlive_ge) hdist_ge)
