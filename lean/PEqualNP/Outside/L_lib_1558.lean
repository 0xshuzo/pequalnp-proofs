import Mathlib

namespace PEqualNP.Outside.L_lib_1558_aux

noncomputable section

open Finset
open scoped symmDiff

private def fiber {α β : Type} (tag : α → Option β) (X : Finset α) (j : β) : Finset α :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  X.filter (fun i => tag i = some j)

private def pack {α β : Type} [Fintype β] (tag : α → Option β) (X : Finset α) : Finset β :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  univ.filter fun j => (fiber tag X j).card % 2 = 1

private theorem mem_fiber {α β : Type} {tag : α → Option β} {X : Finset α} {j : β} {i : α} :
    i ∈ fiber tag X j ↔ i ∈ X ∧ tag i = some j := by
  simp [fiber]

private theorem mem_pack {α β : Type} [Fintype β]
    {tag : α → Option β} {X : Finset α} {j : β} :
    j ∈ pack tag X ↔ (fiber tag X j).card % 2 = 1 := by
  simp [pack]

section Difference

variable {α β : Type} [DecidableEq α] [Fintype β] [DecidableEq β]

private theorem pack_diff (tag : α → Option β) (X Y : Finset α) :
    pack tag (X ∆ Y) = pack tag X ∆ pack tag Y := by
  ext j
  let A := fiber tag X j
  let B := fiber tag Y j
  have hf : fiber tag (X ∆ Y) j = A ∆ B := by
    ext i
    simp only [A, B, mem_fiber, mem_symmDiff]
    tauto
  have hA := card_sdiff_add_card_inter A B
  have hB := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at hB
  have hAB : (A ∆ B).card = (A \ B).card + (B \ A).card := by
    rw [Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
  simp only [mem_pack, hf, mem_symmDiff]
  change (A ∆ B).card % 2 = 1 ↔
    A.card % 2 = 1 ∧ B.card % 2 ≠ 1 ∨ B.card % 2 = 1 ∧ A.card % 2 ≠ 1
  omega

omit [DecidableEq α] in
private theorem pack_single_mem (tag : α → Option β) (i : α) (j : β) :
    j ∈ pack tag {i} ↔ tag i = some j := by
  rw [mem_pack]
  by_cases h : tag i = some j
  · have he : fiber tag {i} j = {i} := by
      ext v
      rw [mem_fiber]
      simp only [mem_singleton]
      exact ⟨And.left, fun hv => ⟨hv, hv.symm ▸ h⟩⟩
    simp [he, h]
  · have he : fiber tag {i} j = ∅ := by
      ext v
      rw [mem_fiber, mem_singleton]
      exact iff_of_false (fun ⟨hv, ht⟩ => h (hv ▸ ht)) (notMem_empty _)
    simp [he, h]

omit [DecidableEq α] in
private theorem pack_single_empty (tag : α → Option β) (i : α) :
    pack tag {i} = ∅ ↔ tag i = none := by
  cases h : tag i with
  | none =>
    refine ⟨fun _ => rfl, fun _ => ?_⟩
    ext j
    simp [pack_single_mem, h]
  | some j =>
    have hj := (pack_single_mem tag i j).mpr h
    exact iff_of_false (fun he => notMem_empty j (he ▸ hj)) (by simp)

omit [DecidableEq α] in
private theorem pack_singles_eq (tag : α → Option β) (i j : α) :
    pack tag {i} = pack tag {j} ↔ tag i = tag j := by
  constructor
  · intro h
    cases hi : tag i with
    | none =>
      have h' : pack tag {j} = ∅ := h.symm.trans ((pack_single_empty tag i).mpr hi)
      exact ((pack_single_empty tag j).mp h').symm
    | some t =>
      have ht := (pack_single_mem tag i t).mpr hi
      exact ((pack_single_mem tag j t).mp (h ▸ ht)).symm
  · intro h
    ext t
    rw [pack_single_mem, pack_single_mem, h]

private theorem singles_diff {i j : α} (hne : i ≠ j) :
    ({i} : Finset α) ∆ {j} = {i, j} := by
  rw [Finset.symmDiff_eq_union (by simpa using hne)]
  ext a
  simp

private def period (R : Finset (Finset α)) (D : Finset α) : Prop :=
  ∀ X, X ∈ R ↔ X ∆ D ∈ R

private theorem period_empty (R : Finset (Finset α)) : period R ∅ := by
  intro X
  rw [show (∅ : Finset α) = ⊥ from rfl, symmDiff_bot]

private theorem period_add {R : Finset (Finset α)} {A B : Finset α}
    (ha : period R A) (hb : period R B) : period R (A ∆ B) := by
  intro X
  rw [← symmDiff_assoc]
  exact (ha X).trans (hb (X ∆ A))

private def same (R : Finset (Finset α)) (i j : α) : Prop :=
  period R (({i} : Finset α) ∆ {j})

private theorem same_refl (R : Finset (Finset α)) (i : α) : same R i i := by
  simpa [same] using period_empty R

private theorem same_symm {R : Finset (Finset α)} {i j : α} :
    same R i j → same R j i := by
  intro h
  unfold same at *
  rwa [symmDiff_comm]

private theorem same_trans {R : Finset (Finset α)} {i j k : α} :
    same R i j → same R j k → same R i k := by
  intro h₁ h₂
  have h := period_add h₁ h₂
  rw [symmDiff_assoc, symmDiff_symmDiff_cancel_left] at h
  exact h

private theorem same_ignored {R : Finset (Finset α)} {i j : α} (h : same R i j) :
    period R {i} ↔ period R {j} := by
  constructor
  · intro hi
    simpa only [symmDiff_symmDiff_cancel_left] using period_add hi h
  · intro hj
    simpa only [symmDiff_symmDiff_cancel_left] using period_add hj (same_symm h)

end Difference

section Index

variable {α : Type} [Fintype α] [DecidableEq α]

private def key (R : Finset (Finset α)) (i : α) : Finset α :=
  let predicate := same R i
  letI : DecidablePred predicate := fun j => Classical.propDecidable (predicate j)
  univ.filter predicate

private theorem mem_key {R : Finset (Finset α)} {i j : α} :
    j ∈ key R i ↔ same R i j := by
  simp [key]

private theorem key_eq {R : Finset (Finset α)} {i j : α} :
    key R i = key R j ↔ same R i j := by
  constructor
  · intro h
    have h : j ∈ key R i := h.symm ▸ mem_key.mpr (same_refl R j)
    exact mem_key.mp h
  · intro hij
    ext v
    rw [mem_key, mem_key]
    exact ⟨same_trans (same_symm hij), same_trans hij⟩

private theorem has_tag (R : Finset (Finset α)) :
    ∃ (h : ℕ) (tag : α → Option (Fin h)),
      (∀ j, ∃ i, tag i = some j) ∧
      (∀ i, tag i = none ↔ period R {i}) ∧ ∀ i j, tag i = tag j ↔ same R i j := by
  classical
  let active := (univ : Finset α).filter fun i => ¬period R {i}
  let keys := active.image (key R)
  let e : (↑keys : Type) ≃ Fin keys.card :=
    (Fintype.equivFin (↑keys : Type)).trans (finCongr (Fintype.card_coe keys))
  have hKey (i : α) (hi : ¬ period R {i}) : key R i ∈ keys :=
    mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩
  let tag (i : α) : Option (Fin keys.card) :=
    if hi : period R {i} then none else some (e ⟨key R i, hKey i hi⟩)
  refine ⟨keys.card, tag, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨i, hi, hik⟩ := mem_image.mp (e.symm j).property
    refine ⟨i, ?_⟩
    have ni := (mem_filter.mp hi).2
    simp only [tag, dite_eq_right ni, Option.some.injEq]
    exact (congrArg e (Subtype.ext hik)).trans (e.apply_symm_apply j)
  · intro i
    by_cases hi : period R {i} <;> simp [tag, hi]
  · intro i j
    by_cases hi : period R {i} <;> by_cases hj : period R {j}
    · have hs : same R i j := period_add hi hj
      simp [tag, hi, hj, hs]
    · have hs : ¬ same R i j := fun h => hj ((same_ignored h).mp hi)
      simp [tag, hi, hj, hs]
    · have hs : ¬ same R i j := fun h => hi ((same_ignored h).mpr hj)
      simp [tag, hi, hj, hs]
    · simp only [tag, dite_eq_right hi, dite_eq_right hj, Option.some.injEq,
        Equiv.apply_eq_iff_eq, Subtype.mk.injEq]
      exact key_eq

end Index

section Preservation

variable {α β : Type} [DecidableEq α] [Fintype β] [DecidableEq β]

private theorem erase_diff (D : Finset α) {i : α} (hi : i ∈ D) :
    D.erase i = D ∆ {i} := by
  ext j
  by_cases h : j = i
  · subst j
    simp [mem_symmDiff, hi]
  · simp [mem_symmDiff, h]

private theorem zero_period {R : Finset (Finset α)} {tag : α → Option β}
    (none : ∀ i, tag i = none ↔ period R {i})
    (sameTag : ∀ i j, tag i = tag j ↔ same R i j)
    (D : Finset α) (hz : pack tag D = ∅) : period R D := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases he : D.Nonempty
    · obtain ⟨i, hi⟩ := he
      cases ht : tag i with
      | none =>
        have he := erase_diff D hi
        have hPack : pack tag (D.erase i) = ∅ := by
          rw [he, pack_diff, hz, (pack_single_empty tag i).mpr ht, symmDiff_self]
          rfl
        have hRest := ih _ (erase_ssubset hi) hPack
        have h := period_add hRest ((none i).mp ht)
        rwa [he, symmDiff_symmDiff_cancel_right] at h
      | some j =>
        let A := fiber tag D j
        have hiA : i ∈ A := mem_fiber.mpr ⟨hi, ht⟩
        have hMore : (A.erase i).Nonempty := by
          by_contra h
          have hEmpty : A.erase i = ∅ := not_nonempty_iff_eq_empty.mp h
          have hA : A = {i} := by
            rw [← insert_erase hiA, hEmpty]
            rfl
          have hm := (mem_pack (tag := tag) (X := D) (j := j)).mpr (by change A.card % 2 = 1; simp [hA])
          exact notMem_empty j (hz ▸ hm)
        obtain ⟨i', hi'⟩ := hMore
        obtain ⟨hne, hiA'⟩ := mem_erase.mp hi'
        obtain ⟨hiD', ht'⟩ := mem_fiber.mp hiA'
        have hRemain : i' ∈ D.erase i := mem_erase.mpr ⟨hne, hiD'⟩
        let T := D.erase i |>.erase i'
        let P : Finset α := {i} ∆ {i'}
        have hT : T = D ∆ P := by
          unfold T P
          rw [erase_diff _ hRemain, erase_diff D hi, symmDiff_assoc]
        have hTags := ht.trans ht'.symm
        have hPeriod : period R P := (sameTag i i').mp hTags
        have hPack : pack tag P = ∅ := by
          change pack tag (({i} : Finset α) ∆ {i'}) = ∅
          rw [pack_diff, (pack_singles_eq tag i i').mpr hTags, symmDiff_self]
          rfl
        have hpRest : pack tag T = ∅ := by
          rw [hT, pack_diff, hz, hPack, symmDiff_self]
          rfl
        have hSub : T ⊂ D := lt_of_lt_of_le (erase_ssubset hRemain) (erase_subset _ _)
        have result := period_add (ih _ hSub hpRest) hPeriod
        rwa [hT, symmDiff_symmDiff_cancel_right] at result
    · rw [not_nonempty_iff_eq_empty.mp he]
      exact period_empty R

private theorem pack_preserves {R : Finset (Finset α)} {tag : α → Option β}
    (none : ∀ i, tag i = none ↔ period R {i})
    (sameTag : ∀ i j, tag i = tag j ↔ same R i j)
    {X Y : Finset α} (hXY : pack tag X = pack tag Y) : X ∈ R ↔ Y ∈ R := by
  have hz : pack tag (X ∆ Y) = ∅ := by
    rw [pack_diff, hXY, symmDiff_self]
    rfl
  have h := zero_period none sameTag (X ∆ Y) hz X
  rwa [symmDiff_symmDiff_cancel_left] at h

private theorem least_reports {R : Finset (Finset α)} {h a : ℕ} (tag : α → Option (Fin h))
    (onto : ∀ j, ∃ i, tag i = some j)
    (none : ∀ i, tag i = none ↔ period R {i})
    (sameTag : ∀ i j, tag i = tag j ↔ same R i j)
    (other : α → Option (Fin a))
    (reports : ∀ X Y, pack other X = pack other Y → (X ∈ R ↔ Y ∈ R)) : h ≤ a := by
  classical
  choose rep hRep using onto
  have from_zero {D : Finset α} (hz : pack other D = ∅) : period R D := by
    intro X
    apply reports
    rw [pack_diff, hz, show (∅ : Finset (Fin a)) = ⊥ from rfl, symmDiff_bot]
  have witnesses (j : Fin h) : ∃ v, other (rep j) = some v := by
    cases h : other (rep j) with
    | some v => exact ⟨v, rfl⟩
    | none =>
      have hh := (none (rep j)).mpr (from_zero ((pack_single_empty other (rep j)).mpr h))
      rw [hRep j] at hh
      cases hh
  choose f hf using witnesses
  have inj : Function.Injective f := by
    intro i j hij
    have hAlt : other (rep i) = other (rep j) := by rw [hf i, hf j, hij]
    have hz : pack other (({rep i} : Finset α) ∆ {rep j}) = ∅ := by
      rw [pack_diff, (pack_singles_eq other (rep i) (rep j)).mpr hAlt, symmDiff_self]
      rfl
    have same := (sameTag (rep i) (rep j)).mpr (from_zero hz)
    rw [hRep i, hRep j] at same
    exact Option.some.inj same
  simpa using Fintype.card_le_of_injective f inj

end Preservation

section Erasures

variable {α β : Type} [DecidableEq α] [Fintype β] [DecidableEq β]

private def hit (tag : α → Option β) (E : Finset α) : Finset β :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  univ.filter fun j => ∃ i ∈ E, tag i = some j

omit [DecidableEq α] [DecidableEq β] in
private theorem mem_hit {tag : α → Option β} {E : Finset α} {j : β} :
    j ∈ hit tag E ↔ ∃ i ∈ E, tag i = some j := by
  simp [hit]

private theorem pack_outside {tag : α → Option β} {X Y E : Finset α}
    (h : Y \ E = X \ E) : pack tag Y \ hit tag E = pack tag X \ hit tag E := by
  ext j
  by_cases hj : j ∈ hit tag E
  · simp [hj]
  · have hF : fiber tag Y j = fiber tag X j := by
      ext i
      simp only [mem_fiber]
      by_cases ht : tag i = some j
      · have hE : i ∉ E := fun hE => hj (mem_hit.mpr ⟨i, hE, ht⟩)
        have eq : i ∈ Y \ E ↔ i ∈ X \ E := by rw [h]
        simpa [ht, hE] using eq
      · simp [ht]
    simp only [mem_sdiff, hj, not_false_eq_true, and_true, mem_pack, hF]

private theorem pack_reps {tag : α → Option β} (rep : β → α)
    (hRep : ∀ j, tag (rep j) = some j) (J : Finset β) :
    pack tag (J.image rep) = J := by
  ext j
  rw [mem_pack]
  by_cases hj : j ∈ J
  · have eq : fiber tag (J.image rep) j = {rep j} := by
      ext i
      rw [mem_fiber, mem_singleton]
      constructor
      · rintro ⟨hi, ht⟩
        obtain ⟨u, _, rfl⟩ := mem_image.mp hi
        exact congrArg rep (Option.some.inj ((hRep u).symm.trans ht))
      · rintro rfl
        exact ⟨mem_image.mpr ⟨j, hj, rfl⟩, hRep j⟩
    simp [eq, hj]
  · have eq : fiber tag (J.image rep) j = ∅ := by
      ext i
      rw [mem_fiber]
      refine iff_of_false (fun ⟨hi, ht⟩ => ?_) (notMem_empty _)
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hi
      exact hj (Option.some.inj ((hRep u).symm.trans ht) ▸ hu)
    simp [eq, hj]

private theorem empty_on_reps {tag : α → Option β} {rep : β → α}
    (hRep : ∀ j, tag (rep j) = some j) {J : Finset β} {D : Finset α}
    (hD : D ⊆ J.image rep) (hPack : pack tag D = ∅) : D = ∅ := by
  let K := J.filter fun j => rep j ∈ D
  have hImage : K.image rep = D := by
    ext i
    constructor
    · intro hi
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp hj).2
    · intro hi
      obtain ⟨j, hj, rfl⟩ := mem_image.mp (hD hi)
      exact mem_image.mpr ⟨j, mem_filter.mpr ⟨hj, hi⟩, rfl⟩
  have hK : K = ∅ := (pack_reps rep hRep K).symm.trans (hImage ▸ hPack)
  rw [← hImage, hK, image_empty]

private def extensions (R : Finset (Finset α)) (E X : Finset α) : Finset (Finset α) :=
  let p := fun Y : Finset α => Y \ E = X \ E
  letI : DecidablePred p := fun Y => Classical.propDecidable (p Y)
  R.filter p

private def compatible [DecidableEq (Finset β)] (tag : α → Option β)
    (R : Finset (Finset α)) (E X : Finset α) : Finset (Finset β) :=
  let p := fun v : Finset β => v \ hit tag E = pack tag X \ hit tag E
  letI : DecidablePred p := fun v => Classical.propDecidable (p v)
  (R.image (pack tag)).filter p

private theorem mem_extensions {R : Finset (Finset α)} {E X Y : Finset α} :
    Y ∈ extensions R E X ↔ Y ∈ R ∧ Y \ E = X \ E := by
  simp [extensions]

omit [DecidableEq α] in
private theorem mem_compatible [DecidableEq (Finset β)] {tag : α → Option β}
    {R : Finset (Finset α)} {E X : Finset α} {v : Finset β} :
    v ∈ compatible tag R E X ↔ v ∈ R.image (pack tag) ∧ v \ hit tag E = pack tag X \ hit tag E := by
  simp [compatible]

private theorem erasure_count [DecidableEq (Finset β)] {tag : α → Option β}
    {R : Finset (Finset α)} (onto : ∀ j, ∃ i, tag i = some j)
    (preserves : ∀ Y Z, pack tag Y = pack tag Z → (Y ∈ R ↔ Z ∈ R))
    (E X : Finset α) :
    (extensions R E X).card = 2 ^ (E.card - (hit tag E).card) * (compatible tag R E X).card := by
  classical
  let H := hit tag E
  have representative (j : β) : ∃ i, tag i = some j ∧ (j ∈ H → i ∈ E) := by
    by_cases hj : j ∈ H
    · obtain ⟨i, hi, ht⟩ := mem_hit.mp hj
      exact ⟨i, ht, fun _ => hi⟩
    · obtain ⟨i, ht⟩ := onto j
      exact ⟨i, ht, fun h => (hj h).elim⟩
  choose rep hRep using representative
  have repTag (j : β) := (hRep j).1
  have repInj : Function.Injective rep := by
    intro i j eq
    exact Option.some.inj ((repTag i).symm.trans (congrArg tag eq |>.trans (repTag j)))
  let pivots := H.image rep
  let free := E \ pivots
  have hPivots : pivots ⊆ E := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact (hRep j).2 hj
  have hFree : free ⊆ E := sdiff_subset
  have hCount : (extensions R E X).card = (free.powerset ×ˢ compatible tag R E X).card := by
    apply card_bij (fun Y _ => (Y ∩ free, pack tag Y))
    · intro Y hY
      obtain ⟨hYR, hYx⟩ := mem_extensions.mp hY
      exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
        mem_compatible.mpr ⟨mem_image.mpr ⟨Y, hYR, rfl⟩, pack_outside hYx⟩⟩
    · intro Y hY Z hZ hEq
      have hFreeEq : Y ∩ free = Z ∩ free := congrArg Prod.fst hEq
      have hPackEq : pack tag Y = pack tag Z := congrArg Prod.snd hEq
      have hOutside := (mem_extensions.mp hY).2.trans (mem_extensions.mp hZ).2.symm
      have hDiff : Y ∆ Z ⊆ pivots := by
        intro i hi
        by_contra hn
        have equal : i ∈ Y ↔ i ∈ Z := by
          by_cases hE : i ∈ E
          · have hf : i ∈ free := mem_sdiff.mpr ⟨hE, hn⟩
            have h : i ∈ Y ∩ free ↔ i ∈ Z ∩ free := by rw [hFreeEq]
            simpa [hf] using h
          · have h : i ∈ Y \ E ↔ i ∈ Z \ E := by rw [hOutside]
            simpa [hE] using h
        rcases mem_symmDiff.mp hi with ⟨hy, hnz⟩ | ⟨hz, hny⟩
        · exact hnz (equal.mp hy)
        · exact hny (equal.mpr hz)
      have hPack : pack tag (Y ∆ Z) = ∅ := by
        rw [pack_diff, hPackEq, symmDiff_self]
        rfl
      exact symmDiff_eq_empty.mp (empty_on_reps repTag hDiff hPack)
    · rintro ⟨F, code⟩ hp
      obtain ⟨hF, hCode⟩ := mem_product.mp hp
      have hFsub : F ⊆ free := mem_powerset.mp hF
      obtain ⟨hImage, hCodeOutside⟩ := mem_compatible.mp hCode
      let base := (X \ E) ∪ F
      have hBaseOutside : base \ E = X \ E := by
        ext i
        by_cases hi : i ∈ E
        · simp [base, hi]
        · have hN : i ∉ F := fun h => hi (hFree (hFsub h))
          simp [base, hi, hN]
      let changes := pack tag base ∆ code
      have hChanges : changes ⊆ H := by
        intro j hj
        by_contra hn
        have eq := (pack_outside (tag := tag) hBaseOutside).trans hCodeOutside.symm
        have h : j ∈ pack tag base \ H ↔ j ∈ code \ H := by rw [eq]
        have equal : j ∈ pack tag base ↔ j ∈ code := by simpa [hn] using h
        rcases mem_symmDiff.mp hj with ⟨hb, hnc⟩ | ⟨hc, hnb⟩
        · exact hnc (equal.mp hb)
        · exact hnb (equal.mpr hc)
      let correction := changes.image rep
      have hCorrection : correction ⊆ pivots := image_subset_image hChanges
      let Y := base ∆ correction
      have hYOutside : Y \ E = X \ E := by
        rw [← hBaseOutside]
        ext i
        by_cases hi : i ∈ E
        · simp [hi]
        · have hn : i ∉ correction := fun h => hi (hPivots (hCorrection h))
          simp [Y, mem_symmDiff, hi, hn]
      have hYFree : Y ∩ free = F := by
        ext i
        by_cases hi : i ∈ free
        · have hE := hFree hi
          have hn : i ∉ correction := fun h => (mem_sdiff.mp hi).2 (hCorrection h)
          simp [Y, base, mem_symmDiff, hi, hE, hn]
        · have hN : i ∉ F := fun h => hi (hFsub h)
          simp [hi, hN]
      have hYCode : pack tag Y = code := by
        change pack tag (base ∆ changes.image rep) = code
        rw [pack_diff, pack_reps rep repTag]
        exact symmDiff_symmDiff_cancel_left _ _
      obtain ⟨Z, hZR, hzCode⟩ := mem_image.mp hImage
      have hYR := (preserves Y Z (hYCode.trans hzCode.symm)).mpr hZR
      exact ⟨Y, mem_extensions.mpr ⟨hYR, hYOutside⟩, Prod.ext hYFree hYCode⟩
  rw [hCount, card_product, card_powerset, show free.card = E.card - pivots.card from
    card_sdiff_of_subset hPivots, show pivots.card = H.card from card_image_of_injective _ repInj]

end Erasures

end

end PEqualNP.Outside.L_lib_1558_aux

open PEqualNP.Outside.L_lib_1558_aux

theorem PEqualNP.Outside.L_lib_1558 :
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ∀ (k : Nat) (R : Finset (Finset (Fin k))),
    let W := Finset (Fin k)
    let period := fun (D : W) => ∀ X : W, X ∈ R ↔ ((X \ D) ∪ (D \ X)) ∈ R
    let pack := fun {a : Nat} (tag : Fin k → Option (Fin a)) (X : W) =>
      Finset.univ.filter (fun j : Fin a => (X.filter (fun i => tag i = some j)).card % 2 = 1)
    ∃ (h : Nat) (tag : Fin k → Option (Fin h)),
      (∀ j, ∃ i, tag i = some j) ∧
      (∀ i, tag i = none ↔ period {i}) ∧
      (∀ i j, i ≠ j → (tag i = tag j ↔ period {i,j})) ∧
      (∀ (a : Nat) (other : Fin k → Option (Fin a)),
        (∀ X Y : W, pack other X = pack other Y → (X ∈ R ↔ Y ∈ R)) → h ≤ a) ∧
      ∀ E X : W,
        let hit := Finset.univ.filter (fun j : Fin h => ∃ i ∈ E, tag i = some j)
        (R.filter (fun Y => Y \ E = X \ E)).card =
          2^(E.card-hit.card) *
            ((R.image (pack tag)).filter (fun v => v \ hit = pack tag X \ hit)).card := by
  dsimp only
  intro k R
  letI : DecidableEq (Fin k) := fun i j => Classical.propDecidable (i = j)
  obtain ⟨h, tag, onto, ignored, sameTag⟩ := has_tag R
  letI : DecidableEq (Fin h) := fun i j => Classical.propDecidable (i = j)
  letI : DecidableEq (Finset (Fin h)) := fun X Y => Classical.propDecidable (X = Y)
  refine ⟨h, tag, onto, ignored, ?_, ?_, ?_⟩
  · intro i j ne
    have eq := sameTag i j
    unfold same at eq
    rwa [singles_diff ne] at eq
  · intro a other reports
    exact least_reports tag onto ignored sameTag other reports
  · intro E X
    exact erasure_count onto (fun _ _ => pack_preserves ignored sameTag) E X
