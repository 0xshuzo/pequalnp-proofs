import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_457_aux

section S234
namespace C234_aux

open scoped Affine BigOperators

private theorem blocksCardOfPairs {α : Type*} [Fintype α]
    (F : Finset (Finset α)) {q : ℕ}
    (hsize : ∀ A ∈ F, A.card = q)
    (hpair : ∀ x y : α, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A)
    (hq : 0 < q * (q - 1)) :
    F.card = Fintype.card α * (Fintype.card α - 1) / (q * (q - 1)) := by
  classical
  have hd : (F : Set (Finset α)).PairwiseDisjoint Finset.offDiag := by
    intro A hA B hB hne
    apply Finset.disjoint_left.mpr
    intro p hpA hpB
    obtain ⟨hxA, hyA, hxy⟩ := Finset.mem_offDiag.mp hpA
    obtain ⟨hxB, hyB, _⟩ := Finset.mem_offDiag.mp hpB
    obtain ⟨C, _, hC⟩ := hpair p.1 p.2 hxy
    exact hne ((hC A ⟨hA, hxA, hyA⟩).trans (hC B ⟨hB, hxB, hyB⟩).symm)
  have hu : F.biUnion Finset.offDiag = (Finset.univ : Finset α).offDiag := by
    ext p
    constructor
    · intro hp
      obtain ⟨A, _, hpA⟩ := Finset.mem_biUnion.mp hp
      exact Finset.offDiag_mono (Finset.subset_univ A) hpA
    · intro hp
      have hxy := (Finset.mem_offDiag.mp hp).2.2
      obtain ⟨A, ⟨hA, hxA, hyA⟩, _⟩ := hpair p.1 p.2 hxy
      exact Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_offDiag.mpr ⟨hxA, hyA, hxy⟩⟩
  have hc : F.card * (q * (q - 1)) = Fintype.card α * (Fintype.card α - 1) := calc
    F.card * (q * (q - 1)) = ∑ A ∈ F, A.offDiag.card := by
      symm
      apply Finset.sum_const_nat
      intro A hA
      rw [Finset.offDiag_card, hsize A hA, Nat.mul_sub, Nat.mul_one]
    _ = (F.biUnion Finset.offDiag).card := (Finset.card_biUnion hd).symm
    _ = Fintype.card α * (Fintype.card α - 1) := by
      rw [hu, Finset.offDiag_card, Finset.card_univ, Nat.mul_sub, Nat.mul_one]
  rw [← hc, Nat.mul_comm F.card, Nat.mul_div_cancel_left _ hq]

theorem affineBlocks (q d : ℕ) (hp : Nat.Prime q) :
    ∃ F : Finset (Finset (Fin (q ^ d))),
      (∀ A ∈ F, A.card = q) ∧
      (∀ x y : Fin (q ^ d), x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A) ∧
      F.card = q ^ d * (q ^ d - 1) / (q * (q - 1)) := by
  classical
  letI : Fact (Nat.Prime q) := ⟨hp⟩
  letI : NeZero q := ⟨hp.ne_zero⟩
  let e : (Fin d → ZMod q) ≃ Fin (q ^ d) :=
    Fintype.equivFinOfCardEq (by simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card])
  let B (x y : Fin (q ^ d)) : Finset (Fin (q ^ d)) :=
    Finset.univ.image fun a : ZMod q => e (AffineMap.lineMap (e.symm x) (e.symm y) a)
  have hBmem {x y z : Fin (q ^ d)} :
      z ∈ B x y ↔ e.symm z ∈ line[ZMod q, e.symm x, e.symm y] := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · intro hz
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hz
      refine ⟨a, e.injective ?_⟩
      simpa only [Equiv.apply_symm_apply] using ha
    · rintro ⟨a, ha⟩
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, by rw [ha, Equiv.apply_symm_apply]⟩
  let F : Finset (Finset (Fin (q ^ d))) :=
    (Finset.univ : Finset (Fin (q ^ d))).offDiag.image fun p => B p.1 p.2
  have hsize : ∀ A ∈ F, A.card = q := by
    intro A hA
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hA
    have hn : x ≠ y := (Finset.mem_offDiag.mp hxy).2.2
    have hi : Function.Injective (fun a : ZMod q =>
        e (AffineMap.lineMap (e.symm x) (e.symm y) a)) :=
      e.injective.comp (AffineMap.lineMap_injective (ZMod q)
        (show e.symm x ≠ e.symm y from fun he => hn (e.symm.injective he)))
    simpa only [B, Finset.card_univ, ZMod.card] using
      (Finset.card_image_of_injective (Finset.univ : Finset (ZMod q)) hi)
  have hpair : ∀ x y : Fin (q ^ d), x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A := by
    intro x y hxy
    refine ⟨B x y, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact Finset.mem_image.mpr ⟨(x, y),
        Finset.mem_offDiag.mpr ⟨Finset.mem_univ x, Finset.mem_univ y, hxy⟩, rfl⟩
    · exact hBmem.mpr (left_mem_affineSpan_pair _ _ _)
    · exact hBmem.mpr (right_mem_affineSpan_pair _ _ _)
    · rintro A ⟨hA, hxA, hyA⟩
      obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_image.mp hA
      have hline := affineSpan_pair_eq_of_mem_of_mem_of_ne (hBmem.mp hxA) (hBmem.mp hyA)
        (show e.symm x ≠ e.symm y from fun he => hxy (e.symm.injective he))
      ext z
      simp only [hBmem, hline]
  refine ⟨F, hsize, hpair, ?_⟩
  simpa only [Fintype.card_fin] using
    blocksCardOfPairs F hsize hpair (Nat.mul_pos hp.pos (Nat.sub_pos_of_lt hp.one_lt))

private def selectionRow {α : Type*} {L m : ℕ}
    (e : Fin L × Fin m ↪ α) (c : Fin L → Fin m) : Fin L ↪ α :=
  ⟨fun i => e (i, c i), fun _ _ h => congrArg Prod.fst (e.injective h)⟩

private def selectionSet {α : Type*} {L m : ℕ}
    (e : Fin L × Fin m ↪ α) (c : Fin L → Fin m) : Finset α :=
  Finset.univ.map (selectionRow e c)

private noncomputable def selectionBad {α : Type*} [DecidableEq α] {L m : ℕ}
    (e : Fin L × Fin m ↪ α) (A : Finset α) : Finset (Fin L → Fin m) := by
  classical
  exact Finset.univ.filter (fun c => A ⊆ selectionSet e c)

private theorem mem_selectionBad {α : Type*} [DecidableEq α] {L m : ℕ}
    (e : Fin L × Fin m ↪ α) (A : Finset α) (c : Fin L → Fin m) :
    c ∈ selectionBad e A ↔ A ⊆ selectionSet e c := by
  simp only [selectionBad, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem selectionBad_card_mul {α : Type*} [DecidableEq α] {L m : ℕ}
    (e : Fin L × Fin m ↪ α) (hm : 1 ≤ m) (A : Finset α) (k : ℕ) (hk : k ≤ A.card) :
    (selectionBad e A).card * m ^ k ≤ m ^ L := by
  classical
  let E := selectionBad e A
  change E.card * m ^ k ≤ m ^ L
  by_cases hE : E.Nonempty
  · obtain ⟨c₀, hc₀⟩ := hE
    let D : Finset (Fin L) := Finset.univ.filter (fun i => e (i, c₀ i) ∈ A)
    have hmap : D.map (selectionRow e c₀) = A := by
      ext a
      constructor
      · intro ha
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
        exact (Finset.mem_filter.mp hi).2
      · intro ha
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ((mem_selectionBad e A c₀).mp hc₀ ha)
        exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, ha⟩, rfl⟩
    have hD : D.card = A.card :=
      (Finset.card_map (selectionRow e c₀)).symm.trans (congrArg Finset.card hmap)
    have hfixed (c : ↥E) (i : Fin L) (hi : i ∈ D) : c.val i = c₀ i := by
      have ha : e (i, c₀ i) ∈ A := (Finset.mem_filter.mp hi).2
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp ((mem_selectionBad e A c.val).mp c.property ha)
      have heq : (j, c.val j) = (i, c₀ i) := e.injective hj
      have hij : j = i := congrArg Prod.fst heq
      subst j
      exact congrArg Prod.snd heq
    let encode : ↥E × (↥D → Fin m) → (Fin L → Fin m) :=
      fun p i => if hi : i ∈ D then p.2 ⟨i, hi⟩ else p.1.val i
    have hinj : Function.Injective encode := by
      intro p q hpq
      apply Prod.ext
      · apply Subtype.ext
        funext i
        by_cases hi : i ∈ D
        · exact (hfixed p.1 i hi).trans (hfixed q.1 i hi).symm
        · simpa only [encode, dite_eq_right hi] using congrFun hpq i
      · funext i
        simpa only [encode, dite_eq_left i.property] using congrFun hpq i.val
    have hcard := Fintype.card_le_of_injective encode hinj
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_fin] at hcard
    have hkD : k ≤ D.card := by simpa only [hD] using hk
    exact (Nat.mul_le_mul_left _ (pow_le_pow_right' hm hkD)).trans hcard
  · have hzero : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
    simp [hzero]

private theorem selectionFamilyBound {α : Type*} [DecidableEq α] {L m : ℕ}
    (e : Fin L × Fin m ↪ α) (hm : 1 ≤ m) (C : Finset (Finset α)) (k : ℕ)
    (hc : 4 * C.card < m ^ k) (hk : ∀ A ∈ C, k ≤ A.card) :
    4 * (C.biUnion (selectionBad e)).card < m ^ L := by
  let B := C.biUnion (selectionBad e)
  change 4 * B.card < m ^ L
  have hcard : B.card * m ^ k ≤ C.card * m ^ L := calc
    B.card * m ^ k ≤ (∑ A ∈ C, (selectionBad e A).card) * m ^ k :=
      Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ A ∈ C, (selectionBad e A).card * m ^ k := Finset.sum_mul _ _ _
    _ ≤ ∑ _A ∈ C, m ^ L := Finset.sum_le_sum fun A hA =>
      selectionBad_card_mul e hm A k (hk A hA)
    _ = C.card * m ^ L := by simp
  by_contra! h
  have hle : m ^ L * m ^ k ≤ (4 * C.card) * m ^ L := calc
    m ^ L * m ^ k ≤ (4 * B.card) * m ^ k := Nat.mul_le_mul_right _ h
    _ = 4 * (B.card * m ^ k) := Nat.mul_assoc _ _ _
    _ ≤ 4 * (C.card * m ^ L) := Nat.mul_le_mul_left _ hcard
    _ = (4 * C.card) * m ^ L := (Nat.mul_assoc _ _ _).symm
  have hmpos : 0 < m := by omega
  have hlt : (4 * C.card) * m ^ L < m ^ k * m ^ L :=
    mul_lt_mul_of_pos_right hc (pow_pos hmpos L)
  rw [Nat.mul_comm (m ^ L) (m ^ k)] at hle
  exact (not_lt_of_ge hle) hlt

theorem randomSelection {α : Type*} [DecidableEq α] (F : Finset α) (L m : ℕ)
    (hm : 2 ≤ m) (hL : 2 * m * L ≤ F.card) (_hN : 16 * m < F.card)
    (C₁ C₂ C₃ : Finset (Finset α)) (k₁ k₂ k₃ : ℕ)
    (hc₁ : 4 * C₁.card < m ^ k₁) (hc₂ : 4 * C₂.card < m ^ k₂)
    (hc₃ : 4 * C₃.card < m ^ k₃)
    (hk₁ : ∀ A ∈ C₁, A ⊆ F ∧ k₁ ≤ A.card)
    (hk₂ : ∀ A ∈ C₂, A ⊆ F ∧ k₂ ≤ A.card)
    (hk₃ : ∀ A ∈ C₃, A ⊆ F ∧ k₃ ≤ A.card) :
    ∃ R : Finset α, R ⊆ F ∧ L ≤ R.card ∧ (∀ A ∈ C₁, ¬ A ⊆ R) ∧
      (∀ A ∈ C₂, ¬ A ⊆ R) ∧ (∀ A ∈ C₃, ¬ A ⊆ R) := by
  have hP : L * m ≤ F.card := calc
    L * m = m * L := Nat.mul_comm _ _
    _ ≤ 2 * (m * L) := by omega
    _ = 2 * m * L := (Nat.mul_assoc _ _ _).symm
    _ ≤ F.card := hL
  let toF : Fin L × Fin m ↪ ↥F :=
    (finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hP)).trans F.equivFin.symm.toEmbedding
  let e : Fin L × Fin m ↪ α :=
    ⟨fun p => (toF p).val, fun _ _ h => toF.injective (Subtype.ext h)⟩
  let B₁ := C₁.biUnion (selectionBad e)
  let B₂ := C₂.biUnion (selectionBad e)
  let B₃ := C₃.biUnion (selectionBad e)
  let B := (B₁ ∪ B₂) ∪ B₃
  have hm' : 1 ≤ m := by omega
  have h₁ : 4 * B₁.card < m ^ L := selectionFamilyBound e hm' C₁ k₁ hc₁ fun A hA => (hk₁ A hA).2
  have h₂ : 4 * B₂.card < m ^ L := selectionFamilyBound e hm' C₂ k₂ hc₂ fun A hA => (hk₂ A hA).2
  have h₃ : 4 * B₃.card < m ^ L := selectionFamilyBound e hm' C₃ k₃ hc₃ fun A hA => (hk₃ A hA).2
  have hB : B.card ≤ B₁.card + B₂.card + B₃.card :=
    (Finset.card_union_le (B₁ ∪ B₂) B₃).trans
      (Nat.add_le_add_right (Finset.card_union_le B₁ B₂) _)
  have hlt : B.card < (Finset.univ : Finset (Fin L → Fin m)).card := by
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    omega
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have avoid (C : Finset (Finset α)) (hC : c ∉ C.biUnion (selectionBad e)) :
      ∀ A ∈ C, ¬ A ⊆ selectionSet e c := by
    intro A hA h
    exact hC (Finset.mem_biUnion.mpr ⟨A, hA, (mem_selectionBad e A c).mpr h⟩)
  refine ⟨selectionSet e c, ?_, ?_, avoid C₁ ?_, avoid C₂ ?_, avoid C₃ ?_⟩
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
    exact (toF (i, c i)).property
  · simp only [selectionSet, Finset.card_map, Finset.card_univ, Fintype.card_fin, le_refl]
  · intro h
    exact hc (Finset.mem_union_left B₃ (Finset.mem_union_left B₂ h))
  · intro h
    exact hc (Finset.mem_union_left B₃ (Finset.mem_union_right B₁ h))
  · intro h
    exact hc (Finset.mem_union_right (B₁ ∪ B₂) h)

open Finset

noncomputable def pairBlock {V : Type} [DecidableEq V] {F : Finset (Finset V)}
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A) (x y : V) : Finset V :=
  if h : x ≠ y then (hF x y h).exists.choose else ∅

lemma pairBlock_spec {V : Type} [DecidableEq V] {F : Finset (Finset V)}
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A)
    {x y : V} (h : x ≠ y) : pairBlock hF x y ∈ F ∧ x ∈ pairBlock hF x y ∧
      y ∈ pairBlock hF x y := by
  simpa only [pairBlock, dite_eq_left h] using (hF x y h).exists.choose_spec

lemma pairBlock_eq {V : Type} [DecidableEq V] {F : Finset (Finset V)}
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A)
    {x y : V} (h : x ≠ y) {A : Finset V} (hA : A ∈ F) (hx : x ∈ A) (hy : y ∈ A) :
    pairBlock hF x y = A := by
  obtain ⟨B, _, hB⟩ := hF x y h
  exact (hB _ (pairBlock_spec hF h)).trans (hB _ ⟨hA, hx, hy⟩).symm

lemma blocks_through_card {V : Type} [Fintype V] [DecidableEq V]
    {F : Finset (Finset V)} {q : ℕ} (hq : 2 ≤ q)
    (hc : ∀ A ∈ F, (A : Finset V).card = q)
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A) (x : V) :
    (F.filter (x ∈ ·)).card = (Fintype.card V - 1) / (q - 1) := by
  classical
  let G := F.filter (x ∈ ·)
  have hdisj : (G : Set (Finset V)).PairwiseDisjoint (fun A => A.erase x) := by
    intro A hA B hB hne
    apply Finset.disjoint_left.mpr
    intro y hyA hyB
    obtain ⟨hyx, hyA⟩ := Finset.mem_erase.mp hyA
    obtain ⟨_, hyB⟩ := Finset.mem_erase.mp hyB
    obtain ⟨hAF, hxA⟩ := Finset.mem_filter.mp hA
    obtain ⟨hBF, hxB⟩ := Finset.mem_filter.mp hB
    exact hne ((pairBlock_eq hF hyx.symm hAF hxA hyA).symm.trans
      (pairBlock_eq hF hyx.symm hBF hxB hyB))
  have heq : G.biUnion (fun A => A.erase x) = Finset.univ.erase x := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨A, _, hyx, _⟩
      exact hyx
    · intro hyx
      have hs := pairBlock_spec hF hyx.symm
      exact ⟨pairBlock hF x y, Finset.mem_filter.mpr ⟨hs.1, hs.2.1⟩, hyx, hs.2.2⟩
  have hsum := Finset.card_biUnion hdisj
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ] at hsum
  have hone (A) (hA : A ∈ G) : (A.erase x).card = q - 1 := by
    obtain ⟨hAF, hxA⟩ := Finset.mem_filter.mp hA
    rw [Finset.card_erase_of_mem hxA, hc A hAF]
  rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul] at hsum
  change G.card = _
  rw [hsum, Nat.mul_div_cancel _ (by omega : 0 < q - 1)]
  simp

lemma card_biUnion_bound {α β : Type} [DecidableEq β] (I : Finset α) (K : α → Finset β)
    (k : ℕ) (h : ∀ i ∈ I, (K i).card ≤ k) : (I.biUnion K).card ≤ I.card * k := by
  calc
    _ ≤ ∑ i ∈ I, (K i).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ I, k := Finset.sum_le_sum h
    _ = _ := by simp

lemma pairBlock_image_card {V : Type} [DecidableEq V] {F : Finset (Finset V)}
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A)
    {x : V} {A T : Finset V} (hA : A ∈ F) (hxA : x ∉ A) (hT : T ⊆ A) :
    (T.image (pairBlock hF x)).card = T.card := by
  apply Finset.card_image_of_injOn
  intro z hzt w hwt he
  by_contra hne
  have hzA := hT hzt
  have hwA := hT hwt
  have hxz : x ≠ z := fun h => hxA (h.symm ▸ hzA)
  have hxw : x ≠ w := fun h => hxA (h.symm ▸ hwA)
  have hz := pairBlock_spec hF hxz
  have hw := pairBlock_spec hF hxw
  have he' := (pairBlock_eq hF hne hz.1 hz.2.2 (he.symm ▸ hw.2.2)).symm.trans
    (pairBlock_eq hF hne hA hzA hwA)
  exact hxA (he' ▸ hz.2.1)

lemma pairBlock_images_disjoint {V : Type} [DecidableEq V] {F : Finset (Finset V)}
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A)
    {x y : V} {T : Finset V} (hxy : x ≠ y)
    (hT : ∀ z ∈ T, z ∉ pairBlock hF x y) :
    Disjoint (T.image (pairBlock hF x)) (T.image (pairBlock hF y)) := by
  have hxy' := pairBlock_spec hF hxy
  refine Finset.disjoint_left.mpr ?_
  intro A hxA hyA
  obtain ⟨z, hzT, rfl⟩ := Finset.mem_image.mp hxA
  obtain ⟨w, hwT, he⟩ := Finset.mem_image.mp hyA
  have hxz : x ≠ z := fun h => hT z hzT (h ▸ hxy'.2.1)
  have hyw : y ≠ w := fun h => hT w hwT (h ▸ hxy'.2.2)
  have hz := pairBlock_spec hF hxz
  have hw := pairBlock_spec hF hyw
  have he' := pairBlock_eq hF hxy hz.1 hz.2.1 (he ▸ hw.2.1)
  exact hT z hzT (he'.symm ▸ hz.2.2)

noncomputable def throughCerts {V : Type} [Fintype V] [DecidableEq V]
    {F : Finset (Finset V)}
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A) (r : ℕ) :
    Finset (Finset (Finset V)) :=
  Finset.univ.biUnion fun x : V =>
    Finset.univ.biUnion fun y : V =>
      (F.filter (x ∈ ·)).biUnion fun A =>
        ((A.powersetCard r).filter (fun _ => x ≠ y ∧ y ∉ A)).image fun T =>
          T.image (pairBlock hF y)

noncomputable def awayCerts {V : Type} [Fintype V] [DecidableEq V]
    {F : Finset (Finset V)}
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A) (t : ℕ) :
    Finset (Finset (Finset V)) := by
  classical
  exact Finset.univ.biUnion fun x : V =>
    Finset.univ.biUnion fun y : V =>
      F.biUnion fun A =>
        ((A.powersetCard t).filter fun T =>
          x ≠ y ∧ x ∉ A ∧ y ∉ A ∧ ∀ z ∈ T, z ∉ pairBlock hF x y).image fun T =>
            T.image (pairBlock hF x) ∪ T.image (pairBlock hF y)

def coveredBlocks {V : Type} [DecidableEq V] (F : Finset (Finset V))
    (x y : V) (S : Finset V) : Finset (Finset V) :=
  F.filter fun A => x ∉ A ∧ y ∉ A ∧ 2 ≤ (S ∩ A).card

def manyCerts {V : Type} [Fintype V] [DecidableEq V] (F : Finset (Finset V)) (s M : ℕ) :
    Finset (Finset (Finset V)) :=
  Finset.univ.biUnion fun x : V =>
    Finset.univ.biUnion fun y : V =>
      (((Finset.univ : Finset V).powersetCard s).filter
        fun S => M ≤ (coveredBlocks F x y S).card).image (coveredBlocks F x y)

lemma throughCerts_card {V : Type} [Fintype V] [DecidableEq V]
    {F : Finset (Finset V)} {q r : ℕ}
    (hq : 2 ≤ q) (hc : ∀ A ∈ F, (A : Finset V).card = q)
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A) :
    (throughCerts hF r).card ≤ (Fintype.card V)^2 *
      ((Fintype.card V - 1) / (q - 1)) * q.choose r := by
  classical
  unfold throughCerts
  rw [pow_two, mul_assoc, mul_assoc]
  rw [← Finset.card_univ (α := V)]
  apply card_biUnion_bound
  intro x _
  apply card_biUnion_bound
  intro y _
  change _ ≤ ((Fintype.card V - 1) / (q - 1)) * q.choose r
  rw [← blocks_through_card hq hc hF x]
  apply card_biUnion_bound
  intro A hA
  refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
  rw [Finset.card_powersetCard, hc A (Finset.mem_filter.mp hA).1]

lemma awayCerts_card {V : Type} [Fintype V] [DecidableEq V]
    {F : Finset (Finset V)} {q t : ℕ}
    (hc : ∀ A ∈ F, (A : Finset V).card = q)
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A) :
    (awayCerts hF t).card ≤ (Fintype.card V)^2 * F.card * q.choose t := by
  classical
  unfold awayCerts
  rw [pow_two, mul_assoc, mul_assoc]
  rw [← Finset.card_univ (α := V)]
  apply card_biUnion_bound
  intro x _
  apply card_biUnion_bound
  intro y _
  apply card_biUnion_bound
  intro A hA
  refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
  rw [Finset.card_powersetCard, hc A hA]

lemma manyCerts_card {V : Type} [Fintype V] [DecidableEq V]
    (F : Finset (Finset V)) (s M : ℕ) :
    (manyCerts F s M).card ≤ (Fintype.card V)^2 * (Fintype.card V).choose s := by
  unfold manyCerts
  rw [pow_two, mul_assoc, ← Finset.card_univ (α := V)]
  apply card_biUnion_bound
  intro x _
  apply card_biUnion_bound
  intro y _
  exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq
    (Finset.card_powersetCard _ _))

lemma throughCerts_spec {V : Type} [Fintype V] [DecidableEq V]
    {F : Finset (Finset V)}
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A) (r : ℕ) :
    ∀ K ∈ throughCerts hF r, K ⊆ F ∧ r ≤ K.card := by
  intro K hK
  obtain ⟨x, _, h⟩ := Finset.mem_biUnion.mp hK
  obtain ⟨y, _, h⟩ := Finset.mem_biUnion.mp h
  obtain ⟨A, hA, h⟩ := Finset.mem_biUnion.mp h
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hTF, _, hyA⟩ := Finset.mem_filter.mp hT
  obtain ⟨hTA, hTr⟩ := Finset.mem_powersetCard.mp hTF
  refine ⟨?_, ((pairBlock_image_card hF (Finset.mem_filter.mp hA).1 hyA hTA).trans hTr).ge⟩
  intro B hB
  obtain ⟨z, hzT, rfl⟩ := Finset.mem_image.mp hB
  exact (pairBlock_spec hF (show y ≠ z from fun e => hyA (e.symm ▸ hTA hzT))).1

lemma awayCerts_spec {V : Type} [Fintype V] [DecidableEq V]
    {F : Finset (Finset V)}
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A) (t : ℕ) :
    ∀ K ∈ awayCerts hF t, K ⊆ F ∧ 2*t ≤ K.card := by
  classical
  intro K hK
  obtain ⟨x, _, h⟩ := Finset.mem_biUnion.mp hK
  obtain ⟨y, _, h⟩ := Finset.mem_biUnion.mp h
  obtain ⟨A, hA, h⟩ := Finset.mem_biUnion.mp h
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hTF, hxy, hxA, hyA, hout⟩ := Finset.mem_filter.mp hT
  obtain ⟨hTA, hTt⟩ := Finset.mem_powersetCard.mp hTF
  constructor
  · intro B hB
    rcases Finset.mem_union.mp hB with hB | hB
    · obtain ⟨z, hzT, rfl⟩ := Finset.mem_image.mp hB
      exact (pairBlock_spec hF (show x ≠ z from fun e => hxA (e.symm ▸ hTA hzT))).1
    · obtain ⟨z, hzT, rfl⟩ := Finset.mem_image.mp hB
      exact (pairBlock_spec hF (show y ≠ z from fun e => hyA (e.symm ▸ hTA hzT))).1
  · rw [Finset.card_union_of_disjoint (pairBlock_images_disjoint hF hxy hout),
      pairBlock_image_card hF hA hxA hTA, pairBlock_image_card hF hA hyA hTA, hTt]
    omega

lemma manyCerts_spec {V : Type} [Fintype V] [DecidableEq V]
    (F : Finset (Finset V)) (s M : ℕ) :
    ∀ K ∈ manyCerts F s M, K ⊆ F ∧ M ≤ K.card := by
  intro K hK
  obtain ⟨x, _, h⟩ := Finset.mem_biUnion.mp hK
  obtain ⟨y, _, h⟩ := Finset.mem_biUnion.mp h
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp h
  exact ⟨Finset.filter_subset _ _, (Finset.mem_filter.mp hS).2⟩

lemma noThrough {V : Type} [Fintype V] [DecidableEq V]
    {F R : Finset (Finset V)} {r : ℕ}
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A)
    (hR : ∀ K ∈ throughCerts hF r, ¬ K ⊆ R)
    {x y : V} (hxy : x ≠ y) {S A : Finset V}
    (hout : ∀ z ∈ S, z ∉ pairBlock hF x y)
    (hy : ∀ z ∈ S, pairBlock hF y z ∈ R)
    (hA : A ∈ F) (hxA : x ∈ A) (hr : 1 ≤ r) :
    (S ∩ A).card ≤ r-1 := by
  by_contra hbad
  have hrA : r ≤ (S ∩ A).card := by omega
  obtain ⟨T, hT, hTr⟩ := Finset.exists_subset_card_eq hrA
  have hTA : T ⊆ A := fun z hz => (Finset.mem_inter.mp (hT hz)).2
  have hTS : T ⊆ S := fun z hz => (Finset.mem_inter.mp (hT hz)).1
  have hyA : y ∉ A := by
    intro hyA
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
    exact hout z (hTS hz) ((pairBlock_eq hF hxy hA hxA hyA).symm ▸ hTA hz)
  apply hR (T.image (pairBlock hF y))
  · unfold throughCerts
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x,
      Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ y,
        Finset.mem_biUnion.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hxA⟩,
          Finset.mem_image.mpr ⟨T, Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨hTA, hTr⟩, hxy, hyA⟩, rfl⟩⟩⟩⟩
  · intro B hB
    obtain ⟨z, hzT, rfl⟩ := Finset.mem_image.mp hB
    exact hy z (hTS hzT)

lemma noAway {V : Type} [Fintype V] [DecidableEq V]
    {F R : Finset (Finset V)} {t : ℕ}
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A)
    (hR : ∀ K ∈ awayCerts hF t, ¬ K ⊆ R)
    {x y : V} (hxy : x ≠ y) {S A : Finset V}
    (hout : ∀ z ∈ S, z ∉ pairBlock hF x y)
    (hx : ∀ z ∈ S, pairBlock hF x z ∈ R)
    (hy : ∀ z ∈ S, pairBlock hF y z ∈ R)
    (hA : A ∈ F) (hxA : x ∉ A) (hyA : y ∉ A) (ht : 1 ≤ t) :
    (S ∩ A).card ≤ t-1 := by
  classical
  by_contra hbad
  have htA : t ≤ (S ∩ A).card := by omega
  obtain ⟨T, hT, hTt⟩ := Finset.exists_subset_card_eq htA
  have hTA : T ⊆ A := fun z hz => (Finset.mem_inter.mp (hT hz)).2
  have hTS : T ⊆ S := fun z hz => (Finset.mem_inter.mp (hT hz)).1
  apply hR (T.image (pairBlock hF x) ∪ T.image (pairBlock hF y))
  · unfold awayCerts
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x,
      Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ y,
        Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_image.mpr
          ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hTA, hTt⟩,
            hxy, hxA, hyA, fun z hz => hout z (hTS hz)⟩, rfl⟩⟩⟩⟩
  · intro B hB
    rcases Finset.mem_union.mp hB with hB | hB
    · obtain ⟨z, hzT, rfl⟩ := Finset.mem_image.mp hB
      exact hx z (hTS hzT)
    · obtain ⟨z, hzT, rfl⟩ := Finset.mem_image.mp hB
      exact hy z (hTS hzT)

lemma triangular_double (n : ℕ) : 2 * (n * (n-1) / 2) = n * (n-1) := by
  have hd : 2 ∣ n * (n-1) := by
    by_cases h : n % 2 = 0
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero
        (show (n-1) % 2 = 0 by omega)) _
  rw [Nat.mul_comm, Nat.div_mul_cancel hd]

set_option maxHeartbeats 800000 in
lemma noObstruction {V : Type} [Fintype V] [DecidableEq V]
    {F R : Finset (Finset V)} {r t s M : ℕ}
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A)
    (hr : 2 ≤ r) (ht : 3 ≤ t) (hM : 1 ≤ M)
    (hgap : M * ((t-1)*(t-2)/2) ≤ s*(s-1)/2 - s*(r-1))
    (hR₁ : ∀ K ∈ throughCerts hF r, ¬ K ⊆ R)
    (hR₂ : ∀ K ∈ awayCerts hF t, ¬ K ⊆ R)
    (hR₃ : ∀ K ∈ manyCerts F s M, ¬ K ⊆ R)
    {x y : V} (hxy : x ≠ y) {S : Finset V} (hS : S.card = s)
    (hout : ∀ z ∈ S, z ∉ pairBlock hF x y)
    (hx : ∀ z ∈ S, pairBlock hF x z ∈ R)
    (hy : ∀ z ∈ S, pairBlock hF y z ∈ R)
    (hp : ∀ z ∈ S, ∀ w ∈ S, z ≠ w → pairBlock hF z w ∈ R) : False := by
  classical
  let H := coveredBlocks F x y S
  let through (z : V) := ({z} : Finset V) ×ˢ
    ((S ∩ pairBlock hF x z) ∪ (S ∩ pairBlock hF y z))
  let away (A : Finset V) := (S ∩ A).offDiag
  have hxy' := pairBlock_spec hF hxy
  have hyx' : pairBlock hF y x = pairBlock hF x y :=
    pairBlock_eq hF hxy.symm hxy'.1 hxy'.2.2 hxy'.2.1
  have hthrough : (S.biUnion through).card ≤ s * (2*(r-1)) := by
    rw [← hS]
    apply card_biUnion_bound
    intro z hz
    have hxz := pairBlock_spec hF
      (show x ≠ z from fun e => hout z hz (e ▸ hxy'.2.1))
    have hyz := pairBlock_spec hF
      (show y ≠ z from fun e => hout z hz (e ▸ hxy'.2.2))
    have h1 := noThrough hF hR₁ hxy hout hy hxz.1 hxz.2.1 (by omega)
    have h2 := noThrough hF hR₁ hxy.symm (by simpa only [hyx'] using hout)
      hx hyz.1 hyz.2.1 (by omega)
    simp only [through, Finset.card_product, Finset.card_singleton, one_mul]
    exact (Finset.card_union_le _ _).trans (by omega)
  have haway : (H.biUnion away).card ≤ H.card * ((t-1)*(t-2)) := by
    apply card_biUnion_bound
    intro A hA
    obtain ⟨hAF, hxA, hyA, _⟩ := Finset.mem_filter.mp hA
    have ha := noAway hF hR₂ hxy hout hx hy hAF hxA hyA (by omega)
    rw [show (t-2) = (t-1)-1 by omega]
    simpa only [away, Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one] using
      Nat.mul_le_mul ha (Nat.sub_le_sub_right ha 1)
  have hcover : S.offDiag ⊆ S.biUnion through ∪ H.biUnion away := by
    rintro ⟨z, w⟩ hzw
    obtain ⟨hz, hw, hne⟩ := Finset.mem_offDiag.mp hzw
    have hA := pairBlock_spec hF hne
    by_cases hAx : x ∈ pairBlock hF z w
    · have hxz : x ≠ z := fun e => hout z hz (e ▸ hxy'.2.1)
      have he := pairBlock_eq hF hxz hA.1 hAx hA.2.1
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨z, hz,
        Finset.mem_product.mpr ⟨Finset.mem_singleton_self z,
          Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hw, he.symm ▸ hA.2.2⟩))⟩⟩))
    by_cases hAy : y ∈ pairBlock hF z w
    · have hyz : y ≠ z := fun e => hout z hz (e ▸ hxy'.2.2)
      have he := pairBlock_eq hF hyz hA.1 hAy hA.2.1
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨z, hz,
        Finset.mem_product.mpr ⟨Finset.mem_singleton_self z,
          Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hw, he.symm ▸ hA.2.2⟩))⟩⟩))
    have hz' := Finset.mem_inter.mpr ⟨hz, hA.2.1⟩
    have hw' := Finset.mem_inter.mpr ⟨hw, hA.2.2⟩
    have h2 := Finset.one_lt_card.mpr ⟨z, hz', w, hw', hne⟩
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨pairBlock hF z w,
      Finset.mem_filter.mpr ⟨hA.1, hAx, hAy, h2⟩, Finset.mem_offDiag.mpr ⟨hz', hw', hne⟩⟩))
  have hcount : s*(s-1) ≤ s*(2*(r-1)) + H.card*((t-1)*(t-2)) := by
    have hc := (Finset.card_le_card hcover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add hthrough haway))
    simpa only [Finset.offDiag_card, hS, Nat.mul_sub_left_distrib, Nat.mul_one] using hc
  let D := (t-1)*(t-2)/2
  have hD : 0 < D := by
    have h := Nat.mul_le_mul (show 2 ≤ t-1 by omega) (show 1 ≤ t-2 by omega)
    change 0 < (t-1)*(t-2)/2
    omega
  have hpos : 0 < M*D := Nat.mul_pos (by omega) hD
  change M*D ≤ _ at hgap
  have hs2 := (triangular_double s).symm
  have ht2 : (t-1)*(t-2) = 2*D := by
    simpa only [show t-1-1 = t-2 by omega, D] using (triangular_double (t-1)).symm
  rw [hs2, ht2, ← mul_left_comm 2 s, ← mul_left_comm 2 H.card] at hcount
  have hMH : M ≤ H.card := by
    have hmul : M*D ≤ H.card*D := by omega
    exact Nat.le_of_mul_le_mul_right hmul hD
  have hHR : H ⊆ R := by
    intro A hA
    obtain ⟨hAF, _, _, h2⟩ := Finset.mem_filter.mp hA
    obtain ⟨z, hz, w, hw, hne⟩ := Finset.one_lt_card.mp h2
    obtain ⟨hzS, hzA⟩ := Finset.mem_inter.mp hz
    obtain ⟨hwS, hwA⟩ := Finset.mem_inter.mp hw
    exact pairBlock_eq hF hne hAF hzA hwA ▸ hp z hzS w hwS hne
  apply hR₃ H ?_ hHR
  unfold manyCerts
  exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x,
    Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ y, Finset.mem_image.mpr
      ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ S, hS⟩, hMH⟩, rfl⟩⟩⟩

set_option maxHeartbeats 800000 in
lemma extractBlocks {q d L r t s M : ℕ}
    {F R : Finset (Finset (Fin (q^d)))}
    (hc : ∀ A ∈ F, (A : Finset (Fin (q^d))).card = q)
    (hF : ∀ x y : Fin (q^d), x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A)
    (hRF : R ⊆ F) (hRL : L ≤ R.card) (hr : 2 ≤ r) (ht : 3 ≤ t) (hM : 1 ≤ M)
    (hgap : M * ((t-1)*(t-2)/2) ≤ s*(s-1)/2 - s*(r-1))
    (hR₁ : ∀ K ∈ throughCerts hF r, ¬ K ⊆ R)
    (hR₂ : ∀ K ∈ awayCerts hF t, ¬ K ⊆ R)
    (hR₃ : ∀ K ∈ manyCerts F s M, ¬ K ⊆ R) :
    ∃ B : Fin L → Fin q → Fin (q ^ d),
      (∀ u : Fin L, ∀ a b : Fin q, (a : ℕ) < (b : ℕ) → (B u a : ℕ) < (B u b : ℕ)) ∧
      (∀ u₁ u₂ : Fin L, u₁ ≠ u₂ → ∀ a₁ b₁ a₂ b₂ : Fin q, a₁ ≠ b₁ →
        B u₁ a₁ = B u₂ a₂ → B u₁ b₁ = B u₂ b₂ → False) ∧
      (∀ u : Fin L, ∀ a b : Fin q, a ≠ b → ∀ S : Finset (Fin (q ^ d)), S.card = s →
        (∀ z ∈ S, ∀ c : Fin q, B u c ≠ z) →
        (∀ z ∈ S, ∃ u₁ : Fin L, (u₁ : ℕ) < (u : ℕ) ∧
          (∃ c₁ c₂ : Fin q, B u₁ c₁ = B u a ∧ B u₁ c₂ = z)) →
        (∀ z ∈ S, ∃ u₂ : Fin L, (u₂ : ℕ) < (u : ℕ) ∧
          (∃ c₁ c₂ : Fin q, B u₂ c₁ = B u b ∧ B u₂ c₂ = z)) →
        (∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ → ∃ u₃ : Fin L, (u₃ : ℕ) < (u : ℕ) ∧
          (∃ c₁ c₂ : Fin q, B u₃ c₁ = z₁ ∧ B u₃ c₂ = z₂)) → False) := by
  classical
  let W := Fin (q^d)
  let E : Fin R.card ≃ (R : Type) := R.equivFin.symm
  let A (u : Fin L) : Finset W := E (Fin.castLE hRL u)
  have hAR (u : Fin L) : A u ∈ R := (E (Fin.castLE hRL u)).2
  have hAF (u : Fin L) : A u ∈ F := hRF (hAR u)
  have hAinj : Function.Injective A := by
    intro u v huv
    have he := E.injective (Subtype.ext (show ((E (Fin.castLE hRL u)) : Finset W) =
      ((E (Fin.castLE hRL v)) : Finset W) from huv))
    exact Fin.ext (congrArg (fun i : Fin R.card => i.val) he)
  let O (u : Fin L) : Fin q ≃o (A u : Type) := (A u).orderIsoOfFin (hc (A u) (hAF u))
  let B (u : Fin L) (a : Fin q) : W := O u a
  have hB (u : Fin L) (a : Fin q) : B u a ∈ A u := (O u a).2
  have hBi (u : Fin L) : Function.Injective (B u) := fun _ _ he =>
    (O u).injective (Subtype.ext he)
  have hPair {x y : W} (hne : x ≠ y) (u : Fin L) (hx : x ∈ A u) (hy : y ∈ A u) :
      pairBlock hF x y ∈ R := by
    rw [pairBlock_eq hF hne (hAF u) hx hy]
    exact hAR u
  refine ⟨B, ?_, ?_, ?_⟩
  · intro u a b hab
    exact (O u).strictMono hab
  · intro u v huv a b c e hab hac hbe
    have hne := fun he => hab (hBi u he)
    have h1 := pairBlock_eq hF hne (hAF u) (hB u a) (hB u b)
    have h2 := pairBlock_eq hF hne (hAF v) (hac.symm ▸ hB v c) (hbe.symm ▸ hB v e)
    exact huv (hAinj (h1.symm.trans h2))
  · intro u a b hab S hS hOutside hx hy hp
    let x := B u a
    let y := B u b
    have hxy : x ≠ y := fun he => hab (hBi u he)
    have hout (z : W) (hzS : z ∈ S) : z ∉ pairBlock hF x y := by
      rw [pairBlock_eq hF hxy (hAF u) (hB u a) (hB u b)]
      intro hz
      let c := (O u).symm ⟨z, hz⟩
      exact hOutside z hzS c (congrArg Subtype.val ((O u).apply_symm_apply ⟨z, hz⟩))
    have hxR (z : W) (hz : z ∈ S) : pairBlock hF x z ∈ R := by
      obtain ⟨v, _, a', c', ha', hc'⟩ := hx z hz
      exact hPair (hOutside z hz a) v (show B u a ∈ A v from ha' ▸ hB v a') (hc' ▸ hB v c')
    have hyR (z : W) (hz : z ∈ S) : pairBlock hF y z ∈ R := by
      obtain ⟨v, _, b', c', hb', hc'⟩ := hy z hz
      exact hPair (hOutside z hz b) v (show B u b ∈ A v from hb' ▸ hB v b') (hc' ▸ hB v c')
    have hpR (z : W) (hz : z ∈ S) (w : W) (hw : w ∈ S) (hne : z ≠ w) :
        pairBlock hF z w ∈ R := by
      obtain ⟨v, _, c', d', hc', hd'⟩ := hp z hz w hw hne
      exact hPair hne v (hc' ▸ hB v c') (hd' ▸ hB v d')
    exact noObstruction hF hr ht hM hgap hR₁ hR₂ hR₃ hxy hS hout hxR hyR hpR

end C234_aux

open PEqualNP.Outside.L_clb_457_aux.C234_aux

set_option maxHeartbeats 1000000 in
theorem C234 :
    ∀ (q d L m r t s M : ℕ), Nat.Prime q → 2 ≤ d → 2 ≤ m → 2 ≤ r → 3 ≤ t → 2 ≤ s → 1 ≤ M → 2 * m * L ≤ q ^ d * (q ^ d - 1) / (q * (q - 1)) → 16 * m < q ^ d * (q ^ d - 1) / (q * (q - 1)) → 4 * (q ^ d) ^ 2 * ((q ^ d - 1) / (q - 1)) * q.choose r < m ^ r → 4 * (q ^ d) ^ 2 * (q ^ d * (q ^ d - 1) / (q * (q - 1))) * q.choose t < m ^ (2 * t) → M * ((t - 1) * (t - 2) / 2) ≤ s * (s - 1) / 2 - s * (r - 1) → 4 * (q ^ d) ^ 2 * (q ^ d).choose s < m ^ M → ∃ B : Fin L → Fin q → Fin (q ^ d), (∀ u : Fin L, ∀ a b : Fin q, (a : ℕ) < (b : ℕ) → (B u a : ℕ) < (B u b : ℕ)) ∧ (∀ u₁ u₂ : Fin L, u₁ ≠ u₂ → ∀ a₁ b₁ a₂ b₂ : Fin q, a₁ ≠ b₁ → B u₁ a₁ = B u₂ a₂ → B u₁ b₁ = B u₂ b₂ → False) ∧ (∀ u : Fin L, ∀ a b : Fin q, a ≠ b → ∀ S : Finset (Fin (q ^ d)), S.card = s → (∀ z ∈ S, ∀ c : Fin q, B u c ≠ z) → (∀ z ∈ S, ∃ u₁ : Fin L, (u₁ : ℕ) < (u : ℕ) ∧ (∃ c₁ c₂ : Fin q, B u₁ c₁ = B u a ∧ B u₁ c₂ = z)) → (∀ z ∈ S, ∃ u₂ : Fin L, (u₂ : ℕ) < (u : ℕ) ∧ (∃ c₁ c₂ : Fin q, B u₂ c₁ = B u b ∧ B u₂ c₂ = z)) → (∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ → ∃ u₃ : Fin L, (u₃ : ℕ) < (u : ℕ) ∧ (∃ c₁ c₂ : Fin q, B u₃ c₁ = z₁ ∧ B u₃ c₂ = z₂)) → False) := by
  classical
  intro q d L m r t s M hp _ hm hr ht _ hM hL hN h₁ h₂ hgap h₃
  obtain ⟨F, hc, hF, hFc⟩ := affineBlocks q d hp
  have b₁ : 4 * (throughCerts hF r).card < m^r := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left 4 (throughCerts_card hp.two_le hc hF))
    simpa only [Fintype.card_fin, mul_assoc] using h₁
  have b₂ : 4 * (awayCerts hF t).card < m^(2*t) := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left 4 (awayCerts_card hc hF))
    simpa only [Fintype.card_fin, hFc, mul_assoc] using h₂
  have b₃ : 4 * (manyCerts F s M).card < m^M := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left 4 (manyCerts_card F s M))
    simpa only [Fintype.card_fin, mul_assoc] using h₃
  obtain ⟨R, hRF, hRL, hR₁, hR₂, hR₃⟩ :=
    randomSelection F L m hm (hFc.symm ▸ hL) (hFc.symm ▸ hN)
      (throughCerts hF r) (awayCerts hF t) (manyCerts F s M) r (2*t) M
      b₁ b₂ b₃ (throughCerts_spec hF r) (awayCerts_spec hF t) (manyCerts_spec F s M)
  exact extractBlocks hc hF hRF hRL hr ht hM hgap hR₁ hR₂ hR₃
end S234

section S237
namespace C237_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private lemma factorial_le_pow (l : ℕ) : l.factorial ≤ l ^ l := by
  induction l with
  | zero => simp
  | succ r ih =>
    rw [Nat.factorial_succ, pow_succ']
    calc (r + 1) * r.factorial
      _ ≤ (r + 1) * r ^ r := Nat.mul_le_mul_left _ ih
      _ ≤ (r + 1) * (r + 1) ^ r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ r) r)

private lemma two_le_mul_pred {l : ℕ} (hl2 : 2 ≤ l) : 2 ≤ l * (l - 1) := by
  have h1 : 1 ≤ l - 1 := by omega
  exact (by omega : 2 ≤ 2 * 1).trans (Nat.mul_le_mul hl2 h1)

private lemma le_mul_pred_of_two_le {l : ℕ} (hl2 : 2 ≤ l) : l ≤ l * (l - 1) := by
  have h1 : 1 ≤ l - 1 := by omega
  calc l = l * 1 := (Nat.mul_one l).symm
    _ ≤ l * (l - 1) := Nat.mul_le_mul_left l h1

private lemma choose_mul_step : ∀ (a b : ℕ), (a + 1) * Nat.choose a b = Nat.choose (a + 1) (b + 1) * (b + 1) := by
  intro a
  induction a with
  | zero =>
    intro b
    cases b with
    | zero => simp
    | succ b =>
      simp only [Nat.choose_zero_succ, Nat.mul_zero]
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.zero_mul]
  | succ r ih =>
    intro b
    cases b with
    | zero =>
      simp [Nat.choose_one_right]
    | succ b =>
      have h1 := ih b
      have h2 := ih (b + 1)
      have hc1 : Nat.choose (r + 1) (b + 1) = Nat.choose r b + Nat.choose r (b + 1) :=
        Nat.choose_succ_succ r b
      have hc2 : Nat.choose (r + 1 + 1) (b + 1 + 1) = Nat.choose (r + 1) (b + 1) + Nat.choose (r + 1) (b + 1 + 1) :=
        Nat.choose_succ_succ (r + 1) (b + 1)
      calc (r + 1 + 1) * Nat.choose (r + 1) (b + 1)
        _ = (r + 1) * (Nat.choose r b + Nat.choose r (b + 1)) + Nat.choose (r + 1) (b + 1) := by
          rw [hc1]; ring
        _ = (r + 1) * Nat.choose r b + (r + 1) * Nat.choose r (b + 1) + Nat.choose (r + 1) (b + 1) := by ring
        _ = Nat.choose (r + 1) (b + 1) * (b + 1) + Nat.choose (r + 1) (b + 1 + 1) * (b + 1 + 1) + Nat.choose (r + 1) (b + 1) := by
          rw [h1, h2]
        _ = (Nat.choose (r + 1) (b + 1) + Nat.choose (r + 1) (b + 1 + 1)) * (b + 1 + 1) := by ring
        _ = Nat.choose (r + 1 + 1) (b + 1 + 1) * (b + 1 + 1) := by rw [hc2]

private lemma choose_drop_one_le {a b : ℕ} (hba : b ≤ a) (hb : 1 ≤ b) :
    Nat.choose (a - 1) (b - 1) ≤ Nat.choose a b := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.choose_succ_succ]
  exact Nat.le_add_right _ _

private lemma choose_drop_le {n k r s : ℕ} (hkn : k ≤ n) (hrs : r ≤ s) (hsk : s ≤ k) :
    Nat.choose (n - s) (k - s) ≤ Nat.choose (n - r) (k - r) := by
  induction hrs with
  | refl => exact le_rfl
  | @step m hrm ih =>
    have h1 : Nat.choose (n - (m + 1)) (k - (m + 1)) ≤ Nat.choose (n - m) (k - m) := by
      have hm1 : n - (m + 1) = (n - m) - 1 := by omega
      have hm2 : k - (m + 1) = (k - m) - 1 := by omega
      rw [hm1, hm2]
      exact choose_drop_one_le (by omega) (by omega)
    exact h1.trans (ih (by omega))

private lemma choose_drop_mul_le (n k r : ℕ) (hkn : k ≤ n) (hrk : r ≤ k) :
    Nat.choose (n - r) (k - r) * n ^ r ≤ Nat.choose n k * k ^ r := by
  induction r with
  | zero => simp
  | succ m ih =>
    have hm : m ≤ k := by omega
    have hstep : Nat.choose (n - (m + 1)) (k - (m + 1)) * n ≤ Nat.choose (n - m) (k - m) * k := by
      have ha : n - m = (n - (m + 1)) + 1 := by omega
      have hb : k - m = (k - (m + 1)) + 1 := by omega
      have hsucc : (n - m) * Nat.choose (n - (m + 1)) (k - (m + 1)) =
          Nat.choose (n - m) (k - m) * (k - m) := by
        conv_lhs => rw [ha]
        conv_rhs => rw [ha, hb]
        exact choose_mul_step (n - (m + 1)) (k - (m + 1))
      have hlin : (k - m) * n ≤ k * (n - m) := by
        have h1 : (k - m) * n + m * n = k * n := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        have h2 : k * (n - m) + k * m = k * n := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        have h3 : k * m ≤ m * n := by
          rw [Nat.mul_comm k m]
          exact Nat.mul_le_mul_left m hkn
        omega
      have hmul : (n - m) * (Nat.choose (n - (m + 1)) (k - (m + 1)) * n) ≤
          (n - m) * (Nat.choose (n - m) (k - m) * k) := by
        calc (n - m) * (Nat.choose (n - (m + 1)) (k - (m + 1)) * n)
          _ = ((n - m) * Nat.choose (n - (m + 1)) (k - (m + 1))) * n := by ring
          _ = (Nat.choose (n - m) (k - m) * (k - m)) * n := by rw [hsucc]
          _ = Nat.choose (n - m) (k - m) * ((k - m) * n) := by ring
          _ ≤ Nat.choose (n - m) (k - m) * (k * (n - m)) := Nat.mul_le_mul_left _ hlin
          _ = (n - m) * (Nat.choose (n - m) (k - m) * k) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    calc Nat.choose (n - (m + 1)) (k - (m + 1)) * n ^ (m + 1)
      _ = (Nat.choose (n - (m + 1)) (k - (m + 1)) * n) * n ^ m := by rw [pow_succ']; ring
      _ ≤ (Nat.choose (n - m) (k - m) * k) * n ^ m := Nat.mul_le_mul_right _ hstep
      _ = (Nat.choose (n - m) (k - m) * n ^ m) * k := by ring
      _ ≤ (Nat.choose n k * k ^ m) * k := Nat.mul_le_mul_right _ (ih hm)
      _ = Nat.choose n k * k ^ (m + 1) := by rw [pow_succ]; ring

private def IsSunflower {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (K : Finset α) : Prop :=
  (∀ A ∈ F, K ⊆ A) ∧ ∀ A ∈ F, ∀ B ∈ F, A ≠ B → A ∩ B = K

private lemma exists_sunflower {α : Type*} [DecidableEq α] :
    ∀ (l p : ℕ) (M : Finset (Finset α)),
      2 ≤ p →
      (∀ A ∈ M, A.card ≤ l) →
      l.factorial * (p - 1) ^ l < M.card →
      ∃ F ⊆ M, ∃ K : Finset α, F.card = p ∧ IsSunflower F K := by
  intro l
  induction l with
  | zero =>
    intro p M _ hcard hlt
    have hsub : M ⊆ {∅} := by
      intro A hA
      rw [Finset.mem_singleton]
      exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hcard A hA))
    have hle : M.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    simp at hlt
    omega
  | succ r ih =>
    intro p M hp hcard hlt
    let disjFams := M.powerset.filter (fun D => ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B)
    have hne : disjFams.Nonempty := by
      refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset M), ?_⟩⟩
      intro A hA; exact (Finset.notMem_empty A hA).elim
    obtain ⟨D, hDmem, hDmax⟩ := Finset.exists_max_image disjFams Finset.card hne
    have hDsub : D ⊆ M := Finset.mem_powerset.mp (Finset.mem_filter.mp hDmem).1
    have hDdisj : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B := (Finset.mem_filter.mp hDmem).2
    by_cases hDp : p ≤ D.card
    · obtain ⟨F, hFD, hFcard⟩ := Finset.exists_subset_card_eq hDp
      refine ⟨F, hFD.trans hDsub, ∅, hFcard, fun _ _ => Finset.empty_subset _, ?_⟩
      intro A hA B hB hneAB
      exact Finset.disjoint_iff_inter_eq_empty.mp (hDdisj A (hFD hA) B (hFD hB) hneAB)
    · have hDlt : D.card ≤ p - 1 := by omega
      let U := D.biUnion id
      have hcov : ∀ B ∈ M, B.Nonempty → ∃ v ∈ U, v ∈ B := by
        intro B hBM hBne
        by_contra hno
        push Not at hno
        have hBnotD : B ∉ D := by
          intro hBD
          obtain ⟨v, hvB⟩ := hBne
          exact hno v (Finset.mem_biUnion.mpr ⟨B, hBD, hvB⟩) hvB
        have hdisjB : ∀ A ∈ D, Disjoint A B := by
          intro A hAD
          rw [Finset.disjoint_left]
          intro v hvA hvB
          exact hno v (Finset.mem_biUnion.mpr ⟨A, hAD, hvA⟩) hvB
        have hins : insert B D ∈ disjFams := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hBM hDsub), ?_⟩
          intro X hX Y hY hXY
          rcases Finset.mem_insert.mp hX with rfl | hXD <;> rcases Finset.mem_insert.mp hY with rfl | hYD
          · exact (hXY rfl).elim
          · exact (hdisjB Y hYD).symm
          · exact hdisjB X hXD
          · exact hDdisj X hXD Y hYD hXY
        have hge := hDmax (insert B D) hins
        rw [Finset.card_insert_of_notMem hBnotD] at hge
        omega
      let Mv (v : α) := (M.filter (fun B => v ∈ B)).image (fun B => B.erase v)
      have hMv_card : ∀ v : α, (Mv v).card = (M.filter (fun B => v ∈ B)).card := by
        intro v
        refine Finset.card_image_of_injOn ?_
        intro A hA B hB hEq
        have hvA : v ∈ A := (Finset.mem_filter.mp hA).2
        have hvB : v ∈ B := (Finset.mem_filter.mp hB).2
        have := congrArg (insert v) hEq
        rwa [Finset.insert_erase hvA, Finset.insert_erase hvB] at this
      have hsum_ge : (M.erase ∅).card ≤ ∑ v ∈ U, (Mv v).card := by
        have hsubU : M.erase ∅ ⊆ U.biUnion (fun v => M.filter (fun B => v ∈ B)) := by
          intro B hB
          have hBM : B ∈ M := Finset.mem_of_mem_erase hB
          have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hB)
          obtain ⟨v, hvU, hvB⟩ := hcov B hBM hBne
          exact Finset.mem_biUnion.mpr ⟨v, hvU, Finset.mem_filter.mpr ⟨hBM, hvB⟩⟩
        calc (M.erase ∅).card
          _ ≤ (U.biUnion (fun v => M.filter (fun B => v ∈ B))).card := Finset.card_le_card hsubU
          _ ≤ ∑ v ∈ U, (M.filter (fun B => v ∈ B)).card := Finset.card_biUnion_le
          _ = ∑ v ∈ U, (Mv v).card := Finset.sum_congr rfl (fun v _ => (hMv_card v).symm)
      have hexV : ∃ v ∈ U, r.factorial * (p - 1) ^ r < (Mv v).card := by
        by_contra hall
        push Not at hall
        have hsum_le : ∑ v ∈ U, (Mv v).card ≤ U.card * (r.factorial * (p - 1) ^ r) := by
          calc ∑ v ∈ U, (Mv v).card
            _ ≤ ∑ _v ∈ U, (r.factorial * (p - 1) ^ r) := Finset.sum_le_sum hall
            _ = U.card * (r.factorial * (p - 1) ^ r) := by simp
        have hfact : (r + 1).factorial * (p - 1) ^ (r + 1) =
            ((p - 1) * (r + 1)) * (r.factorial * (p - 1) ^ r) := by
          rw [Nat.factorial_succ, pow_succ']; ring
        by_cases hem : ∅ ∈ M
        · have hemD : ∅ ∈ D := by
            by_contra hnot
            have hins : insert ∅ D ∈ disjFams := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hem hDsub), ?_⟩
              intro X hX Y hY hXY
              rcases Finset.mem_insert.mp hX with rfl | hXD <;> rcases Finset.mem_insert.mp hY with rfl | hYD
              · exact (hXY rfl).elim
              · exact Finset.disjoint_empty_left Y
              · exact Finset.disjoint_empty_right X
              · exact hDdisj X hXD Y hYD hXY
            have hge := hDmax (insert ∅ D) hins
            rw [Finset.card_insert_of_notMem hnot] at hge
            omega
          have hUeq : U = (D.erase ∅).biUnion id := by
            ext x
            simp only [U, Finset.mem_biUnion, id_eq, Finset.mem_erase]
            constructor
            · rintro ⟨A, hAD, hxA⟩
              exact ⟨A, ⟨fun h => by subst h; exact Finset.notMem_empty x hxA, hAD⟩, hxA⟩
            · rintro ⟨A, ⟨_, hAD⟩, hxA⟩
              exact ⟨A, hAD, hxA⟩
          have hUcard : U.card ≤ (p - 2) * (r + 1) := by
            rw [hUeq]
            calc ((D.erase ∅).biUnion id).card
              _ ≤ ∑ A ∈ D.erase ∅, A.card := Finset.card_biUnion_le
              _ ≤ ∑ _A ∈ D.erase ∅, (r + 1) := Finset.sum_le_sum (fun A hA => hcard A (hDsub (Finset.mem_of_mem_erase hA)))
              _ = (D.erase ∅).card * (r + 1) := by simp
              _ ≤ (p - 2) * (r + 1) := by
                have hcD : (D.erase ∅).card = D.card - 1 := Finset.card_erase_of_mem hemD
                exact Nat.mul_le_mul_right _ (by omega)
          have hMcard : M.card = (M.erase ∅).card + 1 := (Finset.card_erase_add_one hem).symm
          have hpos : 1 ≤ (r + 1) * (r.factorial * (p - 1) ^ r) := by
            have h1 : 1 ≤ r.factorial := Nat.factorial_pos r
            have h2 : 1 ≤ (p - 1) ^ r := Nat.one_le_pow r (p - 1) (by omega)
            have h3 : 1 ≤ r + 1 := by omega
            have h12 : 1 ≤ r.factorial * (p - 1) ^ r := (by omega : 1 ≤ 1 * 1).trans (Nat.mul_le_mul h1 h2)
            exact (by omega : 1 ≤ 1 * 1).trans (Nat.mul_le_mul h3 h12)
          have hbound : M.card ≤ (r + 1).factorial * (p - 1) ^ (r + 1) := by
            rw [hMcard, hfact]
            have hstep1 : (M.erase ∅).card ≤ (p - 2) * (r + 1) * (r.factorial * (p - 1) ^ r) :=
              hsum_ge.trans (hsum_le.trans (Nat.mul_le_mul_right _ hUcard))
            have hpm : p - 1 = (p - 2) + 1 := by omega
            rw [hpm]
            nlinarith
          omega
        · have hUcard : U.card ≤ (p - 1) * (r + 1) := by
            calc U.card
              _ ≤ ∑ A ∈ D, A.card := Finset.card_biUnion_le
              _ ≤ ∑ _A ∈ D, (r + 1) := Finset.sum_le_sum (fun A hA => hcard A (hDsub hA))
              _ = D.card * (r + 1) := by simp
              _ ≤ (p - 1) * (r + 1) := Nat.mul_le_mul_right _ hDlt
          have hMeq : M.erase ∅ = M := Finset.erase_eq_of_notMem hem
          rw [hMeq] at hsum_ge
          have hbound : M.card ≤ (r + 1).factorial * (p - 1) ^ (r + 1) := by
            rw [hfact]
            exact hsum_ge.trans (hsum_le.trans (Nat.mul_le_mul_right _ hUcard))
          omega
      obtain ⟨v, _, hvgt⟩ := hexV
      have hMv_sz : ∀ C ∈ Mv v, C.card ≤ r := by
        intro C hC
        obtain ⟨B, hBf, rfl⟩ := Finset.mem_image.mp hC
        have hBM : B ∈ M := (Finset.mem_filter.mp hBf).1
        have hvB : v ∈ B := (Finset.mem_filter.mp hBf).2
        have hBc := hcard B hBM
        have her := Finset.card_erase_of_mem hvB
        omega
      obtain ⟨F', hF'sub, K', hF'card, hF'sf⟩ := ih p (Mv v) hp hMv_sz hvgt
      have hvNotF' : ∀ C ∈ F', v ∉ C := by
        intro C hC
        obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp (hF'sub hC)
        exact Finset.notMem_erase v B
      let F := F'.image (insert v)
      have hFsub : F ⊆ M := by
        intro A hA
        obtain ⟨C, hCF', rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨B, hBf, rfl⟩ := Finset.mem_image.mp (hF'sub hCF')
        rw [Finset.insert_erase (Finset.mem_filter.mp hBf).2]
        exact (Finset.mem_filter.mp hBf).1
      have hFcard : F.card = p := by
        rw [← hF'card]
        refine Finset.card_image_of_injOn ?_
        intro C1 hC1 C2 hC2 hEq
        have := congrArg (fun S => S.erase v) hEq
        simpa [Finset.erase_insert (hvNotF' C1 hC1), Finset.erase_insert (hvNotF' C2 hC2)] using this
      refine ⟨F, hFsub, insert v K', hFcard, ?_, ?_⟩
      · intro A hA
        obtain ⟨C, hCF', rfl⟩ := Finset.mem_image.mp hA
        exact Finset.insert_subset_insert v (hF'sf.1 C hCF')
      · intro A hA B hB hAB
        obtain ⟨C1, hC1, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨C2, hC2, rfl⟩ := Finset.mem_image.mp hB
        have hneC : C1 ≠ C2 := fun h => hAB (by rw [h])
        have hinter_ins : insert v C1 ∩ insert v C2 = insert v (C1 ∩ C2) := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert]; tauto
        rw [hinter_ins, hF'sf.2 C1 hC1 C2 hC2 hneC]

private def IsRainbow {n c : ℕ} (f : Fin n → Fin c) (A : Finset (Fin n)) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, u ≠ v → f u ≠ f v

private instance {n c : ℕ} (f : Fin n → Fin c) (A : Finset (Fin n)) : Decidable (IsRainbow f A) := by
  unfold IsRainbow; infer_instance

private def patch {n c : ℕ} (P : Finset (Fin n)) (g : Fin n → Fin c) (h : P → Fin c) (x : Fin n) : Fin c :=
  if hx : x ∈ P then h ⟨x, hx⟩ else g x

private lemma patch_of_mem {n c : ℕ} {P : Finset (Fin n)} {g : Fin n → Fin c} {h : P → Fin c}
    {x : Fin n} (hx : x ∈ P) : patch P g h x = h ⟨x, hx⟩ := by
  simp [patch, hx]

private lemma patch_of_notMem {n c : ℕ} {P : Finset (Fin n)} {g : Fin n → Fin c} {h : P → Fin c}
    {x : Fin n} (hx : x ∉ P) : patch P g h x = g x := by
  simp [patch, hx]

private lemma card_pair_collide {n c : ℕ} (P : Finset (Fin n)) (g : Fin n → Fin c)
    (w z : Fin n) (hw : w ∈ P) (hwz : w ≠ z) :
    c * (Finset.univ.filter (fun h : P → Fin c => patch P g h w = patch P g h z)).card ≤ c ^ P.card := by
  by_cases hc0 : c = 0
  · subst hc0; simp
  · have hpos : 0 < c := Nat.pos_of_ne_zero hc0
    let Q := P.erase w
    let phi : (P → Fin c) → (Q → Fin c) := fun h q => h ⟨q.1, Finset.mem_of_mem_erase q.2⟩
    have hinj : Set.InjOn phi ↑(Finset.univ.filter (fun h : P → Fin c => patch P g h w = patch P g h z)) := by
      intro h1 hh1 h2 hh2 hEq
      have he1 : patch P g h1 w = patch P g h1 z := (Finset.mem_filter.mp hh1).2
      have he2 : patch P g h2 w = patch P g h2 z := (Finset.mem_filter.mp hh2).2
      funext ⟨x, hxP⟩
      by_cases hxw : x = w
      · subst hxw
        rw [← patch_of_mem (g := g) (h := h1) hw, ← patch_of_mem (g := g) (h := h2) hw, he1, he2]
        by_cases hzP : z ∈ P
        · have hzQ : z ∈ Q := Finset.mem_erase.mpr ⟨hwz.symm, hzP⟩
          rw [patch_of_mem hzP, patch_of_mem hzP]
          exact congrFun hEq ⟨z, hzQ⟩
        · rw [patch_of_notMem hzP, patch_of_notMem hzP]
      · have hxQ : x ∈ Q := Finset.mem_erase.mpr ⟨hxw, hxP⟩
        exact congrFun hEq ⟨x, hxQ⟩
    have hle : (Finset.univ.filter (fun h : P → Fin c => patch P g h w = patch P g h z)).card ≤
        Fintype.card (Q → Fin c) := by
      calc (Finset.univ.filter (fun h : P → Fin c => patch P g h w = patch P g h z)).card
        _ = ((Finset.univ.filter (fun h : P → Fin c => patch P g h w = patch P g h z)).image phi).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ Finset.univ.card := Finset.card_le_univ _
        _ = Fintype.card (Q → Fin c) := rfl
    have hcardQ : Fintype.card (Q → Fin c) = c ^ (P.card - 1) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Finset.card_erase_of_mem hw]
    rw [hcardQ] at hle
    have hPpos : 1 ≤ P.card := Finset.one_le_card.mpr ⟨w, hw⟩
    calc c * (Finset.univ.filter (fun h : P → Fin c => patch P g h w = patch P g h z)).card
      _ ≤ c * c ^ (P.card - 1) := Nat.mul_le_mul_left c hle
      _ = c ^ (P.card - 1 + 1) := by rw [pow_succ']
      _ = c ^ P.card := by rw [Nat.sub_add_cancel hPpos]

private lemma card_lt_pairs {n : ℕ} (A : Finset (Fin n)) :
    2 * ((A ×ˢ A).filter (fun p => (p.1 : ℕ) < (p.2 : ℕ))).card = A.card * (A.card - 1) := by
  let S1 := (A ×ˢ A).filter (fun p => (p.1 : ℕ) < (p.2 : ℕ))
  let S2 := (A ×ˢ A).filter (fun p => (p.2 : ℕ) < (p.1 : ℕ))
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    omega
  have hunion : S1 ∪ S2 = A.offDiag := by
    ext ⟨u, v⟩
    simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
    constructor
    · rintro (⟨⟨hu, hv⟩, hlt⟩ | ⟨⟨hu, hv⟩, hlt⟩)
      · exact ⟨hu, hv, fun h => by subst h; omega⟩
      · exact ⟨hu, hv, fun h => by subst h; omega⟩
    · rintro ⟨hu, hv, hne⟩
      have hne' : (u : ℕ) ≠ (v : ℕ) := fun h => hne (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
      · exact Or.inl ⟨⟨hu, hv⟩, hlt⟩
      · exact Or.inr ⟨⟨hu, hv⟩, hgt⟩
  have hswap : S2.card = S1.card := by
    have hbij : S2 = S1.image Prod.swap := by
      ext ⟨u, v⟩
      simp only [S1, S2, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hu, hv⟩, hlt⟩; exact ⟨v, u, ⟨⟨hv, hu⟩, hlt⟩, rfl, rfl⟩
      · rintro ⟨a, b, ⟨⟨ha, hb⟩, hlt⟩, rfl, rfl⟩; exact ⟨⟨hb, ha⟩, hlt⟩
    rw [hbij]
    exact Finset.card_image_of_injective _ Prod.swap_injective
  have htot : S1.card + S2.card = A.offDiag.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hoff : A.offDiag.card = A.card * (A.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
  change 2 * S1.card = A.card * (A.card - 1)
  omega

private lemma bad_ext_bound {n c l : ℕ} (hl2 : 2 ≤ l) (hlc : l * (l - 1) ≤ c)
    (A K : Finset (Fin n)) (_hKA : K ⊆ A) (hAl : A.card ≤ l)
    (g : Fin n → Fin c) (hgK : IsRainbow g K) :
    2 * (Finset.univ.filter (fun h : ↑(A \ K) → Fin c => ¬ IsRainbow (patch (A \ K) g h) A)).card ≤
      c ^ (A \ K).card := by
  let P := A \ K
  let bad := Finset.univ.filter (fun h : P → Fin c => ¬ IsRainbow (patch P g h) A)
  let pairs := (A ×ˢ A).filter (fun p => (p.1 : ℕ) < (p.2 : ℕ))
  have hsub : bad ⊆ pairs.biUnion (fun p => Finset.univ.filter (fun h : P → Fin c => patch P g h p.1 = patch P g h p.2)) := by
    intro h hh
    have hnr := (Finset.mem_filter.mp hh).2
    unfold IsRainbow at hnr
    push Not at hnr
    obtain ⟨u, huA, v, hvA, huv, heq⟩ := hnr
    have hne' : (u : ℕ) ≠ (v : ℕ) := fun he => huv (Fin.ext he)
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
    · exact Finset.mem_biUnion.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huA, hvA⟩, hlt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ h, heq⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvA, huA⟩, hgt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ h, heq.symm⟩⟩
  have hpair_le : ∀ p ∈ pairs,
      c * (Finset.univ.filter (fun h : P → Fin c => patch P g h p.1 = patch P g h p.2)).card ≤ c ^ P.card := by
    rintro ⟨u, v⟩ hp
    have huA : u ∈ A := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have hvA : v ∈ A := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    have hlt : (u : ℕ) < (v : ℕ) := (Finset.mem_filter.mp hp).2
    have huv : u ≠ v := fun h => by subst h; omega
    by_cases huP : u ∈ P
    · exact card_pair_collide P g u v huP huv
    · by_cases hvP : v ∈ P
      · have hcomm : Finset.univ.filter (fun h : P → Fin c => patch P g h u = patch P g h v) =
            Finset.univ.filter (fun h : P → Fin c => patch P g h v = patch P g h u) := by
          ext h; simp [eq_comm]
        rw [hcomm]
        exact card_pair_collide P g v u hvP huv.symm
      · have huK : u ∈ K := by
          by_contra h; exact huP (Finset.mem_sdiff.mpr ⟨huA, h⟩)
        have hvK : v ∈ K := by
          by_contra h; exact hvP (Finset.mem_sdiff.mpr ⟨hvA, h⟩)
        have hne : g u ≠ g v := hgK u huK v hvK huv
        have hempty : Finset.univ.filter (fun h : P → Fin c => patch P g h u = patch P g h v) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro h _
          rw [patch_of_notMem huP, patch_of_notMem hvP]
          exact hne
        rw [hempty, Finset.card_empty, Nat.mul_zero]
        exact Nat.zero_le _
  have hsum : c * bad.card ≤ pairs.card * c ^ P.card := by
    calc c * bad.card
      _ ≤ c * (pairs.biUnion (fun p => Finset.univ.filter (fun h : P → Fin c => patch P g h p.1 = patch P g h p.2))).card :=
        Nat.mul_le_mul_left c (Finset.card_le_card hsub)
      _ ≤ c * ∑ p ∈ pairs, (Finset.univ.filter (fun h : P → Fin c => patch P g h p.1 = patch P g h p.2)).card :=
        Nat.mul_le_mul_left c Finset.card_biUnion_le
      _ = ∑ p ∈ pairs, c * (Finset.univ.filter (fun h : P → Fin c => patch P g h p.1 = patch P g h p.2)).card :=
        Finset.mul_sum _ _ _
      _ ≤ ∑ _p ∈ pairs, c ^ P.card := Finset.sum_le_sum hpair_le
      _ = pairs.card * c ^ P.card := by simp
  have h2pairs : 2 * pairs.card ≤ c := by
    rw [card_lt_pairs A]
    have hmul : A.card * (A.card - 1) ≤ l * (l - 1) :=
      Nat.mul_le_mul hAl (Nat.sub_le_sub_right hAl 1)
    exact hmul.trans hlc
  have hcpos : 0 < c := by
    have := two_le_mul_pred hl2
    omega
  have h2c : c * (2 * bad.card) ≤ c * c ^ P.card := by
    calc c * (2 * bad.card)
      _ = 2 * (c * bad.card) := by ring
      _ ≤ 2 * (pairs.card * c ^ P.card) := Nat.mul_le_mul_left 2 hsum
      _ = (2 * pairs.card) * c ^ P.card := by ring
      _ ≤ c * c ^ P.card := Nat.mul_le_mul_right _ h2pairs
  exact Nat.le_of_mul_le_mul_left h2c hcpos

private lemma sunflower_bad_colorings_aux {n c l : ℕ} (hl2 : 2 ≤ l) (hlc : l * (l - 1) ≤ c)
    (K : Finset (Fin n)) (F : Finset (Finset (Fin n))) :
    ∀ (S : Finset (Fin n)),
      K ⊆ S →
      (∀ A ∈ F, A ⊆ S ∧ A.card ≤ l) →
      IsSunflower F K →
      2 ^ F.card *
        (Finset.univ.filter (fun f : S → Fin c =>
          let ext : Fin n → Fin c := fun x => if hx : x ∈ S then f ⟨x, hx⟩ else ⟨0, by
            have := two_le_mul_pred hl2
            omega⟩
          IsRainbow ext K ∧ ∀ A ∈ F, ¬ IsRainbow ext A)).card ≤
        c ^ S.card := by
  have hcpos : 0 < c := by
    have := two_le_mul_pred hl2
    omega
  let dflt : Fin c := ⟨0, hcpos⟩
  induction F using Finset.induction with
  | empty =>
    intro S _ _ _
    simp only [Finset.card_empty, pow_zero, one_mul]
    calc (Finset.univ.filter _).card
      _ ≤ (Finset.univ : Finset (S → Fin c)).card := Finset.card_le_univ _
      _ = c ^ S.card := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  | @insert A F' hAF' ih =>
    intro S hKS hsub hsf
    let P := A \ K
    let S' := S \ P
    have hKA : K ⊆ A := hsf.1 A (Finset.mem_insert_self A F')
    have hAS : A ⊆ S := (hsub A (Finset.mem_insert_self A F')).1
    have hAl : A.card ≤ l := (hsub A (Finset.mem_insert_self A F')).2
    have hPS : P ⊆ S := Finset.sdiff_subset.trans hAS
    have hKS' : K ⊆ S' := by
      intro x hxK
      exact Finset.mem_sdiff.mpr ⟨hKS hxK, fun hxP => (Finset.mem_sdiff.mp hxP).2 hxK⟩
    have hF'sub : ∀ B ∈ F', B ⊆ S' ∧ B.card ≤ l := by
      intro B hBF'
      have hBinfo := hsub B (Finset.mem_insert_of_mem hBF')
      refine ⟨?_, hBinfo.2⟩
      intro x hxB
      refine Finset.mem_sdiff.mpr ⟨hBinfo.1 hxB, fun hxP => ?_⟩
      have hxA : x ∈ A := (Finset.mem_sdiff.mp hxP).1
      have hxNotK : x ∉ K := (Finset.mem_sdiff.mp hxP).2
      have hBA : B ≠ A := fun h => hAF' (h ▸ hBF')
      have hinter := hsf.2 B (Finset.mem_insert_of_mem hBF') A (Finset.mem_insert_self A F') hBA
      have hxBA : x ∈ B ∩ A := Finset.mem_inter.mpr ⟨hxB, hxA⟩
      rw [hinter] at hxBA
      exact hxNotK hxBA
    have hsf' : IsSunflower F' K := by
      refine ⟨fun B hB => hsf.1 B (Finset.mem_insert_of_mem hB),
        fun B1 hB1 B2 hB2 hne => hsf.2 B1 (Finset.mem_insert_of_mem hB1) B2 (Finset.mem_insert_of_mem hB2) hne⟩
    let extS (f : S → Fin c) : Fin n → Fin c := fun x => if hx : x ∈ S then f ⟨x, hx⟩ else dflt
    let extS' (f' : S' → Fin c) : Fin n → Fin c := fun x => if hx : x ∈ S' then f' ⟨x, hx⟩ else dflt
    let GoodS' := Finset.univ.filter (fun f' : S' → Fin c => IsRainbow (extS' f') K ∧ ∀ B ∈ F', ¬ IsRainbow (extS' f') B)
    let BadS := Finset.univ.filter (fun f : S → Fin c => IsRainbow (extS f) K ∧ ∀ B ∈ insert A F', ¬ IsRainbow (extS f) B)
    let split : (S → Fin c) → (S' → Fin c) × (P → Fin c) :=
      fun f => (fun x => f ⟨x.1, Finset.sdiff_subset x.2⟩, fun y => f ⟨y.1, hPS y.2⟩)
    have hsplit_inj : Function.Injective split := by
      intro f1 f2 hEq
      have h1 : (split f1).1 = (split f2).1 := congrArg Prod.fst hEq
      have h2 : (split f1).2 = (split f2).2 := congrArg Prod.snd hEq
      funext ⟨x, hxS⟩
      by_cases hxP : x ∈ P
      · exact congrFun h2 ⟨x, hxP⟩
      · exact congrFun h1 ⟨x, Finset.mem_sdiff.mpr ⟨hxS, hxP⟩⟩
    have hpatch_eq : ∀ (f : S → Fin c) (x : Fin n), x ∈ S →
        patch P (extS' (split f).1) (split f).2 x = extS f x := by
      intro f x hxS
      by_cases hxP : x ∈ P
      · simp [patch, hxP, split, extS, hxS]
      · have hxS' : x ∈ S' := Finset.mem_sdiff.mpr ⟨hxS, hxP⟩
        simp [patch, hxP, split, extS, extS', hxS, hxS']
    have himg_sub : BadS.image split ⊆
        (GoodS'.sigma (fun f' => Finset.univ.filter (fun h : P → Fin c => ¬ IsRainbow (patch P (extS' f') h) A))).map
          ⟨fun p => (p.1, p.2), fun p1 p2 h => by cases p1; cases p2; cases h; rfl⟩ := by
      intro pair hpair
      obtain ⟨f, hfBad, rfl⟩ := Finset.mem_image.mp hpair
      have hfK : IsRainbow (extS f) K := (Finset.mem_filter.mp hfBad).2.1
      have hfAll : ∀ B ∈ insert A F', ¬ IsRainbow (extS f) B := (Finset.mem_filter.mp hfBad).2.2
      have hagreeS' : ∀ x ∈ S', extS' (split f).1 x = extS f x := by
        intro x hxS'
        have hxS : x ∈ S := Finset.sdiff_subset hxS'
        simp [extS', extS, split, hxS', hxS]
      have hf'K : IsRainbow (extS' (split f).1) K := by
        intro u hu v hv huv
        rw [hagreeS' u (hKS' hu), hagreeS' v (hKS' hv)]
        exact hfK u hu v hv huv
      have hf'F' : ∀ B ∈ F', ¬ IsRainbow (extS' (split f).1) B := by
        intro B hBF' hrb
        apply hfAll B (Finset.mem_insert_of_mem hBF')
        intro u hu v hv huv
        rw [← hagreeS' u ((hF'sub B hBF').1 hu), ← hagreeS' v ((hF'sub B hBF').1 hv)]
        exact hrb u hu v hv huv
      have hbadA : ¬ IsRainbow (patch P (extS' (split f).1) (split f).2) A := by
        intro hrb
        apply hfAll A (Finset.mem_insert_self A F')
        intro u hu v hv huv
        rw [← hpatch_eq f u (hAS hu), ← hpatch_eq f v (hAS hv)]
        exact hrb u hu v hv huv
      rw [Finset.mem_map]
      refine ⟨⟨(split f).1, (split f).2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf'K, hf'F'⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbadA⟩⟩, rfl⟩
    have h2bad : 2 * BadS.card ≤ GoodS'.card * c ^ P.card := by
      calc 2 * BadS.card
        _ = 2 * (BadS.image split).card := by rw [Finset.card_image_of_injective _ hsplit_inj]
        _ ≤ 2 * (GoodS'.sigma (fun f' => Finset.univ.filter (fun h : P → Fin c => ¬ IsRainbow (patch P (extS' f') h) A))).card := by
          have := Finset.card_le_card himg_sub
          rw [Finset.card_map] at this
          exact Nat.mul_le_mul_left 2 this
        _ = 2 * ∑ f' ∈ GoodS', (Finset.univ.filter (fun h : P → Fin c => ¬ IsRainbow (patch P (extS' f') h) A)).card := by
          rw [Finset.card_sigma]
        _ = ∑ f' ∈ GoodS', 2 * (Finset.univ.filter (fun h : P → Fin c => ¬ IsRainbow (patch P (extS' f') h) A)).card :=
          Finset.mul_sum _ _ _
        _ ≤ ∑ _f' ∈ GoodS', c ^ P.card := by
          refine Finset.sum_le_sum (fun f' hf' => ?_)
          exact bad_ext_bound hl2 hlc A K hKA hAl (extS' f') (Finset.mem_filter.mp hf').2.1
        _ = GoodS'.card * c ^ P.card := by simp
    have hih := ih S' hKS' hF'sub hsf'
    have hcardS : S'.card + P.card = S.card := Finset.card_sdiff_add_card_eq_card hPS
    rw [Finset.card_insert_of_notMem hAF', pow_succ]
    calc 2 ^ F'.card * 2 * BadS.card
      _ = 2 ^ F'.card * (2 * BadS.card) := by ring
      _ ≤ 2 ^ F'.card * (GoodS'.card * c ^ P.card) := Nat.mul_le_mul_left _ h2bad
      _ = (2 ^ F'.card * GoodS'.card) * c ^ P.card := by ring
      _ ≤ c ^ S'.card * c ^ P.card := Nat.mul_le_mul_right _ hih
      _ = c ^ (S'.card + P.card) := (pow_add c S'.card P.card).symm
      _ = c ^ S.card := by rw [hcardS]

private lemma sunflower_bad_colorings {n c l : ℕ} (hl2 : 2 ≤ l) (hlc : l * (l - 1) ≤ c)
    (K : Finset (Fin n)) (F : Finset (Finset (Fin n)))
    (hcard : ∀ A ∈ F, A.card ≤ l) (hsf : IsSunflower F K) :
    2 ^ F.card *
      (Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f K ∧ ∀ A ∈ F, ¬ IsRainbow f A)).card ≤
      c ^ n := by
  have haux := sunflower_bad_colorings_aux hl2 hlc K F Finset.univ (Finset.subset_univ K)
    (fun A hA => ⟨Finset.subset_univ A, hcard A hA⟩) hsf
  let U : Finset (Fin n) := Finset.univ
  let e : (Fin n → Fin c) → (U → Fin c) := fun f x => f x.1
  have he_inj : Function.Injective e := by
    intro f1 f2 hEq
    funext x
    exact congrFun hEq ⟨x, Finset.mem_univ x⟩
  have hsub : (Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f K ∧ ∀ A ∈ F, ¬ IsRainbow f A)).image e ⊆
      Finset.univ.filter (fun f : U → Fin c =>
        let ext : Fin n → Fin c := fun x => if hx : x ∈ U then f ⟨x, hx⟩ else ⟨0, by
          have := two_le_mul_pred hl2
          omega⟩
        IsRainbow ext K ∧ ∀ A ∈ F, ¬ IsRainbow ext A) := by
    intro g hg
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa [e, U] using (Finset.mem_filter.mp hf).2
  have hle : (Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f K ∧ ∀ A ∈ F, ¬ IsRainbow f A)).card ≤
      (Finset.univ.filter (fun f : U → Fin c =>
        let ext : Fin n → Fin c := fun x => if hx : x ∈ U then f ⟨x, hx⟩ else ⟨0, by
          have := two_le_mul_pred hl2
          omega⟩
        IsRainbow ext K ∧ ∀ A ∈ F, ¬ IsRainbow ext A)).card := by
    rw [← Finset.card_image_of_injective _ he_inj]
    exact Finset.card_le_card hsub
  have hcardU : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
  rw [hcardU] at haux
  exact (Nat.mul_le_mul_left _ hle).trans haux

private lemma single_set_rainbow_ge {n c l : ℕ} (hl2 : 2 ≤ l) (hlc : l * (l - 1) ≤ c)
    (A : Finset (Fin n)) (hAl : A.card ≤ l) :
    c ^ n ≤ 2 * (Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f A)).card := by
  have hsf : IsSunflower ({A} : Finset (Finset (Fin n))) ∅ := by
    refine ⟨fun _ _ => Finset.empty_subset _, ?_⟩
    intro X hX Y hY hne
    rw [Finset.mem_singleton.mp hX, Finset.mem_singleton.mp hY] at hne
    exact (hne rfl).elim
  have hbad := sunflower_bad_colorings hl2 hlc ∅ {A} (fun X hX => by rw [Finset.mem_singleton.mp hX]; exact hAl) hsf
  simp only [Finset.card_singleton, pow_one, Finset.mem_singleton, forall_eq] at hbad
  have htriv : ∀ f : Fin n → Fin c, IsRainbow f ∅ := by
    intro f u hu; exact (Finset.notMem_empty u hu).elim
  have hfilt : (Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f ∅ ∧ ¬ IsRainbow f A)) =
      Finset.univ.filter (fun f : Fin n → Fin c => ¬ IsRainbow f A) := by
    ext f; simp [htriv f]
  rw [hfilt] at hbad
  have hdisj : Disjoint (Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f A))
      (Finset.univ.filter (fun f : Fin n → Fin c => ¬ IsRainbow f A)) := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    exact (Finset.mem_filter.mp hf2).2 (Finset.mem_filter.mp hf1).2
  have hun : Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f A) ∪
      Finset.univ.filter (fun f : Fin n → Fin c => ¬ IsRainbow f A) = Finset.univ := by
    ext f; simp [em]
  have hpart : (Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f A)).card +
      (Finset.univ.filter (fun f : Fin n → Fin c => ¬ IsRainbow f A)).card = c ^ n := by
    rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  omega

private def posEval {n : ℕ} (M : Finset (Finset (Fin n))) (S : Finset (Fin n)) : Prop :=
  ∃ A ∈ M, A ⊆ S

private def negEval {n c : ℕ} (M : Finset (Finset (Fin n))) (f : Fin n → Fin c) : Prop :=
  ∃ A ∈ M, IsRainbow f A

private instance {n c : ℕ} (M : Finset (Finset (Fin n))) (f : Fin n → Fin c) : Decidable (negEval M f) := by
  unfold negEval; infer_instance

private lemma exists_plucked {n c l p : ℕ} (hl2 : 2 ≤ l) (hp : 2 ≤ p) (hlc : l * (l - 1) ≤ c) :
    ∀ (sz : ℕ) (M : Finset (Finset (Fin n))),
      M.card ≤ sz →
      (∀ A ∈ M, A.card ≤ l) →
      ∃ M' : Finset (Finset (Fin n)),
        M'.card ≤ l.factorial * (p - 1) ^ l ∧
        (∀ A ∈ M', A.card ≤ l) ∧
        (∀ S : Finset (Fin n), posEval M S → posEval M' S) ∧
        2 ^ p * (Finset.univ.filter (fun f : Fin n → Fin c => negEval M' f ∧ ¬ negEval M f)).card ≤
          M.card * c ^ n := by
  intro sz
  induction sz with
  | zero =>
    intro M hMsz hcard
    have hM0 : M.card = 0 := Nat.eq_zero_of_le_zero hMsz
    refine ⟨M, by omega, hcard, fun _ h => h, ?_⟩
    have hem : Finset.univ.filter (fun f : Fin n → Fin c => negEval M f ∧ ¬ negEval M f) = ∅ := by
      ext f; simp
    rw [hem, Finset.card_empty, Nat.mul_zero]
    exact Nat.zero_le _
  | succ s ih =>
    intro M hMsz hcard
    by_cases hle : M.card ≤ l.factorial * (p - 1) ^ l
    · refine ⟨M, hle, hcard, fun _ h => h, ?_⟩
      have hem : Finset.univ.filter (fun f : Fin n → Fin c => negEval M f ∧ ¬ negEval M f) = ∅ := by
        ext f; simp
      rw [hem, Finset.card_empty, Nat.mul_zero]
      exact Nat.zero_le _
    · have hgt : l.factorial * (p - 1) ^ l < M.card := Nat.lt_of_not_ge hle
      obtain ⟨F, hFM, K, hFcard, hFsf⟩ := exists_sunflower l p M hp hcard hgt
      let M1 := insert K (M \ F)
      have hM1card : M1.card ≤ M.card - 1 := by
        have h1 : M1.card ≤ (M \ F).card + 1 := Finset.card_insert_le K (M \ F)
        have h2 : (M \ F).card = M.card - F.card := Finset.card_sdiff_of_subset hFM
        have h3 : p ≤ M.card := hFcard ▸ Finset.card_le_card hFM
        omega
      have hM1sz : M1.card ≤ s := by omega
      have hM1el : ∀ A ∈ M1, A.card ≤ l := by
        intro A hA
        rcases Finset.mem_insert.mp hA with rfl | hAsd
        · have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨B, hBF⟩ := hFne
          exact (Finset.card_le_card (hFsf.1 B hBF)).trans (hcard B (hFM hBF))
        · exact hcard A (Finset.mem_sdiff.mp hAsd).1
      obtain ⟨M', hM'card, hM'el, hM'pos, hM'neg⟩ := ih M1 hM1sz hM1el
      have hpos1 : ∀ S : Finset (Fin n), posEval M S → posEval M1 S := by
        intro S ⟨A, hAM, hAS⟩
        by_cases hAF : A ∈ F
        · exact ⟨K, Finset.mem_insert_self K _, (hFsf.1 A hAF).trans hAS⟩
        · exact ⟨A, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hAM, hAF⟩), hAS⟩
      have hneg1_sub : Finset.univ.filter (fun f : Fin n → Fin c => negEval M1 f ∧ ¬ negEval M f) ⊆
          Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f K ∧ ∀ A ∈ F, ¬ IsRainbow f A) := by
        intro f hf
        have ⟨⟨B, hBM1, hrbB⟩, hnotM⟩ := (Finset.mem_filter.mp hf).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ f, ?_, ?_⟩
        · rcases Finset.mem_insert.mp hBM1 with rfl | hBsd
          · exact hrbB
          · exact (hnotM ⟨B, (Finset.mem_sdiff.mp hBsd).1, hrbB⟩).elim
        · intro A hAF hrbA
          exact hnotM ⟨A, hFM hAF, hrbA⟩
      have hneg1 : 2 ^ p * (Finset.univ.filter (fun f : Fin n → Fin c => negEval M1 f ∧ ¬ negEval M f)).card ≤ c ^ n := by
        have hb := sunflower_bad_colorings hl2 hlc K F (fun A hA => hcard A (hFM hA)) hFsf
        rw [hFcard] at hb
        exact (Nat.mul_le_mul_left _ (Finset.card_le_card hneg1_sub)).trans hb
      have hneg_tri : Finset.univ.filter (fun f : Fin n → Fin c => negEval M' f ∧ ¬ negEval M f) ⊆
          Finset.univ.filter (fun f : Fin n → Fin c => negEval M' f ∧ ¬ negEval M1 f) ∪
          Finset.univ.filter (fun f : Fin n → Fin c => negEval M1 f ∧ ¬ negEval M f) := by
        intro f hf
        have ⟨hM'f, hnotMf⟩ := (Finset.mem_filter.mp hf).2
        by_cases hM1f : negEval M1 f
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hM1f, hnotMf⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hM'f, hM1f⟩)
      refine ⟨M', hM'card, hM'el, fun S hS => hM'pos S (hpos1 S hS), ?_⟩
      have hMpos : 1 ≤ M.card := by
        have h3 : p ≤ M.card := hFcard ▸ Finset.card_le_card hFM
        omega
      calc 2 ^ p * (Finset.univ.filter (fun f : Fin n → Fin c => negEval M' f ∧ ¬ negEval M f)).card
        _ ≤ 2 ^ p * ((Finset.univ.filter (fun f : Fin n → Fin c => negEval M' f ∧ ¬ negEval M1 f)).card +
            (Finset.univ.filter (fun f : Fin n → Fin c => negEval M1 f ∧ ¬ negEval M f)).card) :=
          Nat.mul_le_mul_left _ ((Finset.card_le_card hneg_tri).trans (Finset.card_union_le _ _))
        _ = 2 ^ p * (Finset.univ.filter (fun f : Fin n → Fin c => negEval M' f ∧ ¬ negEval M1 f)).card +
            2 ^ p * (Finset.univ.filter (fun f : Fin n → Fin c => negEval M1 f ∧ ¬ negEval M f)).card :=
          Nat.mul_add _ _ _
        _ ≤ M1.card * c ^ n + c ^ n := Nat.add_le_add hM'neg hneg1
        _ = (M1.card + 1) * c ^ n := by ring
        _ ≤ M.card * c ^ n := Nat.mul_le_mul_right _ (by omega)

private def edgeIdx (i j : ℕ) : ℕ := j * (j - 1) / 2 + i

private lemma tri_succ (j : ℕ) : (j + 1) * j / 2 = j * (j - 1) / 2 + j := by
  cases j with
  | zero => simp
  | succ r =>
    simp only [Nat.add_sub_cancel]
    have h : (r + 1 + 1) * (r + 1) = (r + 1) * r + 2 * (r + 1) := by ring
    rw [h, Nat.add_mul_div_left _ _ (by omega)]

private lemma tri_mono {a b : ℕ} (hab : a ≤ b) : a * (a - 1) / 2 ≤ b * (b - 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul hab (Nat.sub_le_sub_right hab 1))

private lemma edgeIdx_lt {n i j : ℕ} (hij : i < j) (hjn : j < n) :
    edgeIdx i j < n * (n - 1) / 2 := by
  unfold edgeIdx
  have h1 : j * (j - 1) / 2 + i < (j + 1) * j / 2 := by
    rw [tri_succ]; omega
  have h2 : (j + 1) * j / 2 ≤ n * (n - 1) / 2 := by
    have := tri_mono (a := j + 1) (b := n) (by omega)
    simpa using this
  omega

private lemma edgeIdx_inj {i1 j1 i2 j2 : ℕ} (h1 : i1 < j1) (h2 : i2 < j2)
    (heq : edgeIdx i1 j1 = edgeIdx i2 j2) : i1 = i2 ∧ j1 = j2 := by
  unfold edgeIdx at heq
  by_cases hj : j1 = j2
  · subst hj; exact ⟨by omega, rfl⟩
  · rcases Nat.lt_or_gt_of_ne hj with hlt | hgt
    · have hle : (j1 + 1) * j1 / 2 ≤ j2 * (j2 - 1) / 2 := by
        have := tri_mono (a := j1 + 1) (b := j2) (by omega)
        simpa using this
      rw [tri_succ] at hle
      omega
    · have hle : (j2 + 1) * j2 / 2 ≤ j1 * (j1 - 1) / 2 := by
        have := tri_mono (a := j2 + 1) (b := j1) (by omega)
        simpa using this
      rw [tri_succ] at hle
      omega

private lemma exists_edge_of_lt : ∀ (n w : ℕ), w < n * (n - 1) / 2 →
    ∃ i j : Fin n, (i : ℕ) < (j : ℕ) ∧ edgeIdx i j = w := by
  intro n
  induction n with
  | zero => intro w hw; simp at hw
  | succ r ih =>
    intro w hw
    have hr : (r + 1) * r / 2 = r * (r - 1) / 2 + r := tri_succ r
    simp only [Nat.add_sub_cancel] at hw
    rw [hr] at hw
    by_cases hlt : w < r * (r - 1) / 2
    · obtain ⟨i, j, hij, heq⟩ := ih w hlt
      exact ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, hij, heq⟩
    · refine ⟨⟨w - r * (r - 1) / 2, by omega⟩, ⟨r, by omega⟩, by dsimp; omega, ?_⟩
      unfold edgeIdx
      dsimp
      omega

private noncomputable def wirePair (n : ℕ) (w : Fin (n * (n - 1) / 2)) : Finset (Fin n) :=
  let h := exists_edge_of_lt n w.val w.isLt
  {Classical.choose h, Classical.choose (Classical.choose_spec h)}

private lemma wirePair_spec (n : ℕ) (w : Fin (n * (n - 1) / 2)) :
    ∃ i j : Fin n, (i : ℕ) < (j : ℕ) ∧ edgeIdx i j = w.val ∧ wirePair n w = {i, j} := by
  let h := exists_edge_of_lt n w.val w.isLt
  refine ⟨Classical.choose h, Classical.choose (Classical.choose_spec h),
    (Classical.choose_spec (Classical.choose_spec h)).1,
    (Classical.choose_spec (Classical.choose_spec h)).2, rfl⟩

private def xClique {n : ℕ} (S : Finset (Fin n)) : Fin (n * (n - 1) / 2) → Bool :=
  fun w => decide (∃ i j : Fin n, (i : ℕ) < (j : ℕ) ∧ edgeIdx i j = w.val ∧ i ∈ S ∧ j ∈ S)

private def xColor {n c : ℕ} (f : Fin n → Fin c) : Fin (n * (n - 1) / 2) → Bool :=
  fun w => decide (∃ i j : Fin n, (i : ℕ) < (j : ℕ) ∧ edgeIdx i j = w.val ∧ f i ≠ f j)

private lemma xClique_edge {n : ℕ} (S : Finset (Fin n)) (i j : Fin n) (hij : (i : ℕ) < (j : ℕ)) :
    (List.ofFn (xClique S)).getD (edgeIdx i j) false = true ↔ i ∈ S ∧ j ∈ S := by
  have hlt : edgeIdx i j < n * (n - 1) / 2 := edgeIdx_lt hij j.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp only [hlt, ↓reduceDIte, Option.getD_some, xClique, decide_eq_true_eq]
  constructor
  · rintro ⟨i', j', hij', heq, hi', hj'⟩
    obtain ⟨h1, h2⟩ := edgeIdx_inj hij' hij heq
    have hi : i' = i := Fin.ext h1
    have hj : j' = j := Fin.ext h2
    subst hi; subst hj; exact ⟨hi', hj'⟩
  · rintro ⟨hi, hj⟩
    exact ⟨i, j, hij, rfl, hi, hj⟩

private lemma xColor_edge {n c : ℕ} (f : Fin n → Fin c) (i j : Fin n) (hij : (i : ℕ) < (j : ℕ)) :
    (List.ofFn (xColor f)).getD (edgeIdx i j) false = true ↔ f i ≠ f j := by
  have hlt : edgeIdx i j < n * (n - 1) / 2 := edgeIdx_lt hij j.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp only [hlt, ↓reduceDIte, Option.getD_some, xColor, decide_eq_true_eq]
  constructor
  · rintro ⟨i', j', hij', heq, hne⟩
    obtain ⟨h1, h2⟩ := edgeIdx_inj hij' hij heq
    have hi : i' = i := Fin.ext h1
    have hj : j' = j := Fin.ext h2
    subst hi; subst hj; exact hne
  · intro hne
    exact ⟨i, j, hij, rfl, hne⟩

private def wiresFrom (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

private lemma wiresFrom_len (gs : List Gate) : ∀ x : List Bool, (wiresFrom gs x).length = x.length + gs.length := by
  induction gs with
  | nil => intro x; simp [wiresFrom]
  | cons g gs ih =>
    intro x
    change (wiresFrom gs (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)])).length = x.length + (gs.length + 1)
    rw [ih]
    simp; omega

private lemma wiresFrom_append (gs1 gs2 : List Gate) (x : List Bool) :
    wiresFrom (gs1 ++ gs2) x = wiresFrom gs2 (wiresFrom gs1 x) := by
  simp [wiresFrom, List.foldl_append]

private lemma getD_append_singleton {α : Type*} (l : List α) (a d : α) (w : ℕ) :
    (l ++ [a]).getD w d = if w < l.length then l.getD w d else if w = l.length then a else d := by
  by_cases hlt : w < l.length
  · simp only [hlt, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
  · simp only [hlt, ↓reduceIte]
    by_cases heq : w = l.length
    · subst heq
      simp [List.getD_eq_getElem?_getD]
    · simp only [heq, ↓reduceIte, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by simp; omega)]
      rfl

private lemma card_superset_ksets {n k : ℕ} (T : Finset (Fin n)) (hTk : T.card ≤ k) :
    ((Finset.univ : Finset (Fin n)).powersetCard k |>.filter (fun S => T ⊆ S)).card =
      Nat.choose (n - T.card) (k - T.card) := by
  let lhs := (Finset.univ : Finset (Fin n)).powersetCard k |>.filter (fun S => T ⊆ S)
  let rhs := ((Finset.univ : Finset (Fin n)) \ T).powersetCard (k - T.card)
  have hcard : lhs.card = rhs.card := by
    refine Finset.card_bij (fun S _ => S \ T) ?_ ?_ ?_
    · intro S hS
      have hSp := (Finset.mem_filter.mp hS).1
      have hTS := (Finset.mem_filter.mp hS).2
      have hSc : S.card = k := (Finset.mem_powersetCard.mp hSp).2
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ S) (by rfl), ?_⟩
      rw [Finset.card_sdiff_of_subset hTS, hSc]
    · intro S1 hS1 S2 hS2 hEq
      have h1 := (Finset.mem_filter.mp hS1).2
      have h2 := (Finset.mem_filter.mp hS2).2
      have := congrArg (· ∪ T) hEq
      rwa [Finset.sdiff_union_of_subset h1, Finset.sdiff_union_of_subset h2] at this
    · intro R hR
      have hRsub : R ⊆ Finset.univ \ T := (Finset.mem_powersetCard.mp hR).1
      have hRc : R.card = k - T.card := (Finset.mem_powersetCard.mp hR).2
      have hdisj : Disjoint R T := by
        rw [Finset.disjoint_left]
        intro x hxR hxT
        exact (Finset.mem_sdiff.mp (hRsub hxR)).2 hxT
      refine ⟨R ∪ T, ?_, Finset.union_sdiff_cancel_right hdisj⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
      rw [Finset.card_union_of_disjoint hdisj, hRc]
      omega
  rw [hcard, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin]

private lemma approx_gates {n c k l p : ℕ}
    (hl2 : 2 ≤ l) (hp : 2 ≤ p) (hlc : l * (l - 1) ≤ c) (_hck : c < k) (hkn : k ≤ n)
    (gs : List Gate) (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    let m := l.factorial * (p - 1) ^ l
    ∃ (approx : List (Finset (Finset (Fin n))))
      (errPos : Finset (Finset (Fin n)))
      (errNeg : Finset (Fin n → Fin c)),
      approx.length = n * (n - 1) / 2 + gs.length ∧
      (∀ M ∈ approx, M.card ≤ m ∧ ∀ A ∈ M, A.card ≤ l) ∧
      errPos.card ≤ gs.length * (m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1))) ∧
      2 ^ p * errNeg.card ≤ gs.length * (m ^ 2 * c ^ n) ∧
      (∀ S : Finset (Fin n), S.card = k → S ∉ errPos → ∀ w : ℕ,
        (wiresFrom gs (List.ofFn (xClique S))).getD w false = true → posEval (approx.getD w ∅) S) ∧
      (∀ f : Fin n → Fin c, f ∉ errNeg → ∀ w : ℕ,
        negEval (approx.getD w ∅) f → (wiresFrom gs (List.ofFn (xColor f))).getD w false = true) := by
  intro m
  have hm2 : 2 ≤ m := by
    have h1 : 2 ≤ l.factorial := by
      obtain ⟨r, rfl⟩ : ∃ r, l = r + 2 := ⟨l - 2, by omega⟩
      have hrp : 1 ≤ r.factorial := Nat.factorial_pos r
      simp only [Nat.factorial_succ]
      have hmid : 1 ≤ (r + 1) * r.factorial := (by omega : 1 ≤ 1 * 1).trans (Nat.mul_le_mul (by omega) hrp)
      exact (by omega : 2 ≤ 2 * 1).trans (Nat.mul_le_mul (by omega) hmid)
    have h2 : 1 ≤ (p - 1) ^ l := Nat.one_le_pow l (p - 1) (by omega)
    exact (by omega : 2 ≤ 2 * 1).trans (Nat.mul_le_mul h1 h2)
  induction gs using List.reverseRecOn with
  | nil =>
    let initA : List (Finset (Finset (Fin n))) := List.ofFn (fun w : Fin (n * (n - 1) / 2) => {wirePair n w})
    refine ⟨initA, ∅, ∅, by simp [initA], ?_, by simp, by simp, ?_, ?_⟩
    · intro M hM
      rw [List.mem_ofFn] at hM
      obtain ⟨w, rfl⟩ := hM
      refine ⟨by simp; omega, ?_⟩
      intro A hA
      rw [Finset.mem_singleton.mp hA]
      obtain ⟨i, j, _, _, hwp⟩ := wirePair_spec n w
      rw [hwp]
      exact (Finset.card_le_two).trans hl2
    · intro S _ _ w hw
      simp only [wiresFrom, List.foldl_nil] at hw
      by_cases hlt : w < n * (n - 1) / 2
      · obtain ⟨i, j, hij, heq, hwp⟩ := wirePair_spec n ⟨w, hlt⟩
        have hgetA : initA.getD w ∅ = {{i, j}} := by
          simp only [initA, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some, hwp]
        rw [hgetA]
        dsimp at heq; rw [← heq, xClique_edge S i j hij] at hw
        refine ⟨{i, j}, Finset.mem_singleton_self _, ?_⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz2
        · exact hw.1
        · rw [Finset.mem_singleton.mp hz2]; exact hw.2
      · rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hw
        simp [hlt] at hw
    · intro f _ w hw
      simp only [wiresFrom, List.foldl_nil]
      by_cases hlt : w < n * (n - 1) / 2
      · obtain ⟨i, j, hij, heq, hwp⟩ := wirePair_spec n ⟨w, hlt⟩
        have hgetA : initA.getD w ∅ = {{i, j}} := by
          simp only [initA, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some, hwp]
        rw [hgetA] at hw
        obtain ⟨A, hA, hrb⟩ := hw
        rw [Finset.mem_singleton.mp hA] at hrb
        have hneij : i ≠ j := fun h => by subst h; omega
        have hfi : f i ≠ f j := hrb i (Finset.mem_insert_self i _) j (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)) hneij
        dsimp at heq; rw [← heq, xColor_edge f i j hij]
        exact hfi
      · have hgetA : initA.getD w ∅ = ∅ := by
          simp only [initA, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_none]
        rw [hgetA] at hw
        obtain ⟨A, hA, _⟩ := hw
        exact (Finset.notMem_empty A hA).elim
  | append_singleton gs g ih =>
    have hgs' : ∀ g' ∈ gs, g'.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g'.inputs.length ≤ 2 :=
      fun g' hg' => hgs g' (List.mem_append_left [g] hg')
    have hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 :=
      hgs g (List.mem_append_right gs (List.mem_singleton_self g))
    obtain ⟨approx, errPos, errNeg, hAlen, hAok, hPosc, hNegc, hPosInv, hNegInv⟩ := ih hgs'
    have hget_ok : ∀ u : ℕ, (approx.getD u ∅).card ≤ m ∧ ∀ A ∈ approx.getD u ∅, A.card ≤ l := by
      intro u
      by_cases hu : u < approx.length
      · have hmem : approx.getD u ∅ ∈ approx := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]
          exact List.getElem_mem hu
        exact hAok _ hmem
      · have hnil : approx.getD u ∅ = ∅ := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hu)]; rfl
        rw [hnil]; simp
    have hstep_exists : ∃ (Mnew : Finset (Finset (Fin n)))
        (dPos : Finset (Finset (Fin n)))
        (dNeg : Finset (Fin n → Fin c)),
        (Mnew.card ≤ m ∧ ∀ A ∈ Mnew, A.card ≤ l) ∧
        dPos.card ≤ m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1)) ∧
        2 ^ p * dNeg.card ≤ m ^ 2 * c ^ n ∧
        (∀ S : Finset (Fin n), S.card = k → S ∉ errPos → S ∉ dPos →
          g.op.eval (g.inputs.map fun i => (wiresFrom gs (List.ofFn (xClique S))).getD i false) = true →
          posEval Mnew S) ∧
        (∀ f : Fin n → Fin c, f ∉ errNeg → f ∉ dNeg →
          negEval Mnew f →
          g.op.eval (g.inputs.map fun i => (wiresFrom gs (List.ofFn (xColor f))).getD i false) = true) := by
      have hlen2 : g.inputs.length ≤ 2 := hg.2
      have hop : g.op = GateOp.and ∨ g.op = GateOp.or := by
        simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hg.1
      match hin : g.inputs with
      | [] =>
        rcases hop with h1 | h2
        · refine ⟨{∅}, ∅, ∅, ⟨by simp; omega, fun A hA => by rw [Finset.mem_singleton.mp hA]; simp⟩,
            by simp, by simp, ?_, ?_⟩
          · intro S _ _ _ _; exact ⟨∅, Finset.mem_singleton_self ∅, Finset.empty_subset S⟩
          · intro f _ _ _; simp [h1, GateOp.eval]
        · refine ⟨∅, ∅, ∅, ⟨by simp, fun A hA => (Finset.notMem_empty A hA).elim⟩,
            by simp, by simp, ?_, ?_⟩
          · intro S _ _ _ hval; simp [h2, GateOp.eval] at hval
          · intro f _ _ ⟨A, hA, _⟩; exact (Finset.notMem_empty A hA).elim
      | [u] =>
        refine ⟨approx.getD u ∅, ∅, ∅, hget_ok u, by simp, by simp, ?_, ?_⟩
        · intro S hSk hS _ hval
          have hu : (wiresFrom gs (List.ofFn (xClique S))).getD u false = true := by
            rcases hop with h1 | h1 <;> simpa [h1, GateOp.eval] using hval
          exact hPosInv S hSk hS u hu
        · intro f hf _ hne
          have hu := hNegInv f hf u hne
          rcases hop with h1 | h1 <;> simpa [h1, GateOp.eval] using hu
      | [u, v] =>
        let Mu := approx.getD u ∅
        let Mv := approx.getD v ∅
        have hMu := hget_ok u
        have hMv := hget_ok v
        rcases hop with h1 | h2
        · let ProdU := (Mu ×ˢ Mv).image (fun ab => ab.1 ∪ ab.2)
          let Keep := ProdU.filter (fun T => T.card ≤ l)
          let Drop := ProdU.filter (fun T => l < T.card)
          have hProd_card : ProdU.card ≤ m ^ 2 := by
            calc ProdU.card
              _ ≤ (Mu ×ˢ Mv).card := Finset.card_image_le
              _ = Mu.card * Mv.card := Finset.card_product Mu Mv
              _ ≤ m * m := Nat.mul_le_mul hMu.1 hMv.1
              _ = m ^ 2 := by ring
          have hKeep_card : Keep.card ≤ m ^ 2 := (Finset.card_filter_le _ _).trans hProd_card
          have hDrop_card : Drop.card ≤ m ^ 2 := (Finset.card_filter_le _ _).trans hProd_card
          obtain ⟨Mnew, hMnew_c, hMnew_el, hMnew_pos, hMnew_neg⟩ :=
            exists_plucked (c := c) hl2 hp hlc Keep.card Keep le_rfl (fun T hT => (Finset.mem_filter.mp hT).2)
          let dPos := ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => ∃ T ∈ Drop, T ⊆ S)
          let dNeg := Finset.univ.filter (fun f : Fin n → Fin c => negEval Mnew f ∧ ¬ negEval Keep f)
          have hdPos_card : dPos.card ≤ m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1)) := by
            have hsub : dPos ⊆ Drop.biUnion (fun T => ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => T ⊆ S)) := by
              intro S hS
              have ⟨hSp, T, hTD, hTS⟩ := Finset.mem_filter.mp hS
              exact Finset.mem_biUnion.mpr ⟨T, hTD, Finset.mem_filter.mpr ⟨hSp, hTS⟩⟩
            have hTle : ∀ T ∈ Drop,
                (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => T ⊆ S)).card ≤
                  Nat.choose (n - (l + 1)) (k - (l + 1)) := by
              intro T hTD
              have hTl : l + 1 ≤ T.card := (Finset.mem_filter.mp hTD).2
              by_cases hTk : T.card ≤ k
              · rw [card_superset_ksets T hTk]
                exact choose_drop_le hkn hTl hTk
              · have hem : ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => T ⊆ S) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]
                  intro S hSp hTS
                  have hSc : S.card = k := (Finset.mem_powersetCard.mp hSp).2
                  have := Finset.card_le_card hTS
                  omega
                rw [hem, Finset.card_empty]
                exact Nat.zero_le _
            calc dPos.card
              _ ≤ (Drop.biUnion (fun T => ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => T ⊆ S))).card :=
                Finset.card_le_card hsub
              _ ≤ ∑ T ∈ Drop, (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => T ⊆ S)).card :=
                Finset.card_biUnion_le
              _ ≤ ∑ _T ∈ Drop, Nat.choose (n - (l + 1)) (k - (l + 1)) := Finset.sum_le_sum hTle
              _ = Drop.card * Nat.choose (n - (l + 1)) (k - (l + 1)) := by simp
              _ ≤ m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1)) := Nat.mul_le_mul_right _ hDrop_card
          refine ⟨Mnew, dPos, dNeg, ⟨hMnew_c, hMnew_el⟩, hdPos_card,
            hMnew_neg.trans (Nat.mul_le_mul_right _ hKeep_card), ?_, ?_⟩
          · intro S hSk hS hSd hval
            simp only [h1, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true, Bool.and_eq_true] at hval
            obtain ⟨A, hAMu, hAS⟩ := hPosInv S hSk hS u hval.1
            obtain ⟨B, hBMv, hBS⟩ := hPosInv S hSk hS v hval.2
            have hUmem : A ∪ B ∈ ProdU :=
              Finset.mem_image.mpr ⟨(A, B), Finset.mem_product.mpr ⟨hAMu, hBMv⟩, rfl⟩
            have hUsub : A ∪ B ⊆ S := Finset.union_subset hAS hBS
            have hUle : (A ∪ B).card ≤ l := by
              by_contra hgt
              have hlt : l < (A ∪ B).card := Nat.lt_of_not_ge hgt
              apply hSd
              exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hSk⟩,
                A ∪ B, Finset.mem_filter.mpr ⟨hUmem, hlt⟩, hUsub⟩
            exact hMnew_pos S ⟨A ∪ B, Finset.mem_filter.mpr ⟨hUmem, hUle⟩, hUsub⟩
          · intro f hf hfd hne
            have hKeepf : negEval Keep f := by
              by_contra hnot
              exact hfd (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hne, hnot⟩)
            obtain ⟨T, hTKeep, hrbT⟩ := hKeepf
            obtain ⟨⟨A, B⟩, hAB, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hTKeep).1
            have hAMu : A ∈ Mu := (Finset.mem_product.mp hAB).1
            have hBMv : B ∈ Mv := (Finset.mem_product.mp hAB).2
            have hrbA : IsRainbow f A := fun x hx y hy hxy =>
              hrbT x (Finset.mem_union_left B hx) y (Finset.mem_union_left B hy) hxy
            have hrbB : IsRainbow f B := fun x hx y hy hxy =>
              hrbT x (Finset.mem_union_right A hx) y (Finset.mem_union_right A hy) hxy
            have hu := hNegInv f hf u ⟨A, hAMu, hrbA⟩
            have hv := hNegInv f hf v ⟨B, hBMv, hrbB⟩
            simp only [h1, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true, hu, hv]
        · let U := Mu ∪ Mv
          have hUcard : U.card ≤ m ^ 2 := by
            calc U.card
              _ ≤ Mu.card + Mv.card := Finset.card_union_le Mu Mv
              _ ≤ m + m := Nat.add_le_add hMu.1 hMv.1
              _ = 2 * m := by ring
              _ ≤ m * m := Nat.mul_le_mul_right m hm2
              _ = m ^ 2 := by ring
          have hUel : ∀ A ∈ U, A.card ≤ l := by
            intro A hA
            rcases Finset.mem_union.mp hA with h1 | h2
            · exact hMu.2 A h1
            · exact hMv.2 A h2
          obtain ⟨Mnew, hMnew_c, hMnew_el, hMnew_pos, hMnew_neg⟩ :=
            exists_plucked (c := c) hl2 hp hlc U.card U le_rfl hUel
          let dNeg := Finset.univ.filter (fun f : Fin n → Fin c => negEval Mnew f ∧ ¬ negEval U f)
          refine ⟨Mnew, ∅, dNeg, ⟨hMnew_c, hMnew_el⟩, by simp,
            hMnew_neg.trans (Nat.mul_le_mul_right _ hUcard), ?_, ?_⟩
          · intro S hSk hS _ hval
            simp only [h2, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false, Bool.or_eq_true] at hval
            rcases hval with hu | hv
            · obtain ⟨A, hAMu, hAS⟩ := hPosInv S hSk hS u hu
              exact hMnew_pos S ⟨A, Finset.mem_union_left Mv hAMu, hAS⟩
            · obtain ⟨B, hBMv, hBS⟩ := hPosInv S hSk hS v hv
              exact hMnew_pos S ⟨B, Finset.mem_union_right Mu hBMv, hBS⟩
          · intro f hf hfd hne
            have hUf : negEval U f := by
              by_contra hnot
              exact hfd (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hne, hnot⟩)
            obtain ⟨A, hAU, hrbA⟩ := hUf
            rcases Finset.mem_union.mp hAU with hAMu | hAMv
            · have hu := hNegInv f hf u ⟨A, hAMu, hrbA⟩
              simp only [h2, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false, hu, Bool.true_or]
            · have hv := hNegInv f hf v ⟨A, hAMv, hrbA⟩
              simp only [h2, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false, hv, Bool.or_true]
      | _ :: _ :: _ :: _ =>
        simp [hin] at hlen2
    obtain ⟨Mnew, dPos, dNeg, hMnewOk, hdPos_c, hdNeg_c, hStepPos, hStepNeg⟩ := hstep_exists
    refine ⟨approx ++ [Mnew], errPos ∪ dPos, errNeg ∪ dNeg, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hAlen]; omega
    · intro M hM
      rcases List.mem_append.mp hM with h1 | h2
      · exact hAok M h1
      · rw [List.mem_singleton.mp h2]; exact hMnewOk
    · calc (errPos ∪ dPos).card
        _ ≤ errPos.card + dPos.card := Finset.card_union_le _ _
        _ ≤ gs.length * (m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1))) +
            m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1)) := Nat.add_le_add hPosc hdPos_c
        _ = (gs.length + 1) * (m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1))) := by ring
        _ = (gs ++ [g]).length * (m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1))) := by simp
    · calc 2 ^ p * (errNeg ∪ dNeg).card
        _ ≤ 2 ^ p * (errNeg.card + dNeg.card) := Nat.mul_le_mul_left _ (Finset.card_union_le _ _)
        _ = 2 ^ p * errNeg.card + 2 ^ p * dNeg.card := Nat.mul_add _ _ _
        _ ≤ gs.length * (m ^ 2 * c ^ n) + m ^ 2 * c ^ n := Nat.add_le_add hNegc hdNeg_c
        _ = (gs.length + 1) * (m ^ 2 * c ^ n) := by ring
        _ = (gs ++ [g]).length * (m ^ 2 * c ^ n) := by simp
    · intro S hSk hS w hw
      have hS1 : S ∉ errPos := fun h => hS (Finset.mem_union_left dPos h)
      have hS2 : S ∉ dPos := fun h => hS (Finset.mem_union_right errPos h)
      rw [wiresFrom_append] at hw
      change (wiresFrom gs (List.ofFn (xClique S)) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom gs (List.ofFn (xClique S))).getD i false)]).getD w false = true at hw
      have hWlen : (wiresFrom gs (List.ofFn (xClique S))).length = approx.length := by
        rw [wiresFrom_len, List.length_ofFn, hAlen]
      rw [getD_append_singleton, hWlen] at hw
      rw [getD_append_singleton]
      by_cases hlt : w < approx.length
      · simp only [hlt, ↓reduceIte] at hw ⊢
        exact hPosInv S hSk hS1 w hw
      · simp only [hlt, ↓reduceIte] at hw ⊢
        by_cases heq : w = approx.length
        · simp only [heq, ↓reduceIte] at hw ⊢
          exact hStepPos S hSk hS1 hS2 hw
        · simp only [heq, ↓reduceIte] at hw
          exact (Bool.false_ne_true hw).elim
    · intro f hf w hw
      have hf1 : f ∉ errNeg := fun h => hf (Finset.mem_union_left dNeg h)
      have hf2 : f ∉ dNeg := fun h => hf (Finset.mem_union_right errNeg h)
      rw [wiresFrom_append]
      change (wiresFrom gs (List.ofFn (xColor f)) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom gs (List.ofFn (xColor f))).getD i false)]).getD w false = true
      have hWlen : (wiresFrom gs (List.ofFn (xColor f))).length = approx.length := by
        rw [wiresFrom_len, List.length_ofFn, hAlen]
      rw [getD_append_singleton, hWlen]
      rw [getD_append_singleton] at hw
      by_cases hlt : w < approx.length
      · simp only [hlt, ↓reduceIte] at hw ⊢
        exact hNegInv f hf1 w hw
      · simp only [hlt, ↓reduceIte] at hw ⊢
        by_cases heq : w = approx.length
        · simp only [heq, ↓reduceIte] at hw ⊢
          exact hStepNeg f hf1 hf2 hw
        · simp only [heq, ↓reduceIte] at hw
          obtain ⟨A, hA, _⟩ := hw
          exact (Finset.notMem_empty A hA).elim

theorem solve : ∀ (n c k l : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ≤ l → l * (l - 1) ≤ c → c < k → PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin (n * (n - 1) / 2) → Bool, (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) → C.eval (List.ofFn x) = true) → (∀ x : Fin (n * (n - 1) / 2) → Bool, (∃ f : Fin n → Fin c, ∀ i j : Fin n, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → f i ≠ f j) → C.eval (List.ofFn x) = false) → (n / (16 * k * l ^ 4 * (Nat.log 2 n + 1) ^ 2)) ^ l ≤ C.size := by
  intro n c k l C hl2 hlc hck hmono hPos hNeg
  let L := Nat.log 2 n + 1
  let Q := n / (16 * k * l ^ 4 * L ^ 2)
  change Q ^ l ≤ C.size
  by_cases hQ0 : Q = 0
  · rw [hQ0, zero_pow (by omega)]
    exact Nat.zero_le _
  · have hQ1 : 1 ≤ Q := Nat.pos_of_ne_zero hQ0
    have hQn : Q * (16 * k * l ^ 4 * L ^ 2) ≤ n := by
      have := Nat.div_mul_le_self n (16 * k * l ^ 4 * L ^ 2)
      exact this
    have hc2 : 2 ≤ c := by
      have := two_le_mul_pred hl2
      omega
    have hk3 : 3 ≤ k := by omega
    have hL1 : 1 ≤ L := by omega
    have hl4 : 16 ≤ l ^ 4 := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ l ^ 4 := Nat.pow_le_pow_left hl2 4
    have hkn_lt : k < n := by
      have h1 : 16 * k * l ^ 4 * L ^ 2 ≤ n := by
        calc 16 * k * l ^ 4 * L ^ 2 = 1 * (16 * k * l ^ 4 * L ^ 2) := by ring
          _ ≤ Q * (16 * k * l ^ 4 * L ^ 2) := Nat.mul_le_mul_right _ hQ1
          _ ≤ n := hQn
      have hL2 : 1 ≤ L ^ 2 := (by omega : 1 ≤ 1 * 1).trans (by rw [sq]; exact Nat.mul_le_mul hL1 hL1)
      have h16k : 16 * k * 16 * 1 ≤ 16 * k * l ^ 4 * L ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left (16 * k) hl4) hL2
      omega
    have hkn : k ≤ n := Nat.le_of_lt hkn_lt
    have hl1k : l + 1 ≤ k := by
      have := le_mul_pred_of_two_le hl2
      omega
    let p := 1 + 3 * l * L
    have hp2 : 2 ≤ p := by
      have : 6 ≤ 3 * l * L := by nlinarith
      omega
    let m := l.factorial * (p - 1) ^ l
    by_contra hlt_size
    have hsz : C.size ≤ Q ^ l := by omega
    obtain ⟨approx, errPos, errNeg, hAlen, hAok, hPosc, hNegc, hPosInv, hNegInv⟩ :=
      approx_gates (c := c) hl2 hp2 hlc hck hkn C.gates hmono
    have hpm : p - 1 = 3 * l * L := by omega
    have hm_le : m ≤ (3 * l ^ 2 * L) ^ l := by
      calc m = l.factorial * (3 * l * L) ^ l := by simp [m, hpm]
        _ ≤ l ^ l * (3 * l * L) ^ l := Nat.mul_le_mul_right _ (factorial_le_pow l)
        _ = (l * (3 * l * L)) ^ l := (Nat.mul_pow _ _ _).symm
        _ = (3 * l ^ 2 * L) ^ l := by congr 1; ring
    have hm2_le : m ^ 2 ≤ (9 * l ^ 4 * L ^ 2) ^ l := by
      calc m ^ 2 = m * m := by ring
        _ ≤ (3 * l ^ 2 * L) ^ l * (3 * l ^ 2 * L) ^ l := Nat.mul_le_mul hm_le hm_le
        _ = ((3 * l ^ 2 * L) * (3 * l ^ 2 * L)) ^ l := (Nat.mul_pow _ _ _).symm
        _ = (9 * l ^ 4 * L ^ 2) ^ l := by congr 1; ring
    let Mout := approx.getD C.output ∅
    have hMout_ok : Mout.card ≤ m ∧ ∀ A ∈ Mout, A.card ≤ l := by
      by_cases ho : C.output < approx.length
      · have hmem : Mout ∈ approx := by
          dsimp only [Mout]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ho]
          exact List.getElem_mem ho
        exact hAok _ hmem
      · have hnil : Mout = ∅ := by
          dsimp only [Mout]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt ho)]; rfl
        rw [hnil]; simp
    by_cases hMout_em : Mout = ∅
    · have hchoose_pos : 0 < Nat.choose n k := Nat.choose_pos hkn
      have hn_pos : 0 < n := by omega
      have hbase_le : Q * (9 * k * l ^ 4 * L ^ 2) ≤ n := by
        have h916 : 9 * k * l ^ 4 * L ^ 2 ≤ 16 * k * l ^ 4 * L ^ 2 := by
          calc 9 * k * l ^ 4 * L ^ 2 = 9 * (k * l ^ 4 * L ^ 2) := by ring
            _ ≤ 16 * (k * l ^ 4 * L ^ 2) := Nat.mul_le_mul_right _ (by omega)
            _ = 16 * k * l ^ 4 * L ^ 2 := by ring
        exact (Nat.mul_le_mul_left Q h916).trans hQn
      have hnum_lt : C.size * m ^ 2 * k ^ (l + 1) < n ^ (l + 1) := by
        calc C.size * m ^ 2 * k ^ (l + 1)
          _ ≤ Q ^ l * (9 * l ^ 4 * L ^ 2) ^ l * k ^ (l + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hsz hm2_le)
          _ = (Q ^ l * (9 * l ^ 4 * L ^ 2) ^ l * k ^ l) * k := by rw [pow_succ]; ring
          _ = (Q * (9 * l ^ 4 * L ^ 2) * k) ^ l * k := by rw [← Nat.mul_pow, ← Nat.mul_pow]
          _ = (Q * (9 * k * l ^ 4 * L ^ 2)) ^ l * k := by congr 2; ring
          _ ≤ n ^ l * k := Nat.mul_le_mul_right k (Nat.pow_le_pow_left hbase_le l)
          _ < n ^ l * n := Nat.mul_lt_mul_of_pos_left hkn_lt (Nat.pow_pos hn_pos)
          _ = n ^ (l + 1) := (pow_succ n l).symm
      have herr_lt : errPos.card < Nat.choose n k := by
        have hmul : errPos.card * n ^ (l + 1) < Nat.choose n k * n ^ (l + 1) := by
          calc errPos.card * n ^ (l + 1)
            _ ≤ (C.gates.length * (m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1)))) * n ^ (l + 1) :=
              Nat.mul_le_mul_right _ hPosc
            _ = (C.size * m ^ 2) * (Nat.choose (n - (l + 1)) (k - (l + 1)) * n ^ (l + 1)) := by
              change (C.size * (m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1)))) * n ^ (l + 1) = _; ring
            _ ≤ (C.size * m ^ 2) * (Nat.choose n k * k ^ (l + 1)) :=
              Nat.mul_le_mul_left _ (choose_drop_mul_le n k (l + 1) hkn hl1k)
            _ = Nat.choose n k * (C.size * m ^ 2 * k ^ (l + 1)) := by ring
            _ < Nat.choose n k * n ^ (l + 1) := Nat.mul_lt_mul_of_pos_left hnum_lt hchoose_pos
        exact Nat.lt_of_mul_lt_mul_right hmul
      have hcard_k : ((Finset.univ : Finset (Fin n)).powersetCard k).card = Nat.choose n k := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      have hnot_sub : ¬ ((Finset.univ : Finset (Fin n)).powersetCard k ⊆ errPos) := by
        intro hsub
        have := Finset.card_le_card hsub
        omega
      obtain ⟨S, hSk_mem, hSnot⟩ := Finset.not_subset.mp hnot_sub
      have hSk : S.card = k := (Finset.mem_powersetCard.mp hSk_mem).2
      have hCtrue : C.eval (List.ofFn (xClique S)) = true := by
        apply hPos (xClique S)
        refine ⟨S, hSk, ?_⟩
        intro i hi j hj hij
        exact (xClique_edge S i j hij).mpr ⟨hi, hj⟩
      have hposOut := hPosInv S hSk hSnot C.output hCtrue
      change posEval Mout S at hposOut
      rw [hMout_em] at hposOut
      obtain ⟨A, hA, _⟩ := hposOut
      exact Finset.notMem_empty A hA
    · have hMout_ne : Mout.Nonempty := Finset.nonempty_iff_ne_empty.mpr hMout_em
      obtain ⟨A0, hA0⟩ := hMout_ne
      have hhalf : c ^ n ≤ 2 * (Finset.univ.filter (fun f : Fin n → Fin c => negEval Mout f)).card := by
        have h1 := single_set_rainbow_ge hl2 hlc A0 (hMout_ok.2 A0 hA0)
        have hsub : Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f A0) ⊆
            Finset.univ.filter (fun f : Fin n → Fin c => negEval Mout f) := by
          intro f hf
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ f, A0, hA0, (Finset.mem_filter.mp hf).2⟩
        exact h1.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))
      have hQbase : Q * (9 * l ^ 4 * L ^ 2) ≤ n := by
        have h916 : 9 * l ^ 4 * L ^ 2 ≤ 16 * k * l ^ 4 * L ^ 2 := by
          have h9k : 9 ≤ 16 * k := by omega
          calc 9 * l ^ 4 * L ^ 2 = 9 * (l ^ 4 * L ^ 2) := by ring
            _ ≤ (16 * k) * (l ^ 4 * L ^ 2) := Nat.mul_le_mul_right _ h9k
            _ = 16 * k * l ^ 4 * L ^ 2 := by ring
        exact (Nat.mul_le_mul_left Q h916).trans hQn
      have hn_lt_2L : n < 2 ^ L := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
      have h2p_gt : 2 * (C.size * m ^ 2) < 2 ^ p := by
        have h1 : C.size * m ^ 2 ≤ n ^ l := by
          calc C.size * m ^ 2
            _ ≤ Q ^ l * (9 * l ^ 4 * L ^ 2) ^ l := Nat.mul_le_mul hsz hm2_le
            _ = (Q * (9 * l ^ 4 * L ^ 2)) ^ l := (Nat.mul_pow _ _ _).symm
            _ ≤ n ^ l := Nat.pow_le_pow_left hQbase l
        have h2 : n ^ l < (2 ^ L) ^ l := Nat.pow_lt_pow_left hn_lt_2L (by omega)
        have h3 : (2 ^ L) ^ l ≤ 2 ^ (3 * l * L) := by
          rw [← pow_mul]
          have hle_exp : L * l ≤ 3 * l * L := by
            calc L * l = 1 * (l * L) := by ring
              _ ≤ 3 * (l * L) := Nat.mul_le_mul_right (l * L) (by omega)
              _ = 3 * l * L := by ring
          exact Nat.pow_le_pow_right (by omega) hle_exp
        have hlt1 : C.size * m ^ 2 < 2 ^ (3 * l * L) := lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
        have hp_eq : 2 ^ p = 2 * 2 ^ (3 * l * L) := by
          dsimp only [p]; rw [pow_add, pow_one]
        rw [hp_eq]
        exact Nat.mul_lt_mul_of_pos_left hlt1 (by omega)
      have hc_pow_pos : 0 < c ^ n := Nat.pow_pos (by omega)
      have herr_lt : 2 * errNeg.card < c ^ n := by
        have hmul : 2 ^ p * (2 * errNeg.card) < 2 ^ p * c ^ n := by
          calc 2 ^ p * (2 * errNeg.card)
            _ = 2 * (2 ^ p * errNeg.card) := by ring
            _ ≤ 2 * (C.gates.length * (m ^ 2 * c ^ n)) := Nat.mul_le_mul_left 2 hNegc
            _ = (2 * (C.size * m ^ 2)) * c ^ n := by
              change 2 * (C.size * (m ^ 2 * c ^ n)) = _; ring
            _ < 2 ^ p * c ^ n := Nat.mul_lt_mul_of_pos_right h2p_gt hc_pow_pos
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hcard_lt : errNeg.card < (Finset.univ.filter (fun f : Fin n → Fin c => negEval Mout f)).card := by
        omega
      have hnot_sub : ¬ (Finset.univ.filter (fun f : Fin n → Fin c => negEval Mout f) ⊆ errNeg) := by
        intro hsub
        have := Finset.card_le_card hsub
        omega
      obtain ⟨f, hfMem, hfNot⟩ := Finset.not_subset.mp hnot_sub
      have hneOut : negEval Mout f := (Finset.mem_filter.mp hfMem).2
      have hCtrue : C.eval (List.ofFn (xColor f)) = true := hNegInv f hfNot C.output hneOut
      have hCfalse : C.eval (List.ofFn (xColor f)) = false := by
        apply hNeg (xColor f)
        refine ⟨f, ?_⟩
        intro i j hij hedge
        exact (xColor_edge f i j hij).mp hedge
      rw [hCtrue] at hCfalse
      cases hCfalse

end C237_aux

theorem C237 : ∀ (n c k l : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ≤ l → l * (l - 1) ≤ c → c < k → PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin (n * (n - 1) / 2) → Bool, (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) → C.eval (List.ofFn x) = true) → (∀ x : Fin (n * (n - 1) / 2) → Bool, (∃ f : Fin n → Fin c, ∀ i j : Fin n, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → f i ≠ f j) → C.eval (List.ofFn x) = false) → (n / (16 * k * l ^ 4 * (Nat.log 2 n + 1) ^ 2)) ^ l ≤ C.size :=
  PEqualNP.Outside.L_clb_457_aux.C237_aux.solve
end S237

section S239
theorem C239 : ∀ (v w L k s : ℕ) (B : Fin L → Fin w → Fin v) (t : Fin L) (h x : Fin (v * (v - 1) / 2) → Bool) (y : Fin (w * (w - 1) / 2) → Bool), 1 ≤ s → s < k → (∀ u : Fin L, ∀ a b : Fin w, (a : ℕ) < (b : ℕ) → (B u a : ℕ) < (B u b : ℕ)) → (∀ u₁ u₂ : Fin L, u₁ ≠ u₂ → ∀ a₁ b₁ a₂ b₂ : Fin w, a₁ ≠ b₁ → B u₁ a₁ = B u₂ a₂ → B u₁ b₁ = B u₂ b₂ → False) → (∀ a b : Fin w, a ≠ b → ∀ S : Finset (Fin v), S.card = s → (∀ z ∈ S, ∀ c : Fin w, B t c ≠ z) → (∀ z ∈ S, ∃ u₁ : Fin L, (u₁ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B u₁ c₁ = B t a ∧ B u₁ c₂ = z)) → (∀ z ∈ S, ∃ u₂ : Fin L, (u₂ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B u₂ c₁ = B t b ∧ B u₂ c₂ = z)) → (∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ → ∃ u₃ : Fin L, (u₃ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B u₃ c₁ = z₁ ∧ B u₃ c₂ = z₂)) → False) → (∀ i j : Fin v, (i : ℕ) < (j : ℕ) → (List.ofFn h).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → ∃ u : Fin L, (u : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B u c₁ = i ∧ B u c₂ = j)) → (¬ ∃ K : Finset (Fin v), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn h).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) → (∀ a b : Fin w, (a : ℕ) < (b : ℕ) → (List.ofFn y).getD ((b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ)) false = true → (List.ofFn x).getD ((B t b : ℕ) * ((B t b : ℕ) - 1) / 2 + (B t a : ℕ)) false = true) → (∀ i j : Fin v, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → (List.ofFn h).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true ∨ ∃ a b : Fin w, (a : ℕ) < (b : ℕ) ∧ B t a = i ∧ B t b = j ∧ (List.ofFn y).getD ((b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ)) false = true) → ((∃ K : Finset (Fin w), K.card = k ∧ ∀ a ∈ K, ∀ b ∈ K, (a : ℕ) < (b : ℕ) → (List.ofFn y).getD ((b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ)) false = true) → ∃ K : Finset (Fin v), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ∧ ((∃ K : Finset (Fin v), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) → ∃ K : Finset (Fin w), K.card = k - s + 1 ∧ ∀ a ∈ K, ∀ b ∈ K, (a : ℕ) < (b : ℕ) → (List.ofFn y).getD ((b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ)) false = true) := by
  classical
  intro v w L k s B t h x y hs hsk hmono hdis hlocal hsupp hfree hyx hx
  have hm : StrictMono (B t) := fun _ _ hab => hmono t _ _ hab
  constructor
  · rintro ⟨K,hcard,hK⟩
    refine ⟨K.image (B t), (Finset.card_image_of_injective _ hm.injective).trans hcard, ?_⟩
    intro i hi j hj hij
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hj
    exact hyx a b (hm.lt_iff_lt.mp hij) (hK a ha b hb (hm.lt_iff_lt.mp hij))
  · rintro ⟨K,hcard,hK⟩
    let P := Finset.univ.filter (fun a : Fin w => B t a ∈ K)
    let Q := K \ P.image (B t)
    have hp (a : Fin w) : a ∈ P ↔ B t a ∈ K := by simp [P]
    have hQ (z : Fin v) (hz : z ∈ Q) (c : Fin w) : B t c ≠ z := by
      rintro rfl
      exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_image.mpr ⟨c,(hp c).mpr (Finset.mem_sdiff.mp hz).1,rfl⟩)
    have hprev (i : Fin v) (hi : i ∈ K) (j : Fin v) (hj : j ∈ K) (hne : i ≠ j)
        (hout : i ∈ Q ∨ j ∈ Q) : ∃ u : Fin L, u.val < t.val ∧ ∃ c d, B u c = i ∧ B u d = j := by
      have aux (a b : Fin v) (ha : a ∈ K) (hb : b ∈ K) (hab : a < b) (ho : a ∈ Q ∨ b ∈ Q) : ∃ u : Fin L, u.val < t.val ∧ ∃ c d, B u c = a ∧ B u d = b := by
        rcases hx a b hab (hK a ha b hb hab) with hh | ⟨c,d,_,hc,hd,_⟩
        · exact hsupp a b hab hh
        · rcases ho with ho | ho
          · exact False.elim (hQ _ ho c hc)
          · exact False.elim (hQ _ ho d hd)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact aux i j hi hj hlt hout
      · obtain ⟨u,hu,c,d,hc,hd⟩ := aux j i hj hi hgt hout.symm
        exact ⟨u,hu,d,c,hd,hc⟩
    have hpair : ∃ a ∈ P, ∃ b ∈ P, a ≠ b := by
      by_contra! hn
      apply hfree
      refine ⟨K,hcard,?_⟩
      intro i hi j hj hij
      rcases hx i j hij (hK i hi j hj hij) with hh | ⟨a,b,hab,rfl,rfl,_⟩
      · exact hh
      · exact False.elim ((Fin.ne_of_lt hab) (hn a ((hp _).mpr hi) b ((hp _).mpr hj)))
    have hsmall : Q.card < s := by
      by_contra! hlarge
      obtain ⟨S,hSQ,hSc⟩ := Finset.exists_subset_card_eq hlarge
      obtain ⟨a,ha,b,hb,hab⟩ := hpair
      apply hlocal a b hab S hSc (fun z hz => hQ z (hSQ hz))
      · intro z hz
        exact hprev _ ((hp _).mp ha) _ (Finset.mem_sdiff.mp (hSQ hz)).1 (hQ _ (hSQ hz) a) (.inr (hSQ hz))
      · intro z hz
        exact hprev _ ((hp _).mp hb) _ (Finset.mem_sdiff.mp (hSQ hz)).1 (hQ _ (hSQ hz) b) (.inr (hSQ hz))
      · intro i hi j hj hne
        exact hprev _ (Finset.mem_sdiff.mp (hSQ hi)).1 _ (Finset.mem_sdiff.mp (hSQ hj)).1 hne (.inl (hSQ hi))
    have hsub : P.image (B t) ⊆ K := by
      intro i hi
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
      exact (hp _).mp ha
    have hcount : Q.card = k - P.card := by
      rw [show Q = K \ P.image (B t) from rfl, Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective _ hm.injective,hcard]
    obtain ⟨R,hRP,hR⟩ := Finset.exists_subset_card_eq (show k-s+1 ≤ P.card by omega)
    refine ⟨R,hR,?_⟩
    intro a ha b hb hab
    have hg := hm (show a < b from hab)
    rcases hx _ _ hg (hK _ ((hp _).mp (hRP ha)) _ ((hp _).mp (hRP hb)) hg) with hh | ⟨c,d,_,hc,hd,he⟩
    · obtain ⟨u,hu,c,d,hc,hd⟩ := hsupp _ _ hg hh
      exact False.elim (hdis t u (Ne.symm (Fin.ne_of_lt hu)) a b c d (Fin.ne_of_lt hab) hc.symm hd.symm)
    · simpa [hm.injective hc, hm.injective hd] using he
end S239

section S241
namespace C241

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl stp x := rfl

theorem len_foldl : ∀ (gs : List Gate) (w : List Bool), (gs.foldl stp w).length = w.length + gs.length
  | [], w => by simp
  | g :: gs, w => by
    rw [List.foldl_cons, len_foldl gs]; simp [stp]; omega

theorem getD_snoc_lt (w : List Bool) (v : Bool) (i : ℕ) (h : i < w.length) :
    (w ++ [v]).getD i false = w.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_eq (w : List Bool) (v : Bool) :
    (w ++ [v]).getD w.length false = v := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_ge (w : List Bool) (i : ℕ) (h : w.length ≤ i) : w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_foldl_lt : ∀ (gs : List Gate) (w : List Bool) (i : ℕ), i < w.length →
    (gs.foldl stp w).getD i false = w.getD i false
  | [], w, i, _ => rfl
  | g :: gs, w, i, h => by
    rw [List.foldl_cons, getD_foldl_lt gs (stp w g) i (by simp [stp]; omega)]
    exact getD_snoc_lt _ _ _ h

def MonoGate (g : Gate) : Prop := g.op = GateOp.and ∨ g.op = GateOp.or

def LeW (w1 w2 : List Bool) : Prop := ∀ i, w1.getD i false = true → w2.getD i false = true

theorem eval_mono (g : Gate) (hg : MonoGate g) (w1 w2 : List Bool) (h : LeW w1 w2) :
    g.op.eval (g.inputs.map fun i => w1.getD i false) = true →
    g.op.eval (g.inputs.map fun i => w2.getD i false) = true := by
  rcases hg with hg | hg <;> rw [hg] <;> simp only [GateOp.eval]
  · simp only [List.all_eq_true, List.mem_map]
    rintro H b ⟨i, hi, rfl⟩
    have := H _ ⟨i, hi, rfl⟩
    simpa using h i (by simpa using this)
  · simp only [List.any_eq_true, List.mem_map]
    rintro ⟨b, ⟨i, hi, rfl⟩, hb⟩
    exact ⟨_, ⟨i, hi, rfl⟩, by simpa using h i (by simpa using hb)⟩

theorem foldl_mono : ∀ (gs : List Gate), (∀ g ∈ gs, MonoGate g) → ∀ (w1 w2 : List Bool),
    w1.length = w2.length → LeW w1 w2 → LeW (gs.foldl stp w1) (gs.foldl stp w2)
  | [], _, w1, w2, _, h => h
  | g :: gs, hm, w1, w2, hl, h => by
    simp only [List.foldl_cons]
    apply foldl_mono gs (fun g' hg' => hm g' (List.mem_cons_of_mem _ hg')) _ _ (by simp [stp, hl])
    intro i hi
    simp only [stp] at hi ⊢
    rcases lt_trichotomy i w1.length with h1 | h1 | h1
    · rw [getD_snoc_lt _ _ _ h1] at hi; rw [getD_snoc_lt _ _ _ (hl ▸ h1)]; exact h i hi
    · subst h1; rw [getD_snoc_eq] at hi; rw [hl, getD_snoc_eq]
      exact eval_mono g (hm g (List.mem_cons_self ..)) w1 w2 h hi
    · rw [getD_ge _ _ (by simp; omega)] at hi; exact absurd hi (by simp)

theorem leW_ofFn (n : ℕ) (x y : Fin n → Bool) (h : ∀ i : Fin n, x i = true → y i = true) :
    LeW (List.ofFn x) (List.ofFn y) := by
  intro i hi
  by_cases hin : i < n
  · simp [List.getD_eq_getElem?_getD, hin] at hi ⊢
    exact h ⟨i, hin⟩ hi
  · rw [getD_ge _ _ (by simp; omega)] at hi; exact absurd hi (by simp)

theorem foldl_replace (pre post : List Gate) (g g' : Gate) (w : List Bool)
    (h : g'.op.eval (g'.inputs.map fun i => (pre.foldl stp w).getD i false) =
      g.op.eval (g.inputs.map fun i => (pre.foldl stp w).getD i false)) :
    (pre ++ g' :: post).foldl stp w = (pre ++ g :: post).foldl stp w := by
  simp only [List.foldl_append, List.foldl_cons, stp, h]

theorem exists_first {α : Type*} (p : α → Prop) [DecidablePred p] : ∀ (l : List α), (∃ a ∈ l, p a) →
    ∃ pre a post, l = pre ++ a :: post ∧ p a ∧ ∀ b ∈ pre, ¬ p b
  | [], ⟨a, ha, _⟩ => by simp at ha
  | c :: l, ⟨a, ha, hpa⟩ => by
    by_cases hc : p c
    · exact ⟨[], c, l, rfl, hc, by simp⟩
    · have : ∃ a ∈ l, p a := by
        rcases List.mem_cons.1 ha with rfl | h
        · exact absurd hpa hc
        · exact ⟨a, h, hpa⟩
      obtain ⟨pre, b, post, rfl, hb, hpre⟩ := exists_first p l this
      refine ⟨c :: pre, b, post, rfl, hb, ?_⟩
      intro d hd
      rcases List.mem_cons.1 hd with rfl | h
      · exact hc
      · exact hpre d h

def notCount (C : Circuit) : ℕ := (C.gates.filter (fun g => g.op.eval [true] = false)).length

def LeF {n : ℕ} (x y : Fin n → Bool) : Prop := ∀ i : Fin n, x i = true → y i = true

theorem not_val (g : Gate) (hg : g.op = GateOp.not) (W : List Bool) :
    g.op.eval (g.inputs.map fun i => W.getD i false) = !(W.getD (g.inputs.headD W.length) false) := by
  rw [hg]; simp only [GateOp.eval]
  cases g.inputs with
  | nil => simp
  | cons i l => simp

theorem split (n : ℕ) (C : Circuit) (hC : FanInTwo C) (hc : 0 < notCount C) :
    ∃ (Bv : (Fin n → Bool) → Bool) (C0 D : Circuit),
      (∀ x y : Fin n → Bool, LeF x y → Bv x = true → Bv y = true) ∧
      FanInTwo C0 ∧ C0.size = C.size ∧ notCount C0 + 1 = notCount C ∧
      (∀ x, Bv x = true → C0.eval (List.ofFn x) = C.eval (List.ofFn x)) ∧
      FanInTwo D ∧ D.size = C.size + 1 ∧ notCount D + 1 = notCount C ∧
      (∀ x, Bv x = false → D.eval (List.ofFn x) = C.eval (List.ofFn x)) ∧
      (∀ x, Bv x = true → D.eval (List.ofFn x) = true) := by
  classical
  have hex : ∃ g ∈ C.gates, g.op = GateOp.not := by
    unfold notCount at hc
    obtain ⟨g, hg⟩ := List.exists_mem_of_length_pos hc
    rw [List.mem_filter] at hg
    refine ⟨g, hg.1, ?_⟩
    rcases hC g hg.1 with ⟨hop, -⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with h | h | h <;> simp [h, GateOp.eval] at hg ⊢
  obtain ⟨pre, g, post, hgs, hgn, hpre⟩ := exists_first (fun g : Gate => g.op = GateOp.not) _ hex
  have hpreM : ∀ b ∈ pre, MonoGate b := by
    intro b hb
    rcases hC b (by rw [hgs]; simp [hb]) with ⟨hop, -⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    have := hpre b hb
    unfold MonoGate; tauto
  let m := n + pre.length
  let k := g.inputs.headD m
  let W : (Fin n → Bool) → List Bool := fun x => pre.foldl stp (List.ofFn x)
  have hWl : ∀ x, (W x).length = m := by intro x; simp [W, m, len_foldl]
  let Bv : (Fin n → Bool) → Bool := fun x => (W x).getD k false
  let g0 : Gate := ⟨GateOp.or, []⟩
  let g1 : Gate := ⟨GateOp.and, []⟩
  let C0 : Circuit := ⟨pre ++ g0 :: post, C.output⟩
  let C1 : Circuit := ⟨pre ++ g1 :: post, C.output⟩
  let gor : Gate := ⟨GateOp.or, (if k < m then [k] else []) ++ [C.output]⟩
  let D : Circuit := ⟨C1.gates ++ [gor], n + C.size⟩
  have hnv : ∀ x, g.op.eval (g.inputs.map fun i => (W x).getD i false) = !(Bv x) := by
    intro x; rw [not_val g hgn, hWl]
  have hcount : notCount C = notCount C0 + 1 := by
    simp [notCount, C0, g0, hgs, List.filter_append, List.filter_cons, hgn, GateOp.eval]; omega
  have hcount1 : notCount D = notCount C0 := by
    simp [notCount, C0, g0, D, C1, g1, gor, List.filter_append, List.filter_cons, GateOp.eval]
  have hC0w : ∀ x, Bv x = true → C0.wires (List.ofFn x) = C.wires (List.ofFn x) := by
    intro x hx
    rw [wires_eq, wires_eq, hgs]
    apply foldl_replace
    rw [hnv x, hx]; simp [g0, GateOp.eval]
  have hC1w : ∀ x, Bv x = false → C1.wires (List.ofFn x) = C.wires (List.ofFn x) := by
    intro x hx
    rw [wires_eq, wires_eq, hgs]
    apply foldl_replace
    rw [hnv x, hx]; simp [g1, GateOp.eval]
  have hC1l : ∀ x : Fin n → Bool, (C1.wires (List.ofFn x)).length = n + C.size := by
    intro x; rw [wires_eq, len_foldl]; simp [C1, Circuit.size, hgs]
  have hDe : ∀ x : Fin n → Bool, D.eval (List.ofFn x) = (Bv x || C1.eval (List.ofFn x)) := by
    intro x
    have hpref : k < m → (C1.wires (List.ofFn x)).getD k false = Bv x := by
      intro hk
      rw [wires_eq]
      simp only [C1, List.foldl_append]
      exact getD_foldl_lt _ _ _ (by rw [hWl]; exact hk)
    have hB : ¬ k < m → Bv x = false := fun hk => getD_ge _ _ (by rw [hWl]; omega)
    unfold Circuit.eval
    rw [wires_eq]
    simp only [D, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [← wires_eq]
    have := getD_snoc_eq (C1.wires (List.ofFn x))
      (gor.op.eval (gor.inputs.map fun i => (C1.wires (List.ofFn x)).getD i false))
    rw [hC1l] at this
    simp only [stp]
    rw [this]
    simp only [gor, GateOp.eval]
    by_cases hk : k < m
    · simp only [hk, ite_true, List.singleton_append, List.map_cons, List.map_nil, List.any_cons,
        List.any_nil, id, Bool.or_false]
      rw [hpref hk]
    · simp only [hk, ite_false, List.nil_append, List.map_cons, List.map_nil, List.any_cons,
        List.any_nil, id, Bool.or_false]
      rw [hB hk]; rfl
  refine ⟨Bv, C0, D, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy hx
    exact foldl_mono pre hpreM _ _ (by simp) (leW_ofFn n x y hxy) k hx
  · intro b hb
    simp only [C0, List.mem_append, List.mem_cons] at hb
    rcases hb with hb | rfl | hb
    · exact hC b (by rw [hgs]; simp [hb])
    · simp [g0]
    · exact hC b (by rw [hgs]; simp [hb])
  · simp [C0, Circuit.size, hgs]
  · omega
  · intro x hx; unfold Circuit.eval; rw [hC0w x hx]
  · intro b hb
    simp only [D, C1, List.mem_append, List.mem_cons, List.mem_singleton] at hb
    rcases hb with (hb | rfl | hb) | hb
    · exact hC b (by rw [hgs]; simp [hb])
    · simp [g1]
    · exact hC b (by rw [hgs]; simp [hb])
    · simp at hb; subst hb
      refine ⟨by simp [gor], ?_⟩
      simp only [gor, List.length_append]; split_ifs <;> simp
  · simp [D, C1, Circuit.size, hgs]; omega
  · omega
  · intro x hx; rw [hDe, hx]; unfold Circuit.eval; rw [hC1w x hx]; rfl
  · intro x hx; rw [hDe, hx]; rfl

theorem mono2_of (C : Circuit) (hC : FanInTwo C) (h0 : notCount C = 0) : Monotone2 C := by
  intro g hg
  refine ⟨?_, (hC g hg).2⟩
  have hop := (hC g hg).1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
  rcases hop with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    unfold notCount at h0
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at h0
    exact h0 g hg (by simp [h, GateOp.eval])

theorem main (n : ℕ) (P : (Fin n → Bool) → Prop) (F : ℕ → Fin n → Bool)
    (hF : ∀ k k', k ≤ k' → LeF (F k) (F k')) :
    ∀ (T s a b : ℕ) (h0 : Fin n → Bool) (C : Circuit), a + 2 ^ T ≤ b → LeF h0 (F a) → ¬ P h0 →
      FanInTwo C → C.size ≤ s → notCount C ≤ T →
      (∀ x, LeF h0 x → P x → C.eval (List.ofFn x) = true) →
      (∀ x, LeF h0 x → LeF x (F b) → ¬ P x → C.eval (List.ofFn x) = false) →
      ∃ (t : ℕ) (h : Fin n → Bool) (M : Circuit), a ≤ t ∧ t < b ∧ LeF h (F t) ∧ ¬ P h ∧
        Monotone2 M ∧ M.size ≤ s + T ∧
        (∀ x, LeF h x → P x → M.eval (List.ofFn x) = true) ∧
        (∀ x, LeF h x → LeF x (F (t + 1)) → ¬ P x → M.eval (List.ofFn x) = false) := by
  intro T
  induction T with
  | zero =>
    intro s a b h0 C hab hh0 hP0 hC hs hc hyes hno
    refine ⟨a, h0, C, le_rfl, by simp at hab; omega, hh0, hP0, mono2_of C hC (by omega),
      by omega, hyes, ?_⟩
    intro x hx hxF hPx
    exact hno x hx (fun i hi => hF (a + 1) b (by simp at hab; omega) i (hxF i hi)) hPx
  | succ T ih =>
    intro s a b h0 C hab hh0 hP0 hC hs hc hyes hno
    have hpow : 2 ^ (T + 1) = 2 ^ T + 2 ^ T := by rw [pow_succ]; ring
    rw [hpow] at hab
    have hp1 : 1 ≤ 2 ^ T := Nat.one_le_two_pow
    generalize 2 ^ T = p at *
    by_cases hcT : notCount C ≤ T
    · obtain ⟨t, h, M, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
        ih s a (a + p) h0 C le_rfl hh0 hP0 hC hs hcT hyes
          (fun x hx hxF hPx => hno x hx (fun i hi => hF (a + p) b (by omega) i (hxF i hi)) hPx)
      exact ⟨t, h, M, h1, by omega, h3, h4, h5, by omega, h7, h8⟩
    · obtain ⟨Bv, C0, D, hBm, hC0, hC0s, hC0c, hC0e, hD, hDs, hDc, hDe, hDt⟩ :=
        split n C hC (by omega)
      classical
      by_cases hz : ∃ z, LeF h0 z ∧ LeF z (F (a + p)) ∧ ¬ P z ∧ Bv z = true
      · obtain ⟨z, hz1, hz2, hz3, hz4⟩ := hz
        obtain ⟨t, h, M, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
          ih s (a + p) b z C0 (by omega) hz2 hz3 hC0 (by omega) (by omega)
            (fun x hx hPx => by
              rw [hC0e x (hBm z x hx hz4)]
              exact hyes x (fun i hi => hx i (hz1 i hi)) hPx)
            (fun x hx hxF hPx => by
              rw [hC0e x (hBm z x hx hz4)]
              exact hno x (fun i hi => hx i (hz1 i hi)) hxF hPx)
        exact ⟨t, h, M, by omega, h2, h3, h4, h5, by omega, h7, h8⟩
      · obtain ⟨t, h, M, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
          ih (s + 1) a (a + p) h0 D le_rfl hh0 hP0 hD (by omega) (by omega)
            (fun x hx hPx => by
              cases hb : Bv x
              · rw [hDe x hb]; exact hyes x hx hPx
              · exact hDt x hb)
            (fun x hx hxF hPx => by
              have hb : Bv x = false := by
                cases hb : Bv x
                · rfl
                · exact absurd ⟨x, hx, hxF, hPx, hb⟩ hz
              rw [hDe x hb]
              exact hno x hx (fun i hi => hF _ _ (by omega) i (hxF i hi)) hPx)
        exact ⟨t, h, M, h1, by omega, h3, h4, h5, by omega, h7, h8⟩

theorem chain (n L : ℕ) (E : Fin (L + 1) → Fin n → Bool)
    (hE : ∀ (t : Fin L) (i : Fin n), E ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ i = true →
      E ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ i = true) :
    ∀ k k', k ≤ k' → LeF (E ⟨min k L, by omega⟩) (E ⟨min k' L, by omega⟩) := by
  intro k k' hkk'
  induction k', hkk' using Nat.le_induction with
  | base => exact fun i hi => hi
  | succ k' hk ih =>
    intro i hi
    have := ih i hi
    by_cases hL : k' < L
    · have e1 : min k' L = k' := by omega
      have e2 : min (k' + 1) L = k' + 1 := by omega
      have h2 := hE ⟨k', hL⟩ i (by simpa only [e1] using this)
      simpa only [e2] using h2
    · have e1 : min k' L = min (k' + 1) L := by omega
      simpa only [e1] using this

end C241

theorem C241 : (∀ (n L s T : ℕ) (E : Fin (L + 1) → Fin n → Bool) (P : (Fin n → Bool) → Prop) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ^ T ≤ L → (∀ (t : Fin L) (i : Fin n), E ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ i = true → E ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ i = true) → (∀ x y : Fin n → Bool, (∀ i : Fin n, x i = true → y i = true) → P x → P y) → ¬ P (fun _ => false) → PEqualNP.MetaComplexity.FanInTwo C → C.size ≤ s → (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ T → (∀ x : Fin n → Bool, C.eval (List.ofFn x) = true ↔ P x) → ∃ (t : Fin L) (h : Fin n → Bool) (M : PEqualNP.CircuitLowerBounds.Circuit), (∀ i : Fin n, h i = true → E ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ i = true) ∧ ¬ P h ∧ PEqualNP.MetaComplexity.Monotone2 M ∧ M.size ≤ s + T ∧ (∀ x : Fin n → Bool, (∀ i : Fin n, h i = true → x i = true) → P x → M.eval (List.ofFn x) = true) ∧ (∀ x : Fin n → Bool, (∀ i : Fin n, h i = true → x i = true) → (∀ i : Fin n, x i = true → E ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ i = true) → ¬ P x → M.eval (List.ofFn x) = false)) := by
  intro n L s T E P C hTL hE _hPm hP0 hC hs hc hCP
  let F : ℕ → Fin n → Bool := fun k => E ⟨min k L, by omega⟩
  obtain ⟨t, h, M, -, htL, h3, h4, h5, h6, h7, h8⟩ :=
    PEqualNP.Outside.L_clb_457_aux.C241.main n P F (PEqualNP.Outside.L_clb_457_aux.C241.chain n L E hE) T s 0 L
      (fun _ => false) C (by omega) (fun i hi => by simp at hi) hP0 hC hs hc
      (fun x _ hPx => (hCP x).2 hPx)
      (fun x _ _ hPx => by
        cases hb : C.eval (List.ofFn x)
        · rfl
        · exact absurd ((hCP x).1 hb) hPx)
  have e1 : min t L = t := by omega
  have e2 : min (t + 1) L = t + 1 := by omega
  refine ⟨⟨t, htL⟩, h, M, ?_, h4, h5, h6, h7, ?_⟩
  · intro i hi
    have := h3 i hi
    simpa only [F, e1] using this
  · intro x hx hxF hPx
    exact h8 x hx (fun i hi => by simpa only [F, e2] using hxF i hi) hPx
end S241

section S238
namespace C238

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def row (n : ℕ) : ℕ := n * (n - 1) / 2

theorem row_mono : Monotone row := by
  intro a b h
  exact Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

theorem row_succ (n : ℕ) : row (n + 1) = row n + n := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold row
    rw [show n.succ + 1 - 1 = n.succ by omega, Nat.succ_sub_one]
    change ((n + 1 + 1) * (n + 1)) / 2 = ((n + 1) * n) / 2 + (n + 1)
    rw [show (n + 1 + 1) * (n + 1) = (n + 1) * n + 2 * (n + 1) by ring]
    omega

def edge {n : ℕ} (a b : Fin n) (hab : a < b) : Fin (row n) :=
  ⟨row b.val + a.val, by
    have h₁ : b.val + 1 ≤ n := b.isLt
    have h₂ := row_mono h₁
    rw [row_succ] at h₂
    exact lt_of_lt_of_le (Nat.add_lt_add_left hab _) h₂⟩

theorem edge_inj {n : ℕ} {a b c d : Fin n} {hab : a < b} {hcd : c < d}
    (h : edge a b hab = edge c d hcd) : a = c ∧ b = d := by
  have e : row b.val + a.val = row d.val + c.val := congrArg Fin.val h
  have sep : ∀ {i j k : Fin n}, i < j → j < k → row j.val + i.val < row k.val := by
    intro i j k hij hjk
    have h₁ : j.val + 1 ≤ k.val := hjk
    have h₂ := row_mono h₁
    rw [row_succ] at h₂
    exact lt_of_lt_of_le (Nat.add_lt_add_left hij _) h₂
  have hbd : b = d := by
    rcases lt_trichotomy b d with hb | hb | hb
    · have := sep hab hb
      omega
    · exact hb
    · have := sep hcd hb
      omega
  subst d
  exact ⟨Fin.ext (by omega), rfl⟩

def Clique (n k : ℕ) (x : Fin (row n) → Bool) : Prop :=
  ∃ S : Finset (Fin n), S.card = k ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ hab : a < b, x (edge a b hab) = true

theorem clique_iff {n k : ℕ} (x : Fin (row n) → Bool) :
    Clique n k x ↔ (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S,
      (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) := by
  constructor <;> rintro ⟨S, hS, h⟩ <;> refine ⟨S, hS, ?_⟩ <;> intro a ha b hb hab
  · change (List.ofFn x).getD (edge a b hab).val false = true
    simpa using h a ha b hb hab
  · have h' := h a ha b hb hab
    change (List.ofFn x).getD (edge a b hab).val false = true at h'
    simpa using h'

theorem clique_mono {n k : ℕ} {x y : Fin (row n) → Bool} (h : ∀ i, x i = true → y i = true) :
    Clique n k x → Clique n k y := by
  rintro ⟨S, hS, hed⟩
  exact ⟨S, hS, fun a ha b hb hab => h _ (hed a ha b hb hab)⟩

theorem clique_empty {n k : ℕ} (hk : 2 ≤ k) : ¬ Clique n k (fun _ => false) := by
  rintro ⟨S, hS, hed⟩
  have hcard : 1 < S.card := by omega
  obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp hcard
  rcases lt_or_gt_of_ne hne with h | h
  · exact Bool.noConfusion (hed a ha b hb h)
  · exact Bool.noConfusion (hed b hb a ha h)

open PEqualNP.Outside.L_clb_457_aux.C241 in
theorem restrictCircuit {n m : ℕ} (C : Circuit) (hC : Monotone2 C)
    (f : Fin n → Sum Bool (Fin m)) :
    ∃ Q : Circuit, Monotone2 Q ∧ Q.size ≤ C.size + 2 ∧
      ∀ y : Fin m → Bool,
        Q.eval (List.ofFn y) = C.eval (List.ofFn (fun i => (f i).elim id y)) := by
  let ren (i : ℕ) : ℕ :=
    if h : i < n then
      (f ⟨i, h⟩).elim (fun b => if b then m else m + 1) Fin.val
    else m + 2 + (i - n)
  let gate (g : Gate) : Gate := ⟨g.op, g.inputs.map ren⟩
  let gt : Gate := ⟨GateOp.and, []⟩
  let gf : Gate := ⟨GateOp.or, []⟩
  refine ⟨⟨gt :: gf :: C.gates.map gate, ren C.output⟩, ?_, ?_, ?_⟩
  · intro g hg
    change g ∈ gt :: gf :: C.gates.map gate at hg
    simp only [List.mem_cons, List.mem_map] at hg
    rcases hg with rfl | rfl | ⟨a, ha, rfl⟩
    · simp [gt]
    · simp [gf]
    · simpa [gate] using hC a ha
  · change (gt :: gf :: C.gates.map gate).length ≤ C.gates.length + 2
    simp
  · intro y
    have replay : ∀ (gs : List Gate) (u w : List Bool),
        n ≤ w.length → u.length + n = w.length + (m + 2) →
        (∀ i, u.getD (ren i) false = w.getD i false) →
        ∀ i, ((gs.map gate).foldl stp u).getD (ren i) false =
          (gs.foldl stp w).getD i false := by
      intro gs
      induction gs with
      | nil => intro u w _ _ h i; exact h i
      | cons g gs ih =>
        intro u w hw hlen h i
        let b := g.op.eval (g.inputs.map fun j => w.getD j false)
        have hmap : (gate g).inputs.map (fun j => u.getD j false) =
            g.inputs.map (fun j => w.getD j false) := by
          change (g.inputs.map ren).map (fun j => u.getD j false) = _
          rw [List.map_map]
          exact congrArg (fun k : ℕ → Bool => g.inputs.map k) (funext h)
        have hstep : stp u (gate g) = u ++ [b] := by
          change u ++ [g.op.eval ((gate g).inputs.map fun j => u.getD j false)] = _
          rw [hmap]
        simp only [List.map_cons, List.foldl_cons, hstep]
        change ((gs.map gate).foldl stp (u ++ [b])).getD (ren i) false =
          (gs.foldl stp (w ++ [b])).getD i false
        apply ih (u ++ [b]) (w ++ [b])
        · simp only [List.length_append, List.length_singleton]; omega
        · simp only [List.length_append, List.length_singleton]; omega
        · intro j
          have hren : j < n → ren j < m + 2 := by
            intro hj
            simp only [ren, dif_pos hj]
            cases f ⟨j, hj⟩ with
            | inl a => cases a <;> simp <;> omega
            | inr a => exact Nat.lt_trans a.isLt (by omega)
          have hshift : n ≤ j → ren j + n = m + 2 + j := by
            intro hj
            simp only [ren, dif_neg (Nat.not_lt_of_ge hj)]
            omega
          by_cases hj : j < w.length
          · have hu : ren j < u.length := by
              by_cases hn : j < n
              · have := hren hn
                omega
              · have := hshift (by omega)
                omega
            rw [getD_snoc_lt _ _ _ hu, getD_snoc_lt _ _ _ hj, h]
          · have hs := hshift (by omega)
            by_cases he : j = w.length
            · have hu : ren j = u.length := by omega
              rw [hu, he, getD_snoc_eq, getD_snoc_eq]
            · have hu : (u ++ [b]).length ≤ ren j := by
                simp only [List.length_append, List.length_singleton]; omega
              have hw' : (w ++ [b]).length ≤ j := by
                simp only [List.length_append, List.length_singleton]; omega
              rw [getD_ge _ _ hu, getD_ge _ _ hw']
    have base : ∀ i,
        (((List.ofFn y) ++ [true]) ++ [false]).getD (ren i) false =
          (List.ofFn (fun j => (f j).elim id y)).getD i false := by
      intro i
      let u := List.ofFn y
      let w := List.ofFn (fun j => (f j).elim id y)
      have hu : u.length = m := List.length_ofFn
      have hw : w.length = n := List.length_ofFn
      change ((u ++ [true]) ++ [false]).getD (ren i) false = w.getD i false
      by_cases hi : i < n
      · have hi' : i < w.length := by omega
        rw [List.getD_eq_getElem _ _ hi']
        change ((u ++ [true]) ++ [false]).getD (ren i) false =
          (List.ofFn (fun j => (f j).elim id y))[i]'hi'
        rw [List.getElem_ofFn]
        simp only [ren, dif_pos hi]
        cases hf : f ⟨i, hi⟩ with
        | inl a =>
          cases a with
          | false =>
            change ((u ++ [true]) ++ [false]).getD (m + 1) false = false
            have hl : (u ++ [true]).length = m + 1 := by simp [hu]
            rw [← hl, getD_snoc_eq]
          | true =>
            change ((u ++ [true]) ++ [false]).getD m false = true
            have hl : m < (u ++ [true]).length := by simp [hu]
            rw [getD_snoc_lt _ _ _ hl, ← hu, getD_snoc_eq]
        | inr a =>
          change ((u ++ [true]) ++ [false]).getD a.val false = y a
          have ha : a.val < u.length := by rw [hu]; exact a.isLt
          have ha' : a.val < (u ++ [true]).length := by
            simp only [List.length_append, List.length_singleton]; omega
          rw [getD_snoc_lt _ _ _ ha', getD_snoc_lt _ _ _ ha, List.getD_eq_getElem _ _ ha]
          change (List.ofFn y)[a.val]'ha = y a
          rw [List.getElem_ofFn]
      · simp only [ren, dif_neg hi]
        rw [getD_ge w i (by omega), getD_ge _ _ (by simp [hu] <;> omega)]
    change (((gt :: gf :: C.gates.map gate).foldl stp (List.ofFn y))).getD
      (ren C.output) false =
      (C.gates.foldl stp (List.ofFn (fun i => (f i).elim id y))).getD C.output false
    change ((C.gates.map gate).foldl stp ((List.ofFn y ++ [true]) ++ [false])).getD
      (ren C.output) false = _
    exact replay C.gates _ _ (by simp) (by simp <;> omega) base C.output

abbrev OrderedFamily {v w L : ℕ} (blk : Fin L → Fin w → Fin v) :=
  ∀ t a b, a < b → blk t a < blk t b

abbrev DisjointFamily {v w L : ℕ} (blk : Fin L → Fin w → Fin v) :=
  ∀ t₁ t₂, t₁ ≠ t₂ → ∀ a₁ b₁ a₂ b₂, a₁ ≠ b₁ →
    blk t₁ a₁ = blk t₂ a₂ → blk t₁ b₁ = blk t₂ b₂ → False

def Corr {v w L : ℕ} (blk : Fin L → Fin w → Fin v) (ord : OrderedFamily blk)
    (t : Fin L) (i : Fin (row v)) (j : Fin (row w)) : Prop :=
  ∃ a b : Fin w, ∃ h : a < b, i = edge (blk t a) (blk t b) (ord t a b h) ∧ j = edge a b h

theorem corr_unique {v w L : ℕ} {blk : Fin L → Fin w → Fin v}
    {ord : OrderedFamily blk} {t : Fin L} {i : Fin (row v)} {j j' : Fin (row w)}
    (h : Corr blk ord t i j) (h' : Corr blk ord t i j') : j = j' := by
  obtain ⟨a, b, hab, he, hj⟩ := h
  obtain ⟨c, d, hcd, he', hj'⟩ := h'
  have mono : StrictMono (blk t) := fun _ _ hlt => ord t _ _ hlt
  have hinj := mono.injective
  obtain ⟨ha, hb⟩ := edge_inj (he.symm.trans he')
  cases hinj ha
  cases hinj hb
  exact hj.trans hj'.symm

theorem corr_disjoint {v w L : ℕ} {blk : Fin L → Fin w → Fin v} {ord : OrderedFamily blk}
    (disj : DisjointFamily blk) {t u : Fin L} (hne : t ≠ u)
    {i : Fin (row v)} {j l : Fin (row w)} (h : Corr blk ord t i j) (h' : Corr blk ord u i l) : False := by
  obtain ⟨a, b, hab, hi, _⟩ := h
  obtain ⟨c, d, hcd, hi', _⟩ := h'
  obtain ⟨ea, eb⟩ := edge_inj (hi.symm.trans hi')
  exact disj t u hne a b c d hab.ne ea eb

noncomputable def mask {v w L : ℕ} (blk : Fin L → Fin w → Fin v) (ord : OrderedFamily blk)
    (p : ℕ) (i : Fin (row v)) : Bool := by
  classical
  exact decide (∃ t : Fin L, t.val < p ∧ ∃ j, Corr blk ord t i j)

theorem mask_spec {v w L : ℕ} {blk : Fin L → Fin w → Fin v} {ord : OrderedFamily blk}
    {p : ℕ} {i : Fin (row v)} : mask blk ord p i = true ↔
    ∃ t : Fin L, t.val < p ∧ ∃ j, Corr blk ord t i j := by
  classical
  simp [mask]

noncomputable def selector {v w L : ℕ} (blk : Fin L → Fin w → Fin v) (ord : OrderedFamily blk)
    (t : Fin L) (h : Fin (row v) → Bool) (i : Fin (row v)) : Sum Bool (Fin (row w)) := by
  classical
  exact if H : ∃ j, Corr blk ord t i j then .inr (Classical.choose H) else .inl (h i)

theorem select_active {v w L : ℕ} {blk : Fin L → Fin w → Fin v} {ord : OrderedFamily blk}
    {t : Fin L} {h : Fin (row v) → Bool} {i : Fin (row v)} {j : Fin (row w)}
    (hi : Corr blk ord t i j) : selector blk ord t h i = .inr j := by
  classical
  unfold selector
  rw [dif_pos (show ∃ l, Corr blk ord t i l from ⟨j, hi⟩)]
  exact congrArg Sum.inr (corr_unique (Classical.choose_spec _) hi)

theorem select_inactive {v w L : ℕ} {blk : Fin L → Fin w → Fin v} {ord : OrderedFamily blk}
    {t : Fin L} {h : Fin (row v) → Bool} {i : Fin (row v)}
    (hi : ¬ ∃ j, Corr blk ord t i j) : selector blk ord t h i = .inl (h i) := by
  classical
  simp [selector, hi]

theorem getD_edge {n : ℕ} (x : Fin (row n) → Bool) (a b : Fin n) (hab : a < b) :
    (List.ofFn x).getD ((b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ)) false = x (edge a b hab) := by
  change (List.ofFn x).getD (edge a b hab).val false = _
  simp

theorem solve (v w L k s size_cap T : ℕ) (B : Fin L → Fin w → Fin v) (C : Circuit)
    (hs1 : 1 ≤ s) (hsk : s < k) (hTL : 2 ^ T ≤ L)
    (ord : OrderedFamily B) (disj : DisjointFamily B)
    (hloc : ∀ t : Fin L, ∀ a b : Fin w, a ≠ b → ∀ S : Finset (Fin v), S.card = s → (∀ z ∈ S, ∀ c : Fin w, B t c ≠ z) → (∀ z ∈ S, ∃ t₁ : Fin L, (t₁ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B t₁ c₁ = B t a ∧ B t₁ c₂ = z)) → (∀ z ∈ S, ∃ t₂ : Fin L, (t₂ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B t₂ c₁ = B t b ∧ B t₂ c₂ = z)) → (∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ → ∃ t₃ : Fin L, (t₃ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B t₃ c₁ = z₁ ∧ B t₃ c₂ = z₂)) → False)
    (hC : FanInTwo C) (hs : C.size ≤ size_cap)
    (hn : (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ T)
    (hCP : ∀ x, C.eval (List.ofFn x) = true ↔ Clique v k x) :
    ∃ M : Circuit, Monotone2 M ∧ M.size ≤ size_cap + T + 3 ∧
      (∀ y : Fin (row w) → Bool, (∃ K : Finset (Fin w), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) → M.eval (List.ofFn y) = true) ∧
      (∀ y : Fin (row w) → Bool, (¬ ∃ K : Finset (Fin w), K.card = k - s + 1 ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) → M.eval (List.ofFn y) = false) := by
  classical
  have hk : 2 ≤ k := by omega
  let E : Fin (L + 1) → Fin (row v) → Bool := fun p => mask B ord p.val
  have hE : ∀ (t : Fin L) (i : Fin (row v)),
      E ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ i = true → E ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ i = true := by
    intro t i hi
    obtain ⟨u, hu, hj⟩ := mask_spec.mp hi
    exact mask_spec.mpr ⟨u, Nat.lt_trans hu (Nat.lt_succ_self t.val), hj⟩
  obtain ⟨t, h, M, ht, hh, hM, hMs, htrue, hfalse⟩ :=
    PEqualNP.Outside.L_clb_457_aux.C241 (row v) L size_cap T E (Clique v k) C hTL hE
      (fun _ _ hz => clique_mono hz) (clique_empty hk) hC hs hn hCP
  obtain ⟨Q, hQ, hQs, hQeval⟩ := restrictCircuit M hM (selector B ord t h)
  refine ⟨Q, hQ, by omega, ?_⟩
  have key : ∀ y : Fin (row w) → Bool,
      Q.eval (List.ofFn y) = M.eval (List.ofFn (fun i => (selector B ord t h i).elim id y)) ∧
      ((∃ K : Finset (Fin w), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) →
        M.eval (List.ofFn (fun i => (selector B ord t h i).elim id y)) = true) ∧
      ((¬ ∃ K : Finset (Fin w), K.card = k - s + 1 ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) →
        M.eval (List.ofFn (fun i => (selector B ord t h i).elim id y)) = false) := by
    intro y
    refine ⟨hQeval y, ?_⟩
    let x : Fin (row v) → Bool := fun i => (selector B ord t h i).elim id y
    change ((∃ K : Finset (Fin w), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) → M.eval (List.ofFn x) = true) ∧
      ((¬ ∃ K : Finset (Fin w), K.card = k - s + 1 ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) → M.eval (List.ofFn x) = false)
    have active {i j} (hi : Corr B ord t i j) : x i = y j := by
      simp only [x, select_active hi, Sum.elim_inr]
    have inactive {i} (hi : ¬ ∃ j, Corr B ord t i j) : x i = h i := by
      simp only [x, select_inactive hi, Sum.elim_inl, id_eq]
    have hlo : ∀ i, h i = true → x i = true := by
      intro i hi
      have hoff : ¬ ∃ j, Corr B ord t i j := by
        rintro ⟨j, hj⟩
        obtain ⟨u, hu, l, hl⟩ := mask_spec.mp (ht i hi)
        exact corr_disjoint disj (fun he => (ne_of_lt hu) (congrArg Fin.val he)) hl hj
      exact (inactive hoff).trans hi
    have hhi : ∀ i, x i = true → E ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ i = true := by
      intro i hi
      by_cases he : ∃ j, Corr B ord t i j
      · exact mask_spec.mpr ⟨t, Nat.lt_succ_self _, he⟩
      · exact hE t i (ht i ((inactive he).symm.trans hi))
    have localEdge (a b : Fin w) (hab : a < b) :
        x (edge (B t a) (B t b) (ord t a b hab)) = y (edge a b hab) :=
      active ⟨a, b, hab, rfl, rfl⟩
    have hsupp : ∀ i j : Fin v, (i : ℕ) < (j : ℕ) → (List.ofFn h).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → ∃ u : Fin L, (u : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B u c₁ = i ∧ B u c₂ = j) := by
      intro i j hij he
      rw [getD_edge h i j hij] at he
      obtain ⟨u, hu, jj, p, q, hpq, hidx, _⟩ := mask_spec.mp (ht _ he)
      obtain ⟨hp, hq⟩ := edge_inj hidx
      exact ⟨u, hu, p, q, hp.symm, hq.symm⟩
    have hfree : ¬ ∃ K : Finset (Fin v), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn h).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true :=
      fun hc => hh ((clique_iff h).mpr hc)
    have hyx : ∀ a b : Fin w, (a : ℕ) < (b : ℕ) → (List.ofFn y).getD ((b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ)) false = true → (List.ofFn x).getD ((B t b : ℕ) * ((B t b : ℕ) - 1) / 2 + (B t a : ℕ)) false = true := by
      intro a b hab he
      rw [getD_edge y a b hab] at he
      rw [getD_edge x (B t a) (B t b) (ord t a b hab), localEdge a b hab]
      exact he
    have hx : ∀ i j : Fin v, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → (List.ofFn h).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true ∨ ∃ a b : Fin w, (a : ℕ) < (b : ℕ) ∧ B t a = i ∧ B t b = j ∧ (List.ofFn y).getD ((b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ)) false = true := by
      intro i j hij he
      rw [getD_edge x i j hij] at he
      by_cases hm : ∃ jj, Corr B ord t (edge i j hij) jj
      · obtain ⟨jj, p, q, hpq, hidx, hjj⟩ := hm
        have hact := active (i := edge i j hij) (j := jj) ⟨p, q, hpq, hidx, hjj⟩
        obtain ⟨hp, hq⟩ := edge_inj hidx
        refine Or.inr ⟨p, q, hpq, hp.symm, hq.symm, ?_⟩
        rw [getD_edge y p q hpq, ← hjj, ← hact]
        exact he
      · left
        rw [getD_edge h i j hij, ← inactive hm]
        exact he
    obtain ⟨up, down⟩ := PEqualNP.Outside.L_clb_457_aux.C239 v w L k s B t h x y hs1 hsk ord disj
      (hloc t) hsupp hfree hyx hx
    constructor
    · intro hy
      exact htrue x hlo ((clique_iff x).mpr (up hy))
    · intro hy
      exact hfalse x hlo hhi (fun hc => hy (down ((clique_iff x).mp hc)))
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · rw [(key y).1]; exact (key y).2.1 hy
  · rw [(key y).1]; exact (key y).2.2 hy

end C238

theorem C238 : (∀ (v w L k s size_cap T : ℕ) (B : Fin L → Fin w → Fin v) (C : PEqualNP.CircuitLowerBounds.Circuit), 1 ≤ s → s < k → 2 ^ T ≤ L → (∀ t : Fin L, ∀ a b : Fin w, (a : ℕ) < (b : ℕ) → (B t a : ℕ) < (B t b : ℕ)) → (∀ t₁ t₂ : Fin L, t₁ ≠ t₂ → ∀ a₁ b₁ a₂ b₂ : Fin w, a₁ ≠ b₁ → B t₁ a₁ = B t₂ a₂ → B t₁ b₁ = B t₂ b₂ → False) → (∀ t : Fin L, ∀ a b : Fin w, a ≠ b → ∀ S : Finset (Fin v), S.card = s → (∀ z ∈ S, ∀ c : Fin w, B t c ≠ z) → (∀ z ∈ S, ∃ t₁ : Fin L, (t₁ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B t₁ c₁ = B t a ∧ B t₁ c₂ = z)) → (∀ z ∈ S, ∃ t₂ : Fin L, (t₂ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B t₂ c₁ = B t b ∧ B t₂ c₂ = z)) → (∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ → ∃ t₃ : Fin L, (t₃ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B t₃ c₁ = z₁ ∧ B t₃ c₂ = z₂)) → False) → PEqualNP.MetaComplexity.FanInTwo C → C.size ≤ size_cap → (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ T → (∀ x : Fin (v * (v - 1) / 2) → Bool, (C.eval (List.ofFn x) = true ↔ (∃ K : Finset (Fin v), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true))) → ∃ M : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 M ∧ M.size ≤ size_cap + T + 3 ∧ (∀ y : Fin (w * (w - 1) / 2) → Bool, (∃ K : Finset (Fin w), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) → M.eval (List.ofFn y) = true) ∧ (∀ y : Fin (w * (w - 1) / 2) → Bool, (¬ ∃ K : Finset (Fin w), K.card = k - s + 1 ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) → M.eval (List.ofFn y) = false)) := by
  intro v w L k s size_cap T B C hs1 hsk hTL hord hdisj hloc hC hs hn hCP
  exact PEqualNP.Outside.L_clb_457_aux.C238.solve v w L k s size_cap T B C hs1 hsk hTL hord hdisj hloc hC hs hn
    (fun x => (hCP x).trans (PEqualNP.Outside.L_clb_457_aux.C238.clique_iff x).symm)
end S238

section S246
namespace C246_aux

lemma coloring_excludes_clique {n c : ℕ} {x : Fin (n * (n - 1) / 2) → Bool}
    (f : Fin n → Fin c)
    (hf : ∀ i j : Fin n, (i : ℕ) < (j : ℕ) →
      (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true →
      f i ≠ f j) :
    ¬ ∃ K : Finset (Fin n), K.card = c + 1 ∧ ∀ i ∈ K, ∀ j ∈ K,
      (i : ℕ) < (j : ℕ) →
      (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true := by
  intro h
  obtain ⟨K, hK, hEdges⟩ := h
  have hcard : (Finset.univ : Finset (Fin c)).card < K.card := by
    simp [hK]
  obtain ⟨i, hi, j, hj, hij, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
      (f := f) (fun v _ => Finset.mem_univ (f v))
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hf i j hlt (hEdges i hi j hj hlt) heq
  · exact hf j i hgt (hEdges j hj i hi hgt) heq.symm

end C246_aux

theorem C246 :
    ∀ (q d L m r t s M k l T : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), Nat.Prime q → 2 ≤ d → 2 ≤ m → 2 ≤ r → 3 ≤ t → 2 ≤ s → 1 ≤ M → 2 * m * L ≤ q ^ d * (q ^ d - 1) / (q * (q - 1)) → 16 * m < q ^ d * (q ^ d - 1) / (q * (q - 1)) → 4 * (q ^ d) ^ 2 * ((q ^ d - 1) / (q - 1)) * q.choose r < m ^ r → 4 * (q ^ d) ^ 2 * (q ^ d * (q ^ d - 1) / (q * (q - 1))) * q.choose t < m ^ (2 * t) → M * ((t - 1) * (t - 2) / 2) ≤ s * (s - 1) / 2 - s * (r - 1) → 4 * (q ^ d) ^ 2 * (q ^ d).choose s < m ^ M → 2 ^ T ≤ L → s < k → 2 ≤ l → l * (l - 1) ≤ k - s → PEqualNP.MetaComplexity.FanInTwo C → (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ T → (∀ x : Fin (q ^ d * (q ^ d - 1) / 2) → Bool, (C.eval (List.ofFn x) = true ↔ (∃ K : Finset (Fin (q ^ d)), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true))) → (q / (16 * k * l ^ 4 * (Nat.log 2 q + 1) ^ 2)) ^ l ≤ C.size + T + 3 := by
  intro q d L m r t s M k l T C hq hd hm hr ht hs hM hL hlarge hrCount htCount hgap hsCount hTL hsk hl hlc hC hNot hEval
  obtain ⟨B, hOrd, hDisj, hLoc⟩ :=
    PEqualNP.Outside.L_clb_457_aux.C234 q d L m r t s M hq hd hm hr ht hs hM hL hlarge hrCount htCount hgap hsCount
  have hsPos : 1 ≤ s := by omega
  obtain ⟨D, hMono, hSize, hYes, hNo⟩ :=
    PEqualNP.Outside.L_clb_457_aux.C238 (q ^ d) q L k s C.size T B C hsPos hsk hTL hOrd hDisj hLoc hC le_rfl hNot hEval
  have hck : k - s < k := by omega
  refine (PEqualNP.Outside.L_clb_457_aux.C237 q (k - s) k l D hl hlc hck hMono hYes ?_).trans hSize
  intro x hx
  obtain ⟨f, hf⟩ := hx
  exact hNo x (PEqualNP.Outside.L_clb_457_aux.C246_aux.coloring_excludes_clique f hf)
end S246
end PEqualNP.Outside.L_clb_457_aux

namespace PEqualNP.Outside.L_clb_457_aux.N461

private lemma succ_pow_le_three_mul (n : ℕ) (hn : 1 ≤ n) : (n + 1) ^ n ≤ 3 * n ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
    calc (1 + 1 / (n : ℝ)) ^ n
        ≤ (Real.exp (1 / (n : ℝ))) ^ n := by
          apply pow_le_pow_left₀ (by positivity)
          linarith [Real.add_one_le_exp (1 / (n : ℝ))]
      _ = Real.exp ((n : ℝ) * (1 / (n : ℝ))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp 1 := by field_simp [hn_pos.ne']
  have h2 : Real.exp 1 ≤ (3 : ℝ) := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have h3 : ((n + 1 : ℝ) / (n : ℝ)) ^ n ≤ 3 := by
    have heq : (n + 1 : ℝ) / (n : ℝ) = 1 + 1 / (n : ℝ) := by field_simp [hn_pos.ne']
    rw [heq]
    exact le_trans h1 h2
  rw [div_pow] at h3
  have h4 : ((n + 1 : ℝ) ^ n) ≤ 3 * (n : ℝ) ^ n := by
    rwa [div_le_iff₀ (pow_pos hn_pos n)] at h3
  exact_mod_cast h4

private lemma pow_self_le_three_pow_mul_fact (n : ℕ) : n ^ n ≤ 3 ^ n * n.factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; norm_num
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      calc (k + 1) ^ (k + 1)
          = (k + 1) * (k + 1) ^ k := by rw [pow_succ, mul_comm]
        _ ≤ (k + 1) * (3 * k ^ k) := Nat.mul_le_mul_left _ (succ_pow_le_three_mul k hk1)
        _ ≤ (k + 1) * (3 * (3 ^ k * k.factorial)) := by gcongr
        _ = 3 ^ (k + 1) * (k + 1).factorial := by
            rw [Nat.factorial_succ, pow_succ]
            ring

private lemma choose_le_pow (n k : ℕ) : n.choose k ≤ n ^ k := by
  have h1 : n.choose k * k.factorial ≤ n ^ k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n k
  exact le_trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos k)) h1

private lemma choose_mul_pow_le (q r : ℕ) (hq : q ≤ 2 ^ e1) (h : 3 * 2 ^ e2 = r)
    (he : e1 + 1 ≤ e2 + u) : 2 ^ r * q.choose r ≤ (2 ^ u) ^ r := by
  have hfact : q.choose r * r.factorial ≤ q ^ r := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow q r
  have hst : r ^ r ≤ 3 ^ r * r.factorial := pow_self_le_three_pow_mul_fact r
  have hmul : (2 ^ r * q.choose r) * (3 ^ r * r.factorial) ≤ (2 ^ u) ^ r * (3 ^ r * r.factorial) := by
    have hq2 : (2 * q) ^ r ≤ (2 ^ (e1 + 1)) ^ r := by
      apply Nat.pow_le_pow_left
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_right 2 hq
    have hq3 : (2 ^ (e1 + 1)) ^ r ≤ (2 ^ u) ^ r * (2 ^ e2) ^ r := by
      rw [← mul_pow, ← pow_add]
      apply Nat.pow_le_pow_left
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hr3 : (3 ^ r) * (2 ^ e2) ^ r = r ^ r := by
      rw [← mul_pow, h]
    calc (2 ^ r * q.choose r) * (3 ^ r * r.factorial)
        = 3 ^ r * (2 ^ r * (q.choose r * r.factorial)) := by ring
      _ ≤ 3 ^ r * (2 ^ r * q ^ r) := by gcongr
      _ = 3 ^ r * (2 * q) ^ r := by rw [mul_pow]
      _ ≤ 3 ^ r * (2 ^ (e1 + 1)) ^ r := Nat.mul_le_mul_left _ hq2
      _ ≤ 3 ^ r * ((2 ^ u) ^ r * (2 ^ e2) ^ r) := Nat.mul_le_mul_left _ hq3
      _ = (2 ^ u) ^ r * (3 ^ r * (2 ^ e2) ^ r) := by ring
      _ = (2 ^ u) ^ r * r ^ r := by rw [hr3]
      _ ≤ (2 ^ u) ^ r * (3 ^ r * r.factorial) := Nat.mul_le_mul_left _ hst
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

private lemma pow_lines_le (q d : ℕ) (hq : 2 ≤ q) (hd : 2 ≤ d) :
    q ^ (2 * d - 2) ≤ q ^ d * (q ^ d - 1) / (q * (q - 1)) := by
  have hpos : 0 < q * (q - 1) := Nat.mul_pos (by omega) (by omega)
  apply (Nat.le_div_iff_mul_le hpos).2
  have hqd1 : 1 ≤ q ^ d := Nat.one_le_pow d q (by omega)
  have hq2d : q ^ d ≤ q ^ (2 * d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hmul1 : q ^ (2 * d - 2) * (q * (q - 1)) = q ^ (2 * d) - q ^ (2 * d - 1) := by
    have h1 : q ^ (2 * d - 2) * q = q ^ (2 * d - 1) := by
      rw [← pow_succ, show 2 * d - 2 + 1 = 2 * d - 1 by omega]
    have h2 : q ^ (2 * d - 1) * q = q ^ (2 * d) := by
      rw [← pow_succ, show 2 * d - 1 + 1 = 2 * d by omega]
    rw [← mul_assoc, h1, Nat.mul_sub_left_distrib, h2, mul_one]
  have hmul2 : q ^ d * (q ^ d - 1) = q ^ (2 * d) - q ^ d := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, show d + d = 2 * d by omega]
  rw [hmul1, hmul2]
  exact Nat.sub_le_sub_left hq2d _

end PEqualNP.Outside.L_clb_457_aux.N461

namespace PEqualNP.Outside.L_clb_457_aux
theorem num461 : ∀ d g q a : ℕ, 2 ≤ d → 1 ≤ g →
  let e := Nat.log 2 q
  let c0 := d * (e + 1)
  let m := 2 ^ a
  let r := 3 * 2 ^ (e + 2 - a)
  let t := 3 * 2 ^ (e + 2 - 2 * a)
  let P := (t - 1) * (t - 2) / 2
  let s := 2 * r + ((2 * P * c0 + a - 1) / a + 3)
  let M := (2 + c0 * (s + 2) + a - 1) / a
  let l := max 2 ((2 * g * c0 + 5) / 6)
  let k := s + l * (l - 1)
  let T := (2 * d - 2) * e - a - 1
  let L := 2 ^ T
  1 ≤ a → 2 * a ≤ e + 2 → a + 5 ≤ (2 * d - 2) * e → 4 * c0 + 2 ≤ t →
  1024 * k * l ^ 4 * (e + 1) ^ 2 ≤ 2 ^ e →
  2 ≤ d ∧ 2 ≤ m ∧ 2 ≤ r ∧ 3 ≤ t ∧ 2 ≤ s ∧ 1 ≤ M ∧
  2 * m * L ≤ q ^ d * (q ^ d - 1) / (q * (q - 1)) ∧
  16 * m < q ^ d * (q ^ d - 1) / (q * (q - 1)) ∧
  4 * (q ^ d) ^ 2 * ((q ^ d - 1) / (q - 1)) * q.choose r < m ^ r ∧
  4 * (q ^ d) ^ 2 * (q ^ d * (q ^ d - 1) / (q * (q - 1))) * q.choose t < m ^ (2 * t) ∧
  M * ((t - 1) * (t - 2) / 2) ≤ s * (s - 1) / 2 - s * (r - 1) ∧
  4 * (q ^ d) ^ 2 * (q ^ d).choose s < m ^ M ∧
  2 ^ T ≤ L ∧ s < k ∧ 2 ≤ l ∧ l * (l - 1) ≤ k - s ∧
  (q ^ d * (q ^ d - 1) / 2) ^ g + T + 3 < (q / (16 * k * l ^ 4 * (Nat.log 2 q + 1) ^ 2)) ^ l := by
  intro d g q a hd hg e c0 m r t P s M l k T L ha h2a haT ht_ge hK4
  have hl_ge : 2 ≤ l := le_max_left _ _
  have hm_ge : 2 ≤ m := by
    change 2 ≤ 2 ^ a
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
  have hr_ge : 2 ≤ r := by
    change 2 ≤ 3 * 2 ^ (e + 2 - a)
    have : 1 ≤ 2 ^ (e + 2 - a) := Nat.one_le_pow _ 2 (by decide)
    omega
  have ht_ge3 : 3 ≤ t := by
    change 3 ≤ 3 * 2 ^ (e + 2 - 2 * a)
    have : 1 ≤ 2 ^ (e + 2 - 2 * a) := Nat.one_le_pow _ 2 (by decide)
    omega
  have hs_ge : 2 ≤ s := by
    have h2r : 2 ≤ 2 * r := by omega
    exact le_trans h2r (Nat.le_add_right _ _)
  have hM_ge : 1 ≤ M := by
    change 1 ≤ (2 + c0 * (s + 2) + a - 1) / a
    apply (Nat.le_div_iff_mul_le (by omega : 0 < a)).2
    omega
  have hsk : s < k := by
    change s < s + l * (l - 1)
    have hll : 2 ≤ l * (l - 1) := by
      calc 2 = 2 * 1 := by decide
        _ ≤ l * (l - 1) := Nat.mul_le_mul hl_ge (by omega)
    omega
  have hks : l * (l - 1) ≤ k - s := by
    change l * (l - 1) ≤ s + l * (l - 1) - s
    omega
  have he15 : 15 ≤ e := by
    have hk2 : 2 ≤ k := by omega
    have h1 : 2 ^ 15 ≤ 2 ^ e := by
      calc 2 ^ 15 = 1024 * 2 * 2 ^ 4 * 1 ^ 2 := by norm_num
        _ ≤ 1024 * k * l ^ 4 * (e + 1) ^ 2 := by gcongr; omega
        _ ≤ 2 ^ e := hK4
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 h1
  have hq_ne : q ≠ 0 := by
    intro h0; subst h0; simp [e] at he15
  have h2e_le_q : 2 ^ e ≤ q := Nat.pow_log_le_self 2 hq_ne
  have hq_lt : q < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by decide) q
  have hq_ge2 : 2 ≤ q := by
    have : 2 ≤ 2 ^ e := le_trans (by decide : 2 ≤ 2 ^ 15) (Nat.pow_le_pow_right (by decide) he15)
    omega
  have hqd_lt : q ^ d < 2 ^ c0 := by
    calc q ^ d < (2 ^ (e + 1)) ^ d := Nat.pow_lt_pow_left hq_lt (by omega)
      _ = 2 ^ (d * (e + 1)) := by rw [← pow_mul, mul_comm]
  have hlines : q ^ (2 * d - 2) ≤ q ^ d * (q ^ d - 1) / (q * (q - 1)) :=
    PEqualNP.Outside.L_clb_457_aux.N461.pow_lines_le q d hq_ge2 hd
  have h2mL : 2 * m * L ≤ q ^ d * (q ^ d - 1) / (q * (q - 1)) := by
    have h1 : 2 * m * L = 2 ^ ((2 * d - 2) * e) := by
      change 2 * 2 ^ a * 2 ^ ((2 * d - 2) * e - a - 1) = 2 ^ ((2 * d - 2) * e)
      rw [← pow_succ', ← pow_add]
      congr 1; omega
    calc 2 * m * L = 2 ^ ((2 * d - 2) * e) := h1
      _ = (2 ^ e) ^ (2 * d - 2) := by rw [← pow_mul, mul_comm]
      _ ≤ q ^ (2 * d - 2) := Nat.pow_le_pow_left h2e_le_q _
      _ ≤ q ^ d * (q ^ d - 1) / (q * (q - 1)) := hlines
  have h16m : 16 * m < q ^ d * (q ^ d - 1) / (q * (q - 1)) := by
    have h1 : 16 * m = 2 ^ (a + 4) := by
      change 16 * 2 ^ a = 2 ^ (a + 4)
      rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, add_comm]
    calc 16 * m = 2 ^ (a + 4) := h1
      _ < 2 ^ (a + 5) := Nat.pow_lt_pow_right (by decide) (by omega)
      _ ≤ 2 ^ ((2 * d - 2) * e) := Nat.pow_le_pow_right (by decide) haT
      _ = (2 ^ e) ^ (2 * d - 2) := by rw [← pow_mul, mul_comm]
      _ ≤ q ^ (2 * d - 2) := Nat.pow_le_pow_left h2e_le_q _
      _ ≤ q ^ d * (q ^ d - 1) / (q * (q - 1)) := hlines
  have ht_le_r : t ≤ r := by
    change 3 * 2 ^ (e + 2 - 2 * a) ≤ 3 * 2 ^ (e + 2 - a)
    exact Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) (by omega))
  have hrCount : 4 * (q ^ d) ^ 2 * ((q ^ d - 1) / (q - 1)) * q.choose r < m ^ r := by
    have hch : 2 ^ r * q.choose r ≤ m ^ r :=
      PEqualNP.Outside.L_clb_457_aux.N461.choose_mul_pow_le q r (le_of_lt hq_lt) rfl (by omega)
    have hdiv_le : (q ^ d - 1) / (q - 1) ≤ q ^ d := le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
    have hpref : 4 * (q ^ d) ^ 2 * ((q ^ d - 1) / (q - 1)) < 2 ^ r := by
      have h1 : 4 * (q ^ d) ^ 2 * ((q ^ d - 1) / (q - 1)) ≤ 4 * (q ^ d) ^ 3 := by
        calc 4 * (q ^ d) ^ 2 * ((q ^ d - 1) / (q - 1))
            ≤ 4 * (q ^ d) ^ 2 * q ^ d := Nat.mul_le_mul_left _ hdiv_le
          _ = 4 * (q ^ d) ^ 3 := by ring
      have h2 : 4 * (q ^ d) ^ 3 < 2 ^ (2 + 3 * c0) := by
        calc 4 * (q ^ d) ^ 3
            < 4 * (2 ^ c0) ^ 3 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hqd_lt (by decide)) (by decide)
          _ = 2 ^ (2 + 3 * c0) := by
              rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, mul_comm c0 3, ← pow_add]
      have h3 : 2 ^ (2 + 3 * c0) ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
    by_cases hch0 : q.choose r = 0
    · rw [hch0, mul_zero]; positivity
    · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hpref (Nat.pos_of_ne_zero hch0)) hch
  have htCount : 4 * (q ^ d) ^ 2 * (q ^ d * (q ^ d - 1) / (q * (q - 1))) * q.choose t < m ^ (2 * t) := by
    have hch : 2 ^ t * q.choose t ≤ (2 ^ (2 * a)) ^ t :=
      PEqualNP.Outside.L_clb_457_aux.N461.choose_mul_pow_le q t (le_of_lt hq_lt) rfl (by omega)
    have hm2t : (2 ^ (2 * a)) ^ t = m ^ (2 * t) := by
      change (2 ^ (2 * a)) ^ t = (2 ^ a) ^ (2 * t)
      rw [← pow_mul, ← pow_mul]; congr 1; ring
    rw [hm2t] at hch
    have hdiv_le : q ^ d * (q ^ d - 1) / (q * (q - 1)) ≤ (q ^ d) ^ 2 := by
      calc q ^ d * (q ^ d - 1) / (q * (q - 1))
          ≤ q ^ d * (q ^ d - 1) := Nat.div_le_self _ _
        _ ≤ q ^ d * q ^ d := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = (q ^ d) ^ 2 := by ring
    have hpref : 4 * (q ^ d) ^ 2 * (q ^ d * (q ^ d - 1) / (q * (q - 1))) < 2 ^ t := by
      have h1 : 4 * (q ^ d) ^ 2 * (q ^ d * (q ^ d - 1) / (q * (q - 1))) ≤ 4 * (q ^ d) ^ 4 := by
        calc 4 * (q ^ d) ^ 2 * (q ^ d * (q ^ d - 1) / (q * (q - 1)))
            ≤ 4 * (q ^ d) ^ 2 * (q ^ d) ^ 2 := Nat.mul_le_mul_left _ hdiv_le
          _ = 4 * (q ^ d) ^ 4 := by ring
      have h2 : 4 * (q ^ d) ^ 4 < 2 ^ (2 + 4 * c0) := by
        calc 4 * (q ^ d) ^ 4
            < 4 * (2 ^ c0) ^ 4 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hqd_lt (by decide)) (by decide)
          _ = 2 ^ 2 * 2 ^ (4 * c0) := by rw [← pow_mul, mul_comm c0 4]; rfl
          _ = 2 ^ (2 + 4 * c0) := by rw [← pow_add]
      have h3 : 2 ^ (2 + 4 * c0) ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
    by_cases hch0 : q.choose t = 0
    · rw [hch0, mul_zero]; positivity
    · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hpref (Nat.pos_of_ne_zero hch0)) hch
  have hgap : M * ((t - 1) * (t - 2) / 2) ≤ s * (s - 1) / 2 - s * (r - 1) := by
    change M * P ≤ s * (s - 1) / 2 - s * (r - 1)
    set X := (2 * P * c0 + a - 1) / a + 3
    have hX_ge : 3 ≤ X := Nat.le_add_left 3 _
    have hs_eq : s = 2 * r + X := rfl
    have hsr : 2 * (s * (r - 1)) ≤ s * (s - 1) := by
      have h1 : 2 * (r - 1) ≤ s - 1 := by omega
      calc 2 * (s * (r - 1)) = s * (2 * (r - 1)) := by ring
        _ ≤ s * (s - 1) := Nat.mul_le_mul_left s h1
    have hdiv_sub : s * (s - 1) / 2 - s * (r - 1) = (s * (s - 1) - 2 * (s * (r - 1))) / 2 := by
      omega
    have hnum : s * (s - 1) - 2 * (s * (r - 1)) = s * (X + 1) := by
      have h1 : 2 * (r - 1) + (X + 1) = s - 1 := by omega
      have h2 : s * (2 * (r - 1)) + s * (X + 1) = s * (s - 1) := by
        rw [← mul_add, h1]
      rw [show 2 * (s * (r - 1)) = s * (2 * (r - 1)) by ring]
      omega
    rw [hdiv_sub, hnum]
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
    have hMa : M * a ≤ c0 * (s + 2) + a + 1 := by
      have h1 : a * ((2 + c0 * (s + 2) + a - 1) / a) ≤ 2 + c0 * (s + 2) + a - 1 :=
        Nat.mul_div_le _ _
      change ((2 + c0 * (s + 2) + a - 1) / a) * a ≤ _
      rw [mul_comm]; omega
    have hXa : 2 * P * c0 + 3 * a ≤ X * a := by
      have h1 : 2 * P * c0 ≤ ((2 * P * c0 + a - 1) / a) * a := by
        have hmod := Nat.div_add_mod (2 * P * c0 + a - 1) a
        have hlt := Nat.mod_lt (2 * P * c0 + a - 1) (by omega : 0 < a)
        rw [mul_comm] at hmod
        omega
      dsimp [X]; rw [add_mul]; omega
    have ha_le_c0 : a ≤ c0 := by
      have hc0_ge : 2 * (e + 1) ≤ c0 := Nat.mul_le_mul_right (e + 1) hd
      omega
    have hc0_pos : 1 ≤ c0 := by omega
    have hmul : (M * P * 2) * a ≤ (s * (X + 1)) * a := by
      have hL : (M * P * 2) * a ≤ 2 * P * (c0 * (s + 2) + a + 1) := by
        calc (M * P * 2) * a = 2 * P * (M * a) := by ring
          _ ≤ 2 * P * (c0 * (s + 2) + a + 1) := Nat.mul_le_mul_left _ hMa
      have hR : s * (2 * P * c0 + 4 * a) ≤ (s * (X + 1)) * a := by
        calc s * (2 * P * c0 + 4 * a)
            ≤ s * (X * a + a) := Nat.mul_le_mul_left s (by omega)
          _ = (s * (X + 1)) * a := by ring
      have h4as : 4 * (2 * P * c0 + 3 * a) ≤ 4 * (s * a) := by
        have h1 : X ≤ s := by omega
        have h2 : X * a ≤ s * a := Nat.mul_le_mul_right a h1
        omega
      have hPa : P * a ≤ P * c0 := Nat.mul_le_mul_left P ha_le_c0
      have hP1 : P ≤ P * c0 := Nat.le_mul_of_pos_right P hc0_pos
      have hmid : 2 * P * (c0 * (s + 2) + a + 1) ≤ s * (2 * P * c0 + 4 * a) := by
        have h_exp1 : 2 * P * (c0 * (s + 2) + a + 1) = s * (2 * P * c0) + 4 * (P * c0) + 2 * (P * a) + 2 * P := by ring
        have h_exp2 : s * (2 * P * c0 + 4 * a) = s * (2 * P * c0) + 4 * (s * a) := by ring
        rw [h_exp1, h_exp2]
        have : 4 * (P * c0) + 2 * (P * a) + 2 * P ≤ 8 * (P * c0) := by omega
        have h4as_eq : 4 * (2 * P * c0 + 3 * a) = 8 * (P * c0) + 12 * a := by ring
        rw [h4as_eq] at h4as
        have : 8 * (P * c0) ≤ 4 * (s * a) := by omega
        omega
      exact le_trans hL (le_trans hmid hR)
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  have hsCount : 4 * (q ^ d) ^ 2 * (q ^ d).choose s < m ^ M := by
    have hch : (q ^ d).choose s ≤ (q ^ d) ^ s := PEqualNP.Outside.L_clb_457_aux.N461.choose_le_pow (q ^ d) s
    have h1 : 4 * (q ^ d) ^ 2 * (q ^ d).choose s < 2 ^ (2 + c0 * (s + 2)) := by
      calc 4 * (q ^ d) ^ 2 * (q ^ d).choose s
          ≤ 4 * (q ^ d) ^ 2 * (q ^ d) ^ s := Nat.mul_le_mul_left _ hch
        _ = 4 * (q ^ d) ^ (s + 2) := by rw [pow_add]; ring
        _ < 4 * (2 ^ c0) ^ (s + 2) := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hqd_lt (by omega)) (by decide)
        _ = 2 ^ (2 + c0 * (s + 2)) := by
            rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add]
    have h2 : 2 + c0 * (s + 2) ≤ a * M := by
      change 2 + c0 * (s + 2) ≤ a * ((2 + c0 * (s + 2) + a - 1) / a)
      have hmod := Nat.div_add_mod (2 + c0 * (s + 2) + a - 1) a
      have hlt := Nat.mod_lt (2 + c0 * (s + 2) + a - 1) (by omega : 0 < a)
      omega
    have h3 : 2 ^ (2 + c0 * (s + 2)) ≤ m ^ M := by
      change 2 ^ (2 + c0 * (s + 2)) ≤ (2 ^ a) ^ M
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) h2
    exact lt_of_lt_of_le h1 h3
  have hfloor : (q ^ d * (q ^ d - 1) / 2) ^ g + T + 3 < (q / (16 * k * l ^ 4 * (Nat.log 2 q + 1) ^ 2)) ^ l := by
    set D := 16 * k * l ^ 4 * (e + 1) ^ 2
    have hDpos : 0 < D := by dsimp [D]; positivity
    have hbase : 64 ≤ q / D := by
      apply (Nat.le_div_iff_mul_le hDpos).2
      calc 64 * D = 1024 * k * l ^ 4 * (e + 1) ^ 2 := by dsimp [D]; ring
        _ ≤ 2 ^ e := hK4
        _ ≤ q := h2e_le_q
    have hrhs : 2 ^ (6 * l) ≤ (q / D) ^ l := by
      calc 2 ^ (6 * l) = (2 ^ 6) ^ l := by rw [pow_mul]
        _ = 64 ^ l := by norm_num
        _ ≤ (q / D) ^ l := Nat.pow_le_pow_left hbase l
    have h6l : 2 * g * c0 ≤ 6 * l := by
      have h1 : (2 * g * c0 + 5) / 6 ≤ l := le_max_right _ _
      have hmod := Nat.div_add_mod (2 * g * c0 + 5) 6
      have hlt := Nat.mod_lt (2 * g * c0 + 5) (by decide : 0 < 6)
      omega
    have h1 : (q ^ d * (q ^ d - 1) / 2) ^ g < 2 ^ (2 * g * c0 - 1) := by
      have hqd_sq : q ^ d * (q ^ d - 1) / 2 < 2 ^ (2 * c0 - 1) := by
        have hle : q ^ d * (q ^ d - 1) < (2 ^ c0) ^ 2 := by
          calc q ^ d * (q ^ d - 1) ≤ q ^ d * q ^ d := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
            _ = (q ^ d) ^ 2 := by ring
            _ < (2 ^ c0) ^ 2 := Nat.pow_lt_pow_left hqd_lt (by decide)
        apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2
        have hc0_pos : 1 ≤ c0 := Nat.mul_pos (by omega) (by omega)
        have hpow : 2 ^ (2 * c0 - 1) * 2 = (2 ^ c0) ^ 2 := by
          rw [← pow_succ, show 2 * c0 - 1 + 1 = 2 * c0 by omega, ← pow_mul, mul_comm c0 2]
        rw [hpow]
        exact hle
      have hpow_g : (q ^ d * (q ^ d - 1) / 2) ^ g < (2 ^ (2 * c0 - 1)) ^ g :=
        Nat.pow_lt_pow_left hqd_sq (by omega)
      have hexp : (2 * c0 - 1) * g ≤ 2 * g * c0 - 1 := by
        have hc0_pos : 1 ≤ c0 := Nat.mul_pos (by omega) (by omega)
        have hmul : (2 * c0 - 1) * g + g = 2 * g * c0 := by
          have hle_g : g ≤ 2 * c0 * g := by
            have := Nat.mul_le_mul_right g (by omega : 1 ≤ 2 * c0)
            simpa using this
          rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel hle_g]
          ring
        omega
      calc (q ^ d * (q ^ d - 1) / 2) ^ g
          < (2 ^ (2 * c0 - 1)) ^ g := hpow_g
        _ = 2 ^ ((2 * c0 - 1) * g) := by rw [← pow_mul]
        _ ≤ 2 ^ (2 * g * c0 - 1) := Nat.pow_le_pow_right (by decide) hexp
    have h2 : T + 3 ≤ 2 ^ (2 * g * c0 - 1) := by
      have hc0_ge : 2 * (e + 1) ≤ c0 := Nat.mul_le_mul_right (e + 1) hd
      have hT_le : T + 3 ≤ 2 * c0 := by
        have h1 : (2 * d - 2) * e + 4 ≤ 2 * (d * (e + 1)) := by
          have h2d : 2 * d - 2 ≤ 2 * d := by omega
          have hmul : (2 * d - 2) * e ≤ (2 * d) * e := Nat.mul_le_mul_right e h2d
          have hexp : 2 * (d * (e + 1)) = (2 * d) * e + 2 * d := by ring
          omega
        change (2 * d - 2) * e - a - 1 + 3 ≤ 2 * c0
        omega
      have hpow : 2 * c0 ≤ 2 ^ (2 * c0 - 1) := by
        have hlt := Nat.lt_two_pow_self (n := 2 * c0 - 1)
        have : 2 * c0 = (2 * c0 - 1) + 1 := by omega
        omega
      have hmono : 2 ^ (2 * c0 - 1) ≤ 2 ^ (2 * g * c0 - 1) := by
        apply Nat.pow_le_pow_right (by decide)
        have : 2 * c0 ≤ 2 * g * c0 := by
          rw [mul_assoc]
          exact Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left c0 hg)
        omega
      exact le_trans hT_le (le_trans hpow hmono)
    have hsum : (q ^ d * (q ^ d - 1) / 2) ^ g + T + 3 < 2 ^ (2 * g * c0) := by
      have hc0_pos : 1 ≤ c0 := Nat.mul_pos (by omega) (by omega)
      have h12 : (q ^ d * (q ^ d - 1) / 2) ^ g + (T + 3) < 2 ^ (2 * g * c0 - 1) + 2 ^ (2 * g * c0 - 1) :=
        Nat.add_lt_add_of_lt_of_le h1 h2
      have hdbl : 2 ^ (2 * g * c0 - 1) + 2 ^ (2 * g * c0 - 1) = 2 ^ (2 * g * c0) := by
        have hgc_pos : 1 ≤ g * c0 := Nat.mul_pos hg hc0_pos
        have h2gc_pos : 1 ≤ 2 * g * c0 := by
          rw [mul_assoc]; exact Nat.mul_pos (by decide) hgc_pos
        have h2p : 2 ^ (2 * g * c0) = 2 ^ (2 * g * c0 - 1) * 2 := by
          conv_lhs => rw [show 2 * g * c0 = (2 * g * c0 - 1) + 1 by omega]
          rw [pow_succ]
        omega
      omega
    exact lt_of_lt_of_le hsum (le_trans (Nat.pow_le_pow_right (by decide) h6l) hrhs)
  exact ⟨hd, hm_ge, hr_ge, ht_ge3, hs_ge, hM_ge, h2mL, h16m, hrCount, htCount, hgap, hsCount,
    le_rfl, hsk, hl_ge, hks, hfloor⟩

end PEqualNP.Outside.L_clb_457_aux

namespace PEqualNP.Outside.L_clb_457_aux.N462

private lemma e_ge_194 (e : ℕ) (h : 2 ^ 58 * (e + 1) ^ 18 ≤ 2 ^ e) : 194 ≤ e := by
  by_contra hlt
  push_neg at hlt
  by_cases h1 : e < 58
  · have h2 : 2 ^ 58 ≤ 2 ^ e := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) h
    have h3 : 58 ≤ e := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 h2
    omega
  · by_cases h2 : e < 128
    · have h3 : 2 ^ 58 * 59 ^ 18 ≤ 2 ^ 127 :=
        calc 2 ^ 58 * 59 ^ 18
            ≤ 2 ^ 58 * (e + 1) ^ 18 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 18)
          _ ≤ 2 ^ e := h
          _ ≤ 2 ^ 127 := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at h3
    · by_cases h3 : e < 184
      · have h4 : 2 ^ 58 * 129 ^ 18 ≤ 2 ^ 183 :=
          calc 2 ^ 58 * 129 ^ 18
              ≤ 2 ^ 58 * (e + 1) ^ 18 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 18)
            _ ≤ 2 ^ e := h
            _ ≤ 2 ^ 183 := Nat.pow_le_pow_right (by decide) (by omega)
        norm_num at h4
      · have h4 : 2 ^ 58 * 185 ^ 18 ≤ 2 ^ 193 :=
          calc 2 ^ 58 * 185 ^ 18
              ≤ 2 ^ 58 * (e + 1) ^ 18 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 18)
            _ ≤ 2 ^ e := h
            _ ≤ 2 ^ 193 := Nat.pow_le_pow_right (by decide) (by omega)
        norm_num at h4

end PEqualNP.Outside.L_clb_457_aux.N462

namespace PEqualNP.Outside.L_clb_457_aux
theorem num462 : ∀ d g q : ℕ, 2 ≤ d → 1 ≤ g →
  let e := Nat.log 2 q
  let c0 := d * (e + 1)
  let a := (e + 16 + Nat.clog 2 (g ^ 4 * d ^ 5 * (e + 1) ^ 6)) / 4
  let m := 2 ^ a
  let r := 3 * 2 ^ (e + 2 - a)
  let t := 3 * 2 ^ (e + 2 - 2 * a)
  let P := (t - 1) * (t - 2) / 2
  let s := 2 * r + ((2 * P * c0 + a - 1) / a + 3)
  let M := (2 + c0 * (s + 2) + a - 1) / a
  let l := max 2 ((2 * g * c0 + 5) / 6)
  let k := s + l * (l - 1)
  let T := (2 * d - 2) * e - a - 1
  let L := 2 ^ T
  2 ^ 47 * g ^ 12 * d ^ 11 * (e + 1) ^ 18 ≤ 2 ^ e →
  1 ≤ a ∧ 2 * a ≤ e + 2 ∧ a + 5 ≤ (2 * d - 2) * e ∧ 4 * c0 + 2 ≤ t ∧
  1024 * k * l ^ 4 * (e + 1) ^ 2 ≤ 2 ^ e := by
  intro d g q hd hg e c0 a m r t P s M l k T L hH
  have h58 : 2 ^ 58 * (e + 1) ^ 18 ≤ 2 ^ e := by
    have h1 : 2 ^ 11 ≤ d ^ 11 := Nat.pow_le_pow_left hd 11
    have h2 : 1 ≤ g ^ 12 := Nat.one_le_pow 12 g (by omega)
    calc 2 ^ 58 * (e + 1) ^ 18
        = 2 ^ 47 * 1 * 2 ^ 11 * (e + 1) ^ 18 := by ring
      _ ≤ 2 ^ 47 * g ^ 12 * d ^ 11 * (e + 1) ^ 18 := by gcongr
      _ ≤ 2 ^ e := hH
  have he194 : 194 ≤ e := PEqualNP.Outside.L_clb_457_aux.N462.e_ge_194 e h58
  set B := g ^ 4 * d ^ 5 * (e + 1) ^ 6 with hB_def
  set b := Nat.clog 2 B with hb_def
  have hBge : 2 ^ 50 ≤ B := by
    have h1 : 1 ≤ g ^ 4 := Nat.one_le_pow 4 g (by omega)
    have h2 : 2 ^ 5 ≤ d ^ 5 := Nat.pow_le_pow_left hd 5
    have h3 : 195 ^ 6 ≤ (e + 1) ^ 6 := Nat.pow_le_pow_left (by omega) 6
    have h4 : 2 ^ 50 ≤ 1 * 2 ^ 5 * 195 ^ 6 := by norm_num
    calc 2 ^ 50 ≤ 1 * 2 ^ 5 * 195 ^ 6 := h4
      _ ≤ g ^ 4 * d ^ 5 * (e + 1) ^ 6 := by gcongr
  have hBpos : 1 < B := lt_of_lt_of_le (by norm_num) hBge
  have hb50 : 50 ≤ b := by
    have h1 : 2 ^ 50 ≤ 2 ^ b := le_trans hBge (Nat.le_pow_clog (by decide) B)
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 h1
  have hpowb_le : 2 ^ (b - 1) < B := by
    have h := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).1 (show b - 1 < Nat.clog 2 B by omega)
    exact h
  have hpowb_ge : B ≤ 2 ^ b := Nat.le_pow_clog (by decide) B
  have hpowb_ub : 2 ^ b ≤ 2 * B := by
    have h1 : 2 ^ b = 2 * 2 ^ (b - 1) := by
      conv_lhs => rw [show b = (b - 1) + 1 by omega]
      rw [pow_succ, mul_comm]
    omega
  have hB2 : 2 ^ 47 * B ^ 2 ≤ 2 ^ e := by
    have hg1 : g ^ 8 ≤ g ^ 12 := Nat.pow_le_pow_right hg (by decide)
    have hd1 : d ^ 10 ≤ d ^ 11 := Nat.pow_le_pow_right (by omega) (by decide)
    have he1 : (e + 1) ^ 12 ≤ (e + 1) ^ 18 := Nat.pow_le_pow_right (by omega) (by decide)
    calc 2 ^ 47 * B ^ 2
        = 2 ^ 47 * g ^ 8 * d ^ 10 * (e + 1) ^ 12 := by rw [hB_def]; ring
      _ ≤ 2 ^ 47 * g ^ 12 * d ^ 11 * (e + 1) ^ 18 := by gcongr
      _ ≤ 2 ^ e := hH
  have h2b_le : 2 * b ≤ e - 46 := by
    have hlt : 2 ^ (47 + 2 * (b - 1)) < 2 ^ e := by
      calc 2 ^ (47 + 2 * (b - 1))
          = 2 ^ 47 * (2 ^ (b - 1)) ^ 2 := by rw [pow_add, mul_comm 2 (b - 1), pow_mul]
        _ < 2 ^ 47 * B ^ 2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hpowb_le (by decide)) (by positivity)
        _ ≤ 2 ^ e := hB2
    have hlt2 : 47 + 2 * (b - 1) < e := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 hlt
    omega
  have ha_ge : 1 ≤ a := by
    change 1 ≤ (e + 16 + b) / 4
    omega
  have h2a_le : 2 * a ≤ e + 2 := by
    change 2 * ((e + 16 + b) / 4) ≤ e + 2
    omega
  have ha_lt_T : a + 5 ≤ (2 * d - 2) * e := by
    have h2e : 2 * e ≤ (2 * d - 2) * e := Nat.mul_le_mul_right e (by omega)
    have ha_le : a ≤ e := by
      change (e + 16 + b) / 4 ≤ e
      omega
    omega
  have hc0_ge : 390 ≤ c0 := by
    change 390 ≤ d * (e + 1)
    nlinarith
  have ht_ge : 4 * c0 + 2 ≤ t := by
    have hexp : e - 12 - b ≤ 2 * (e + 2 - 2 * a) := by
      have h4a : 4 * a ≤ e + 16 + b := Nat.mul_div_le (e + 16 + b) 4
      omega
    have hsq : (4 * c0 + 2) ^ 2 ≤ t ^ 2 := by
      have h1 : (4 * c0 + 2) ^ 2 ≤ (5 * c0) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : (5 * c0) ^ 2 * 2 ^ b ≤ 9 * 2 ^ (e - 12) := by
        have hstep1 : (5 * c0) ^ 2 * 2 ^ b ≤ 50 * g ^ 4 * d ^ 7 * (e + 1) ^ 8 := by
          calc (5 * c0) ^ 2 * 2 ^ b
              ≤ (5 * c0) ^ 2 * (2 * B) := Nat.mul_le_mul_left _ hpowb_ub
            _ = 50 * g ^ 4 * d ^ 7 * (e + 1) ^ 8 := by rw [hB_def]; change (5 * (d * (e + 1))) ^ 2 * (2 * (g ^ 4 * d ^ 5 * (e + 1) ^ 6)) = _; ring
        have hstep2 : 50 * g ^ 4 * d ^ 7 * (e + 1) ^ 8 ≤ 9 * 2 ^ 35 * g ^ 12 * d ^ 11 * (e + 1) ^ 18 := by
          have hg1 : g ^ 4 ≤ g ^ 12 := Nat.pow_le_pow_right hg (by decide)
          have hd1 : d ^ 7 ≤ d ^ 11 := Nat.pow_le_pow_right (by omega) (by decide)
          have he1 : (e + 1) ^ 8 ≤ (e + 1) ^ 18 := Nat.pow_le_pow_right (by omega) (by decide)
          have hc : 50 ≤ 9 * 2 ^ 35 := by norm_num
          calc 50 * g ^ 4 * d ^ 7 * (e + 1) ^ 8
              ≤ (9 * 2 ^ 35) * g ^ 12 * d ^ 11 * (e + 1) ^ 18 := by gcongr
            _ = 9 * 2 ^ 35 * g ^ 12 * d ^ 11 * (e + 1) ^ 18 := by ring
        have hstep3 : 2 ^ 35 * g ^ 12 * d ^ 11 * (e + 1) ^ 18 ≤ 2 ^ (e - 12) := by
          have hmul : 2 ^ 12 * (2 ^ 35 * g ^ 12 * d ^ 11 * (e + 1) ^ 18) ≤ 2 ^ 12 * 2 ^ (e - 12) := by
            rw [← pow_add, show 12 + (e - 12) = e by omega]
            calc 2 ^ 12 * (2 ^ 35 * g ^ 12 * d ^ 11 * (e + 1) ^ 18)
                = 2 ^ 47 * g ^ 12 * d ^ 11 * (e + 1) ^ 18 := by ring
              _ ≤ 2 ^ e := hH
          exact Nat.le_of_mul_le_mul_left hmul (by positivity)
        calc (5 * c0) ^ 2 * 2 ^ b
            ≤ 50 * g ^ 4 * d ^ 7 * (e + 1) ^ 8 := hstep1
          _ ≤ 9 * 2 ^ 35 * g ^ 12 * d ^ 11 * (e + 1) ^ 18 := hstep2
          _ = 9 * (2 ^ 35 * g ^ 12 * d ^ 11 * (e + 1) ^ 18) := by ring
          _ ≤ 9 * 2 ^ (e - 12) := Nat.mul_le_mul_left 9 hstep3
      have h3 : (5 * c0) ^ 2 ≤ 9 * 2 ^ (e - 12 - b) := by
        have hmul : (5 * c0) ^ 2 * 2 ^ b ≤ (9 * 2 ^ (e - 12 - b)) * 2 ^ b := by
          rw [mul_assoc, ← pow_add, show e - 12 - b + b = e - 12 by omega]
          exact h2
        exact Nat.le_of_mul_le_mul_right hmul (by positivity)
      calc (4 * c0 + 2) ^ 2
          ≤ (5 * c0) ^ 2 := h1
        _ ≤ 9 * 2 ^ (e - 12 - b) := h3
        _ ≤ 9 * 2 ^ (2 * (e + 2 - 2 * a)) := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) hexp)
        _ = (3 * 2 ^ (e + 2 - 2 * a)) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm (e + 2 - 2 * a) 2]; ring
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).1 hsq

  set U := g * c0 with hU_def
  have hU_ge : 390 ≤ U := by
    calc 390 ≤ 1 * 390 := by omega
      _ ≤ g * c0 := Nat.mul_le_mul hg hc0_ge
  have hl_eq : l = (2 * U + 5) / 6 := by
    change max 2 ((2 * g * c0 + 5) / 6) = (2 * (g * c0) + 5) / 6
    rw [mul_assoc]
    exact max_eq_right (by omega)
  have hl_ub : 300 * l ≤ 101 * U := by
    rw [hl_eq]
    have hdiv : 6 * ((2 * U + 5) / 6) ≤ 2 * U + 5 := Nat.mul_div_le (2 * U + 5) 6
    omega
  have hl_le_U : l ≤ U := by omega
  have hl4_ub : 300 ^ 4 * l ^ 4 ≤ 101 ^ 4 * U ^ 4 := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left hl_ub 4

  have h4a_ge : e + 13 + b ≤ 4 * a := by
    change e + 13 + b ≤ 4 * ((e + 16 + b) / 4)
    omega
  have h2a_ge : 2 ^ 15 * U ^ 4 * (e + 1) ^ 2 ≤ 2 ^ a := by
    have h4 : (2 ^ 15 * U ^ 4 * (e + 1) ^ 2) ^ 4 ≤ (2 ^ a) ^ 4 := by
      have hU4 : (U ^ 4 * (e + 1) ^ 2) ^ 4 = g ^ 16 * d ^ 16 * (e + 1) ^ 24 := by
        rw [hU_def]; change ((g * (d * (e + 1))) ^ 4 * (e + 1) ^ 2) ^ 4 = _; ring
      calc (2 ^ 15 * U ^ 4 * (e + 1) ^ 2) ^ 4
          = 2 ^ 60 * (U ^ 4 * (e + 1) ^ 2) ^ 4 := by ring
        _ = 2 ^ 60 * (g ^ 16 * d ^ 16 * (e + 1) ^ 24) := by rw [hU4]
        _ = 2 ^ 13 * (2 ^ 47 * g ^ 12 * d ^ 11 * (e + 1) ^ 18) * (g ^ 4 * d ^ 5 * (e + 1) ^ 6) := by ring
        _ ≤ 2 ^ 13 * 2 ^ e * B := by rw [← hB_def]; gcongr
        _ ≤ 2 ^ 13 * 2 ^ e * 2 ^ b := Nat.mul_le_mul_left _ hpowb_ge
        _ = 2 ^ (e + 13 + b) := by rw [← pow_add, ← pow_add, show 13 + e + b = e + 13 + b by omega]
        _ ≤ 2 ^ (4 * a) := Nat.pow_le_pow_right (by decide) h4a_ge
        _ = (2 ^ a) ^ 4 := by rw [← pow_mul, mul_comm]
    exact (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).1 h4

  have hpart1 : 64 * (1024 * (2 * r) * l ^ 4 * (e + 1) ^ 2) ≤ 2 ^ e := by
    have hmul : (64 * (1024 * (2 * r) * l ^ 4 * (e + 1) ^ 2)) * 2 ^ a ≤ 2 ^ e * 2 ^ a := by
      have hr_eq : 2 * r * 2 ^ a = 24 * 2 ^ e := by
        change 2 * (3 * 2 ^ (e + 2 - a)) * 2 ^ a = 24 * 2 ^ e
        have ha_le : a ≤ e + 2 := by omega
        calc 2 * (3 * 2 ^ (e + 2 - a)) * 2 ^ a
            = 6 * (2 ^ (e + 2 - a) * 2 ^ a) := by ring
          _ = 6 * 2 ^ (e + 2) := by rw [← pow_add, show e + 2 - a + a = e + 2 by omega]
          _ = 24 * 2 ^ e := by rw [pow_add]; ring
      have h1 : 300 ^ 4 * ((64 * (1024 * (2 * r) * l ^ 4 * (e + 1) ^ 2)) * 2 ^ a)
          ≤ 300 ^ 4 * (2 ^ e * 2 ^ a) := by
        have hconst : 64 * 1024 * 24 * 101 ^ 4 ≤ 300 ^ 4 * 2 ^ 15 := by norm_num
        calc 300 ^ 4 * ((64 * (1024 * (2 * r) * l ^ 4 * (e + 1) ^ 2)) * 2 ^ a)
            = 64 * 1024 * (2 * r * 2 ^ a) * (300 ^ 4 * l ^ 4) * (e + 1) ^ 2 := by ring
          _ = 64 * 1024 * (24 * 2 ^ e) * (300 ^ 4 * l ^ 4) * (e + 1) ^ 2 := by rw [hr_eq]
          _ ≤ 64 * 1024 * (24 * 2 ^ e) * (101 ^ 4 * U ^ 4) * (e + 1) ^ 2 := by gcongr
          _ = (64 * 1024 * 24 * 101 ^ 4) * (2 ^ e * U ^ 4 * (e + 1) ^ 2) := by ring
          _ ≤ (300 ^ 4 * 2 ^ 15) * (2 ^ e * U ^ 4 * (e + 1) ^ 2) := Nat.mul_le_mul_right _ hconst
          _ = 300 ^ 4 * (2 ^ e * (2 ^ 15 * U ^ 4 * (e + 1) ^ 2)) := by ring
          _ ≤ 300 ^ 4 * (2 ^ e * 2 ^ a) := by gcongr
      exact Nat.le_of_mul_le_mul_left h1 (by positivity)
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)

  have hpart2 : 16 * (1024 * ((2 * P * c0) / a) * l ^ 4 * (e + 1) ^ 2) ≤ 15 * 2 ^ e := by
    have h2P : 2 * P ≤ t ^ 2 := by
      have h1 : 2 * ((t - 1) * (t - 2) / 2) ≤ (t - 1) * (t - 2) := Nat.mul_div_le _ 2
      have h2 : (t - 1) * (t - 2) ≤ t * t := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
      rw [← pow_two] at h2
      exact le_trans h1 h2
    have ht2 : t ^ 2 * 2 ^ b ≤ 9 * 2 ^ (e - 9) := by
      have hexp : 2 * (e + 2 - 2 * a) + b ≤ e - 9 := by omega
      calc t ^ 2 * 2 ^ b
          = (3 * 2 ^ (e + 2 - 2 * a)) ^ 2 * 2 ^ b := rfl
        _ = 9 * (2 ^ (2 * (e + 2 - 2 * a)) * 2 ^ b) := by
            rw [mul_pow, ← pow_mul, mul_comm (e + 2 - 2 * a) 2]; ring
        _ = 9 * 2 ^ (2 * (e + 2 - 2 * a) + b) := by rw [← pow_add]
        _ ≤ 9 * 2 ^ (e - 9) := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) hexp)
    have h2Pc0_B : 2 * P * c0 * B ≤ 9 * c0 * 2 ^ (e - 9) := by
      calc 2 * P * c0 * B
          ≤ 2 * P * c0 * 2 ^ b := Nat.mul_le_mul_left _ hpowb_ge
        _ = (2 * P * 2 ^ b) * c0 := by ring
        _ ≤ (t ^ 2 * 2 ^ b) * c0 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2P)
        _ ≤ (9 * 2 ^ (e - 9)) * c0 := Nat.mul_le_mul_right _ ht2
        _ = 9 * c0 * 2 ^ (e - 9) := by ring
    have hB_fac : B = U ^ 4 * (e + 1) * c0 := by
      rw [hB_def, hU_def]
      change g ^ 4 * d ^ 5 * (e + 1) ^ 6 = (g * (d * (e + 1))) ^ 4 * (e + 1) * (d * (e + 1))
      ring
    have h2Pc0_U : 2 * P * c0 * (U ^ 4 * (e + 1)) ≤ 9 * 2 ^ (e - 9) := by
      have hmul : (2 * P * c0 * (U ^ 4 * (e + 1))) * c0 ≤ (9 * 2 ^ (e - 9)) * c0 := by
        calc (2 * P * c0 * (U ^ 4 * (e + 1))) * c0
            = 2 * P * c0 * (U ^ 4 * (e + 1) * c0) := by ring
          _ = 2 * P * c0 * B := by rw [← hB_fac]
          _ ≤ 9 * c0 * 2 ^ (e - 9) := h2Pc0_B
          _ = (9 * 2 ^ (e - 9)) * c0 := by ring
      exact Nat.le_of_mul_le_mul_right hmul (by omega)
    have ha_e : e + 1 ≤ 4 * a := by omega
    have hmul_a : (16 * (1024 * ((2 * P * c0) / a) * l ^ 4 * (e + 1) ^ 2)) * (300 ^ 4 * a)
        ≤ (15 * 2 ^ e) * (300 ^ 4 * a) := by
      have hdiv : ((2 * P * c0) / a) * a ≤ 2 * P * c0 := Nat.div_mul_le_self _ _
      have hconst : 16 * 2 * 9 * 4 * 101 ^ 4 ≤ 15 * 300 ^ 4 := by norm_num
      have hpow9 : 1024 * 2 ^ (e - 9) = 2 * 2 ^ e := by
        calc 1024 * 2 ^ (e - 9)
            = 2 * (2 ^ 9 * 2 ^ (e - 9)) := by ring
          _ = 2 * 2 ^ (9 + (e - 9)) := by rw [← pow_add]
          _ = 2 * 2 ^ e := by rw [show 9 + (e - 9) = e by omega]
      calc (16 * (1024 * ((2 * P * c0) / a) * l ^ 4 * (e + 1) ^ 2)) * (300 ^ 4 * a)
          = 16 * 1024 * (((2 * P * c0) / a) * a) * (300 ^ 4 * l ^ 4) * (e + 1) ^ 2 := by ring
        _ ≤ 16 * 1024 * (2 * P * c0) * (101 ^ 4 * U ^ 4) * (e + 1) ^ 2 := by gcongr
        _ = 16 * 1024 * 101 ^ 4 * (2 * P * c0 * (U ^ 4 * (e + 1))) * (e + 1) := by ring
        _ ≤ 16 * 1024 * 101 ^ 4 * (9 * 2 ^ (e - 9)) * (4 * a) := by gcongr
        _ = 16 * 9 * 4 * 101 ^ 4 * (1024 * 2 ^ (e - 9)) * a := by ring
        _ = 16 * 9 * 4 * 101 ^ 4 * (2 * 2 ^ e) * a := by rw [hpow9]
        _ = (16 * 2 * 9 * 4 * 101 ^ 4) * (2 ^ e * a) := by ring
        _ ≤ (15 * 300 ^ 4) * (2 ^ e * a) := Nat.mul_le_mul_right _ hconst
        _ = (15 * 2 ^ e) * (300 ^ 4 * a) := by ring
    exact Nat.le_of_mul_le_mul_right hmul_a (by positivity)

  have hpart3 : 64 * (1024 * (4 + l * (l - 1)) * l ^ 4 * (e + 1) ^ 2) ≤ 2 ^ e := by
    have h4l : 4 + l * (l - 1) ≤ 2 * U ^ 2 := by
      have h1 : l * (l - 1) ≤ U ^ 2 := by
        rw [pow_two]
        exact Nat.mul_le_mul hl_le_U (le_trans (Nat.sub_le _ _) hl_le_U)
      have h2 : 4 ≤ U ^ 2 := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ U ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hg1 : g ^ 6 ≤ g ^ 12 := Nat.pow_le_pow_right hg (by decide)
    have hd1 : d ^ 6 ≤ d ^ 11 := Nat.pow_le_pow_right (by omega) (by decide)
    have he1 : (e + 1) ^ 8 ≤ (e + 1) ^ 18 := Nat.pow_le_pow_right (by omega) (by decide)
    have hc : 64 * 1024 * 2 ≤ 2 ^ 47 := by norm_num
    calc 64 * (1024 * (4 + l * (l - 1)) * l ^ 4 * (e + 1) ^ 2)
        ≤ 64 * (1024 * (2 * U ^ 2) * U ^ 4 * (e + 1) ^ 2) := by gcongr
      _ = (64 * 1024 * 2) * g ^ 6 * d ^ 6 * (e + 1) ^ 8 := by rw [hU_def]; change _ = (64 * 1024 * 2) * g ^ 6 * d ^ 6 * (e + 1) ^ 8; change 64 * (1024 * (2 * (g * (d * (e + 1))) ^ 2) * (g * (d * (e + 1))) ^ 4 * (e + 1) ^ 2) = _; ring
      _ ≤ 2 ^ 47 * g ^ 12 * d ^ 11 * (e + 1) ^ 18 := by gcongr
      _ ≤ 2 ^ e := hH

  have hk_split : k ≤ 2 * r + (2 * P * c0) / a + (4 + l * (l - 1)) := by
    have hdiv : (2 * P * c0 + a - 1) / a ≤ (2 * P * c0) / a + 1 := by
      have h1 : 2 * P * c0 + a - 1 ≤ 2 * P * c0 + a := by omega
      calc (2 * P * c0 + a - 1) / a
          ≤ (2 * P * c0 + a) / a := Nat.div_le_div_right h1
        _ = (2 * P * c0) / a + 1 := Nat.add_div_right _ (by omega)
    change 2 * r + ((2 * P * c0 + a - 1) / a + 3) + l * (l - 1) ≤ _
    omega
  have hK4 : 1024 * k * l ^ 4 * (e + 1) ^ 2 ≤ 2 ^ e := by
    have hsum : 64 * (1024 * k * l ^ 4 * (e + 1) ^ 2) ≤ 64 * 2 ^ e := by
      calc 64 * (1024 * k * l ^ 4 * (e + 1) ^ 2)
          ≤ 64 * (1024 * (2 * r + (2 * P * c0) / a + (4 + l * (l - 1))) * l ^ 4 * (e + 1) ^ 2) := by gcongr
        _ = 64 * (1024 * (2 * r) * l ^ 4 * (e + 1) ^ 2)
            + 4 * (16 * (1024 * ((2 * P * c0) / a) * l ^ 4 * (e + 1) ^ 2))
            + 64 * (1024 * (4 + l * (l - 1)) * l ^ 4 * (e + 1) ^ 2) := by ring
        _ ≤ 2 ^ e + 4 * (15 * 2 ^ e) + 2 ^ e :=
            Nat.add_le_add (Nat.add_le_add hpart1 (Nat.mul_le_mul_left 4 hpart2)) hpart3
        _ ≤ 64 * 2 ^ e := by
            have h62 : 2 ^ e + 4 * (15 * 2 ^ e) + 2 ^ e = 62 * 2 ^ e := by ring
            rw [h62]
            exact Nat.mul_le_mul_right _ (by decide)
    exact Nat.le_of_mul_le_mul_left hsum (by positivity)
  exact ⟨ha_ge, h2a_le, ha_lt_T, ht_ge, hK4⟩

end PEqualNP.Outside.L_clb_457_aux

namespace PEqualNP.Outside.L_clb_457_aux.N463

private lemma pow18_step (m : ℕ) (hm : 54 ≤ m) : (4 * m + 4) ^ 18 ≤ 2 ^ (m + 112) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hlin : 220 * (4 * (k + 1) + 4) ≤ 224 * (4 * k + 4) := by omega
    have hpow : (220 * (4 * (k + 1) + 4)) ^ 18 ≤ (224 * (4 * k + 4)) ^ 18 :=
      Nat.pow_le_pow_left hlin 18
    rw [mul_pow, mul_pow] at hpow
    have hrat : (224 : ℕ) ^ 18 ≤ 2 * 220 ^ 18 := by norm_num
    have hmul : 220 ^ 18 * (4 * (k + 1) + 4) ^ 18 ≤ 220 ^ 18 * (2 * (4 * k + 4) ^ 18) :=
      calc 220 ^ 18 * (4 * (k + 1) + 4) ^ 18
          ≤ 224 ^ 18 * (4 * k + 4) ^ 18 := hpow
        _ ≤ (2 * 220 ^ 18) * (4 * k + 4) ^ 18 := Nat.mul_le_mul_right _ hrat
        _ = 220 ^ 18 * (2 * (4 * k + 4) ^ 18) := by ring
    have hstep : (4 * (k + 1) + 4) ^ 18 ≤ 2 * (4 * k + 4) ^ 18 :=
      Nat.le_of_mul_le_mul_left hmul (by positivity)
    calc (4 * (k + 1) + 4) ^ 18
        ≤ 2 * (4 * k + 4) ^ 18 := hstep
      _ ≤ 2 * 2 ^ (k + 112) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1 + 112) := by
          have : k + 1 + 112 = (k + 112) + 1 := by omega
          rw [this]; ring

end PEqualNP.Outside.L_clb_457_aux.N463

namespace PEqualNP.Outside.L_clb_457_aux
theorem num463 : ∀ d g q : ℕ, 2 ≤ d → 1 ≤ g →
  let e := Nat.log 2 q
  let c0 := d * (e + 1)
  let a := (e + 16 + Nat.clog 2 (g ^ 4 * d ^ 5 * (e + 1) ^ 6)) / 4
  let m := 2 ^ a
  let r := 3 * 2 ^ (e + 2 - a)
  let t := 3 * 2 ^ (e + 2 - 2 * a)
  let P := (t - 1) * (t - 2) / 2
  let s := 2 * r + ((2 * P * c0 + a - 1) / a + 3)
  let M := (2 + c0 * (s + 2) + a - 1) / a
  let l := max 2 ((2 * g * c0 + 5) / 6)
  let k := s + l * (l - 1)
  let T := (2 * d - 2) * e - a - 1
  let L := 2 ^ T
  216 + 17 * Nat.clog 2 g + 16 * Nat.clog 2 d ≤ e →
  2 ^ 47 * g ^ 12 * d ^ 11 * (e + 1) ^ 18 ≤ 2 ^ e := by
  intro d g q _ _ e _ _ _ _ _ _ _ _ _ _ _ _ he
  set cg := Nat.clog 2 g
  set cd := Nat.clog 2 d
  have hg : g ≤ 2 ^ cg := Nat.le_pow_clog (by decide : 1 < 2) g
  have hd : d ≤ 2 ^ cd := Nat.le_pow_clog (by decide : 1 < 2) d
  have hg12 : g ^ 12 ≤ 2 ^ (12 * cg) := by
    calc g ^ 12 ≤ (2 ^ cg) ^ 12 := Nat.pow_le_pow_left hg 12
      _ = 2 ^ (12 * cg) := by rw [← pow_mul, mul_comm]
  have hd11 : d ^ 11 ≤ 2 ^ (11 * cd) := by
    calc d ^ 11 ≤ (2 ^ cd) ^ 11 := Nat.pow_le_pow_left hd 11
      _ = 2 ^ (11 * cd) := by rw [← pow_mul, mul_comm]
  have hm54 : 54 ≤ e / 4 := by omega
  have he18 : (e + 1) ^ 18 ≤ 2 ^ (e / 4 + 112) := by
    calc (e + 1) ^ 18 ≤ (4 * (e / 4) + 4) ^ 18 := Nat.pow_le_pow_left (by omega) 18
      _ ≤ 2 ^ (e / 4 + 112) := PEqualNP.Outside.L_clb_457_aux.N463.pow18_step (e / 4) hm54
  calc 2 ^ 47 * g ^ 12 * d ^ 11 * (e + 1) ^ 18
      ≤ 2 ^ 47 * 2 ^ (12 * cg) * 2 ^ (11 * cd) * 2 ^ (e / 4 + 112) := by gcongr
    _ = 2 ^ (47 + 12 * cg + 11 * cd + (e / 4 + 112)) := by
        rw [← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)

end PEqualNP.Outside.L_clb_457_aux

open PEqualNP.Outside.L_clb_457_aux in
theorem PEqualNP.Outside.L_clb_457 : (
∀ d c : ℕ, 2 ≤ d → 1 ≤ c → ∃ q0 : ℕ, ∀ q : ℕ, q0 ≤ q → Nat.Prime q →
  let e := Nat.log 2 q
  let c0 := d * (e + 1)
  let a := (e + 16 + Nat.clog 2 (c ^ 4 * d ^ 5 * (e + 1) ^ 6)) / 4
  let r := 3 * 2 ^ (e + 2 - a)
  let t := 3 * 2 ^ (e + 2 - 2 * a)
  let P := (t - 1) * (t - 2) / 2
  let s := 2 * r + ((2 * P * c0 + a - 1) / a + 3)
  let l := max 2 ((2 * c * c0 + 5) / 6)
  let k := s + l * (l - 1)
  let T := (2 * d - 2) * e - a - 1
  ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C →
    (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ T →
    (∀ x : Fin (q ^ d * (q ^ d - 1) / 2) → Bool, (C.eval (List.ofFn x) = true ↔
      (∃ K : Finset (Fin (q ^ d)), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
        (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true))) →
    (q ^ d * (q ^ d - 1) / 2) ^ c < C.size
) := by
  intro d c hd hc
  let E := 216 + 17 * Nat.clog 2 c + 16 * Nat.clog 2 d
  refine ⟨2^E,?_⟩
  intro q scale prime
  let e := Nat.log 2 q
  let c0 := d*(e+1)
  let a := (e+16+Nat.clog 2 (c^4*d^5*(e+1)^6))/4
  let m := 2^a
  let r := 3*2^(e+2-a)
  let t := 3*2^(e+2-2*a)
  let P := (t-1)*(t-2)/2
  let s := 2*r+((2*P*c0+a-1)/a+3)
  let M := (2+c0*(s+2)+a-1)/a
  let l := max 2 ((2*c*c0+5)/6)
  let k := s+l*(l-1)
  let T := (2*d-2)*e-a-1
  have large : E ≤ e := Nat.le_log_of_pow_le (by decide) scale
  have expBound := num463 d c q hd hc large
  obtain ⟨ha,h2a,h5a,ht,hs⟩ := num462 d c q hd hc expBound
  obtain ⟨dim,hm,hr,ht3,hs2,hM,blocks,volume,rCount,tCount,room,sCount,powT,sk,hl,lroom,strict⟩ :=
    num461 d c q a hd hc ha h2a h5a ht hs
  change ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C →
    (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ T →
    (∀ x : Fin (q^d*(q^d-1)/2) → Bool, C.eval (List.ofFn x) = true ↔
      ∃ K : Finset (Fin (q^d)), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i:Nat) < (j:Nat) →
        (List.ofFn x).getD ((j:Nat)*((j:Nat)-1)/2+(i:Nat)) false = true) →
    (q^d*(q^d-1)/2)^c < C.size
  intro C fan neg eval
  have lower := C246 q d (2^T) m r t s M k l T C prime dim hm hr ht3 hs2 hM blocks volume rCount tCount room sCount powT sk hl lroom fan neg eval
  have sumBound : (q^d*(q^d-1)/2)^c + T + 3 < C.size + T + 3 := lt_of_lt_of_le strict lower
  omega
