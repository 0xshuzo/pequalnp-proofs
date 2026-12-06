import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1739

open scoped Classical

open Finset

noncomputable section

def IsUp {k : ℕ} (lt : Fin k → Fin k → Prop) (U : Finset (Fin k)) : Prop :=
  ∀ x y, lt x y → x ∈ U → y ∈ U

def fiber {p k : ℕ} (lt : Fin k → Fin k → Prop) (σ : Fin p → Fin k) (X : Finset (Fin p)) :
    Finset (Finset (Fin k)) :=
  univ.filter (fun U => IsUp lt U ∧ univ.filter (fun i => σ i ∉ U) = X)

def HostP (p : ℕ) (a : Fin p → ℕ) (m : Finset (Fin p) → ℕ) (cap : Option ℕ) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∃ (n : Nat) (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (shore : Finset (Fin n)),
    cap.elim True (fun t => n ≤ t) ∧ Function.Injective s ∧
    (∀ i, w (s i) = a i ∧ s i ∈ shore) ∧
    (∀ e ∈ G, e.1 < e.2 ∧ (e.1 ∈ shore ↔ e.2 ∉ shore)) ∧
    ∀ X : Finset (Fin p),
      let cover := fun (C : Finset (Fin n)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
      (Finset.univ.filter (fun C : Finset (Fin n) =>
        cover C ∧ Finset.univ.filter (fun i => s i ∉ C) = X ∧
        ∀ T, cover T → C.sum w ≤ T.sum w)).card = m X

theorem engine (p k : ℕ) (lt : Fin k → Fin k → Prop) (σ : Fin p → Fin k)
    (hσ : Function.Injective σ) (b : Fin k → ℕ) (hb : ∀ x, 0 < b x) (a : Fin p → ℕ)
    (hab : ∀ i, b (σ i) = a i) :
    HostP p a (fun X => (fiber lt σ X).card) (some (k + k)) := by
  let L : Fin k → Fin (k + k) := fun x => Fin.castAdd k x
  let R : Fin k → Fin (k + k) := fun x => Fin.natAdd k x
  let G : Finset (Fin (k + k) × Fin (k + k)) :=
    (univ.filter (fun q : Fin k × Fin k => q.1 = q.2 ∨ lt q.2 q.1)).image (fun q => (L q.1, R q.2))
  let w : Fin (k + k) → ℕ := Fin.addCases (motive := fun _ => ℕ) b b
  let shore : Finset (Fin (k + k)) := univ.filter (fun v => v.val < k)
  have hL : ∀ x, (L x).val = x.val := fun x => rfl
  have hR : ∀ x, (R x).val = k + x.val := fun x => rfl
  have hLR : ∀ x y, L x ≠ R y := by
    intro x y h; have := congrArg Fin.val h; rw [hL, hR] at this; omega
  have hLL : ∀ x y, L x = L y → x = y := by
    intro x y h; have := congrArg Fin.val h; rw [hL, hL] at this; exact Fin.ext this
  have hRR : ∀ x y, R x = R y → x = y := by
    intro x y h; have := congrArg Fin.val h; rw [hR, hR] at this; exact Fin.ext (by omega)
  have hcases : ∀ v : Fin (k + k), (∃ x, v = L x) ∨ (∃ x, v = R x) := by
    intro v
    refine Fin.addCases (motive := fun v => (∃ x, v = L x) ∨ (∃ x, v = R x))
      (fun x => Or.inl ⟨x, rfl⟩) (fun x => Or.inr ⟨x, rfl⟩) v
  have hwL : ∀ x, w (L x) = b x := fun x => Fin.addCases_left x
  have hwR : ∀ x, w (R x) = b x := fun x => Fin.addCases_right x
  have hcov : ∀ C : Finset (Fin (k + k)), (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ↔
      ∀ x y, (x = y ∨ lt y x) → L x ∈ C ∨ R y ∈ C := by
    intro C; constructor
    · intro h x y hxy
      exact h (L x, R y) (mem_image.2 ⟨(x, y), by simp [hxy], rfl⟩)
    · intro h e he
      obtain ⟨⟨x, y⟩, hq, rfl⟩ := mem_image.1 he
      exact h x y (by simpa using hq)
  have hsum : ∀ C : Finset (Fin (k + k)), C.sum w =
      ∑ x : Fin k, ((if L x ∈ C then b x else 0) + (if R x ∈ C then b x else 0)) := by
    intro C
    have h1 : C.sum w = ∑ v, if v ∈ C then w v else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext v; simp
    rw [h1, Fin.sum_univ_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    show (if L x ∈ C then w (L x) else 0) + (if R x ∈ C then w (R x) else 0) = _
    rw [hwL, hwR]
  have hlow : ∀ C : Finset (Fin (k + k)), (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) →
      ∑ x : Fin k, b x ≤ C.sum w := by
    intro C hC
    rw [hsum]
    refine Finset.sum_le_sum (fun x _ => ?_)
    rcases (hcov C).1 hC x x (Or.inl rfl) with h | h <;> simp [h]

  let CU : Finset (Fin k) → Finset (Fin (k + k)) := fun U =>
    univ.filter (fun v => Fin.addCases (motive := fun _ => Prop) (fun x => x ∈ U) (fun x => x ∉ U) v)
  have hCUL : ∀ U x, L x ∈ CU U ↔ x ∈ U := fun U x => by
    simp only [CU, mem_filter, mem_univ, true_and, L]; rw [Fin.addCases_left]
  have hCUR : ∀ U x, R x ∈ CU U ↔ x ∉ U := fun U x => by
    simp only [CU, mem_filter, mem_univ, true_and, R]; rw [Fin.addCases_right]
  have hCUw : ∀ U, (CU U).sum w = ∑ x : Fin k, b x := by
    intro U; rw [hsum]; refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases h : x ∈ U <;> simp [hCUL, hCUR, h]
  have hCUc : ∀ U, IsUp lt U → ∀ e ∈ G, e.1 ∈ CU U ∨ e.2 ∈ CU U := by
    intro U hU; rw [hcov]; intro x y hxy
    rw [hCUL, hCUR]
    rcases hxy with rfl | hxy
    · exact (em _)
    · by_cases hy : y ∈ U
      · exact Or.inl (hU y x hxy hy)
      · exact Or.inr hy
  have hmin : ∀ C : Finset (Fin (k + k)), (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) →
      (∀ T : Finset (Fin (k + k)), (∀ e ∈ G, e.1 ∈ T ∨ e.2 ∈ T) → C.sum w ≤ T.sum w) →
      ∀ x, (L x ∈ C ↔ R x ∉ C) := by
    intro C hC hm
    have hle : C.sum w ≤ ∑ x : Fin k, b x := by
      have := hm (CU ∅) (hCUc ∅ (fun _ _ _ h => absurd h (Finset.notMem_empty _)))
      rwa [hCUw] at this
    have heq : ∑ x : Fin k, b x = ∑ x : Fin k,
        ((if L x ∈ C then b x else 0) + (if R x ∈ C then b x else 0)) := by
      rw [← hsum]; exact le_antisymm (hlow C hC) hle
    have hpt := (Finset.sum_eq_sum_iff_of_le (fun x _ => by
      rcases (hcov C).1 hC x x (Or.inl rfl) with h | h <;> simp [h])).1 heq
    intro x
    have := hpt x (mem_univ x)
    have hbx := hb x
    have hc := (hcov C).1 hC x x (Or.inl rfl)
    by_cases h1 : L x ∈ C <;> by_cases h2 : R x ∈ C <;> simp [h1, h2] at this hc ⊢ <;> omega
  refine ⟨k + k, G, fun i => L (σ i), w, shore, le_refl _, ?_, ?_, ?_, ?_⟩
  · intro i j h; exact hσ (hLL _ _ h)
  · intro i; exact ⟨by rw [hwL, hab], by simp [shore, hL]⟩
  · intro e he
    obtain ⟨⟨x, y⟩, _, rfl⟩ := mem_image.1 he
    refine ⟨?_, ?_⟩
    · show (L x).val < (R y).val
      rw [hL, hR]; omega
    · simp [shore, hL, hR]
  · intro X
    simp only
    symm
    refine Finset.card_nbij' CU (fun C => univ.filter (fun x => L x ∈ C)) ?_ ?_ ?_ ?_
    · intro U hU
      simp only [fiber, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hU ⊢
      refine ⟨hCUc U hU.1, ?_, ?_⟩
      · rw [← hU.2]; ext i; simp [hCUL]
      · intro T hT; rw [hCUw]; exact hlow T hT
    · intro C hC
      simp only [fiber, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hC ⊢
      obtain ⟨hc, htr, hm⟩ := hC
      have hx := hmin C hc hm
      refine ⟨?_, ?_⟩
      · intro x y hxy hx'
        simp only [mem_filter, mem_univ, true_and] at hx' ⊢
        rcases (hcov C).1 hc y x (Or.inr hxy) with h | h
        · exact h
        · exact absurd h ((hx x).1 hx')
      · rw [← htr]; ext i; simp
    · intro U _
      ext x; simp [hCUL]
    · intro C hC
      simp only [fiber, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hC
      have hx := hmin C hC.1 hC.2.2
      ext v
      rcases hcases v with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · rw [hCUL]; simp
      · rw [hCUR]; simp only [mem_filter, mem_univ, true_and]
        rw [hx x]; simp

theorem rep (p : ℕ) (a : Fin p → ℕ) (m : Finset (Fin p) → ℕ) (r : Fin p → Fin p → Prop)
    (hirr : ∀ i, ¬ r i i) (htr : ∀ i j t, r i j → r j t → r i t)
    (hh : HostP p a m none)
    (hpos : ∀ X : Finset (Fin p), 0 < m X ↔ ∀ i j, r i j → j ∈ X → i ∈ X) :
    ∃ (k : ℕ) (lt : Fin k → Fin k → Prop) (σ : Fin p → Fin k),
      (∀ x, ¬ lt x x) ∧ (∀ x y z, lt x y → lt y z → lt x z) ∧ Function.Injective σ ∧
      ∀ X, m X = (fiber lt σ X).card := by
  obtain ⟨n, G, s, w, shore, -, hs, hsw, hG, hcnt⟩ := hh
  have hex : ∀ X : Finset (Fin p), (∀ i j, r i j → j ∈ X → i ∈ X) →
      ∃ C : Finset (Fin n), (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧ (∀ i, i ∈ X ↔ s i ∉ C) ∧
        ∀ T : Finset (Fin n), (∀ e ∈ G, e.1 ∈ T ∨ e.2 ∈ T) → C.sum w ≤ T.sum w := by
    intro X hX
    have h1 := (hpos X).2 hX
    have h2 := hcnt X
    simp only at h2
    rw [← h2] at h1
    obtain ⟨C, hC⟩ := Finset.card_pos.1 h1
    simp only [mem_filter, mem_univ, true_and] at hC
    refine ⟨C, hC.1, fun i => ?_, hC.2.2⟩
    rw [← hC.2.1]; simp
  let cover : Finset (Fin n) → Prop := fun C => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
  let M : Finset (Finset (Fin n)) :=
    univ.filter (fun C => cover C ∧ ∀ T, cover T → C.sum w ≤ T.sum w)
  have hM : ∀ C, C ∈ M ↔ cover C ∧ ∀ T, cover T → C.sum w ≤ T.sum w := by
    intro C; simp [M]
  let f : Fin n → Finset (Fin n) → Prop := fun v C => (v ∈ shore ↔ v ∈ C)
  let meet : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) := fun C D =>
    univ.filter (fun v => if v ∈ shore then v ∈ C ∧ v ∈ D else v ∈ C ∨ v ∈ D)
  let join : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) := fun C D =>
    univ.filter (fun v => if v ∈ shore then v ∈ C ∨ v ∈ D else v ∈ C ∧ v ∈ D)
  have hfm : ∀ v C D, f v (meet C D) ↔ f v C ∧ f v D := by
    intro v C D; simp only [f, meet, mem_filter, mem_univ, true_and]
    by_cases hv : v ∈ shore <;> simp [hv] <;> tauto
  have hfj : ∀ v C D, f v (join C D) ↔ f v C ∨ f v D := by
    intro v C D; simp only [f, join, mem_filter, mem_univ, true_and]
    by_cases hv : v ∈ shore <;> simp [hv] <;> tauto
  have hcm : ∀ C D, cover C → cover D → cover (meet C D) ∧ cover (join C D) := by
    intro C D hC hD
    constructor <;> intro e he <;> have h1 := hC e he <;> have h2 := hD e he <;>
      have h3 := (hG e he).2 <;> simp only [meet, join, mem_filter, mem_univ, true_and] <;>
      by_cases ha : e.1 ∈ shore <;> by_cases hb : e.2 ∈ shore <;> simp [ha, hb] at h3 ⊢ <;> tauto
  have hsumf : ∀ C : Finset (Fin n), C.sum w = ∑ v, if v ∈ C then w v else 0 := by
    intro C; rw [← Finset.sum_filter]; congr 1; ext v; simp
  have hwm : ∀ C D, (meet C D).sum w + (join C D).sum w = C.sum w + D.sum w := by
    intro C D
    rw [hsumf (meet C D), hsumf (join C D), hsumf C, hsumf D, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl (fun v _ => ?_)
    simp only [meet, join, mem_filter, mem_univ, true_and]
    by_cases hv : v ∈ shore <;> by_cases hc : v ∈ C <;> by_cases hd : v ∈ D <;> simp [hv, hc, hd]
  have hMm : ∀ C D, C ∈ M → D ∈ M → meet C D ∈ M ∧ join C D ∈ M := by
    intro C D hC hD
    rw [hM] at hC hD
    obtain ⟨c1, c2⟩ := hcm C D hC.1 hD.1
    have e4 := hC.2 D hD.1
    have e5 := hD.2 C hC.1
    have hw := hwm C D
    refine ⟨(hM _).2 ⟨c1, fun T hT => ?_⟩, (hM _).2 ⟨c2, fun T hT => ?_⟩⟩
    · have := hC.2 T hT; have := hD.2 _ c2; omega
    · have := hC.2 T hT; have := hC.2 _ c1; omega
  have hext : ∀ C D : Finset (Fin n), (∀ v, f v C ↔ f v D) → C = D := by
    intro C D h; ext v; have a1 := h v; simp only [f] at a1
    by_cases hv : v ∈ shore <;> simp only [hv, true_iff, false_iff] at a1 <;> tauto
  let tS : Finset (Fin n) → Finset (Fin n) := fun C => univ.filter (fun v => f v C)
  have hminex : ∀ S : Finset (Finset (Fin n)), S.Nonempty → (∀ C ∈ S, ∀ D ∈ S, meet C D ∈ S) →
      ∃ C ∈ S, ∀ D ∈ S, ∀ v, f v C → f v D := by
    intro S hne hcl
    obtain ⟨C, hC, hmin⟩ := Finset.exists_min_image S (fun C => (tS C).card) hne
    refine ⟨C, hC, fun D hD v hv => ?_⟩
    have hsub : tS (meet C D) ⊆ tS C := by
      intro u hu; simp only [tS, mem_filter, mem_univ, true_and] at hu ⊢
      exact ((hfm u C D).1 hu).1
    have heq := Finset.eq_of_subset_of_card_le hsub (hmin _ (hcl C hC D hD))
    have : v ∈ tS (meet C D) := by
      rw [heq]; simp only [tS, mem_filter, mem_univ, true_and]; exact hv
    simp only [tS, mem_filter, mem_univ, true_and] at this
    exact ((hfm v C D).1 this).2
  have hmaxex : ∀ S : Finset (Finset (Fin n)), S.Nonempty → (∀ C ∈ S, ∀ D ∈ S, join C D ∈ S) →
      ∃ C ∈ S, ∀ D ∈ S, ∀ v, f v D → f v C := by
    intro S hne hcl
    obtain ⟨C, hC, hmax⟩ := Finset.exists_max_image S (fun C => (tS C).card) hne
    refine ⟨C, hC, fun D hD v hv => ?_⟩
    have hsub : tS C ⊆ tS (join C D) := by
      intro u hu; simp only [tS, mem_filter, mem_univ, true_and] at hu ⊢
      exact (hfj u C D).2 (Or.inl hu)
    have heq := Finset.eq_of_subset_of_card_le hsub (hmax _ (hcl C hC D hD))
    have : v ∈ tS (join C D) := by
      simp only [tS, mem_filter, mem_univ, true_and]; exact (hfj v C D).2 (Or.inr hv)
    rw [← heq] at this
    simp only [tS, mem_filter, mem_univ, true_and] at this
    exact this
  obtain ⟨C0, hC0c, hC0t, hC0m⟩ := hex ∅ (fun _ _ _ h => absurd h (Finset.notMem_empty _))
  have hC0 : C0 ∈ M := (hM C0).2 ⟨hC0c, hC0m⟩
  obtain ⟨C1, hC1c, hC1t, hC1m⟩ := hex univ (fun _ _ _ _ => mem_univ _)
  have hC1 : C1 ∈ M := (hM C1).2 ⟨hC1c, hC1m⟩
  obtain ⟨Top, hTop, hTopmax⟩ := hmaxex M ⟨C0, hC0⟩ (fun C hC D hD => (hMm C D hC hD).2)
  let F : Fin n → Finset (Finset (Fin n)) := fun v => M.filter (fun C => f v C)
  let H : Finset (Finset (Finset (Fin n))) :=
    (univ.image F).filter (fun S => S.Nonempty ∧ S ≠ M)
  have hFmem : ∀ v C, C ∈ F v ↔ C ∈ M ∧ f v C := by intro v C; simp [F]
  have hFsub : ∀ v, F v ⊆ M := fun v => filter_subset _ _
  have hHmem : ∀ S, S ∈ H ↔ (∃ v, F v = S) ∧ S.Nonempty ∧ S ≠ M := by intro S; simp [H]
  let k := H.card
  let e : H ≃ Fin k := H.equivFin
  let FF : Fin k → Finset (Finset (Fin n)) := fun x => (e.symm x).1
  have hFF : ∀ x, FF x ∈ H := fun x => (e.symm x).2
  have hFFinj : ∀ x y, FF x = FF y → x = y := by
    intro x y h
    have : e.symm x = e.symm y := Subtype.ext h
    exact e.symm.injective this
  have hFFsurj : ∀ S (hS : S ∈ H), FF (e ⟨S, hS⟩) = S := by intro S hS; simp [FF]
  have hsH : ∀ i, F (s i) ∈ H := by
    intro i; rw [hHmem]; refine ⟨⟨s i, rfl⟩, ⟨C0, ?_⟩, ?_⟩
    · rw [hFmem]; refine ⟨hC0, ?_⟩
      have : s i ∈ C0 := by
        by_contra h; exact Finset.notMem_empty i ((hC0t i).2 h)
      exact iff_of_true (hsw i).2 this
    · intro h
      have h1 : C1 ∈ F (s i) := by rw [h]; exact hC1
      rw [hFmem] at h1
      exact (hC1t i).1 (mem_univ _) (h1.2.1 (hsw i).2)
  let σ : Fin p → Fin k := fun i => e ⟨F (s i), hsH i⟩
  have hsep : ∀ i j, ¬ r i j → i ≠ j → F (s i) ≠ F (s j) := by
    intro i j hij hne heq
    obtain ⟨C, hCc, hCt, hCm⟩ := hex (univ.filter (fun t => r t j ∨ t = j)) (by
      intro a b hab hb
      simp only [mem_filter, mem_univ, true_and] at hb ⊢
      rcases hb with hb | rfl
      · exact Or.inl (htr _ _ _ hab hb)
      · exact Or.inl hab)
    have hj : s j ∉ C := (hCt j).1 (by simp)
    have hi : s i ∈ C := by
      by_contra h
      have := (hCt i).2 h
      simp only [mem_filter, mem_univ, true_and] at this
      tauto
    have : C ∈ F (s i) := (hFmem _ _).2 ⟨(hM C).2 ⟨hCc, hCm⟩, iff_of_true (hsw i).2 hi⟩
    rw [heq, hFmem] at this
    exact hj ((this.2).1 (hsw j).2)
  have hσinj : Function.Injective σ := by
    intro i j hij
    have h1 : F (s i) = F (s j) := by
      rw [← hFFsurj _ (hsH i), ← hFFsurj _ (hsH j)]; exact congrArg FF hij
    by_contra hne
    by_cases h : r i j
    · exact hsep j i (fun h' => hirr i (htr _ _ _ h h')) (Ne.symm hne) h1.symm
    · exact hsep i j h hne h1
  have hFFv : ∀ x, ∃ v, FF x = F v := by
    intro x; obtain ⟨⟨v, hv⟩, _, _⟩ := (hHmem _).1 (hFF x); exact ⟨v, hv.symm⟩
  refine ⟨k, fun x y => FF x ⊂ FF y, σ, fun x => ssubset_irrefl _,
    fun x y z h1 h2 => h1.trans h2, hσinj, fun X => ?_⟩
  have h2 := hcnt X
  simp only at h2
  rw [← h2]
  have htrace : ∀ C, C ∈ M → ∀ i, (s i ∉ C ↔ σ i ∉ univ.filter (fun x => C ∈ FF x)) := by
    intro C hC i
    simp only [mem_filter, mem_univ, true_and, σ]
    rw [hFFsurj _ (hsH i), hFmem]
    have := (hsw i).2
    simp only [f]
    tauto
  apply Finset.card_nbij (fun C => univ.filter (fun x => C ∈ FF x))
  · intro C hC
    have hC' := Finset.mem_coe.1 hC
    simp only [mem_filter, mem_univ, true_and] at hC'
    obtain ⟨hCc, hCt, hCm⟩ := hC'
    have hCM : C ∈ M := (hM C).2 ⟨hCc, hCm⟩
    rw [Finset.mem_coe, fiber, mem_filter]
    refine ⟨mem_univ _, ?_, ?_⟩
    · intro x y hxy hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact subset_of_ssubset hxy hx
    · rw [← hCt]; ext i
      have := htrace C hCM i
      simp only [mem_filter, mem_univ, true_and] at this ⊢
      exact this.symm
  · intro C hC D hD hCD
    have hC' := Finset.mem_coe.1 hC
    have hD' := Finset.mem_coe.1 hD
    simp only [mem_filter, mem_univ, true_and] at hC' hD'
    have hCM : C ∈ M := (hM C).2 ⟨hC'.1, hC'.2.2⟩
    have hDM : D ∈ M := (hM D).2 ⟨hD'.1, hD'.2.2⟩
    apply hext
    intro v
    have hFv : C ∈ F v ↔ D ∈ F v := by
      by_cases hvH : F v ∈ H
      · have := congrArg (fun U => e ⟨F v, hvH⟩ ∈ U) hCD
        simp only [mem_filter, mem_univ, true_and] at this
        rw [hFFsurj] at this
        rw [this]
      · rw [hHmem] at hvH
        have : ¬ (F v).Nonempty ∨ F v = M := by
          by_contra hc; rw [not_or, not_not] at hc; exact hvH ⟨⟨v, rfl⟩, hc⟩
        rcases this with h | h
        · rw [Finset.not_nonempty_iff_eq_empty] at h; rw [h]; simp
        · rw [h]; exact iff_of_true hCM hDM
    rw [hFmem, hFmem] at hFv
    exact ⟨fun h => (hFv.1 ⟨hCM, h⟩).2, fun h => (hFv.2 ⟨hDM, h⟩).2⟩
  · intro U hU
    rw [Finset.mem_coe, fiber, mem_filter] at hU
    obtain ⟨-, hUup, hUt⟩ := hU
    let SU := M.filter (fun C => ∀ x ∈ U, C ∈ FF x)
    have hSUcl : ∀ C ∈ SU, ∀ D ∈ SU, meet C D ∈ SU := by
      intro C hC D hD
      simp only [SU, mem_filter] at hC hD ⊢
      refine ⟨(hMm C D hC.1 hD.1).1, fun x hx => ?_⟩
      obtain ⟨v, hv⟩ := hFFv x
      have h1 := hC.2 x hx; have h2 := hD.2 x hx
      rw [hv, hFmem] at h1 h2 ⊢
      exact ⟨(hMm C D hC.1 hD.1).1, (hfm v C D).2 ⟨h1.2, h2.2⟩⟩
    have hTopSU : Top ∈ SU := by
      simp only [SU, mem_filter]
      refine ⟨hTop, fun x _ => ?_⟩
      obtain ⟨v, hv⟩ := hFFv x
      obtain ⟨-, ⟨D, hD⟩, -⟩ := (hHmem _).1 (hFF x)
      rw [hv, hFmem] at hD ⊢
      exact ⟨hTop, hTopmax D hD.1 v hD.2⟩
    obtain ⟨Cs, hCs, hCsmin⟩ := hminex SU ⟨Top, hTopSU⟩ hSUcl
    have hCsM : Cs ∈ M := (mem_filter.1 hCs).1
    have hΦ : univ.filter (fun x => Cs ∈ FF x) = U := by
      ext x; simp only [mem_filter, mem_univ, true_and]; constructor
      · intro hx; by_contra hxU
        obtain ⟨v0, hv0⟩ := hFFv x
        let S' := M.filter (fun D => ¬ f v0 D)
        have hS'ne : S'.Nonempty := by
          obtain ⟨-, -, hneM⟩ := (hHmem _).1 (hFF x)
          have hss : FF x ⊂ M := Finset.ssubset_iff_subset_ne.2 ⟨hv0 ▸ hFsub v0, hneM⟩
          obtain ⟨D, hDM, hDx⟩ := Finset.exists_of_ssubset hss
          refine ⟨D, mem_filter.2 ⟨hDM, fun hf => hDx ?_⟩⟩
          rw [hv0, hFmem]; exact ⟨hDM, hf⟩
        have hS'cl : ∀ C ∈ S', ∀ D ∈ S', join C D ∈ S' := by
          intro C hC D hD
          simp only [S', mem_filter] at hC hD ⊢
          refine ⟨(hMm C D hC.1 hD.1).2, fun hf => ?_⟩
          rcases (hfj v0 C D).1 hf with h | h
          · exact hC.2 h
          · exact hD.2 h
        obtain ⟨Dm, hDm, hDmax⟩ := hmaxex S' hS'ne hS'cl
        have hDmM : Dm ∈ M := (mem_filter.1 hDm).1
        have hDmSU : Dm ∈ SU := by
          simp only [SU, mem_filter]
          refine ⟨hDmM, fun y hy => ?_⟩
          obtain ⟨v1, hv1⟩ := hFFv y
          have hns : ¬ FF y ⊆ FF x := by
            intro hsub
            by_cases heq : FF y = FF x
            · exact hxU (hFFinj y x heq ▸ hy)
            · exact hxU (hUup y x (Finset.ssubset_iff_subset_ne.2 ⟨hsub, heq⟩) hy)
          obtain ⟨D, hDy, hDx⟩ := Finset.not_subset.1 hns
          have hDM : D ∈ M := (hv1 ▸ hFsub v1) hDy
          have hDS' : D ∈ S' := by
            refine mem_filter.2 ⟨hDM, fun hf => hDx ?_⟩
            rw [hv0, hFmem]; exact ⟨hDM, hf⟩
          rw [hv1, hFmem] at hDy ⊢
          exact ⟨hDmM, hDmax D hDS' v1 hDy.2⟩
        have hfx : f v0 Cs := by
          have := hx; rw [hv0, hFmem] at this; exact this.2
        exact (mem_filter.1 hDm).2 (hCsmin Dm hDmSU v0 hfx)
      · intro hx; exact (mem_filter.1 hCs).2 x hx
    refine ⟨Cs, ?_, hΦ⟩
    rw [Finset.mem_coe, mem_filter]
    have hCsM' := (hM Cs).1 hCsM
    refine ⟨mem_univ _, hCsM'.1, ?_, hCsM'.2⟩
    rw [← hUt]; ext i
    simp only [mem_filter, mem_univ, true_and]
    rw [htrace Cs hCsM i, hΦ]

theorem mem_fiber {p k : ℕ} (lt : Fin k → Fin k → Prop) (σ : Fin p → Fin k)
    (X : Finset (Fin p)) (U : Finset (Fin k)) :
    U ∈ fiber lt σ X ↔ IsUp lt U ∧ ∀ i, i ∈ X ↔ σ i ∉ U := by
  simp only [fiber, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun i => by rw [← h2]; simp⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by ext i; simp [h2]⟩

theorem lt_r {p k : ℕ} (lt : Fin k → Fin k → Prop) (σ : Fin p → Fin k)
    (r : Fin p → Fin p → Prop) (htr : ∀ i j t, r i j → r j t → r i t)
    (hirr : ∀ x, ¬ lt x x)
    (hpos : ∀ X : Finset (Fin p), 0 < (fiber lt σ X).card → ∀ i j, r i j → j ∈ X → i ∈ X)
    (hpos' : ∀ X : Finset (Fin p), (∀ i j, r i j → j ∈ X → i ∈ X) → 0 < (fiber lt σ X).card) :
    ∀ i j, lt (σ i) (σ j) → r i j := by
  intro i j hij
  by_contra h
  have hX := hpos' (univ.filter (fun t => r t j ∨ t = j)) (by
      intro a b hab hb
      simp only [mem_filter, mem_univ, true_and] at hb ⊢
      rcases hb with hb | rfl
      · exact Or.inl (htr _ _ _ hab hb)
      · exact Or.inl hab)
  obtain ⟨U, hU⟩ := Finset.card_pos.1 hX
  rw [mem_fiber] at hU
  have hj : σ j ∉ U := (hU.2 j).1 (by simp)
  have hne : i ≠ j := by rintro rfl; exact hirr _ hij
  have hi : σ i ∈ U := by
    by_contra hc
    have := (hU.2 i).2 hc
    simp only [mem_filter, mem_univ, true_and] at this
    tauto
  exact hj (hU.1 _ _ hij hi)

theorem free_of_hits {p k : ℕ} (lt : Fin k → Fin k → Prop) (σ : Fin p → Fin k)
    (r : Fin p → Fin p → Prop) (htr : ∀ x y z, lt x y → lt y z → lt x z)
    (hlr : ∀ i j, lt (σ i) (σ j) → r i j)
    (Q : Finset (Finset (Fin p)))
    (hhits : ∀ A B : Finset (Fin p), (∀ i ∈ A, ∀ j ∈ B, r i j) → ∃ X ∈ Q, A ⊆ X ∧ Disjoint B X)
    (x : Fin k) :
    ∃ X ∈ Q, (∀ i, lt (σ i) x → i ∈ X) ∧ (∀ i, lt x (σ i) → i ∉ X) := by
  obtain ⟨X, hXQ, hA, hB⟩ := hhits (univ.filter (fun i => lt (σ i) x))
    (univ.filter (fun i => lt x (σ i))) (by
      intro i hi j hj
      simp only [mem_filter, mem_univ, true_and] at hi hj
      exact hlr i j (htr _ _ _ hi hj))
  refine ⟨X, hXQ, fun i hi => hA (by simp [hi]), fun i hi hiX => ?_⟩
  exact Finset.disjoint_left.1 hB (by simp [hi]) hiX

theorem kbound {p k : ℕ} (lt : Fin k → Fin k → Prop) (σ : Fin p → Fin k)
    (r : Fin p → Fin p → Prop) (hirr : ∀ x, ¬ lt x x) (htr : ∀ x y z, lt x y → lt y z → lt x z)
    (hσ : Function.Injective σ) (hlr : ∀ i j, lt (σ i) (σ j) → r i j)
    (Q : Finset (Finset (Fin p))) (hQ : ∀ X ∈ Q, ∀ i j, r i j → j ∈ X → i ∈ X)
    (hhits : ∀ A B : Finset (Fin p), (∀ i ∈ A, ∀ j ∈ B, r i j) → ∃ X ∈ Q, A ⊆ X ∧ Disjoint B X) :
    k ≤ p + Q.sum (fun X => (fiber lt σ X).card - 1) := by
  let N : Finset (Fin k) := univ.filter (fun x => ∀ i, σ i ≠ x)
  let free : Finset (Fin p) → Fin k → Prop := fun X x =>
    (∀ i, lt (σ i) x → i ∈ X) ∧ (∀ i, lt x (σ i) → i ∉ X)
  have hk : k = p + N.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
      (fun x => ∃ i, σ i = x)
    have h2 : (univ.filter (fun x => ∃ i, σ i = x)) = univ.image σ := by
      ext x; simp
    rw [h2, Finset.card_image_of_injective _ hσ, Finset.card_univ, Fintype.card_fin,
      Finset.card_univ, Fintype.card_fin] at h1
    have h3 : (univ.filter (fun x => ¬ ∃ i, σ i = x)) = N := by
      ext x; simp [N]
    rw [h3] at h1; omega
  have hcover : N ⊆ Q.biUnion (fun X => N.filter (free X)) := by
    intro x hx
    obtain ⟨X, hXQ, h1, h2⟩ := free_of_hits lt σ r htr hlr Q hhits x
    exact Finset.mem_biUnion.2 ⟨X, hXQ, mem_filter.2 ⟨hx, h1, h2⟩⟩
  have hfib : ∀ X ∈ Q, (N.filter (free X)).card + 1 ≤ (fiber lt σ X).card := by
    intro X hXQ
    have hid := hQ X hXQ
    let F1 : Finset (Fin k) := univ.filter (fun y => ∃ i, i ∉ X ∧ (σ i = y ∨ lt (σ i) y))
    let Ux : Fin k → Finset (Fin k) := fun x => F1 ∪ univ.filter (fun y => y = x ∨ lt x y)
    have hF1s : ∀ i, σ i ∈ F1 ↔ i ∉ X := by
      intro i; simp only [F1, mem_filter, mem_univ, true_and]; constructor
      · rintro ⟨i', hi', h | h⟩
        · rw [hσ h] at hi'; exact hi'
        · intro hi; exact hi' (hid _ _ (hlr _ _ h) hi)
      · intro hi; exact ⟨i, hi, Or.inl rfl⟩
    have hF1up : IsUp lt F1 := by
      intro y z hyz hy
      simp only [F1, mem_filter, mem_univ, true_and] at hy ⊢
      obtain ⟨i, hi, h | h⟩ := hy
      · subst h; exact ⟨i, hi, Or.inr hyz⟩
      · exact ⟨i, hi, Or.inr (htr _ _ _ h hyz)⟩
    have hnf : ∀ x ∈ N.filter (free X), x ∉ F1 := by
      intro x hx hxF
      simp only [N, free, mem_filter, mem_univ, true_and] at hx
      simp only [F1, mem_filter, mem_univ, true_and] at hxF
      obtain ⟨i, hi, h | h⟩ := hxF
      · exact hx.1 i h
      · exact hi (hx.2.1 i h)
    have hF1fib : F1 ∈ fiber lt σ X := by
      rw [mem_fiber]; refine ⟨hF1up, fun i => ?_⟩
      rw [hF1s]; tauto
    have hUxfib : ∀ x ∈ N.filter (free X), Ux x ∈ fiber lt σ X := by
      intro x hx
      have hx' := hx
      simp only [N, free, mem_filter, mem_univ, true_and] at hx'
      rw [mem_fiber]; refine ⟨?_, fun i => ?_⟩
      · intro y z hyz hy
        simp only [Ux, mem_union, mem_filter, mem_univ, true_and] at hy ⊢
        rcases hy with hy | hy
        · exact Or.inl (hF1up y z hyz hy)
        · rcases hy with rfl | hy
          · exact Or.inr (Or.inr hyz)
          · exact Or.inr (Or.inr (htr _ _ _ hy hyz))
      · simp only [Ux, mem_union, mem_filter, mem_univ, true_and]
        rw [hF1s]
        constructor
        · intro hi h
          rcases h with h | h | h
          · exact h hi
          · exact hx'.1 i h
          · exact hx'.2.2 i h hi
        · intro h; by_contra hi; exact h (Or.inl hi)
    have hinj : Set.InjOn Ux (N.filter (free X)) := by
      intro x hx y hy hxy
      have hxx : x ∈ Ux x := by simp [Ux]
      have hyy : y ∈ Ux y := by simp [Ux]
      rw [hxy] at hxx
      rw [← hxy] at hyy
      simp only [Ux, mem_union, mem_filter, mem_univ, true_and] at hxx hyy
      rcases hxx with h1 | h1
      · exact absurd h1 (hnf x hx)
      rcases hyy with h2 | h2
      · exact absurd h2 (hnf y hy)
      rcases h1 with h1 | h1
      · exact h1
      rcases h2 with h2 | h2
      · exact h2.symm
      exact absurd (htr _ _ _ h1 h2) (hirr _)
    have hsub : (N.filter (free X)).image Ux ⊂ fiber lt σ X := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨F1, hF1fib, ?_⟩
        intro h
        obtain ⟨x, hx, hxe⟩ := mem_image.1 h
        have : x ∈ Ux x := by simp [Ux]
        rw [hxe] at this
        exact hnf x hx this
      · intro U hU
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hU
        exact hUxfib x hx
    have := Finset.card_lt_card hsub
    rw [Finset.card_image_of_injOn hinj] at this
    omega
  have h1 := Finset.card_le_card hcover
  have h2 := Finset.card_biUnion_le (s := Q) (t := fun X => N.filter (free X))
  have h3 : Q.sum (fun X => (N.filter (free X)).card) ≤ Q.sum (fun X => (fiber lt σ X).card - 1) := by
    refine Finset.sum_le_sum (fun X hX => ?_)
    have := hfib X hX; omega
  omega

theorem intervals {p k : ℕ} (lt : Fin k → Fin k → Prop) (σ : Fin p → Fin k)
    (r : Fin p → Fin p → Prop) (htr : ∀ x y z, lt x y → lt y z → lt x z)
    (hσ : Function.Injective σ) (hlr : ∀ i j, lt (σ i) (σ j) → r i j)
    (Q : Finset (Finset (Fin p))) (hQ : ∀ X ∈ Q, ∀ i j, r i j → j ∈ X → i ∈ X)
    (hhits : ∀ A B : Finset (Fin p), (∀ i ∈ A, ∀ j ∈ B, r i j) → ∃ X ∈ Q, A ⊆ X ∧ Disjoint B X) :
    ∃ (n : ℕ) (lo hi : Fin n → Finset (Fin p)), n ≤ Q.prod (fun X => (fiber lt σ X).card) ∧
      (∀ j, lo j ⊆ hi j) ∧
      ∀ X : Finset (Fin p), (∀ i j, r i j → j ∈ X → i ∈ X) →
        (fiber lt σ X).card = (univ.filter (fun j => lo j ⊆ X ∧ X ⊆ hi j)).card := by
  let N : Finset (Fin k) := univ.filter (fun x => ∀ i, σ i ≠ x)
  have hNs : ∀ i, σ i ∉ N := by intro i h; simp only [N, mem_filter, mem_univ, true_and] at h; exact h i rfl
  have hNc : ∀ y, y ∉ N → ∃ i, σ i = y := by intro y hy; simpa [N] using hy
  let JS : Finset (Finset (Fin k)) := (univ.filter (fun U => IsUp lt U)).image (fun U => U ∩ N)
  have hJS : ∀ J ∈ JS, ∃ U0, IsUp lt U0 ∧ J = U0 ∩ N := by
    intro J hJ; obtain ⟨U0, hU0, rfl⟩ := mem_image.1 hJ; exact ⟨U0, (mem_filter.1 hU0).2, rfl⟩
  let loF : Finset (Fin k) → Finset (Fin p) := fun J =>
    univ.filter (fun i => ∃ y ∈ N, y ∉ J ∧ lt (σ i) y)
  let hiF : Finset (Fin k) → Finset (Fin p) := fun J =>
    univ.filter (fun i => ∀ x ∈ J, ¬ lt x (σ i))
  let e : JS ≃ Fin JS.card := JS.equivFin
  let JJ : Fin JS.card → Finset (Fin k) := fun j => (e.symm j).1
  have hJJ : ∀ j, JJ j ∈ JS := fun j => (e.symm j).2
  refine ⟨JS.card, fun j => loF (JJ j), fun j => hiF (JJ j), ?_, ?_, ?_⟩
  · let proj : Finset (Fin p) → Finset (Fin k) → Finset (Fin k) := fun X J =>
      univ.filter (fun y => (∃ i, i ∉ X ∧ (σ i = y ∨ lt (σ i) y)) ∨
        (y ∈ J ∧ ∀ i, i ∈ X → ¬ lt y (σ i)))
    have hproj : ∀ X ∈ Q, ∀ J ∈ JS, proj X J ∈ fiber lt σ X := by
      intro X hXQ J hJ
      have hid := hQ X hXQ
      obtain ⟨U0, hU0, rfl⟩ := hJS J hJ
      rw [mem_fiber]; refine ⟨?_, fun i => ?_⟩
      · intro y z hyz hy
        simp only [proj, mem_filter, mem_univ, true_and, mem_inter] at hy ⊢
        rcases hy with ⟨i, hi, h | h⟩ | ⟨⟨hyU, hyN⟩, hc⟩
        · subst h; exact Or.inl ⟨i, hi, Or.inr hyz⟩
        · exact Or.inl ⟨i, hi, Or.inr (htr _ _ _ h hyz)⟩
        · by_cases hzN : z ∈ N
          · exact Or.inr ⟨⟨hU0 y z hyz hyU, hzN⟩, fun i hi h => hc i hi (htr _ _ _ hyz h)⟩
          · obtain ⟨j, rfl⟩ := hNc z hzN
            exact Or.inl ⟨j, fun hj => hc j hj hyz, Or.inl rfl⟩
      · simp only [proj, mem_filter, mem_univ, true_and, mem_inter]
        constructor
        · intro hi h
          rcases h with ⟨i', hi', h | h⟩ | ⟨⟨_, hN⟩, _⟩
          · rw [hσ h] at hi'; exact hi' hi
          · exact hi' (hid _ _ (hlr _ _ h) hi)
          · exact hNs i hN
        · intro h; by_contra hi; exact h (Or.inl ⟨i, hi, Or.inl rfl⟩)
    have hcard : (Fintype.piFinset (fun X : {X // X ∈ Q} => fiber lt σ X.1)).card =
        Q.prod (fun X => (fiber lt σ X).card) := by
      rw [Fintype.card_piFinset]; exact Finset.prod_coe_sort Q (fun X => (fiber lt σ X).card)
    rw [← hcard]
    apply Finset.card_le_card_of_injOn (fun J (X : {X // X ∈ Q}) => proj X.1 J)
    · intro J hJ
      rw [mem_coe, Fintype.mem_piFinset]
      intro X; exact hproj X.1 X.2 J hJ
    · intro J1 hJ1 J2 hJ2 heq
      have hs1 : J1 ⊆ N := by
        obtain ⟨U0, _, rfl⟩ := hJS J1 hJ1; exact inter_subset_right
      have hs2 : J2 ⊆ N := by
        obtain ⟨U0, _, rfl⟩ := hJS J2 hJ2; exact inter_subset_right
      ext x
      by_cases hxN : x ∈ N
      · obtain ⟨X, hXQ, h1, h2⟩ := free_of_hits lt σ r htr hlr Q hhits x
        have key : ∀ J, x ∈ proj X J ↔ x ∈ J := by
          intro J
          simp only [proj, mem_filter, mem_univ, true_and]
          constructor
          · rintro (⟨i, hi, h | h⟩ | ⟨h, _⟩)
            · exact absurd (h ▸ hxN) (hNs i)
            · exact absurd (h1 i h) hi
            · exact h
          · intro h; exact Or.inr ⟨h, fun i hi hlt => h2 i hlt hi⟩
        have := congrFun heq ⟨X, hXQ⟩
        simp only at this
        rw [← key J1, ← key J2, this]
      · exact iff_of_false (fun h => hxN (hs1 h)) (fun h => hxN (hs2 h))
  · intro j i hi'
    obtain ⟨U0, hU0, hJ⟩ := hJS _ (hJJ j)
    simp only [loF, hiF, mem_filter, mem_univ, true_and] at hi' ⊢
    obtain ⟨y, hyN, hyJ, hlt⟩ := hi'
    intro x hx hxl
    rw [hJ] at hx hyJ
    have hyU : y ∉ U0 := fun h => hyJ (mem_inter.2 ⟨h, hyN⟩)
    exact hyU (hU0 _ _ hlt (hU0 _ _ hxl (mem_inter.1 hx).1))
  · intro X hX
    have h1 : (univ.filter (fun j => loF (JJ j) ⊆ X ∧ X ⊆ hiF (JJ j))).card =
        (JS.filter (fun J => loF J ⊆ X ∧ X ⊆ hiF J)).card := by
      apply Finset.card_nbij JJ
      · intro j hj
        rw [mem_coe, mem_filter] at hj ⊢
        exact ⟨hJJ j, hj.2⟩
      · intro j1 _ j2 _ h; exact e.symm.injective (Subtype.ext h)
      · intro J hJ
        rw [mem_coe, mem_filter] at hJ
        have hJe : JJ (e ⟨J, hJ.1⟩) = J := by simp [JJ]
        refine ⟨e ⟨J, hJ.1⟩, ?_, hJe⟩
        rw [mem_coe, mem_filter, hJe]
        exact ⟨mem_univ _, hJ.2⟩
    rw [h1]
    apply Finset.card_nbij (fun U => U ∩ N)
    · intro U hU
      rw [mem_coe, mem_fiber] at hU
      rw [mem_coe, mem_filter]
      refine ⟨mem_image.2 ⟨U, mem_filter.2 ⟨mem_univ _, hU.1⟩, rfl⟩, ?_, ?_⟩
      · intro i hi
        simp only [loF, mem_filter, mem_univ, true_and, mem_inter] at hi
        obtain ⟨y, hyN, hyU, hlt⟩ := hi
        rw [hU.2 i]; intro hiU; exact hyU ⟨hU.1 _ _ hlt hiU, hyN⟩
      · intro i hiX
        simp only [hiF, mem_filter, mem_univ, true_and, mem_inter]
        intro x hx hlt; exact (hU.2 i).1 hiX (hU.1 _ _ hlt hx.1)
    · intro U1 hU1 U2 hU2 heq
      rw [mem_coe, mem_fiber] at hU1 hU2
      simp only at heq
      ext y; by_cases hyN : y ∈ N
      · have := congrArg (y ∈ ·) heq
        simp only [mem_inter, hyN, and_true] at this
        rw [this]
      · obtain ⟨i, rfl⟩ := hNc y hyN
        have a1 := hU1.2 i; have a2 := hU2.2 i; tauto
    · intro J hJ
      rw [mem_coe, mem_filter] at hJ
      obtain ⟨hJS', hlo, hhi⟩ := hJ
      obtain ⟨U0, hU0, rfl⟩ := hJS _ hJS'
      refine ⟨(U0 ∩ N) ∪ univ.filter (fun y => ∃ i, i ∉ X ∧ σ i = y), ?_, ?_⟩
      · rw [mem_coe, mem_fiber]; refine ⟨?_, fun i => ?_⟩
        · intro y z hyz hy
          simp only [mem_union, mem_inter, mem_filter, mem_univ, true_and] at hy ⊢
          rcases hy with ⟨hyU, hyN⟩ | ⟨i, hi, rfl⟩
          · by_cases hzN : z ∈ N
            · exact Or.inl ⟨hU0 _ _ hyz hyU, hzN⟩
            · obtain ⟨j, rfl⟩ := hNc z hzN
              refine Or.inr ⟨j, fun hj => ?_, rfl⟩
              have := hhi hj
              simp only [hiF, mem_filter, mem_univ, true_and, mem_inter] at this
              exact this y ⟨hyU, hyN⟩ hyz
          · by_cases hzN : z ∈ N
            · refine Or.inl ⟨?_, hzN⟩
              by_contra hzU
              apply hi; apply hlo
              simp only [loF, mem_filter, mem_univ, true_and, mem_inter]
              exact ⟨z, hzN, fun h => hzU h.1, hyz⟩
            · obtain ⟨j, rfl⟩ := hNc z hzN
              exact Or.inr ⟨j, fun hj => hi (hX _ _ (hlr _ _ hyz) hj), rfl⟩
        · simp only [mem_union, mem_inter, mem_filter, mem_univ, true_and]
          constructor
          · rintro hi (⟨_, hN⟩ | ⟨i', hi', h⟩)
            · exact hNs i hN
            · rw [hσ h] at hi'; exact hi' hi
          · intro h; by_contra hi; exact h (Or.inr ⟨i, hi, rfl⟩)
      · ext y; simp only [mem_union, mem_inter, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨h | ⟨i, _, rfl⟩, hyN⟩
          · exact h
          · exact absurd hyN (hNs i)
        · rintro ⟨h1, h2⟩; exact ⟨Or.inl ⟨h1, h2⟩, h2⟩

theorem host_none {p : ℕ} {a : Fin p → ℕ} {m : Finset (Fin p) → ℕ} {t : ℕ}
    (h : HostP p a m (some t)) : HostP p a m none := by
  obtain ⟨n, G, s, w, sh, -, rest⟩ := h
  exact ⟨n, G, s, w, sh, trivial, rest⟩

theorem host_mono {p : ℕ} {a : Fin p → ℕ} {m : Finset (Fin p) → ℕ} {t t' : ℕ}
    (h : HostP p a m (some t)) (ht : t ≤ t') : HostP p a m (some t') := by
  obtain ⟨n, G, s, w, sh, hn, rest⟩ := h
  exact ⟨n, G, s, w, sh, le_trans (show n ≤ t from hn) ht, rest⟩

theorem chain_count (p u v : ℕ) (hp : 2 ≤ p) (hu : 0 < u) (hv : 0 < v) (X : Finset (Fin p)) :
    let B := p + (u - 1)
    let k := B + (v - 1)
    let lt : Fin k → Fin k → Prop := fun x y =>
      (p ≤ x.val ∧ x.val < B ∧ ((p ≤ y.val ∧ y.val < B ∧ x.val < y.val) ∨ y.val = 0)) ∨
      (B ≤ y.val ∧ (x.val = 1 ∨ (B ≤ x.val ∧ x.val < y.val)))
    let σ : Fin p → Fin k := fun i => ⟨i.val, by omega⟩
    (fiber lt σ X).card =
      (if (⟨0, by omega⟩ : Fin p) ∉ X then u else 1) * (if (⟨1, by omega⟩ : Fin p) ∈ X then v else 1) := by
  intro B k lt σ
  set i0 : Fin p := ⟨0, by omega⟩ with hi0
  set i1 : Fin p := ⟨1, by omega⟩ with hi1
  set cu := (if i0 ∉ X then u else 1) with hcu
  set cv := (if i1 ∈ X then v else 1) with hcv
  have hcu1 : 1 ≤ cu ∧ cu ≤ u := by
    rw [hcu]; split_ifs <;> omega
  have hcv1 : 1 ≤ cv ∧ cv ≤ v := by
    rw [hcv]; split_ifs <;> omega
  have hσv : ∀ i, (σ i).val = i.val := fun i => rfl
  have hsamp : ∀ (y : Fin k), y.val < p → ∃ i, σ i = y := by
    intro y hy; exact ⟨⟨y.val, hy⟩, Fin.ext rfl⟩
  have hσinj : Function.Injective σ := by
    intro i j h; have := congrArg Fin.val h; exact Fin.ext this
  let g : ℕ × ℕ → Finset (Fin k) := fun ab => univ.filter (fun y =>
    (∃ i, i ∉ X ∧ σ i = y) ∨ (p ≤ y.val ∧ y.val < B ∧ B ≤ y.val + ab.1) ∨
      (B ≤ y.val ∧ B + ab.2 ≤ y.val))
  have hgs : ∀ ab i, σ i ∈ g ab ↔ i ∉ X := by
    intro ab i
    simp only [g, mem_filter, mem_univ, true_and, hσv]
    have := i.isLt
    constructor
    · rintro (⟨i', hi', h⟩ | h | h)
      · rw [hσinj h] at hi'; exact hi'
      · omega
      · omega
    · intro h; exact Or.inl ⟨i, h, rfl⟩
  have hcard : ((range cu) ×ˢ (range cv)).card = cu * cv := by simp
  rw [← hcard]; symm
  apply Finset.card_nbij g
  · rintro ⟨α, β⟩ hab
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hab
    rw [mem_coe, mem_fiber]
    refine ⟨?_, fun i => by rw [hgs]; tauto⟩
    intro y z hyz hy
    simp only [g, mem_filter, mem_univ, true_and] at hy ⊢
    simp only [lt] at hyz
    rcases hy with ⟨i, hi, rfl⟩ | hy | hy
    · have hil := i.isLt
      rw [hσv] at hyz

      have h1 : i.val = 1 ∧ B ≤ z.val := by omega
      have hi1' : i = i1 := Fin.ext h1.1
      have : cv = 1 := by rw [hcv, if_neg (hi1' ▸ hi)]
      right; right; omega
    · rcases hyz with ⟨-, -, h | h⟩ | h
      · right; left; omega
      · left
        have hα : 0 < α := by omega
        have : cu ≠ 1 := by omega
        have hi0X : i0 ∉ X := by
          by_contra hc; rw [hcu, if_neg (not_not.2 hc)] at this; exact this rfl
        exact ⟨i0, hi0X, Fin.ext (by rw [hσv]; exact h.symm)⟩
      · omega
    · right; right; omega
  · rintro ⟨α, β⟩ hab ⟨α', β'⟩ hab' heq
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hab hab'
    have key : ∀ y : Fin k, y ∈ g (α, β) ↔ y ∈ g (α', β') := fun y => by rw [heq]
    have hA : α = α' := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := key ⟨B - α', by omega⟩
        simp only [g, mem_filter, mem_univ, true_and] at this
        have hs : ¬ ∃ i, i ∉ X ∧ σ i = (⟨B - α', by omega⟩ : Fin k) := by
          rintro ⟨i, -, hi⟩; have := congrArg Fin.val hi; rw [hσv] at this; simp at this; omega
        simp only [hs, false_or] at this; omega
      · have := key ⟨B - α, by omega⟩
        simp only [g, mem_filter, mem_univ, true_and] at this
        have hs : ¬ ∃ i, i ∉ X ∧ σ i = (⟨B - α, by omega⟩ : Fin k) := by
          rintro ⟨i, -, hi⟩; have := congrArg Fin.val hi; rw [hσv] at this; simp at this; omega
        simp only [hs, false_or] at this; omega
    have hB : β = β' := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := key ⟨B + β, by omega⟩
        simp only [g, mem_filter, mem_univ, true_and] at this
        have hs : ¬ ∃ i, i ∉ X ∧ σ i = (⟨B + β, by omega⟩ : Fin k) := by
          rintro ⟨i, -, hi⟩; have := congrArg Fin.val hi; rw [hσv] at this; simp at this; omega
        simp only [hs, false_or] at this; omega
      · have := key ⟨B + β', by omega⟩
        simp only [g, mem_filter, mem_univ, true_and] at this
        have hs : ¬ ∃ i, i ∉ X ∧ σ i = (⟨B + β', by omega⟩ : Fin k) := by
          rintro ⟨i, -, hi⟩; have := congrArg Fin.val hi; rw [hσv] at this; simp at this; omega
        simp only [hs, false_or] at this; omega
    rw [hA, hB]
  · intro U hU
    rw [mem_coe, mem_fiber] at hU
    obtain ⟨hup, htr⟩ := hU
    let SC := U.filter (fun y => p ≤ y.val ∧ y.val < B)
    let SD := U.filter (fun y => B ≤ y.val)
    let tC : ℕ := if h : SC.Nonempty then (SC.min' h).val else B
    let tD : ℕ := if h : SD.Nonempty then (SD.min' h).val else k
    have hC : ∀ y : Fin k, p ≤ y.val → y.val < B → (y ∈ U ↔ tC ≤ y.val) := by
      intro y h1 h2
      constructor
      · intro hy
        have hyS : y ∈ SC := mem_filter.2 ⟨hy, h1, h2⟩
        have hne : SC.Nonempty := ⟨y, hyS⟩
        simp only [tC, dite_cond_eq_true (eq_true hne)]
        exact SC.min'_le y hyS
      · intro ht
        by_cases hne : SC.Nonempty
        · simp only [tC, dite_cond_eq_true (eq_true hne)] at ht
          have hm := SC.min'_mem hne
          have hm' := mem_filter.1 hm
          by_cases he : SC.min' hne = y
          · rw [← he]; exact hm'.1
          · have hlt : (SC.min' hne).val < y.val := by
              have : (SC.min' hne).val ≠ y.val := fun h => he (Fin.ext h)
              omega
            exact hup _ _ (Or.inl ⟨hm'.2.1, hm'.2.2, Or.inl ⟨h1, h2, hlt⟩⟩) hm'.1
        · simp only [tC, dite_cond_eq_false (eq_false hne)] at ht; omega
    have hCb : p ≤ tC ∧ tC ≤ B := by
      by_cases hne : SC.Nonempty
      · simp only [tC, dite_cond_eq_true (eq_true hne)]
        have := (mem_filter.1 (SC.min'_mem hne)).2; omega
      · simp only [tC, dite_cond_eq_false (eq_false hne)]; omega
    have hD : ∀ y : Fin k, B ≤ y.val → (y ∈ U ↔ tD ≤ y.val) := by
      intro y h1
      constructor
      · intro hy
        have hyS : y ∈ SD := mem_filter.2 ⟨hy, h1⟩
        have hne : SD.Nonempty := ⟨y, hyS⟩
        simp only [tD, dite_cond_eq_true (eq_true hne)]
        exact SD.min'_le y hyS
      · intro ht
        by_cases hne : SD.Nonempty
        · simp only [tD, dite_cond_eq_true (eq_true hne)] at ht
          have hm := SD.min'_mem hne
          have hm' := mem_filter.1 hm
          by_cases he : SD.min' hne = y
          · rw [← he]; exact hm'.1
          · have hlt : (SD.min' hne).val < y.val := by
              have : (SD.min' hne).val ≠ y.val := fun h => he (Fin.ext h)
              omega
            exact hup _ _ (Or.inr ⟨h1, Or.inr ⟨hm'.2, hlt⟩⟩) hm'.1
        · simp only [tD, dite_cond_eq_false (eq_false hne)] at ht; have := y.isLt; omega
    have hDb : B ≤ tD ∧ tD ≤ k := by
      by_cases hne : SD.Nonempty
      · simp only [tD, dite_cond_eq_true (eq_true hne)]
        have := (mem_filter.1 (SD.min'_mem hne)).2
        have := (SD.min' hne).isLt; omega
      · simp only [tD, dite_cond_eq_false (eq_false hne)]; omega
    have hσU : ∀ i, σ i ∈ U ↔ i ∉ X := fun i => by rw [htr i]; tauto
    have hαlt : B - tC < cu := by
      by_cases h0 : i0 ∈ X
      · have hcu' : cu = 1 := by rw [hcu, if_neg (not_not.2 h0)]
        have hnoC : tC = B := by
          by_contra hne
          have hlt : tC < B := by omega
          have hy := (hC ⟨tC, by omega⟩ hCb.1 hlt).2 (le_refl _)
          have := hup _ (σ i0) (Or.inl ⟨hCb.1, hlt, Or.inr rfl⟩) hy
          exact (hσU i0).1 this h0
        omega
      · have : cu = u := by rw [hcu, if_pos h0]
        omega
    have hβlt : tD - B < cv := by
      by_cases h1 : i1 ∈ X
      · have : cv = v := by rw [hcv, if_pos h1]
        omega
      · have hcv' : cv = 1 := by rw [hcv, if_neg h1]
        have hs1 : σ i1 ∈ U := (hσU i1).2 h1
        have : tD = B := by
          by_contra hne
          have hlt : B < tD := by omega
          have hy : (⟨B, by omega⟩ : Fin k) ∈ U :=
            hup (σ i1) _ (Or.inr ⟨le_refl _, Or.inl rfl⟩) hs1
          have := (hD ⟨B, by omega⟩ (le_refl _)).1 hy
          simp at this; omega
        omega
    refine ⟨(B - tC, tD - B), ?_, ?_⟩
    · simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
      exact ⟨hαlt, hβlt⟩
    · ext y
      simp only [g, mem_filter, mem_univ, true_and]
      by_cases hyp : y.val < p
      · obtain ⟨i, rfl⟩ := hsamp y hyp
        rw [hσU]
        constructor
        · rintro (⟨i', hi', h⟩ | h | h)
          · rw [hσinj h] at hi'; exact hi'
          · rw [hσv] at h; omega
          · rw [hσv] at h; omega
        · intro h; exact Or.inl ⟨i, h, rfl⟩
      · have hs : ¬ ∃ i, i ∉ X ∧ σ i = y := by
          rintro ⟨i, -, rfl⟩; rw [hσv] at hyp; exact hyp i.isLt
        simp only [hs, false_or]
        by_cases hyB : y.val < B
        · rw [hC y (by omega) hyB]; omega
        · rw [hD y (by omega)]; omega

theorem part2 (p : ℕ) (a : Fin p → ℕ) (ha : ∀ i, 0 < a i) (hp : 2 ≤ p) (u v : ℕ)
    (hu : 0 < u) (hv : 0 < v) :
    ∃ m : Finset (Fin p) → ℕ, HostP p a m none ∧ (∀ X, 0 < m X) ∧ m ∅ = u ∧ m univ = v ∧
      (∀ X, m X ≤ u * v) ∧ ∃ X, m X = u * v := by
  have hc := chain_count p u v hp hu hv
  let B := p + (u - 1)
  let k := B + (v - 1)
  let lt : Fin k → Fin k → Prop := fun x y =>
      (p ≤ x.val ∧ x.val < B ∧ ((p ≤ y.val ∧ y.val < B ∧ x.val < y.val) ∨ y.val = 0)) ∨
      (B ≤ y.val ∧ (x.val = 1 ∨ (B ≤ x.val ∧ x.val < y.val)))
  let σ : Fin p → Fin k := fun i => ⟨i.val, by omega⟩
  have hσ : Function.Injective σ := by
    intro i j h; have := congrArg Fin.val h; exact Fin.ext this
  let b : Fin k → ℕ := fun x => if h : x.val < p then a ⟨x.val, h⟩ else 1
  have hE := engine p k lt σ hσ b (fun x => by
      simp only [b]; split_ifs
      · exact ha _
      · omega) a (fun i => by simp [b, σ, i.isLt])
  have hcX : ∀ X, (fiber lt σ X).card =
      (if (⟨0, by omega⟩ : Fin p) ∉ X then u else 1) *
        (if (⟨1, by omega⟩ : Fin p) ∈ X then v else 1) := fun X => hc X
  refine ⟨fun X => (fiber lt σ X).card, host_none hE, ?_, ?_, ?_, ?_, ?_⟩
  · intro X; show 0 < (fiber lt σ X).card
    rw [hcX]; split_ifs <;> exact Nat.mul_pos (by omega) (by omega)
  · show (fiber lt σ ∅).card = u
    rw [hcX]; simp
  · show (fiber lt σ univ).card = v
    rw [hcX]; simp
  · intro X; show (fiber lt σ X).card ≤ u * v
    rw [hcX]; split_ifs <;> exact Nat.mul_le_mul (by omega) (by omega)
  · refine ⟨{(⟨1, by omega⟩ : Fin p)}, ?_⟩
    show (fiber lt σ _).card = u * v
    rw [hcX]; simp

end

end PEqualNP.Outside.L_lib_1739

theorem PEqualNP.Outside.L_lib_1739 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p : Nat) (a : Fin p → Nat), (∀ i, 0 < a i) →
let V := Fin p
let Mask := Finset V
let host := fun (m : Mask → Nat) (cap : Option Nat) =>
  ∃ (n : Nat) (G : Finset (Fin n × Fin n)) (s : V → Fin n)
    (w : Fin n → Nat) (shore : Finset (Fin n)),
    cap.elim True (fun t => n ≤ t) ∧ Function.Injective s ∧
    (∀ i, w (s i) = a i ∧ s i ∈ shore) ∧
    (∀ e ∈ G, e.1 < e.2 ∧ (e.1 ∈ shore ↔ e.2 ∉ shore)) ∧
    ∀ X : Mask,
      let cover := fun (C : Finset (Fin n)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
      (Finset.univ.filter (fun C : Finset (Fin n) =>
        cover C ∧ Finset.univ.filter (fun i => s i ∉ C) = X ∧
        ∀ T, cover T → C.sum w ≤ T.sum w)).card = m X
let ideal := fun (r : V → V → Prop) (X : Mask) =>
  ∀ i j : V, r i j → j ∈ X → i ∈ X
let hits := fun (r : V → V → Prop) (Q : Finset Mask) =>
  ∀ A B : Mask, (∀ i ∈ A, ∀ j ∈ B, r i j) → ∃ X ∈ Q, A ⊆ X ∧ Disjoint B X
(∀ r : V → V → Prop, (∀ i, ¬ r i i) →
(∀ i j t, r i j → r j t → r i t) →
∀ (Q : Finset Mask) (m : Mask → Nat), (∀ X ∈ Q, ideal r X) → hits r Q →
host m none → (∀ X, 0 < m X ↔ ideal r X) →
let extra := Q.sum (fun X => m X - 1)
let bound := Q.prod m
host m (some (2*(p+extra))) ∧
∃ (n : Nat) (lo hi : Fin n → Mask), n ≤ bound ∧
  (∀ j, lo j ⊆ hi j) ∧
  (∀ X, m X = if ideal r X then
    (Finset.univ.filter (fun j => lo j ⊆ X ∧ X ⊆ hi j)).card else 0)) ∧
(2 ≤ p → ∀ u v : Nat, 0 < u → 0 < v →
  ∃ m : Mask → Nat, host m none ∧ (∀ X, 0 < m X) ∧
    m ∅ = u ∧ m Finset.univ = v ∧
    (∀ X, m X ≤ u*v) ∧ ∃ X, m X = u*v) := by
  intro p a ha V Mask host ideal hits
  refine ⟨?_, ?_⟩
  · intro r hirr htr Q m hQ hhits hhost hpos extra bound
    have hh : PEqualNP.Outside.L_lib_1739.HostP p a m none := hhost
    obtain ⟨k, lt, σ, hlirr, hltr, hσ, hm⟩ :=
      PEqualNP.Outside.L_lib_1739.rep p a m r hirr htr hh hpos
    have hpos2 : ∀ X, 0 < (PEqualNP.Outside.L_lib_1739.fiber lt σ X).card ↔
        ∀ i j, r i j → j ∈ X → i ∈ X := fun X => by rw [← hm X]; exact hpos X
    have hlr := PEqualNP.Outside.L_lib_1739.lt_r lt σ r htr hlirr
      (fun X h => (hpos2 X).1 h) (fun X h => (hpos2 X).2 h)
    refine ⟨?_, ?_⟩
    · have hk := PEqualNP.Outside.L_lib_1739.kbound lt σ r hlirr hltr hσ hlr Q hQ hhits
      let b : Fin k → ℕ := fun x => if h : ∃ i, σ i = x then a h.choose else 1
      have hb : ∀ x, 0 < b x := by
        intro x; simp only [b]; split_ifs
        · exact ha _
        · exact Nat.one_pos
      have hab : ∀ i, b (σ i) = a i := by
        intro i
        have h : ∃ i', σ i' = σ i := ⟨i, rfl⟩
        simp only [b, dif_pos h]
        rw [hσ h.choose_spec]
      have hE := PEqualNP.Outside.L_lib_1739.engine p k lt σ hσ b hb a hab
      have hmf : (fun X => (PEqualNP.Outside.L_lib_1739.fiber lt σ X).card) = m :=
        funext (fun X => (hm X).symm)
      rw [hmf] at hE
      have hext : Q.sum (fun X => m X - 1) =
          Q.sum (fun X => (PEqualNP.Outside.L_lib_1739.fiber lt σ X).card - 1) :=
        Finset.sum_congr rfl (fun X _ => by rw [hm X])
      have hk' : k ≤ p + Q.sum (fun X => (PEqualNP.Outside.L_lib_1739.fiber lt σ X).card - 1) := hk
      have hle : k + k ≤ 2 * (p + Q.sum (fun X => m X - 1)) := by rw [hext]; omega
      have : PEqualNP.Outside.L_lib_1739.HostP p a m (some (2 * (p + extra))) :=
        PEqualNP.Outside.L_lib_1739.host_mono hE hle
      exact this
    · obtain ⟨n, lo, hi, hn, hlh, hcnt⟩ :=
        PEqualNP.Outside.L_lib_1739.intervals lt σ r hltr hσ hlr Q hQ hhits
      refine ⟨n, lo, hi, ?_, hlh, ?_⟩
      · have : bound = Q.prod (fun X => (PEqualNP.Outside.L_lib_1739.fiber lt σ X).card) :=
          Finset.prod_congr rfl (fun X _ => hm X)
        rw [this]; exact hn
      · intro X
        split_ifs with hX
        · rw [hm X, hcnt X hX]
          congr 1
          ext j; simp
        · by_contra h0
          exact hX ((hpos X).1 (Nat.pos_of_ne_zero h0))
  · intro hp u v hu hv
    exact PEqualNP.Outside.L_lib_1739.part2 p a ha hp u v hu hv
