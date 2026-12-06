import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_2982_aux

abbrev KK (m : ℕ) := {ij : Fin m × Fin m // ij.1 < ij.2}

def ends {m : ℕ} (p : KK m) : Finset (Fin m) := {p.val.1, p.val.2}

def fits {m : ℕ} (ban : Fin m → Fin 3) (p : KK m) : Prop :=
  ∃ col : Fin m → Fin 3, (∀ z, col z ≠ ban z) ∧ ∀ e : KK m,
    (col e.val.1 = col e.val.2 ↔ Disjoint (ends e) (ends p))

theorem disj_iff {m : ℕ} (e p : KK m) : Disjoint (ends e) (ends p) ↔
    (e.val.1 ≠ p.val.1 ∧ e.val.1 ≠ p.val.2 ∧ e.val.2 ≠ p.val.1 ∧ e.val.2 ≠ p.val.2) := by
  simp [ends, Finset.disjoint_left]
  tauto

theorem fits_of {m : ℕ} (ban : Fin m → Fin 3) (p : KK m) (α β γ : Fin 3)
    (hab : α ≠ β) (hag : α ≠ γ) (hbg : β ≠ γ) (h1 : ban p.val.1 ≠ α) (h2 : ban p.val.2 ≠ β)
    (h3 : ∀ z, z ≠ p.val.1 → z ≠ p.val.2 → ban z ≠ γ) : fits ban p := by
  have hp : p.val.1 ≠ p.val.2 := ne_of_lt p.2
  refine ⟨fun z => if z = p.val.1 then α else if z = p.val.2 then β else γ, ?_, ?_⟩
  · intro z
    by_cases e1 : z = p.val.1
    · subst e1; simpa using h1.symm
    · by_cases e2 : z = p.val.2
      · subst e2; simp [hp.symm]; exact h2.symm
      · simp [e1, e2]; exact (h3 z e1 e2).symm
  · intro e
    have he : e.val.1 ≠ e.val.2 := ne_of_lt e.2
    rw [disj_iff]
    by_cases a1 : e.val.1 = p.val.1 <;> by_cases a2 : e.val.1 = p.val.2 <;>
      by_cases b1 : e.val.2 = p.val.1 <;> by_cases b2 : e.val.2 = p.val.2 <;>
      simp_all [eq_comm]

theorem three_or {m : ℕ} (hm : 3 ≤ m) (a b : Fin m) : ∃ z : Fin m, z ≠ a ∧ z ≠ b := by
  by_contra h
  push Not at h
  have : (Finset.univ : Finset (Fin m)) ⊆ {a, b} := by
    intro z _; by_cases hz : z = a
    · simp [hz]
    · simp [h z hz]
  have := Finset.card_le_card this
  simp at this
  have := Finset.card_le_two (a := a) (b := b)
  omega

theorem mk_edge {m : ℕ} (x y : Fin m) (h : x ≠ y) : ∃ e : KK m,
    (e.val.1 = x ∧ e.val.2 = y) ∨ (e.val.1 = y ∧ e.val.2 = x) := by
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨⟨(x, y), h⟩, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨⟨(y, x), h⟩, Or.inr ⟨rfl, rfl⟩⟩

theorem fits_data {m : ℕ} (hm : 3 ≤ m) (ban : Fin m → Fin 3) (p : KK m) (hf : fits ban p) :
    ∃ α β γ : Fin 3, α ≠ β ∧ α ≠ γ ∧ β ≠ γ ∧ ban p.val.1 ≠ α ∧ ban p.val.2 ≠ β ∧
      ∀ z, z ≠ p.val.1 → z ≠ p.val.2 → ban z ≠ γ := by
  obtain ⟨col, hcol, hedge⟩ := hf
  have hp : p.val.1 ≠ p.val.2 := ne_of_lt p.2
  obtain ⟨z0, hz1, hz2⟩ := three_or hm p.val.1 p.val.2
  have same : ∀ z, z ≠ p.val.1 → z ≠ p.val.2 → col z = col z0 := by
    intro z h1 h2
    by_cases hz : z = z0
    · rw [hz]
    obtain ⟨e, he⟩ := mk_edge z z0 hz
    have := (hedge e).2 ((disj_iff e p).2 (by rcases he with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> tauto))
    rcases he with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] at this
    · exact this
    · exact this.symm
  have diff : ∀ x, (x = p.val.1 ∨ x = p.val.2) → ∀ y, y ≠ x → col x ≠ col y := by
    intro x hx y hxy
    obtain ⟨e, he⟩ := mk_edge x y hxy.symm
    have hnd : ¬ Disjoint (ends e) (ends p) := by
      rw [disj_iff]; rcases he with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> tauto
    intro hc
    apply hnd
    apply (hedge e).1
    rcases he with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
    · exact hc
    · exact hc.symm
  refine ⟨col p.val.1, col p.val.2, col z0, diff _ (Or.inl rfl) _ hp.symm,
    diff _ (Or.inl rfl) _ hz1, diff _ (Or.inr rfl) _ hz2,
    fun h => hcol _ h.symm, fun h => hcol _ h.symm, ?_⟩
  intro z h1 h2 h
  exact hcol z ((same z h1 h2).trans h.symm)


theorem f3 (a b c d : Fin 3) : a ≠ b → a ≠ c → b ≠ c → d ≠ a → d ≠ b → d = c := by
  intro h1 h2 h3 h4 h5; omega

theorem others (g : Fin 3) : ∃ a b : Fin 3, a ≠ b ∧ a ≠ g ∧ b ≠ g ∧ ∀ c, c = g ∨ c = a ∨ c = b := by
  revert g; decide

def B {m : ℕ} (ban : Fin m → Fin 3) (c : Fin 3) : Finset (Fin m) :=
  Finset.univ.filter (fun z => ban z = c)

theorem mem_B {m : ℕ} (ban : Fin m → Fin 3) (c : Fin 3) (z : Fin m) : z ∈ B ban c ↔ ban z = c := by
  simp [B]

theorem card_B_le {m : ℕ} (ban : Fin m → Fin 3) (c : Fin 3) (x y : Fin m)
    (h : ∀ z, ban z = c → z = x ∨ z = y) : (B ban c).card ≤ 2 := by
  have : B ban c ⊆ {x, y} := by
    intro z hz; rw [mem_B] at hz; rcases h z hz with h | h <;> simp [h]
  exact (Finset.card_le_card this).trans Finset.card_le_two

theorem total {m : ℕ} (ban : Fin m → Fin 3) (g a b : Fin 3) (h : ∀ c, c = g ∨ c = a ∨ c = b) :
    m ≤ (B ban g).card + (B ban a).card + (B ban b).card := by
  have hs : (Finset.univ : Finset (Fin m)) ⊆ B ban g ∪ B ban a ∪ B ban b := by
    intro z _
    simp only [Finset.mem_union, mem_B]
    rcases h (ban z) with h | h | h <;> simp [h]
  have := Finset.card_le_card hs
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact this.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))

theorem fits_sub {m : ℕ} (hm : 3 ≤ m) (ban : Fin m → Fin 3) (p : KK m) (hf : fits ban p) :
    ∃ γ, ∀ z, ban z = γ → z = p.val.1 ∨ z = p.val.2 := by
  obtain ⟨α, β, γ, _, _, _, _, _, h⟩ := fits_data hm ban p hf
  refine ⟨γ, fun z hz => ?_⟩
  by_contra hc; push Not at hc; exact h z hc.1 hc.2 hz

theorem fits_same {m : ℕ} (hm : 3 ≤ m) (ban : Fin m → Fin 3) (p : KK m) (hf : fits ban p)
    (he : ban p.val.1 = ban p.val.2) : ∀ z, ban z = ban p.val.1 → z = p.val.1 ∨ z = p.val.2 := by
  obtain ⟨α, β, γ, hab, hag, hbg, h1, h2, h⟩ := fits_data hm ban p hf
  have hc : ban p.val.1 = γ := f3 α β γ _ hab hag hbg h1 (he ▸ h2)
  intro z hz
  by_contra hc'; push Not at hc'; exact h z hc'.1 hc'.2 (hz.trans hc)

theorem classify {m : ℕ} (hm : 6 ≤ m) (ban : Fin m → Fin 3) :
    (∃ D : Finset (Fin m), D.card ≤ 2 ∧ ∀ p, fits ban p → ∃ z ∈ D, z = p.val.1 ∨ z = p.val.2) ∨
    (∃ β : Fin m → Bool, ∀ p, fits ban p → β p.val.1 ≠ β p.val.2) := by
  classical
  have hm3 : 3 ≤ m := by omega
  by_cases hE : ∃ g, ∀ z, ban z ≠ g
  · obtain ⟨g, hg⟩ := hE
    have hBg : (B ban g).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz; rw [mem_B] at hz; exact hg z hz
    obtain ⟨a, b, hab, hag, hbg, hcov⟩ := others g
    have hcov' : ∀ c, c = g ∨ c = b ∨ c = a := by
      intro c; rcases hcov c with h | h | h <;> simp [h]
    have side : ∀ a b : Fin 3, a ≠ b → a ≠ g → b ≠ g → (∀ c, c = g ∨ c = a ∨ c = b) →
        (B ban a).card ≤ 2 →
        ∃ D : Finset (Fin m), D.card ≤ 2 ∧ ∀ p, fits ban p → ∃ z ∈ D, z = p.val.1 ∨ z = p.val.2 := by
      intro a b hab hag hbg hcov ha
      refine ⟨B ban a, ha, fun p hf => ?_⟩
      by_cases h1 : ban p.val.1 = a
      · exact ⟨p.val.1, (mem_B _ _ _).2 h1, Or.inl rfl⟩
      by_cases h2 : ban p.val.2 = a
      · exact ⟨p.val.2, (mem_B _ _ _).2 h2, Or.inr rfl⟩
      exfalso
      have e1 : ban p.val.1 = b := by
        rcases hcov (ban p.val.1) with h | h | h
        · exact absurd h (hg _)
        · exact absurd h h1
        · exact h
      have e2 : ban p.val.2 = b := by
        rcases hcov (ban p.val.2) with h | h | h
        · exact absurd h (hg _)
        · exact absurd h h2
        · exact h
      have hb := card_B_le ban b p.val.1 p.val.2
        (fun z hz => fits_same hm3 ban p hf (e1.trans e2.symm) z (hz.trans e1.symm))
      have := total ban g a b hcov
      omega
    by_cases ha : (B ban a).card ≤ 2
    · exact Or.inl (side a b hab hag hbg hcov ha)
    by_cases hb : (B ban b).card ≤ 2
    · exact Or.inl (side b a (Ne.symm hab) hbg hag hcov' hb)
    right
    refine ⟨fun z => decide (ban z = a), fun p hf => ?_⟩
    have hne : ban p.val.1 ≠ ban p.val.2 := by
      intro he
      have hc := card_B_le ban (ban p.val.1) p.val.1 p.val.2 (fits_same hm3 ban p hf he)
      rcases hcov (ban p.val.1) with h | h | h
      · exact hg _ h
      · rw [h] at hc; exact ha hc
      · rw [h] at hc; exact hb hc
    rcases hcov (ban p.val.1) with h | h | h
    · exact absurd h (hg _)
    · have : ban p.val.2 ≠ a := fun h' => hne (h.trans h'.symm)
      simp [h, this]
    · have : ban p.val.2 = a := by
        rcases hcov (ban p.val.2) with h' | h' | h'
        · exact absurd h' (hg _)
        · exact h'
        · exact absurd (h.trans h'.symm) hne
      simp [h, this, Ne.symm hab]
  · push Not at hE
    choose r hr using hE
    let S := Finset.univ.filter (fun c : Fin 3 => (B ban c).card ≤ 2)
    by_cases hD : (S.image r).card ≤ 2
    · refine Or.inl ⟨S.image r, hD, fun p hf => ?_⟩
      obtain ⟨γ, hγ⟩ := fits_sub hm3 ban p hf
      have hS : γ ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact card_B_le ban γ _ _ hγ
      exact ⟨r γ, Finset.mem_image_of_mem r hS, hγ _ (hr γ)⟩
    · right
      have hS3 : S = Finset.univ := by
        apply Finset.eq_univ_of_card
        have := Finset.card_image_le (s := S) (f := r)
        have := Finset.card_le_univ S
        rw [Fintype.card_fin] at this ⊢
        omega
      have small : ∀ c, (B ban c).card ≤ 2 := by
        intro c
        have : c ∈ S := hS3 ▸ Finset.mem_univ c
        simpa [S] using this
      refine ⟨fun z => decide (z = r (ban z)), fun p hf => ?_⟩
      obtain ⟨γ, hγ⟩ := fits_sub hm3 ban p hf
      obtain ⟨a, b, hab, hag, hbg, hcov⟩ := others γ
      have htot := total ban γ a b hcov
      have hsa := small a
      have hsb := small b
      have e1 : ban p.val.1 = γ := by
        by_contra hc
        have : (B ban γ).card ≤ 1 := by
          have hsub : B ban γ ⊆ {p.val.2} := by
            intro z hz; rw [mem_B] at hz
            rcases hγ z hz with h | h
            · subst h; exact absurd hz hc
            · simp [h]
          exact (Finset.card_le_card hsub).trans (by simp)
        omega
      have e2 : ban p.val.2 = γ := by
        by_contra hc
        have : (B ban γ).card ≤ 1 := by
          have hsub : B ban γ ⊆ {p.val.1} := by
            intro z hz; rw [mem_B] at hz
            rcases hγ z hz with h | h
            · simp [h]
            · subst h; exact absurd hz hc
          exact (Finset.card_le_card hsub).trans (by simp)
        omega
      have hp : p.val.1 ≠ p.val.2 := ne_of_lt p.2
      simp only [e1, e2]
      rcases hγ (r γ) (hr γ) with h | h
      · rw [← h]; simp [Ne.symm (h ▸ hp)]
      · rw [← h]; simp [h ▸ hp]


theorem pick (g c : Fin 3) : ∃ a b : Fin 3, a ≠ b ∧ a ≠ g ∧ b ≠ g ∧ b ≠ c := by
  revert g c; decide

theorem star_fits {m : ℕ} (ban : Fin m → Fin 3) (p : KK m) (x : Fin m)
    (hx : x = p.val.1 ∨ x = p.val.2) (hs : ∀ y, ban y = ban x → y = x) : fits ban p := by
  have h3 : ∀ z, z ≠ p.val.1 → z ≠ p.val.2 → ban z ≠ ban x := by
    intro z h1 h2 h
    rcases hx with hx | hx <;> rw [hx] at hs h <;> have := hs z h
    · exact h1 this
    · exact h2 this
  rcases hx with hx | hx
  · obtain ⟨a, b, hab, hag, hbg, hbc⟩ := pick (ban x) (ban p.val.2)
    exact fits_of ban p a b (ban x) hab hag hbg (by rw [← hx]; exact Ne.symm hag) (Ne.symm hbc) h3
  · obtain ⟨a, b, hab, hag, hbg, hbc⟩ := pick (ban x) (ban p.val.1)
    exact fits_of ban p b a (ban x) (Ne.symm hab) hbg hag (Ne.symm hbc) (by rw [← hx]; exact Ne.symm hag) h3

theorem cut_fits {m : ℕ} (β : Fin m → Bool) (p : KK m) (h : β p.val.1 ≠ β p.val.2) :
    fits (fun z => if β z then (0 : Fin 3) else 1) p := by
  apply fits_of _ p (if β p.val.2 then (0 : Fin 3) else 1) (if β p.val.1 then (0 : Fin 3) else 1) 2
  · cases h1 : β p.val.1 <;> cases h2 : β p.val.2 <;> simp_all
  · split_ifs <;> decide
  · split_ifs <;> decide
  · cases h1 : β p.val.1 <;> cases h2 : β p.val.2 <;> simp_all
  · cases h1 : β p.val.1 <;> cases h2 : β p.val.2 <;> simp_all
  · intro z _ _; split_ifs <;> decide

theorem main (m q t : ℕ) (hm : 6 ≤ m) (ht : 1 ≤ t) (H F : Finset (KK m)) :
    (∃ (ask : Fin q → Finset (Fin q) → Finset (KK m)) (menu : Finset (Fin q) → Fin t → Fin m → Fin 3),
      (∀ i A, ask i A ⊆ H ∧ (ask i A).card ≤ 1) ∧
      ∀ p ∈ F, ∀ A : Finset (Fin q),
        (∀ i, i ∈ A ↔ ∃ e ∈ ask i (A.filter (fun j => j < i)), ¬ Disjoint (ends e) (ends p)) →
        ∃ j : Fin t, fits (menu A j) p) ↔
    ∃ Q ⊆ H, Q.card ≤ q ∧ ∃ s ≤ t, ∃ D : Finset (Fin m), D.card ≤ 2*s ∧
      ∃ code : Fin m → Fin (2^(t-s)), ∀ p ∈ F,
        Disjoint (ends p) (D ∪ Q.biUnion ends) → code p.val.1 ≠ code p.val.2 := by
  classical
  constructor
  · rintro ⟨ask, menu, hask, hcov⟩
    let Q := Finset.univ.biUnion (fun i => ask i ∅)
    have hQH : Q ⊆ H := by
      intro e he
      simp only [Q, Finset.mem_biUnion, Finset.mem_univ, true_and] at he
      obtain ⟨i, hi⟩ := he
      exact (hask i ∅).1 hi
    have hQc : Q.card ≤ q := by
      calc Q.card ≤ ∑ i, (ask i ∅).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin q, 1 := Finset.sum_le_sum (fun i _ => (hask i ∅).2)
        _ = q := by simp
    let PD : Fin t → Prop := fun j => ∃ D : Finset (Fin m), D.card ≤ 2 ∧
      ∀ p, fits (menu ∅ j) p → ∃ z ∈ D, z = p.val.1 ∨ z = p.val.2
    let PB : Fin t → Prop := fun j => ∃ β : Fin m → Bool,
      ∀ p, fits (menu ∅ j) p → β p.val.1 ≠ β p.val.2
    let Dsel : Fin t → Finset (Fin m) := fun j => if h : PD j then Classical.choose h else ∅
    let βsel : Fin t → Fin m → Bool := fun j => if h : PB j then Classical.choose h else fun _ => false
    have hDc : ∀ j, (Dsel j).card ≤ 2 := by
      intro j; simp only [Dsel]; split_ifs with h
      · exact (Classical.choose_spec h).1
      · simp
    have hDcov : ∀ j, PD j → ∀ p, fits (menu ∅ j) p → ∃ z ∈ Dsel j, z = p.val.1 ∨ z = p.val.2 := by
      intro j h; simp only [Dsel, dif_pos h]; exact (Classical.choose_spec h).2
    have hBcov : ∀ j, ¬ PD j → ∀ p, fits (menu ∅ j) p → βsel j p.val.1 ≠ βsel j p.val.2 := by
      intro j h
      have h' : PB j := (classify hm (menu ∅ j)).resolve_left h
      simp only [βsel, dif_pos h']; exact Classical.choose_spec h'
    let S := Finset.univ.filter PD
    let D := S.biUnion Dsel
    have hDcard : D.card ≤ 2 * S.card := by
      calc D.card ≤ ∑ j ∈ S, (Dsel j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ S, 2 := Finset.sum_le_sum (fun j _ => hDc j)
        _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hSt : S.card ≤ t := by
      have := Finset.card_le_univ S; simpa using this
    have hcard : Fintype.card (↥(Sᶜ) → Bool) = 2 ^ (t - S.card) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
    let eq := Fintype.equivFinOfCardEq hcard
    refine ⟨Q, hQH, hQc, S.card, hSt, D, hDcard, fun z => eq (fun j => βsel j.val z), ?_⟩
    intro p hp hdisj
    have hA : ∀ i, i ∈ (∅ : Finset (Fin q)) ↔
        ∃ e ∈ ask i ((∅ : Finset (Fin q)).filter (fun j => j < i)), ¬ Disjoint (ends e) (ends p) := by
      intro i
      simp only [Finset.notMem_empty, false_iff, Finset.filter_empty, not_exists, not_and, not_not]
      intro e he
      have heQ : ends e ⊆ Q.biUnion ends := by
        intro z hz
        simp only [Finset.mem_biUnion]
        exact ⟨e, by simp only [Q, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨i, he⟩, hz⟩
      exact (Disjoint.mono_right (heQ.trans Finset.subset_union_right) hdisj).symm
    obtain ⟨j, hj⟩ := hcov p hp ∅ hA
    by_cases hPD : PD j
    · exfalso
      obtain ⟨z, hz, hzp⟩ := hDcov j hPD p hj
      have hzD : z ∈ D ∪ Q.biUnion ends :=
        Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨j, by simp [S, hPD], hz⟩)
      have hzp' : z ∈ ends p := by rcases hzp with h | h <;> simp [ends, h]
      exact Finset.disjoint_left.1 hdisj hzp' hzD
    · intro hc
      have := congrFun (eq.injective hc) ⟨j, by simp [S, hPD]⟩
      exact hBcov j hPD p hj this
  · rintro ⟨Q, hQH, hQc, s, hst, D, hD, code, hcode⟩
    let eQ := Q.equivFin
    let askf : Fin q → Finset (KK m) := fun i =>
      if h : i.val < Q.card then {(eQ.symm ⟨i.val, h⟩).val} else ∅
    have haskH : ∀ i, askf i ⊆ H ∧ (askf i).card ≤ 1 := by
      intro i; simp only [askf]; split_ifs with h
      · exact ⟨Finset.singleton_subset_iff.2 (hQH (eQ.symm ⟨i.val, h⟩).2), by simp⟩
      · simp
    have hQask : ∀ e ∈ Q, ∃ i, e ∈ askf i := by
      intro e he
      refine ⟨⟨(eQ ⟨e, he⟩).val, lt_of_lt_of_le (eQ ⟨e, he⟩).2 hQc⟩, ?_⟩
      simp only [askf, dif_pos (eQ ⟨e, he⟩).2]
      simp
    let eD := D.equivFin
    let idx : Fin m → ℕ := fun z => if h : z ∈ D then (eD ⟨z, h⟩).val else 0
    have idx_lt : ∀ z ∈ D, idx z < D.card := by
      intro z hz; simp only [idx, dif_pos hz]; exact (eD ⟨z, hz⟩).2
    have idx_inj : ∀ y ∈ D, ∀ z ∈ D, idx y = idx z → y = z := by
      intro y hy z hz h
      simp only [idx, dif_pos hy, dif_pos hz] at h
      have := eD.injective (Fin.ext h)
      exact congrArg Subtype.val this
    let starban : ℕ → Fin m → Fin 3 := fun j z =>
      if z ∈ D ∧ idx z / 2 = j then (if idx z % 2 = 0 then 0 else 1) else 2
    let cutban : ℕ → Fin m → Fin 3 := fun k z => if (code z).val.testBit k then 0 else 1
    let base : Fin t → Fin m → Fin 3 := fun j => if j.val < s then starban j.val else cutban (j.val - s)
    let edgeban : KK m → Fin m → Fin 3 := fun e z =>
      if z = e.val.1 then 0 else if z = e.val.2 then 1 else 2
    refine ⟨fun i _ => askf i, fun A j =>
      if h : ∃ e : KK m, ∃ i ∈ A, e ∈ askf i then edgeban (Classical.choose h) else base j,
      fun i _ => haskH i, ?_⟩
    intro p hp A hA
    by_cases h : ∃ e : KK m, ∃ i ∈ A, e ∈ askf i
    · refine ⟨⟨0, by omega⟩, ?_⟩
      simp only [dif_pos h]
      set e := Classical.choose h with he_def
      obtain ⟨i, hiA, hei⟩ := Classical.choose_spec h
      obtain ⟨e', he', htouch⟩ := (hA i).1 hiA
      have hee : e' = e := Finset.card_le_one.1 (haskH i).2 _ he' _ hei
      rw [hee, disj_iff] at htouch
      have hne : e.val.1 ≠ e.val.2 := ne_of_lt e.2
      by_cases h1 : e.val.1 = p.val.1 ∨ e.val.1 = p.val.2
      · apply star_fits _ p e.val.1 h1
        intro y hy; simp only [edgeban, if_pos rfl] at hy
        split_ifs at hy with a b
        · exact a
        · exact absurd hy (by decide)
        · exact absurd hy (by decide)
      · have h2 : e.val.2 = p.val.1 ∨ e.val.2 = p.val.2 := by tauto
        apply star_fits _ p e.val.2 h2
        intro y hy; simp only [edgeban, if_neg (Ne.symm hne)] at hy
        split_ifs at hy with a b
        · exact absurd hy (by decide)
        · exact b
        · exact absurd hy (by decide)
    · have hQd : Disjoint (ends p) (Q.biUnion ends) := by
        rw [Finset.disjoint_biUnion_right]
        intro e he
        obtain ⟨i, hi⟩ := hQask e he
        by_contra hc
        have hiA : i ∈ A := (hA i).2 ⟨e, hi, fun hd => hc hd.symm⟩
        exact h ⟨e, i, hiA, hi⟩
      by_cases hpD : ∃ z ∈ D, z = p.val.1 ∨ z = p.val.2
      · obtain ⟨z, hzD, hzp⟩ := hpD
        have hlt := idx_lt z hzD
        have hjs : idx z / 2 < s := by omega
        refine ⟨⟨idx z / 2, by omega⟩, ?_⟩
        simp only [dif_neg h, base, if_pos hjs]
        apply star_fits _ p z hzp
        intro y hy
        simp only [starban, hzD, true_and, if_true] at hy
        by_cases hy1 : y ∈ D ∧ idx y / 2 = idx z / 2
        · rw [if_pos hy1] at hy
          apply idx_inj y hy1.1 z hzD
          have h2 := hy1.2
          split_ifs at hy with u v v <;> first | omega | exact absurd hy (by decide)
        · rw [if_neg hy1] at hy
          split_ifs at hy <;> exact absurd hy (by decide)
      · have hdisj : Disjoint (ends p) (D ∪ Q.biUnion ends) := by
          rw [Finset.disjoint_union_right]
          refine ⟨?_, hQd⟩
          rw [Finset.disjoint_left]
          intro z hz hzD
          apply hpD
          refine ⟨z, hzD, ?_⟩
          simpa [ends] using hz
        have hc := hcode p hp hdisj
        have hv : (code p.val.1).val ≠ (code p.val.2).val := fun h' => hc (Fin.ext h')
        obtain ⟨k, hk⟩ : ∃ k, (code p.val.1).val.testBit k ≠ (code p.val.2).val.testBit k := by
          by_contra hn; push Not at hn; exact hv (Nat.eq_of_testBit_eq hn)
        have hks : k < t - s := by
          by_contra hks
          push Not at hks
          have hp2 : 2 ^ (t - s) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hks
          have a1 := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (code p.val.1).2 hp2)
          have a2 := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (code p.val.2).2 hp2)
          exact hk (a1.trans a2.symm)
        refine ⟨⟨s + k, by omega⟩, ?_⟩
        have hns : ¬ (s + k < s) := by omega
        simp only [dif_neg h, base, if_neg hns, show s + k - s = k by omega]
        exact cut_fits (fun z => (code z).val.testBit k) p hk

end PEqualNP.Outside.L_lib_2982_aux

theorem PEqualNP.Outside.L_lib_2982 : (
  ∀ m q t : ℕ, 6 ≤ m → 1 ≤ t →
    let V := Fin m
    let K := {ij : V × V // ij.1 < ij.2}
    let ends := fun p : K => ({p.val.1, p.val.2} : Finset V)
    let fits := fun (ban : V → Fin 3) (p : K) =>
      ∃ col : V → Fin 3, (∀ z, col z ≠ ban z) ∧ ∀ e : K,
        (col e.val.1 = col e.val.2 ↔ Disjoint (ends e) (ends p))
    ∀ H F : Finset K,
      let policy := ∃ (ask : Fin q → Finset (Fin q) → Finset K)
          (menu : Finset (Fin q) → Fin t → V → Fin 3),
        (∀ i A, ask i A ⊆ H ∧ (ask i A).card ≤ 1) ∧
        ∀ p ∈ F, ∀ A : Finset (Fin q),
          (∀ i, i ∈ A ↔ ∃ e ∈ ask i (A.filter (fun j => j < i)),
            ¬ Disjoint (ends e) (ends p)) →
          ∃ j : Fin t, fits (menu A j) p
      policy ↔ ∃ Q ⊆ H, Q.card ≤ q ∧ ∃ s ≤ t, ∃ D : Finset V, D.card ≤ 2*s ∧
        ∃ code : V → Fin (2^(t-s)), ∀ p ∈ F,
          Disjoint (ends p) (D ∪ Q.biUnion ends) → code p.val.1 ≠ code p.val.2
  ) := by
  intro m q t hm ht V K ends fits H F policy
  exact PEqualNP.Outside.L_lib_2982_aux.main m q t hm ht H F
