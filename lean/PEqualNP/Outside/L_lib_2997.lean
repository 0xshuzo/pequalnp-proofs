import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2997

abbrev KK (m : ℕ) := {ij : Fin m × Fin m // ij.1 < ij.2}

def en {m : ℕ} (p : KK m) : Finset (Fin m) := {p.val.1, p.val.2}

def PP {m : ℕ} (ban : Fin m → Fin 3) (a b : Fin m) : Prop :=
  ∃ x, (∀ z, z ≠ a → z ≠ b → ban z ≠ x) ∧ (ban a = ban b → ban a = x)

def mk {m : ℕ} (a b : Fin m) (h : a ≠ b) : KK m :=
  if hab : a < b then ⟨(a, b), hab⟩ else ⟨(b, a), lt_of_le_of_ne (not_lt.1 hab) (Ne.symm h)⟩

theorem en_mk {m : ℕ} (a b : Fin m) (h : a ≠ b) : en (mk a b h) = {a, b} := by
  unfold mk en; split <;> simp [Finset.pair_comm]

theorem mem_en {m : ℕ} (p : KK m) (z : Fin m) : z ∈ en p ↔ z = p.val.1 ∨ z = p.val.2 := by
  simp [en]

theorem en_card {m : ℕ} (p : KK m) : (en p).card = 2 := by
  unfold en; rw [Finset.card_pair (ne_of_lt p.2)]

theorem col_iff {m : ℕ} {f : Fin m → Fin 3} {Q : Finset (Fin m) → Prop}
    (h : ∀ e : KK m, (f e.val.1 = f e.val.2 ↔ Q (en e))) (a b : Fin m) (hab : a ≠ b) :
    (f a = f b ↔ Q {a, b}) := by
  have := h (mk a b hab)
  rw [en_mk] at this
  unfold mk at this
  split at this
  · simpa using this
  · simpa [eq_comm] using this

theorem PP_symm {m : ℕ} {ban : Fin m → Fin 3} {a b : Fin m} (h : PP ban a b) : PP ban b a := by
  obtain ⟨x, h1, h2⟩ := h
  exact ⟨x, fun z hb ha => h1 z ha hb, fun e => e.trans (h2 e.symm)⟩

def Fits {m : ℕ} (ban : Fin m → Fin 3) (p : KK m) : Prop :=
  ∃ col : Fin m → Fin 3, (∀ z, col z ≠ ban z) ∧ ∀ e : KK m,
    (col e.val.1 = col e.val.2 ↔ Disjoint (en e) (en p))

theorem fin3_aux : ∀ k ca cb x : Fin 3, ca ≠ cb → ca ≠ x → cb ≠ x → k ≠ ca → k ≠ cb → k = x := by
  decide

theorem fits_PP {m : ℕ} (hm : 3 ≤ m) {ban : Fin m → Fin 3} {p : KK m} (h : Fits ban p) :
    PP ban p.val.1 p.val.2 := by
  obtain ⟨col, h1, h2⟩ := h
  have hp : p.val.1 ≠ p.val.2 := ne_of_lt p.2
  have hc := col_iff (Q := fun s => Disjoint s (en p)) h2
  have hex : ∃ z0 : Fin m, z0 ≠ p.val.1 ∧ z0 ≠ p.val.2 := by
    by_contra hne
    push Not at hne
    have : (Finset.univ : Finset (Fin m)) ⊆ {p.val.1, p.val.2} := by
      intro z _
      by_cases hz : z = p.val.1
      · simp [hz]
      · simp [hne z hz]
    have := Finset.card_le_card this
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair hp] at this
    omega
  obtain ⟨z0, hz0a, hz0b⟩ := hex
  have hdis : ∀ z w : Fin m, z ≠ p.val.1 → z ≠ p.val.2 → w ≠ p.val.1 → w ≠ p.val.2 →
      Disjoint ({z, w} : Finset (Fin m)) (en p) := by
    intro z w h1 h2 h3 h4
    rw [Finset.disjoint_left]
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [mem_en]
    rcases hy with rfl | rfl <;> tauto
  have hnd : ∀ z w : Fin m, (z = p.val.1 ∨ z = p.val.2) → ¬ Disjoint ({z, w} : Finset (Fin m)) (en p) := by
    intro z w hz hd
    rw [Finset.disjoint_left] at hd
    exact hd (by simp) ((mem_en p z).2 hz)
  refine ⟨col z0, ?_, ?_⟩
  · intro z hza hzb
    have : col z = col z0 := by
      by_cases hzz : z = z0
      · rw [hzz]
      · exact (hc z z0 hzz).2 (hdis z z0 hza hzb hz0a hz0b)
    rw [← this]; exact (h1 z).symm
  · intro hab
    have ha : col p.val.1 ≠ col z0 := fun e => hnd _ _ (Or.inl rfl) ((hc _ _ (Ne.symm hz0a)).1 e)
    have hb : col p.val.2 ≠ col z0 := fun e => hnd _ _ (Or.inr rfl) ((hc _ _ (Ne.symm hz0b)).1 e)
    have hab' : col p.val.1 ≠ col p.val.2 := fun e => hnd _ _ (Or.inl rfl) ((hc _ _ hp).1 e)
    exact fin3_aux _ _ _ _ hab' ha hb (h1 _).symm (hab ▸ (h1 _).symm)

def TypeC {m : ℕ} (ban : Fin m → Fin 3) : Prop :=
  ∃ g : Fin m → Bool, ∀ a b, a ≠ b → PP ban a b → g a ≠ g b

def TypeS {m : ℕ} (ban : Fin m → Fin 3) : Prop :=
  ∃ C : Finset (Fin m), C.card ≤ 2 ∧ ∀ a b, a ≠ b → PP ban a b → a ∈ C ∨ b ∈ C

theorem big_out {m : ℕ} {ban : Fin m → Fin 3} {k : Fin 3}
    (hk : 3 ≤ (Finset.univ.filter (fun z => ban z = k)).card) (a b : Fin m) :
    ∃ z, z ≠ a ∧ z ≠ b ∧ ban z = k := by
  have h1 := Finset.card_le_card_sdiff_add_card (s := Finset.univ.filter (fun z => ban z = k)) (t := {a, b})
  have h2 : ({a, b} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
  have : ((Finset.univ.filter (fun z => ban z = k)) \ {a, b}).Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨z, hz⟩ := this
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hz
  exact ⟨z, hz.2.1, hz.2.2, hz.1⟩

theorem three_of_two : ∀ y w : Fin 3, y ≠ w → ∃ x, x ≠ y ∧ x ≠ w ∧ ∀ k, k = x ∨ k = y ∨ k = w := by
  decide

theorem others_of_one : ∀ B : Fin 3, ∃ y w, y ≠ w ∧ y ≠ B ∧ w ≠ B ∧ ∀ k, k = B ∨ k = y ∨ k = w := by
  decide

theorem classify {m : ℕ} (hm : 9 ≤ m) (ban : Fin m → Fin 3) : TypeC ban ∨ TypeS ban := by
  classical
  set cls := fun k : Fin 3 => Finset.univ.filter (fun z => ban z = k) with hcls
  have hbig : ∀ k, 3 ≤ (cls k).card → ∀ a b x, (∀ z, z ≠ a → z ≠ b → ban z ≠ x) → x ≠ k := by
    intro k hk a b x h1 hxk
    obtain ⟨z, hza, hzb, hz⟩ := big_out hk a b
    exact h1 z hza hzb (hz.trans hxk.symm)
  by_cases hA : ∃ y w, y ≠ w ∧ 3 ≤ (cls y).card ∧ 3 ≤ (cls w).card
  · obtain ⟨y, w, hyw, hy, hw⟩ := hA
    obtain ⟨x, hxy, hxw, hall⟩ := three_of_two y w hyw
    by_cases hx : ∃ u, ban u = x
    · obtain ⟨u, hu⟩ := hx
      right
      refine ⟨{u}, by simp, ?_⟩
      intro a b _ hP
      obtain ⟨x', h1, h2⟩ := hP
      have e1 := hbig y hy a b x' h1
      have e2 := hbig w hw a b x' h1
      have : x' = x := by rcases hall x' with h | h | h <;> tauto
      subst this
      by_contra hc
      simp only [Finset.mem_singleton, not_or] at hc
      exact h1 u (Ne.symm hc.1) (Ne.symm hc.2) hu
    · left
      push Not at hx
      refine ⟨fun z => decide (ban z = y), ?_⟩
      intro a b _ hP heq
      obtain ⟨x', h1, h2⟩ := hP
      have hab : ban a = ban b := by
        have hw' : ∀ z, ban z ≠ y → ban z = w := by
          intro z hz
          rcases hall (ban z) with h | h | h
          · exact absurd h (hx z)
          · exact absurd h hz
          · exact h
        by_cases hay : ban a = y <;> by_cases hby : ban b = y
        · rw [hay, hby]
        · simp [hay, hby] at heq
        · simp [hay, hby] at heq
        · rw [hw' a hay, hw' b hby]
      have hx' := h2 hab
      rcases hall (ban a) with h | h | h
      · exact hx a h
      · exact hbig y hy a b x' h1 (hx'.symm.trans h)
      · exact hbig w hw a b x' h1 (hx'.symm.trans h)
  · right
    push Not at hA
    have hsum : m = (cls 0).card + (cls 1).card + (cls 2).card := by
      have := Finset.card_eq_sum_card_fiberwise (f := ban) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
      rw [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_three] at this
      simpa [hcls] using this
    have hB : ∃ B, 3 ≤ (cls B).card := by
      by_contra hn
      push Not at hn
      have := hn 0; have := hn 1; have := hn 2
      omega
    obtain ⟨B, hBb⟩ := hB
    obtain ⟨y, w, hyw, hyB, hwB, hall⟩ := others_of_one B
    have hys : (cls y).card ≤ 2 := by
      by_contra h; exact hyB (by
        by_contra h'; exact absurd hBb (not_le.2 (hA y B h' (by omega))))
    have hws : (cls w).card ≤ 2 := by
      by_contra h; exact hwB (by
        by_contra h'; exact absurd hBb (not_le.2 (hA w B h' (by omega))))

    have Lempty : ∀ y w, y ≠ w → y ≠ B → w ≠ B → (∀ k, k = B ∨ k = y ∨ k = w) →
        (∀ z, ban z ≠ y) → ∀ a b, PP ban a b → ban a = w ∨ ban b = w := by
      intro y w _ hyB hwB hall hy a b hP
      obtain ⟨x', h1, h2⟩ := hP
      have hxB := hbig B hBb a b x' h1
      by_contra hc
      push Not at hc
      have ha : ban a = B := by rcases hall (ban a) with h | h | h <;> [exact h; exact absurd h (hy a); exact absurd h hc.1]
      have hb : ban b = B := by rcases hall (ban b) with h | h | h <;> [exact h; exact absurd h (hy b); exact absurd h hc.2]
      exact hxB ((h2 (ha.trans hb.symm)).symm.trans ha)
    by_cases hy : ∃ u, ban u = y
    · by_cases hw : ∃ v, ban v = w
      · obtain ⟨u, hu⟩ := hy
        obtain ⟨v, hv⟩ := hw
        refine ⟨{u, v}, Finset.card_le_two, ?_⟩
        intro a b _ hP
        obtain ⟨x', h1, h2⟩ := hP
        have hxB := hbig B hBb a b x' h1
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hall x' with h | h | h
        · exact absurd h hxB
        · subst h
          by_contra hc; push Not at hc
          exact h1 u (Ne.symm hc.1.1) (Ne.symm hc.2.1) hu
        · subst h
          by_contra hc; push Not at hc
          exact h1 v (Ne.symm hc.1.2) (Ne.symm hc.2.2) hv
      · push Not at hw
        refine ⟨cls y, hys, ?_⟩
        intro a b _ hP
        have := Lempty w y (Ne.symm hyw) hwB hyB (fun k => by rcases hall k with h | h | h <;> tauto) hw a b hP
        simpa [hcls] using this
    · push Not at hy
      refine ⟨cls w, hws, ?_⟩
      intro a b _ hP
      have := Lempty y w hyw hyB hwB hall hy a b hP
      simpa [hcls] using this

def nb {m : ℕ} (T : Finset (KK m)) (z : Fin m) : Finset (Fin m) :=
  ((T.filter (fun e => z ∈ en e)).biUnion en).erase z

def Cov {m : ℕ} (X : Finset (KK m)) (p : KK m) : Prop := ∀ e ∈ X, ¬ Disjoint (en e) (en p)

theorem mem_nb {m : ℕ} {T : Finset (KK m)} {z w : Fin m} :
    w ∈ nb T z ↔ w ≠ z ∧ ∃ e ∈ T, z ∈ en e ∧ w ∈ en e := by
  unfold nb
  simp only [Finset.mem_erase, Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨h1, e, ⟨he, hz⟩, hw⟩; exact ⟨h1, e, he, hz, hw⟩
  · rintro ⟨h1, e, he, hz, hw⟩; exact ⟨h1, e, ⟨he, hz⟩, hw⟩

theorem en_eq_pair {m : ℕ} (e : KK m) {z w : Fin m} (hz : z ∈ en e) (hw : w ∈ en e) (hzw : z ≠ w) :
    en e = {z, w} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  · rw [en_card, Finset.card_pair hzw]

theorem en_inj {m : ℕ} {e e' : KK m} (h : en e = en e') : e = e' := by
  have h1 : e.val.1 ∈ en e' := h ▸ (mem_en e _).2 (Or.inl rfl)
  have h2 : e.val.2 ∈ en e' := h ▸ (mem_en e _).2 (Or.inr rfl)
  have h3 : e'.val.1 ∈ en e := h.symm ▸ (mem_en e' _).2 (Or.inl rfl)
  rw [mem_en] at h1 h2 h3
  have l1 := e.2
  have l2 := e'.2
  rw [Fin.lt_def] at l1 l2
  simp only [Fin.ext_iff] at h1 h2 h3
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext <;> omega

theorem weak_rigid {m : ℕ} {T X : Finset (KK m)} {p : KK m} {z : Fin m} (hc : Cov X p)
    (hX : ∀ e ∈ T, z ∈ en e → e ∈ X) (hz : z ∉ en p) : nb T z ⊆ en p := by
  intro w hw
  obtain ⟨hwz, e, he, hze, hwe⟩ := mem_nb.1 hw
  have hd := hc e (hX e he hze)
  rw [en_eq_pair e hze hwe (Ne.symm hwz), Finset.not_disjoint_iff] at hd
  obtain ⟨y, hy, hyp⟩ := hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl
  · exact absurd hyp hz
  · exact hyp

theorem rigid {m : ℕ} {T X : Finset (KK m)} {p : KK m} {z : Fin m} (h3 : 3 ≤ (nb T z).card)
    (hc : Cov X p) (hX : ∀ e ∈ T, z ∈ en e → e ∈ X) : z ∈ en p := by
  by_contra hz
  have := Finset.card_le_card (weak_rigid hc hX hz)
  rw [en_card] at this; omega

theorem reroute {m : ℕ} {T X : Finset (KK m)} {p : KK m} (S : Finset (Fin m)) (hc : Cov X p)
    (hXT : X ⊆ T) (hS : ∀ w ∈ en p, w ∈ S ∨ nb T w ⊆ S) : ∀ e ∈ X, ¬ Disjoint (en e) S := by
  intro e he
  obtain ⟨w, hwe, hwp⟩ := Finset.not_disjoint_iff.1 (hc e he)
  rw [Finset.not_disjoint_iff]
  rcases hS w hwp with h | h
  · exact ⟨w, hwe, h⟩
  · have hne := ne_of_lt e.2
    rcases (mem_en e w).1 hwe with rfl | rfl
    · exact ⟨e.val.2, (mem_en e _).2 (Or.inr rfl),
        h (mem_nb.2 ⟨Ne.symm hne, e, hXT he, hwe, (mem_en e _).2 (Or.inr rfl)⟩)⟩
    · exact ⟨e.val.1, (mem_en e _).2 (Or.inl rfl),
        h (mem_nb.2 ⟨hne, e, hXT he, hwe, (mem_en e _).2 (Or.inl rfl)⟩)⟩

theorem star_le {m : ℕ} (T : Finset (KK m)) (z : Fin m) :
    (T.filter (fun e => z ∈ en e)).card ≤ (nb T z).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun e : KK m => if e.val.1 = z then e.val.2 else e.val.1)
  · intro e he
    have he' := Finset.mem_filter.1 he
    have hne := ne_of_lt e.2
    simp only
    split
    · rename_i h; exact mem_nb.2 ⟨fun h' => hne (h.trans h'.symm), e, he'.1, he'.2, (mem_en e _).2 (Or.inr rfl)⟩
    · rename_i h; exact mem_nb.2 ⟨h, e, he'.1, he'.2, (mem_en e _).2 (Or.inl rfl)⟩
  · intro e he e' he' heq
    have he1 := (Finset.mem_filter.1 he).2
    have he2 := (Finset.mem_filter.1 he').2
    simp only at heq
    apply en_inj
    have o1 : ∀ f : KK m, z ∈ en f → (if f.val.1 = z then f.val.2 else f.val.1) ∈ en f ∧
        (if f.val.1 = z then f.val.2 else f.val.1) ≠ z := by
      intro f hf
      have hne := ne_of_lt f.2
      split
      · rename_i h; exact ⟨(mem_en f _).2 (Or.inr rfl), fun h' => hne (h.trans h'.symm)⟩
      · rename_i h
        refine ⟨(mem_en f _).2 (Or.inl rfl), h⟩
    rw [en_eq_pair e he1 (o1 e he1).1 (Ne.symm (o1 e he1).2),
      en_eq_pair e' he2 (o1 e' he2).1 (Ne.symm (o1 e' he2).2), heq]

theorem count {m : ℕ} (T : Finset (KK m)) (H : Finset (Fin m))
    (hH : ∀ z ∉ H, (nb T z).card ≤ 2) :
    T.card ≤ H.card.choose 2 + 2 * (m - H.card) ∧
    (T.card = H.card.choose 2 + 2 * (m - H.card) →
      (∀ e, en e ⊆ H → e ∈ T) ∧ ∀ z ∉ H, (nb T z).card = 2 ∧ nb T z ⊆ H) := by
  classical
  set SH := (Finset.univ : Finset (KK m)).filter (fun e => en e ⊆ H) with hSH
  have hSHc : SH.card ≤ H.card.choose 2 := by
    rw [← Finset.card_powersetCard]
    apply Finset.card_le_card_of_injOn en
    · intro e he
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨(Finset.mem_filter.1 he).2, en_card e⟩
    · intro e _ e' _ h; exact en_inj h
  set T1 := T.filter (fun e => en e ⊆ H) with hT1
  set T2 := T.filter (fun e => ¬ en e ⊆ H) with hT2
  have hsplit : T1.card + T2.card = T.card := Finset.card_filter_add_card_filter_not _
  have hT1S : T1 ⊆ SH := by
    intro e he; rw [Finset.mem_filter] at he ⊢; exact ⟨Finset.mem_univ _, he.2⟩
  let φ : KK m → Fin m := fun e => if e.val.1 ∈ H then e.val.2 else e.val.1
  have hmaps : ∀ e ∈ T2, φ e ∈ Hᶜ := by
    intro e he
    have he' := (Finset.mem_filter.1 he).2
    simp only [φ, Finset.mem_compl]
    split
    · rename_i h1
      intro h2; apply he'; intro y hy
      rcases (mem_en e y).1 hy with rfl | rfl <;> assumption
    · assumption
  have hfib : ∀ z ∈ Hᶜ, T2.filter (fun e => φ e = z) ⊆ T.filter (fun e => z ∈ en e) := by
    intro z _ e he
    rw [Finset.mem_filter] at he ⊢
    refine ⟨(Finset.mem_filter.1 he.1).1, ?_⟩
    rw [← he.2, mem_en]; simp only [φ]; split <;> simp
  have hfibc : ∀ z ∈ Hᶜ, (T2.filter (fun e => φ e = z)).card ≤ 2 := by
    intro z hz
    exact (Finset.card_le_card (hfib z hz)).trans ((star_le T z).trans (hH z (Finset.mem_compl.1 hz)))
  have hT2 : T2.card = ∑ z ∈ Hᶜ, (T2.filter (fun e => φ e = z)).card :=
    Finset.card_eq_sum_card_fiberwise (fun e he => hmaps e he)
  have hsum : ∑ z ∈ Hᶜ, (T2.filter (fun e => φ e = z)).card ≤ ∑ z ∈ Hᶜ, 2 :=
    Finset.sum_le_sum hfibc
  have hcomp : ∑ z ∈ Hᶜ, (2 : ℕ) = 2 * (m - H.card) := by
    rw [Finset.sum_const, Finset.card_compl, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hT1c := Finset.card_le_card hT1S
  refine ⟨by omega, ?_⟩
  intro heq
  have e1 : T1 = SH := Finset.eq_of_subset_of_card_le hT1S (by omega)
  have e2 : ∑ z ∈ Hᶜ, (T2.filter (fun e => φ e = z)).card = ∑ z ∈ Hᶜ, 2 := by omega
  have e3 := (Finset.sum_eq_sum_iff_of_le hfibc).1 e2
  have hstar : ∀ z ∉ H, T2.filter (fun e => φ e = z) = T.filter (fun e => z ∈ en e) ∧
      (nb T z).card = 2 := by
    intro z hz
    have hz' : z ∈ Hᶜ := Finset.mem_compl.2 hz
    have a1 := e3 z hz'
    have a2 := star_le T z
    have a3 := hH z hz
    have a4 := Finset.card_le_card (hfib z hz')
    refine ⟨Finset.eq_of_subset_of_card_le (hfib z hz') (by omega), by omega⟩
  refine ⟨?_, ?_⟩
  · intro e he
    have : e ∈ SH := Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩
    rw [← e1] at this; exact (Finset.mem_filter.1 this).1
  · intro z hz
    refine ⟨(hstar z hz).2, ?_⟩
    intro w hw
    by_contra hwH
    obtain ⟨hwz, e, he, hze, hwe⟩ := mem_nb.1 hw
    have i1 : e ∈ T2.filter (fun e => φ e = z) := by
      rw [(hstar z hz).1]; exact Finset.mem_filter.2 ⟨he, hze⟩
    have i2 : e ∈ T2.filter (fun e => φ e = w) := by
      rw [(hstar w hwH).1]; exact Finset.mem_filter.2 ⟨he, hwe⟩
    exact hwz ((Finset.mem_filter.1 i2).2.symm.trans (Finset.mem_filter.1 i1).2)

theorem num1 : ∀ t s : ℕ, 3 ≤ t → 1 ≤ s → s ≤ t → 2 ^ (t - s) + 2 * s < 2 ^ t := by
  intro t
  induction t with
  | zero => intro s h; omega
  | succ t ih =>
    intro s ht hs hst
    rcases Nat.lt_or_ge s 2 with h | h
    · have : s = 1 := by omega
      subst this
      have : 2 ^ 2 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [show t + 1 - 1 = t by omega, pow_succ]; omega
    · rcases Nat.lt_or_ge t 3 with h3 | h3
      · have : t = 2 := by omega
        subst this
        interval_cases s <;> norm_num
      · have := ih (s - 1) h3 (by omega) (by omega)
        have : 2 ^ 3 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) h3
        rw [show t + 1 - s = t - (s - 1) by omega, pow_succ]
        omega

theorem two_choose (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ', Nat.choose_one_right, mul_add, ih]
    cases k with
    | zero => simp
    | succ j => simp only [Nat.add_sub_cancel]; ring

theorem num2 (h c m : ℕ) (hc : 8 ≤ c) (hhc : h < c) (hcm : c ≤ m) :
    h.choose 2 + 2 * (m - h) < c.choose 2 + 2 * (m - c) := by
  have a := two_choose h
  have b := two_choose c
  obtain ⟨d, rfl⟩ : ∃ d, c = h + d + 1 := ⟨c - h - 1, by omega⟩
  have hm : m - h = (m - (h + d + 1)) + d + 1 := by omega
  rw [hm]
  suffices 2 * h.choose 2 + 4 * (d + 1) < 2 * (h + d + 1).choose 2 by omega
  rw [a, b]
  cases h with
  | zero => simp; nlinarith
  | succ k => simp only [Nat.add_sub_cancel, show k + 1 + d + 1 - 1 = k + 1 + d by omega]; nlinarith

theorem pp_of {m : ℕ} (hm : 3 ≤ m) {ban : Fin m → Fin 3} {p : KK m} (hf : Fits ban p) {u v : Fin m}
    (hu : u ∈ en p) (hv : v ∈ en p) (huv : u ≠ v) : PP ban u v := by
  have h := fits_PP hm hf
  rw [mem_en] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd rfl huv
  · exact h
  · exact PP_symm h
  · exact absurd rfl huv

theorem forced {m t : ℕ} (hm : 3 ≤ m) {T : Finset (KK m)} {menu : Fin t → Fin m → Fin 3}
    (hmenu : ∀ X ⊆ T, (∃ p, Cov X p) → ∃ p, Cov X p ∧ ∃ j, Fits (menu j) p)
    {u v : Fin m} (huv : u ≠ v)
    (hpin : ∀ p, Cov (T.filter (fun e => u ∈ en e ∨ v ∈ en e)) p → u ∈ en p ∧ v ∈ en p) :
    ∃ j, PP (menu j) u v := by
  obtain ⟨p, hp, j, hj⟩ := hmenu (T.filter (fun e => u ∈ en e ∨ v ∈ en e)) (Finset.filter_subset _ _)
    ⟨mk u v huv, by
      intro e he
      rw [en_mk, Finset.not_disjoint_iff]
      rcases (Finset.mem_filter.1 he).2 with h | h
      · exact ⟨u, h, by simp⟩
      · exact ⟨v, h, by simp⟩⟩
  exact ⟨j, pp_of hm hj (hpin p hp).1 (hpin p hp).2 huv⟩

theorem ltr (m t : ℕ) (ht : 3 ≤ t) (hm : 2 ^ t < m) (T : Finset (KK m))
    (hT : T.card = (2 ^ t).choose 2 + 2 * (m - 2 ^ t)) (menu : Fin t → Fin m → Fin 3)
    (hmenu : ∀ X ⊆ T, (∃ p, Cov X p) → ∃ p, Cov X p ∧ ∃ j, Fits (menu j) p) :
    ∃ A : Finset (Fin m), A.card = 2 ^ t ∧ (∀ e, en e ⊆ A → e ∈ T) ∧
      (∀ z ∉ A, (nb T z).card = 2 ∧ nb T z ⊆ A) ∧
      ∀ U ⊆ A, (((Finset.univ \ A).image (nb T)).filter (fun p => p ⊆ U)).card ≤ U.card := by
  classical
  have h8 : 2 ^ 3 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
  have hm9 : 9 ≤ m := by norm_num at h8; omega
  have hm3 : 3 ≤ m := by omega
  set H := (Finset.univ : Finset (Fin m)).filter (fun z => 3 ≤ (nb T z).card) with hHdef
  have memH : ∀ z, z ∈ H ↔ 3 ≤ (nb T z).card := by intro z; simp [hHdef]
  have hlow : ∀ z ∉ H, (nb T z).card ≤ 2 := by
    intro z hz; rw [memH] at hz; omega
  have starX : ∀ u v : Fin m, ∀ e ∈ T, u ∈ en e → e ∈ T.filter (fun e => u ∈ en e ∨ v ∈ en e) :=
    fun u v e he hu => Finset.mem_filter.2 ⟨he, Or.inl hu⟩
  have starX' : ∀ u v : Fin m, ∀ e ∈ T, v ∈ en e → e ∈ T.filter (fun e => u ∈ en e ∨ v ∈ en e) :=
    fun u v e he hv => Finset.mem_filter.2 ⟨he, Or.inr hv⟩
  have fHH : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → ∃ j, PP (menu j) u v := by
    intro u hu v hv huv
    apply forced hm3 hmenu huv
    intro p hp
    exact ⟨rigid ((memH u).1 hu) hp (starX u v), rigid ((memH v).1 hv) hp (starX' u v)⟩

  set J := (Finset.univ : Finset (Fin t)).filter (fun j => ¬ TypeC (menu j)) with hJ
  let C : Fin t → Finset (Fin m) := fun j => if h : TypeS (menu j) then Classical.choose h else ∅
  let g : Fin t → Fin m → Bool := fun j => if h : TypeC (menu j) then Classical.choose h else fun _ => false
  have hC : ∀ j ∈ J, (C j).card ≤ 2 ∧ ∀ a b, a ≠ b → PP (menu j) a b → a ∈ C j ∨ b ∈ C j := by
    intro j hj
    have hnc := (Finset.mem_filter.1 hj).2
    have hs : TypeS (menu j) := (classify hm9 (menu j)).resolve_left hnc
    simp only [C, dif_pos hs]
    exact Classical.choose_spec hs
  have hg : ∀ j ∉ J, ∀ a b, a ≠ b → PP (menu j) a b → g j a ≠ g j b := by
    intro j hj
    have hc : TypeC (menu j) := by
      by_contra hn; exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, hn⟩)
    simp only [g, dif_pos hc]
    exact Classical.choose_spec hc
  set Cen := J.biUnion C with hCen
  have hCenc : Cen.card ≤ 2 * J.card := by
    calc Cen.card ≤ ∑ j ∈ J, (C j).card := Finset.card_biUnion_le
      _ ≤ ∑ j ∈ J, 2 := Finset.sum_le_sum (fun j hj => (hC j hj).1)
      _ = 2 * J.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hH' : (H \ Cen).card ≤ 2 ^ (t - J.card) := by
    have hcard : Fintype.card ({j // j ∉ J} → Bool) = 2 ^ (t - J.card) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype]
      congr 1
      rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]
    rw [← hcard, ← Finset.card_univ]
    apply Finset.card_le_card_of_injOn (fun v (j : {j // j ∉ J}) => g j.1 v)
    · intro _ _; exact Finset.mem_coe.2 (Finset.mem_univ _)
    · intro u hu v hv heq
      by_contra huv
      have hu' := Finset.mem_sdiff.1 hu
      have hv' := Finset.mem_sdiff.1 hv
      obtain ⟨j, hj⟩ := fHH u hu'.1 v hv'.1 huv
      by_cases hjJ : j ∈ J
      · rcases (hC j hjJ).2 u v huv hj with h | h
        · exact hu'.2 (Finset.mem_biUnion.2 ⟨j, hjJ, h⟩)
        · exact hv'.2 (Finset.mem_biUnion.2 ⟨j, hjJ, h⟩)
      · exact hg j hjJ u v huv hj (congr_fun heq ⟨j, hjJ⟩)
  have hHb : H.card ≤ 2 ^ (t - J.card) + 2 * J.card :=
    (Finset.card_le_card_sdiff_add_card (t := Cen)).trans (by omega)
  have hJt : J.card ≤ t := by
    have := Finset.card_le_univ J; rwa [Fintype.card_fin] at this
  have hHc : H.card = 2 ^ t := by
    have hle : H.card ≤ 2 ^ t := by
      rcases Nat.eq_zero_or_pos J.card with h0 | h0
      · rw [h0] at hHb; simpa using hHb
      · have := num1 t J.card ht h0 hJt; omega
    by_contra hne
    have hcm : 2 ^ t ≤ m := le_of_lt hm
    have := num2 H.card (2 ^ t) m (by norm_num at h8; omega) (lt_of_le_of_ne hle hne) hcm
    have := (count T H hlow).1
    omega
  have hJ0 : J.card = 0 := by
    by_contra h0
    have := num1 t J.card ht (by omega) hJt; omega
  have hJe : J = ∅ := Finset.card_eq_zero.1 hJ0
  have hgall : ∀ j a b, a ≠ b → PP (menu j) a b → g j a ≠ g j b := by
    intro j; apply hg; rw [hJe]; exact Finset.notMem_empty _
  obtain ⟨hclique, hnbr⟩ := (count T H hlow).2 (by rw [hT, hHc])

  let L : Fin m → (Fin t → Bool) := fun v j => g j v
  have Ldiff : ∀ u v, u ≠ v → (∃ j, PP (menu j) u v) → L u ≠ L v := by
    rintro u v huv ⟨j, hj⟩ heq
    exact hgall j u v huv hj (congr_fun heq j)
  have hLinj : Set.InjOn L H := by
    intro u hu v hv heq
    by_contra huv
    exact Ldiff u v huv (fHH u hu v hv huv) heq
  have himg : H.image L = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hLinj, hHc, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have key1 : ∀ z ∉ H, ∀ u ∈ H, L u = L z → u ∈ nb T z := by
    intro z hz u hu heq
    by_contra hun
    have huz : u ≠ z := fun h => hz (h ▸ hu)
    apply Ldiff u z huz _ heq
    apply forced hm3 hmenu huz
    intro p hp
    refine ⟨rigid ((memH u).1 hu) hp (starX u z), ?_⟩
    by_contra hzp
    have hsub := weak_rigid hp (starX' u z) hzp
    have heq2 : nb T z = en p := Finset.eq_of_subset_of_card_le hsub (by rw [en_card, (hnbr z hz).1])
    exact hun (heq2 ▸ rigid ((memH u).1 hu) hp (starX u z))
  have key2 : ∀ z ∉ H, ∀ z' ∉ H, L z = L z' → nb T z = nb T z' := by
    intro z hz z' hz' heq
    by_contra hne
    have hzz : z ≠ z' := fun h => hne (h ▸ rfl)
    apply Ldiff z z' hzz _ heq
    apply forced hm3 hmenu hzz
    intro p hp
    have side : ∀ a b : Fin m, a ∉ H → b ∉ H → nb T a ≠ nb T b →
        (∀ e ∈ T, a ∈ en e → e ∈ T.filter (fun e => z ∈ en e ∨ z' ∈ en e)) →
        (∀ e ∈ T, b ∈ en e → e ∈ T.filter (fun e => z ∈ en e ∨ z' ∈ en e)) → a ∈ en p := by
      intro a b ha hb hab hXa hXb
      by_contra hap
      have e1 : nb T a = en p := Finset.eq_of_subset_of_card_le (weak_rigid hp hXa hap)
        (by rw [en_card, (hnbr a ha).1])
      by_cases hbp : b ∈ en p
      · exact hb ((hnbr a ha).2 (e1 ▸ hbp))
      · have e2 : nb T b = en p := Finset.eq_of_subset_of_card_le (weak_rigid hp hXb hbp)
          (by rw [en_card, (hnbr b hb).1])
        exact hab (e1.trans e2.symm)
    exact ⟨side z z' hz hz' hne (starX z z') (starX' z z'),
      side z' z hz' hz (Ne.symm hne) (starX' z z') (starX z z')⟩
  refine ⟨H, hHc, hclique, hnbr, ?_⟩
  intro U hU
  let f : Finset (Fin m) → (Fin t → Bool) := fun P =>
    if h : ∃ z, z ∉ H ∧ nb T z = P then L (Classical.choose h) else fun _ => false
  have hf : ∀ P ∈ (Finset.univ \ H).image (nb T), ∃ z, z ∉ H ∧ nb T z = P ∧ f P = L z := by
    intro P hP
    have h : ∃ z, z ∉ H ∧ nb T z = P := by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hP
      exact ⟨z, (Finset.mem_sdiff.1 hz).2, rfl⟩
    refine ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2, ?_⟩
    simp only [f, dif_pos h]
  calc (((Finset.univ \ H).image (nb T)).filter (fun p => p ⊆ U)).card ≤ (U.image L).card := by
        apply Finset.card_le_card_of_injOn f
        · intro P hP
          have hP' := Finset.mem_filter.1 hP
          obtain ⟨z, hz, hzP, hfz⟩ := hf P hP'.1
          have : L z ∈ H.image L := by rw [himg]; exact Finset.mem_univ _
          obtain ⟨u, hu, hLu⟩ := Finset.mem_image.1 this
          rw [Finset.mem_coe, hfz, ← hLu]
          exact Finset.mem_image_of_mem L (hP'.2 (hzP ▸ key1 z hz u hu hLu))
        · intro P hP Q hQ heq
          obtain ⟨z, hz, hzP, hfz⟩ := hf P (Finset.mem_filter.1 hP).1
          obtain ⟨z', hz', hzQ, hfz'⟩ := hf Q (Finset.mem_filter.1 hQ).1
          rw [← hzP, ← hzQ]
          exact key2 z hz z' hz' (hfz.symm.trans (heq.trans hfz'))
    _ ≤ U.card := Finset.card_image_le

theorem fits_build {m : ℕ} (ban : Fin m → Fin 3) (h2 : ∀ v, ban v ≠ 2) (p : KK m)
    (hne : ban p.val.1 ≠ ban p.val.2) : Fits ban p := by
  have hab := ne_of_lt p.2
  refine ⟨fun v => if v = p.val.1 then ban p.val.2 else if v = p.val.2 then ban p.val.1 else 2, ?_, ?_⟩
  · intro z
    simp only
    split
    · rename_i h; rw [h]; exact Ne.symm hne
    · split
      · rename_i _ h; rw [h]; exact hne
      · exact Ne.symm (h2 z)
  · intro e
    have he := ne_of_lt e.2
    have d : Disjoint (en e) (en p) ↔ (e.val.1 ≠ p.val.1 ∧ e.val.1 ≠ p.val.2 ∧
        e.val.2 ≠ p.val.1 ∧ e.val.2 ≠ p.val.2) := by
      simp only [en, Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
        Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [d]
    have n1 := h2 p.val.1
    have n2 := h2 p.val.2
    by_cases a1 : e.val.1 = p.val.1 <;> by_cases a2 : e.val.1 = p.val.2 <;>
      by_cases b1 : e.val.2 = p.val.1 <;> by_cases b2 : e.val.2 = p.val.2 <;>
      simp only [a1, a2, b1, b2, ite_true, ite_false] <;>
      first
      | (exfalso; exact hab (a1.symm.trans a2))
      | (exfalso; exact hab (b1.symm.trans b2))
      | (exfalso; exact he (a1.trans b1.symm))
      | (exfalso; exact he (a2.trans b2.symm))
      | exact fun h => hne h.symm
      | exact fun h => h2 _ h.symm
      | simp_all
    all_goals first | exact fun h => hne h.symm | exact fun h => h2 _ h.symm

theorem rtl (m t : ℕ) (T : Finset (KK m)) (A : Finset (Fin m)) (hA : A.card = 2 ^ t)
    (hnbr : ∀ z ∉ A, (nb T z).card = 2 ∧ nb T z ⊆ A)
    (hhall : ∀ U ⊆ A, (((Finset.univ \ A).image (nb T)).filter (fun p => p ⊆ U)).card ≤ U.card) :
    ∃ menu : Fin t → Fin m → Fin 3, ∀ X ⊆ T, (∃ p, Cov X p) → ∃ p, Cov X p ∧ ∃ j, Fits (menu j) p := by
  classical
  set pairs := (Finset.univ \ A).image (nb T) with hpairs
  have hPA : ∀ P ∈ pairs, P ⊆ A := by
    intro P hP
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hP
    exact (hnbr z (Finset.mem_sdiff.1 hz).2).2
  obtain ⟨σ, hσinj, hσmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun P : {P // P ∈ pairs} => P.val)).1 (by
      intro s
      have hU : s.biUnion (fun P : {P // P ∈ pairs} => P.val) ⊆ A := by
        intro x hx
        obtain ⟨P, _, hxP⟩ := Finset.mem_biUnion.1 hx
        exact hPA P.val P.2 hxP
      refine le_trans ?_ (hhall _ hU)
      rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
      apply Finset.card_le_card
      intro P hP
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_map.1 hP
      exact Finset.mem_filter.2 ⟨Q.2, Finset.subset_biUnion_of_mem _ hQ⟩)
  have memP : ∀ v, v ∉ A → nb T v ∈ pairs := fun v hv =>
    Finset.mem_image.2 ⟨v, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hv⟩, rfl⟩
  let ρ : Fin m → Fin m := fun v => if h : v ∈ A then v else σ ⟨nb T v, memP v h⟩
  have ρA : ∀ v ∈ A, ρ v = v := fun v h => by simp only [ρ, dif_pos h]
  have ρN : ∀ v (h : v ∉ A), ρ v = σ ⟨nb T v, memP v h⟩ := fun v h => by simp only [ρ, dif_neg h]
  have ρmem : ∀ v, ρ v ∈ A := by
    intro v
    by_cases h : v ∈ A
    · rw [ρA v h]; exact h
    · rw [ρN v h]; exact (hnbr v h).2 (hσmem _)
  have hcard : Fintype.card {x // x ∈ A} = Fintype.card (Fin t → Bool) := by
    rw [Fintype.card_coe, hA, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  let β := Fintype.equivOfCardEq hcard
  let L : Fin m → (Fin t → Bool) := fun v => β ⟨ρ v, ρmem v⟩
  refine ⟨fun j v => if L v j then 1 else 0, ?_⟩
  intro X hXT ⟨p, hp⟩

  have hS : ∀ z, z ∉ A → (∀ w ∈ en p, w ∈ nb T z ∨ nb T w ⊆ nb T z) →
      ∃ p', Cov X p' ∧ en p' ⊆ A := by
    intro z hz hw
    obtain ⟨x, y, hxy, hxyz⟩ := Finset.card_eq_two.1 (hnbr z hz).1
    refine ⟨mk x y hxy, ?_, ?_⟩
    · intro e he
      rw [en_mk, ← hxyz]
      exact reroute (nb T z) hp hXT hw e he
    · rw [en_mk, ← hxyz]; exact (hnbr z hz).2
  have hgood : ∃ p', Cov X p' ∧ ρ p'.val.1 ≠ ρ p'.val.2 := by
    have hab := ne_of_lt p.2
    by_cases hρ : ρ p.val.1 = ρ p.val.2
    · have fromA : ∀ p', Cov X p' → en p' ⊆ A → ∃ p', Cov X p' ∧ ρ p'.val.1 ≠ ρ p'.val.2 := by
        intro p' hc hA'
        refine ⟨p', hc, ?_⟩
        rw [ρA _ (hA' ((mem_en p' _).2 (Or.inl rfl))), ρA _ (hA' ((mem_en p' _).2 (Or.inr rfl)))]
        exact ne_of_lt p'.2
      by_cases ha : p.val.1 ∈ A <;> by_cases hb : p.val.2 ∈ A
      · rw [ρA _ ha, ρA _ hb] at hρ; exact absurd hρ hab
      · have hin : p.val.1 ∈ nb T p.val.2 := by
          rw [ρA _ ha, ρN _ hb] at hρ; rw [hρ]; exact hσmem _
        obtain ⟨p', hc, hA'⟩ := hS p.val.2 hb (by
          intro w hw
          rcases (mem_en p w).1 hw with rfl | rfl
          · exact Or.inl hin
          · exact Or.inr subset_rfl)
        exact fromA p' hc hA'
      · have hin : p.val.2 ∈ nb T p.val.1 := by
          rw [ρA _ hb, ρN _ ha] at hρ; rw [← hρ]; exact hσmem _
        obtain ⟨p', hc, hA'⟩ := hS p.val.1 ha (by
          intro w hw
          rcases (mem_en p w).1 hw with rfl | rfl
          · exact Or.inr subset_rfl
          · exact Or.inl hin)
        exact fromA p' hc hA'
      · have heq : nb T p.val.1 = nb T p.val.2 := by
          rw [ρN _ ha, ρN _ hb] at hρ
          exact congrArg Subtype.val (hσinj hρ)
        obtain ⟨p', hc, hA'⟩ := hS p.val.1 ha (by
          intro w hw
          rcases (mem_en p w).1 hw with rfl | rfl
          · exact Or.inr subset_rfl
          · exact Or.inr heq.symm.subset)
        exact fromA p' hc hA'
    · exact ⟨p, hp, hρ⟩
  obtain ⟨p', hc, hne⟩ := hgood
  have hL : L p'.val.1 ≠ L p'.val.2 := by
    intro h
    apply hne
    have := β.injective h
    exact congrArg Subtype.val this
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hL
  refine ⟨p', hc, j, fits_build _ ?_ p' ?_⟩
  · intro v; simp only; split <;> decide
  · simp only
    revert hj
    cases L p'.val.1 j <;> cases L p'.val.2 j <;> decide

end PEqualNP.Outside.L_lib_2997

theorem PEqualNP.Outside.L_lib_2997 :
∀ m t : ℕ, 3 ≤ t → 2^t < m →
  let V := Fin m
  let K := {ij : V × V // ij.1 < ij.2}
  let ends := fun p : K => ({p.val.1, p.val.2} : Finset V)
  let covers := fun (X : Finset K) (p : K) => ∀ e ∈ X, ¬ Disjoint (ends e) (ends p)
  let fits := fun (ban : V → Fin 3) (p : K) =>
    ∃ col : V → Fin 3, (∀ z, col z ≠ ban z) ∧ ∀ e : K,
      (col e.val.1 = col e.val.2 ↔ Disjoint (ends e) (ends p))
  let c := 2^t
  ∀ T : Finset K, T.card = c.choose 2 + 2*(m-c) →
    let nbr := fun z : V => ((T.filter (fun e => z ∈ ends e)).biUnion ends).erase z
    (∃ menu : Fin t → V → Fin 3, ∀ X ⊆ T, (∃ p : K, covers X p) →
      ∃ p : K, covers X p ∧ ∃ j : Fin t, fits (menu j) p) ↔
    ∃ A : Finset V, A.card = c ∧ (∀ e : K, ends e ⊆ A → e ∈ T) ∧
      (∀ z ∉ A, (nbr z).card = 2 ∧ nbr z ⊆ A) ∧
      let pairs := ((Finset.univ \ A).image nbr)
      ∀ U ⊆ A, (pairs.filter (fun p => p ⊆ U)).card ≤ U.card := by
  intro m t ht hm V K ends covers fits c T hT nbr
  constructor
  · rintro ⟨menu, hmenu⟩
    exact PEqualNP.Outside.L_lib_2997.ltr m t ht hm T hT menu hmenu
  · rintro ⟨A, hA, _, hnbr, hh⟩
    exact PEqualNP.Outside.L_lib_2997.rtl m t T A hA hnbr hh
