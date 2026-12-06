import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25569_aux

def gadProp (x y z e1 e2 e3 e4 p q : ℕ) : Prop :=
  (p = y ∧ q = e1) ∨ (p = z ∧ q = e1) ∨ (p = x ∧ q = e2) ∨ (p = z ∧ q = e2) ∨
  (p = x ∧ q = e3) ∨ (p = y ∧ q = e3) ∨ (p = x ∧ q = e4) ∨ (p = y ∧ q = e4) ∨
  (p = e1 ∧ q = e2) ∨ (p = e1 ∧ q = e4) ∨ (p = e2 ∧ q = e3)

lemma gad_sound {a b d e1 e2 e3 e4 : ZMod 3}
    (h1 : b ≠ e1) (h2 : d ≠ e1) (h3 : a ≠ e2) (h4 : d ≠ e2)
    (h5 : a ≠ e3) (h6 : b ≠ e3) (h7 : a ≠ e4) (h8 : b ≠ e4)
    (h9 : e1 ≠ e2) (h10 : e1 ≠ e4) (h11 : e2 ≠ e3) :
    a + b + d = 0 := by
  have hthird : ∀ x y u : ZMod 3, x ≠ y → u ≠ x → u ≠ y → u = -(x + y) := by decide
  have huniq : ∀ x y u v : ZMod 3, x ≠ y → u ≠ x → u ≠ y → v ≠ x → v ≠ y → u = v :=
    fun x y u v hxy hux huy hvx hvy => (hthird x y u hxy hux huy).trans (hthird x y v hxy hvx hvy).symm
  have hsum : ∀ x y z : ZMod 3, ((x = y ∧ y = z) ∨ (x ≠ y ∧ y ≠ z ∧ x ≠ z)) → x + y + z = 0 := by
    decide
  by_cases hab : a = b
  · by_cases hbd : b = d
    · exact hsum a b d (Or.inl ⟨hab, hbd⟩)
    · exfalso
      have he : e1 = e2 := huniq b d e1 e2 hbd h1.symm h2.symm (by rw [← hab]; exact h3.symm) h4.symm
      exact h9 he
  · by_cases hbd : b = d
    · exfalso
      have he : e2 = e3 := huniq a b e2 e3 hab h3.symm (by rw [hbd]; exact h4.symm) h5.symm h6.symm
      exact h11 he
    · by_cases had : a = d
      · exfalso
        have he : e1 = e4 := huniq a b e1 e4 hab (by rw [had]; exact h2.symm) h1.symm h7.symm h8.symm
        exact h10 he
      · exact hsum a b d (Or.inr ⟨hab, hbd, had⟩)

def g1 (a b _d : ZMod 3) : ZMod 3 := if a = b then a + 1 else a
def g2 (a b _d : ZMod 3) : ZMod 3 := if a = b then a + 2 else b
def g3 (a b d : ZMod 3) : ZMod 3 := if a = b then a + 1 else d
def g4 (a b d : ZMod 3) : ZMod 3 := if a = b then a + 2 else d

lemma gad_complete : ∀ a b d : ZMod 3, a + b + d = 0 →
    b ≠ g1 a b d ∧ d ≠ g1 a b d ∧ a ≠ g2 a b d ∧ d ≠ g2 a b d ∧
    a ≠ g3 a b d ∧ b ≠ g3 a b d ∧ a ≠ g4 a b d ∧ b ≠ g4 a b d ∧
    g1 a b d ≠ g2 a b d ∧ g1 a b d ≠ g4 a b d ∧ g2 a b d ≠ g3 a b d := by
  decide

lemma gad_color_check {col : ℕ → ZMod 3} {x y z e1 e2 e3 e4 p q : ℕ}
    (hsum : col x + col y + col z = 0)
    (he1 : col e1 = g1 (col x) (col y) (col z))
    (he2 : col e2 = g2 (col x) (col y) (col z))
    (he3 : col e3 = g3 (col x) (col y) (col z))
    (he4 : col e4 = g4 (col x) (col y) (col z))
    (hpq : gadProp x y z e1 e2 e3 e4 p q) :
    col p ≠ col q := by
  have hc := gad_complete (col x) (col y) (col z) hsum
  rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                  ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [he1]; exact hc.1
  · rw [he1]; exact hc.2.1
  · rw [he2]; exact hc.2.2.1
  · rw [he2]; exact hc.2.2.2.1
  · rw [he3]; exact hc.2.2.2.2.1
  · rw [he3]; exact hc.2.2.2.2.2.1
  · rw [he4]; exact hc.2.2.2.2.2.2.1
  · rw [he4]; exact hc.2.2.2.2.2.2.2.1
  · rw [he1, he2]; exact hc.2.2.2.2.2.2.2.2.1
  · rw [he1, he4]; exact hc.2.2.2.2.2.2.2.2.2.1
  · rw [he2, he3]; exact hc.2.2.2.2.2.2.2.2.2.2

lemma sum_out_eq_sum_edges (nb : ℕ) (tl o0 o1 : ℕ → ℕ)
    (htl : ∀ e < 2 * nb, tl e < nb)
    (ho : ∀ v < nb, o0 v < o1 v ∧ o1 v < 2 * nb ∧ tl (o0 v) = v ∧ tl (o1 v) = v ∧
      ∀ e < 2 * nb, tl e = v → e = o0 v ∨ e = o1 v)
    (f : ℕ → ZMod 3) :
    ∑ v ∈ Finset.range nb, (f (o0 v) + f (o1 v)) = ∑ e ∈ Finset.range (2 * nb), f e := by
  have hpart : ∀ e ∈ Finset.range (2 * nb),
      f e = ∑ v ∈ Finset.range nb, (if o0 v = e then f e else 0) +
            ∑ v ∈ Finset.range nb, (if o1 v = e then f e else 0) := by
    intro e he
    have he' := Finset.mem_range.mp he
    set v0 := tl e
    have hv0 : v0 < nb := htl e he'
    rcases ho v0 hv0 with ⟨hlt, _, ht0, ht1, hall⟩
    have huniq0 : ∀ v ∈ Finset.range nb, o0 v = e → v = v0 := by
      intro v hv h; rw [← (ho v (Finset.mem_range.mp hv)).2.2.1, h]
    have huniq1 : ∀ v ∈ Finset.range nb, o1 v = e → v = v0 := by
      intro v hv h; rw [← (ho v (Finset.mem_range.mp hv)).2.2.2.1, h]
    rcases hall e he' rfl with he0 | he1
    · have hs0 : ∑ v ∈ Finset.range nb, (if o0 v = e then f e else 0) = f e := by
        rw [Finset.sum_eq_single v0]
        · simp [he0.symm]
        · intro v hv hne; have hno : o0 v ≠ e := fun h => hne (huniq0 v hv h); simp [hno]
        · intro h; exact absurd (Finset.mem_range.mpr hv0) h
      have hs1 : ∑ v ∈ Finset.range nb, (if o1 v = e then f e else 0) = 0 := by
        apply Finset.sum_eq_zero; intro v hv
        have : o1 v ≠ e := by
          intro h; have := huniq1 v hv h; subst this; omega
        simp [this]
      rw [hs0, hs1, add_zero]
    · have hs0 : ∑ v ∈ Finset.range nb, (if o0 v = e then f e else 0) = 0 := by
        apply Finset.sum_eq_zero; intro v hv
        have : o0 v ≠ e := by
          intro h; have := huniq0 v hv h; subst this; omega
        simp [this]
      have hs1 : ∑ v ∈ Finset.range nb, (if o1 v = e then f e else 0) = f e := by
        rw [Finset.sum_eq_single v0]
        · simp [he1.symm]
        · intro v hv hne; have hno : o1 v ≠ e := fun h => hne (huniq1 v hv h); simp [hno]
        · intro h; exact absurd (Finset.mem_range.mpr hv0) h
      rw [hs0, hs1, zero_add]
  rw [Finset.sum_congr rfl hpart, Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v hv
    have hv' := Finset.mem_range.mp hv
    rcases ho v hv' with ⟨hlt, ho1lt, _, _, _⟩
    rw [Finset.sum_eq_single (o0 v)]
    · simp
    · intro e _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v hv
    have hv' := Finset.mem_range.mp hv
    rcases ho v hv' with ⟨_, ho1lt, _, _, _⟩
    rw [Finset.sum_eq_single (o1 v)]
    · simp
    · intro e _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_range.mpr ho1lt) h

lemma rk_strict_mono (c : ℕ → ℕ) {u v : ℕ} (huv : u < v) (hcu : c u ≠ 0) :
    ((Finset.range u).filter (fun z => c z ≠ 0)).card <
    ((Finset.range v).filter (fun z => c z ≠ 0)).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_range] at hz ⊢
    exact ⟨by omega, hz.2⟩
  · intro heq
    have hmem : u ∈ (Finset.range v).filter (fun z => c z ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr huv, hcu⟩
    rw [← heq] at hmem
    simp at hmem

lemma exists_flow (nb : ℕ) (hn : 0 < nb) (tl hd o0 o1 i0 i1 c : ℕ → ℕ)
    (he_b : ∀ e < 2 * nb, tl e < nb ∧ hd e < nb)
    (ho : ∀ v < nb, o0 v < o1 v ∧ o1 v < 2 * nb ∧ tl (o0 v) = v ∧ tl (o1 v) = v ∧
      ∀ e < 2 * nb, tl e = v → e = o0 v ∨ e = o1 v)
    (hi : ∀ v < nb, i0 v < i1 v ∧ i1 v < 2 * nb ∧ hd (i0 v) = v ∧ hd (i1 v) = v ∧
      ∀ e < 2 * nb, hd e = v → e = i0 v ∨ e = i1 v)
    (hconn : ∀ X : ℕ → Bool, (∀ e < 2 * nb, X (tl e) = X (hd e)) → ∀ v < nb, X v = X 0)
    (hsum0 : (∑ v ∈ Finset.range nb, c v) % 3 = 0) :
    ∃ x : ℕ → ZMod 3, ∀ v < nb,
      x (o0 v) + x (o1 v) - x (i0 v) - x (i1 v) = (c v : ZMod 3) := by
  let Step : ℕ → ℕ → Prop := fun a b =>
    ∃ e < 2 * nb, (tl e = a ∧ hd e = b) ∨ (hd e = a ∧ tl e = b)
  letI : DecidablePred (fun v : ℕ => Relation.ReflTransGen Step 0 v) := Classical.decPred _
  have hreach_all : ∀ v < nb, Relation.ReflTransGen Step 0 v := by
    let X : ℕ → Bool := fun v => decide (Relation.ReflTransGen Step 0 v)
    have hX : ∀ e < 2 * nb, X (tl e) = X (hd e) := by
      intro e he
      apply Bool.eq_iff_iff.mpr
      simp only [X, decide_eq_true_eq]
      exact ⟨fun h => Relation.ReflTransGen.tail h ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩,
             fun h => Relation.ReflTransGen.tail h ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩⟩
    intro v hv
    have hXv := hconn X hX v hv
    have hX0 : X 0 = true := decide_eq_true Relation.ReflTransGen.refl
    rw [hX0] at hXv
    exact of_decide_eq_true hXv
  have hpair_flow : ∀ (u v : ℕ) (d : ZMod 3), Relation.ReflTransGen Step u v →
      ∃ f : ℕ → ZMod 3, ∀ w < nb,
        f (o0 w) + f (o1 w) - f (i0 w) - f (i1 w) = (if w = u then -d else 0) + (if w = v then d else 0) := by
    intro u v d hr
    induction hr with
    | refl =>
      refine ⟨fun _ => 0, fun w _ => ?_⟩
      by_cases hw : w = u <;> simp [hw]
    | tail hprev hab ih =>
      rename_i a b
      clear hprev
      rcases ih with ⟨f, hf⟩
      rcases hab with ⟨e, he, ⟨htl, hhd⟩ | ⟨hhd, htl⟩⟩
      · let f' : ℕ → ZMod 3 := fun e' => f e' + if e' = e then -d else 0
        refine ⟨f', fun w hw => ?_⟩
        rcases ho w hw with ⟨holt, _, hto0, hto1, hallo⟩
        rcases hi w hw with ⟨hilt, _, hhi0, hhi1, halli⟩
        have ho_val : (if o0 w = e then (-d : ZMod 3) else 0) + (if o1 w = e then -d else 0) =
            if w = a then -d else 0 := by
          by_cases hwa : w = a
          · subst hwa
            rcases hallo e he htl with h0 | h1
            · have hne : o1 w ≠ e := by omega
              simp [h0.symm, hne]
            · have hne : o0 w ≠ e := by omega
              simp [h1.symm, hne]
          · have h0 : o0 w ≠ e := fun h => hwa (by rw [← hto0, h, htl])
            have h1 : o1 w ≠ e := fun h => hwa (by rw [← hto1, h, htl])
            simp [hwa, h0, h1]
        have hi_val : (if i0 w = e then (-d : ZMod 3) else 0) + (if i1 w = e then -d else 0) =
            if w = b then -d else 0 := by
          by_cases hwb : w = b
          · subst hwb
            rcases halli e he hhd with h0 | h1
            · have hne : i1 w ≠ e := by omega
              simp [h0.symm, hne]
            · have hne : i0 w ≠ e := by omega
              simp [h1.symm, hne]
          · have h0 : i0 w ≠ e := fun h => hwb (by rw [← hhi0, h, hhd])
            have h1 : i1 w ≠ e := fun h => hwb (by rw [← hhi1, h, hhd])
            simp [hwb, h0, h1]
        have hcalc : f' (o0 w) + f' (o1 w) - f' (i0 w) - f' (i1 w) =
            (f (o0 w) + f (o1 w) - f (i0 w) - f (i1 w)) +
            ((if o0 w = e then -d else 0) + (if o1 w = e then -d else 0)) -
            ((if i0 w = e then -d else 0) + (if i1 w = e then -d else 0)) := by
          dsimp only [f']; ring
        rw [hcalc, hf w hw, ho_val, hi_val]
        split_ifs <;> ring
      · let f' : ℕ → ZMod 3 := fun e' => f e' + if e' = e then d else 0
        refine ⟨f', fun w hw => ?_⟩
        rcases ho w hw with ⟨holt, _, hto0, hto1, hallo⟩
        rcases hi w hw with ⟨hilt, _, hhi0, hhi1, halli⟩
        have ho_val : (if o0 w = e then (d : ZMod 3) else 0) + (if o1 w = e then d else 0) =
            if w = b then d else 0 := by
          by_cases hwb : w = b
          · subst hwb
            rcases hallo e he htl with h0 | h1
            · have hne : o1 w ≠ e := by omega
              simp [h0.symm, hne]
            · have hne : o0 w ≠ e := by omega
              simp [h1.symm, hne]
          · have h0 : o0 w ≠ e := fun h => hwb (by rw [← hto0, h, htl])
            have h1 : o1 w ≠ e := fun h => hwb (by rw [← hto1, h, htl])
            simp [hwb, h0, h1]
        have hi_val : (if i0 w = e then (d : ZMod 3) else 0) + (if i1 w = e then d else 0) =
            if w = a then d else 0 := by
          by_cases hwa : w = a
          · subst hwa
            rcases halli e he hhd with h0 | h1
            · have hne : i1 w ≠ e := by omega
              simp [h0.symm, hne]
            · have hne : i0 w ≠ e := by omega
              simp [h1.symm, hne]
          · have h0 : i0 w ≠ e := fun h => hwa (by rw [← hhi0, h, hhd])
            have h1 : i1 w ≠ e := fun h => hwa (by rw [← hhi1, h, hhd])
            simp [hwa, h0, h1]
        have hcalc : f' (o0 w) + f' (o1 w) - f' (i0 w) - f' (i1 w) =
            (f (o0 w) + f (o1 w) - f (i0 w) - f (i1 w)) +
            ((if o0 w = e then d else 0) + (if o1 w = e then d else 0)) -
            ((if i0 w = e then d else 0) + (if i1 w = e then d else 0)) := by
          dsimp only [f']; ring
        rw [hcalc, hf w hw, ho_val, hi_val]
        split_ifs <;> ring
  have hex_v : ∀ v : ℕ, v < nb → ∃ f : ℕ → ZMod 3, ∀ w < nb,
      f (o0 w) + f (o1 w) - f (i0 w) - f (i1 w) =
        (if w = 0 then -(c v : ZMod 3) else 0) + (if w = v then (c v : ZMod 3) else 0) :=
    fun v hv => hpair_flow 0 v (c v : ZMod 3) (hreach_all v hv)
  let fv : ℕ → ℕ → ZMod 3 := fun v =>
    if hv : v < nb then (hex_v v hv).choose else fun _ => 0
  let x : ℕ → ZMod 3 := fun e => ∑ v ∈ Finset.range nb, fv v e
  refine ⟨x, fun w hw => ?_⟩
  have hsum_w : x (o0 w) + x (o1 w) - x (i0 w) - x (i1 w) =
      ∑ v ∈ Finset.range nb, (fv v (o0 w) + fv v (o1 w) - fv v (i0 w) - fv v (i1 w)) := by
    dsimp only [x]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsum_w]
  have hcongr : ∑ v ∈ Finset.range nb, (fv v (o0 w) + fv v (o1 w) - fv v (i0 w) - fv v (i1 w)) =
      ∑ v ∈ Finset.range nb, ((if w = 0 then -(c v : ZMod 3) else 0) + (if w = v then (c v : ZMod 3) else 0)) := by
    apply Finset.sum_congr rfl
    intro v hv
    have hv' := Finset.mem_range.mp hv
    simp only [fv, dif_pos hv']
    exact (hex_v v hv').choose_spec w hw
  rw [hcongr, Finset.sum_add_distrib]
  have h2 : ∑ v ∈ Finset.range nb, (if w = v then (c v : ZMod 3) else 0) = (c w : ZMod 3) := by
    rw [Finset.sum_eq_single w]
    · simp
    · intro v _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_range.mpr hw) h
  have h1 : ∑ v ∈ Finset.range nb, (if w = 0 then -(c v : ZMod 3) else 0) = 0 := by
    by_cases hw0 : w = 0
    · simp only [hw0, ↓reduceIte, Finset.sum_neg_distrib]
      have hcast : (∑ v ∈ Finset.range nb, (c v : ZMod 3)) = (((∑ v ∈ Finset.range nb, c v) : ℕ) : ZMod 3) := by
        push_cast; rfl
      rw [hcast, (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hsum0), neg_zero]
    · simp [hw0]
  rw [h1, h2, zero_add]

end PEqualNP.Outside.L_lib_25569_aux

theorem PEqualNP.Outside.L_lib_25569 : ∀ (nb : ℕ) (tl hd o0 o1 i0 i1 c : ℕ → ℕ),
  (∀ e : ℕ, e < 2 * nb → tl e < nb ∧ hd e < nb) →
  (∀ v : ℕ, v < nb → o0 v < o1 v ∧ o1 v < 2 * nb ∧ tl (o0 v) = v ∧ tl (o1 v) = v ∧
    ∀ e : ℕ, e < 2 * nb → tl e = v → e = o0 v ∨ e = o1 v) →
  (∀ v : ℕ, v < nb → i0 v < i1 v ∧ i1 v < 2 * nb ∧ hd (i0 v) = v ∧ hd (i1 v) = v ∧
    ∀ e : ℕ, e < 2 * nb → hd e = v → e = i0 v ∨ e = i1 v) →
  (∀ X : ℕ → Bool, (∀ e : ℕ, e < 2 * nb → X (tl e) = X (hd e)) → ∀ v : ℕ, v < nb → X v = X 0) →
  (∀ v : ℕ, v < nb → c v < 3) →
  let gad : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun x y z e1 e2 e3 e4 p q =>
    (p = y ∧ q = e1) ∨ (p = z ∧ q = e1) ∨ (p = x ∧ q = e2) ∨ (p = z ∧ q = e2) ∨
    (p = x ∧ q = e3) ∨ (p = y ∧ q = e3) ∨ (p = x ∧ q = e4) ∨ (p = y ∧ q = e4) ∨
    (p = e1 ∧ q = e2) ∨ (p = e1 ∧ q = e4) ∨ (p = e2 ∧ q = e3)
  let rk : ℕ → ℕ := fun v => ((Finset.range v).filter (fun u => c u ≠ 0)).card
  let t0 : ℕ := 11 * nb + 10 * rk nb
  let w : ℕ → ℕ := fun v => 2 * nb + 9 * v
  let S : ℕ → ℕ := fun v => 11 * nb + 10 * rk v
  let E : ℕ → ℕ → Prop := fun p q =>
    (p = t0 ∧ q = t0 + 1) ∨
    ∃ v : ℕ, v < nb ∧
      (gad (o0 v) (o1 v) (w v) (w v + 1) (w v + 2) (w v + 3) (w v + 4) p q ∨
       (c v = 0 ∧ gad (i0 v) (i1 v) (w v) (w v + 5) (w v + 6) (w v + 7) (w v + 8) p q) ∨
       (c v ≠ 0 ∧
         (gad (S v) (i1 v) (w v) (w v + 5) (w v + 6) (w v + 7) (w v + 8) p q ∨
          gad (S v) (if c v = 1 then t0 else t0 + 1) (S v + 1) (S v + 2) (S v + 3) (S v + 4) (S v + 5) p q ∨
          gad (i0 v) (if c v = 1 then t0 + 1 else t0) (S v + 1) (S v + 6) (S v + 7) (S v + 8) (S v + 9) p q)));
  ((∃ col : ℕ → Fin 3, ∀ p q : ℕ, E p q → col p ≠ col q) ↔ (∑ v ∈ Finset.range nb, c v) % 3 = 0) := by
  intro nb tl hd o0 o1 i0 i1 c he_b ho hi hconn hc
  open PEqualNP.Outside.L_lib_25569_aux in
  dsimp only
  let rk : ℕ → ℕ := fun v => ((Finset.range v).filter (fun u => c u ≠ 0)).card
  let t0 : ℕ := 11 * nb + 10 * rk nb
  let w : ℕ → ℕ := fun v => 2 * nb + 9 * v
  let S : ℕ → ℕ := fun v => 11 * nb + 10 * rk v
  constructor
  · rintro ⟨col, hcol⟩
    let colZ : ℕ → ZMod 3 := fun p => col p
    have hgad : ∀ x y z e1 e2 e3 e4,
        (∀ p q, gadProp x y z e1 e2 e3 e4 p q → col p ≠ col q) →
        colZ x + colZ y + colZ z = 0 := by
      intro x y z e1 e2 e3 e4 h
      exact gad_sound (h y e1 (by simp [gadProp])) (h z e1 (by simp [gadProp]))
        (h x e2 (by simp [gadProp])) (h z e2 (by simp [gadProp]))
        (h x e3 (by simp [gadProp])) (h y e3 (by simp [gadProp]))
        (h x e4 (by simp [gadProp])) (h y e4 (by simp [gadProp]))
        (h e1 e2 (by simp [gadProp])) (h e1 e4 (by simp [gadProp]))
        (h e2 e3 (by simp [gadProp]))
    have hveq : ∀ v ∈ Finset.range nb,
        (colZ (o0 v) + colZ (o1 v)) - (colZ (i0 v) + colZ (i1 v)) =
          (c v : ZMod 3) * (colZ (t0 + 1) - colZ t0) := by
      intro v hv
      have hv' := Finset.mem_range.mp hv
      have hout_g : colZ (o0 v) + colZ (o1 v) + colZ (w v) = 0 :=
        hgad _ _ _ _ _ _ _ (fun p q hpq => hcol p q (Or.inr ⟨v, hv', Or.inl hpq⟩))
      by_cases hcv : c v = 0
      · have hin_g : colZ (i0 v) + colZ (i1 v) + colZ (w v) = 0 :=
          hgad _ _ _ _ _ _ _ (fun p q hpq => hcol p q (Or.inr ⟨v, hv', Or.inr (Or.inl ⟨hcv, hpq⟩)⟩))
        rw [hcv]; simp only [Nat.cast_zero, zero_mul]
        linear_combination hout_g - hin_g
      · have hg1 : colZ (S v) + colZ (i1 v) + colZ (w v) = 0 :=
          hgad _ _ _ _ _ _ _ (fun p q hpq => hcol p q (Or.inr ⟨v, hv', Or.inr (Or.inr ⟨hcv, Or.inl hpq⟩)⟩))
        have hg2 : colZ (S v) + colZ (if c v = 1 then t0 else t0 + 1) + colZ (S v + 1) = 0 :=
          hgad _ _ _ _ _ _ _ (fun p q hpq => hcol p q (Or.inr ⟨v, hv', Or.inr (Or.inr ⟨hcv, Or.inr (Or.inl hpq)⟩)⟩))
        have hg3 : colZ (i0 v) + colZ (if c v = 1 then t0 + 1 else t0) + colZ (S v + 1) = 0 :=
          hgad _ _ _ _ _ _ _ (fun p q hpq => hcol p q (Or.inr ⟨v, hv', Or.inr (Or.inr ⟨hcv, Or.inr (Or.inr hpq)⟩)⟩))
        have hc12 : c v = 1 ∨ c v = 2 := by have := hc v hv'; omega
        rcases hc12 with hc1 | hc2
        · rw [hc1] at hg2 hg3 ⊢
          simp only [↓reduceIte, Nat.cast_one, one_mul] at hg2 hg3 ⊢
          linear_combination hout_g - hg1 + hg2 - hg3
        · rw [hc2] at hg2 hg3 ⊢
          simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hg2 hg3
          have h2eq : (2 : ZMod 3) = -1 := by decide
          rw [Nat.cast_ofNat, h2eq]
          linear_combination hout_g - hg1 + hg2 - hg3
    have hsum_lhs : ∑ v ∈ Finset.range nb, ((colZ (o0 v) + colZ (o1 v)) - (colZ (i0 v) + colZ (i1 v))) = 0 := by
      rw [Finset.sum_sub_distrib,
          sum_out_eq_sum_edges nb tl o0 o1 (fun e he => (he_b e he).1) ho colZ,
          sum_out_eq_sum_edges nb hd i0 i1 (fun e he => (he_b e he).2) hi colZ,
          sub_self]
    have hsum_rhs : (∑ v ∈ Finset.range nb, (c v : ZMod 3)) * (colZ (t0 + 1) - colZ t0) = 0 := by
      rw [Finset.sum_mul, ← Finset.sum_congr rfl hveq, hsum_lhs]
    have hne : colZ (t0 + 1) - colZ t0 ≠ 0 := by
      intro h0
      have heq : colZ t0 = colZ (t0 + 1) := (sub_eq_zero.mp h0).symm
      exact hcol t0 (t0 + 1) (Or.inl ⟨rfl, rfl⟩) heq
    have hzero : (∑ v ∈ Finset.range nb, (c v : ZMod 3)) = 0 := by
      rcases mul_eq_zero.mp hsum_rhs with h | h
      · exact h
      · exact absurd h hne
    have hcast : (((∑ v ∈ Finset.range nb, c v) : ℕ) : ZMod 3) = 0 := by
      simpa using hzero
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hcast)
  · intro hsum0
    by_cases hnb0 : nb = 0
    · subst hnb0
      refine ⟨fun p => if p = 0 then 0 else 1, ?_⟩
      intro p q hpq
      rcases hpq with ⟨rfl, rfl⟩ | ⟨v, hv, _⟩
      · simp [t0, rk]
      · omega
    · have hnb_pos : 0 < nb := Nat.pos_of_ne_zero hnb0
      rcases exists_flow nb hnb_pos tl hd o0 o1 i0 i1 c he_b ho hi hconn hsum0 with ⟨x, hx⟩
      classical
      let cZ : ℕ → ZMod 3 := fun v => (c v : ZMod 3)
      let wCol : ℕ → ZMod 3 := fun v => -(x (o0 v) + x (o1 v))
      let sCol : ℕ → ZMod 3 := fun v => x (i0 v) + cZ v
      let taCol : ℕ → ZMod 3 := fun v => if c v = 1 then 0 else 1
      let tbCol : ℕ → ZMod 3 := fun v => if c v = 1 then 1 else 0
      let s1Col : ℕ → ZMod 3 := fun v => -(sCol v + taCol v)
      let colZ : ℕ → ZMod 3 := fun p =>
        if p < 2 * nb then x p
        else if p < 11 * nb then
          let v := (p - 2 * nb) / 9
          let k := (p - 2 * nb) % 9
          if k = 0 then wCol v
          else if k = 1 then g1 (x (o0 v)) (x (o1 v)) (wCol v)
          else if k = 2 then g2 (x (o0 v)) (x (o1 v)) (wCol v)
          else if k = 3 then g3 (x (o0 v)) (x (o1 v)) (wCol v)
          else if k = 4 then g4 (x (o0 v)) (x (o1 v)) (wCol v)
          else
            let a := if c v = 0 then x (i0 v) else sCol v
            if k = 5 then g1 a (x (i1 v)) (wCol v)
            else if k = 6 then g2 a (x (i1 v)) (wCol v)
            else if k = 7 then g3 a (x (i1 v)) (wCol v)
            else g4 a (x (i1 v)) (wCol v)
        else if p < t0 then
          let r := (p - 11 * nb) / 10
          let k := (p - 11 * nb) % 10
          if h : ∃ v < nb, c v ≠ 0 ∧ rk v = r then
            let v := h.choose
            if k = 0 then sCol v
            else if k = 1 then s1Col v
            else if k = 2 then g1 (sCol v) (taCol v) (s1Col v)
            else if k = 3 then g2 (sCol v) (taCol v) (s1Col v)
            else if k = 4 then g3 (sCol v) (taCol v) (s1Col v)
            else if k = 5 then g4 (sCol v) (taCol v) (s1Col v)
            else if k = 6 then g1 (x (i0 v)) (tbCol v) (s1Col v)
            else if k = 7 then g2 (x (i0 v)) (tbCol v) (s1Col v)
            else if k = 8 then g3 (x (i0 v)) (tbCol v) (s1Col v)
            else g4 (x (i0 v)) (tbCol v) (s1Col v)
          else 0
        else if p = t0 then 0
        else 1
      have hcol_e : ∀ e < 2 * nb, colZ e = x e := fun e he => by simp [colZ, he]
      have hcol_t0 : colZ t0 = 0 := by
        have h1 : ¬ (t0 < 2 * nb) := by dsimp only [t0]; omega
        have h2 : ¬ (t0 < 11 * nb) := by dsimp only [t0]; omega
        simp [colZ, h1, h2]
      have hcol_t1 : colZ (t0 + 1) = 1 := by
        have h1 : ¬ (t0 + 1 < 2 * nb) := by dsimp only [t0]; omega
        have h2 : ¬ (t0 + 1 < 11 * nb) := by dsimp only [t0]; omega
        have h3 : ¬ (t0 + 1 < t0) := by omega
        have h4 : t0 + 1 ≠ t0 := by omega
        simp [colZ, h1, h2, h3, h4]
      have hcol_w : ∀ v < nb, ∀ k < 9,
          colZ (w v + k) =
            if k = 0 then wCol v
            else if k = 1 then g1 (x (o0 v)) (x (o1 v)) (wCol v)
            else if k = 2 then g2 (x (o0 v)) (x (o1 v)) (wCol v)
            else if k = 3 then g3 (x (o0 v)) (x (o1 v)) (wCol v)
            else if k = 4 then g4 (x (o0 v)) (x (o1 v)) (wCol v)
            else
              let a := if c v = 0 then x (i0 v) else sCol v
              if k = 5 then g1 a (x (i1 v)) (wCol v)
              else if k = 6 then g2 a (x (i1 v)) (wCol v)
              else if k = 7 then g3 a (x (i1 v)) (wCol v)
              else g4 a (x (i1 v)) (wCol v) := by
        intro v hv k hk
        have h1 : ¬ (w v + k < 2 * nb) := by dsimp only [w]; omega
        have h2 : w v + k < 11 * nb := by dsimp only [w]; omega
        have hdiv : (w v + k - 2 * nb) / 9 = v := by dsimp only [w]; omega
        have hmod : (w v + k - 2 * nb) % 9 = k := by dsimp only [w]; omega
        simp only [colZ, if_neg h1, if_pos h2, hdiv, hmod]
      have hcol_S : ∀ v < nb, c v ≠ 0 → ∀ k < 10,
          colZ (S v + k) =
            if k = 0 then sCol v
            else if k = 1 then s1Col v
            else if k = 2 then g1 (sCol v) (taCol v) (s1Col v)
            else if k = 3 then g2 (sCol v) (taCol v) (s1Col v)
            else if k = 4 then g3 (sCol v) (taCol v) (s1Col v)
            else if k = 5 then g4 (sCol v) (taCol v) (s1Col v)
            else if k = 6 then g1 (x (i0 v)) (tbCol v) (s1Col v)
            else if k = 7 then g2 (x (i0 v)) (tbCol v) (s1Col v)
            else if k = 8 then g3 (x (i0 v)) (tbCol v) (s1Col v)
            else g4 (x (i0 v)) (tbCol v) (s1Col v) := by
        intro v hv hcv k hk
        have hrk_lt : rk v < rk nb := rk_strict_mono c hv hcv
        have h1 : ¬ (S v + k < 2 * nb) := by dsimp only [S]; omega
        have h2 : ¬ (S v + k < 11 * nb) := by dsimp only [S]; omega
        have h3 : S v + k < t0 := by dsimp only [S, t0]; omega
        have hdiv : (S v + k - 11 * nb) / 10 = rk v := by dsimp only [S]; omega
        have hmod : (S v + k - 11 * nb) % 10 = k := by dsimp only [S]; omega
        have hex : ∃ u < nb, c u ≠ 0 ∧ rk u = rk v := ⟨v, hv, hcv, rfl⟩
        have hchoose_eq : hex.choose = v := by
          rcases hex.choose_spec with ⟨hu_lt, hcu, hrk_eq⟩
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hlt' : rk hex.choose < rk v := rk_strict_mono c hlt hcu
            omega
          · have hlt' : rk v < rk hex.choose := rk_strict_mono c hgt hcv
            omega
        simp only [colZ, if_neg h1, if_neg h2, if_pos h3, hdiv, hmod, dif_pos hex, hchoose_eq]
      refine ⟨fun p => colZ p, ?_⟩
      intro p q hpq
      rcases hpq with ⟨rfl, rfl⟩ | ⟨v, hv, hg⟩
      · change colZ t0 ≠ colZ (t0 + 1)
        rw [hcol_t0, hcol_t1]; decide
      · have ho0_lt : o0 v < 2 * nb := by have := (ho v hv).1; have := (ho v hv).2.1; omega
        have ho1_lt : o1 v < 2 * nb := (ho v hv).2.1
        have hi0_lt : i0 v < 2 * nb := by have := (hi v hv).1; have := (hi v hv).2.1; omega
        have hi1_lt : i1 v < 2 * nb := (hi v hv).2.1
        have hw0 : colZ (w v) = wCol v := by simpa using hcol_w v hv 0 (by omega)
        rcases hg with hg | ⟨hcv0, hg⟩ | ⟨hcv, hg | hg | hg⟩
        · apply gad_color_check (col := colZ) (hpq := hg)
          · rw [hcol_e _ ho0_lt, hcol_e _ ho1_lt, hw0]; dsimp only [wCol]; ring
          · rw [hcol_w v hv 1 (by omega), hcol_e _ ho0_lt, hcol_e _ ho1_lt, hw0]; rfl
          · rw [hcol_w v hv 2 (by omega), hcol_e _ ho0_lt, hcol_e _ ho1_lt, hw0]; rfl
          · rw [hcol_w v hv 3 (by omega), hcol_e _ ho0_lt, hcol_e _ ho1_lt, hw0]; rfl
          · rw [hcol_w v hv 4 (by omega), hcol_e _ ho0_lt, hcol_e _ ho1_lt, hw0]; rfl
        · apply gad_color_check (col := colZ) (hpq := hg)
          · rw [hcol_e _ hi0_lt, hcol_e _ hi1_lt, hw0]
            have hxv := hx v hv; rw [hcv0] at hxv; simp only [Nat.cast_zero] at hxv
            dsimp only [wCol]; linear_combination -hxv
          · rw [hcol_w v hv 5 (by omega), hcol_e _ hi0_lt, hcol_e _ hi1_lt, hw0]; simp [hcv0]
          · rw [hcol_w v hv 6 (by omega), hcol_e _ hi0_lt, hcol_e _ hi1_lt, hw0]; simp [hcv0]
          · rw [hcol_w v hv 7 (by omega), hcol_e _ hi0_lt, hcol_e _ hi1_lt, hw0]; simp [hcv0]
          · rw [hcol_w v hv 8 (by omega), hcol_e _ hi0_lt, hcol_e _ hi1_lt, hw0]; simp [hcv0]
        · have hS0 : colZ (S v) = sCol v := by simpa using hcol_S v hv hcv 0 (by omega)
          apply gad_color_check (col := colZ) (hpq := hg)
          · rw [hS0, hcol_e _ hi1_lt, hw0]
            have hxv := hx v hv
            dsimp only [sCol, cZ, wCol]; linear_combination -hxv
          · rw [hcol_w v hv 5 (by omega), hS0, hcol_e _ hi1_lt, hw0]; simp [hcv]
          · rw [hcol_w v hv 6 (by omega), hS0, hcol_e _ hi1_lt, hw0]; simp [hcv]
          · rw [hcol_w v hv 7 (by omega), hS0, hcol_e _ hi1_lt, hw0]; simp [hcv]
          · rw [hcol_w v hv 8 (by omega), hS0, hcol_e _ hi1_lt, hw0]; simp [hcv]
        · have hS0 : colZ (S v) = sCol v := by simpa using hcol_S v hv hcv 0 (by omega)
          have hS1 : colZ (S v + 1) = s1Col v := by simpa using hcol_S v hv hcv 1 (by omega)
          have hta : colZ (if c v = 1 then t0 else t0 + 1) = taCol v := by
            by_cases h1 : c v = 1 <;> simp [h1, hcol_t0, hcol_t1, taCol]
          apply gad_color_check (col := colZ) (hpq := hg)
          · rw [hS0, hta, hS1]; dsimp only [s1Col]; ring
          · rw [hcol_S v hv hcv 2 (by omega), hS0, hta, hS1]; rfl
          · rw [hcol_S v hv hcv 3 (by omega), hS0, hta, hS1]; rfl
          · rw [hcol_S v hv hcv 4 (by omega), hS0, hta, hS1]; rfl
          · rw [hcol_S v hv hcv 5 (by omega), hS0, hta, hS1]; rfl
        · have hS1 : colZ (S v + 1) = s1Col v := by simpa using hcol_S v hv hcv 1 (by omega)
          have htb : colZ (if c v = 1 then t0 + 1 else t0) = tbCol v := by
            by_cases h1 : c v = 1 <;> simp [h1, hcol_t0, hcol_t1, tbCol]
          apply gad_color_check (col := colZ) (hpq := hg)
          · rw [hcol_e _ hi0_lt, htb, hS1]
            dsimp only [s1Col, sCol, taCol, tbCol, cZ]
            have hc12 : c v = 1 ∨ c v = 2 := by have := hc v hv; omega
            rcases hc12 with hc1 | hc2
            · rw [hc1]; simp
            · rw [hc2]; simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Nat.cast_ofNat]
              have h3 : (3 : ZMod 3) = 0 := by decide
              linear_combination -h3
          · rw [hcol_S v hv hcv 6 (by omega), hcol_e _ hi0_lt, htb, hS1]; rfl
          · rw [hcol_S v hv hcv 7 (by omega), hcol_e _ hi0_lt, htb, hS1]; rfl
          · rw [hcol_S v hv hcv 8 (by omega), hcol_e _ hi0_lt, htb, hS1]; rfl
          · rw [hcol_S v hv hcv 9 (by omega), hcol_e _ hi0_lt, htb, hS1]; rfl
