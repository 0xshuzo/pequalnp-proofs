import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_745_aux

open Finset

theorem testBit_uniq {a b k : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k)
    (h : ∀ i < k, a.testBit i = b.testBit i) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · exact h i hi
  · have hk : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha hk),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb hk)]

noncomputable def decN (len : ℕ) (f : ℕ → Bool) : ℕ :=
  if h : ∃ a, a < 2 ^ len ∧ ∀ i < len, a.testBit i = f i then Classical.choose h else 0

theorem decN_eq {a len : ℕ} (ha : a < 2 ^ len) (f : ℕ → Bool)
    (hf : ∀ i < len, a.testBit i = f i) : decN len f = a := by
  have h : ∃ a, a < 2 ^ len ∧ ∀ i < len, a.testBit i = f i := ⟨a, ha, hf⟩
  unfold decN
  rw [dif_pos h]
  obtain ⟨h1, h2⟩ := Classical.choose_spec h
  exact testBit_uniq h1 ha (fun i hi => (h2 i hi).trans (hf i hi).symm)

noncomputable def wf {d : ℕ} (w : Fin d → Bool) (i : ℕ) : Bool :=
  if h : i < d then w ⟨i, h⟩ else false

theorem wf_eq (F : ℕ → Bool) {d : ℕ} (i : ℕ) (hi : i < d) :
    wf (fun t : Fin d => F t.val) i = F i := by
  simp [wf, hi]

noncomputable def outN (k1 k2 : ℕ) (f : ℕ → Bool) : ℕ :=
  if f k1 then decN k2 (fun i => f (k1 + 1 + i)) else decN k2 (fun i => f (k1 + 1 + k2 + i))

noncomputable def oF {n : ℕ} (hn : 1 ≤ n) (k1 k2 : ℕ) {d : ℕ} (w : Fin d → Bool) : Fin n :=
  ⟨outN k1 k2 (wf w) % n, Nat.mod_lt _ hn⟩

section
variable {n M : ℕ} (cl : Fin M → Finset (Fin n × Bool))

noncomputable def bB (y : Finset (Fin n)) : ℕ :=
  if h : ∃ b : Fin M, ∀ p ∈ cl b, ¬ (p.1 ∈ y ↔ p.2 = true) then (Classical.choose h).val else 0

noncomputable def Pm (m : ℕ) : Finset (Fin n) :=
  if h : m < M then Finset.univ.filter (fun v => (v, true) ∈ cl ⟨m, h⟩) else ∅

noncomputable def Nm (m : ℕ) : Finset (Fin n) :=
  if h : m < M then Finset.univ.filter (fun v => (v, false) ∈ cl ⟨m, h⟩) else ∅

noncomputable def cA (x : Finset (Fin n)) (m : ℕ) : Bool := decide ((x ∩ Pm cl m).Nonempty)

noncomputable def e1 (x : Finset (Fin n)) (m : ℕ) : ℕ :=
  if h : (x ∩ Pm cl m).Nonempty then ((x ∩ Pm cl m).min' h).val else 0

noncomputable def sB (y : Finset (Fin n)) (m : ℕ) : ℕ := (∑ v ∈ y \ Nm cl m, v.val) % n

noncomputable def e2 (x : Finset (Fin n)) (m r : ℕ) : ℕ := ((∑ v ∈ x \ Nm cl m, v.val) - r) % n

noncomputable def T (k1 k2 : ℕ) (x y : Finset (Fin n)) (t : ℕ) : Bool :=
  if t < k1 then (bB cl y).testBit t
  else if t = k1 then cA cl x (bB cl y)
  else if t < k1 + 1 + k2 then
    (if cA cl x (bB cl y) then (e1 cl x (bB cl y)).testBit (t - (k1 + 1))
      else (sB cl y (bB cl y)).testBit (t - (k1 + 1)))
  else if cA cl x (bB cl y) then false
    else (e2 cl x (bB cl y) (sB cl y (bB cl y))).testBit (t - (k1 + 1 + k2))

theorem T_lt (k1 k2 : ℕ) (x y : Finset (Fin n)) (t : ℕ) (h : t < k1) :
    T cl k1 k2 x y t = (bB cl y).testBit t := by
  unfold T; rw [if_pos h]

theorem T_k1 (k1 k2 : ℕ) (x y : Finset (Fin n)) :
    T cl k1 k2 x y k1 = cA cl x (bB cl y) := by
  unfold T; rw [if_neg (lt_irrefl k1), if_pos rfl]

theorem T_mid (k1 k2 : ℕ) (x y : Finset (Fin n)) (t : ℕ) (h1 : k1 < t) (h2 : t < k1 + 1 + k2) :
    T cl k1 k2 x y t = (if cA cl x (bB cl y) then (e1 cl x (bB cl y)).testBit (t - (k1 + 1))
      else (sB cl y (bB cl y)).testBit (t - (k1 + 1))) := by
  have a : ¬ t < k1 := by omega
  have b : ¬ t = k1 := by omega
  unfold T; rw [if_neg a, if_neg b, if_pos h2]

theorem T_last (k1 k2 : ℕ) (x y : Finset (Fin n)) (t : ℕ) (h : k1 + 1 + k2 ≤ t) :
    T cl k1 k2 x y t = (if cA cl x (bB cl y) then false
      else (e2 cl x (bB cl y) (sB cl y (bB cl y))).testBit (t - (k1 + 1 + k2))) := by
  have a : ¬ t < k1 := by omega
  have b : ¬ t = k1 := by omega
  have c : ¬ t < k1 + 1 + k2 := by omega
  unfold T; rw [if_neg a, if_neg b, if_neg c]

theorem bB_lt {k1 : ℕ} (hk1 : M ≤ 2 ^ k1) (y : Finset (Fin n)) : bB cl y < 2 ^ k1 := by
  unfold bB
  split_ifs with h
  · exact lt_of_lt_of_le (Classical.choose h).isLt hk1
  · positivity

theorem bB_spec (y : Finset (Fin n)) (hy : ¬ ∀ b : Fin M, ∃ p ∈ cl b, (p.1 ∈ y ↔ p.2 = true)) :
    ∃ hm : bB cl y < M, ∀ p ∈ cl ⟨bB cl y, hm⟩, ¬ (p.1 ∈ y ↔ p.2 = true) := by
  have h : ∃ b : Fin M, ∀ p ∈ cl b, ¬ (p.1 ∈ y ↔ p.2 = true) := by
    by_contra hc
    apply hy
    intro b
    by_contra hb
    exact hc ⟨b, fun p hp hq => hb ⟨p, hp, hq⟩⟩
  have e : bB cl y = (Classical.choose h).val := by unfold bB; rw [dif_pos h]
  have hm : bB cl y < M := by rw [e]; exact (Classical.choose h).isLt
  refine ⟨hm, ?_⟩
  have h2 : (⟨bB cl y, hm⟩ : Fin M) = Classical.choose h := Fin.ext e
  rw [h2]
  exact Classical.choose_spec h

end

theorem agree {d : ℕ} (F G : ℕ → Bool) (t : Fin d) (w : Fin d → Bool)
    (h1 : ∀ u < t, F u.val = w u) (h2 : ∀ u < t, G u.val = w u) :
    ∀ u : ℕ, u < t.val → F u = G u := by
  intro u hu
  have hud : u < d := lt_trans hu t.isLt
  have a := h1 ⟨u, hud⟩ (Fin.lt_def.2 hu)
  have b := h2 ⟨u, hud⟩ (Fin.lt_def.2 hu)
  exact a.trans b.symm

theorem speaker {n M k1 k2 : ℕ} (cl : Fin M → Finset (Fin n × Bool)) (hn : 1 ≤ n)
    (hk1 : M ≤ 2 ^ k1) (hk2 : n ≤ 2 ^ k2) :
    ∀ t : Fin (k1 + 1 + 2 * k2), ∀ w : Fin (k1 + 1 + 2 * k2) → Bool,
      (∀ x y y' : Finset (Fin n), (∀ u < t, T cl k1 k2 x y u.val = w u) →
        (∀ u < t, T cl k1 k2 x y' u.val = w u) →
        T cl k1 k2 x y t.val = T cl k1 k2 x y' t.val) ∨
      (∀ x x' y : Finset (Fin n), (∀ u < t, T cl k1 k2 x y u.val = w u) →
        (∀ u < t, T cl k1 k2 x' y u.val = w u) →
        T cl k1 k2 x y t.val = T cl k1 k2 x' y t.val) := by
  intro t w
  have hbB : ∀ x x' y y' : Finset (Fin n), k1 ≤ t.val →
      (∀ u : ℕ, u < t.val → T cl k1 k2 x y u = T cl k1 k2 x' y' u) → bB cl y = bB cl y' := by
    intro x x' y y' ht H
    apply testBit_uniq (bB_lt cl hk1 y) (bB_lt cl hk1 y')
    intro i hi
    have := H i (by omega)
    rwa [T_lt cl k1 k2 x y i hi, T_lt cl k1 k2 x' y' i hi] at this
  rcases lt_trichotomy t.val k1 with h | h | h
  · right
    intro x x' y _ _
    rw [T_lt cl k1 k2 x y _ h, T_lt cl k1 k2 x' y _ h]
  · left
    intro x y y' h1 h2
    have hb := hbB x x y y' h.ge (agree _ _ t w h1 h2)
    rw [h, T_k1, T_k1, hb]
  · have hk1d : k1 < k1 + 1 + 2 * k2 := by omega
    have hk1t : (⟨k1, hk1d⟩ : Fin (k1 + 1 + 2 * k2)) < t := Fin.lt_def.2 h
    by_cases h3 : t.val < k1 + 1 + k2
    · cases hw : w ⟨k1, hk1d⟩
      · right
        intro x x' y h1 h2
        have c1 : cA cl x (bB cl y) = false := by
          have := h1 _ hk1t; rw [hw] at this; rw [← T_k1 cl k1 k2 x y]; exact this
        have c2 : cA cl x' (bB cl y) = false := by
          have := h2 _ hk1t; rw [hw] at this; rw [← T_k1 cl k1 k2 x' y]; exact this
        rw [T_mid cl k1 k2 x y _ h h3, T_mid cl k1 k2 x' y _ h h3, c1, c2]
        simp
      · left
        intro x y y' h1 h2
        have hb := hbB x x y y' h.le (agree _ _ t w h1 h2)
        have c1 : cA cl x (bB cl y) = true := by
          have := h1 _ hk1t; rw [hw] at this; rw [← T_k1 cl k1 k2 x y]; exact this
        have c2 : cA cl x (bB cl y') = true := by rw [← hb]; exact c1
        rw [T_mid cl k1 k2 x y _ h h3, T_mid cl k1 k2 x y' _ h h3, c1, c2, hb]
        simp
    · left
      intro x y y' h1 h2
      have H := agree _ _ t w h1 h2
      have hb := hbB x x y y' h.le H
      have h4 : k1 + 1 + k2 ≤ t.val := by omega
      rw [T_last cl k1 k2 x y _ h4, T_last cl k1 k2 x y' _ h4, ← hb]
      cases hc : cA cl x (bB cl y)
      · have hs : sB cl y (bB cl y) = sB cl y' (bB cl y) := by
          apply testBit_uniq (lt_of_lt_of_le (Nat.mod_lt _ hn) hk2)
            (lt_of_lt_of_le (Nat.mod_lt _ hn) hk2)
          intro i hi
          have := H (k1 + 1 + i) (by omega)
          rw [T_mid cl k1 k2 x y (k1 + 1 + i) (by omega) (by omega),
            T_mid cl k1 k2 x y' (k1 + 1 + i) (by omega) (by omega), ← hb, hc] at this
          simpa [sB] using this
        rw [hs]
      · simp

theorem correct {n M l g k1 k2 : ℕ} (cl : Fin M → Finset (Fin n × Bool))
    (hk2 : n ≤ 2 ^ k2) (x y : Finset (Fin n))
    (hy : ¬ ∀ b : Fin M, ∃ p ∈ cl b, (p.1 ∈ y ↔ p.2 = true))
    (hT : ∀ s : Finset (Fin n), x ⊆ s → s.card = l + g →
      ∀ b : Fin M, ∃ p ∈ cl b, (p.1 ∈ s ↔ p.2 = true))
    (hxc : x.card = l) (hyc : y.card = l + g) (hxy : (x \ y).card = 1)
    (f : ℕ → Bool) (hf : ∀ i < k1 + 1 + 2 * k2, f i = T cl k1 k2 x y i) :
    ∃ v ∈ x, v ∉ y ∧ outN k1 k2 f = v.val := by
  obtain ⟨hm, hfal⟩ := bB_spec cl y hy
  have hPm : ∀ v, v ∈ Pm cl (bB cl y) ↔ (v, true) ∈ cl ⟨bB cl y, hm⟩ := fun v => by
    unfold Pm; rw [dif_pos hm]; simp
  have hNm : ∀ v, v ∈ Nm cl (bB cl y) ↔ (v, false) ∈ cl ⟨bB cl y, hm⟩ := fun v => by
    unfold Nm; rw [dif_pos hm]; simp
  have hfk : f k1 = cA cl x (bB cl y) := by rw [hf k1 (by omega), T_k1]
  cases hc : cA cl x (bB cl y)
  · -- Alice holds no positive point of the clause
    have hne : ¬ (x ∩ Pm cl (bB cl y)).Nonempty := by
      have := hc; unfold cA at this; exact of_decide_eq_false this
    obtain ⟨e, he⟩ := Finset.card_eq_one.1 hxy
    have hemem : e ∈ x \ y := by rw [he]; exact Finset.mem_singleton_self e
    have hex : e ∈ x := (Finset.mem_sdiff.1 hemem).1
    have hey : e ∉ y := (Finset.mem_sdiff.1 hemem).2
    have hNy : ∀ v, v ∈ Nm cl (bB cl y) → v ∈ y := by
      intro v hv
      have := hfal _ ((hNm v).1 hv)
      by_contra hvy
      exact this ⟨fun h => absurd h hvy, fun h => by simp at h⟩
    have hclaim : ∀ w ∈ y, w ∉ x → w ∈ Nm cl (bB cl y) := by
      intro w hwy hwx
      have hcu : (x ∪ y).card = l + g + 1 := by
        rw [← Finset.card_sdiff_add_card, hxy, hyc]; ring
      have hxs : x ⊆ (x ∪ y).erase w := by
        intro v hv
        rw [Finset.mem_erase]
        exact ⟨fun h => hwx (h ▸ hv), Finset.mem_union_left _ hv⟩
      have hsc : ((x ∪ y).erase w).card = l + g := by
        rw [Finset.card_erase_of_mem (Finset.mem_union_right _ hwy), hcu]; omega
      obtain ⟨p, hp, hps⟩ := hT _ hxs hsc ⟨bB cl y, hm⟩
      have hpy := hfal p hp
      by_cases hpw : p.1 = w
      · have hns : p.1 ∉ (x ∪ y).erase w := by rw [hpw]; exact Finset.notMem_erase w _
        have hp2 : p.2 = false := by
          cases h2 : p.2
          · rfl
          · exact absurd (hps.2 h2) hns
        rw [hNm]
        have : p = (w, false) := Prod.ext hpw hp2
        rw [← this]; exact hp
      · exfalso
        have hsm : p.1 ∈ (x ∪ y).erase w ↔ p.1 ∈ x ∪ y := by
          rw [Finset.mem_erase]; exact ⟨fun h => h.2, fun h => ⟨hpw, h⟩⟩
        by_cases hp1y : p.1 ∈ y
        · have : p.2 = true := hps.1 (hsm.2 (Finset.mem_union_right _ hp1y))
          exact hpy ⟨fun _ => this, fun _ => hp1y⟩
        · have hp2 : p.2 = true := by
            by_contra h2
            exact hpy ⟨fun h => absurd h hp1y, fun h => absurd h h2⟩
          have hp1s : p.1 ∈ x := by
            rcases Finset.mem_union.1 (hsm.1 (hps.2 hp2)) with h | h
            · exact h
            · exact absurd h hp1y
          apply hne
          refine ⟨p.1, Finset.mem_inter.2 ⟨hp1s, (hPm _).2 ?_⟩⟩
          have : p = (p.1, true) := Prod.ext rfl hp2
          rw [← this]; exact hp
    have hset : x \ Nm cl (bB cl y) = insert e (y \ Nm cl (bB cl y)) := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨hvx, hvN⟩
        by_cases hvy : v ∈ y
        · exact Or.inr ⟨hvy, hvN⟩
        · left
          have : v ∈ x \ y := Finset.mem_sdiff.2 ⟨hvx, hvy⟩
          rw [he] at this
          exact Finset.mem_singleton.1 this
      · rintro (h | ⟨hvy, hvN⟩)
        · rw [h]; exact ⟨hex, fun h' => hey (hNy _ h')⟩
        · refine ⟨?_, hvN⟩
          by_contra hvx
          exact hvN (hclaim v hvy hvx)
    have heN : e ∉ y \ Nm cl (bB cl y) := fun h => hey (Finset.mem_sdiff.1 h).1
    have hsum : (∑ v ∈ x \ Nm cl (bB cl y), v.val)
        = e.val + ∑ v ∈ y \ Nm cl (bB cl y), v.val := by
      rw [hset, Finset.sum_insert heN]
    have he2 : e2 cl x (bB cl y) (sB cl y (bB cl y)) = e.val := by
      unfold e2 sB
      rw [hsum]
      generalize (∑ v ∈ y \ Nm cl (bB cl y), v.val) = S
      have h1 := Nat.div_add_mod S n
      have h2 : e.val + S - S % n = e.val + n * (S / n) := by
        generalize S / n = q at h1 ⊢
        generalize S % n = r at h1 ⊢
        generalize n * q = P at h1 ⊢
        omega
      rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt e.isLt]
    refine ⟨e, hex, hey, ?_⟩
    have ho : outN k1 k2 f = decN k2 (fun i => f (k1 + 1 + k2 + i)) := by
      unfold outN; rw [hfk, hc]; simp
    rw [ho]
    refine decN_eq (lt_of_lt_of_le e.isLt hk2) _ (fun i hi => ?_)
    show e.val.testBit i = f (k1 + 1 + k2 + i)
    rw [hf (k1 + 1 + k2 + i) (by omega), T_last cl k1 k2 x y (k1 + 1 + k2 + i) (by omega), hc]
    simp [he2]
  · -- Alice holds a positive point of the clause
    have hne : (x ∩ Pm cl (bB cl y)).Nonempty := by
      have := hc; unfold cA at this; exact of_decide_eq_true this
    obtain ⟨v, hv⟩ : ∃ v, (x ∩ Pm cl (bB cl y)).min' hne = v := ⟨_, rfl⟩
    have hvmem : v ∈ x ∩ Pm cl (bB cl y) := by rw [← hv]; exact Finset.min'_mem _ hne
    obtain ⟨hvx, hvP⟩ := Finset.mem_inter.1 hvmem
    have hvy : v ∉ y := by
      intro h
      exact hfal _ ((hPm v).1 hvP) ⟨fun _ => rfl, fun _ => h⟩
    have he1 : e1 cl x (bB cl y) = v.val := by unfold e1; rw [dif_pos hne, hv]
    refine ⟨v, hvx, hvy, ?_⟩
    have ho : outN k1 k2 f = decN k2 (fun i => f (k1 + 1 + i)) := by
      unfold outN; rw [hfk, hc]; simp
    rw [ho]
    refine decN_eq (lt_of_lt_of_le v.isLt hk2) _ (fun i hi => ?_)
    show v.val.testBit i = f (k1 + 1 + i)
    rw [hf (k1 + 1 + i) (by omega), T_mid cl k1 k2 x y (k1 + 1 + i) (by omega) (by omega), hc]
    simp [he1]

end PEqualNP.Outside.L_clb_745_aux

theorem PEqualNP.Outside.L_clb_745 : ∀ (n l g M : ℕ) (X Y : Finset (Finset (Fin n))) (cl : Fin M → Finset (Fin n × Bool)), 1 ≤ n → 1 ≤ g →
  (∀ x ∈ X, x.card = l) → (∀ y ∈ Y, y.card = l + g) → (∀ x ∈ X, ∀ y ∈ Y, ¬ x ⊆ y) →
  (∀ y ∈ Y, ¬ ∀ b : Fin M, ∃ p ∈ cl b, (p.1 ∈ y ↔ p.2 = true)) →
  (∀ x ∈ X, ∀ s : Finset (Fin n), x ⊆ s → s.card = l + g → ∀ b : Fin M, ∃ p ∈ cl b, (p.1 ∈ s ↔ p.2 = true)) →
  ∃ (d : ℕ) (τ : Finset (Fin n) → Finset (Fin n) → Fin d → Bool) (o : (Fin d → Bool) → Fin n),
    d ≤ Nat.clog 2 M + 1 + 2 * Nat.clog 2 (n + 1) ∧
    (∀ t : Fin d, ∀ w : Fin d → Bool,
      (∀ x y y' : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
        τ x y t = τ x y' t) ∨
      (∀ x x' y : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
        τ x y t = τ x' y t)) ∧
    ∀ x ∈ X, ∀ y ∈ Y, (x \ y).card = 1 → o (τ x y) ∈ x ∧ o (τ x y) ∉ y := by
  intro n l g M X Y cl hn hg hX hY hXY hF hT
  have hk1 : M ≤ 2 ^ Nat.clog 2 M := Nat.le_pow_clog (by norm_num) M
  have hk2 : n ≤ 2 ^ Nat.clog 2 (n + 1) :=
    le_trans (Nat.le_succ n) (Nat.le_pow_clog (by norm_num) _)
  refine ⟨Nat.clog 2 M + 1 + 2 * Nat.clog 2 (n + 1),
    fun x y t => PEqualNP.Outside.L_clb_745_aux.T cl (Nat.clog 2 M) (Nat.clog 2 (n + 1)) x y t.val,
    PEqualNP.Outside.L_clb_745_aux.oF hn (Nat.clog 2 M) (Nat.clog 2 (n + 1)),
    le_refl _, PEqualNP.Outside.L_clb_745_aux.speaker cl hn hk1 hk2, ?_⟩
  intro x hx y hy hxy
  obtain ⟨v, hvx, hvy, hv⟩ := PEqualNP.Outside.L_clb_745_aux.correct cl hk2 x y (hF y hy)
    (hT x hx) (hX x hx) (hY y hy) hxy
    (PEqualNP.Outside.L_clb_745_aux.wf (fun t : Fin (Nat.clog 2 M + 1 + 2 * Nat.clog 2 (n + 1)) =>
      PEqualNP.Outside.L_clb_745_aux.T cl (Nat.clog 2 M) (Nat.clog 2 (n + 1)) x y t.val))
    (fun i hi => (PEqualNP.Outside.L_clb_745_aux.wf_eq _ i hi))
  have ho : PEqualNP.Outside.L_clb_745_aux.oF hn (Nat.clog 2 M) (Nat.clog 2 (n + 1))
      (fun t : Fin (Nat.clog 2 M + 1 + 2 * Nat.clog 2 (n + 1)) =>
        PEqualNP.Outside.L_clb_745_aux.T cl (Nat.clog 2 M) (Nat.clog 2 (n + 1)) x y t.val) = v := by
    apply Fin.ext
    show PEqualNP.Outside.L_clb_745_aux.outN _ _ _ % n = v.val
    rw [hv]
    exact Nat.mod_eq_of_lt v.isLt
  show PEqualNP.Outside.L_clb_745_aux.oF hn _ _ _ ∈ x ∧ PEqualNP.Outside.L_clb_745_aux.oF hn _ _ _ ∉ y
  rw [ho]
  exact ⟨hvx, hvy⟩

namespace StableTerms
open PEqualNP.Outside.L_clb_745_aux

def Loc {I : Type} {d : ℕ} (τ : I → I → Fin d → Bool) :=
  ∀ t : Fin d, ∀ w : Fin d → Bool,
    (∀ x y y', (∀ u<t,τ x y u=w u) → (∀ u<t,τ x y' u=w u) → τ x y t=τ x y' t) ∨
    (∀ x x' y, (∀ u<t,τ x y u=w u) → (∀ u<t,τ x' y u=w u) → τ x y t=τ x' y t)

theorem select {I O : Type} (tag : I → Fin A) (defaultTag : Fin A)
    (tr : Fin A → I → I → Fin m → Bool) (out : Fin A → (Fin m → Bool) → O)
    (hl : ∀ a, Loc (tr a))
    (W : I → I → O → Prop) (hw : ∀ x y, W x y (out (tag x) (tr (tag x) x y))) :
    ∃ (τ : I → I → Fin (Nat.clog 2 A + m) → Bool) (o : (Fin (Nat.clog 2 A+m) → Bool) → O),
      Loc τ ∧ ∀ x y, W x y (o (τ x y)) := by
  classical
  let k := Nat.clog 2 A
  let tail := fun (w : Fin (k+m) → Bool) (i : Fin m) => w ⟨k+i.val,by omega⟩
  let τ := fun x y (i : Fin (k+m)) => if h : i.val < k then (tag x).val.testBit i.val
    else tr (tag x) x y ⟨i.val-k,by have := i.isLt; omega⟩
  let read := fun w : Fin (k+m) → Bool => decN k (wf w)
  let lab := fun w : Fin (k+m) → Bool => if h : read w < A then (⟨read w,h⟩ : Fin A) else defaultTag
  have B (x : I) : (tag x).val < 2^k := (tag x).isLt.trans_le (Nat.le_pow_clog (by decide) _)
  have label (x : I) (w : Fin (k+m) → Bool)
      (hp : ∀ i (h : i<k), (tag x).val.testBit i = w ⟨i,by omega⟩) : lab w = tag x := by
    have h : read w = (tag x).val := decN_eq (B x) _ (fun i hi => by
      rw [hp i hi]; simp only [wf,dif_pos (show i<k+m by omega)])
    dsimp only [lab]
    rw [dif_pos (h ▸ (tag x).isLt)]
    exact Fin.ext h
  have ts (x y : I) (i : Fin m) : tail (τ x y) i = tr (tag x) x y i := by
    dsimp only [tail,τ]
    rw [dif_neg (by omega : ¬ k + i.val < k)]
    congr 1
    apply Fin.ext
    change k+i.val-k=i.val
    omega
  refine ⟨τ,fun w => out (lab w) (tail w),?_,?_⟩
  · intro t w
    by_cases ht : t.val < k
    · left; intro x y y' _ _; simp only [τ,dif_pos ht]
    · let j : Fin m := ⟨t.val-k,by have := t.isLt; omega⟩
      have te : t = (⟨k+j.val,by have := j.isLt; omega⟩ : Fin (k+m)) := by
        apply Fin.ext; dsimp [j]; omega
      have past {x y : I} (h : ∀ u<t,τ x y u=w u) :
          tag x=lab w ∧ ∀ v<j, tr (lab w) x y v=tail w v := by
        have eq : lab w=tag x := label x w (fun i hi => by
          have hh := h (⟨i,by omega⟩ : Fin (k+m)) (show i<t.val by omega)
          simpa [τ,hi] using hh)
        refine ⟨eq.symm,?_⟩
        intro v hv
        rw [eq,←ts]
        exact h (⟨k+v.val,by have := v.isLt; omega⟩ : Fin (k+m)) (by
          change k+v.val<t.val; change v.val<t.val-k at hv; omega)
      have now (x y : I) : τ x y t = tr (tag x) x y j := by
        conv_lhs => rw [te]
        exact ts x y j
      rcases hl (lab w) j (tail w) with a|b
      · left; intro x y y' h h'
        rw [now,now,(past h).1]
        exact a _ _ _ (past h).2 (past h').2
      · right; intro x x' y h h'
        rw [now,now,(past h).1,(past h').1]
        exact b _ _ _ (past h).2 (past h').2
  · intro x y
    have h := label x (τ x y) (fun i hi => by simp only [τ,dif_pos hi])
    change W x y (out (lab (τ x y)) (tail (τ x y)))
    rw [h,show tail (τ x y) = tr (tag x) x y from funext (ts x y)]
    exact hw x y

abbrev Sat (cl : Finset (Fin n × Bool)) (S : Finset (Fin n)) :=
  ∃ p ∈ cl, (p.1 ∈ S ↔ p.2 = true)

theorem stable (cl : Fin A → Fin B → Finset (Fin n × Bool)) (f : Finset (Fin n) → Prop)
    (tag : Finset (Fin n) → Fin A) (hn : 1 ≤ n)
    (hf : ∀ y : Finset (Fin n), y.card=l+g → ¬ f y → ∀ a, ¬ ∀ b, Sat (cl a b) y)
    (hold : ∀ x : Finset (Fin n), x.card=l → f x → ∀ s, x ⊆ s → s.card=l+g →
      ∀ b, Sat (cl (tag x) b) s) :
    ∃ (d : ℕ) (τ : Finset (Fin n) → Finset (Fin n) → Fin d → Bool)
      (o : (Fin d → Bool) → Fin n),
      d ≤ Nat.clog 2 A + Nat.clog 2 B + 1 + 2 * Nat.clog 2 (n+1) ∧ Loc τ ∧
      ∀ x y : Finset (Fin n), x.card=l → y.card=l+g → f x → ¬ f y →
        (x \ y).card=1 → o (τ x y) ∈ x ∧ o (τ x y) ∉ y := by
  classical
  let k := Nat.clog 2 B
  let h := Nat.clog 2 (n+1)
  let m := k+1+2*h
  let tr := fun a x y (u : Fin m) => T (cl a) k h x y u.val
  let out := fun (_ : Fin A) => oF (d:=m) hn k h
  let W := fun (x y : Finset (Fin n)) (z : Fin n) => x.card=l → y.card=l+g → f x → ¬ f y →
    (x \ y).card=1 → z∈x ∧ z∉y
  have hB : B ≤ 2^k := Nat.le_pow_clog (by decide) _
  have hn' : n ≤ 2^h := (Nat.le_succ n).trans (Nat.le_pow_clog (by decide) _)
  have loc (a : Fin A) : Loc (tr a) := speaker (cl a) hn hB hn'
  have win (x y : Finset (Fin n)) : W x y (out (tag x) (tr (tag x) x y)) := by
    intro hx hy fx fy sd
    obtain ⟨v,hvx,hvy,hv⟩ := correct (k1:=k) (cl (tag x)) hn' x y
      (hf y hy fy _) (hold x hx fx) hx hy sd (wf (tr (tag x) x y)) (fun i hi => wf_eq _ i hi)
    have ho : out (tag x) (tr (tag x) x y) = v := by
      apply Fin.ext
      show outN _ _ _ % n = v.val
      rw [hv]; exact Nat.mod_eq_of_lt v.isLt
    rw [ho]; exact ⟨hvx,hvy⟩
  obtain ⟨τ,o,ht,hw⟩ := select tag (tag ∅) tr out loc W win
  exact ⟨_,τ,o,by dsimp [m,k,h]; omega,ht,hw⟩
end StableTerms
