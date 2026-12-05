import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24752_aux

theorem col_lemma (n : ℕ) (G H : Fin n → Fin n → Bool) (p : Fin n → ℕ)
    (hHs : ∀ u v, H u v = H v u) (hHi : ∀ u, H u u = false)
    (hGs : ∀ u v, G u v = G v u) (hGH : ∀ u v, G u v = true → H u v = true)
    (hp : ∀ u v, u ≠ v → p u ≠ p v)
    (hpeo : ∀ v x y, x ≠ y → H v x = true → H v y = true → p v < p x → p v < p y → H x y = true)
    (hK4 : ¬ ∃ a x y z : Fin n, G a x = true ∧ G a y = true ∧ G a z = true ∧
        G x y = true ∧ G x z = true ∧ G y z = true)
    (hT : ¬ ∃ a b c : Fin n, G a c = true ∧ G a b = false ∧ G b c = false ∧
        H a b = true ∧ H b c = true) :
    ∃ col : Fin n → Fin 3, ∀ u v, G u v = true → col u ≠ col v := by
  classical
  have key : ∀ s : Finset (Fin n), ∃ col : Fin n → Fin 3, ∀ u ∈ s, ∀ v ∈ s, H u v = true →
      (G u v = true → col u ≠ col v) ∧ (G u v = false → col u = col v) := by
    intro s
    induction s using Finset.induction_on_max_value (fun x => OrderDual.toDual (p x)) with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | insert a s has hmin ih =>
      obtain ⟨col, hcol⟩ := ih
      have hlt : ∀ x ∈ s, p a < p x := by
        intro x hx
        have h1 : p a ≤ p x := hmin x hx
        have h2 : p a ≠ p x := hp a x (fun h => has (h ▸ hx))
        omega

      have hcl : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → H a x = true → H a y = true → H x y = true :=
        fun x hx y hy hxy h1 h2 => hpeo a x y hxy h1 h2 (hlt x hx) (hlt y hy)

      have hex : ∃ c : Fin 3, ∀ u ∈ s, H a u = true →
          (G a u = true → col u ≠ c) ∧ (G a u = false → col u = c) := by
        by_cases hw : ∃ w ∈ s, H a w = true ∧ G a w = false
        · obtain ⟨w, hws, hHw, hGw⟩ := hw
          refine ⟨col w, fun u hu hHu => ⟨fun hGu heq => ?_, fun hGu => ?_⟩⟩
          · have huw : u ≠ w := by rintro rfl; simp [hGu] at hGw
            have hHuw := hcl u hu w hws huw hHu hHw
            have hGuw : G u w = false := by
              by_contra hc
              simp only [Bool.not_eq_false] at hc
              exact (hcol u hu w hws hHuw).1 hc heq
            exact hT ⟨a, w, u, hGu, hGw, by rw [hGs]; exact hGuw, hHw, by rw [hHs]; exact hHuw⟩
          · by_cases huw : u = w
            · rw [huw]
            have hHuw := hcl u hu w hws huw hHu hHw
            cases hGuw : G u w
            · exact (hcol u hu w hws hHuw).2 hGuw
            · exact absurd ⟨u, a, w, hGuw, by rw [hGs]; exact hGu, hGw, by rw [hHs]; exact hHu, hHw⟩ hT
        · have hw' : ∀ u ∈ s, H a u = true → G a u = true := by
            intro u hu hHu
            cases h : G a u
            · exact absurd ⟨u, hu, hHu, h⟩ hw
            · rfl
          by_contra hno
          have hall : ∀ c : Fin 3, ∃ u ∈ s, H a u = true ∧ G a u = true ∧ col u = c := by
            intro c
            by_contra hnc
            apply hno
            refine ⟨c, fun u hu hHu => ⟨fun _ hcu => hnc ⟨u, hu, hHu, hw' u hu hHu, hcu⟩,
              fun h => by simp [hw' u hu hHu] at h⟩⟩
          obtain ⟨x, hx, hHx, hGx, hcx⟩ := hall 0
          obtain ⟨y, hy, hHy, hGy, hcy⟩ := hall 1
          obtain ⟨z, hz, hHz, hGz, hcz⟩ := hall 2
          have hGpair : ∀ u ∈ s, ∀ v ∈ s, H a u = true → H a v = true → col u ≠ col v →
              G u v = true := by
            intro u hu v hv hHu hHv hne
            have huv : u ≠ v := by rintro rfl; exact hne rfl
            have hH := hcl u hu v hv huv hHu hHv
            cases h : G u v
            · exact absurd ((hcol u hu v hv hH).2 h) hne
            · rfl
          exact hK4 ⟨a, x, y, z, hGx, hGy, hGz,
            hGpair x hx y hy hHx hHy (by rw [hcx, hcy]; decide),
            hGpair x hx z hz hHx hHz (by rw [hcx, hcz]; decide),
            hGpair y hy z hz hHy hHz (by rw [hcy, hcz]; decide)⟩
      obtain ⟨c, hc⟩ := hex
      refine ⟨Function.update col a c, ?_⟩
      have hupd : ∀ u ∈ s, Function.update col a c u = col u := by
        intro u hu
        rw [Function.update_of_ne (by rintro rfl; exact has hu)]
      intro u hu v hv hH
      rw [Finset.mem_insert] at hu hv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · simp [hHi] at hH
      · rw [Function.update_self, hupd v hv]
        obtain ⟨h1, h2⟩ := hc v hv hH
        exact ⟨fun h => (h1 h).symm, fun h => (h2 h).symm⟩
      · rw [Function.update_self, hupd u hu]
        rw [hHs] at hH
        rw [hGs]
        exact hc u hu hH
      · rw [hupd u hu, hupd v hv]
        exact hcol u hu v hv hH
  obtain ⟨col, hcol⟩ := key Finset.univ
  exact ⟨col, fun u v h => (hcol u (Finset.mem_univ _) v (Finset.mem_univ _) (hGH u v h)).1 h⟩

def Good {n : ℕ} (H : Fin n → Fin n → Bool) (D : ℕ → Fin n → Fin n → Bool) (i : ℕ) : Prop :=
  (∀ u v, D i u v = true → H u v = true) ∧
  ((∃ f : Fin 4 → Fin n, Function.Injective f ∧ ∀ x y, x ≠ y → D i (f x) (f y) = true) ∨
  (∃ i1 i2 : ℕ, i1 < i ∧ i2 < i ∧ ∃ a b c : Fin n, D i a b = false ∧ D i b c = false ∧ D i a c = true ∧
    D i1 = (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else D i u v) ∧
    D i2 = (fun u v => if (u = b ∧ v = c) ∨ (u = c ∧ v = b) then true else D i u v)))

theorem good_shift {n : ℕ} (H : Fin n → Fin n → Bool) (D E : ℕ → Fin n → Fin n → Bool) (j t : ℕ)
    (hE : Good H E j) (hDE : ∀ m ≤ j, D (m + t) = E m) : Good H D (j + t) := by
  obtain ⟨h1, h2⟩ := hE
  have hj : D (j + t) = E j := hDE j le_rfl
  refine ⟨by rw [hj]; exact h1, ?_⟩
  rcases h2 with h2 | ⟨i1, i2, hi1, hi2, a, b, c, hab, hbc, hac, hd1, hd2⟩
  · left; rw [hj]; exact h2
  · right
    refine ⟨i1 + t, i2 + t, by omega, by omega, a, b, c, ?_⟩
    rw [hj, hDE i1 hi1.le, hDE i2 hi2.le]
    exact ⟨hab, hbc, hac, hd1, hd2⟩

def addE {n : ℕ} (G : Fin n → Fin n → Bool) (a b : Fin n) : Fin n → Fin n → Bool :=
  fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else G u v

theorem derive (n : ℕ) (H : Fin n → Fin n → Bool) (p : Fin n → ℕ)
    (hHs : ∀ u v, H u v = H v u) (hHi : ∀ u, H u u = false)
    (hp : ∀ u v, u ≠ v → p u ≠ p v)
    (hpeo : ∀ v x y, x ≠ y → H v x = true → H v y = true → p v < p x → p v < p y → H x y = true) :
    ∀ (k : ℕ) (G : Fin n → Fin n → Bool), (∀ u v, G u v = G v u) →
      (∀ u v, G u v = true → H u v = true) →
      (Finset.univ.filter (fun q : Fin n × Fin n => H q.1 q.2 = true ∧ G q.1 q.2 = false)).card ≤ 2 * k →
      (¬ ∃ col : Fin n → Fin 3, ∀ u v, G u v = true → col u ≠ col v) →
      ∃ (len : ℕ) (D : ℕ → Fin n → Fin n → Bool), 0 < len ∧ len < 2 ^ (k + 1) ∧
        D (len - 1) = G ∧ ∀ i, i < len → Good H D i := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro G hGs hGH hcard hnc
    by_cases hK : ∃ a x y z : Fin n, G a x = true ∧ G a y = true ∧ G a z = true ∧
        G x y = true ∧ G x z = true ∧ G y z = true
    · obtain ⟨a, x, y, z, h1, h2, h3, h4, h5, h6⟩ := hK
      have hGi : ∀ u, G u u = false := by
        intro u; cases h : G u u
        · rfl
        · have := hGH u u h; rw [hHi] at this; exact absurd this (by decide)
      let f : Fin 4 → Fin n := ![a, x, y, z]
      have hf : ∀ i j, i ≠ j → G (f i) (f j) = true := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;> first | assumption | (rw [hGs]; assumption)
      refine ⟨1, fun _ => G, by norm_num, Nat.one_lt_two_pow (Nat.succ_ne_zero _), rfl, fun i hi => ⟨hGH, Or.inl ⟨f, ?_, hf⟩⟩⟩
      intro i j hij
      by_contra hne
      have := hf i j hne
      rw [hij, hGi] at this
      exact absurd this (by decide)
    by_cases hT : ∃ a b c : Fin n, G a c = true ∧ G a b = false ∧ G b c = false ∧
        H a b = true ∧ H b c = true
    swap
    · exact absurd (col_lemma n G H p hHs hHi hGs hGH hp hpeo hK hT) hnc
    obtain ⟨a, b, c, hac, hab, hbc, hHab, hHbc⟩ := hT
    have hne_ab : a ≠ b := by intro h; subst h; simp_all
    have hne_bc : b ≠ c := by intro h; subst h; simp_all

    have hcardAdd : ∀ x y : Fin n, x ≠ y → G x y = false → H x y = true →
        (Finset.univ.filter (fun q : Fin n × Fin n => H q.1 q.2 = true ∧ addE G x y q.1 q.2 = false)).card + 2 ≤
        (Finset.univ.filter (fun q : Fin n × Fin n => H q.1 q.2 = true ∧ G q.1 q.2 = false)).card := by
      intro x y hxy hG hH
      set S' := Finset.univ.filter (fun q : Fin n × Fin n => H q.1 q.2 = true ∧ addE G x y q.1 q.2 = false)
      have hn1 : (x, y) ∉ S' := by simp [S', addE]
      have hn2 : (y, x) ∉ S' := by simp [S', addE]
      have hne : (x, y) ≠ (y, x) := by simp [hxy]
      have hsub : insert (x, y) (insert (y, x) S') ⊆
          Finset.univ.filter (fun q : Fin n × Fin n => H q.1 q.2 = true ∧ G q.1 q.2 = false) := by
        intro q hq
        simp only [Finset.mem_insert] at hq
        rcases hq with rfl | rfl | hq
        · simp [hG, hH]
        · simp [hGs y x, hG, hHs y x, hH]
        · simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          obtain ⟨hq1, hq2⟩ := hq
          refine ⟨hq1, ?_⟩
          unfold addE at hq2
          split_ifs at hq2
          exact hq2
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hne, hn1]), Finset.card_insert_of_notMem hn2] at this
      exact this
    have hsym : ∀ x y : Fin n, (∀ u v, addE G x y u v = addE G x y v u) := by
      intro x y u v; simp only [addE]; rw [hGs u v]; split_ifs <;> simp_all <;> tauto
    have hsubH : ∀ x y : Fin n, H x y = true → ∀ u v, addE G x y u v = true → H u v = true := by
      intro x y hxy u v h
      simp only [addE] at h
      split_ifs at h with hc
      · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hxy
        · rw [hHs]; exact hxy
      · exact hGH u v h
    have hnc' : ∀ x y : Fin n, ¬ ∃ col : Fin n → Fin 3, ∀ u v, addE G x y u v = true → col u ≠ col v := by
      rintro x y ⟨col, hcol⟩
      exact hnc ⟨col, fun u v h => hcol u v (by simp [addE, h])⟩
    have c1 := hcardAdd a b hne_ab hab hHab
    have c2 := hcardAdd b c hne_bc hbc hHbc
    have hbc' : G c b = false := by rw [hGs]; exact hbc
    have hmem : (b, c) ∈ Finset.univ.filter
        (fun q : Fin n × Fin n => H q.1 q.2 = true ∧ addE G a b q.1 q.2 = false) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hHbc, ?_⟩
      unfold addE
      split_ifs with h
      · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd h1.symm hne_ab
        · subst h2
          have := hGH _ _ hac
          rw [hHi] at this
          exact absurd this (by decide)
      · exact hbc
    have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have ih := ih m (by omega)
    obtain ⟨l1, D1, hl1p, hl1, hD1, hg1⟩ := ih (addE G a b) (hsym a b) (hsubH a b hHab) (by omega) (hnc' a b)
    obtain ⟨l2, D2, hl2p, hl2, hD2, hg2⟩ := ih (addE G b c) (hsym b c) (hsubH b c hHbc) (by omega) (hnc' b c)
    let D : ℕ → Fin n → Fin n → Bool := fun i => if i < l1 then D1 i else if i < l1 + l2 then D2 (i - l1) else G
    have hDtop : D (l1 + l2) = G := by simp [D]
    refine ⟨l1 + l2 + 1, D, by omega, by rw [pow_succ]; omega, by simpa using hDtop, ?_⟩
    intro i hi
    by_cases h1 : i < l1
    · have := good_shift H D D1 i 0 (hg1 i h1) (fun m hm => by simp [D]; intro h; omega)
      simpa using this
    by_cases h2 : i < l1 + l2
    · have := good_shift H D D2 (i - l1) l1 (hg2 (i - l1) (by omega)) (fun m hm => by
        simp only [D]; rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega)
      rwa [Nat.sub_add_cancel (by omega)] at this
    have hi' : i = l1 + l2 := by omega
    subst hi'
    refine ⟨by rw [hDtop]; exact hGH, Or.inr ⟨l1 - 1, l1 + l2 - 1, by omega, by omega, a, b, c, ?_⟩⟩
    rw [hDtop]
    refine ⟨hab, hbc, hac, ?_, ?_⟩
    · have : D (l1 - 1) = D1 (l1 - 1) := by simp only [D]; rw [if_pos (by omega)]
      rw [this, hD1]; rfl
    · have : D (l1 + l2 - 1) = D2 (l2 - 1) := by
        simp only [D]; rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega
      rw [this, hD2]; rfl

end PEqualNP.Outside.L_lib_24752_aux

theorem PEqualNP.Outside.L_lib_24752 : ∀ (n k : ℕ) (adj H : Fin n → Fin n → Bool) (p : Fin n → ℕ),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  (∀ u v, H u v = H v u) → (∀ u, H u u = false) → (∀ u v, adj u v = true → H u v = true) →
  (∀ u v, u ≠ v → p u ≠ p v) →
  (∀ v x y, x ≠ y → H v x = true → H v y = true → p v < p x → p v < p y → H x y = true) →
  (Finset.univ.filter (fun q : Fin n × Fin n => H q.1 q.2 = true ∧ adj q.1 q.2 = false)).card ≤ 2 * k →
  (¬ ∃ col : Fin n → Fin 3, ∀ u v, adj u v = true → col u ≠ col v) →
  ∃ (len : ℕ) (D : ℕ → Fin n → Fin n → Bool), len < 2 ^ (k + 1) ∧ (∃ i, i < len ∧ D i = adj) ∧
    ∀ i, i < len →
      (∀ u v, D i u v = true → H u v = true) ∧
      ((∃ f : Fin 4 → Fin n, Function.Injective f ∧ ∀ x y, x ≠ y → D i (f x) (f y) = true) ∨
      (∃ i1 i2 : ℕ, i1 < i ∧ i2 < i ∧ ∃ a b c : Fin n, D i a b = false ∧ D i b c = false ∧ D i a c = true ∧
        D i1 = (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else D i u v) ∧
        D i2 = (fun u v => if (u = b ∧ v = c) ∨ (u = c ∧ v = b) then true else D i u v))) := by
  intro n k adj H p hs hi hHs hHi hadjH hp hpeo hcard hnc
  obtain ⟨len, D, hpos, hlen, hD, hg⟩ :=
    PEqualNP.Outside.L_lib_24752_aux.derive n H p hHs hHi hp hpeo k adj hs hadjH hcard hnc
  exact ⟨len, D, hlen, ⟨len - 1, by omega, hD⟩, fun i hi => hg i hi⟩
