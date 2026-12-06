import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28387_aux

open PEqualNP.Pebble

variable {n : ℕ}

inductive Play (G : GateGraph n) (w : ℕ) : Finset (Fin n) → Finset (Fin n) → Prop
  | refl (P : Finset (Fin n)) : Play G w P P
  | step {P Q K : Finset (Fin n)} :
      Step G.BlackMove P Q → Q.card ≤ w → Play G w Q K → Play G w P K

theorem Play.trans {G : GateGraph n} {w : ℕ} {P Q K : Finset (Fin n)} (h1 : Play G w P Q)
    (h2 : Play G w Q K) : Play G w P K := by
  induction h1 with
  | refl _ => exact h2
  | step hs hc _ ih => exact Play.step hs hc (ih h2)

theorem Play.mono {G : GateGraph n} {w w' : ℕ} (hw : w ≤ w') {P K : Finset (Fin n)}
    (h : Play G w P K) : Play G w' P K := by
  induction h with
  | refl P => exact Play.refl P
  | step hs hc _ ih => exact Play.step hs (le_trans hc hw) ih

theorem Play.toList {G : GateGraph n} {w : ℕ} {P K : Finset (Fin n)} (h : Play G w P K) :
    ∃ L : List (Finset (Fin n)), List.IsChain (Step G.BlackMove) (P :: L) ∧
      (∀ K' ∈ L, K'.card ≤ w) ∧ K ∈ P :: L := by
  induction h with
  | refl P => exact ⟨[], List.IsChain.singleton _, by simp, by simp⟩
  | @step P Q K hs hc _ ih =>
    obtain ⟨L, hL, hcard, hK⟩ := ih
    refine ⟨Q :: L, List.IsChain.cons_cons hs hL, ?_, List.mem_cons_of_mem _ hK⟩
    intro K' hK'
    rcases List.mem_cons.1 hK' with rfl | h
    · exact hc
    · exact hcard K' h

theorem upper (G : GateGraph n) (h : Fin n → ℕ)
    (hh : ∀ v, G.src v = false → h (G.p v) < h v ∧ h (G.q v) < h v) :
    ∀ (x : Fin n) (S P : Finset (Fin n)), S ⊆ P →
      ∃ K, Play G (h x + 2 + S.card) P K ∧ x ∈ K ∧ S ⊆ K := by
  suffices H : ∀ N : ℕ, ∀ x : Fin n, x.val = N → ∀ S P : Finset (Fin n), S ⊆ P →
      ∃ K, Play G (h x + 2 + S.card) P K ∧ x ∈ K ∧ S ⊆ K by
    intro x; exact H _ x rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro x hxN S P hSP
  by_cases hxP : x ∈ P
  · exact ⟨P, Play.refl P, hxP, hSP⟩
  cases hs : G.src x with
  | true =>
    have hxS : x ∉ S := fun h => hxP (hSP h)
    refine ⟨S ∪ {x}, Play.step ⟨S, {x}, hSP, ⟨x, rfl, hxS, Or.inl hs⟩, rfl⟩ ?_ (Play.refl _),
      by simp, Finset.subset_union_left⟩
    calc (S ∪ {x}).card ≤ S.card + ({x} : Finset (Fin n)).card := Finset.card_union_le _ _
      _ ≤ h x + 2 + S.card := by simp only [Finset.card_singleton]; omega
  | false =>
    have hpa : (G.p x).val < x.val := G.p_lt x hs
    have hqb : (G.q x).val < x.val := G.q_lt x hs
    have hhx := hh x hs
    obtain ⟨K1, hP1, ha1, hS1⟩ := ih (G.p x).val (by omega) (G.p x) rfl S P hSP
    obtain ⟨K2, hP2, hb2, hS2⟩ := ih (G.q x).val (by omega) (G.q x) rfl (insert (G.p x) S) K1
      (Finset.insert_subset ha1 hS1)
    have hcardI : (insert (G.p x) S).card ≤ S.card + 1 := Finset.card_insert_le _ _
    have hP12 : Play G (h x + 2 + S.card) P K2 :=
      Play.trans (Play.mono (by omega) hP1) (Play.mono (by omega) hP2)
    have hSK2 : S ⊆ K2 := fun y hy => hS2 (Finset.mem_insert_of_mem hy)
    have haK2 : G.p x ∈ K2 := hS2 (Finset.mem_insert_self _ _)
    by_cases hxK2 : x ∈ K2
    · exact ⟨K2, hP12, hxK2, hSK2⟩
    let R := insert (G.q x) (insert (G.p x) S)
    have hRK2 : R ⊆ K2 := Finset.insert_subset hb2 hS2
    have hxR : x ∉ R := fun h => hxK2 (hRK2 h)
    refine ⟨R ∪ {x}, Play.trans hP12 (Play.step ⟨R, {x}, hRK2,
      ⟨x, rfl, hxR, Or.inr ⟨?_, ?_⟩⟩, rfl⟩ ?_ (Play.refl _)), by simp, ?_⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_self _ _
    · calc (R ∪ {x}).card ≤ R.card + ({x} : Finset (Fin n)).card := Finset.card_union_le _ _
        _ ≤ (insert (G.p x) S).card + 1 + 1 := by
          simp only [Finset.card_singleton, R]
          have := Finset.card_insert_le (G.q x) (insert (G.p x) S)
          omega
        _ ≤ h x + 2 + S.card := by omega
    · intro y hy
      exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy))

theorem upper_price (G : GateGraph n) (h : Fin n → ℕ)
    (hh : ∀ v, G.src v = false → h (G.p v) < h v ∧ h (G.q v) < h v) (x : Fin n) :
    PriceLe G.BlackMove x (h x + 2) := by
  obtain ⟨K, hK, hxK, -⟩ := upper G h hh x ∅ ∅ (subset_refl _)
  simp only [Finset.card_empty, add_zero] at hK
  obtain ⟨L, hL, hcard, hKL⟩ := hK.toList
  refine ⟨L, hL, ⟨K, ?_, hxK⟩, hcard⟩
  rcases List.mem_cons.1 hKL with rfl | h
  · simp at hxK
  · exact h

def cfg (L : List (Finset (Fin n))) (i : ℕ) : Finset (Fin n) := (∅ :: L).getD i ∅

theorem cfg_zero (L : List (Finset (Fin n))) : cfg L 0 = ∅ := rfl

theorem cfg_succ (L : List (Finset (Fin n))) (i : ℕ) : cfg L (i + 1) = L.getD i ∅ := rfl

theorem cfg_step {M : Finset (Fin n) → Finset (Fin n) → Prop} {L : List (Finset (Fin n))}
    (hL : List.IsChain (Step M) (∅ :: L)) (i : ℕ) (hi : i < L.length) :
    Step M (cfg L i) (cfg L (i + 1)) := by
  have h1 : i < (∅ :: L).length := by simp; omega
  have h2 : i + 1 < (∅ :: L).length := by simp; omega
  have := hL.getElem i h2
  simp only [cfg, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]
  exact this

theorem cfg_mem {L : List (Finset (Fin n))} (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ L.length) :
    cfg L j ∈ L := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [cfg_succ, List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem _

theorem exists_cfg {L : List (Finset (Fin n))} {K : Finset (Fin n)} (hK : K ∈ L) :
    ∃ j, 1 ≤ j ∧ j ≤ L.length ∧ cfg L j = K := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hK
  exact ⟨i + 1, by omega, by omega, by rw [cfg_succ, List.getD_eq_getElem _ _ hi]⟩

theorem placed {G : GateGraph n} {P Q : Finset (Fin n)} {x : Fin n} (hst : Step G.BlackMove P Q)
    (hxP : x ∉ P) (hxQ : x ∈ Q) : G.src x = true ∨ (G.p x ∈ Q ∧ G.q x ∈ Q) := by
  obtain ⟨R, U, hRP, ⟨v, rfl, hvR, hv⟩, rfl⟩ := hst
  have hxv : x = v := by
    rcases Finset.mem_union.1 hxQ with h | h
    · exact absurd (hRP h) hxP
    · simpa using h
  subst hxv
  rcases hv with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨Finset.mem_union_left _ h1, Finset.mem_union_left _ h2⟩

theorem first_place {G : GateGraph n} (C : ℕ → Finset (Fin n)) {x : Fin n}
    (hs : G.src x = false) {s t : ℕ} (hst : s ≤ t)
    (hch : ∀ i, s ≤ i → i < t → Step G.BlackMove (C i) (C (i + 1))) (hxs : x ∉ C s)
    (hxt : x ∈ C t) :
    ∃ j0, s < j0 ∧ j0 ≤ t ∧ x ∈ C j0 ∧ G.p x ∈ C j0 ∧ G.q x ∈ C j0 := by
  classical
  have hex : ∃ i, s ≤ i ∧ x ∈ C i := ⟨t, hst, hxt⟩
  have h0 := Nat.find_spec hex
  have hle : Nat.find hex ≤ t := Nat.find_min' hex ⟨hst, hxt⟩
  have hne : Nat.find hex ≠ s := fun h => hxs (h ▸ h0.2)
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hsk : s ≤ k := by omega
  have hnot : x ∉ C k := fun hx => Nat.find_min hex (by omega : k < Nat.find hex) ⟨hsk, hx⟩
  have hstep := hch k hsk (by omega)
  rw [← hk] at hstep
  rcases placed hstep hnot h0.2 with h | ⟨h1, h2⟩
  · rw [hs] at h; exact absurd h (by simp)
  · exact ⟨Nat.find hex, by omega, hle, h0.2, h1, h2⟩

theorem three (G : GateGraph n) (x : Fin n) (w : ℕ) (hs : G.src x = false)
    (hp : PriceLe G.BlackMove x w) : 3 ≤ w := by
  obtain ⟨L, hL, ⟨K, hKL, hxK⟩, hcard⟩ := hp
  obtain ⟨t, ht1, ht2, rfl⟩ := exists_cfg hKL
  obtain ⟨j0, hj0, hj0t, hx, hpx, hqx⟩ := first_place (cfg L) hs (Nat.zero_le t)
    (fun i _ hi => cfg_step hL i (by omega)) (by simp [cfg_zero]) hxK
  have hpx_lt : G.p x < x := G.p_lt x hs
  have hqx_lt : G.q x < x := G.q_lt x hs
  have hsub : ({x, G.p x, G.q x} : Finset (Fin n)) ⊆ cfg L j0 := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  have hc3 : ({x, G.p x, G.q x} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair (G.p_ne x hs)]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hpx_lt.ne', hqx_lt.ne'⟩
  calc 3 = ({x, G.p x, G.q x} : Finset (Fin n)).card := hc3.symm
    _ ≤ (cfg L j0).card := Finset.card_le_card hsub
    _ ≤ w := hcard _ (cfg_mem j0 (by omega) (by omega))

open Classical in

noncomputable def Anc (G : GateGraph n) (x : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun u => G.Desc u x)

theorem mem_Anc {G : GateGraph n} {x u : Fin n} : u ∈ Anc G x ↔ G.Desc u x := by
  simp [Anc]

theorem desc_p {G : GateGraph n} {x : Fin n} (hs : G.src x = false) : G.Desc (G.p x) x :=
  Relation.ReflTransGen.single ⟨hs, Or.inl rfl⟩

theorem desc_q {G : GateGraph n} {x : Fin n} (hs : G.src x = false) : G.Desc (G.q x) x :=
  Relation.ReflTransGen.single ⟨hs, Or.inr rfl⟩

theorem combine {G : GateGraph n} {x a b : Fin n} (D : Finset (Fin n)) (h : ℕ)
    (hdisj : ∀ u, G.Desc u a → ¬ G.Desc u b) (hax : ∀ u, G.Desc u a → G.Desc u x)
    (hbx : ∀ u, G.Desc u b → G.Desc u x) (hDa : ∃ u ∈ D, G.Desc u a)
    (hDb : h + 3 ≤ (D ∩ Anc G b).card) : h + 1 + 3 ≤ (D ∩ Anc G x).card := by
  have hd : Disjoint (D ∩ Anc G a) (D ∩ Anc G b) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    exact hdisj u (mem_Anc.1 (Finset.mem_inter.1 hu).2) (mem_Anc.1 (Finset.mem_inter.1 hu').2)
  have hsub : (D ∩ Anc G a) ∪ (D ∩ Anc G b) ⊆ D ∩ Anc G x := by
    intro u hu
    rcases Finset.mem_union.1 hu with hu | hu
    · exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hu).1,
        mem_Anc.2 (hax u (mem_Anc.1 (Finset.mem_inter.1 hu).2))⟩
    · exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hu).1,
        mem_Anc.2 (hbx u (mem_Anc.1 (Finset.mem_inter.1 hu).2))⟩
  have ha1 : 1 ≤ (D ∩ Anc G a).card := by
    obtain ⟨u, huD, hua⟩ := hDa
    exact Finset.card_pos.2 ⟨u, Finset.mem_inter.2 ⟨huD, mem_Anc.2 hua⟩⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd] at this
  omega

theorem claim (G : GateGraph n) (f : Fin n → ℕ) (hf0 : ∀ v, G.src v = true → f v = 0)
    (hf1 : ∀ v, G.src v = false → f v ≤ f (G.p v) + 1 ∧ f v ≤ f (G.q v) + 1)
    (C : ℕ → Finset (Fin n)) :
    ∀ h : ℕ, ∀ x : Fin n,
      (∀ v, G.Desc v x → G.src v = false → ∀ u, G.Desc u (G.p v) → ¬ G.Desc u (G.q v)) →
      h + 1 ≤ f x → ∀ s t : ℕ, s ≤ t → (∀ i, s ≤ i → i < t → Step G.BlackMove (C i) (C (i + 1))) →
      (∀ u ∈ C s, ¬ G.Desc u x) → x ∈ C t →
      ∃ j, s < j ∧ j ≤ t ∧ h + 3 ≤ (C j ∩ Anc G x).card := by
  classical
  intro h
  induction h with
  | zero =>
    intro x _ hfx s t hst hch hCs hxt
    have hs : G.src x = false := by
      cases hsx : G.src x with
      | false => rfl
      | true => have := hf0 x hsx; omega
    have hpx_lt : G.p x < x := G.p_lt x hs
    have hqx_lt : G.q x < x := G.q_lt x hs
    obtain ⟨j0, hj0, hj0t, hx, hpx, hqx⟩ := first_place C hs hst hch
      (fun hx => hCs x hx Relation.ReflTransGen.refl) hxt
    refine ⟨j0, hj0, hj0t, ?_⟩
    have hsub : ({x, G.p x, G.q x} : Finset (Fin n)) ⊆ C j0 ∩ Anc G x := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact Finset.mem_inter.2 ⟨hx, mem_Anc.2 Relation.ReflTransGen.refl⟩
      · exact Finset.mem_inter.2 ⟨hpx, mem_Anc.2 (desc_p hs)⟩
      · exact Finset.mem_inter.2 ⟨hqx, mem_Anc.2 (desc_q hs)⟩
    have hc3 : ({x, G.p x, G.q x} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair (G.p_ne x hs)]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hpx_lt.ne', hqx_lt.ne'⟩
    have := Finset.card_le_card hsub
    omega
  | succ h ih =>
    intro x htree hfx s t hst hch hCs hxt
    have hs : G.src x = false := by
      cases hsx : G.src x with
      | false => rfl
      | true => have := hf0 x hsx; omega
    obtain ⟨j0, hj0, hj0t, hx, hpx, hqx⟩ := first_place C hs hst hch
      (fun hx => hCs x hx Relation.ReflTransGen.refl) hxt
    have hfa : h + 1 ≤ f (G.p x) := by have := (hf1 x hs).1; omega
    have hfb : h + 1 ≤ f (G.q x) := by have := (hf1 x hs).2; omega
    have hax : ∀ u, G.Desc u (G.p x) → G.Desc u x := fun u hu => hu.trans (desc_p hs)
    have hbx : ∀ u, G.Desc u (G.q x) → G.Desc u x := fun u hu => hu.trans (desc_q hs)
    have hdisj : ∀ u, G.Desc u (G.p x) → ¬ G.Desc u (G.q x) :=
      htree x Relation.ReflTransGen.refl hs
    have htree_a : ∀ v, G.Desc v (G.p x) → G.src v = false → ∀ u, G.Desc u (G.p v) →
        ¬ G.Desc u (G.q v) := fun v hv => htree v (hax v hv)
    have htree_b : ∀ v, G.Desc v (G.q x) → G.src v = false → ∀ u, G.Desc u (G.p v) →
        ¬ G.Desc u (G.q v) := fun v hv => htree v (hbx v hv)

    let Pa : ℕ → Prop := fun i => s ≤ i ∧ ∀ u ∈ C i, ¬ G.Desc u (G.p x)
    let Pb : ℕ → Prop := fun i => s ≤ i ∧ ∀ u ∈ C i, ¬ G.Desc u (G.q x)
    have hPa_s : Pa s := ⟨le_refl s, fun u hu hua => hCs u hu (hax u hua)⟩
    have hPb_s : Pb s := ⟨le_refl s, fun u hu hub => hCs u hu (hbx u hub)⟩
    have hsj0 : s ≤ j0 := le_of_lt hj0
    have spa := Nat.findGreatest_spec (P := Pa) hsj0 hPa_s
    have spb := Nat.findGreatest_spec (P := Pb) hsj0 hPb_s
    have lea := Nat.findGreatest_le (P := Pa) j0
    have leb := Nat.findGreatest_le (P := Pb) j0
    have touched_a : ∀ i, Nat.findGreatest Pa j0 < i → i ≤ j0 → ∃ u ∈ C i, G.Desc u (G.p x) := by
      intro i hi hij
      have hn := Nat.findGreatest_is_greatest hi hij
      by_contra hne
      exact hn ⟨le_trans spa.1 (le_of_lt hi), fun u hu hua => hne ⟨u, hu, hua⟩⟩
    have touched_b : ∀ i, Nat.findGreatest Pb j0 < i → i ≤ j0 → ∃ u ∈ C i, G.Desc u (G.q x) := by
      intro i hi hij
      have hn := Nat.findGreatest_is_greatest hi hij
      by_contra hne
      exact hn ⟨le_trans spb.1 (le_of_lt hi), fun u hu hub => hne ⟨u, hu, hub⟩⟩
    have hna : Nat.findGreatest Pa j0 ≠ j0 := fun he => by
      have := spa.2 (G.p x) (by rw [he]; exact hpx); exact this Relation.ReflTransGen.refl
    have hnb : Nat.findGreatest Pb j0 ≠ j0 := fun he => by
      have := spb.2 (G.q x) (by rw [he]; exact hqx); exact this Relation.ReflTransGen.refl
    rcases le_total (Nat.findGreatest Pa j0) (Nat.findGreatest Pb j0) with hab | hba
    · obtain ⟨j, hj1, hj2, hjc⟩ := ih (G.q x) htree_b hfb (Nat.findGreatest Pb j0) j0 leb
        (fun i hi1 hi2 => hch i (le_trans spb.1 hi1) (by omega)) spb.2 hqx
      refine ⟨j, by have := spb.1; omega, by omega, ?_⟩
      exact combine (C j) h hdisj hax hbx (touched_a j (by omega) hj2) hjc
    · obtain ⟨j, hj1, hj2, hjc⟩ := ih (G.p x) htree_a hfa (Nat.findGreatest Pa j0) j0 lea
        (fun i hi1 hi2 => hch i (le_trans spa.1 hi1) (by omega)) spa.2 hpx
      refine ⟨j, by have := spa.1; omega, by omega, ?_⟩
      exact combine (C j) h (fun u hub hua => hdisj u hua hub) hbx hax
        (touched_b j (by omega) hj2) hjc

theorem tree_lower (G : GateGraph n) (f : Fin n → ℕ) (x : Fin n) (w : ℕ)
    (hf0 : ∀ v, G.src v = true → f v = 0)
    (hf1 : ∀ v, G.src v = false → f v ≤ f (G.p v) + 1 ∧ f v ≤ f (G.q v) + 1)
    (htree : ∀ v, G.Desc v x → G.src v = false → ∀ u, G.Desc u (G.p v) → ¬ G.Desc u (G.q v))
    (hfx : 1 ≤ f x) (hp : PriceLe G.BlackMove x w) : f x + 2 ≤ w := by
  obtain ⟨L, hL, ⟨K, hKL, hxK⟩, hcard⟩ := hp
  obtain ⟨t, ht1, ht2, rfl⟩ := exists_cfg hKL
  obtain ⟨j, hj0, hjt, hc⟩ := claim G f hf0 hf1 (cfg L) (f x - 1) x htree (by omega) 0 t
    (Nat.zero_le t) (fun i _ hi => cfg_step hL i (by omega)) (by simp [cfg_zero]) hxK
  calc f x + 2 = f x - 1 + 3 := by omega
    _ ≤ (cfg L j ∩ Anc G x).card := hc
    _ ≤ (cfg L j).card := Finset.card_le_card Finset.inter_subset_left
    _ ≤ w := hcard _ (cfg_mem j (by omega) (by omega))

end PEqualNP.Outside.L_lib_28387_aux

theorem PEqualNP.Outside.L_lib_28387 :
  ∀ (n : ℕ) (G : PEqualNP.Pebble.GateGraph n),
    (∀ h : Fin n → ℕ, (∀ v : Fin n, G.src v = false → h (G.p v) < h v ∧ h (G.q v) < h v) →
        ∀ x : Fin n, PEqualNP.Pebble.PriceLe G.BlackMove x (h x + 2)) ∧
    (∀ (x : Fin n) (w : ℕ), G.src x = false → PEqualNP.Pebble.PriceLe G.BlackMove x w → 3 ≤ w) ∧
    (∀ (d : Fin n → ℕ) (x : Fin n) (w : ℕ),
        (∀ v : Fin n, G.src v = true → d v = 0) →
        (∀ v : Fin n, G.src v = false → d v ≤ d (G.p v) + 1 ∧ d v ≤ d (G.q v) + 1) →
        (∀ v : Fin n, G.Desc v x → G.src v = false → ∀ u : Fin n, ¬ (G.Desc u (G.p v) ∧ G.Desc u (G.q v))) →
        1 ≤ d x → PEqualNP.Pebble.PriceLe G.BlackMove x w → d x + 2 ≤ w) := by
  intro n G
  exact ⟨fun h hh x => PEqualNP.Outside.L_lib_28387_aux.upper_price G h hh x,
    fun x w hs hp => PEqualNP.Outside.L_lib_28387_aux.three G x w hs hp,
    fun d x w hf0 hf1 htree hfx hp =>
      PEqualNP.Outside.L_lib_28387_aux.tree_lower G d x w hf0 hf1
        (fun v hv hs u h1 h2 => htree v hv hs u ⟨h1, h2⟩) hfx hp⟩
