import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_2317

def mult {d q : ℕ} (f : Fin d → Fin q) (c : Fin q) : ℕ := ∑ j, if f j = c then 1 else 0

lemma mult_eq_card {d q : ℕ} (f : Fin d → Fin q) (c : Fin q) :
    mult f c = (Finset.univ.filter (fun j => f j = c)).card := by
  unfold mult
  rw [Finset.card_filter]

lemma mult_add_le {d q : ℕ} (f g : Fin d → Fin q) (π : Equiv.Perm (Fin d))
    (h : ∀ j, f j ≠ g (π j)) (c : Fin q) : mult f c + mult g c ≤ d := by
  have h1 : mult g c = ∑ j, if g (π j) = c then 1 else 0 := by
    unfold mult
    exact (Equiv.sum_comp π (fun k => if g k = c then 1 else 0)).symm
  rw [h1]
  unfold mult
  rw [← Finset.sum_add_distrib]
  calc ∑ j, ((if f j = c then 1 else 0) + (if g (π j) = c then 1 else 0))
      ≤ ∑ _j : Fin d, 1 := by
        apply Finset.sum_le_sum
        intro j _
        by_cases h1 : f j = c
        · by_cases h2 : g (π j) = c
          · exact absurd (h1.trans h2.symm) (h j)
          · simp [h1, h2]
        · by_cases h2 : g (π j) = c <;> simp [h1, h2]
    _ = d := by simp

lemma mult_two {d q : ℕ} (f : Fin d → Fin q) (a b : Fin q) (hab : a ≠ b)
    (h : ∀ j, f j = a ∨ f j = b) : mult f a + mult f b = d := by
  unfold mult
  rw [← Finset.sum_add_distrib]
  have : ∀ j : Fin d, ((if f j = a then 1 else 0) + (if f j = b then 1 else 0) : ℕ) = 1 := by
    intro j
    rcases h j with h1 | h1
    · simp [h1, hab]
    · simp [h1, hab.symm]
  rw [Finset.sum_congr rfl (fun j _ => this j)]
  simp

lemma exists_perm {d q : ℕ} (a b : Fin d → Fin q)
    (h : ∀ c, mult a c + mult b c ≤ d) :
    ∃ π : Equiv.Perm (Fin d), ∀ j, a j ≠ b (π j) := by
  let t : Fin d → Finset (Fin d) := fun j => Finset.univ.filter (fun k => ¬ b k = a j)
  have hall : ∀ s : Finset (Fin d), s.card ≤ (s.biUnion t).card := by
    intro s
    by_cases hs : ∃ j1 ∈ s, ∃ j2 ∈ s, a j1 ≠ a j2
    · obtain ⟨j1, h1, j2, h2, hne⟩ := hs
      have : s.biUnion t = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro k
        rw [Finset.mem_biUnion]
        by_cases hk : b k = a j1
        · refine ⟨j2, h2, ?_⟩
          simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]
          intro hk2
          exact hne (hk.symm.trans hk2)
        · exact ⟨j1, h1, by simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]; exact hk⟩
      rw [this]
      simpa using Finset.card_le_univ s
    · push_neg at hs
      rcases s.eq_empty_or_nonempty with rfl | ⟨j0, hj0⟩
      · simp
      · have hsub : s ⊆ Finset.univ.filter (fun j => a j = a j0) := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hs j hj j0 hj0
        have hsub2 : t j0 ⊆ s.biUnion t := Finset.subset_biUnion_of_mem t hj0
        have h3 := h (a j0)
        rw [mult_eq_card, mult_eq_card] at h3
        have h4 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
          (fun k => b k = a j0)
        have h5 : (t j0).card = (Finset.univ.filter (fun k => ¬ b k = a j0)).card := rfl
        have h6 : (Finset.univ : Finset (Fin d)).card = d := by simp
        have h7 := Finset.card_le_card hsub
        have h8 := Finset.card_le_card hsub2
        omega
  obtain ⟨g, hginj, hgt⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  have hb : Function.Bijective g := Finite.injective_iff_bijective.1 hginj
  refine ⟨Equiv.ofBijective g hb, fun j => ?_⟩
  have := hgt j
  simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at this
  show a j ≠ b (g j)
  exact fun h => this h.symm

lemma exists_f (d : ℕ) {q : ℕ} : ∀ (T F : Finset (Fin q)) (cap : Fin q → ℕ),
    F ⊆ T → F.card ≤ d → (∀ c ∈ F, 1 ≤ cap c) → d ≤ ∑ c ∈ T, cap c →
    ∃ f : Fin d → Fin q, (∀ j, f j ∈ T) ∧ (∀ c, mult f c ≤ cap c) ∧ ∀ c ∈ F, ∃ j, f j = c := by
  induction d with
  | zero =>
    intro T F cap hFT hF hcap hs
    refine ⟨fun j => j.elim0, fun j => j.elim0, fun c => by simp [mult], ?_⟩
    intro c hc
    have : F = ∅ := Finset.card_eq_zero.1 (by omega)
    simp [this] at hc
  | succ d ih =>
    intro T F cap hFT hF hcap hs
    classical
    obtain ⟨c, hcT, hcpos, hcF⟩ : ∃ c ∈ T, 1 ≤ cap c ∧ (F.Nonempty → c ∈ F) := by
      by_cases hFn : F.Nonempty
      · obtain ⟨c, hc⟩ := hFn
        exact ⟨c, hFT hc, hcap c hc, fun _ => hc⟩
      · have : ∑ c ∈ T, cap c ≠ 0 := by omega
        obtain ⟨c, hc, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
        exact ⟨c, hc, by omega, fun h => absurd h hFn⟩
    obtain ⟨cap', hc1, hc2⟩ : ∃ cap' : Fin q → ℕ, cap' c = cap c - 1 ∧ ∀ x, x ≠ c → cap' x = cap x :=
      ⟨fun x => if x = c then cap x - 1 else cap x, by simp, fun x hx => by simp [hx]⟩
    have hFd : (F.erase c).card ≤ d := by
      by_cases hFn : F.Nonempty
      · rw [Finset.card_erase_of_mem (hcF hFn)]; omega
      · have : F = ∅ := Finset.not_nonempty_iff_eq_empty.1 hFn
        subst this; simp
    have hsum : d ≤ ∑ x ∈ T, cap' x := by
      have h1 := Finset.add_sum_erase T cap hcT
      have h2 := Finset.add_sum_erase T cap' hcT
      have h3 : ∑ x ∈ T.erase c, cap' x = ∑ x ∈ T.erase c, cap x := by
        apply Finset.sum_congr rfl
        intro x hx
        exact hc2 x (Finset.ne_of_mem_erase hx)
      omega
    obtain ⟨f', hf1, hf2, hf3⟩ := ih T (F.erase c) cap'
      (fun x hx => hFT (Finset.mem_of_mem_erase hx)) hFd
      (fun x hx => by
        rw [hc2 x (Finset.ne_of_mem_erase hx)]
        exact hcap x (Finset.mem_of_mem_erase hx)) hsum
    refine ⟨Fin.cons c f', ?_, ?_, ?_⟩
    · exact Fin.forall_fin_succ.2 ⟨by simpa using hcT, fun i => by simpa using hf1 i⟩
    · intro x
      have hm : mult (Fin.cons c f' : Fin (d+1) → Fin q) x
          = (if c = x then 1 else 0) + mult f' x := by
        unfold mult
        rw [Fin.sum_univ_succ]
        simp
      rw [hm]
      by_cases hx : x = c
      · rw [hx]
        have := hf2 c
        rw [hc1] at this
        simp
        omega
      · have hcx : ¬ c = x := fun h => hx h.symm
        have := hf2 x
        rw [hc2 x hx] at this
        rw [if_neg hcx]
        omega
    · intro x hx
      by_cases hxc : x = c
      · exact ⟨0, by simp [hxc]⟩
      · obtain ⟨j, hj⟩ := hf3 x (Finset.mem_erase.2 ⟨hxc, hx⟩)
        exact ⟨j.succ, by simpa using hj⟩

lemma foldl_inv {α : Type} (g : α → α) (P : α → Prop) (hP : ∀ a, P a → P (g a)) :
    ∀ (l : List ℕ) (a0 : α), P a0 → P (l.foldl (fun a _ => g a) a0)
  | [], _, h => h
  | _ :: l, a0, h => foldl_inv g P hP l (g a0) (hP a0 h)

lemma foldl_succ {α : Type} (g : α → α) (a0 : α) (k : ℕ) :
    (List.range (k+1)).foldl (fun a _ => g a) a0 = g ((List.range k).foldl (fun a _ => g a) a0) := by
  rw [List.range_succ, List.foldl_append]
  rfl

lemma fix_foldl {n q : ℕ} (g : (Fin n → Finset (Fin q)) → (Fin n → Finset (Fin q)))
    (hg : ∀ a v, g a v ⊆ a v) (a0 : Fin n → Finset (Fin q)) :
    g ((List.range (n*q)).foldl (fun a _ => g a) a0)
      = (List.range (n*q)).foldl (fun a _ => g a) a0 := by
  let s : (Fin n → Finset (Fin q)) → ℕ := fun a => ∑ v, (a v).card
  let A : ℕ → (Fin n → Finset (Fin q)) := fun k => (List.range k).foldl (fun a _ => g a) a0
  have hA : ∀ k, A (k+1) = g (A k) := fun k => foldl_succ g a0 k
  have hs0 : s a0 ≤ n * q := by
    calc s a0 ≤ ∑ _v : Fin n, q :=
          Finset.sum_le_sum (fun v _ => by simpa using Finset.card_le_univ (a0 v))
      _ = n * q := by simp
  have key : ∀ k, A (k+1) = A k ∨ s (A k) + k ≤ n * q := by
    intro k
    induction k with
    | zero => right; show s a0 + 0 ≤ n * q; omega
    | succ k ih =>
      by_cases h : A (k+1) = A k
      · left
        calc A (k+1+1) = g (A (k+1)) := hA (k+1)
          _ = g (A k) := by rw [h]
          _ = A (k+1) := (hA k).symm
      · right
        rcases ih with ih | ih
        · exact absurd ih h
        · have hlt : s (A (k+1)) < s (A k) := by
            rw [hA k]
            have hne : g (A k) ≠ A k := by rw [← hA k]; exact h
            obtain ⟨v, hv⟩ : ∃ v, g (A k) v ≠ A k v := by
              by_contra hcon
              push_neg at hcon
              exact hne (funext hcon)
            show ∑ v, (g (A k) v).card < ∑ v, (A k v).card
            apply Finset.sum_lt_sum
            · intro w _
              exact Finset.card_le_card (hg _ w)
            · exact ⟨v, Finset.mem_univ v,
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hg _ v, hv⟩)⟩
          omega
  show g (A (n*q)) = A (n*q)
  rcases key (n*q) with h | h
  · exact (hA _).symm.trans h
  · have h0 : s (A (n*q)) = 0 := by omega
    have h0' : ∑ v, (A (n*q) v).card = 0 := h0
    funext v
    apply Finset.Subset.antisymm (hg _ v)
    have hv := Finset.sum_eq_zero_iff.1 h0' v (Finset.mem_univ v)
    rw [Finset.card_eq_zero.1 hv]
    exact Finset.empty_subset _

end PEqualNP.Outside.L_lib_2317

open PEqualNP.Outside.L_lib_2317 in

theorem PEqualNP.Outside.L_lib_2317 : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (n q d : Nat), 2 ≤ d →
    ∀ (E : Fin n → Fin n → Prop), (∀ u v, E u v → u.val < v.val) →
    ∀ (L S : Fin n → Finset (Fin q)) (marked : Finset (Fin n)),
      let initial := fun v => if v ∈ marked then L v ∩ S v else L v
      let prune := fun (D : Fin n → Finset (Fin q)) v =>
        (D v).filter (fun c => ¬ ∃ u, (E u v ∨ E v u) ∧ D u = {c})
      let D := (List.range (n*q)).foldl (fun a _ => prune a) initial
      (∃ (π : Fin n → Fin n → Equiv.Perm (Fin d)) (f : Fin n → Fin d → Fin q),
        (∀ u j, f u j ∈ L u) ∧
        (∀ u v, E u v → ∀ j, f u j ≠ f v (π u v j)) ∧
        ∀ u ∈ marked, ∀ c, c ∈ S u ↔ ∃ j, f u j = c) ↔
      (∀ u, (D u).Nonempty) ∧
      (∀ u ∈ marked, D u = S u ∧ (S u).card ≤ d) ∧
      (d % 2 = 0 ∨ ∃ pick : Fin n → Fin q,
        (∀ u, (D u).card = 2 → pick u ∈ D u) ∧
        ∀ u v, E u v → (D u).card = 2 → (D v).card = 2 → pick u ≠ pick v)
  ) := by
  intro n q d hd E hE L S marked initial prune D
  have hmem : ∀ a v c, c ∈ prune a v ↔ c ∈ a v ∧ ¬ ∃ u, (E u v ∨ E v u) ∧ a u = {c} := by
    intro a v c
    simp only [prune, Finset.mem_filter]
  have hinit : ∀ v c, c ∈ initial v ↔ c ∈ L v ∧ (v ∈ marked → c ∈ S v) := by
    intro v c
    by_cases h : v ∈ marked <;> simp [initial, h]
  have hg : ∀ a v, prune a v ⊆ a v := fun a v c hc => ((hmem a v c).1 hc).1
  have hfixD : prune D = D := fix_foldl prune hg initial
  have hsubD : ∀ v, D v ⊆ initial v :=
    foldl_inv prune (fun a => ∀ v, a v ⊆ initial v) (fun a ha v => (hg a v).trans (ha v))
      (List.range (n*q)) initial (fun v => Finset.Subset.refl _)
  have hfix : ∀ v c, c ∈ D v → ¬ ∃ u, (E u v ∨ E v u) ∧ D u = {c} := by
    intro v c hc
    have h2 : c ∈ prune D v := by rw [hfixD]; exact hc
    exact ((hmem D v c).1 h2).2
  constructor
  · rintro ⟨π, f, hL, hE', hS⟩
    have hd0 : 0 < d := by omega
    have hstep : ∀ a : Fin n → Finset (Fin q), (∀ v j, f v j ∈ a v) →
        ∀ v j, f v j ∈ prune a v := by
      intro a ha v j
      rw [hmem]
      refine ⟨ha v j, ?_⟩
      rintro ⟨u, huv | hvu, hu⟩
      · have h1 := hE' u v huv ((π u v).symm j)
        have h2 : f u ((π u v).symm j) ∈ a u := ha u _
        rw [hu, Finset.mem_singleton] at h2
        apply h1
        rw [Equiv.apply_symm_apply]
        exact h2
      · have h1 := hE' v u hvu j
        have h2 : f u (π v u j) ∈ a u := ha u _
        rw [hu, Finset.mem_singleton] at h2
        exact h1 h2.symm
    have hsupp : ∀ v j, f v j ∈ D v :=
      foldl_inv prune (fun a => ∀ v j, f v j ∈ a v) hstep (List.range (n*q)) initial
        (fun v j => (hinit v _).2 ⟨hL v j, fun hv => (hS v hv _).2 ⟨j, rfl⟩⟩)
    refine ⟨fun u => ⟨f u ⟨0, hd0⟩, hsupp u _⟩, ?_, ?_⟩
    · intro u hu
      have hDS : D u = S u := by
        apply Finset.Subset.antisymm
        · intro c hc
          exact ((hinit u c).1 (hsubD u hc)).2 hu
        · intro c hc
          obtain ⟨j, rfl⟩ := (hS u hu c).1 hc
          exact hsupp u j
      refine ⟨hDS, ?_⟩
      calc (S u).card ≤ (Finset.univ.image (f u)).card := by
            apply Finset.card_le_card
            intro c hc
            obtain ⟨j, rfl⟩ := (hS u hu c).1 hc
            exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩
        _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
        _ = d := by simp
    · by_cases hdev : d % 2 = 0
      · exact Or.inl hdev
      · right
        have hex : ∀ u, ∃ p : Fin q, (D u).card = 2 → p ∈ D u ∧ d < 2 * mult (f u) p := by
          intro u
          by_cases h2 : (D u).card = 2
          · obtain ⟨a, b, hab, hD⟩ := Finset.card_eq_two.1 h2
            have hj : ∀ j, f u j = a ∨ f u j = b := by
              intro j
              have := hsupp u j
              rw [hD] at this
              simpa using this
            have hm := mult_two (f u) a b hab hj
            by_cases ha : d < 2 * mult (f u) a
            · exact ⟨a, fun _ => ⟨by rw [hD]; simp, ha⟩⟩
            · refine ⟨b, fun _ => ⟨by rw [hD]; simp, ?_⟩⟩
              omega
          · exact ⟨f u ⟨0, hd0⟩, fun h => absurd h h2⟩
        choose pick hpick using hex
        refine ⟨pick, fun u hu => (hpick u hu).1, ?_⟩
        intro u v huv hu hv heq
        have h1 := (hpick u hu).2
        have h2 := (hpick v hv).2
        have h3 := mult_add_le (f u) (f v) (π u v) (hE' u v huv) (pick u)
        rw [heq] at h1 h3
        omega
  · rintro ⟨hne, hmk, hpick⟩
    obtain ⟨bon, B1, B2, B3⟩ : ∃ bon : Fin n → Fin q → Prop,
        (∀ u c, bon u c → d % 2 = 1 ∧ c ∈ D u ∧ (D u).card = 2) ∧
        (∀ u v c, E u v → bon u c → bon v c → False) ∧
        (∀ u, d % 2 = 1 → (D u).card = 2 → ∃ c, c ∈ D u ∧ bon u c) := by
      rcases hpick with h0 | ⟨pk, hpk1, hpk2⟩
      · exact ⟨fun _ _ => False, fun u c h => h.elim, fun u v c _ h _ => h,
          fun u h1 _ => absurd h0 (by omega)⟩
      · refine ⟨fun u c => d % 2 = 1 ∧ (D u).card = 2 ∧ pk u = c, ?_, ?_, ?_⟩
        · rintro u c ⟨h1, h2, rfl⟩
          exact ⟨h1, hpk1 u h2, h2⟩
        · rintro u v c huv ⟨_, h2, h3⟩ ⟨_, h4, h5⟩
          exact hpk2 u v huv h2 h4 (h3.trans h5.symm)
        · intro u h1 h2
          exact ⟨pk u, hpk1 u h2, h1, h2, rfl⟩
    classical
    obtain ⟨cap, hcap⟩ : ∃ cap : Fin n → Fin q → ℕ, ∀ u c, cap u c =
        if c ∈ D u then (if D u = {c} then d else d / 2 + (if bon u c then 1 else 0)) else 0 :=
      ⟨_, fun _ _ => rfl⟩
    have hcapd : ∀ u c, cap u c ≤ d := by
      intro u c
      rw [hcap]
      split_ifs <;> omega
    have hcap0 : ∀ u c, c ∉ D u → cap u c = 0 := by
      intro u c h
      rw [hcap, if_neg h]
    have hcap1 : ∀ u c, c ∈ D u → D u ≠ {c} →
        cap u c = d / 2 + (if bon u c then 1 else 0) := by
      intro u c h h'
      rw [hcap, if_pos h, if_neg h']
    have hcapS : ∀ u c, D u = {c} → cap u c = d := by
      intro u c h
      rw [hcap, h]
      simp
    have hcaple : ∀ u c, c ∈ D u → d / 2 ≤ cap u c := by
      intro u c hc
      by_cases h : D u = {c}
      · rw [hcapS u c h]; omega
      · rw [hcap1 u c hc h]; omega
    have hC4 : ∀ u c, c ∈ D u → 1 ≤ cap u c := by
      intro u c hc
      have := hcaple u c hc
      omega
    have hC3 : ∀ u, d ≤ ∑ c ∈ D u, cap u c := by
      intro u
      have hcard : 1 ≤ (D u).card := Finset.card_pos.2 (hne u)
      by_cases h3 : 3 ≤ (D u).card
      · calc d ≤ 3 * (d / 2) := by omega
          _ ≤ (D u).card * (d / 2) := Nat.mul_le_mul_right _ h3
          _ = (D u).card • (d / 2) := by simp
          _ ≤ ∑ c ∈ D u, cap u c := Finset.card_nsmul_le_sum _ _ _ (fun c hc => hcaple u c hc)
      · have : (D u).card = 1 ∨ (D u).card = 2 := by omega
        rcases this with h1 | h2
        · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
          rw [ha, Finset.sum_singleton, hcapS u a ha]
        · obtain ⟨a, b, hab, hD⟩ := Finset.card_eq_two.1 h2
          have ma : a ∈ D u := by rw [hD]; simp
          have mb : b ∈ D u := by rw [hD]; simp
          have hna : D u ≠ {a} := by
            intro h
            rw [h] at mb
            exact hab (Finset.mem_singleton.1 mb).symm
          have hnb : D u ≠ {b} := by
            intro h
            rw [h] at ma
            exact hab (Finset.mem_singleton.1 ma)
          have e1 := hcap1 u a ma hna
          have e2 := hcap1 u b mb hnb
          rw [hD, Finset.sum_pair hab, e1, e2]
          by_cases hdo : d % 2 = 1
          · obtain ⟨c, hc, hbc⟩ := B3 u hdo h2
            have hc' : c = a ∨ c = b := by
              have := hc
              rw [hD] at this
              simpa using this
            rcases hc' with h | h
            · rw [h] at hbc
              rw [if_pos hbc]
              omega
            · rw [h] at hbc
              rw [if_pos hbc]
              omega
          · omega
    have hC2 : ∀ u v c, E u v → cap u c + cap v c ≤ d := by
      intro u v c huv
      by_cases hu : c ∈ D u
      · by_cases hv : c ∈ D v
        · have hnu : D u ≠ {c} := fun h => hfix v c hv ⟨u, Or.inl huv, h⟩
          have hnv : D v ≠ {c} := fun h => hfix u c hu ⟨v, Or.inr huv, h⟩
          rw [hcap1 u c hu hnu, hcap1 v c hv hnv]
          by_cases b1 : bon u c
          · by_cases b2 : bon v c
            · exact (B2 u v c huv b1 b2).elim
            · rw [if_pos b1, if_neg b2]
              have := (B1 u c b1).1
              omega
          · by_cases b2 : bon v c
            · rw [if_neg b1, if_pos b2]
              have := (B1 v c b2).1
              omega
            · rw [if_neg b1, if_neg b2]
              omega
        · rw [hcap0 v c hv]
          have := hcapd u c
          omega
      · rw [hcap0 u c hu]
        have := hcapd v c
        omega
    have hf : ∀ u, ∃ g : Fin d → Fin q, (∀ j, g j ∈ D u) ∧ (∀ c, mult g c ≤ cap u c) ∧
        (u ∈ marked → ∀ c ∈ D u, ∃ j, g j = c) := by
      intro u
      by_cases hu : u ∈ marked
      · obtain ⟨g, h1, h2, h3⟩ := exists_f d (D u) (D u) (cap u) (Finset.Subset.refl _)
          (by rw [(hmk u hu).1]; exact (hmk u hu).2) (fun c hc => hC4 u c hc) (hC3 u)
        exact ⟨g, h1, h2, fun _ => h3⟩
      · obtain ⟨g, h1, h2, h3⟩ := exists_f d (D u) ∅ (cap u) (Finset.empty_subset _)
          (by simp) (by simp) (hC3 u)
        exact ⟨g, h1, h2, fun h => absurd h hu⟩
    choose f hf1 hf2 hf3 using hf
    have hp : ∀ u v, ∃ π : Equiv.Perm (Fin d), E u v → ∀ j, f u j ≠ f v (π j) := by
      intro u v
      by_cases huv : E u v
      · obtain ⟨π, hπ⟩ := exists_perm (f u) (f v)
          (fun c => (Nat.add_le_add (hf2 u c) (hf2 v c)).trans (hC2 u v c huv))
        exact ⟨π, fun _ => hπ⟩
      · exact ⟨Equiv.refl _, fun h => absurd h huv⟩
    choose π hπ using hp
    refine ⟨π, f, ?_, ?_, ?_⟩
    · intro u j
      exact ((hinit u _).1 (hsubD u (hf1 u j))).1
    · intro u v huv j
      exact hπ u v huv j
    · intro u hu c
      constructor
      · intro hc
        exact hf3 u hu c (by rw [(hmk u hu).1]; exact hc)
      · rintro ⟨j, rfl⟩
        rw [← (hmk u hu).1]
        exact hf1 u j
