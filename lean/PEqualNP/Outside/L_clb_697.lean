import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_697_aux

private lemma exists_witness_M {p e g : ℕ} {A B : Finset (Finset (Fin p))}
    (hA : ∀ x ∈ A, x.card = e) (hB : ∀ y ∈ B, y.card = e + g)
    (hno1 : ∀ x ∈ A, ∀ y ∈ B, (x \ y).card ≠ 1)
    {x₀ y₀ : Finset (Fin p)} (hx₀A : x₀ ∈ A) (hy₀B : y₀ ∈ B) (hx₀y₀ : x₀ ⊆ y₀) :
    ∃ M : Finset (Fin p), x₀ ⊆ M ∧ M ⊆ y₀ ∧
      (∀ x ∈ A, x ⊆ M → x = x₀) ∧ (∀ y ∈ B, M ⊆ y → y = y₀) := by
  classical
  let F : Finset (Finset (Fin p)) :=
    y₀.powerset.filter (fun M => x₀ ⊆ M ∧ ∀ x ∈ A, x ⊆ M → x = x₀)
  have hx₀F : x₀ ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hx₀y₀, Finset.Subset.rfl, ?_⟩
    intro x hxA hxx₀
    exact Finset.eq_of_subset_of_card_le hxx₀ (by rw [hA x hxA, hA x₀ hx₀A])
  obtain ⟨M, hMF, hMmax⟩ := Finset.exists_max_image F Finset.card ⟨x₀, hx₀F⟩
  have hM' := Finset.mem_filter.mp hMF
  have hMy₀ : M ⊆ y₀ := Finset.mem_powerset.mp hM'.1
  refine ⟨M, hM'.2.1, hMy₀, hM'.2.2, ?_⟩
  intro y hyB hMy
  by_contra hyne
  have hnsub : ¬ y₀ ⊆ y := by
    intro hsub
    exact hyne (Finset.eq_of_subset_of_card_le hsub (by rw [hB y hyB, hB y₀ hy₀B])).symm
  obtain ⟨v, hvy₀, hvny⟩ := Finset.not_subset.mp hnsub
  have hvnM : v ∉ M := fun hvM => hvny (hMy hvM)
  let M' : Finset (Fin p) := insert v M
  have hM'sub : M' ⊆ y₀ := Finset.insert_subset hvy₀ hMy₀
  have hx₀M' : x₀ ⊆ M' := hM'.2.1.trans (Finset.subset_insert v M)
  have hM'card : M.card < M'.card := by
    rw [Finset.card_insert_of_notMem hvnM]
    omega
  have hM'notF : M' ∉ F := fun h => Nat.not_lt.mpr (hMmax M' h) hM'card
  have hex : ∃ x ∈ A, x ⊆ M' ∧ x ≠ x₀ := by
    by_contra hno
    exact hM'notF (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM'sub, hx₀M',
      fun x hxA hxM' => by by_contra hne; exact hno ⟨x, hxA, hxM', hne⟩⟩)
  obtain ⟨x, hxA, hxM', hxne⟩ := hex
  have hvx : v ∈ x := by
    by_contra hvnx
    have hxM : x ⊆ M := by
      intro u hux
      rcases Finset.mem_insert.mp (hxM' hux) with rfl | huM
      · exact absurd hux hvnx
      · exact huM
    exact hxne (hM'.2.2 x hxA hxM)
  have hsd_eq : x \ y = {v} := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨hux, huny⟩
      rcases Finset.mem_insert.mp (hxM' hux) with rfl | huM
      · rfl
      · exact absurd (hMy huM) huny
    · rintro rfl
      exact ⟨hvx, hvny⟩
  have hcard1 : (x \ y).card = 1 := by rw [hsd_eq, Finset.card_singleton]
  exact hno1 x hxA y hyB hcard1

private lemma local_lym_mul {p r : ℕ} (𝒜 : Finset (Finset (Fin p)))
    (hsized : ∀ s ∈ 𝒜, s.card = r + 1) :
    𝒜.card * (r + 1) ≤
      (𝒜.biUnion (fun s => s.image (fun a => s.erase a))).card * (p - r) := by
  classical
  let shA := 𝒜.biUnion (fun s => s.image (fun a => s.erase a))
  let E := (𝒜 ×ˢ shA).filter (fun q => q.2 ⊆ q.1)
  have hE_lhs : 𝒜.card * (r + 1) ≤ E.card := by
    have hsum : ∑ s ∈ 𝒜, (shA.filter (fun t => t ⊆ s)).card = E.card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.card_filter]
    rw [← hsum]
    calc 𝒜.card * (r + 1) = ∑ _s ∈ 𝒜, (r + 1) := by simp
      _ ≤ ∑ s ∈ 𝒜, (shA.filter (fun t => t ⊆ s)).card := by
        refine Finset.sum_le_sum fun s hs => ?_
        have hinj : Set.InjOn (fun a => s.erase a) (s : Set (Fin p)) := by
          intro a ha b hb heq
          by_contra hne
          have hmem : a ∈ s.erase b := Finset.mem_erase.mpr ⟨hne, ha⟩
          dsimp only at heq
          rw [← heq] at hmem
          exact (Finset.mem_erase.mp hmem).1 rfl
        have hsub : s.image (fun a => s.erase a) ⊆ shA.filter (fun t => t ⊆ s) := by
          intro t ht
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
          refine Finset.mem_filter.mpr ⟨?_, Finset.erase_subset a s⟩
          exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image_of_mem _ ha⟩
        calc r + 1 = s.card := (hsized s hs).symm
          _ = (s.image (fun a => s.erase a)).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (shA.filter (fun t => t ⊆ s)).card := Finset.card_le_card hsub
  have hE_rhs : E.card ≤ shA.card * (p - r) := by
    have hsum : ∑ t ∈ shA, (𝒜.filter (fun s => t ⊆ s)).card = E.card := by
      rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.card_filter]
    rw [← hsum]
    calc ∑ t ∈ shA, (𝒜.filter (fun s => t ⊆ s)).card
        ≤ ∑ _t ∈ shA, (p - r) := by
          refine Finset.sum_le_sum fun t ht => ?_
          obtain ⟨s0, hs0, ht0⟩ := Finset.mem_biUnion.mp ht
          obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.mp ht0
          have htcard : (s0.erase a0).card = r := by
            rw [Finset.card_erase_of_mem ha0, hsized s0 hs0]; omega
          have hsub : 𝒜.filter (fun s => s0.erase a0 ⊆ s) ⊆
              ((s0.erase a0)ᶜ).image (fun a => insert a (s0.erase a0)) := by
            intro s hs
            have hsA := (Finset.mem_filter.mp hs).1
            have hts := (Finset.mem_filter.mp hs).2
            have hdiff_card : (s \ s0.erase a0).card = 1 := by
              have hadd := Finset.card_sdiff_add_card_eq_card hts
              rw [hsized s hsA, htcard] at hadd; omega
            obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hdiff_card
            have ha_mem : a ∈ s \ s0.erase a0 := by rw [ha_eq]; exact Finset.mem_singleton_self a
            have has : a ∈ s := (Finset.mem_sdiff.mp ha_mem).1
            have hant : a ∉ s0.erase a0 := (Finset.mem_sdiff.mp ha_mem).2
            refine Finset.mem_image.mpr ⟨a, Finset.mem_compl.mpr hant, ?_⟩
            ext u
            simp only [Finset.mem_insert]
            constructor
            · rintro (rfl | hut)
              · exact has
              · exact hts hut
            · intro hus
              by_cases hut : u ∈ s0.erase a0
              · exact Or.inr hut
              · have hu_sd : u ∈ s \ s0.erase a0 := Finset.mem_sdiff.mpr ⟨hus, hut⟩
                rw [ha_eq, Finset.mem_singleton] at hu_sd
                exact Or.inl hu_sd
          calc (𝒜.filter (fun s => s0.erase a0 ⊆ s)).card
              ≤ (((s0.erase a0)ᶜ).image (fun a => insert a (s0.erase a0))).card :=
                Finset.card_le_card hsub
            _ ≤ (s0.erase a0)ᶜ.card := Finset.card_image_le
            _ = p - r := by
                rw [Finset.card_compl, Fintype.card_fin, htcard]
      _ = shA.card * (p - r) := by simp
  exact hE_lhs.trans hE_rhs

private lemma lym_weight_le {p : ℕ} :
    ∀ (m : ℕ) (𝒜 : Finset (Finset (Fin p))),
      (∀ s ∈ 𝒜, s.card ≤ m) →
      (∀ s ∈ 𝒜, ∀ t ∈ 𝒜, s ⊆ t → s = t) →
      ∑ s ∈ 𝒜, s.card.factorial * (p - s.card).factorial ≤ p.factorial := by
  intro m
  induction m with
  | zero =>
    intro 𝒜 hm _
    have hsub : 𝒜 ⊆ {∅} := by
      intro s hs
      rw [Finset.mem_singleton]
      exact Finset.card_eq_zero.mp (Nat.le_zero.mp (hm s hs))
    calc ∑ s ∈ 𝒜, s.card.factorial * (p - s.card).factorial
        ≤ ∑ s ∈ ({∅} : Finset (Finset (Fin p))), s.card.factorial * (p - s.card).factorial :=
          Finset.sum_le_sum_of_subset hsub
      _ = p.factorial := by simp
  | succ r ih =>
    intro 𝒜 hm hanti
    by_cases htop_empty : (𝒜.filter (fun s => s.card = r + 1)) = ∅
    · refine ih 𝒜 (fun s hs => ?_) hanti
      have hne : s.card ≠ r + 1 := by
        intro heq
        have : s ∈ 𝒜.filter (fun s => s.card = r + 1) := Finset.mem_filter.mpr ⟨hs, heq⟩
        rw [htop_empty] at this
        exact Finset.notMem_empty s this
      have := hm s hs
      omega
    · have hrp : r + 1 ≤ p := by
        obtain ⟨s0, hs0⟩ := Finset.nonempty_iff_ne_empty.mpr htop_empty
        have hcard : s0.card = r + 1 := (Finset.mem_filter.mp hs0).2
        have hle : s0.card ≤ p := by simpa using Finset.card_le_univ s0
        omega
      classical
      let 𝒜top := 𝒜.filter (fun s => s.card = r + 1)
      let 𝒜low := 𝒜.filter (fun s => s.card ≤ r)
      let shTop := 𝒜top.biUnion (fun s => s.image (fun a => s.erase a))
      have hpart : 𝒜 = 𝒜low ∪ 𝒜top := by
        ext s
        simp only [𝒜low, 𝒜top, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hs
          have := hm s hs
          by_cases h : s.card = r + 1
          · exact Or.inr ⟨hs, h⟩
          · exact Or.inl ⟨hs, by omega⟩
        · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
      have hdisj_orig : Disjoint 𝒜low 𝒜top := by
        rw [Finset.disjoint_left]
        intro s h1 h2
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        omega
      have hsh_card : ∀ t ∈ shTop, t.card = r := by
        intro t ht
        obtain ⟨s, hs, ht'⟩ := Finset.mem_biUnion.mp ht
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht'
        rw [Finset.card_erase_of_mem ha, (Finset.mem_filter.mp hs).2]; omega
      have hdisj_new : Disjoint 𝒜low shTop := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        have htA := (Finset.mem_filter.mp ht1).1
        obtain ⟨s, hs, ht'⟩ := Finset.mem_biUnion.mp ht2
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht'
        have hsA := (Finset.mem_filter.mp hs).1
        have heq := hanti (s.erase a) htA s hsA (Finset.erase_subset a s)
        have hlt : (s.erase a).card < s.card := by
          rw [Finset.card_erase_of_mem ha, (Finset.mem_filter.mp hs).2]; omega
        rw [heq] at hlt
        exact lt_irrefl _ hlt
      have hanti_new : ∀ u ∈ 𝒜low ∪ shTop, ∀ v ∈ 𝒜low ∪ shTop, u ⊆ v → u = v := by
        intro u hu v hv huv
        rcases Finset.mem_union.mp hu with hu1 | hu2 <;> rcases Finset.mem_union.mp hv with hv1 | hv2
        · exact hanti u (Finset.mem_filter.mp hu1).1 v (Finset.mem_filter.mp hv1).1 huv
        · obtain ⟨s, hs, hv'⟩ := Finset.mem_biUnion.mp hv2
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv'
          have heq := hanti u (Finset.mem_filter.mp hu1).1 s (Finset.mem_filter.mp hs).1
            (huv.trans (Finset.erase_subset a s))
          have := (Finset.mem_filter.mp hu1).2
          have := (Finset.mem_filter.mp hs).2
          rw [heq] at *; omega
        · have hu_c := hsh_card u hu2
          have hv_c := (Finset.mem_filter.mp hv1).2
          have heq := Finset.eq_of_subset_of_card_le huv (by omega)
          rw [heq] at hu2
          exact absurd hu2 (Finset.disjoint_left.mp hdisj_new hv1)
        · exact Finset.eq_of_subset_of_card_le huv (by rw [hsh_card u hu2, hsh_card v hv2])
      have hm_new : ∀ s ∈ 𝒜low ∪ shTop, s.card ≤ r := by
        intro s hs
        rcases Finset.mem_union.mp hs with h1 | h2
        · exact (Finset.mem_filter.mp h1).2
        · exact le_of_eq (hsh_card s h2)
      have hih := ih (𝒜low ∪ shTop) hm_new hanti_new
      have hlym := local_lym_mul 𝒜top (fun s hs => (Finset.mem_filter.mp hs).2)
      have hwt_top :
          ∑ s ∈ 𝒜top, s.card.factorial * (p - s.card).factorial ≤
            ∑ t ∈ shTop, t.card.factorial * (p - t.card).factorial := by
        have hlhs : ∑ s ∈ 𝒜top, s.card.factorial * (p - s.card).factorial =
            𝒜top.card * ((r + 1).factorial * (p - (r + 1)).factorial) := by
          calc ∑ s ∈ 𝒜top, s.card.factorial * (p - s.card).factorial
              = ∑ _s ∈ 𝒜top, (r + 1).factorial * (p - (r + 1)).factorial :=
                Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2]
            _ = _ := by simp
        have hrhs : ∑ t ∈ shTop, t.card.factorial * (p - t.card).factorial =
            shTop.card * (r.factorial * (p - r).factorial) := by
          calc ∑ t ∈ shTop, t.card.factorial * (p - t.card).factorial
              = ∑ _t ∈ shTop, r.factorial * (p - r).factorial :=
                Finset.sum_congr rfl fun t ht => by rw [hsh_card t ht]
            _ = _ := by simp
        rw [hlhs, hrhs]
        have hfac1 : (r + 1).factorial = (r + 1) * r.factorial := Nat.factorial_succ r
        have hfac2 : (p - r).factorial = (p - r) * (p - (r + 1)).factorial := by
          have heq : p - r = (p - (r + 1)) + 1 := by omega
          rw [heq, Nat.factorial_succ]
        rw [hfac1, hfac2]
        calc 𝒜top.card * ((r + 1) * r.factorial * (p - (r + 1)).factorial)
            = (𝒜top.card * (r + 1)) * (r.factorial * (p - (r + 1)).factorial) := by ring
          _ ≤ (shTop.card * (p - r)) * (r.factorial * (p - (r + 1)).factorial) :=
              Nat.mul_le_mul_right _ hlym
          _ = shTop.card * (r.factorial * ((p - r) * (p - (r + 1)).factorial)) := by ring
      calc ∑ s ∈ 𝒜, s.card.factorial * (p - s.card).factorial
          = ∑ s ∈ 𝒜low, s.card.factorial * (p - s.card).factorial +
              ∑ s ∈ 𝒜top, s.card.factorial * (p - s.card).factorial := by
            rw [hpart, Finset.sum_union hdisj_orig]
        _ ≤ ∑ s ∈ 𝒜low, s.card.factorial * (p - s.card).factorial +
              ∑ t ∈ shTop, t.card.factorial * (p - t.card).factorial :=
            Nat.add_le_add_left hwt_top _
        _ = ∑ s ∈ 𝒜low ∪ shTop, s.card.factorial * (p - s.card).factorial :=
            (Finset.sum_union hdisj_new).symm
        _ ≤ p.factorial := hih

private lemma sperner_finset {p : ℕ} (𝒜 : Finset (Finset (Fin p)))
    (hanti : ∀ s ∈ 𝒜, ∀ t ∈ 𝒜, s ⊆ t → s = t) :
    𝒜.card ≤ Nat.choose p (p / 2) := by
  have hwt := lym_weight_le p 𝒜 (fun s _ => by simpa using Finset.card_le_univ s) hanti
  have hmul : 𝒜.card * p.factorial ≤ Nat.choose p (p / 2) * p.factorial := by
    calc 𝒜.card * p.factorial
        = ∑ _s ∈ 𝒜, p.factorial := by simp
      _ = ∑ s ∈ 𝒜, p.choose s.card * (s.card.factorial * (p - s.card).factorial) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          have hle : s.card ≤ p := by simpa using Finset.card_le_univ s
          have h := Nat.choose_mul_factorial_mul_factorial hle
          linarith
      _ ≤ ∑ s ∈ 𝒜, p.choose (p / 2) * (s.card.factorial * (p - s.card).factorial) :=
          Finset.sum_le_sum fun s _ => Nat.mul_le_mul_right _ (Nat.choose_le_middle s.card p)
      _ = p.choose (p / 2) * ∑ s ∈ 𝒜, s.card.factorial * (p - s.card).factorial :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ p.choose (p / 2) * p.factorial := Nat.mul_le_mul_left _ hwt
  exact Nat.le_of_mul_le_mul_right hmul (Nat.factorial_pos p)

private lemma card_le_middle {p e g : ℕ} (S : Finset (Finset (Fin p) × Finset (Fin p)))
    (hS : ∀ q ∈ S, q.1.card = e ∧ q.2.card = e + g ∧ q.1 ⊆ q.2)
    (hno1 : ∀ q ∈ S, ∀ r ∈ S, (q.1 \ r.2).card ≠ 1) :
    S.card ≤ Nat.choose p (p / 2) := by
  classical
  let A : Finset (Finset (Fin p)) := S.image Prod.fst
  let B : Finset (Finset (Fin p)) := S.image Prod.snd
  have hA : ∀ x ∈ A, x.card = e := by
    intro x hx
    obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hx
    exact (hS q hqS).1
  have hB : ∀ y ∈ B, y.card = e + g := by
    intro y hy
    obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hy
    exact (hS q hqS).2.1
  have hAB : ∀ x ∈ A, ∀ y ∈ B, (x \ y).card ≠ 1 := by
    intro x hx y hy
    obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨r, hrS, rfl⟩ := Finset.mem_image.mp hy
    exact hno1 q hqS r hrS
  have hexM : ∀ q : Finset (Fin p) × Finset (Fin p),
      ∃ M : Finset (Fin p), q ∈ S →
        q.1 ⊆ M ∧ M ⊆ q.2 ∧ (∀ x ∈ A, x ⊆ M → x = q.1) ∧ (∀ y ∈ B, M ⊆ y → y = q.2) := by
    intro q
    by_cases hq : q ∈ S
    · obtain ⟨M, hM⟩ := exists_witness_M hA hB hAB
        (Finset.mem_image_of_mem Prod.fst hq) (Finset.mem_image_of_mem Prod.snd hq) (hS q hq).2.2
      exact ⟨M, fun _ => hM⟩
    · exact ⟨∅, fun h => absurd h hq⟩
  choose M hM using hexM
  have hsub_eq : ∀ q₁ ∈ S, ∀ q₂ ∈ S, M q₁ ⊆ M q₂ → q₁ = q₂ := by
    intro q₁ hq₁ q₂ hq₂ hsub
    have h1 := hM q₁ hq₁
    have h2 := hM q₂ hq₂
    have hfst : q₁.1 = q₂.1 := h2.2.2.1 q₁.1 (Finset.mem_image_of_mem Prod.fst hq₁) (h1.1.trans hsub)
    have hsnd : q₂.2 = q₁.2 := h1.2.2.2 q₂.2 (Finset.mem_image_of_mem Prod.snd hq₂) (hsub.trans h2.2.1)
    exact Prod.ext hfst hsnd.symm
  have hinj : Set.InjOn M (S : Set (Finset (Fin p) × Finset (Fin p))) := by
    intro q₁ hq₁ q₂ hq₂ heq
    exact hsub_eq q₁ hq₁ q₂ hq₂ (le_of_eq heq)
  have hanti : ∀ s₁ ∈ S.image M, ∀ s₂ ∈ S.image M, s₁ ⊆ s₂ → s₁ = s₂ := by
    intro s₁ hs₁ s₂ hs₂ hsub
    obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp hs₁
    obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_image.mp hs₂
    exact congrArg M (hsub_eq q₁ hq₁ q₂ hq₂ hsub)
  rw [← Finset.card_image_of_injOn hinj]
  exact sperner_finset (S.image M) hanti

private lemma choose_succ_middle_le (m : ℕ) :
    Nat.choose (m + 1) ((m + 1) / 2) ≤ 2 * Nat.choose m (m / 2) := by
  by_cases hm : m = 0
  · subst hm; decide
  · have hpos : 0 < (m + 1) / 2 := by omega
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [hr, Nat.choose_succ_succ, Nat.succ_eq_add_one]
    have h1 := Nat.choose_le_middle r m
    have h2 := Nat.choose_le_middle (r + 1) m
    omega

private lemma choose_two_mul_succ (k : ℕ) :
    Nat.choose (2 * k + 2) (k + 1) = 2 * Nat.choose (2 * k + 1) k := by
  have hsymm : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
    have := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
    have heq : 2 * k + 1 - k = k + 1 := by omega
    rw [heq] at this
    exact this
  rw [Nat.choose_succ_succ, hsymm]
  omega

private lemma central_binom_rec (k : ℕ) :
    (k + 1) * Nat.choose (2 * k + 2) (k + 1) = 2 * (2 * k + 1) * Nat.choose (2 * k) k := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 2 * k + 2 by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
  have hsub1 : 2 * k + 2 - (k + 1) = k + 1 := by omega
  have hsub2 : 2 * k - k = k := by omega
  rw [hsub1] at h1
  rw [hsub2] at h2
  have hfac_n : (2 * k + 2).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hfac_k : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
  have hmul : (k + 1) * Nat.choose (2 * k + 2) (k + 1) * ((k + 1) * k.factorial * k.factorial) =
      2 * (2 * k + 1) * Nat.choose (2 * k) k * ((k + 1) * k.factorial * k.factorial) := by
    have hL : (k + 1) * Nat.choose (2 * k + 2) (k + 1) * ((k + 1) * k.factorial * k.factorial) =
        Nat.choose (2 * k + 2) (k + 1) * (k + 1).factorial * (k + 1).factorial := by
      rw [hfac_k]; ring
    have hR : 2 * (2 * k + 1) * Nat.choose (2 * k) k * ((k + 1) * k.factorial * k.factorial) =
        (2 * k + 2) * (2 * k + 1) * (Nat.choose (2 * k) k * k.factorial * k.factorial) := by
      ring
    rw [hL, hR, h1, h2, hfac_n]
  exact Nat.eq_of_mul_eq_mul_right (by positivity) hmul

private lemma middle_le_rhs :
    ∀ (g p : ℕ), 2 * g ≤ p + 1 → Nat.choose p (p / 2) * 4 ^ g ≤ Nat.choose (2 * g) g * 2 ^ p := by
  intro g
  cases g with
  | zero =>
    intro p _
    simp only [pow_zero, mul_one, Nat.choose_zero_right, one_mul]
    exact Nat.choose_le_two_pow p (p / 2)
  | succ k =>
    intro p hp
    obtain ⟨d, rfl⟩ : ∃ d, p = 2 * k + 1 + d := ⟨p - (2 * k + 1), by omega⟩
    clear hp
    induction d with
    | zero =>
      have hdiv : (2 * k + 1 + 0) / 2 = k := by omega
      simp only [add_zero, hdiv]
      have hpow : 4 ^ (k + 1) = 2 * 2 ^ (2 * k + 1) := by
        have h4 : (4 : ℕ) ^ (k + 1) = 2 ^ (2 * (k + 1)) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        rw [h4, show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
        ring
      have h2k : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [hpow, h2k, choose_two_mul_succ]
      ring_nf
      exact le_rfl
    | succ d ih =>
      have hstep := choose_succ_middle_le (2 * k + 1 + d)
      have hpow : 2 ^ (2 * k + 1 + (d + 1)) = 2 * 2 ^ (2 * k + 1 + d) := by
        rw [show 2 * k + 1 + (d + 1) = (2 * k + 1 + d) + 1 by omega, pow_succ]
        ring
      calc Nat.choose (2 * k + 1 + (d + 1)) ((2 * k + 1 + (d + 1)) / 2) * 4 ^ (k + 1)
          ≤ (2 * Nat.choose (2 * k + 1 + d) ((2 * k + 1 + d) / 2)) * 4 ^ (k + 1) :=
            Nat.mul_le_mul_right _ hstep
        _ = 2 * (Nat.choose (2 * k + 1 + d) ((2 * k + 1 + d) / 2) * 4 ^ (k + 1)) := by ring
        _ ≤ 2 * (Nat.choose (2 * (k + 1)) (k + 1) * 2 ^ (2 * k + 1 + d)) :=
            Nat.mul_le_mul_left 2 ih
        _ = Nat.choose (2 * (k + 1)) (k + 1) * 2 ^ (2 * k + 1 + (d + 1)) := by
            rw [hpow]; ring

private lemma image_preimage_succAbove {p' : ℕ} (i : Fin (p' + 1)) (s : Finset (Fin (p' + 1))) :
    (s.preimage (Fin.succAbove i) (Fin.succAbove_right_injective.injOn)).image (Fin.succAbove i) =
      s.erase i := by
  ext a
  simp only [Finset.mem_image, Finset.mem_preimage, Finset.mem_erase]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨Fin.succAbove_ne i j, hj⟩
  · rintro ⟨hne, ha⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
    exact ⟨j, ha, rfl⟩

private lemma card_preimage_succAbove_of_notMem {p' : ℕ} (i : Fin (p' + 1))
    {s : Finset (Fin (p' + 1))} (hi : i ∉ s) :
    (s.preimage (Fin.succAbove i) (Fin.succAbove_right_injective.injOn)).card = s.card := by
  have h1 := Finset.card_image_of_injective
    (s.preimage (Fin.succAbove i) (Fin.succAbove_right_injective.injOn))
    (Fin.succAbove_right_injective (p := i))
  rw [image_preimage_succAbove, Finset.erase_eq_of_notMem hi] at h1
  exact h1.symm

private lemma card_preimage_succAbove_of_mem {p' : ℕ} (i : Fin (p' + 1))
    {s : Finset (Fin (p' + 1))} (hi : i ∈ s) :
    (s.preimage (Fin.succAbove i) (Fin.succAbove_right_injective.injOn)).card = s.card - 1 := by
  have h1 := Finset.card_image_of_injective
    (s.preimage (Fin.succAbove i) (Fin.succAbove_right_injective.injOn))
    (Fin.succAbove_right_injective (p := i))
  rw [image_preimage_succAbove, Finset.card_erase_of_mem hi] at h1
  exact h1.symm

private lemma main_bound :
    ∀ (g p e : ℕ) (S : Finset (Finset (Fin p) × Finset (Fin p))), g ≤ p → e ≤ p - g →
      (∀ q ∈ S, q.1.card = e ∧ q.2.card = e + g ∧ q.1 ⊆ q.2) →
      (∀ q ∈ S, ∀ r ∈ S, (q.1 \ r.2).card ≠ 1) →
      S.card * 4 ^ g ≤ Nat.choose (2 * g) g * 2 ^ p := by
  intro g
  induction g with
  | zero =>
    intro p e S _ _ hS hno1
    have hsp := card_le_middle S hS hno1
    exact (Nat.mul_le_mul_right _ hsp).trans (middle_le_rhs 0 p (by omega))
  | succ k ih =>
    intro p e S hgp heg hS hno1
    by_cases hlarge : 2 * (k + 1) ≤ p + 1
    · have hsp := card_le_middle S hS hno1
      exact (Nat.mul_le_mul_right _ hsp).trans (middle_le_rhs (k + 1) p hlarge)
    · have hsmall : p ≤ 2 * k + 1 := by omega
      obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
      classical
      let Si : Fin (p' + 1) → Finset (Finset (Fin (p' + 1)) × Finset (Fin (p' + 1))) :=
        fun i => S.filter (fun q => i ∉ q.1 ∧ i ∈ q.2)
      have hSi_bound : ∀ i : Fin (p' + 1),
          (Si i).card * 4 ^ k ≤ Nat.choose (2 * k) k * 2 ^ p' := by
        intro i
        let fi : Finset (Fin (p' + 1)) × Finset (Fin (p' + 1)) →
            Finset (Fin p') × Finset (Fin p') := fun q =>
          (q.1.preimage (Fin.succAbove i) Fin.succAbove_right_injective.injOn,
           q.2.preimage (Fin.succAbove i) Fin.succAbove_right_injective.injOn)
        let T : Finset (Finset (Fin p') × Finset (Fin p')) := (Si i).image fi
        have hinj : Set.InjOn fi (Si i : Set _) := by
          intro q₁ hq₁ q₂ hq₂ heq
          have h1 := (Finset.mem_filter.mp hq₁).2
          have h2 := (Finset.mem_filter.mp hq₂).2
          have heq1 : (fi q₁).1 = (fi q₂).1 := congrArg Prod.fst heq
          have heq2 : (fi q₁).2 = (fi q₂).2 := congrArg Prod.snd heq
          have hfst : q₁.1 = q₂.1 := by
            have := congrArg (Finset.image (Fin.succAbove i)) heq1
            simpa [fi, image_preimage_succAbove, Finset.erase_eq_of_notMem h1.1,
              Finset.erase_eq_of_notMem h2.1] using this
          have hsnd : q₁.2 = q₂.2 := by
            have := congrArg (fun u => insert i (u.image (Fin.succAbove i))) heq2
            simpa [fi, image_preimage_succAbove, Finset.insert_erase h1.2,
              Finset.insert_erase h2.2] using this
          exact Prod.ext hfst hsnd
        have hTcard : T.card = (Si i).card := Finset.card_image_of_injOn hinj
        have hTprop : ∀ q' ∈ T, q'.1.card = e ∧ q'.2.card = e + k ∧ q'.1 ⊆ q'.2 := by
          intro q' hq'
          obtain ⟨q, hqSi, rfl⟩ := Finset.mem_image.mp hq'
          have hqS := (Finset.mem_filter.mp hqSi).1
          have hqi := (Finset.mem_filter.mp hqSi).2
          have hq := hS q hqS
          refine ⟨?_, ?_, ?_⟩
          · rw [card_preimage_succAbove_of_notMem i hqi.1, hq.1]
          · rw [card_preimage_succAbove_of_mem i hqi.2, hq.2.1]; omega
          · intro j hj
            rw [Finset.mem_preimage] at hj ⊢
            exact hq.2.2 hj
        have hTno1 : ∀ q' ∈ T, ∀ r' ∈ T, (q'.1 \ r'.2).card ≠ 1 := by
          intro q' hq' r' hr'
          obtain ⟨q, hqSi, rfl⟩ := Finset.mem_image.mp hq'
          obtain ⟨r, hrSi, rfl⟩ := Finset.mem_image.mp hr'
          have hqS := (Finset.mem_filter.mp hqSi).1
          have hqi := (Finset.mem_filter.mp hqSi).2
          have hrS := (Finset.mem_filter.mp hrSi).1
          have hsdiff : (fi q).1 \ (fi r).2 =
              (q.1 \ r.2).preimage (Fin.succAbove i) Fin.succAbove_right_injective.injOn := by
            ext j
            simp [fi]
          have hni : i ∉ q.1 \ r.2 := fun h => hqi.1 (Finset.mem_sdiff.mp h).1
          rw [hsdiff, card_preimage_succAbove_of_notMem i hni]
          exact hno1 q hqS r hrS
        have hih := ih p' e T (by omega) (by omega) hTprop hTno1
        rw [hTcard] at hih
        exact hih
      have hsum_eq : ∑ i : Fin (p' + 1), (Si i).card = S.card * (k + 1) := by
        calc ∑ i : Fin (p' + 1), (Si i).card
            = ∑ i : Fin (p' + 1), ∑ q ∈ S, if i ∉ q.1 ∧ i ∈ q.2 then 1 else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.card_filter]
          _ = ∑ q ∈ S, ∑ i : Fin (p' + 1), if i ∉ q.1 ∧ i ∈ q.2 then 1 else 0 :=
              Finset.sum_comm
          _ = ∑ q ∈ S, (q.2 \ q.1).card := by
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [← Finset.card_filter]
              congr 1
              ext i
              simp [Finset.mem_sdiff, and_comm]
          _ = ∑ _q ∈ S, (k + 1) := by
              refine Finset.sum_congr rfl fun q hq => ?_
              have h := hS q hq
              have hadd := Finset.card_sdiff_add_card_eq_card h.2.2
              rw [h.2.1, h.1] at hadd
              omega
          _ = S.card * (k + 1) := by simp
      have hsum_le : S.card * (k + 1) * 4 ^ k ≤ (p' + 1) * (Nat.choose (2 * k) k * 2 ^ p') := by
        rw [← hsum_eq, Finset.sum_mul]
        calc ∑ i : Fin (p' + 1), (Si i).card * 4 ^ k
            ≤ ∑ _i : Fin (p' + 1), Nat.choose (2 * k) k * 2 ^ p' :=
              Finset.sum_le_sum fun i _ => hSi_bound i
          _ = (p' + 1) * (Nat.choose (2 * k) k * 2 ^ p') := by simp
      have hrec := central_binom_rec k
      have hmul : (k + 1) * (2 * k + 1) * (S.card * 4 ^ (k + 1)) ≤
          (k + 1) * (2 * k + 1) * (Nat.choose (2 * (k + 1)) (k + 1) * 2 ^ (p' + 1)) := by
        have hstep1 : 4 * (2 * k + 1) * (S.card * (k + 1) * 4 ^ k) ≤
            4 * (2 * k + 1) * ((p' + 1) * (Nat.choose (2 * k) k * 2 ^ p')) :=
          Nat.mul_le_mul_left _ hsum_le
        have hLHS : 4 * (2 * k + 1) * (S.card * (k + 1) * 4 ^ k) =
            (k + 1) * (2 * k + 1) * (S.card * 4 ^ (k + 1)) := by
          rw [pow_succ]; ring
        have hRHS1 : 4 * (2 * k + 1) * ((p' + 1) * (Nat.choose (2 * k) k * 2 ^ p')) =
            (p' + 1) * ((2 * (2 * k + 1) * Nat.choose (2 * k) k) * (2 * 2 ^ p')) := by ring
        rw [← hrec] at hRHS1
        have h2pow : 2 * 2 ^ p' = 2 ^ (p' + 1) := by rw [pow_succ]; ring
        rw [h2pow] at hRHS1
        rw [hLHS, hRHS1] at hstep1
        have h2k : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [h2k]
        calc (k + 1) * (2 * k + 1) * (S.card * 4 ^ (k + 1))
            ≤ (p' + 1) * ((k + 1) * Nat.choose (2 * k + 2) (k + 1) * 2 ^ (p' + 1)) := hstep1
          _ ≤ (2 * k + 1) * ((k + 1) * Nat.choose (2 * k + 2) (k + 1) * 2 ^ (p' + 1)) :=
              Nat.mul_le_mul_right _ hsmall
          _ = (k + 1) * (2 * k + 1) * (Nat.choose (2 * k + 2) (k + 1) * 2 ^ (p' + 1)) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)

end PEqualNP.Outside.L_clb_697_aux

theorem PEqualNP.Outside.L_clb_697 : ∀ (p e g : ℕ) (S : Finset (Finset (Fin p) × Finset (Fin p))), g ≤ p → e ≤ p - g →
  (∀ q ∈ S, q.1.card = e ∧ q.2.card = e + g ∧ q.1 ⊆ q.2) →
  (∀ q ∈ S, ∀ r ∈ S, (q.1 \ r.2).card ≠ 1) →
  S.card * 4 ^ g ≤ Nat.choose (2 * g) g * 2 ^ p := by
  intro p e g S hgp heg hS hno1
  exact PEqualNP.Outside.L_clb_697_aux.main_bound g p e S hgp heg hS hno1
