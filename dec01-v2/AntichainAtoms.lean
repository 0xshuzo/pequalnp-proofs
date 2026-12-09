import Mathlib
namespace MatchingRectangleFloor.BooleanAtoms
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

theorem sperner_finset {p : ℕ} (𝒜 : Finset (Finset (Fin p)))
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

end MatchingRectangleFloor.BooleanAtoms
namespace MatchingRectangleFloor.BooleanAtoms
open Finset
variable {C : Type} [Fintype C] [DecidableEq C]
theorem width (A : Finset (Finset C)) (anti : ∀ a∈A,∀ b∈A,a⊆b→a=b) :
    A.card ≤ (Fintype.card C).choose (Fintype.card C/2) := by
  classical
  let e := (Fintype.equivFin C).toEmbedding
  let f := fun a : Finset C => a.map e
  have inj : Function.Injective f := by
    intro a b eq
    ext v
    have z := Finset.ext_iff.mp eq (e v)
    simpa [f] using z
  have eA : (A.image f).card=A.card := card_image_of_injective _ inj
  rw [←eA]
  apply sperner_finset
  intro u hu v hv sub
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
  exact congrArg f (anti a ha b hb (by
    intro i hi
    have h := sub (show e i ∈ f a by simpa [f] using hi)
    simpa [f] using h))

theorem regular_bins (weight : Finset C→ℕ) (strict : ∀ a b,a⊆b→weight a=weight b→a=b) (n : ℕ) :
    (univ.filter (fun d : Finset C => weight d=n)).card ≤ (Fintype.card C).choose (Fintype.card C/2) := by
  apply width
  intro a ha b hb le
  exact strict a b le ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)

theorem radial_tail (m : ℕ) :
    2*(∑ i∈range m,1/((2*(i:ℚ)+1)*(2*i+3)))=1-1/(2*m+1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ,mul_add,ih]
    push_cast
    field_simp
    ring

/-- A finite collection of weights symmetrically located about the center. One
central fiber and at most two tails per offset give an absolute sum at most 2W. -/
theorem weighted_extent {J : Type} [Fintype J] (offset : J→ℕ) (m W : ℕ) (small : ∀ j,offset j≤m)
    (zero : (univ.filter fun i => offset i=0).card≤W)
    (later : ∀ u,0<u→(univ.filter fun i => offset i=u).card≤2*W) :
    (∑ j : J,if offset j=0 then (1:ℚ) else 1/((2*(offset j:ℚ)-1)*(2*offset j+1))) ≤ 2*W := by
  classical
  let G := fun u : ℕ => if u=0 then (1:ℚ) else 1/((2*(u:ℚ)-1)*(2*u+1))
  have split (j : J) : G (offset j)=∑ u∈range (m+1),if offset j=u then G u else 0 := by simp [show offset j<m+1 by have := small j;omega]
  change (∑ j : J,G (offset j))≤_
  rw [sum_congr rfl (fun j _ => split j),sum_comm,sum_range_succ']
  have bins (u : ℕ) : (∑ j : J,if offset j=u then G u else 0)=G u*(univ.filter fun j => offset j=u).card := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  simp only [bins]
  have bound : (∑ u∈range m,G (u+1)*(univ.filter fun j => offset j=u+1).card) ≤ (2*W)*∑ u∈range m,1/((2*(u:ℚ)+1)*(2*u+3)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro u _
    have h : (((univ.filter fun j => offset j=u+1).card:ℕ):ℚ) ≤ 2*W := by exact_mod_cast later (u+1) (by omega)
    have exactG : G (u+1)=1/((2*(u:ℚ)+1)*(2*u+3)) := by simp [G];ring
    rw [exactG,mul_comm]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have z := radial_tail m
  have non : 0≤(1:ℚ)/(2*m+1) := by positivity
  have x : (univ.filter (fun j => offset j=0)).card≤(W:ℚ) := by exact_mod_cast zero
  simp only [G,if_pos rfl,one_mul] at *
  nlinarith only [bound,x,congrArg (fun a : ℚ => a*W) z,mul_nonneg non (Nat.cast_nonneg W)]
end MatchingRectangleFloor.BooleanAtoms
