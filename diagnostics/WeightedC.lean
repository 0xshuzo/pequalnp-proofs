import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_696_aux.Ordered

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

variable {V : Type} [DecidableEq V]
abbrev Pair (V : Type) := Finset V × Finset V

theorem force_one {x Y T : Finset V} {i : V} (near : x⊆insert i T) (sub : T⊆Y)
    (no1 : (x \ Y).card≠1) : x⊆Y := by
  intro z hz
  by_contra hn
  have zi : z=i := by
    rcases Finset.mem_insert.mp (near hz) with e|e
    · exact e
    · exact (hn (sub e)).elim
  subst z
  have eq : x \ Y={i} := by
    ext v
    constructor
    · intro hv
      obtain ⟨hx,nn⟩:=Finset.mem_sdiff.mp hv
      rcases Finset.mem_insert.mp (near hx) with e|e
      · exact Finset.mem_singleton.mpr e
      · exact (nn (sub e)).elim
    · intro hv
      rw [Finset.mem_singleton.mp hv]
      exact Finset.mem_sdiff.mpr ⟨hz,hn⟩
  exact no1 (by rw [eq,Finset.card_singleton])

def top (f : V→Nat) (v : V) (S : Finset V) := ∀ u∈S, f u ≤ f v
variable {J : Type} [DecidableEq J]

def picks (f : V→Nat) (X Y M : J→Finset V) (p : J) :=
  (X p).filter (fun i=> decide (∀ u∈Y p \ M p, f u ≤ f i))

theorem shadow_rigid {S : Finset J} (X Y M : J → Finset V)
    (left : ∀ p∈S,X p⊆M p) (right : ∀ p∈S,M p⊆Y p)
    (ownY : ∀ p∈S,∀ q∈S,M p⊆Y q → Y q=Y p)
    (anti : ∀ p∈S,∀ q∈S,M p⊆M q → p=q)
    (no1 : ∀ p∈S,∀ q∈S,(X p \ Y q).card≠1)
    {f : V→Nat} (inj : Function.Injective f) {p q : J} (hp : p∈S) (hq : q∈S)
    {i j : V} (hi : i∈picks f X Y M p) (hj : j∈picks f X Y M q)
    (sub : (M p).erase i ⊆ (M q).erase j) : p=q ∧ i=j := by
  obtain ⟨ip,seli⟩:=Finset.mem_filter.mp hi
  obtain ⟨jq,selj⟩:=Finset.mem_filter.mp hj
  have ii:=left p hp ip
  have jj:=left q hq jq
  have a : (M p).erase i ⊆ Y q := sub.trans ((Finset.erase_subset _ _).trans (right q hq))
  have ni : X p⊆insert i ((M p).erase i) := by rw [Finset.insert_erase ii]; exact left p hp
  have into:=force_one ni a (no1 p hp q hq)
  have columns : Y q=Y p := ownY p hp q hq (by
    intro v hv
    by_cases e : v=i
    · simpa [e] using into ip
    · exact a (Finset.mem_erase.mpr ⟨e,hv⟩))
  have same (e : i=j ∨ i∈(M q).erase j) : p=q := by
    apply anti p hp q hq
    intro v hv
    by_cases eq : v=i
    · subst v
      rcases e with ei|ei
      · simpa [ei] using jj
      · exact Finset.mem_of_mem_erase ei
    · exact Finset.mem_of_mem_erase (sub (Finset.mem_erase.mpr ⟨eq,hv⟩))
  by_cases eq : i=j
  · exact ⟨same (Or.inl eq),eq⟩
  have iout : i∉M q := by
    intro im
    have pq:=same (Or.inr (Finset.mem_erase.mpr ⟨eq,im⟩))
    subst q
    exact (Finset.mem_erase.mp (sub (Finset.mem_erase.mpr ⟨Ne.symm eq,jj⟩))).1 rfl
  have jout : j∉M p := by
    intro jm
    exact (Finset.mem_erase.mp (sub (Finset.mem_erase.mpr ⟨Ne.symm eq,jm⟩))).1 rfl
  have jy : j ∈ Y p := columns ▸ right q hq jj
  have h1:=of_decide_eq_true seli j (Finset.mem_sdiff.mpr ⟨jy,jout⟩)
  have h2:=of_decide_eq_true selj i (Finset.mem_sdiff.mpr ⟨into ip,iout⟩)
  exact (eq (inj (Nat.le_antisymm h2 h1))).elim

theorem weighted_shadow {n : Nat} (S : Finset J) (X Y M : J→Finset (Fin n))
    (left : ∀ p∈S,X p⊆M p) (right : ∀ p∈S,M p⊆Y p)
    (ownY : ∀ p∈S,∀ q∈S,M p⊆Y q → Y q=Y p)
    (anti : ∀ p∈S,∀ q∈S,M p⊆M q → p=q)
    (no1 : ∀ p∈S,∀ q∈S,(X p \ Y q).card≠1)
    (f : Fin n → Nat) (inj : Function.Injective f) :
    (∑ p∈S, (picks f X Y M p).card) ≤ Nat.choose n (n/2) := by
  classical
  let D := (S ×ˢ (Finset.univ : Finset (Fin n))).filter (fun t=>t.2∈picks f X Y M t.1)
  let key (t : J × Fin n) := (M t.1).erase t.2
  have rigid {u v} (hu : u∈D) (hv : v∈D) (cmp : key u ⊆ key v) : u=v := by
    obtain ⟨us,ui⟩:=Finset.mem_filter.mp hu
    obtain ⟨vs,vi⟩:=Finset.mem_filter.mp hv
    have z:=shadow_rigid X Y M left right ownY anti no1 inj (Finset.mem_product.mp us).1 (Finset.mem_product.mp vs).1 ui vi cmp
    exact Prod.ext z.1 z.2
  have hi : Set.InjOn key (↑D : Set (J × Fin n)) := fun _ h _ k eq=>rigid h k (le_of_eq eq)
  have ha : ∀ s∈D.image key,∀ t∈D.image key,s⊆t → s=t := by
    intro s hs t ht cmp
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hs
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp ht
    exact congrArg key (rigid hu hv cmp)
  have bound:=sperner_finset (D.image key) ha
  rw [Finset.card_image_of_injOn hi] at bound
  have hcard : D.card=∑p∈S,(picks f X Y M p).card := by
    simp only [D,Finset.card_filter,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro p _
    simp
  simpa [hcard] using bound

def up {n : Nat} (j : Fin n) := j.val
def down {n : Nat} (j : Fin n) := n-j.val
theorem up_inj {n : Nat} : Function.Injective (@up n) := Fin.val_injective
theorem down_inj {n : Nat} : Function.Injective (@down n) := by
  intro a b e
  apply Fin.ext
  dsimp [down] at e
  have h:=a.isLt
  have k:=b.isLt
  omega

end PEqualNP.Outside.L_clb_696_aux.Ordered


namespace PEqualNP.Outside.L_clb_696_aux.MaxOrder
variable {n : Nat}
abbrev Ω (n : Nat) := Equiv.Perm (Fin n)
def greatest (T : Finset (Fin n)) (i : Fin n) (f : Ω n) := ∀ u∈T, f u ≤ f i
def winning (T : Finset (Fin n)) (i : Fin n) := (Finset.univ : Finset (Ω n)).filter (fun f=>∀u∈T,f u ≤ f i)

theorem same {T : Finset (Fin n)} {i j : Fin n} (hi : i∈T) (hj : j∈T) :
    (winning T i).card=(winning T j).card := by
  classical
  have dir {a b : Fin n} (ha : a∈T) (hb : b∈T) : (winning T a).card≤(winning T b).card := by
    let e:=Equiv.swap a b
    apply Finset.card_le_card_of_injOn (fun f : Ω n => e.trans f)
    · intro f hf
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      intro v hv
      have ev : e v∈T := by
        by_cases va : v=a
        · simpa [va,e] using hb
        by_cases vb : v=b
        · simpa [vb,e] using ha
        simpa [e,Equiv.swap_apply_of_ne_of_ne va vb] using hv
      have z:=(Finset.mem_filter.mp hf).2 (e v) ev
      simpa [Equiv.trans_apply,e] using z
    · intro f hf g hg eq
      apply Equiv.ext
      intro x
      have z := congrArg (fun p : Ω n => p (e.symm x)) eq
      simpa using z
  exact Nat.le_antisymm (dir hi hj) (dir hj hi)

theorem max_one {T : Finset (Fin n)} (ne : T.Nonempty) (f : Ω n) :
    ∑ i∈T, (if ∀u∈T, f u ≤ f i then 1 else 0 : Nat) = 1 := by
  obtain ⟨v,hv,high⟩:=Finset.exists_max_image T (fun i=>f i) ne
  rw [Finset.sum_eq_single v]
  · exact if_pos high
  · intro b hb bv
    have bad : ¬∀u∈T, f u ≤ f b := by
      intro super
      exact bv (f.injective (le_antisymm (high b hb) (super v hv)))
    simp [bad]
  · exact fun no=>(no hv).elim

theorem wins_times {T : Finset (Fin n)} {i : Fin n} (inside : i∈T) :
    T.card*(winning T i).card=Fintype.card (Ω n) := by
  classical
  calc
    T.card*(winning T i).card = ∑ j∈T,(winning T i).card := by simp
    _ = ∑ j∈T,(winning T j).card := by
      apply Finset.sum_congr rfl
      intro j hj
      exact same inside hj
    _ = ∑ j∈T,∑ f : Ω n, (if ∀v∈T,f v ≤ f j then 1 else 0 : Nat) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [winning,Finset.card_filter]
    _ = ∑ f : Ω n, ∑ j∈T,(if ∀v∈T,f v ≤ f j then 1 else 0 : Nat) := Finset.sum_comm
    _ = Fintype.card (Ω n) := by
      simp_rw [max_one ⟨i,inside⟩]
      simp
end PEqualNP.Outside.L_clb_696_aux.MaxOrder

namespace PEqualNP.Outside.L_clb_696_aux.Ordered
variable {J : Type} [DecidableEq J]
def wt (n r : Nat) := r.factorial*(n-r).factorial
theorem lym_shadow {n : Nat} (S : Finset J) (X Y M : J→Finset (Fin n))
    (left : ∀ p∈S,X p⊆M p) (right : ∀ p∈S,M p⊆Y p)
    (ownY : ∀ p∈S,∀ q∈S,M p⊆Y q → Y q=Y p)
    (anti : ∀ p∈S,∀ q∈S,M p⊆M q → p=q)
    (no1 : ∀ p∈S,∀ q∈S,(X p \ Y q).card≠1)
    (f : Fin n → Nat) (inj : Function.Injective f) :
    (∑ p∈S, (picks f X Y M p).card * wt n ((M p).card-1)) ≤ n.factorial := by
  classical
  let D := (S ×ˢ (Finset.univ : Finset (Fin n))).filter (fun t=>t.2∈picks f X Y M t.1)
  let key (t : J × Fin n) := (M t.1).erase t.2
  have rigid {u v} (hu : u∈D) (hv : v∈D) (cmp : key u ⊆ key v) : u=v := by
    obtain ⟨us,ui⟩:=Finset.mem_filter.mp hu
    obtain ⟨vs,vi⟩:=Finset.mem_filter.mp hv
    have z:=shadow_rigid X Y M left right ownY anti no1 inj (Finset.mem_product.mp us).1 (Finset.mem_product.mp vs).1 ui vi cmp
    exact Prod.ext z.1 z.2
  have injD : ∀ u∈D,∀v∈D,key u=key v→u=v := fun u hu v hv eq=>rigid hu hv (le_of_eq eq)
  have an : ∀s∈D.image key,∀t∈D.image key,s⊆t → s=t := by
    intro s hs t ht c
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hs
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp ht
    exact congrArg key (rigid hu hv c)
  have bnd : (∑s∈D.image key,wt n s.card) ≤ n.factorial :=
    lym_weight_le n (D.image key) (fun s _ => by simpa using Finset.card_le_univ s) an
  rw [Finset.sum_image injD] at bnd
  have priced : (∑t∈D,wt n (key t).card) = ∑t∈D, wt n ((M t.1).card-1) := by
    apply Finset.sum_congr rfl
    intro t ht
    obtain ⟨s,h⟩:=Finset.mem_filter.mp ht
    have hi:=left _ (Finset.mem_product.mp s).1 (Finset.mem_filter.mp h).1
    simp [key,Finset.card_erase_of_mem hi]
  rw [priced] at bnd
  have collect : (∑t∈D,wt n ((M t.1).card-1)) = ∑ p∈S, (picks f X Y M p).card * wt n ((M p).card-1) := by
    simp only [D,Finset.sum_filter,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro p _
    rw [←Finset.sum_filter]
    simp
  rw [←collect]
  exact bnd

open PEqualNP.Outside.L_clb_696_aux.MaxOrder
theorem average_picks {n : Nat} (X Y M : J→Finset (Fin n)) (p : J) (left : X p⊆M p) :
    ((Y p \ M p).card+1)*(∑ f : Ω n,(picks (fun u=>(f u).val) X Y M p).card) =
      (X p).card * Fintype.card (Ω n) := by
  classical
  let G := Y p \ M p
  have once (i : Fin n) (hi : i∈X p) : (G.card+1)*(winning (insert i G) i).card=Fintype.card (Ω n) := by
    have w:=wins_times (Finset.mem_insert_self i G)
    have ni : i∉G := fun h=>(Finset.mem_sdiff.mp h).2 (left hi)
    simpa [Finset.card_insert_of_notMem ni] using w
  have count : (∑ f : Ω n,(picks (fun u=>(f u).val) X Y M p).card) =
      ∑i∈X p,(winning (insert i G) i).card := by
    simp only [picks,winning,Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro f _
    simp [G,Finset.forall_mem_insert]
  rw [count,Finset.mul_sum]
  calc _ = ∑ _i∈X p,Fintype.card (Ω n) := Finset.sum_congr rfl once
       _ = _ := by simp

theorem weighted_price {n : Nat} (S : Finset J) (X Y M : J→Finset (Fin n))
    (left : ∀ p∈S,X p⊆M p) (right : ∀ p∈S,M p⊆Y p)
    (ownY : ∀ p∈S,∀ q∈S,M p⊆Y q → Y q=Y p)
    (anti : ∀ p∈S,∀ q∈S,M p⊆M q → p=q)
    (no1 : ∀ p∈S,∀ q∈S,(X p \ Y q).card≠1)
    (cost : J→Nat) (exact_cost : ∀p∈S,cost p*((Y p \ M p).card+1)=6) :
    (∑ p∈S, cost p * (X p).card * wt n ((M p).card-1)) ≤ 6*n.factorial := by
  classical
  let N:=Fintype.card (Ω n)
  let g (f : Ω n) (p : J) := (picks (fun u=>(f u).val) X Y M p).card
  let w (p : J) := wt n ((M p).card-1)
  have byf (f : Ω n) : (∑p∈S,g f p*w p) ≤ n.factorial :=
    lym_shadow S X Y M left right ownY anti no1 _ (Fin.val_injective.comp f.injective)
  have atp (p : J) (hp : p∈S) : cost p*(X p).card*w p*N = 6*(∑f : Ω n,g f p*w p) := by
    have av : ((Y p \ M p).card+1)*(∑f : Ω n,g f p)=(X p).card*N :=
      average_picks X Y M p (left p hp)
    rw [← Finset.sum_mul]
    calc _ = cost p * ((X p).card*N) * w p := by ring
         _ = (cost p * ((Y p \ M p).card+1))*(∑f : Ω n,g f p)*w p := by rw [←av];ring
         _ = _ := by rw [exact_cost p hp];ring
  refine Nat.le_of_mul_le_mul_right (show (∑p∈S,cost p*(X p).card*w p)*N ≤ (6*n.factorial)*N from ?_) ?_
  · calc (∑p∈S,cost p*(X p).card*w p)*N = ∑p∈S,cost p*(X p).card*w p*N := Finset.sum_mul ..
         _ = ∑p∈S,6*(∑f : Ω n,g f p*w p) := Finset.sum_congr rfl atp
         _ = 6 * ∑f : Ω n,∑p∈S,g f p*w p := by rw [←Finset.mul_sum,Finset.sum_comm]
         _ ≤ 6 * ∑_f : Ω n,n.factorial := Nat.mul_le_mul_left 6 (Finset.sum_le_sum (fun f _=>byf f))
         _ = (6*n.factorial)*N := by simp [N];ring
  · exact Fintype.card_pos

theorem weight_mid (a : Nat) :
    6*wt (2*(a+1)+2) (a+1) ≤ 2*wt (2*(a+1)+2) a + 6*wt (2*(a+1)+2) (a+2) := by
  have h1 : 2*(a+1)+2-(a+1)=a+3 := by omega
  have h0 : 2*(a+1)+2-a=a+4 := by omega
  have h2 : 2*(a+1)+2-(a+2)=a+2 := by omega
  simp [wt,h1,h0,h2,Nat.factorial_succ]
  ring_nf
  omega

theorem rank_price {k m : Nat} (hk : 0<k) (lo : k≤m) (hi : m≤k+2) :
    6*wt (2*k+2) k ≤ (6/(k+2-m+1))*wt (2*k+2) (m-1)
      + (6/(m-k+1))*wt (2*k+2) (2*k+2-m-1) := by
  obtain ⟨a,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  have casesM : m=a+1 ∨ m=a+2 ∨ m=a+3 := by omega
  rcases casesM with h|h|h
  · have s1 : a+1+2-m+1=3 := by omega
    have s2 : m-(a+1)+1=1 := by omega
    have s3 : m-1=a := by omega
    have s4 : 2*(a+1)+2-m-1=a+2 := by omega
    simpa [s1,s2,s3,s4] using weight_mid a
  · have s1 : a+1+2-m+1=2 := by omega
    have s2 : m-(a+1)+1=2 := by omega
    have s3 : m-1=a+1 := by omega
    have s4 : 2*(a+1)+2-m-1=a+1 := by omega
    rw [s1,s2,s3,s4]
    simp
    omega
  · have s1 : a+1+2-m+1=1 := by omega
    have s2 : m-(a+1)+1=3 := by omega
    have s3 : m-1=a+2 := by omega
    have s4 : 2*(a+1)+2-m-1=a := by omega
    rw [s1,s2,s3,s4]
    simpa [Nat.add_comm] using weight_mid a

theorem twice_bound {k : Nat} (S : Finset (Pair (Fin (2*k+2))))
    (ok : ∀p∈S,p.1.card=k ∧ p.2.card=k+2 ∧ p.1⊆p.2)
    (no1 : ∀p∈S,∀q∈S,(p.1 \ q.2).card≠1) :
    k*S.card≤2*Nat.choose (2*k+2) k := by
  classical
  let X (p : Pair (Fin (2*k+2))) := p.1
  let Y (p : Pair (Fin (2*k+2))) := p.2
  let A:=S.image X
  let B:=S.image Y
  have sizedX : ∀x∈A,x.card=k := by
    intro x h
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp h
    exact (ok p hp).1
  have sizedY : ∀y∈B,y.card=k+2 := by
    intro y h
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp h
    exact (ok p hp).2.1
  have noAB : ∀x∈A,∀y∈B,(x \ y).card≠1 := by
    intro x h y hy
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp h
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hy
    exact no1 p hp q hq
  have witness (p : Pair (Fin (2*k+2))) : ∃ m, p∈S →
      X p⊆m ∧ m⊆Y p ∧ (∀x∈A,x⊆m → x=X p) ∧ (∀y∈B,m⊆y → y=Y p) := by
    by_cases hp : p∈S
    · obtain ⟨m,h⟩:=exists_witness_M sizedX sizedY noAB (Finset.mem_image_of_mem X hp)
        (Finset.mem_image_of_mem Y hp) (ok p hp).2.2
      exact ⟨m,fun _=>h⟩
    · exact ⟨∅,fun h=>(hp h).elim⟩
  choose M hm using witness
  have left p hp := (hm p hp).1
  have right p hp := (hm p hp).2.1
  have ownY : ∀p∈S,∀q∈S,M p⊆Y q → Y q=Y p :=
    fun p hp q hq => (hm p hp).2.2.2 _ (Finset.mem_image_of_mem Y hq)
  have ownX : ∀p∈S,∀q∈S,X q⊆M p → X q=X p :=
    fun p hp q hq => (hm p hp).2.2.1 _ (Finset.mem_image_of_mem X hq)
  have anti : ∀p∈S,∀q∈S,M p⊆M q → p=q := by
    intro p hp q hq sub
    exact Prod.ext (ownX q hq p hp ((left p hp).trans sub)) (ownY p hp q hq (sub.trans (right q hq))).symm
  let X' p := (Y p)ᶜ
  let Y' p := (X p)ᶜ
  let M' p := (M p)ᶜ
  have comp {a b : Finset (Fin (2*k+2))} : aᶜ⊆bᶜ ↔ b⊆a := by
    constructor
    · intro h v hv
      by_contra ha
      exact Finset.mem_compl.mp (h (Finset.mem_compl.mpr ha)) hv
    · intro h v hv
      exact Finset.mem_compl.mpr (fun x=>Finset.mem_compl.mp hv (h x))
  have left' : ∀ p∈S,X' p⊆M' p := fun p hp => comp.mpr (right p hp)
  have right' : ∀ p∈S,M' p⊆Y' p := fun p hp => comp.mpr (left p hp)
  have own' : ∀p∈S,∀q∈S,M' p⊆Y' q → Y' q=Y' p := by
    intro p hp q hq sub
    exact congrArg (fun t : Finset (Fin (2*k+2)) => tᶜ) (ownX p hp q hq (comp.mp sub))
  have anti' : ∀p∈S,∀q∈S,M' p⊆M' q → p=q := fun p hp q hq sub=> (anti q hq p hp (comp.mp sub)).symm
  have du {a b : Finset (Fin (2*k+2))} : aᶜ \ bᶜ = b \ a := by
    ext v
    simp [Finset.mem_sdiff,and_comm]
  have no' : ∀p∈S,∀q∈S,(X' p \ Y' q).card≠1 := by
    intro p hp q hq
    simpa [X',Y',du,X,Y] using no1 q hq p hp

  by_cases kk : k=0
  · simp [kk]
  let cost (p : Pair (Fin (2*k+2))) := 6/((Y p \ M p).card+1)
  let cos' (p : Pair (Fin (2*k+2))) := 6/((Y' p \ M' p).card+1)
  have tally (d : Nat) (h : d≤2) : 6/(d+1)*(d+1)=6 := by interval_cases d <;> decide
  have bills (p) (hp : p∈S) : (Y p \ M p).card+(Y' p \ M' p).card=2 := by
    have eq : Y' p \ M' p=M p \ X p := du
    rw [eq]
    have a:=Finset.card_sdiff_add_card_eq_card (left p hp)
    have b:=Finset.card_sdiff_add_card_eq_card (right p hp)
    have c : (X p).card=k := (ok p hp).1
    have d : (Y p).card=k+2 := (ok p hp).2.1
    omega
  have paid:=weighted_price S X Y M left right ownY anti no1 cost (fun p hp=>tally _ (by have z:=bills p hp;omega))
  have paid':=weighted_price S X' Y' M' left' right' own' anti' no' cos' (fun p hp=>tally _ (by have z:=bills p hp;omega))
  let w:=wt (2*k+2) k
  have per (p) (hp : p∈S) : 6*w*k ≤ cost p*(X p).card*wt (2*k+2) ((M p).card-1)
       + cos' p*(X' p).card*wt (2*k+2) ((M' p).card-1) := by
    have xcard : (X p).card=k := (ok p hp).1
    have ycard : (Y p).card=k+2 := (ok p hp).2.1
    have cx : (X' p).card=k := by rw [show X' p=(Y p)ᶜ from rfl,Finset.card_compl,Fintype.card_fin,ycard];omega
    have ms : (M' p).card=2*k+2-(M p).card := by simp [M',Finset.card_compl]
    have a:=Finset.card_sdiff_add_card_eq_card (left p hp)
    have b:=Finset.card_sdiff_add_card_eq_card (right p hp)
    have c1 : (Y p \ M p).card=k+2-(M p).card := by omega
    have c2 : (Y' p \ M' p).card=(M p).card-k := by rw [show Y' p \ M' p=M p \ X p from du];omega
    have z:=rank_price (k:=k) (m:=(M p).card) (by omega) (by omega) (by omega)
    have zm:=Nat.mul_le_mul_right k z
    rw [Nat.add_mul] at zm
    simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,cost,cos',w,c1,c2,xcard,cx,ms] using zm
  have total:=Finset.sum_le_sum per
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at total
  have hfact := Nat.choose_mul_factorial_mul_factorial (show k≤2*k+2 by omega)
  have fact : (2*k+2).choose k*w=(2*k+2).factorial := by simpa [w,wt,Nat.mul_assoc] using hfact
  have wp : 0<6*w := by dsimp [w,wt]; positivity
  refine Nat.le_of_mul_le_mul_right (show (k*S.card)*(6*w) ≤ (2*(2*k+2).choose k)*(6*w) from ?_) wp
  nlinarith
end PEqualNP.Outside.L_clb_696_aux.Ordered
