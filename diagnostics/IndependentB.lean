import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_695_aux.Ordered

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
    𝒜.card * (r + 1)  ≤ 
      (𝒜.biUnion (fun s => s.image (fun a => s.erase a))).card * (p - r) := by
  classical
  let shA := 𝒜.biUnion (fun s => s.image (fun a => s.erase a))
  let E := (𝒜 ×ˢ shA).filter (fun q => q.2 ⊆ q.1)
  have hE_lhs : 𝒜.card * (r + 1)  ≤  E.card := by
    have hsum : ∑ s ∈ 𝒜, (shA.filter (fun t => t ⊆ s)).card = E.card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.card_filter]
    rw [← hsum]
    calc 𝒜.card * (r + 1) = ∑ _s ∈ 𝒜, (r + 1) := by simp
      _  ≤  ∑ s ∈ 𝒜, (shA.filter (fun t => t ⊆ s)).card := by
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
          _  ≤  (shA.filter (fun t => t ⊆ s)).card := Finset.card_le_card hsub
  have hE_rhs : E.card  ≤  shA.card * (p - r) := by
    have hsum : ∑ t ∈ shA, (𝒜.filter (fun s => t ⊆ s)).card = E.card := by
      rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.card_filter]
    rw [← hsum]
    calc ∑ t ∈ shA, (𝒜.filter (fun s => t ⊆ s)).card
         ≤  ∑ _t ∈ shA, (p - r) := by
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
               ≤  (((s0.erase a0)ᶜ).image (fun a => insert a (s0.erase a0))).card :=
                Finset.card_le_card hsub
            _  ≤  (s0.erase a0)ᶜ.card := Finset.card_image_le
            _ = p - r := by
                rw [Finset.card_compl, Fintype.card_fin, htcard]
      _ = shA.card * (p - r) := by simp
  exact hE_lhs.trans hE_rhs

private lemma lym_weight_le {p : ℕ} :
    ∀ (m : ℕ) (𝒜 : Finset (Finset (Fin p))),
      (∀ s ∈ 𝒜, s.card  ≤  m) →
      (∀ s ∈ 𝒜, ∀ t ∈ 𝒜, s ⊆ t → s = t) →
      ∑ s ∈ 𝒜, s.card.factorial * (p - s.card).factorial  ≤  p.factorial := by
  intro m
  induction m with
  | zero =>
    intro 𝒜 hm _
    have hsub : 𝒜 ⊆ {∅} := by
      intro s hs
      rw [Finset.mem_singleton]
      exact Finset.card_eq_zero.mp (Nat.le_zero.mp (hm s hs))
    calc ∑ s ∈ 𝒜, s.card.factorial * (p - s.card).factorial
         ≤  ∑ s ∈ ({∅} : Finset (Finset (Fin p))), s.card.factorial * (p - s.card).factorial :=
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
    · have hrp : r + 1  ≤  p := by
        obtain ⟨s0, hs0⟩ := Finset.nonempty_iff_ne_empty.mpr htop_empty
        have hcard : s0.card = r + 1 := (Finset.mem_filter.mp hs0).2
        have hle : s0.card  ≤  p := by simpa using Finset.card_le_univ s0
        omega
      classical
      let 𝒜top := 𝒜.filter (fun s => s.card = r + 1)
      let 𝒜low := 𝒜.filter (fun s => s.card  ≤  r)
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
      have hm_new : ∀ s ∈ 𝒜low ∪ shTop, s.card  ≤  r := by
        intro s hs
        rcases Finset.mem_union.mp hs with h1 | h2
        · exact (Finset.mem_filter.mp h1).2
        · exact le_of_eq (hsh_card s h2)
      have hih := ih (𝒜low ∪ shTop) hm_new hanti_new
      have hlym := local_lym_mul 𝒜top (fun s hs => (Finset.mem_filter.mp hs).2)
      have hwt_top :
          ∑ s ∈ 𝒜top, s.card.factorial * (p - s.card).factorial  ≤ 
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
          _  ≤  (shTop.card * (p - r)) * (r.factorial * (p - (r + 1)).factorial) :=
              Nat.mul_le_mul_right _ hlym
          _ = shTop.card * (r.factorial * ((p - r) * (p - (r + 1)).factorial)) := by ring
      calc ∑ s ∈ 𝒜, s.card.factorial * (p - s.card).factorial
          = ∑ s ∈ 𝒜low, s.card.factorial * (p - s.card).factorial +
              ∑ s ∈ 𝒜top, s.card.factorial * (p - s.card).factorial := by
            rw [hpart, Finset.sum_union hdisj_orig]
        _  ≤  ∑ s ∈ 𝒜low, s.card.factorial * (p - s.card).factorial +
              ∑ t ∈ shTop, t.card.factorial * (p - t.card).factorial :=
            Nat.add_le_add_left hwt_top _
        _ = ∑ s ∈ 𝒜low ∪ shTop, s.card.factorial * (p - s.card).factorial :=
            (Finset.sum_union hdisj_new).symm
        _  ≤  p.factorial := hih

private lemma sperner_finset {p : ℕ} (𝒜 : Finset (Finset (Fin p)))
    (hanti : ∀ s ∈ 𝒜, ∀ t ∈ 𝒜, s ⊆ t → s = t) :
    𝒜.card  ≤  Nat.choose p (p / 2) := by
  have hwt := lym_weight_le p 𝒜 (fun s _ => by simpa using Finset.card_le_univ s) hanti
  have hmul : 𝒜.card * p.factorial  ≤  Nat.choose p (p / 2) * p.factorial := by
    calc 𝒜.card * p.factorial
        = ∑ _s ∈ 𝒜, p.factorial := by simp
      _ = ∑ s ∈ 𝒜, p.choose s.card * (s.card.factorial * (p - s.card).factorial) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          have hle : s.card  ≤  p := by simpa using Finset.card_le_univ s
          have h := Nat.choose_mul_factorial_mul_factorial hle
          linarith
      _  ≤  ∑ s ∈ 𝒜, p.choose (p / 2) * (s.card.factorial * (p - s.card).factorial) :=
          Finset.sum_le_sum fun s _ => Nat.mul_le_mul_right _ (Nat.choose_le_middle s.card p)
      _ = p.choose (p / 2) * ∑ s ∈ 𝒜, s.card.factorial * (p - s.card).factorial :=
          (Finset.mul_sum _ _ _).symm
      _  ≤  p.choose (p / 2) * p.factorial := Nat.mul_le_mul_left _ hwt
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

def top (f : V→Nat) (v : V) (S : Finset V) := ∀ u∈S, f u  ≤  f v
variable {J : Type} [DecidableEq J]

def picks (f : V→Nat) (X Y M : J→Finset V) (p : J) :=
  (X p).filter (fun i=> decide (∀ u∈Y p \ M p, f u  ≤  f i))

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
    (∑ p∈S, (picks f X Y M p).card)  ≤  Nat.choose n (n/2) := by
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

end PEqualNP.Outside.L_clb_695_aux.Ordered


namespace PEqualNP.Outside.L_clb_695_aux.MaxOrder
variable {n : Nat}
abbrev Ω (n : Nat) := Equiv.Perm (Fin n)
def greatest (T : Finset (Fin n)) (i : Fin n) (f : Ω n) := ∀ u∈T, f u  ≤  f i
def winning (T : Finset (Fin n)) (i : Fin n) := (Finset.univ : Finset (Ω n)).filter (fun f=>∀u∈T,f u  ≤  f i)

theorem same {T : Finset (Fin n)} {i j : Fin n} (hi : i∈T) (hj : j∈T) :
    (winning T i).card=(winning T j).card := by
  classical
  have dir {a b : Fin n} (ha : a∈T) (hb : b∈T) : (winning T a).card ≤ (winning T b).card := by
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
    ∑ i∈T, (if ∀u∈T, f u  ≤  f i then 1 else 0 : Nat) = 1 := by
  obtain ⟨v,hv,high⟩:=Finset.exists_max_image T (fun i=>f i) ne
  rw [Finset.sum_eq_single v]
  · exact if_pos high
  · intro b hb bv
    have bad : ¬∀u∈T, f u  ≤  f b := by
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
    _ = ∑ j∈T,∑ f : Ω n, (if ∀v∈T,f v  ≤  f j then 1 else 0 : Nat) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [winning,Finset.card_filter]
    _ = ∑ f : Ω n, ∑ j∈T,(if ∀v∈T,f v  ≤  f j then 1 else 0 : Nat) := Finset.sum_comm
    _ = Fintype.card (Ω n) := by
      simp_rw [max_one ⟨i,inside⟩]
      simp
end PEqualNP.Outside.L_clb_695_aux.MaxOrder

namespace PEqualNP.Outside.L_clb_695_aux.Ordered
variable {J : Type} [DecidableEq J]
def wt (n r : Nat) := r.factorial*(n-r).factorial
theorem lym_shadow {n : Nat} (S : Finset J) (X Y M : J→Finset (Fin n))
    (left : ∀ p∈S,X p⊆M p) (right : ∀ p∈S,M p⊆Y p)
    (ownY : ∀ p∈S,∀ q∈S,M p⊆Y q → Y q=Y p)
    (anti : ∀ p∈S,∀ q∈S,M p⊆M q → p=q)
    (no1 : ∀ p∈S,∀ q∈S,(X p \ Y q).card≠1)
    (f : Fin n → Nat) (inj : Function.Injective f) :
    (∑ p∈S, (picks f X Y M p).card * wt n ((M p).card-1))  ≤  n.factorial := by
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
  have bnd : (∑s∈D.image key,wt n s.card)  ≤  n.factorial :=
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

open PEqualNP.Outside.L_clb_695_aux.MaxOrder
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

theorem markPrice {n k g : Nat} (S : Finset J) (X Y M : J→Finset (Fin n))
    (left : ∀p∈S,X p⊆M p) (right : ∀p∈S,M p⊆Y p)
    (ownY : ∀p∈S,∀q∈S,M p⊆Y q → Y q=Y p)
    (anti : ∀p∈S,∀q∈S,M p⊆M q → p=q)
    (no1 : ∀p∈S,∀q∈S,(X p \ Y q).card≠1)
    (sx : ∀p∈S,(X p).card=k) (sy : ∀p∈S,(Y p).card=k+g) :
    k*S.card ≤ (g+1)*n.choose (n/2) := by
  classical
  let v (f : Ω n) p := (picks (fun u=>(f u).val) X Y M p).card
  let N := Fintype.card (Ω n)
  have site (p) (hp : p∈S) : k*N ≤ (g+1)*(∑f : Ω n, v f p) := by
    have av := average_picks X Y M p (left p hp)
    have hx : (X p).card=k := sx p hp
    have hy : (Y p).card=k+g := sy p hp
    have a := Finset.card_le_card (left p hp)
    have b := Finset.card_sdiff_add_card_eq_card (right p hp)
    rw [hx] at av
    exact av.symm.le.trans (Nat.mul_le_mul_right _ (by omega))
  have per (f : Ω n) : ∑p∈S, v f p ≤ n.choose (n/2) :=
    weighted_shadow S X Y M left right ownY anti no1 _ (Fin.val_injective.comp f.injective)
  apply (Nat.mul_le_mul_right_iff (show 0 < N from Fintype.card_pos)).mp
  calc
    (k*S.card)*N = ∑_p∈S, k*N := by simp; ring
    _ ≤ ∑p∈S, (g+1)*(∑f : Ω n, v f p) := Finset.sum_le_sum site
    _ = (g+1)*∑f : Ω n,∑p∈S, v f p := by rw [←Finset.mul_sum,Finset.sum_comm]
    _ ≤ (g+1)*∑_f : Ω n, n.choose (n/2) := Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun f _=>per f))
    _ = _ := by simp [N]; ring


theorem box {n : Nat} (S : Finset J) (X Y : J→Finset (Fin n))
    (no1 : ∀p∈S,∀q∈S,(X p \ Y q).card≠1) (p : J) (L U : Finset (Fin n)) (lu : L⊆U)
    (start : ∀q∈S,X q⊆L → X q=X p) (stop : ∀q∈S,U⊆Y q → Y q=Y p) :
    ∃ W, L⊆W ∧ W⊆U ∧ (∀q∈S,X q⊆W → X q=X p) ∧ (∀q∈S,W⊆Y q → Y q=Y p) := by
  classical
  let F := U.powerset.filter (fun W=>L⊆W ∧ ∀q∈S,X q⊆W → X q=X p)
  have lf : L∈F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr lu,(fun _ h=>h),start⟩
  obtain ⟨W,hw,maximal⟩ := Finset.exists_max_image F Finset.card ⟨L,lf⟩
  obtain ⟨wu,lw,own⟩ := Finset.mem_filter.mp hw
  refine ⟨W,lw,Finset.mem_powerset.mp wu,own,?_⟩
  intro q hq wy
  apply stop q hq
  intro a au
  by_contra ay
  have aw : a∉W := fun h=>ay (wy h)
  have bigger : insert a W∈F := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset au (Finset.mem_powerset.mp wu)),lw.trans (Finset.subset_insert _ _),?_⟩
    intro t ht tx
    have within := force_one tx wy (no1 t ht q hq)
    apply own t ht
    intro i hi
    exact (Finset.mem_insert.mp (tx hi)).resolve_left (fun eq=>ay (eq ▸ within hi))
  have bad := maximal _ bigger
  rw [Finset.card_insert_of_notMem aw] at bad
  omega

theorem amplify {n k g : Nat} (S : Finset J) (X Y M : J→Finset (Fin n))
    (left : ∀p∈S,X p⊆M p) (right : ∀p∈S,M p⊆Y p)
    (ownX : ∀p∈S,∀q∈S,X q⊆M p → X q=X p)
    (ownY : ∀p∈S,∀q∈S,M p⊆Y q → Y q=Y p)
    (unique : ∀p∈S,∀q∈S,X p=X q → Y p=Y q → p=q)
    (no1 : ∀p∈S,∀q∈S,(X p \ Y q).card≠1)
    (sx : ∀p∈S,(X p).card=k) (sy : ∀p∈S,(Y p).card=k+g)
    (safe : ∀p∈S,∀q∈S,(Y p \ Y q).card≠1) :
    k*(∑p∈S,(M p \ X p).card) ≤ (g+1)*n.choose (n/2) := by
  classical
  let T := (S ×ˢ (Finset.univ : Finset (Fin n))).filter (fun z=>z.2∈M z.1 \ X z.1)
  have part {p i} (h : (p,i)∈T) : p∈S ∧ i∈M p ∧ i∉X p := by
    obtain ⟨u,w⟩ := Finset.mem_filter.mp h
    exact ⟨(Finset.mem_product.mp u).1,Finset.mem_sdiff.mp w⟩
  have build (z : J × Fin n) : ∃ W : Finset (Fin n), z∈T →
      ((M z.1).erase z.2 ⊆ W ∧ W ⊆ (Y z.1).erase z.2 ∧
        (∀q∈S,X q⊆W → X q=X z.1) ∧ (∀q∈S,W⊆Y q → Y q=Y z.1)) := by
    by_cases hz : z∈T
    · obtain ⟨hs,hm,notX⟩ := part hz
      obtain ⟨W,w⟩ := box S X Y no1 z.1 ((M z.1).erase z.2) ((Y z.1).erase z.2)
        (by intro j hj; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1,right _ hs (Finset.mem_erase.mp hj).2⟩)
        (fun q hq sub=>ownX _ hs q hq (sub.trans (Finset.erase_subset _ _))) (by
          intro q hq sub
          have same : Y z.1⊆Y q := force_one (i:=z.2) (T:=(Y z.1).erase z.2)
            (by rw [Finset.insert_erase (right _ hs hm)]) sub (safe z.1 hs q hq)
          exact (Finset.eq_of_subset_of_card_le same (by rw [sy _ hs,sy _ hq])).symm)
      exact ⟨W,fun _=>w⟩
    · exact ⟨∅,fun h=>(hz h).elim⟩
  choose W wh using build
  have L (z) (hz : z∈T) : X z.1⊆W z := by
    obtain ⟨hs,_,out⟩ := part hz
    intro a ha
    exact (wh z hz).1 (Finset.mem_erase.mpr ⟨fun e=>out (e ▸ ha),left _ hs ha⟩)
  have R (z) (hz : z∈T) : W z⊆Y z.1 := (wh z hz).2.1.trans (Finset.erase_subset _ _)
  have anti : ∀z∈T,∀w∈T,W z⊆W w → z=w := by
    intro z hz w hw cmp
    have xe := (wh w hw).2.2.1 _ (part hz).1 ((L z hz).trans cmp)
    have ye := (wh z hz).2.2.2 _ (part hw).1 (cmp.trans (R w hw))
    have eq := unique _ (part hz).1 _ (part hw).1 xe ye.symm
    apply Prod.ext eq
    by_contra diff
    have inside : w.2∈M z.1 := eq ▸ (part hw).2.1
    have mem := (wh z hz).1 (Finset.mem_erase.mpr ⟨Ne.symm diff,inside⟩)
    exact (Finset.mem_erase.mp ((wh w hw).2.1 (cmp mem))).1 rfl
  have applyB := markPrice (n:=n) (k:=k) (g:=g) T (fun z=>X z.1) (fun z=>Y z.1) W L R
    (fun z hz w hw=> (wh z hz).2.2.2 _ (part hw).1) anti
    (fun z hz w hw=>no1 _ (part hz).1 _ (part hw).1)
    (fun z hz=>sx _ (part hz).1) (fun z hz=>sy _ (part hz).1)
  have tc : T.card=∑p∈S,(M p \ X p).card := by
    simp only [T,Finset.card_filter,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro p _
    simp only [← Finset.card_filter]
    congr 1
    ext i
    simp
  simpa only [tc] using applyB

theorem closeLayer (k g : Nat) (pos : 0 < k) (small : g^2 ≤ k) :
    (2*k+g).choose ((2*k+g)/2) ≤ 2*(2*k+g).choose k := by
  let n := 2*k+g
  let m := n/2
  let B := n.choose m
  have walk (t : Nat) (ht : k+t ≤ m) :
      k*B + k*(n.choose (k+t)) ≤ k*B + k*n.choose k + (t*g)*B := by
    induction t with
    | zero => simp
    | succ t ih =>
      have prev := ih (by omega)
      let j := k+t
      have jj : j+1 ≤ n := by dsimp [j,m,n] at *; omega
      have adj : n.choose (j+1)*(j+1)=n.choose j*(n-j) := by
        simpa using (Nat.choose_mul (n:=n) (k:=j+1) (s:=j) (by omega))
      have smallcoef : n-j ≤ j+1+g := by dsimp [n,j]; omega
      have rise := Nat.mul_le_mul_left (n.choose j) smallcoef
      rw [←adj] at rise
      have mx : n.choose j ≤ B := Nat.choose_le_middle j n
      have cap := Nat.mul_le_mul_right g mx
      have grid : k*(n.choose (j+1)) ≤ k*(n.choose j) + g*B := by
        by_cases mono : n.choose (j+1) ≤ n.choose j
        · exact (Nat.mul_le_mul_left k mono).trans (Nat.le_add_right _ _)
        · have delta := Nat.sub_add_cancel (Nat.le_of_not_ge mono)
          have hkk : k ≤ j+1 := by dsimp [j]; omega
          have mult := Nat.mul_le_mul_left (n.choose (j+1)-n.choose j) hkk
          have eq1 := congrArg (fun a : Nat => a*(j+1)) delta
          have eq2 := congrArg (fun a : Nat => k*a) delta
          nlinarith only [eq1,eq2,rise,cap,mult]
      change k*B + k*n.choose (j+1) ≤ k*B+k*n.choose k+(t.succ*g)*B
      change k*B+k*n.choose j ≤ _ at prev
      nlinarith
  have lo : k ≤ m := by dsimp [m,n]; omega
  have atM := walk (m-k) (by omega)
  rw [show k+(m-k)=m by omega] at atM
  change k*B+k*B ≤ k*B+k*n.choose k+((m-k)*g)*B at atM
  have delta : 2*(m-k) ≤ g := by dsimp [m,n]; omega
  have hscale : 2*((m-k)*g) ≤ k := by
    have h := Nat.mul_le_mul_right g delta
    nlinarith
  have bound := Nat.mul_le_mul_right B hscale
  apply (Nat.mul_le_mul_left_iff pos).mp
  change k*B ≤ k*(2*n.choose k)
  nlinarith

theorem privateBound {k g : Nat} (hg : 1 ≤ g) (small : g^2 ≤ k) (S : Finset (Pair (Fin (2*k+g))))
    (ok : ∀p∈S,p.1.card=k ∧ p.2.card=k+g ∧ p.1⊆p.2)
    (no1 : ∀p∈S,∀q∈S,(p.1 \ q.2).card≠1)
    (rs : ∀p∈S,∀q∈S,(p.1 \ q.1).card≠1)
    (cs : ∀p∈S,∀q∈S,(p.2 \ q.2).card≠1) :
    k*S.card ≤ 8*(2*k+g).choose k := by
  classical
  let X (p : Pair (Fin (2*k+g))) := p.1
  let Y (p : Pair (Fin (2*k+g))) := p.2
  let A:=S.image X
  let B:=S.image Y
  have sizedX : ∀x∈A,x.card=k := by
    intro x h
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp h
    exact (ok p hp).1
  have sizedY : ∀y∈B,y.card=k+g := by
    intro y h
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp h
    exact (ok p hp).2.1
  have noAB : ∀x∈A,∀y∈B,(x \ y).card≠1 := by
    intro x h y hy
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp h
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hy
    exact no1 p hp q hq
  have witness (p : Pair (Fin (2*k+g))) : ∃ m, p∈S →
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
  have comp {a b : Finset (Fin (2*k+g))} : aᶜ⊆bᶜ ↔ b⊆a := by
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
    exact congrArg (fun t : Finset (Fin (2*k+g)) => tᶜ) (ownX p hp q hq (comp.mp sub))
  have anti' : ∀p∈S,∀q∈S,M' p⊆M' q → p=q := fun p hp q hq sub=> (anti q hq p hp (comp.mp sub)).symm
  have du {a b : Finset (Fin (2*k+g))} : aᶜ \ bᶜ = b \ a := by
    ext v
    simp [Finset.mem_sdiff,and_comm]
  have no' : ∀p∈S,∀q∈S,(X' p \ Y' q).card≠1 := by
    intro p hp q hq
    simpa [X',Y',du,X,Y] using no1 q hq p hp

  have only' : ∀p∈S,∀q∈S,X' q⊆M' p → X' q=X' p :=
    fun p hp q hq sub=>congrArg (fun t : Finset (Fin (2*k+g)) => tᶜ) (ownY p hp q hq (comp.mp sub))
  have unique : ∀p∈S,∀q∈S,X p=X q → Y p=Y q → p=q := fun _ _ _ _ e f => Prod.ext e f
  have unique' : ∀p∈S,∀q∈S,X' p=X' q → Y' p=Y' q → p=q := by
    intro p hp q hq a b
    exact unique p hp q hq (by simpa [Y'] using congrArg (fun t : Finset (Fin (2*k+g))=>tᶜ) b)
      (by simpa [X'] using congrArg (fun t : Finset (Fin (2*k+g))=>tᶜ) a)
  have x' (p) (hp : p∈S) : (X' p).card=k := by
    rw [show X' p=(Y p)ᶜ from rfl,Finset.card_compl,Fintype.card_fin,(show (Y p).card=k+g from (ok p hp).2.1)]
    omega
  have y' (p) (hp : p∈S) : (Y' p).card=k+g := by
    rw [show Y' p=(X p)ᶜ from rfl,Finset.card_compl,Fintype.card_fin,(show (X p).card=k from (ok p hp).1)]
    omega
  have cs' : ∀p∈S,∀q∈S,(Y' p \ Y' q).card≠1 := by
    intro p hp q hq
    simpa only [Y',X,du] using rs q hq p hp
  have bottom := amplify S X Y M left right ownX ownY unique no1
      (fun p hp => (ok p hp).1) (fun p hp => (ok p hp).2.1) cs
  have top := amplify S X' Y' M' left' right' only' own' unique' no' x' y' cs'
  have total (p) (hp : p∈S) : (M p \ X p).card+(M' p \ X' p).card=g := by
    change (M p \ X p).card+((M p)ᶜ \ (Y p)ᶜ).card=g
    rw [du]
    have l := Finset.card_sdiff_add_card_eq_card (left p hp)
    have r := Finset.card_sdiff_add_card_eq_card (right p hp)
    have x : (X p).card=k := (ok p hp).1
    have y : (Y p).card=k+g := (ok p hp).2.1
    omega
  have both := Nat.add_le_add bottom top
  rw [←Nat.mul_add,←Finset.sum_add_distrib,Finset.sum_congr rfl total,Finset.sum_const,nsmul_eq_mul] at both
  have center := closeLayer k g (by nlinarith) small
  let B := (2*k+g).choose k
  have mid : (2*k+g).choose ((2*k+g)/2) ≤ 2*B := center
  have scale := Nat.mul_le_mul_left (g+1) mid
  have coef := Nat.mul_le_mul_right B (show 4*(g+1) ≤ 8*g by omega)
  apply (Nat.mul_le_mul_right_iff hg).mp
  change k*S.card*g ≤ 8*B*g
  nlinarith only [both,scale,coef]

theorem amplifyOn {n k g : Nat} (S : Finset J) (X Y M : J→Finset (Fin n))
    (left : ∀p∈S,X p⊆M p) (right : ∀p∈S,M p⊆Y p)
    (ownX : ∀p∈S,∀q∈S,X q⊆M p → X q=X p)
    (ownY : ∀p∈S,∀q∈S,M p⊆Y q → Y q=Y p)
    (unique : ∀p∈S,∀q∈S,X p=X q → Y p=Y q → p=q)
    (no1 : ∀p∈S,∀q∈S,(X p \ Y q).card≠1)
    (sx : ∀p∈S,(X p).card=k) (sy : ∀p∈S,(Y p).card=k+g)
    (D : J→Finset (Fin n)) (incl : ∀p∈S,D p⊆M p \ X p)
    (safe : ∀p∈S,∀i∈D p,∀q∈S,(Y p).erase i⊆Y q → Y q=Y p) :
    k*(∑p∈S,(D p).card) ≤ (g+1)*n.choose (n/2) := by
  classical
  let T := (S ×ˢ (Finset.univ : Finset (Fin n))).filter (fun z=>z.2∈D z.1)
  have part {p i} (h : (p,i)∈T) : p∈S ∧ i∈M p ∧ i∉X p := by
    obtain ⟨u,w⟩ := Finset.mem_filter.mp h
    exact ⟨(Finset.mem_product.mp u).1,Finset.mem_sdiff.mp (incl _ (Finset.mem_product.mp u).1 w)⟩
  have build (z : J × Fin n) : ∃ W : Finset (Fin n), z∈T →
      ((M z.1).erase z.2 ⊆ W ∧ W ⊆ (Y z.1).erase z.2 ∧
        (∀q∈S,X q⊆W → X q=X z.1) ∧ (∀q∈S,W⊆Y q → Y q=Y z.1)) := by
    by_cases hz : z∈T
    · obtain ⟨hs,hm,notX⟩ := part hz
      obtain ⟨W,w⟩ := box S X Y no1 z.1 ((M z.1).erase z.2) ((Y z.1).erase z.2)
        (by intro j hj; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1,right _ hs (Finset.mem_erase.mp hj).2⟩)
        (fun q hq sub=>ownX _ hs q hq (sub.trans (Finset.erase_subset _ _))) (safe _ hs _ (Finset.mem_filter.mp hz).2)
      exact ⟨W,fun _=>w⟩
    · exact ⟨∅,fun h=>(hz h).elim⟩
  choose W wh using build
  have L (z) (hz : z∈T) : X z.1⊆W z := by
    obtain ⟨hs,_,out⟩ := part hz
    intro a ha
    exact (wh z hz).1 (Finset.mem_erase.mpr ⟨fun e=>out (e ▸ ha),left _ hs ha⟩)
  have R (z) (hz : z∈T) : W z⊆Y z.1 := (wh z hz).2.1.trans (Finset.erase_subset _ _)
  have anti : ∀z∈T,∀w∈T,W z⊆W w → z=w := by
    intro z hz w hw cmp
    have xe := (wh w hw).2.2.1 _ (part hz).1 ((L z hz).trans cmp)
    have ye := (wh z hz).2.2.2 _ (part hw).1 (cmp.trans (R w hw))
    have eq := unique _ (part hz).1 _ (part hw).1 xe ye.symm
    apply Prod.ext eq
    by_contra diff
    have inside : w.2∈M z.1 := eq ▸ (part hw).2.1
    have mem := (wh z hz).1 (Finset.mem_erase.mpr ⟨Ne.symm diff,inside⟩)
    exact (Finset.mem_erase.mp ((wh w hw).2.1 (cmp mem))).1 rfl
  have applyB := markPrice (n:=n) (k:=k) (g:=g) T (fun z=>X z.1) (fun z=>Y z.1) W L R
    (fun z hz w hw=> (wh z hz).2.2.2 _ (part hw).1) anti
    (fun z hz w hw=>no1 _ (part hz).1 _ (part hw).1)
    (fun z hz=>sx _ (part hz).1) (fun z hz=>sy _ (part hz).1)
  have tc : T.card=∑p∈S,(D p).card := by
    simp only [T,Finset.card_filter,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro p _
    simp only [← Finset.card_filter]
    congr 1
    ext i
    simp
  simpa only [tc] using applyB

noncomputable def ports {n : Nat} (S : Finset (Pair (Fin n))) (p : Pair (Fin n)) : Finset (Fin n) := by
  classical
  exact (p.2 \ p.1).filter (fun i=>(∀q∈S,p.2.erase i⊆q.2 → q.2=p.2) ∧
    (∀q∈S,q.1⊆insert i p.1 → q.1=p.1))

theorem freePrice {k g : Nat} (hg : 1 ≤ g) (small : g^2 ≤ k) (S : Finset (Pair (Fin (2*k+g))))
    (ok : ∀p∈S,p.1.card=k ∧ p.2.card=k+g ∧ p.1⊆p.2)
    (no1 : ∀p∈S,∀q∈S,(p.1 \ q.2).card≠1)
    : k*(∑p∈S,(ports S p).card) ≤ 2*(g+1)*(2*k+g).choose ((2*k+g)/2) := by
  classical
  let X (p : Pair (Fin (2*k+g))) := p.1
  let Y (p : Pair (Fin (2*k+g))) := p.2
  let A:=S.image X
  let B:=S.image Y
  have sizedX : ∀x∈A,x.card=k := by
    intro x h
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp h
    exact (ok p hp).1
  have sizedY : ∀y∈B,y.card=k+g := by
    intro y h
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp h
    exact (ok p hp).2.1
  have noAB : ∀x∈A,∀y∈B,(x \ y).card≠1 := by
    intro x h y hy
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp h
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hy
    exact no1 p hp q hq
  have witness (p : Pair (Fin (2*k+g))) : ∃ m, p∈S →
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
  have comp {a b : Finset (Fin (2*k+g))} : aᶜ⊆bᶜ ↔ b⊆a := by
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
    exact congrArg (fun t : Finset (Fin (2*k+g)) => tᶜ) (ownX p hp q hq (comp.mp sub))
  have anti' : ∀p∈S,∀q∈S,M' p⊆M' q → p=q := fun p hp q hq sub=> (anti q hq p hp (comp.mp sub)).symm
  have du {a b : Finset (Fin (2*k+g))} : aᶜ \ bᶜ = b \ a := by
    ext v
    simp [Finset.mem_sdiff,and_comm]
  have no' : ∀p∈S,∀q∈S,(X' p \ Y' q).card≠1 := by
    intro p hp q hq
    simpa [X',Y',du,X,Y] using no1 q hq p hp

  have only' : ∀p∈S,∀q∈S,X' q⊆M' p → X' q=X' p :=
    fun p hp q hq sub=>congrArg (fun t : Finset (Fin (2*k+g)) => tᶜ) (ownY p hp q hq (comp.mp sub))
  have unique : ∀p∈S,∀q∈S,X p=X q → Y p=Y q → p=q := fun _ _ _ _ e f => Prod.ext e f
  have unique' : ∀p∈S,∀q∈S,X' p=X' q → Y' p=Y' q → p=q := by
    intro p hp q hq a b
    exact unique p hp q hq (by simpa [Y'] using congrArg (fun t : Finset (Fin (2*k+g))=>tᶜ) b)
      (by simpa [X'] using congrArg (fun t : Finset (Fin (2*k+g))=>tᶜ) a)
  have x' (p) (hp : p∈S) : (X' p).card=k := by
    rw [show X' p=(Y p)ᶜ from rfl,Finset.card_compl,Fintype.card_fin,(show (Y p).card=k+g from (ok p hp).2.1)]
    omega
  have y' (p) (hp : p∈S) : (Y' p).card=k+g := by
    rw [show Y' p=(X p)ᶜ from rfl,Finset.card_compl,Fintype.card_fin,(show (X p).card=k from (ok p hp).1)]
    omega
  let D p := ports S p ∩ M p
  let D' p := ports S p \ M p
  have low : ∀p∈S,D p⊆M p \ X p := by
    intro p _ r hr
    have z := Finset.mem_inter.mp hr
    exact Finset.mem_sdiff.mpr ⟨z.2,(Finset.mem_sdiff.mp (Finset.mem_filter.mp z.1).1).2⟩
  have low' : ∀p∈S,D' p⊆M' p \ X' p := by
    intro p _ r hr
    have z:=Finset.mem_sdiff.mp hr
    have other := (Finset.mem_sdiff.mp (Finset.mem_filter.mp z.1).1).1
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr z.2,fun w => Finset.mem_compl.mp w other⟩
  have a := amplifyOn S X Y M left right ownX ownY unique no1 (fun p hp=>(ok p hp).1)
    (fun p hp=>(ok p hp).2.1) D low (fun p hp r hr => (Finset.mem_filter.mp (Finset.mem_inter.mp hr).1).2.1)
  have b := amplifyOn S X' Y' M' left' right' only' own' unique' no' x' y' D' low' (by
    intro p hp r hr q hq sub
    have row := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr).1).2.2 q hq
    apply congrArg (fun z : Finset (Fin (2*k+g)) => zᶜ)
    apply row
    intro j hj
    by_cases e:j=r
    · exact Finset.mem_insert.mpr (Or.inl e)
    · apply Finset.mem_insert.mpr; right
      by_contra outside
      have member : j∈Y' p := Finset.mem_compl.mpr outside
      exact Finset.mem_compl.mp (sub (Finset.mem_erase.mpr ⟨e,member⟩)) hj)
  have both := Nat.add_le_add b a
  have tc (p) (_hp : p∈S) : (D' p).card+(D p).card=(ports S p).card :=
    Finset.card_sdiff_add_card_inter _ _
  rw [←Nat.mul_add,←Finset.sum_add_distrib, Finset.sum_congr rfl tc] at both
  nlinarith only [both]

end PEqualNP.Outside.L_clb_695_aux.Ordered
