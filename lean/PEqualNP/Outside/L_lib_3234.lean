import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3234

private def ok (k n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin n → Fin k, ∀ u v, G.Adj u v → f u ≠ f v

private def noDiam (q n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ¬ ∃ a : Fin (q - 1) → Fin n, Function.Injective a ∧
    (∀ i j, i ≠ j → G.Adj (a i) (a j)) ∧
    ∃ x y : Fin n, x ≠ y ∧ ∀ i, G.Adj x (a i) ∧ G.Adj y (a i)

private noncomputable def resp (q n : ℕ) (G : SimpleGraph (Fin n)) : Finset (SimpleGraph (Fin n)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun J => ok q n (G ⊔ J))

private noncomputable def setQ (q n : ℕ) : Finset (SimpleGraph (Fin n)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ : Finset (SimpleGraph (Fin n))).filter (ok q n)

private noncomputable def setB (q n : ℕ) : Finset (SimpleGraph (Fin n)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ : Finset (SimpleGraph (Fin n))).filter (ok (q - 1) n)

private noncomputable def setA (q n : ℕ) : Finset (SimpleGraph (Fin n)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G => ok q n G ∧ noDiam q n G)

private noncomputable def imgResp (q n : ℕ) (S : Finset (SimpleGraph (Fin n))) :
    Finset (Finset (SimpleGraph (Fin n))) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  S.image (resp q n)

private noncomputable def setC (q n : ℕ) : Finset (Finset (SimpleGraph (Fin n))) :=
  imgResp q n (setQ q n)

private theorem mem_resp {q n : ℕ} {G J : SimpleGraph (Fin n)} :
    J ∈ resp q n G ↔ ok q n (G ⊔ J) := by
  let _ : ∀ P : Prop, Decidable P := Classical.propDecidable
  simp only [resp, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem mem_setQ {q n : ℕ} {G : SimpleGraph (Fin n)} :
    G ∈ setQ q n ↔ ok q n G := by
  let _ : ∀ P : Prop, Decidable P := Classical.propDecidable
  simp only [setQ, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem mem_setB {q n : ℕ} {G : SimpleGraph (Fin n)} :
    G ∈ setB q n ↔ ok (q - 1) n G := by
  let _ : ∀ P : Prop, Decidable P := Classical.propDecidable
  simp only [setB, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem mem_setA {q n : ℕ} {G : SimpleGraph (Fin n)} :
    G ∈ setA q n ↔ ok q n G ∧ noDiam q n G := by
  let _ : ∀ P : Prop, Decidable P := Classical.propDecidable
  simp only [setA, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem mem_imgResp {q n : ℕ} {S : Finset (SimpleGraph (Fin n))}
    {R : Finset (SimpleGraph (Fin n))} :
    R ∈ imgResp q n S ↔ ∃ G ∈ S, resp q n G = R := by
  let _ : ∀ P : Prop, Decidable P := Classical.propDecidable
  exact Finset.mem_image

private theorem imgResp_subset {q n : ℕ} {S₁ S₂ : Finset (SimpleGraph (Fin n))}
    (h : S₁ ⊆ S₂) : imgResp q n S₁ ⊆ imgResp q n S₂ := by
  let _ : ∀ P : Prop, Decidable P := Classical.propDecidable
  exact Finset.image_subset_image h

private theorem card_imgResp_of_injOn {q n : ℕ} {S : Finset (SimpleGraph (Fin n))}
    (h : Set.InjOn (resp q n) (S : Set (SimpleGraph (Fin n)))) :
    (imgResp q n S).card = S.card := by
  let _ : ∀ P : Prop, Decidable P := Classical.propDecidable
  exact Finset.card_image_of_injOn h

private theorem card_imgResp_le {q n : ℕ} {S : Finset (SimpleGraph (Fin n))} :
    (imgResp q n S).card ≤ S.card := by
  let _ : ∀ P : Prop, Decidable P := Classical.propDecidable
  exact Finset.card_image_le

private theorem ok_mono_colors {k₁ k₂ n : ℕ} (hk : k₁ ≤ k₂) {G : SimpleGraph (Fin n)}
    (h : ok k₁ n G) : ok k₂ n G := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun v => ⟨(f v).val, lt_of_lt_of_le (f v).isLt hk⟩, ?_⟩
  intro u v huv heq
  exact hf u v huv (Fin.ext (by simpa using congrArg Fin.val heq))

private theorem ok_anti_graph {k n : ℕ} {G H : SimpleGraph (Fin n)}
    (hle : ∀ u v, H.Adj u v → G.Adj u v) (h : ok k n G) : ok k n H := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, fun u v huv => hf u v (hle u v huv)⟩

private theorem no_clique_of_ok {k n : ℕ} {G : SimpleGraph (Fin n)}
    (h : ok k n G) (a : Fin (k + 1) → Fin n) (hcliq : ∀ i j, i ≠ j → G.Adj (a i) (a j)) :
    False := by
  obtain ⟨f, hf⟩ := h
  have hinj : Function.Injective (fun i : Fin (k + 1) => f (a i)) := by
    intro i j hij
    by_contra hne
    exact hf (a i) (a j) (hcliq i j hne) hij
  have hcard := Fintype.card_le_of_injective _ hinj
  simp at hcard

private theorem setB_subset_setA {q n : ℕ} (hq : 3 ≤ q) : setB q n ⊆ setA q n := by
  intro G hG
  have hB : ok (q - 1) n G := mem_setB.mp hG
  refine mem_setA.mpr ⟨ok_mono_colors (by omega) hB, ?_⟩
  rintro ⟨a, _, hcliq, x, _, _, hx⟩
  let b : Fin ((q - 1) + 1) → Fin n := fun i =>
    if h : i.val < q - 1 then a ⟨i.val, h⟩ else x
  apply no_clique_of_ok hB b
  intro i j hij
  by_cases hi : i.val < q - 1 <;> by_cases hj : j.val < q - 1
  · simp only [b, hi, hj, ↓reduceDIte]
    exact hcliq _ _ (fun heq => hij (Fin.ext (by simpa using congrArg Fin.val heq)))
  · simp only [b, hi, hj, ↓reduceDIte]
    exact (hx ⟨i.val, hi⟩).1.symm
  · simp only [b, hi, hj, ↓reduceDIte]
    exact (hx ⟨j.val, hj⟩).1
  · exfalso
    exact hij (Fin.ext (by omega))

private theorem exists_large_color_class {q n : ℕ} (hq : 1 ≤ q) (f : Fin n → Fin q) :
    ∃ c : Fin q, n / q ≤ (Finset.univ.filter (fun v : Fin n => f v = c)).card := by
  by_contra hno
  have hlt : ∀ c : Fin q, (Finset.univ.filter (fun v : Fin n => f v = c)).card < n / q := by
    intro c
    by_contra hge
    exact hno ⟨c, Nat.le_of_not_lt hge⟩
  have hsum_eq : ∑ c : Fin q, (Finset.univ.filter (fun v : Fin n => f v = c)).card = n := by
    have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
      (fun v _ => Finset.mem_univ (f v))
    simpa using h.symm
  by_cases hdiv : n / q = 0
  · exact absurd (hlt ⟨0, by omega⟩) (by omega)
  · have hle : ∀ c : Fin q, (Finset.univ.filter (fun v : Fin n => f v = c)).card ≤ n / q - 1 :=
      fun c => by have := hlt c; omega
    have hsum_le : ∑ c : Fin q, (Finset.univ.filter (fun v : Fin n => f v = c)).card ≤
        ∑ _c : Fin q, (n / q - 1) := Finset.sum_le_sum fun c _ => hle c
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_le
    rw [hsum_eq] at hsum_le
    have hq_mul : q * (n / q) ≤ n := Nat.mul_div_le n q
    have hsub : q * (n / q - 1) + q = q * (n / q) := by
      have hpos : 1 ≤ n / q := Nat.pos_of_ne_zero hdiv
      have h1 : n / q - 1 + 1 = n / q := Nat.sub_add_cancel hpos
      calc
        q * (n / q - 1) + q = q * (n / q - 1 + 1) := by ring
        _ = q * (n / q) := by rw [h1]
    omega

private noncomputable def chosenClass {q n : ℕ} (hq : 3 ≤ q) (G : SimpleGraph (Fin n)) :
    { p : (Fin n → Fin q) × Fin q × (Fin (n / q) ↪ Fin n) //
      ok q n G →
        (∀ u v, G.Adj u v → p.1 u ≠ p.1 v) ∧
        ∀ k : Fin (n / q), p.1 (p.2.2 k) = p.2.1 } := by
  classical
  by_cases hok : ok q n G
  · let f := hok.choose
    have hf : ∀ u v, G.Adj u v → f u ≠ f v := hok.choose_spec
    have hcls := exists_large_color_class (by omega : 1 ≤ q) f
    let c0 := hcls.choose
    have hc0 : n / q ≤ (Finset.univ.filter (fun v : Fin n => f v = c0)).card := hcls.choose_spec
    have hsub := Finset.exists_subset_card_eq hc0
    let T := hsub.choose
    have hT_sub : T ⊆ Finset.univ.filter (fun v : Fin n => f v = c0) := hsub.choose_spec.1
    have hT_card : T.card = n / q := hsub.choose_spec.2
    let e : Fin (n / q) ≃ { v : Fin n // v ∈ T } := (Fintype.equivFinOfCardEq (by simp [hT_card])).symm
    let ι : Fin (n / q) ↪ Fin n := ⟨fun k => (e k).val, fun a b hab => e.injective (Subtype.ext hab)⟩
    exact ⟨⟨f, c0, ι⟩, fun _ => ⟨hf, fun k => (Finset.mem_filter.mp (hT_sub (e k).property)).2⟩⟩
  · have hle : n / q ≤ n := Nat.div_le_self n q
    let ι : Fin (n / q) ↪ Fin n := ⟨fun k => ⟨k.val, lt_of_lt_of_le k.isLt hle⟩,
      fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)⟩
    exact ⟨⟨fun _ => ⟨0, by omega⟩, ⟨0, by omega⟩, ι⟩, fun h => absurd h hok⟩

private def extGraph {q n : ℕ} (hq : 3 ≤ q) (G : SimpleGraph (Fin n))
    (b : Fin (n / q) → Bool) : SimpleGraph (Fin (n + 1)) where
  Adj u v :=
    if hu : u.val < n then
      if hv : v.val < n then G.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
      else ∃ k : Fin (n / q), (chosenClass hq G).val.2.2 k = ⟨u.val, hu⟩ ∧ b k = true
    else
      if hv : v.val < n then
        ∃ k : Fin (n / q), (chosenClass hq G).val.2.2 k = ⟨v.val, hv⟩ ∧ b k = true
      else False
  symm := ⟨fun u v h => by
    by_cases hu : u.val < n <;> by_cases hv : v.val < n
    · simp only [hu, hv, ↓reduceDIte] at h ⊢; exact h.symm
    · simp only [hu, hv, ↓reduceDIte] at h ⊢; exact h
    · simp only [hu, hv, ↓reduceDIte] at h ⊢; exact h
    · simp only [hu, hv, ↓reduceDIte] at h⟩
  loopless := ⟨fun u h => by
    by_cases hu : u.val < n
    · simp only [hu, ↓reduceDIte] at h; exact G.loopless.irrefl _ h
    · simp only [hu, ↓reduceDIte] at h⟩

private theorem part1_growth {q n : ℕ} (hq : 3 ≤ q) :
    2 ^ (n / q) * (setA q n).card ≤ (setA q (n + 1)).card := by
  let dom := (setA q n) ×ˢ (Finset.univ : Finset (Fin (n / q) → Bool))
  let mapFn : SimpleGraph (Fin n) × (Fin (n / q) → Bool) → SimpleGraph (Fin (n + 1)) :=
    fun p => extGraph hq p.1 p.2
  have hmaps : ∀ p ∈ dom, mapFn p ∈ setA q (n + 1) := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hG_mem, _⟩
    obtain ⟨hokG, hnoG⟩ := mem_setA.mp hG_mem
    let f := (chosenClass hq p.1).val.1
    let c0 := (chosenClass hq p.1).val.2.1
    let ι := (chosenClass hq p.1).val.2.2
    have hch := (chosenClass hq p.1).property hokG
    have hf : ∀ u v, p.1.Adj u v → f u ≠ f v := hch.1
    have hι : ∀ k, f (ι k) = c0 := hch.2
    let c1 : Fin q := ⟨(c0.val + 1) % q, Nat.mod_lt _ (by omega)⟩
    have hc1_ne : c1 ≠ c0 := by
      intro heq
      have hval : (c0.val + 1) % q = c0.val := by simpa [c1] using congrArg Fin.val heq
      have hc0_lt := c0.isLt
      by_cases hlast : c0.val + 1 < q
      · rw [Nat.mod_eq_of_lt hlast] at hval; omega
      · have : c0.val + 1 = q := by omega
        rw [this, Nat.mod_self] at hval; omega
    refine mem_setA.mpr ⟨?_, ?_⟩
    · refine ⟨fun u => if hu : u.val < n then f ⟨u.val, hu⟩ else c1, ?_⟩
      intro u v huv
      by_cases hu : u.val < n <;> by_cases hv : v.val < n
      · simp only [hu, hv, ↓reduceDIte]
        have hGuv : p.1.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ := by simpa [mapFn, extGraph, hu, hv] using huv
        exact hf _ _ hGuv
      · simp only [hu, hv, ↓reduceDIte]
        have hEx : ∃ k, ι k = ⟨u.val, hu⟩ ∧ p.2 k = true := by simpa [mapFn, extGraph, hu, hv] using huv
        obtain ⟨k, hk, _⟩ := hEx
        rw [← hk, hι k]
        exact hc1_ne.symm
      · simp only [hu, hv, ↓reduceDIte]
        have hEx : ∃ k, ι k = ⟨v.val, hv⟩ ∧ p.2 k = true := by simpa [mapFn, extGraph, hu, hv] using huv
        obtain ⟨k, hk, _⟩ := hEx
        rw [← hk, hι k]
        exact hc1_ne
      · simp only [mapFn, extGraph, hu, hv, ↓reduceDIte] at huv
    · rintro ⟨a, ha_inj, ha_cliq, x, y, hxy, hxy_adj⟩
      have hadj_last : ∀ w : Fin (n + 1), (mapFn p).Adj w (Fin.last n) →
          ∃ hw : w.val < n, f ⟨w.val, hw⟩ = c0 := by
        intro w hw_adj
        have hlast_n : ¬ (Fin.last n).val < n := by simp
        by_cases hw : w.val < n
        · have hEx : ∃ k, ι k = ⟨w.val, hw⟩ ∧ p.2 k = true := by
            simpa [mapFn, extGraph, hw, hlast_n] using hw_adj
          obtain ⟨k, hk, _⟩ := hEx
          exact ⟨hw, by rw [← hk]; exact hι k⟩
        · simp only [mapFn, extGraph, hw, hlast_n, ↓reduceDIte] at hw_adj
      by_cases hex_a : ∃ i : Fin (q - 1), a i = Fin.last n
      · obtain ⟨i, hi⟩ := hex_a
        let j : Fin (q - 1) := ⟨(i.val + 1) % (q - 1), Nat.mod_lt _ (by omega)⟩
        have hji : j ≠ i := by
          intro heq
          have hval : (i.val + 1) % (q - 1) = i.val := by simpa [j] using congrArg Fin.val heq
          have hilt := i.isLt
          by_cases hlast : i.val + 1 < q - 1
          · rw [Nat.mod_eq_of_lt hlast] at hval; omega
          · have : i.val + 1 = q - 1 := by omega
            rw [this, Nat.mod_self] at hval; omega
        have haj_last : (mapFn p).Adj (a j) (Fin.last n) := by rw [← hi]; exact ha_cliq j i hji
        have hx_last : (mapFn p).Adj x (Fin.last n) := by rw [← hi]; exact (hxy_adj i).1
        obtain ⟨haj_lt, haj_col⟩ := hadj_last (a j) haj_last
        obtain ⟨hx_lt, hx_col⟩ := hadj_last x hx_last
        have hx_aj : p.1.Adj ⟨x.val, hx_lt⟩ ⟨(a j).val, haj_lt⟩ := by
          have h := (hxy_adj j).1
          simpa [mapFn, extGraph, hx_lt, haj_lt] using h
        exact hf _ _ hx_aj (hx_col.trans haj_col.symm)
      · by_cases hxl : x = Fin.last n
        · let i0 : Fin (q - 1) := ⟨0, by omega⟩
          let i1 : Fin (q - 1) := ⟨1, by omega⟩
          have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
          have ha0_last : (mapFn p).Adj (a i0) (Fin.last n) := by rw [← hxl]; exact (hxy_adj i0).1.symm
          have ha1_last : (mapFn p).Adj (a i1) (Fin.last n) := by rw [← hxl]; exact (hxy_adj i1).1.symm
          obtain ⟨ha0_lt, ha0_col⟩ := hadj_last (a i0) ha0_last
          obtain ⟨ha1_lt, ha1_col⟩ := hadj_last (a i1) ha1_last
          have h01_G : p.1.Adj ⟨(a i0).val, ha0_lt⟩ ⟨(a i1).val, ha1_lt⟩ := by
            have h := ha_cliq i0 i1 h01
            simpa [mapFn, extGraph, ha0_lt, ha1_lt] using h
          exact hf _ _ h01_G (ha0_col.trans ha1_col.symm)
        · by_cases hyl : y = Fin.last n
          · let i0 : Fin (q - 1) := ⟨0, by omega⟩
            let i1 : Fin (q - 1) := ⟨1, by omega⟩
            have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
            have ha0_last : (mapFn p).Adj (a i0) (Fin.last n) := by rw [← hyl]; exact (hxy_adj i0).2.symm
            have ha1_last : (mapFn p).Adj (a i1) (Fin.last n) := by rw [← hyl]; exact (hxy_adj i1).2.symm
            obtain ⟨ha0_lt, ha0_col⟩ := hadj_last (a i0) ha0_last
            obtain ⟨ha1_lt, ha1_col⟩ := hadj_last (a i1) ha1_last
            have h01_G : p.1.Adj ⟨(a i0).val, ha0_lt⟩ ⟨(a i1).val, ha1_lt⟩ := by
              have h := ha_cliq i0 i1 h01
              simpa [mapFn, extGraph, ha0_lt, ha1_lt] using h
            exact hf _ _ h01_G (ha0_col.trans ha1_col.symm)
          · have ha_lt : ∀ i, (a i).val < n := fun i => by
              have hne : a i ≠ Fin.last n := fun h => hex_a ⟨i, h⟩
              have := (a i).isLt
              have hval : (a i).val ≠ n := fun hv => hne (Fin.ext hv)
              omega
            have hx_lt : x.val < n := by
              have := x.isLt
              have hval : x.val ≠ n := fun hv => hxl (Fin.ext hv)
              omega
            have hy_lt : y.val < n := by
              have := y.isLt
              have hval : y.val ≠ n := fun hv => hyl (Fin.ext hv)
              omega
            apply hnoG
            refine ⟨fun i => ⟨(a i).val, ha_lt i⟩, ?_, ?_, ⟨x.val, hx_lt⟩, ⟨y.val, hy_lt⟩, ?_, ?_⟩
            · intro i j hij
              exact ha_inj (Fin.ext (by simpa using congrArg Fin.val hij))
            · intro i j hij
              have h := ha_cliq i j hij
              simpa [mapFn, extGraph, ha_lt i, ha_lt j] using h
            · intro heq
              exact hxy (Fin.ext (by simpa using congrArg Fin.val heq))
            · intro i
              have hx' := (hxy_adj i).1
              have hy' := (hxy_adj i).2
              exact ⟨by simpa [mapFn, extGraph, hx_lt, ha_lt i] using hx',
                     by simpa [mapFn, extGraph, hy_lt, ha_lt i] using hy'⟩
  have hinj : Set.InjOn mapFn (dom : Set _) := by
    intro p₁ _ p₂ _ heq
    have hG : p₁.1 = p₂.1 := by
      ext u v
      have h := congrArg (fun H : SimpleGraph (Fin (n + 1)) => H.Adj (Fin.castSucc u) (Fin.castSucc v)) heq
      simpa [mapFn, extGraph, u.isLt, v.isLt] using h
    rcases p₁ with ⟨G₁, b₁⟩
    rcases p₂ with ⟨G₂, b₂⟩
    dsimp only at hG
    subst hG
    congr 1
    funext k
    let ι := (chosenClass hq G₁).val.2.2
    have h := congrArg (fun H : SimpleGraph (Fin (n + 1)) => H.Adj (Fin.castSucc (ι k)) (Fin.last n)) heq
    have hlast_n : ¬ (Fin.last n).val < n := by simp
    have h1 : b₁ k = true ↔ b₂ k = true := by
      simpa [mapFn, extGraph, ι, (ι k).isLt, hlast_n] using eq_iff_iff.mp h
    cases hb1 : b₁ k <;> cases hb2 : b₂ k <;> simp_all
  have hcard := Finset.card_le_card_of_injOn mapFn hmaps hinj
  have hdom_card : dom.card = 2 ^ (n / q) * (setA q n).card := by
    simp [dom, Finset.card_product, Fintype.card_pi, Nat.mul_comm]
  omega

private theorem exists_surj_partial_coloring {m n : ℕ} (R : Finset (Fin n)) (hR : m ≤ R.card)
    (G : SimpleGraph (Fin n))
    (hcol : ∃ f : Fin n → Fin m, ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → f x ≠ f y) :
    ∃ g : Fin n → Fin m, (∀ x ∈ R, ∀ y ∈ R, G.Adj x y → g x ≠ g y) ∧
      ∀ c : Fin m, ∃ w ∈ R, g w = c := by
  classical
  have hgen : ∀ d : ℕ, ∀ f : Fin n → Fin m,
      (∀ x ∈ R, ∀ y ∈ R, G.Adj x y → f x ≠ f y) →
      ((Finset.univ : Finset (Fin m)) \ R.image f).card ≤ d →
      ∃ g : Fin n → Fin m, (∀ x ∈ R, ∀ y ∈ R, G.Adj x y → g x ≠ g y) ∧
        ∀ c : Fin m, ∃ w ∈ R, g w = c := by
    intro d
    induction d with
    | zero =>
      intro f hf hd
      refine ⟨f, hf, ?_⟩
      intro c
      have h0 : (Finset.univ \ R.image f) = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hd)
      have hc : c ∉ (Finset.univ \ R.image f) := by rw [h0]; simp
      have hmem : c ∈ R.image f := by
        by_contra hnot
        exact hc (Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hnot⟩)
      exact Finset.mem_image.mp hmem
    | succ d ih =>
      intro f hf hd
      by_cases hemp : (Finset.univ \ R.image f) = ∅
      · exact ih f hf (by rw [hemp]; simp)
      · obtain ⟨cm, hcm⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hcm_not : cm ∉ R.image f := (Finset.mem_sdiff.mp hcm).2
        have hmaps : Set.MapsTo f (R : Set (Fin n)) (Finset.univ.erase cm) := by
          intro v hv
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro hfv
          exact hcm_not (Finset.mem_image.mpr ⟨v, hv, hfv⟩)
        have hlt : (Finset.univ.erase cm : Finset (Fin m)).card < R.card := by
          have hmpos : 0 < m := Fin.pos cm
          simp
          omega
        obtain ⟨w₁, hw₁, w₂, hw₂, hw_ne, hfw⟩ :=
          Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
        let f' := Function.update f w₁ cm
        have hf' : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → f' x ≠ f' y := by
          intro x hx y hy hxy
          have hxy_ne : x ≠ y := G.ne_of_adj hxy
          by_cases hxw : x = w₁
          · subst hxw
            simp only [f', Function.update_self, Function.update_of_ne hxy_ne.symm]
            intro hEq
            exact hcm_not (Finset.mem_image.mpr ⟨y, hy, hEq.symm⟩)
          · by_cases hyw : y = w₁
            · subst hyw
              simp only [f', Function.update_self, Function.update_of_ne hxy_ne]
              intro hEq
              exact hcm_not (Finset.mem_image.mpr ⟨x, hx, hEq⟩)
            · simp only [f', Function.update_of_ne hxw, Function.update_of_ne hyw]
              exact hf x hx y hy hxy
        have himg_sub : insert cm (R.image f) ⊆ R.image f' := by
          intro c hc
          rcases Finset.mem_insert.mp hc with rfl | hc_old
          · exact Finset.mem_image.mpr ⟨w₁, hw₁, by simp [f']⟩
          · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc_old
            by_cases hvw : v = w₁
            · subst hvw
              exact Finset.mem_image.mpr ⟨w₂, hw₂, by simp [f', hw_ne.symm, hfw]⟩
            · exact Finset.mem_image.mpr ⟨v, hv, by simp [f', hvw]⟩
        have hsdiff_sub : Finset.univ \ R.image f' ⊆ (Finset.univ \ R.image f).erase cm := by
          intro c hc
          obtain ⟨_, hc_not⟩ := Finset.mem_sdiff.mp hc
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          · intro rfl; exact hc_not (himg_sub (Finset.mem_insert_self _ _))
          · intro hmem; exact hc_not (himg_sub (Finset.mem_insert_of_mem hmem))
        have hcard_lt : (Finset.univ \ R.image f').card ≤ d := by
          have h1 := Finset.card_le_card hsdiff_sub
          rw [Finset.card_erase_of_mem hcm] at h1
          omega
        exact ih f' hf' hcard_lt
  obtain ⟨f, hf⟩ := hcol
  exact hgen m f hf (by
    calc
      (Finset.univ \ R.image f).card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card Finset.sdiff_subset
      _ = m := by simp)

private theorem resp_ne_of_extra_edge {q n : ℕ} (hq : 3 ≤ q) (hn : q < n)
    {G H : SimpleGraph (Fin n)} (hB : ok (q - 1) n G)
    {u v : Fin n} (hH : H.Adj u v) (hnotG : ¬ G.Adj u v) :
    resp q n G ≠ resp q n H := by
  have huv : u ≠ v := H.ne_of_adj hH
  let R := (Finset.univ.erase u).erase v
  have hR_card : q - 1 ≤ R.card := by
    have hv_in : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    rw [Finset.card_erase_of_mem hv_in, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨f0, hf0⟩ := hB
  obtain ⟨g, hg_prop, hg_surj⟩ := exists_surj_partial_coloring R hR_card G
    ⟨f0, fun x _ y _ hxy => hf0 x y hxy⟩
  let f' : Fin n → Fin q := fun x =>
    if x = u ∨ x = v then ⟨q - 1, by omega⟩
    else ⟨(g x).val, by have := (g x).isLt; omega⟩
  have hf'_G : ∀ x y, G.Adj x y → f' x ≠ f' y := by
    intro x y hxy
    have hxy_ne : x ≠ y := G.ne_of_adj hxy
    by_cases hx : x = u ∨ x = v <;> by_cases hy : y = u ∨ y = v
    · exfalso
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hxy_ne rfl
      · exact hnotG hxy
      · exact hnotG hxy.symm
      · exact hxy_ne rfl
    · simp only [f', hx, hy, ↓reduceIte]
      intro heq
      have hv := congrArg Fin.val heq
      have hlt := (g y).isLt
      simp only at hv
      omega
    · simp only [f', hx, hy, ↓reduceIte]
      intro heq
      have hv := congrArg Fin.val heq
      have hlt := (g x).isLt
      simp only at hv
      omega
    · simp only [f', hx, hy, ↓reduceIte]
      have hxR : x ∈ R := Finset.mem_erase.mpr ⟨fun h => hx (Or.inr h),
        Finset.mem_erase.mpr ⟨fun h => hx (Or.inl h), Finset.mem_univ x⟩⟩
      have hyR : y ∈ R := Finset.mem_erase.mpr ⟨fun h => hy (Or.inr h),
        Finset.mem_erase.mpr ⟨fun h => hy (Or.inl h), Finset.mem_univ y⟩⟩
      intro heq
      exact hg_prop x hxR y hyR hxy (Fin.ext (by simpa using congrArg Fin.val heq))
  let J : SimpleGraph (Fin n) :=
    { Adj := fun x y => f' x ≠ f' y
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h rfl⟩ }
  have hJ_in_G : J ∈ resp q n G := by
    refine mem_resp.mpr ⟨f', ?_⟩
    intro x y hxy
    rcases hxy with hGxy | hJxy
    · exact hf'_G x y hGxy
    · exact hJxy
  have hJ_not_H : J ∉ resp q n H := by
    intro hmem
    have hokH : ok q n (H ⊔ J) := mem_resp.mp hmem
    let a : Fin (q + 1) → Fin n := fun i =>
      if h : i.val < q - 1 then (hg_surj ⟨i.val, h⟩).choose
      else if i.val = q - 1 then u else v
    apply no_clique_of_ok hokH a
    intro i j hij
    by_cases hi : i.val < q - 1 <;> by_cases hj : j.val < q - 1
    · right
      simp only [a, hi, hj, ↓reduceDIte]
      let wi := (hg_surj ⟨i.val, hi⟩).choose
      let wj := (hg_surj ⟨j.val, hj⟩).choose
      have hwi_spec := (hg_surj ⟨i.val, hi⟩).choose_spec
      have hwj_spec := (hg_surj ⟨j.val, hj⟩).choose_spec
      have hwi_not : ¬ (wi = u ∨ wi = v) := by
        rintro (h | h)
        · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hwi_spec.1)).1 h
        · exact (Finset.mem_erase.mp hwi_spec.1).1 h
      have hwj_not : ¬ (wj = u ∨ wj = v) := by
        rintro (h | h)
        · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hwj_spec.1)).1 h
        · exact (Finset.mem_erase.mp hwj_spec.1).1 h
      change f' wi ≠ f' wj
      simp only [f', hwi_not, hwj_not, ↓reduceIte]
      intro heq
      have hval : (g wi).val = (g wj).val := by simpa using congrArg Fin.val heq
      rw [hwi_spec.2, hwj_spec.2] at hval
      exact hij (Fin.ext hval)
    · right
      simp only [a, hi, hj, ↓reduceDIte]
      let wi := (hg_surj ⟨i.val, hi⟩).choose
      have hwi_spec := (hg_surj ⟨i.val, hi⟩).choose_spec
      have hwi_not : ¬ (wi = u ∨ wi = v) := by
        rintro (h | h)
        · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hwi_spec.1)).1 h
        · exact (Finset.mem_erase.mp hwi_spec.1).1 h
      have hright_uv : (if j.val = q - 1 then u else v) = u ∨ (if j.val = q - 1 then u else v) = v := by
        split_ifs <;> simp
      change f' wi ≠ f' (if j.val = q - 1 then u else v)
      simp only [f', hwi_not, hright_uv, ↓reduceIte]
      intro heq
      have hval := congrArg Fin.val heq
      have hlt := (g wi).isLt
      simp only at hval
      omega
    · right
      simp only [a, hi, hj, ↓reduceDIte]
      let wj := (hg_surj ⟨j.val, hj⟩).choose
      have hwj_spec := (hg_surj ⟨j.val, hj⟩).choose_spec
      have hwj_not : ¬ (wj = u ∨ wj = v) := by
        rintro (h | h)
        · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hwj_spec.1)).1 h
        · exact (Finset.mem_erase.mp hwj_spec.1).1 h
      have hleft_uv : (if i.val = q - 1 then u else v) = u ∨ (if i.val = q - 1 then u else v) = v := by
        split_ifs <;> simp
      change f' (if i.val = q - 1 then u else v) ≠ f' wj
      simp only [f', hleft_uv, hwj_not, ↓reduceIte]
      intro heq
      have hval := congrArg Fin.val heq
      have hlt := (g wj).isLt
      simp only at hval
      omega
    · left
      simp only [a, hi, hj, ↓reduceDIte]
      have hilt := i.isLt
      have hjlt := j.isLt
      by_cases hi1 : i.val = q - 1
      · have hj1 : j.val ≠ q - 1 := fun h => hij (Fin.ext (by omega))
        simp only [hi1, hj1, ↓reduceIte]
        exact hH
      · have hj1 : j.val = q - 1 := by omega
        simp only [hi1, hj1, ↓reduceIte]
        exact hH.symm
  intro heq
  rw [heq] at hJ_in_G
  exact hJ_not_H hJ_in_G

private theorem resp_injOn_setB {q n : ℕ} (hq : 3 ≤ q) (hn : q < n) :
    Set.InjOn (resp q n) ((setB q n) : Set (SimpleGraph (Fin n))) := by
  intro G₁ hG₁ G₂ hG₂ hresp
  have hB₁ : ok (q - 1) n G₁ := mem_setB.mp hG₁
  have hB₂ : ok (q - 1) n G₂ := mem_setB.mp hG₂
  ext u v
  constructor
  · intro h1
    by_contra hnot2
    exact resp_ne_of_extra_edge hq hn hB₂ h1 hnot2 hresp.symm
  · intro h2
    by_contra hnot1
    exact resp_ne_of_extra_edge hq hn hB₁ h2 hnot1 hresp

private theorem resp_notMem_imgB {q n : ℕ} (hq : 3 ≤ q) (hn : q < n)
    {H : SimpleGraph (Fin n)} (hnotB : ¬ ok (q - 1) n H) :
    resp q n H ∉ imgResp q n (setB q n) := by
  intro hmem
  obtain ⟨G, hG, hresp⟩ := mem_imgResp.mp hmem
  have hB : ok (q - 1) n G := mem_setB.mp hG
  have hle : ∀ u v, H.Adj u v → G.Adj u v := by
    intro u v hH
    by_contra hnotG
    exact resp_ne_of_extra_edge hq hn hB hH hnotG hresp
  exact hnotB (ok_anti_graph hle hB)

private theorem setB_card_le_setC_card {q n : ℕ} (hq : 3 ≤ q) (hn : q < n) :
    (setB q n).card ≤ (setC q n).card := by
  have hsub : imgResp q n (setB q n) ⊆ setC q n := by
    apply imgResp_subset
    intro G hG
    exact mem_setQ.mpr (ok_mono_colors (by omega) (mem_setB.mp hG))
  calc
    (setB q n).card = (imgResp q n (setB q n)).card :=
      (card_imgResp_of_injOn (resp_injOn_setB hq hn)).symm
    _ ≤ (setC q n).card := Finset.card_le_card hsub

private theorem card_pairs_eq_choose (m : ℕ) :
    (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)).card = Nat.choose m 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    let S := Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) => p.1 < p.2)
    let S1 := S.filter (fun p => p.2.val < m)
    let S2 := S.filter (fun p => ¬ p.2.val < m)
    have hsplit : S.card = S1.card + S2.card := by
      have hunion : S1 ∪ S2 = S := by
        ext p; simp only [S1, S2, Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun p h1 h2 =>
        (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hS1 : S1.card = Nat.choose m 2 := by
      rw [← ih]
      refine Finset.card_bij (fun p hp => (⟨p.1.val, by
          have hlt : p.1.val < p.2.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          have h2 : p.2.val < m := (Finset.mem_filter.mp hp).2
          omega⟩, ⟨p.2.val, (Finset.mem_filter.mp hp).2⟩)) ?_ ?_ ?_
      · intro p hp
        have h1 := (Finset.mem_filter.mp hp).1
        have h2 := (Finset.mem_filter.mp hp).2
        have hlt : p.1.val < p.2.val := (Finset.mem_filter.mp h1).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact hlt
      · intro p₁ hp₁ p₂ hp₂ heq
        ext
        · exact congrArg (fun r => r.1.val) heq
        · exact congrArg (fun r => r.2.val) heq
      · intro r hr
        have hlt : r.1.val < r.2.val := (Finset.mem_filter.mp hr).2
        refine ⟨(Fin.castSucc r.1, Fin.castSucc r.2), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, r.2.isLt⟩
        · ext <;> rfl
    have hS2 : S2.card = m := by
      calc
        S2.card = (Finset.univ : Finset (Fin m)).card := by
          refine Finset.card_bij (fun p hp => ⟨p.1.val, by
              have h1 := (Finset.mem_filter.mp hp).1
              have h2 := (Finset.mem_filter.mp hp).2
              have hlt : p.1.val < p.2.val := (Finset.mem_filter.mp h1).2
              have := p.2.isLt
              omega⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro p₁ hp₁ p₂ hp₂ heq
            have h2₁ := (Finset.mem_filter.mp hp₁).2
            have h2₂ := (Finset.mem_filter.mp hp₂).2
            have hp2₁ := p₁.2.isLt
            have hp2₂ := p₂.2.isLt
            ext
            · exact by simpa using congrArg Fin.val heq
            · omega
          · intro u _
            refine ⟨(Fin.castSucc u, Fin.last m), ?_, ?_⟩
            · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isLt⟩, by simp⟩
            · ext; rfl
        _ = m := by simp
    rw [hsplit, hS1, hS2, Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

private def projPair {n : ℕ} (x y : Fin (n + 1)) (hxy : x < y) (u : Fin (n + 1)) : Fin n :=
  if h1 : u = y then ⟨x.val, lt_of_lt_of_le hxy (Nat.le_of_lt_succ y.isLt)⟩
  else if h2 : u.val < y.val then ⟨u.val, lt_of_lt_of_le h2 (Nat.le_of_lt_succ y.isLt)⟩
  else ⟨u.val - 1, by
    have hu := u.isLt
    have hne : u.val ≠ y.val := fun hv => h1 (Fin.ext hv)
    omega⟩

private theorem projPair_eq_iff {n : ℕ} {x y : Fin (n + 1)} (hxy : x < y) (u v : Fin (n + 1)) :
    projPair x y hxy u = projPair x y hxy v ↔
      u = v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  have hx_lt : x.val < y.val := hxy
  have hpx : projPair x y hxy x = ⟨x.val, lt_of_lt_of_le hxy (Nat.le_of_lt_succ y.isLt)⟩ := by
    have hne : x ≠ y := ne_of_lt hxy
    simp [projPair, hne, hx_lt]
  have hpy : projPair x y hxy y = ⟨x.val, lt_of_lt_of_le hxy (Nat.le_of_lt_succ y.isLt)⟩ := by
    simp [projPair]
  constructor
  · intro heq
    by_cases huy : u = y <;> by_cases hvy : v = y
    · exact Or.inl (huy.trans hvy.symm)
    · subst u
      rw [hpy] at heq
      have hval := congrArg Fin.val heq
      by_cases hvlt : v.val < y.val
      · simp only [projPair, hvy, hvlt, ↓reduceDIte] at hval
        exact Or.inr (Or.inr ⟨rfl, Fin.ext hval.symm⟩)
      · simp only [projPair, hvy, hvlt, ↓reduceDIte] at hval
        omega
    · subst v
      rw [hpy] at heq
      have hval := congrArg Fin.val heq
      by_cases hult : u.val < y.val
      · simp only [projPair, huy, hult, ↓reduceDIte] at hval
        exact Or.inr (Or.inl ⟨Fin.ext hval, rfl⟩)
      · simp only [projPair, huy, hult, ↓reduceDIte] at hval
        omega
    · have hval := congrArg Fin.val heq
      by_cases hult : u.val < y.val <;> by_cases hvlt : v.val < y.val
      · simp only [projPair, huy, hvy, hult, hvlt, ↓reduceDIte] at hval
        exact Or.inl (Fin.ext hval)
      · simp only [projPair, huy, hvy, hult, hvlt, ↓reduceDIte] at hval
        have hvne : v.val ≠ y.val := fun h => hvy (Fin.ext h)
        omega
      · simp only [projPair, huy, hvy, hult, hvlt, ↓reduceDIte] at hval
        have hune : u.val ≠ y.val := fun h => huy (Fin.ext h)
        omega
      · simp only [projPair, huy, hvy, hult, hvlt, ↓reduceDIte] at hval
        have hune : u.val ≠ y.val := fun h => huy (Fin.ext h)
        have hvne : v.val ≠ y.val := fun h => hvy (Fin.ext h)
        exact Or.inl (Fin.ext (by omega))
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · rw [hpx, hpy]
    · rw [hpy, hpx]

private def liftPair {n : ℕ} (_x y : Fin (n + 1)) (_hxy : _x < y) (w : Fin n) : Fin (n + 1) :=
  if w.val < y.val then ⟨w.val, Nat.lt_succ_of_lt w.isLt⟩
  else ⟨w.val + 1, Nat.succ_lt_succ w.isLt⟩

private theorem projPair_liftPair {n : ℕ} {x y : Fin (n + 1)} (hxy : x < y) (w : Fin n) :
    projPair x y hxy (liftPair x y hxy w) = w := by
  by_cases hw : w.val < y.val
  · have hne : (⟨w.val, Nat.lt_succ_of_lt w.isLt⟩ : Fin (n + 1)) ≠ y :=
      fun h => Nat.ne_of_lt hw (congrArg Fin.val h)
    simp only [liftPair, hw, ↓reduceIte, projPair, hne, ↓reduceDIte]
  · have hgt : y.val < w.val + 1 := by omega
    have hne : (⟨w.val + 1, Nat.succ_lt_succ w.isLt⟩ : Fin (n + 1)) ≠ y :=
      fun h => Nat.ne_of_gt hgt (congrArg Fin.val h)
    have hnotlt : ¬ w.val + 1 < y.val := by omega
    simp only [liftPair, hw, ↓reduceIte, projPair, hne, hnotlt, ↓reduceDIte]
    ext
    simp

private def contractGraph {n : ℕ} (G : SimpleGraph (Fin (n + 1)))
    (x y : Fin (n + 1)) (hxy : x < y) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ∃ u v, projPair x y hxy u = a ∧ projPair x y hxy v = b ∧ G.Adj u v
  symm := ⟨fun _ _ h => by
    obtain ⟨hne, u, v, hu, hv, huv⟩ := h
    exact ⟨hne.symm, v, u, hv, hu, huv.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem contractGraph_sup {n : ℕ} (G J : SimpleGraph (Fin (n + 1)))
    (x y : Fin (n + 1)) (hxy : x < y) :
    contractGraph (G ⊔ J) x y hxy = contractGraph G x y hxy ⊔ contractGraph J x y hxy := by
  ext a b
  simp only [contractGraph, SimpleGraph.sup_adj]
  constructor
  · rintro ⟨hne, u, v, hu, hv, hG | hJ⟩
    · exact Or.inl ⟨hne, u, v, hu, hv, hG⟩
    · exact Or.inr ⟨hne, u, v, hu, hv, hJ⟩
  · rintro (⟨hne, u, v, hu, hv, hG⟩ | ⟨hne, u, v, hu, hv, hJ⟩)
    · exact ⟨hne, u, v, hu, hv, Or.inl hG⟩
    · exact ⟨hne, u, v, hu, hv, Or.inr hJ⟩

private theorem diam_forces_same_color {q n : ℕ} {G : SimpleGraph (Fin n)}
    {a : Fin (q - 1) → Fin n} (_ha_inj : Function.Injective a)
    (ha_cliq : ∀ i j, i ≠ j → G.Adj (a i) (a j))
    {x y : Fin n} (hxy_adj : ∀ i, G.Adj x (a i) ∧ G.Adj y (a i))
    {f : Fin n → Fin q} (hf : ∀ u v, G.Adj u v → f u ≠ f v) : f x = f y := by
  classical
  have hfa_inj : Function.Injective (fun i => f (a i)) := by
    intro i j hij
    by_contra hne
    exact hf (a i) (a j) (ha_cliq i j hne) hij
  let I := (Finset.univ : Finset (Fin (q - 1))).image (fun i => f (a i))
  have hI_card : I.card = q - 1 := by
    rw [Finset.card_image_of_injective _ hfa_inj, Finset.card_univ, Fintype.card_fin]
  have hx_not : f x ∉ I := by
    intro hm
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    exact hf x (a i) (hxy_adj i).1 hi.symm
  have hy_not : f y ∉ I := by
    intro hm
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    exact hf y (a i) (hxy_adj i).2 hi.symm
  by_contra hne
  have hsub : insert (f x) (insert (f y) I) ⊆ Finset.univ := Finset.subset_univ _
  have hcard_le := Finset.card_le_card hsub
  have hx_not2 : f x ∉ insert (f y) I := by
    intro hm
    rcases Finset.mem_insert.mp hm with h | h
    · exact hne h
    · exact hx_not h
  rw [Finset.card_insert_of_notMem hx_not2, Finset.card_insert_of_notMem hy_not, hI_card,
    Finset.card_univ, Fintype.card_fin] at hcard_le
  have hqpos : 0 < q := Fin.pos (f x)
  omega

private theorem ok_contract_iff {q n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    {x y : Fin (n + 1)} (hxy : x < y)
    (hsame : ∀ f : Fin (n + 1) → Fin q, (∀ u v, G.Adj u v → f u ≠ f v) → f x = f y)
    (hnotGxy : ¬ G.Adj x y) (J : SimpleGraph (Fin (n + 1))) :
    ok q (n + 1) (G ⊔ J) ↔
      ¬ J.Adj x y ∧ ok q n (contractGraph G x y hxy ⊔ contractGraph J x y hxy) := by
  constructor
  · rintro ⟨f, hf⟩
    have hfG : ∀ u v, G.Adj u v → f u ≠ f v := fun u v h => hf u v (Or.inl h)
    have hfxy : f x = f y := hsame f hfG
    refine ⟨fun hJ => hf x y (Or.inr hJ) hfxy, f ∘ liftPair x y hxy, ?_⟩
    intro a b hab
    rw [← contractGraph_sup] at hab
    obtain ⟨_, u, v, hu, hv, huv⟩ := hab
    have hf_eq : ∀ w, f (liftPair x y hxy (projPair x y hxy w)) = f w := by
      intro w
      have hp : projPair x y hxy (liftPair x y hxy (projPair x y hxy w)) = projPair x y hxy w :=
        projPair_liftPair hxy _
      rcases (projPair_eq_iff hxy _ _).mp hp with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h]
      · rw [h1, h2, hfxy]
      · rw [h1, h2, hfxy]
    change f (liftPair x y hxy a) ≠ f (liftPair x y hxy b)
    rw [← hu, ← hv, hf_eq u, hf_eq v]
    exact hf u v huv
  · rintro ⟨hnotJ, h, hh⟩
    refine ⟨h ∘ projPair x y hxy, ?_⟩
    intro u v huv
    have hpne : projPair x y hxy u ≠ projPair x y hxy v := by
      intro heq
      rcases (projPair_eq_iff hxy u v).mp heq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (G ⊔ J).loopless.irrefl u huv
      · rcases huv with hG | hJ
        · exact hnotGxy hG
        · exact hnotJ hJ
      · rcases huv with hG | hJ
        · exact hnotGxy hG.symm
        · exact hnotJ hJ.symm
    apply hh (projPair x y hxy u) (projPair x y hxy v)
    rw [← contractGraph_sup]
    exact ⟨hpne, u, v, rfl, rfl, huv⟩

private noncomputable def liftResp {n : ℕ}
    (z : (Fin (n + 1) × Fin (n + 1)) × Finset (SimpleGraph (Fin n))) :
    Finset (SimpleGraph (Fin (n + 1))) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if h : z.1.1 < z.1.2 then
    Finset.univ.filter (fun J => ¬ J.Adj z.1.1 z.1.2 ∧ contractGraph J z.1.1 z.1.2 h ∈ z.2)
  else ∅

private theorem mem_liftResp {n : ℕ} {x y : Fin (n + 1)} (hxy : x < y)
    {R : Finset (SimpleGraph (Fin n))} {J : SimpleGraph (Fin (n + 1))} :
    J ∈ liftResp ((x, y), R) ↔ ¬ J.Adj x y ∧ contractGraph J x y hxy ∈ R := by
  let _ : ∀ P : Prop, Decidable P := Classical.propDecidable
  simp only [liftResp, hxy, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem part2_recurrence {q n : ℕ} (hq : 3 ≤ q) (hn : q < n) :
    (setC q (n + 1)).card - (setB q (n + 1)).card ≤
      ((setA q (n + 1)).card - (setB q (n + 1)).card) +
        Nat.choose (n + 1) 2 * ((setC q n).card - (setB q n).card) := by
  classical
  let imgB1 := imgResp q (n + 1) (setB q (n + 1))
  let imgB0 := imgResp q n (setB q n)
  have hsubB1 : imgB1 ⊆ setC q (n + 1) := by
    apply imgResp_subset
    intro G hG
    exact mem_setQ.mpr (ok_mono_colors (by omega) (mem_setB.mp hG))
  have hsubB0 : imgB0 ⊆ setC q n := by
    apply imgResp_subset
    intro G hG
    exact mem_setQ.mpr (ok_mono_colors (by omega) (mem_setB.mp hG))
  have hcardB1 : imgB1.card = (setB q (n + 1)).card :=
    card_imgResp_of_injOn (resp_injOn_setB hq (by omega))
  have hcardB0 : imgB0.card = (setB q n).card :=
    card_imgResp_of_injOn (resp_injOn_setB hq hn)
  have hC1_diff : (setC q (n + 1) \ imgB1).card = (setC q (n + 1)).card - (setB q (n + 1)).card := by
    have h := Finset.card_sdiff_add_card_eq_card hsubB1
    omega
  have hC0_diff : (setC q n \ imgB0).card = (setC q n).card - (setB q n).card := by
    have h := Finset.card_sdiff_add_card_eq_card hsubB0
    omega
  have hA1_diff : (setA q (n + 1) \ setB q (n + 1)).card = (setA q (n + 1)).card - (setB q (n + 1)).card := by
    have h := Finset.card_sdiff_add_card_eq_card (setB_subset_setA (n := n + 1) hq)
    omega

  let partA := imgResp q (n + 1) (setA q (n + 1) \ setB q (n + 1))
  let pairs := Finset.univ.filter (fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2)
  let partD := (pairs ×ˢ (setC q n \ imgB0)).image liftResp

  have hcover : setC q (n + 1) \ imgB1 ⊆ partA ∪ partD := by
    intro R hR
    obtain ⟨hRC, hnotB1⟩ := Finset.mem_sdiff.mp hR
    obtain ⟨G, hGQ, rfl⟩ := mem_imgResp.mp hRC
    have hokG : ok q (n + 1) G := mem_setQ.mp hGQ
    by_cases hGA : G ∈ setA q (n + 1)
    · apply Finset.mem_union_left
      refine mem_imgResp.mpr ⟨G, Finset.mem_sdiff.mpr ⟨hGA, ?_⟩, rfl⟩
      intro hGB
      exact hnotB1 (mem_imgResp.mpr ⟨G, hGB, rfl⟩)
    · apply Finset.mem_union_right
      have hnotDiam : ¬ noDiam q (n + 1) G := fun hnd =>
        hGA (mem_setA.mpr ⟨hokG, hnd⟩)
      simp only [noDiam, not_not] at hnotDiam
      obtain ⟨a, ha_inj, ha_cliq, x₀, y₀, hxy₀, hxy₀_adj⟩ := hnotDiam
      have hord : ∃ x y : Fin (n + 1), x < y ∧ ∀ i, G.Adj x (a i) ∧ G.Adj y (a i) := by
        rcases lt_or_gt_of_ne hxy₀ with h | h
        · exact ⟨x₀, y₀, h, hxy₀_adj⟩
        · exact ⟨y₀, x₀, h, fun i => ⟨(hxy₀_adj i).2, (hxy₀_adj i).1⟩⟩
      obtain ⟨x, y, hxy, hxy_adj⟩ := hord
      have hsame : ∀ f : Fin (n + 1) → Fin q, (∀ u v, G.Adj u v → f u ≠ f v) → f x = f y :=
        fun f hf => diam_forces_same_color ha_inj ha_cliq hxy_adj hf
      have hnotGxy : ¬ G.Adj x y := by
        intro hGxy
        obtain ⟨f, hf⟩ := hokG
        exact hf x y hGxy (hsame f hf)
      let H := contractGraph G x y hxy
      have hokH : ok q n H := by
        obtain ⟨f, hf⟩ := hokG
        refine ⟨f ∘ liftPair x y hxy, ?_⟩
        intro u v huv
        obtain ⟨_, u', v', hu', hv', huv'⟩ := huv
        have hfxy : f x = f y := hsame f hf
        have hf_eq : ∀ w, f (liftPair x y hxy (projPair x y hxy w)) = f w := by
          intro w
          have hp := projPair_liftPair hxy (projPair x y hxy w)
          rcases (projPair_eq_iff hxy _ _).mp hp with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h]
          · rw [h1, h2, hfxy]
          · rw [h1, h2, hfxy]
        change f (liftPair x y hxy u) ≠ f (liftPair x y hxy v)
        rw [← hu', ← hv', hf_eq u', hf_eq v']
        exact hf u' v' huv'
      have hnotBH : ¬ ok (q - 1) n H := by
        intro hBH
        let b : Fin ((q - 1) + 1) → Fin n := fun i =>
          if h : i.val < q - 1 then projPair x y hxy (a ⟨i.val, h⟩) else projPair x y hxy x
        apply no_clique_of_ok hBH b
        intro i j hij
        have hne_ax : ∀ k : Fin (q - 1), a k ≠ x := fun k heq => by
          have h := (hxy_adj k).1; rw [heq] at h; exact G.loopless.irrefl x h
        have hne_ay : ∀ k : Fin (q - 1), a k ≠ y := fun k heq => by
          have h := (hxy_adj k).2; rw [heq] at h; exact G.loopless.irrefl y h
        by_cases hi : i.val < q - 1 <;> by_cases hj : j.val < q - 1
        · simp only [b, hi, hj, ↓reduceDIte]
          have hne_ij : (⟨i.val, hi⟩ : Fin (q - 1)) ≠ ⟨j.val, hj⟩ :=
            fun heq => hij (Fin.ext (by simpa using congrArg Fin.val heq))
          have hpne : projPair x y hxy (a ⟨i.val, hi⟩) ≠ projPair x y hxy (a ⟨j.val, hj⟩) := by
            intro heq
            rcases (projPair_eq_iff hxy _ _).mp heq with h | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hne_ij (ha_inj h)
            · exact hne_ax _ h1
            · exact hne_ay _ h1
          exact ⟨hpne, a ⟨i.val, hi⟩, a ⟨j.val, hj⟩, rfl, rfl, ha_cliq _ _ hne_ij⟩
        · simp only [b, hi, hj, ↓reduceDIte]
          have hpne : projPair x y hxy (a ⟨i.val, hi⟩) ≠ projPair x y hxy x := by
            intro heq
            rcases (projPair_eq_iff hxy _ _).mp heq with h | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hne_ax _ h
            · exact hne_ax _ h1
            · exact hne_ay _ h1
          exact ⟨hpne, a ⟨i.val, hi⟩, x, rfl, rfl, (hxy_adj ⟨i.val, hi⟩).1.symm⟩
        · simp only [b, hi, hj, ↓reduceDIte]
          have hpne : projPair x y hxy x ≠ projPair x y hxy (a ⟨j.val, hj⟩) := by
            intro heq
            rcases (projPair_eq_iff hxy _ _).mp heq with h | ⟨_, h2⟩ | ⟨_, h2⟩
            · exact hne_ax _ h.symm
            · exact hne_ay _ h2
            · exact hne_ax _ h2
          exact ⟨hpne, x, a ⟨j.val, hj⟩, rfl, rfl, (hxy_adj ⟨j.val, hj⟩).1⟩
        · exfalso
          exact hij (Fin.ext (by omega))
      have hH_mem : resp q n H ∈ setC q n \ imgB0 := by
        refine Finset.mem_sdiff.mpr ⟨mem_imgResp.mpr ⟨H, mem_setQ.mpr hokH, rfl⟩,
          resp_notMem_imgB hq hn hnotBH⟩
      refine Finset.mem_image.mpr ⟨((x, y), resp q n H),
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, hH_mem⟩, ?_⟩
      ext J
      rw [mem_liftResp hxy, mem_resp, mem_resp]
      exact (ok_contract_iff hxy hsame hnotGxy J).symm

  have hle1 := Finset.card_le_card hcover
  have hle2 := Finset.card_union_le partA partD
  have hleA : partA.card ≤ (setA q (n + 1)).card - (setB q (n + 1)).card := by
    rw [← hA1_diff]
    exact card_imgResp_le
  have hleD : partD.card ≤ Nat.choose (n + 1) 2 * ((setC q n).card - (setB q n).card) := by
    calc
      partD.card ≤ (pairs ×ˢ (setC q n \ imgB0)).card := Finset.card_image_le
      _ = pairs.card * (setC q n \ imgB0).card := Finset.card_product _ _
      _ = Nat.choose (n + 1) 2 * ((setC q n).card - (setB q n).card) := by
        rw [card_pairs_eq_choose (n + 1), hC0_diff]
  omega

private theorem setA_pos {q n : ℕ} (hq : 3 ≤ q) : 1 ≤ (setA q n).card := by
  have hmem : (⊥ : SimpleGraph (Fin n)) ∈ setA q n := by
    refine mem_setA.mpr ⟨⟨fun _ => ⟨0, by omega⟩, fun _ _ h => False.elim h⟩, ?_⟩
    rintro ⟨a, _, _, x, _, _, hx⟩
    exact (hx ⟨0, by omega⟩).1
  exact Finset.card_pos.mpr ⟨⊥, hmem⟩

private theorem setC_succ_le {q n : ℕ} (hq : 3 ≤ q) (hn : q < n) :
    (setC q (n + 1)).card ≤ (setA q (n + 1)).card + Nat.choose (n + 1) 2 * (setC q n).card := by
  have hrec := part2_recurrence hq hn
  have hB1C1 := setB_card_le_setC_card hq (by omega : q < n + 1)
  have hB1A1 : (setB q (n + 1)).card ≤ (setA q (n + 1)).card :=
    Finset.card_le_card (setB_subset_setA hq)
  have hmul : Nat.choose (n + 1) 2 * ((setC q n).card - (setB q n).card) ≤
      Nat.choose (n + 1) 2 * (setC q n).card :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  omega

private theorem pow2_ge_cube : ∀ k : ℕ, 10 ≤ k → k ^ 3 ≤ 2 ^ k := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro hk
    by_cases h10 : k < 10
    · have hk10 : k = 9 := by omega
      subst hk10; decide
    · have hk10 : 10 ≤ k := by omega
      have hih := ih hk10
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hsq : 10 * k ^ 2 ≤ k ^ 3 := by nlinarith
      have hlin : 10 * k ≤ k ^ 2 := by nlinarith
      have hstep : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by nlinarith
      omega

private theorem choose2_le_sq (m : ℕ) : Nat.choose m 2 ≤ m * m := by
  rw [Nat.choose_two_right]
  calc
    m * (m - 1) / 2 ≤ m * (m - 1) := Nat.div_le_self _ 2
    _ ≤ m * m := Nat.mul_le_mul_left m (Nat.sub_le m 1)

private theorem pow2_ge_mul_choose (M q : ℕ) (hq : 1 ≤ q) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → M * Nat.choose (n + 1) 2 ≤ 2 ^ (n / q) := by
  let K := max 10 (M * 4 * q * q)
  refine ⟨K * q, fun n hn => ?_⟩
  let k := n / q
  have hK_le_k : K ≤ k := (Nat.le_div_iff_mul_le (by omega)).mpr hn
  have h10_le_k : 10 ≤ k := le_trans (le_max_left _ _) hK_le_k
  have hM_le_k : M * 4 * q * q ≤ k := le_trans (le_max_right _ _) hK_le_k
  have hn_lt : n < (k + 1) * q := by
    have hdiv := Nat.div_add_mod n q
    have hmod := Nat.mod_lt n (by omega : 0 < q)
    change q * k + n % q = n at hdiv
    nlinarith
  have hn1_le : n + 1 ≤ 2 * k * q := by nlinarith
  have hsq : (n + 1) * (n + 1) ≤ (4 * q * q) * (k * k) := by
    calc
      (n + 1) * (n + 1) ≤ (2 * k * q) * (2 * k * q) := Nat.mul_le_mul hn1_le hn1_le
      _ = (4 * q * q) * (k * k) := by ring
  calc
    M * Nat.choose (n + 1) 2 ≤ M * ((n + 1) * (n + 1)) := Nat.mul_le_mul_left M (choose2_le_sq (n + 1))
    _ ≤ M * ((4 * q * q) * (k * k)) := Nat.mul_le_mul_left M hsq
    _ = (M * 4 * q * q) * (k * k) := by ring
    _ ≤ k * (k * k) := Nat.mul_le_mul_right (k * k) hM_le_k
    _ = k ^ 3 := by ring
    _ ≤ 2 ^ k := pow2_ge_cube k h10_le_k

private theorem step_mul_bound {q n k : ℕ} (hq : 3 ≤ q) (hn : q < n)
    (hCn : (setC q n).card ≤ k * (setA q n).card) :
    2 ^ (n / q) * (setC q (n + 1)).card ≤
      (2 ^ (n / q) + k * Nat.choose (n + 1) 2) * (setA q (n + 1)).card := by
  have hC1 := setC_succ_le hq hn
  have hgr := part1_growth (n := n) hq
  calc
    2 ^ (n / q) * (setC q (n + 1)).card
        ≤ 2 ^ (n / q) * ((setA q (n + 1)).card + Nat.choose (n + 1) 2 * (setC q n).card) :=
          Nat.mul_le_mul_left _ hC1
    _ = 2 ^ (n / q) * (setA q (n + 1)).card + Nat.choose (n + 1) 2 * (2 ^ (n / q) * (setC q n).card) := by ring
    _ ≤ 2 ^ (n / q) * (setA q (n + 1)).card +
          Nat.choose (n + 1) 2 * (k * (2 ^ (n / q) * (setA q n).card)) := by
          apply Nat.add_le_add_left
          apply Nat.mul_le_mul_left
          calc
            2 ^ (n / q) * (setC q n).card ≤ 2 ^ (n / q) * (k * (setA q n).card) :=
              Nat.mul_le_mul_left _ hCn
            _ = k * (2 ^ (n / q) * (setA q n).card) := by ring
    _ ≤ 2 ^ (n / q) * (setA q (n + 1)).card +
          Nat.choose (n + 1) 2 * (k * (setA q (n + 1)).card) := by
          apply Nat.add_le_add_left
          apply Nat.mul_le_mul_left
          exact Nat.mul_le_mul_left k hgr
    _ = (2 ^ (n / q) + k * Nat.choose (n + 1) 2) * (setA q (n + 1)).card := by ring

private theorem part1_main {q : ℕ} (hq : 3 ≤ q) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      2 ^ (n / q) * (setC q (n + 1)).card ≤
        (2 ^ (n / q) + 2 * Nat.choose (n + 1) 2) * (setA q (n + 1)).card := by
  obtain ⟨N0, hN0⟩ := pow2_ge_mul_choose 4 q (by omega)
  let N1 := max N0 (q + 1)
  have hstep_dec : ∀ n : ℕ, N1 ≤ n → ∀ k : ℕ, 3 ≤ k →
      (setC q n).card ≤ k * (setA q n).card →
      (setC q (n + 1)).card ≤ (k - 1) * (setA q (n + 1)).card := by
    intro n hn k hk hCn
    have h4p : 4 * Nat.choose (n + 1) 2 ≤ 2 ^ (n / q) := hN0 n (le_trans (le_max_left _ _) hn)
    have hqn : q < n := by have := le_trans (le_max_right N0 (q + 1)) hn; omega
    have hbd := step_mul_bound hq hqn hCn
    have hpos : 0 < 4 * 2 ^ (n / q) := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    apply Nat.le_of_mul_le_mul_left _ hpos
    have h4k : 4 + k ≤ 4 * (k - 1) := by omega
    calc
      4 * 2 ^ (n / q) * (setC q (n + 1)).card
          = 4 * (2 ^ (n / q) * (setC q (n + 1)).card) := by ring
      _ ≤ 4 * ((2 ^ (n / q) + k * Nat.choose (n + 1) 2) * (setA q (n + 1)).card) :=
            Nat.mul_le_mul_left 4 hbd
      _ = (4 * 2 ^ (n / q) + k * (4 * Nat.choose (n + 1) 2)) * (setA q (n + 1)).card := by ring
      _ ≤ (4 * 2 ^ (n / q) + k * 2 ^ (n / q)) * (setA q (n + 1)).card := by
            apply Nat.mul_le_mul_right
            exact Nat.add_le_add_left (Nat.mul_le_mul_left k h4p) _
      _ = (4 + k) * 2 ^ (n / q) * (setA q (n + 1)).card := by ring
      _ ≤ (4 * (k - 1)) * 2 ^ (n / q) * (setA q (n + 1)).card := by
            apply Nat.mul_le_mul_right
            exact Nat.mul_le_mul_right _ h4k
      _ = 4 * 2 ^ (n / q) * ((k - 1) * (setA q (n + 1)).card) := by ring
  have hdesc : ∀ d : ℕ, d ≤ (setC q N1).card →
      (setC q (N1 + d)).card ≤ ((setC q N1).card + 2 - d) * (setA q (N1 + d)).card := by
    intro d
    induction d with
    | zero =>
      intro _
      have hpos : 1 ≤ (setA q N1).card := setA_pos hq
      calc
        (setC q (N1 + 0)).card = (setC q N1).card := rfl
        _ ≤ ((setC q N1).card + 2) * 1 := by omega
        _ ≤ ((setC q N1).card + 2 - 0) * (setA q (N1 + 0)).card := Nat.mul_le_mul_left _ hpos
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hk3 : 3 ≤ (setC q N1).card + 2 - d := by omega
      have hnext := hstep_dec (N1 + d) (by omega) ((setC q N1).card + 2 - d) hk3 hprev
      have hsub : (setC q N1).card + 2 - d - 1 = (setC q N1).card + 2 - (d + 1) := by omega
      rw [hsub] at hnext
      exact hnext
  let N := N1 + (setC q N1).card
  have hbase : (setC q N).card ≤ 2 * (setA q N).card := by
    have h := hdesc (setC q N1).card (le_refl _)
    have h2 : (setC q N1).card + 2 - (setC q N1).card = 2 := by omega
    rwa [h2] at h
  have hpres : ∀ m : ℕ, (setC q (N + m)).card ≤ 2 * (setA q (N + m)).card := by
    intro m
    induction m with
    | zero => exact hbase
    | succ m ih =>
      have h4p : 4 * Nat.choose (N + m + 1) 2 ≤ 2 ^ ((N + m) / q) :=
        hN0 (N + m) (by omega)
      have hqn : q < N + m := by
        have := le_max_right N0 (q + 1)
        change q < N1 + (setC q N1).card + m; omega
      have hbd := step_mul_bound hq hqn ih
      have hpos : 0 < 2 ^ ((N + m) / q) := Nat.pow_pos (by omega)
      apply Nat.le_of_mul_le_mul_left _ hpos
      have h2p : 2 ^ ((N + m) / q) + 2 * Nat.choose (N + m + 1) 2 ≤ 2 * 2 ^ ((N + m) / q) := by omega
      calc
        2 ^ ((N + m) / q) * (setC q (N + m + 1)).card
            ≤ (2 ^ ((N + m) / q) + 2 * Nat.choose (N + m + 1) 2) * (setA q (N + m + 1)).card := hbd
        _ ≤ (2 * 2 ^ ((N + m) / q)) * (setA q (N + m + 1)).card := Nat.mul_le_mul_right _ h2p
        _ = 2 ^ ((N + m) / q) * (2 * (setA q (N + m + 1)).card) := by ring
  refine ⟨N, fun n hn => ?_⟩
  have hCn : (setC q n).card ≤ 2 * (setA q n).card := by
    have hEq : N + (n - N) = n := Nat.add_sub_of_le hn
    have h := hpres (n - N)
    rwa [hEq] at h
  have hqn : q < n := by
    have := le_max_right N0 (q + 1)
    have : N1 ≤ N := Nat.le_add_right _ _
    omega
  exact step_mul_bound hq hqn hCn

private theorem part2_main {q : ℕ} (hq : 3 ≤ q)
    (hAB : ∀ t : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → t * (setA q n).card ≤ (t + 1) * (setB q n).card) :
    ∀ t : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → t * (setC q n).card ≤ (t + 1) * (setB q n).card := by
  obtain ⟨N0, hN0⟩ := part1_main hq
  intro t
  by_cases ht0 : t = 0
  · subst ht0; exact ⟨0, fun _ _ => by simp⟩
  · obtain ⟨N1, hN1⟩ := hAB (2 * t + 1)
    obtain ⟨N2, hN2⟩ := pow2_ge_mul_choose (4 * t) q (by omega)
    refine ⟨max (max (N0 + 1) N1) (N2 + 1), fun n hn => ?_⟩
    have hn_ge_N0 : N0 + 1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
    have hn_ge_N1 : N1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
    have hn_ge_N2 : N2 + 1 ≤ n := le_trans (le_max_right _ _) hn
    let m := n - 1
    have hmn : m + 1 = n := by omega
    rw [← hmn]
    have hP1 := hN0 m (by omega)
    have hABn : (2 * t + 1) * (setA q (m + 1)).card ≤ (2 * t + 2) * (setB q (m + 1)).card := by
      have h := hN1 n hn_ge_N1
      rwa [← hmn] at h
    have h4t : 4 * t * Nat.choose (m + 1) 2 ≤ 2 ^ (m / q) := hN2 m (by omega)
    let M := 2 ^ (m / q)
    let P := 2 * Nat.choose (m + 1) 2
    have h2tP : 2 * t * P ≤ M := by
      have : 2 * t * P = 4 * t * Nat.choose (m + 1) 2 := by dsimp [P]; ring
      omega
    have hpos : 0 < (2 * t + 1) * M := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    apply Nat.le_of_mul_le_mul_left _ hpos
    calc
      (2 * t + 1) * M * (t * (setC q (m + 1)).card)
          = t * (2 * t + 1) * (M * (setC q (m + 1)).card) := by ring
      _ ≤ t * (2 * t + 1) * ((M + P) * (setA q (m + 1)).card) := Nat.mul_le_mul_left _ hP1
      _ = t * (M + P) * ((2 * t + 1) * (setA q (m + 1)).card) := by ring
      _ ≤ t * (M + P) * ((2 * t + 2) * (setB q (m + 1)).card) := Nat.mul_le_mul_left _ hABn
      _ = (2 * t * (t + 1) * M + (t + 1) * (2 * t * P)) * (setB q (m + 1)).card := by ring
      _ ≤ (2 * t * (t + 1) * M + (t + 1) * M) * (setB q (m + 1)).card := by
            apply Nat.mul_le_mul_right
            exact Nat.add_le_add_left (Nat.mul_le_mul_left (t + 1) h2tP) _
      _ = (2 * t + 1) * M * ((t + 1) * (setB q (m + 1)).card) := by ring

end PEqualNP.Outside.L_lib_3234

theorem PEqualNP.Outside.L_lib_3234 :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ q : Nat, 3 ≤ q →
  let gs := fun n : Nat => (Finset.univ : Finset (SimpleGraph (Fin n)))
  let ok := fun (k n : Nat) (G : SimpleGraph (Fin n)) =>
    ∃ f : Fin n → Fin k, ∀ u v, G.Adj u v → f u ≠ f v
  let C := fun n : Nat => (((gs n).filter (ok q n)).image
    (fun G => (gs n).filter (fun J => ok q n (G ⊔ J)))).card
  let B := fun n : Nat => ((gs n).filter (ok (q-1) n)).card
  let A := fun n : Nat => ((gs n).filter (fun G => ok q n G ∧
    ¬ ∃ a : Fin (q-1) → Fin n, Function.Injective a ∧
      (∀ i j, i ≠ j → G.Adj (a i) (a j)) ∧
      ∃ x y : Fin n, x ≠ y ∧ ∀ i, G.Adj x (a i) ∧ G.Adj y (a i))).card
  let upper := fun (X Y : Nat → Nat) => ∀ t : Nat,
    ∃ N : Nat, ∀ n : Nat, N ≤ n → t * X n ≤ (t+1) * Y n
  (∃ N : Nat, ∀ n : Nat, N ≤ n →
    2 ^ (n / q) * C (n+1) ≤
      (2 ^ (n / q) + 2 * Nat.choose (n+1) 2) * A (n+1)) ∧
  (upper A B → upper C B) := by
  intro q hq
  exact ⟨PEqualNP.Outside.L_lib_3234.part1_main hq,
    fun hAB => PEqualNP.Outside.L_lib_3234.part2_main hq hAB⟩
