import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_881_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem tri_succ (j : ℕ) : (j + 1) * (j + 1 - 1) / 2 = j * (j - 1) / 2 + j := by
  have h := Nat.choose_succ_succ' j 1
  rw [Nat.choose_one_right] at h
  rw [← Nat.choose_two_right, ← Nat.choose_two_right]
  exact h.trans (Nat.add_comm _ _)

theorem tri_mono {a b : ℕ} (h : a ≤ b) : a * (a - 1) / 2 ≤ b * (b - 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

theorem pair_lt {i j m : ℕ} (hij : i < j) (hjm : j < m) : j * (j - 1) / 2 + i < m * (m - 1) / 2 := by
  have h1 := tri_succ j
  have h2 := tri_mono (show j + 1 ≤ m by omega)
  omega

theorem pair_inj {i j i' j' : ℕ} (h : i < j) (h' : i' < j')
    (he : j * (j - 1) / 2 + i = j' * (j' - 1) / 2 + i') : i = i' ∧ j = j' := by
  rcases lt_trichotomy j j' with hj | hj | hj
  · have := pair_lt h hj
    omega
  · subst hj
    omega
  · have := pair_lt h' hj
    omega

theorem decode : ∀ m e : ℕ, e < m * (m - 1) / 2 → ∃ a b, a < b ∧ b < m ∧ b * (b - 1) / 2 + a = e := by
  intro m
  induction m with
  | zero => intro e he; simp at he
  | succ m ih =>
    intro e he
    have h1 := tri_succ m
    by_cases hl : e < m * (m - 1) / 2
    · obtain ⟨a, b, hab, hb, hab2⟩ := ih e hl
      exact ⟨a, b, hab, by omega, hab2⟩
    · exact ⟨e - m * (m - 1) / 2, m, by omega, by omega, by omega⟩

theorem eval_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (l : List ℕ) (f f' : ℕ → Bool)
    (h : ∀ j ∈ l, f j = true → f' j = true) : op.eval (l.map f) = true → op.eval (l.map f') = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id]
    intro H j hj
    exact h j hj (H j hj)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id]
    rintro ⟨j, hj, hf⟩
    exact ⟨j, hj, h j hj hf⟩

theorem fold_mono (e : ℕ) : ∀ (gs : List Gate) (w w' : List Bool),
    (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) → (∀ g ∈ gs, e ∉ g.inputs) → w.length = w'.length →
    (∀ i, i ≠ e → w.getD i false = true → w'.getD i false = true) →
    ∀ i, i ≠ e →
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w).getD i false = true →
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w').getD i false = true := by
  intro gs
  induction gs with
  | nil => intro w w' _ _ _ h; simpa using h
  | cons g gs ih =>
    intro w w' hop hin hlen h
    simp only [List.foldl_cons]
    apply ih
    · exact fun g' hg' => hop g' (List.mem_cons_of_mem _ hg')
    · exact fun g' hg' => hin g' (List.mem_cons_of_mem _ hg')
    · simp [hlen]
    · intro i hi hw
      by_cases h1 : i < w.length
      · rw [List.getD_append _ _ _ _ h1] at hw
        rw [List.getD_append _ _ _ _ (by omega)]
        exact h i hi hw
      · rw [List.getD_append_right _ _ _ _ (by omega)] at hw
        rw [List.getD_append_right _ _ _ _ (by omega)]
        by_cases h2 : i = w.length
        · subst h2
          rw [← hlen]
          simp only [Nat.sub_self, List.getD_cons_zero] at hw ⊢
          apply eval_mono g.op (hop g List.mem_cons_self) g.inputs _ _ _ hw
          intro j hj hj2
          exact h j (fun hje => hin g List.mem_cons_self (hje ▸ hj)) hj2
        · have h3 : i - w.length = (i - w.length - 1) + 1 := by omega
          rw [h3] at hw
          simp at hw

theorem reads (C : Circuit) (hC : Monotone2 C) (e : ℕ) (x z : List Bool) (hlen : x.length = z.length)
    (hxz : ∀ i, i ≠ e → x.getD i false = true → z.getD i false = true)
    (hx : C.eval x = true) (hz : C.eval z = false) : C.output = e ∨ ∃ g ∈ C.gates, e ∈ g.inputs := by
  by_contra H
  simp only [not_or, not_exists, not_and] at H
  obtain ⟨ho, hg⟩ := H
  have hop : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or := by
    intro g hg'
    have := (hC g hg').1
    simpa using this
  unfold Circuit.eval Circuit.wires at hx hz
  have := fold_mono e C.gates x z hop hg hlen hxz C.output ho hx
  rw [this] at hz
  exact Bool.noConfusion hz

theorem flat_len : ∀ gs : List Gate, (∀ g ∈ gs, g.inputs.length ≤ 2) →
    (gs.flatMap Gate.inputs).length ≤ 2 * gs.length := by
  intro gs
  induction gs with
  | nil => intro _; simp
  | cons g gs ih =>
    intro h
    have h1 := h g List.mem_cons_self
    have h2 := ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem count (C : Circuit) (hC : Monotone2 C) (N : ℕ)
    (h : ∀ e < N, C.output = e ∨ ∃ g ∈ C.gates, e ∈ g.inputs) : N ≤ 2 * C.size + 1 := by
  have hsub : (Finset.range N).erase C.output ⊆ (C.gates.flatMap Gate.inputs).toFinset := by
    intro e he
    rw [Finset.mem_erase, Finset.mem_range] at he
    rcases h e he.2 with h1 | ⟨g, hg, hge⟩
    · exact absurd h1.symm he.1
    · rw [List.mem_toFinset, List.mem_flatMap]
      exact ⟨g, hg, hge⟩
  have h1 := Finset.card_le_card hsub
  have h2 := List.toFinset_card_le (C.gates.flatMap Gate.inputs)
  have h3 := flat_len C.gates (fun g hg => (hC g hg).2)
  have h4 : (Finset.range N).card - 1 ≤ ((Finset.range N).erase C.output).card :=
    Finset.pred_card_le_card_erase
  rw [Finset.card_range] at h4
  unfold Circuit.size
  omega

def pairs {m : ℕ} (K : Finset (Fin m)) : Finset ℕ :=
  (K.offDiag.filter (fun p => p.1 < p.2)).image (fun p => (p.2 : ℕ) * ((p.2 : ℕ) - 1) / 2 + (p.1 : ℕ))

theorem mem_pairs {m : ℕ} (K : Finset (Fin m)) (t : ℕ) :
    t ∈ pairs K ↔ ∃ i ∈ K, ∃ j ∈ K, (i : ℕ) < (j : ℕ) ∧ (j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ) = t := by
  unfold pairs
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨i, j⟩, hp, rfl⟩
    rw [Finset.mem_filter, Finset.mem_offDiag] at hp
    exact ⟨i, hp.1.1, j, hp.1.2.1, Fin.lt_def.mp hp.2, rfl⟩
  · rintro ⟨i, hi, j, hj, hij, rfl⟩
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hi, hj, Fin.ne_of_lt (Fin.lt_def.mpr hij)⟩,
      Fin.lt_def.mpr hij⟩, rfl⟩

theorem card_pairs {m k : ℕ} (K : Finset (Fin m)) (hK : K.card = k) : (pairs K).card = k * (k - 1) / 2 := by
  have hinj : Set.InjOn (fun p : Fin m × Fin m => (p.2 : ℕ) * ((p.2 : ℕ) - 1) / 2 + (p.1 : ℕ))
      ↑(K.offDiag.filter (fun p => p.1 < p.2)) := by
    intro p hp q hq hpq
    rw [Finset.mem_coe, Finset.mem_filter] at hp hq
    have h := pair_inj (Fin.lt_def.mp hp.2) (Fin.lt_def.mp hq.2) hpq
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  unfold pairs
  rw [Finset.card_image_of_injOn hinj]
  have hAB := Finset.card_filter_add_card_filter_not (s := K.offDiag) (fun p : Fin m × Fin m => p.1 < p.2)
  have hswap : (K.offDiag.filter (fun p : Fin m × Fin m => p.1 < p.2)).card =
      (K.offDiag.filter (fun p : Fin m × Fin m => ¬ p.1 < p.2)).card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, (Fin.ne_of_lt hp.2).symm⟩, not_lt.mpr (le_of_lt hp.2)⟩
    · intro p _ q _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro q hq
      rw [Finset.mem_filter, Finset.mem_offDiag] at hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_offDiag]
      exact ⟨⟨hq.1.2.1, hq.1.1, fun h => hq.1.2.2 h.symm⟩, lt_of_le_of_ne (not_lt.mp hq.2) (fun h => hq.1.2.2 h.symm)⟩
  rw [Finset.offDiag_card, hK] at hAB
  have h3 := Nat.mul_sub_one k k
  omega

def vec (N : ℕ) (T : Finset ℕ) : Fin N → Bool := fun i => decide ((i : ℕ) ∈ T)

theorem getD_vec (N : ℕ) (T : Finset ℕ) (p : ℕ) :
    (List.ofFn (vec N T)).getD p false = true ↔ p < N ∧ p ∈ T := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  by_cases h : p < N
  · simp [h, vec]
  · simp [h]

theorem count_vec (N : ℕ) (T : Finset ℕ) (hT : ∀ t ∈ T, t < N) :
    (Finset.univ.filter (fun i : Fin N => vec N T i = true)).card = T.card := by
  refine Finset.card_bij (fun (a : Fin N) _ => a.val) ?_ ?_ ?_
  · intro a ha
    simpa [vec] using ha
  · intro a _ b _ h
    exact Fin.ext h
  · intro t ht
    exact ⟨⟨t, hT t ht⟩, by simp [vec, ht], rfl⟩

def Layer (m k : ℕ) (C : Circuit) : Prop :=
  ∀ x : Fin (m * (m - 1) / 2) → Bool,
    (Finset.univ.filter (fun e : Fin (m * (m - 1) / 2) => x e = true)).card = k * (k - 1) / 2 →
    (C.eval (List.ofFn x) = true ↔ ∃ S : Finset (Fin m), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
      (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)

theorem zmem {m : ℕ} (K : Finset (Fin m)) (c w : Fin m) (e e' : ℕ)
    (he' : ((c : ℕ) < (w : ℕ) ∧ e' = (w : ℕ) * ((w : ℕ) - 1) / 2 + (c : ℕ)) ∨
      ((w : ℕ) < (c : ℕ) ∧ e' = (c : ℕ) * ((c : ℕ) - 1) / 2 + (w : ℕ)))
    (i j : Fin m) (hij : (i : ℕ) < (j : ℕ))
    (h : (j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ) ∈ insert e' ((pairs K).erase e)) :
    (i ∈ K ∧ j ∈ K ∧ (j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ) ≠ e) ∨ (i = c ∧ j = w) ∨ (i = w ∧ j = c) := by
  rw [Finset.mem_insert, Finset.mem_erase, mem_pairs] at h
  rcases h with h | ⟨hne, i', hi', j', hj', hij', heq⟩
  · right
    rcases he' with ⟨hcw, rfl⟩ | ⟨hwc, rfl⟩
    · have := pair_inj hij hcw h
      exact Or.inl ⟨Fin.ext this.1, Fin.ext this.2⟩
    · have := pair_inj hij hwc h
      exact Or.inr ⟨Fin.ext this.1, Fin.ext this.2⟩
  · left
    have := pair_inj hij' hij heq
    have h1 : i' = i := Fin.ext this.1
    have h2 : j' = j := Fin.ext this.2
    subst h1
    subst h2
    exact ⟨hi', hj', hne⟩

theorem no_clique {m k : ℕ} (hk : 3 ≤ k) (K : Finset (Fin m)) (hK : K.card = k) (a b c w : Fin m)
    (ha : a ∈ K) (hb : b ∈ K) (hab : (a : ℕ) < (b : ℕ)) (hc : c ∈ K) (hw : w ∉ K) (e' : ℕ)
    (he' : ((c : ℕ) < (w : ℕ) ∧ e' = (w : ℕ) * ((w : ℕ) - 1) / 2 + (c : ℕ)) ∨
      ((w : ℕ) < (c : ℕ) ∧ e' = (c : ℕ) * ((c : ℕ) - 1) / 2 + (w : ℕ)))
    (S : Finset (Fin m)) (hS : S.card = k)
    (hcl : ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ) ∈
      insert e' ((pairs K).erase ((b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ)))) : False := by
  have adj : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → s ∈ K ∨ t = c := by
    intro s hs t ht hst
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hst) with h | h
    · rcases zmem K c w _ e' he' s t h (hcl s hs t ht h) with ⟨h1, -, -⟩ | ⟨h1, -⟩ | ⟨-, h2⟩
      · exact Or.inl h1
      · rw [h1]
        exact Or.inl hc
      · exact Or.inr h2
    · rcases zmem K c w _ e' he' t s h (hcl t ht s hs h) with ⟨-, h1, -⟩ | ⟨h1, -⟩ | ⟨-, h2⟩
      · exact Or.inl h1
      · exact Or.inr h1
      · rw [h2]
        exact Or.inl hc
  have hsub : S ⊆ K := by
    intro s hs
    by_contra hsK
    have hcard : 1 < (S.erase s).card := by
      rw [Finset.card_erase_of_mem hs]
      omega
    obtain ⟨t1, ht1, t2, ht2, h12⟩ := Finset.one_lt_card.mp hcard
    rw [Finset.mem_erase] at ht1 ht2
    have e1 := (adj s hs t1 ht1.2 (Ne.symm ht1.1)).resolve_left hsK
    have e2 := (adj s hs t2 ht2.2 (Ne.symm ht2.1)).resolve_left hsK
    exact h12 (e1.trans e2.symm)
  have hSK : S = K := Finset.eq_of_subset_of_card_le hsub (by rw [hS, hK])
  have haS : a ∈ S := by
    rw [hSK]
    exact ha
  have hbS : b ∈ S := by
    rw [hSK]
    exact hb
  rcases zmem K c w _ e' he' a b hab (hcl a haS b hbS hab) with ⟨-, -, hne⟩ | ⟨-, h2⟩ | ⟨h1, -⟩
  · exact hne rfl
  · rw [← h2] at hw
    exact hw hb
  · rw [← h1] at hw
    exact hw ha

theorem edge_forced (m k : ℕ) (C : Circuit) (hk : 3 ≤ k) (hkm : k < m) (hC : Monotone2 C)
    (hL : Layer m k C) (a b : Fin m) (hab : (a : ℕ) < (b : ℕ)) :
    C.output = (b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ) ∨
      ∃ g ∈ C.gates, (b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ) ∈ g.inputs := by
  have hab' : a ≠ b := Fin.ne_of_lt (Fin.lt_def.mpr hab)
  obtain ⟨K, hsub, -, hK⟩ := Finset.exists_subsuperset_card_eq (s := ({a, b} : Finset (Fin m)))
    (t := Finset.univ) (n := k) (Finset.subset_univ _)
    (by rw [Finset.card_pair hab']; omega) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  have ha : a ∈ K := hsub (by simp)
  have hb : b ∈ K := hsub (by simp)
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := K) (t := Finset.univ)
    (by rw [hK, Finset.card_univ, Fintype.card_fin]; exact hkm)
  have haw : (a : ℕ) ≠ (w : ℕ) := by
    intro h
    have : a = w := Fin.ext h
    rw [this] at ha
    exact hw ha
  obtain ⟨e', he'⟩ : ∃ e' : ℕ, ((a : ℕ) < (w : ℕ) ∧ e' = (w : ℕ) * ((w : ℕ) - 1) / 2 + (a : ℕ)) ∨
      ((w : ℕ) < (a : ℕ) ∧ e' = (a : ℕ) * ((a : ℕ) - 1) / 2 + (w : ℕ)) := by
    rcases lt_or_gt_of_ne haw with h | h
    · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨h, rfl⟩⟩
  set e := (b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ) with hedef
  have hpN : ∀ t ∈ pairs K, t < m * (m - 1) / 2 := by
    intro t ht
    obtain ⟨i, -, j, -, hij, rfl⟩ := (mem_pairs K t).mp ht
    exact pair_lt hij j.isLt
  have he'N : e' < m * (m - 1) / 2 := by
    rcases he' with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact pair_lt h w.isLt
    · exact pair_lt h a.isLt
  have heK : e ∈ pairs K := (mem_pairs K e).mpr ⟨a, ha, b, hb, hab, rfl⟩
  have he'K : e' ∉ pairs K := by
    intro h
    obtain ⟨i, hi, j, hj, hij, heq⟩ := (mem_pairs K e').mp h
    rcases he' with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · have := pair_inj hij h1 heq
      have : j = w := Fin.ext this.2
      rw [this] at hj
      exact hw hj
    · have := pair_inj hij h1 heq
      have : i = w := Fin.ext this.1
      rw [this] at hi
      exact hw hi
  have hZN : ∀ t ∈ insert e' ((pairs K).erase e), t < m * (m - 1) / 2 := by
    intro t ht
    rw [Finset.mem_insert, Finset.mem_erase] at ht
    rcases ht with rfl | ⟨-, ht⟩
    · exact he'N
    · exact hpN t ht
  have hZc : (insert e' ((pairs K).erase e)).card = k * (k - 1) / 2 := by
    rw [Finset.card_insert_of_notMem (fun h => he'K (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem heK, card_pairs K hK]
    have := Finset.card_pos.mpr ⟨e, heK⟩
    rw [card_pairs K hK] at this
    omega
  apply reads C hC e (List.ofFn (vec (m * (m - 1) / 2) (pairs K)))
    (List.ofFn (vec (m * (m - 1) / 2) (insert e' ((pairs K).erase e))))
  · simp
  · intro i hi hx
    rw [getD_vec] at hx ⊢
    exact ⟨hx.1, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hi, hx.2⟩)⟩
  · rw [hL _ (by rw [count_vec _ _ hpN, card_pairs K hK])]
    refine ⟨K, hK, fun i hi j hj hij => ?_⟩
    rw [getD_vec]
    exact ⟨pair_lt hij j.isLt, (mem_pairs K _).mpr ⟨i, hi, j, hj, hij, rfl⟩⟩
  · cases hz : C.eval (List.ofFn (vec (m * (m - 1) / 2) (insert e' ((pairs K).erase e))))
    · rfl
    · exfalso
      rw [hL _ (by rw [count_vec _ _ hZN, hZc])] at hz
      obtain ⟨S, hS, hcl⟩ := hz
      exact no_clique hk K hK a b a w ha hb hab ha hw e' he' S hS
        (fun i hi j hj hij => ((getD_vec _ _ _).mp (hcl i hi j hj hij)).2)

theorem main (m k : ℕ) (C : Circuit) (hk : 3 ≤ k) (hkm : k < m) (hC : Monotone2 C)
    (hL : Layer m k C) : m * (m - 1) / 2 ≤ 2 * C.size + 1 := by
  apply count C hC
  intro e he
  obtain ⟨a, b, hab, hbm, rfl⟩ := decode m e he
  exact edge_forced m k C hk hkm hC hL ⟨a, by omega⟩ ⟨b, hbm⟩ hab

end PEqualNP.Outside.L_clb_881_aux

theorem PEqualNP.Outside.L_clb_881 :
  (∀ (m k : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 3 ≤ k → k < m → PEqualNP.MetaComplexity.Monotone2 C →
        (∀ x : Fin (m * (m - 1) / 2) → Bool, (Finset.univ.filter (fun e : Fin (m * (m - 1) / 2) => x e = true)).card = k * (k - 1) / 2 → (C.eval (List.ofFn x) = true ↔ (∃ S : Finset (Fin m), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true))) →
        m * (m - 1) / 2 ≤ 2 * C.size + 1) :=
  fun m k C hk hkm hC hL => PEqualNP.Outside.L_clb_881_aux.main m k C hk hkm hC hL
