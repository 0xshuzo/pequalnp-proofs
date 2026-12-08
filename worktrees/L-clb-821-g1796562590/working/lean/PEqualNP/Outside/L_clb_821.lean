import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_821_aux

open PEqualNP.CircuitLowerBounds

def mapC (ρ : ℕ → ℕ) (C : Circuit) : Circuit :=
  ⟨C.gates.map (fun g => (⟨g.op, g.inputs.map ρ⟩ : Gate)), ρ C.output⟩

theorem getD_snoc_lt {α : Type} (w : List α) (b d : α) {i : ℕ} (h : i < w.length) :
    (w ++ [b]).getD i d = w.getD i d := List.getD_append _ _ _ _ h

theorem getD_snoc_eq {α : Type} (w : List α) (b d : α) {i : ℕ} (h : i = w.length) :
    (w ++ [b]).getD i d = b := by
  rw [List.getD_append_right _ _ _ _ (by omega)]; simp [h]

theorem getD_snoc_gt {α : Type} (w : List α) (b d : α) {i : ℕ} (h : w.length < i) :
    (w ++ [b]).getD i d = d :=
  List.getD_eq_default _ _ (by simp; omega)

theorem fold_map {α : Type} (dflt : α) (F : GateOp → List α → α) (ρ : ℕ → ℕ) (L L' : ℕ)
    (h0 : ∀ i, i < L → ρ i < L') (h1 : ∀ i, L ≤ i → ρ i = i - L + L') :
    ∀ (gs : List Gate) (j : ℕ) (w w' : List α), w.length = L + j → w'.length = L' + j →
      (∀ i, w'.getD (ρ i) dflt = w.getD i dflt) →
      ∀ i, ((gs.map (fun g => (⟨g.op, g.inputs.map ρ⟩ : Gate))).foldl
          (fun w g => w ++ [F g.op (g.inputs.map fun i => w.getD i dflt)]) w').getD (ρ i) dflt =
        (gs.foldl (fun w g => w ++ [F g.op (g.inputs.map fun i => w.getD i dflt)]) w).getD i dflt
  | [], _, _, _, _, _, hinv => fun i => by
    simp only [List.map_nil, List.foldl_nil]; exact hinv i
  | g :: gs, j, w, w', hw, hw', hinv => by
    simp only [List.map_cons, List.foldl_cons]
    have hb : F g.op ((g.inputs.map ρ).map fun i => w'.getD i dflt) =
        F g.op (g.inputs.map fun i => w.getD i dflt) := by
      rw [List.map_map]
      congr 1
      exact List.map_congr_left (fun i _ => hinv i)
    refine fold_map dflt F ρ L L' h0 h1 gs (j + 1) _ _ (by simp [hw]; omega) (by simp [hw']; omega) ?_
    intro i
    rw [hb]
    rcases lt_trichotomy i (L + j) with hi | hi | hi
    · have hr : ρ i < L' + j := by
        by_cases hiL : i < L
        · have := h0 i hiL; omega
        · have := h1 i (by omega); omega
      rw [getD_snoc_lt _ _ _ (by omega), getD_snoc_lt _ _ _ (by omega)]
      exact hinv i
    · have hr : ρ i = L' + j := by have := h1 i (by omega); omega
      rw [getD_snoc_eq _ _ _ (by omega), getD_snoc_eq _ _ _ (by omega)]
    · have hr : ρ i = i - L + L' := h1 i (by omega)
      rw [getD_snoc_gt _ _ _ (by omega), getD_snoc_gt _ _ _ (by omega)]

theorem eval_mapC (C : Circuit) (ρ : ℕ → ℕ) (x y : List Bool) (L L' : ℕ) (hx : x.length = L)
    (hy : y.length = L') (h0 : ∀ i, i < L → ρ i < L') (h1 : ∀ i, L ≤ i → ρ i = i - L + L')
    (hin : ∀ i, i < L → y.getD (ρ i) false = x.getD i false) : (mapC ρ C).eval y = C.eval x := by
  have inv : ∀ i, y.getD (ρ i) false = x.getD i false := by
    intro i
    by_cases hi : i < L
    · exact hin i hi
    · rw [List.getD_eq_default _ _ (by rw [h1 i (by omega)]; omega), List.getD_eq_default _ _ (by omega)]
  exact fold_map false (fun op l => op.eval l) ρ L L' h0 h1 C.gates 0 x y (by omega) (by omega) inv C.output

theorem getD_replicate_zero (n i : ℕ) : (List.replicate n 0).getD i 0 = 0 := by
  by_cases h : i < n
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp
  · exact List.getD_eq_default _ _ (by simp; omega)

theorem depth_mapC (C : Circuit) (ρ : ℕ → ℕ) (L L' : ℕ)
    (h0 : ∀ i, i < L → ρ i < L') (h1 : ∀ i, L ≤ i → ρ i = i - L + L') :
    (mapC ρ C).depth L' = C.depth L :=
  fold_map 0 (fun _ l => l.foldr max 0 + 1) ρ L L' h0 h1 C.gates 0 _ _ (by simp) (by simp)
    (fun i => by rw [getD_replicate_zero, getD_replicate_zero]) C.output

def tri {α : Type} (n : ℕ) (g : ℕ → ℕ → α) : List α := (List.range n).flatMap (fun j => (List.range j).map (g j))

theorem tri_succ {α : Type} (n : ℕ) (g : ℕ → ℕ → α) : tri (n + 1) g = tri n g ++ (List.range n).map (g n) := by
  simp [tri, List.range_succ, List.flatMap_append]

theorem tri_length {α : Type} (g : ℕ → ℕ → α) : ∀ n, (tri n g).length = n.choose 2
  | 0 => by simp [tri]
  | n + 1 => by
    rw [tri_succ, List.length_append, tri_length g n, List.length_map, List.length_range,
      Nat.choose_succ_succ, Nat.choose_one_right]
    ring

theorem tri_getD {α : Type} (g : ℕ → ℕ → α) (d : α) : ∀ n i j, i < j → j < n →
    (tri n g).getD (j.choose 2 + i) d = g j i
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, i, j, hij, hj => by
    rw [tri_succ]
    by_cases hjn : j < n
    · have hlt : j.choose 2 + i < (tri n g).length := by
        rw [tri_length]
        have h1 : (j + 1).choose 2 = j.choose 2 + j := by
          rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
        have h2 : (j + 1).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 (by omega)
        omega
      rw [List.getD_append _ _ _ _ hlt]
      exact tri_getD g d n i j hij hjn
    · have hjn' : j = n := by omega
      subst hjn'
      rw [List.getD_append_right _ _ _ _ (by rw [tri_length]; omega), tri_length]
      simp only [Nat.add_sub_cancel_left]
      rw [List.getD_eq_getElem _ _ (by simpa using hij)]
      simp

theorem tri_mem {α : Type} (g : ℕ → ℕ → α) (n : ℕ) (a : α) (h : a ∈ tri n g) :
    ∃ j, j < n ∧ ∃ i, i < j ∧ a = g j i := by
  simp only [tri, List.mem_flatMap, List.mem_range, List.mem_map] at h
  obtain ⟨j, hj, i, hi, rfl⟩ := h
  exact ⟨j, hj, i, hi, rfl⟩

theorem count_eq (y : List Bool) :
    y.count true = ((Finset.range y.length).filter (fun i => y.getD i false = true)).card := by
  induction y with
  | nil => simp
  | cons b y ih =>
    rw [List.count_cons, ih, Finset.card_filter, Finset.card_filter, List.length_cons, Finset.sum_range_succ']
    cases b <;> simp

theorem clique_iff (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (y : List Bool) (hy : y.length = n - 1) :
    (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → y.getD (i : ℕ) false = true) ↔
      k - 1 ≤ y.count true := by
  classical
  rw [count_eq, hy]
  constructor
  · rintro ⟨S, hS, hall⟩
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    set M := S.max' hne
    have hcard : (S.erase M).card = k - 1 := by rw [Finset.card_erase_of_mem (S.max'_mem hne), hS]
    rw [← hcard, ← Finset.card_map Fin.valEmbedding]
    apply Finset.card_le_card
    intro a ha
    simp only [Finset.mem_map, Finset.mem_erase, Fin.valEmbedding_apply] at ha
    obtain ⟨i, ⟨hiM, hiS⟩, rfl⟩ := ha
    have hlt : i < M := lt_of_le_of_ne (S.le_max' i hiS) hiM
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by have := M.isLt; have : (i : ℕ) < M := hlt; omega, hall i hiS M (S.max'_mem hne) hlt⟩
  · intro hc
    obtain ⟨T, hTsub, hT⟩ := Finset.exists_subset_card_eq hc
    have hTr : ∀ a ∈ T, a < n - 1 ∧ y.getD a false = true := fun a ha => by
      have := hTsub ha; simp only [Finset.mem_filter, Finset.mem_range] at this; exact this
    let top : Fin n := ⟨n - 1, by omega⟩
    let A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => (i : ℕ) ∈ T)
    have hA : A.card = k - 1 := by
      rw [← hT, ← Finset.card_map Fin.valEmbedding]
      congr 1
      ext a
      simp only [A, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro ha; exact ⟨⟨a, by have := (hTr a ha).1; omega⟩, ha, rfl⟩
    have htop : top ∉ A := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      intro h; have := (hTr _ h).1; simp [top] at this
    refine ⟨insert top A, by rw [Finset.card_insert_of_notMem htop, hA]; omega, ?_⟩
    intro i hi j hj hij
    rcases Finset.mem_insert.1 hi with h | h
    · exfalso; have := j.isLt; rw [h] at hij; simp [top] at hij; omega
    · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact (hTr _ h).2

theorem main :
  ∀ (n k : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 1 ≤ k → k ≤ n →
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
    (∀ x : List Bool, x.length = n.choose 2 →
      (C.eval (x ++ x.map (fun b => !b)) = true ↔
        ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
    ∃ P : PEqualNP.CircuitLowerBounds.Circuit,
      (∀ g ∈ P.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧
      P.size = C.size ∧
      P.depth (2 * (n - 1)) ≤ C.depth (2 * n.choose 2) ∧
      ∀ y : List Bool, y.length = n - 1 →
        (P.eval (y ++ y.map (fun b => !b)) = true ↔ k - 1 ≤ y.count true) := by
  classical
  intro n k C hk hkn hops hC
  set N := n.choose 2 with hN
  let idx : ℕ → ℕ := fun e => (tri n (fun _ i => i)).getD e 0
  have hidx : ∀ e, e < N → idx e < n - 1 := by
    intro e he
    have hmem : idx e ∈ tri n (fun _ i => i) := by
      simp only [idx]
      rw [List.getD_eq_getElem _ _ (by rw [tri_length]; omega)]
      exact List.getElem_mem _
    obtain ⟨j, hj, i, hi, he'⟩ := tri_mem _ n _ hmem
    rw [he']; omega
  let ρ : ℕ → ℕ := fun i => if i < N then idx i else if i < N + N then (n - 1) + idx (i - N)
    else i - (N + N) + ((n - 1) + (n - 1))
  have h0 : ∀ i, i < N + N → ρ i < (n - 1) + (n - 1) := by
    intro i hi
    simp only [ρ]
    split_ifs with h1
    · have := hidx i h1; omega
    · have := hidx (i - N) (by omega); omega
  have h1 : ∀ i, N + N ≤ i → ρ i = i - (N + N) + ((n - 1) + (n - 1)) := by
    intro i hi
    simp only [ρ]
    rw [if_neg (by omega), if_neg (by omega)]
  refine ⟨mapC ρ C, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [mapC, List.mem_map] at hg
    obtain ⟨g0, hg0, rfl⟩ := hg
    exact hops g0 hg0
  · simp [mapC, Circuit.size]
  · have := depth_mapC C ρ (N + N) ((n - 1) + (n - 1)) h0 h1
    rw [show 2 * (n - 1) = (n - 1) + (n - 1) by ring, show 2 * n.choose 2 = N + N by rw [hN]; ring, this]
  · intro y hy
    let xs : List Bool := tri n (fun _ i => y.getD i false)
    have hxs_len : xs.length = N := tri_length _ n
    have hxs_map : xs = (tri n (fun _ i => i)).map (fun i => y.getD i false) := by
      simp [xs, tri, List.map_flatMap, List.map_map]
    have hxs : ∀ e, e < N → xs.getD e false = y.getD (idx e) false := by
      intro e he
      have hl : e < (tri n (fun _ i => i)).length := by rw [tri_length]; omega
      rw [hxs_map, List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map]
      simp only [idx]
      rw [List.getD_eq_getElem _ _ hl]
    have hin : ∀ i, i < N + N → (y ++ y.map (fun b => !b)).getD (ρ i) false =
        (xs ++ xs.map (fun b => !b)).getD i false := by
      intro i hi
      by_cases hiN : i < N
      · have hr : ρ i = idx i := by simp only [ρ]; rw [if_pos hiN]
        have := hidx i hiN
        rw [hr, List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega), hxs i hiN]
      · have hr : ρ i = (n - 1) + idx (i - N) := by simp only [ρ]; rw [if_neg hiN, if_pos hi]
        have := hidx (i - N) (by omega)
        rw [hr, List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), hy,
          hxs_len, Nat.add_sub_cancel_left,
          List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
          List.getElem_map, List.getElem_map, ← List.getD_eq_getElem y false, ← List.getD_eq_getElem xs false,
          hxs (i - N) (by omega)]
    rw [eval_mapC C ρ (xs ++ xs.map (fun b => !b)) (y ++ y.map (fun b => !b)) (N + N) ((n - 1) + (n - 1))
      (by simp [hxs_len]) (by simp [hy]) h0 h1 hin, hC xs hxs_len]
    have hg : ∀ i j : Fin n, (i : ℕ) < (j : ℕ) →
        xs.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = y.getD (i : ℕ) false := by
      intro i j hij
      rw [← Nat.choose_two_right]
      exact tri_getD (fun _ i => y.getD i false) false n i j hij j.isLt
    rw [← clique_iff n k hk hkn y hy]
    constructor
    · rintro ⟨S, hS, hall⟩
      exact ⟨S, hS, fun i hi j hj hij => by rw [← hg i j hij]; exact hall i hi j hj hij⟩
    · rintro ⟨S, hS, hall⟩
      exact ⟨S, hS, fun i hi j hj hij => by rw [hg i j hij]; exact hall i hi j hj hij⟩

end PEqualNP.Outside.L_clb_821_aux

theorem PEqualNP.Outside.L_clb_821 : (∀ (d m t : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ≤ d →
  (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
  C.depth (2 * m) ≤ d →
  (∀ x : List Bool, x.length = m → (C.eval (x ++ x.map (fun b => !b)) = true ↔ t ≤ x.count true)) →
  min t (m - t) < 33 * (max 1 (Nat.log 2 C.size) + 1) * (32 * max 1 (Nat.log 2 C.size) + 1) ^ (d - 2)) →
(∀ (d n k : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ≤ d → 1 ≤ k → k ≤ n →
  (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
  C.depth (2 * n.choose 2) ≤ d →
  (∀ x : List Bool, x.length = n.choose 2 →
    (C.eval (x ++ x.map (fun b => !b)) = true ↔
      ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
  min (k - 1) (n - k) < 33 * (max 1 (Nat.log 2 C.size) + 1) * (32 * max 1 (Nat.log 2 C.size) + 1) ^ (d - 2)) := by
  intro floorThreshold d n k C hd hk hkn hops hdepth hclique
  obtain ⟨P, hPops, hsize, hPdepth, hthreshold⟩ :=
    PEqualNP.Outside.L_clb_821_aux.main n k C hk hkn hops hclique
  have bound := floorThreshold d (n - 1) (k - 1) P hd hPops
    (le_trans hPdepth hdepth) hthreshold
  simpa only [hsize, show n - 1 - (k - 1) = n - k by omega] using bound
