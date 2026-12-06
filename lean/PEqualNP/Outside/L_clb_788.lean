import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_788_aux

open PEqualNP.CircuitLowerBounds

private def edgeIdx (i j : ℕ) : ℕ :=
  j * (j - 1) / 2 + i

private lemma edgeIdx_lt {n i j : ℕ} (hij : i < j) (hjn : j < n) :
    edgeIdx i j < n.choose 2 := by
  have h1 : n.choose 2 = n * (n - 1) / 2 := Nat.choose_two_right n
  rw [h1, edgeIdx]
  have h2 : j * (j - 1) + 2 * i + 2 ≤ n * (n - 1) := by
    have hjn1 : j + 1 ≤ n := hjn
    have hmul : (j + 1) * j ≤ n * (n - 1) := Nat.mul_le_mul hjn1 (by omega)
    have hid : (j + 1) * j = j * (j - 1) + 2 * j := by
      cases j with
      | zero => omega
      | succ k => simp; ring
    omega
  have heven : 2 ∣ j * (j - 1) := Nat.even_mul_pred_self j |>.two_dvd
  rcases heven with ⟨q, hq⟩
  rw [hq] at h2 ⊢
  omega

private lemma edgeIdx_inj {i1 j1 i2 j2 : ℕ} (h1 : i1 < j1) (h2 : i2 < j2)
    (heq : edgeIdx i1 j1 = edgeIdx i2 j2) : i1 = i2 ∧ j1 = j2 := by
  have hlt : ∀ a b c d : ℕ, a < b → b < d → edgeIdx a b < edgeIdx c d := by
    intro a b c d hab hbd
    unfold edgeIdx
    have hb1 : b + 1 ≤ d := hbd
    have hmul : (b + 1) * b ≤ d * (d - 1) := Nat.mul_le_mul hb1 (by omega)
    have hid : (b + 1) * b = b * (b - 1) + 2 * b := by
      cases b with
      | zero => omega
      | succ k => simp; ring
    have hev1 : 2 ∣ b * (b - 1) := (Nat.even_mul_pred_self b).two_dvd
    have hev2 : 2 ∣ d * (d - 1) := (Nat.even_mul_pred_self d).two_dvd
    rcases hev1 with ⟨q1, hq1⟩
    rcases hev2 with ⟨q2, hq2⟩
    rw [hq1] at hid ⊢
    rw [hq2] at hmul ⊢
    omega
  by_cases hj : j1 < j2
  · exact ((ne_of_lt (hlt i1 j1 i2 j2 h1 hj)) heq).elim
  · by_cases hj2 : j2 < j1
    · exact ((ne_of_gt (hlt i2 j2 i1 j1 h2 hj2)) heq).elim
    · have hjeq : j1 = j2 := by omega
      subst hjeq
      unfold edgeIdx at heq
      exact ⟨by omega, rfl⟩

private def eFin {n : ℕ} (i j : Fin n) (h : i.1 < j.1) : Fin (n.choose 2) :=
  ⟨edgeIdx i.1 j.1, edgeIdx_lt h j.2⟩

private lemma exists_edge_endpoints {n : ℕ} (e : Fin (n.choose 2)) :
    ∃ (i j : Fin n) (h : i.1 < j.1), eFin i j h = e := by
  have hmem : ∀ N m : ℕ, m < N.choose 2 → ∃ i j : ℕ, i < j ∧ j < N ∧ edgeIdx i j = m := by
    intro N
    induction N with
    | zero => intro m hm; simp at hm
    | succ k ih =>
      intro m hm
      have hch : (k + 1).choose 2 = k.choose 2 + k := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
      rw [hch] at hm
      by_cases hmk : m < k.choose 2
      · rcases ih m hmk with ⟨i, j, hij, hjk, heq⟩
        exact ⟨i, j, hij, by omega, heq⟩
      · refine ⟨m - k.choose 2, k, ?_, by omega, ?_⟩
        · omega
        · unfold edgeIdx
          have hck : k.choose 2 = k * (k - 1) / 2 := Nat.choose_two_right k
          omega
  rcases hmem n e.1 e.2 with ⟨i, j, hij, hjn, heq⟩
  exact ⟨⟨i, by omega⟩, ⟨j, hjn⟩, hij, Fin.ext heq⟩

private def hasTri {n : ℕ} (E : Finset (Fin (n.choose 2))) : Prop :=
  ∃ S : Finset (Fin n), S.card = 3 ∧ ∀ i ∈ S, ∀ j ∈ S, i.1 < j.1 →
    ∃ h : i.1 < j.1, eFin i j h ∈ E

private def graphList {n : ℕ} (E : Finset (Fin (n.choose 2))) : List Bool :=
  List.ofFn (fun e : Fin (n.choose 2) => decide (e ∈ E))

private lemma graphList_length {n : ℕ} (E : Finset (Fin (n.choose 2))) :
    (graphList E).length = n.choose 2 := by
  simp [graphList]

private lemma graphList_getD {n : ℕ} (E : Finset (Fin (n.choose 2)))
    (e : Fin (n.choose 2)) :
    (graphList E).getD e.1 false = decide (e ∈ E) := by
  simp [graphList, List.getD, e.2]

private def inp {n : ℕ} (E : Finset (Fin (n.choose 2))) : List Bool :=
  graphList E ++ (graphList E).map (fun b => !b)

private lemma inp_length {n : ℕ} (E : Finset (Fin (n.choose 2))) :
    (inp E).length = 2 * n.choose 2 := by
  simp [inp, graphList_length]; omega

private lemma inp_getD_pos {n : ℕ} (E : Finset (Fin (n.choose 2))) (e : Fin (n.choose 2)) :
    (inp E).getD e.1 false = decide (e ∈ E) := by
  unfold inp
  rw [List.getD, List.getElem?_append_left (by rw [graphList_length]; exact e.2)]
  simpa [List.getD] using graphList_getD E e

private lemma inp_getD_neg {n : ℕ} (E : Finset (Fin (n.choose 2))) (e : Fin (n.choose 2)) :
    (inp E).getD (n.choose 2 + e.1) false = !decide (e ∈ E) := by
  unfold inp
  have hge : (graphList E).length ≤ n.choose 2 + e.1 := by rw [graphList_length]; omega
  rw [List.getD, List.getElem?_append_right hge]
  have hsub : n.choose 2 + e.1 - (graphList E).length = e.1 := by rw [graphList_length]; omega
  rw [hsub, List.getElem?_map, List.getElem?_eq_getElem (by rw [graphList_length]; exact e.2)]
  simp [graphList]

private lemma hasTri_iff_list {n : ℕ} (E : Finset (Fin (n.choose 2))) :
    hasTri E ↔
    ∃ S : Finset (Fin n), S.card = 3 ∧ ∀ i ∈ S, ∀ j ∈ S, i.1 < j.1 →
      (graphList E).getD (j.1 * (j.1 - 1) / 2 + i.1) false = true := by
  constructor
  · rintro ⟨S, hSc, hS⟩
    refine ⟨S, hSc, fun i hi j hj hij => ?_⟩
    rcases hS i hi j hj hij with ⟨h, hm⟩
    have := graphList_getD E (eFin i j h)
    simp only [eFin, edgeIdx] at this
    rw [this]
    exact decide_eq_true hm
  · rintro ⟨S, hSc, hS⟩
    refine ⟨S, hSc, fun i hi j hj hij => ?_⟩
    refine ⟨hij, ?_⟩
    have h1 := hS i hi j hj hij
    have h2 := graphList_getD E (eFin i j hij)
    simp only [eFin, edgeIdx] at h2
    rw [h2] at h1
    exact decide_eq_true_eq.mp h1

private def evalGates (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun wl g => wl ++ [g.op.eval (g.inputs.map fun i => wl.getD i false)]) w

private def depthGates (gs : List Gate) (d : List ℕ) : List ℕ :=
  gs.foldl (fun dl g => dl ++ [(g.inputs.map fun i => dl.getD i 0).foldr max 0 + 1]) d

private lemma evalGates_length (gs : List Gate) (w : List Bool) :
    (evalGates gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [evalGates]
  | cons g gs ih => simp only [evalGates, List.foldl_cons] at ih ⊢; rw [ih]; simp; omega

private lemma depthGates_length (gs : List Gate) (d : List ℕ) :
    (depthGates gs d).length = d.length + gs.length := by
  induction gs generalizing d with
  | nil => simp [depthGates]
  | cons g gs ih => simp only [depthGates, List.foldl_cons] at ih ⊢; rw [ih]; simp; omega

private lemma evalGates_append (gs1 gs2 : List Gate) (w : List Bool) :
    evalGates (gs1 ++ gs2) w = evalGates gs2 (evalGates gs1 w) :=
  List.foldl_append

private lemma depthGates_append (gs1 gs2 : List Gate) (d : List ℕ) :
    depthGates (gs1 ++ gs2) d = depthGates gs2 (depthGates gs1 d) :=
  List.foldl_append

private lemma evalGates_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (evalGates gs w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalGates, List.foldl_cons] at ih ⊢
    rw [ih _ (by simp; omega)]
    simp [List.getD, List.getElem?_append_left h]

private lemma depthGates_getD_lt (gs : List Gate) (d : List ℕ) (i : ℕ) (h : i < d.length) :
    (depthGates gs d).getD i 0 = d.getD i 0 := by
  induction gs generalizing d with
  | nil => rfl
  | cons g gs ih =>
    simp only [depthGates, List.foldl_cons] at ih ⊢
    rw [ih _ (by simp; omega)]
    simp [List.getD, List.getElem?_append_left h]

private lemma list_split_at {α : Type*} (l : List α) (j : ℕ) (hj : j < l.length) :
    l = l.take j ++ [l[j]] ++ l.drop (j + 1) := by
  conv_lhs => rw [← List.take_append_drop j l, List.drop_eq_getElem_cons hj]
  simp [List.append_assoc]

private lemma wires_getD_lt (C : Circuit) (x : List Bool) (i : ℕ) (h : i < x.length) :
    (C.wires x).getD i false = x.getD i false :=
  evalGates_getD_lt C.gates x i h

private lemma evalGates_singleton (g : Gate) (w : List Bool) :
    evalGates [g] w = w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)] := rfl

private lemma depthGates_singleton (g : Gate) (d : List ℕ) :
    depthGates [g] d = d ++ [(g.inputs.map fun i => d.getD i 0).foldr max 0 + 1] := rfl

private lemma evalGates_gate_val (C : Circuit) (x : List Bool) (j : ℕ) (hj : j < C.gates.length) :
    (C.wires x).getD (x.length + j) false =
      C.gates[j].op.eval (C.gates[j].inputs.map fun i =>
        if i < x.length + j then (C.wires x).getD i false else false) := by
  have hsplit : C.gates = C.gates.take j ++ [C.gates[j]] ++ C.gates.drop (j + 1) :=
    list_split_at C.gates j hj
  show (evalGates C.gates x).getD (x.length + j) false = _
  have hpre_len : (evalGates (C.gates.take j) x).length = x.length + j := by
    rw [evalGates_length, List.length_take, Nat.min_eq_left (by omega)]
  have hpre_eq : ∀ i, i < x.length + j →
      (evalGates (C.gates.take j) x).getD i false = (evalGates C.gates x).getD i false := by
    intro i hi
    conv_rhs => rw [hsplit, List.append_assoc, evalGates_append]
    symm
    exact evalGates_getD_lt _ _ i (by omega)
  have hval : (evalGates C.gates x).getD (x.length + j) false =
      C.gates[j].op.eval (C.gates[j].inputs.map fun i => (evalGates (C.gates.take j) x).getD i false) := by
    conv_lhs => rw [hsplit, evalGates_append]
    rw [evalGates_getD_lt (C.gates.drop (j + 1)) _ _ (by rw [evalGates_append, evalGates_length, hpre_len]; simp)]
    rw [evalGates_append, evalGates_singleton]
    rw [List.getD, List.getElem?_append_right (by rw [hpre_len])]
    simp [hpre_len]
  rw [hval]
  congr 1
  apply List.map_congr_left
  intro i _
  by_cases hi : i < x.length + j
  · simp only [hi, ↓reduceIte]; exact hpre_eq i hi
  · simp only [hi, ↓reduceIte]
    simp [List.getD, List.getElem?_eq_none (by omega : (evalGates (C.gates.take j) x).length ≤ i)]

private lemma depthGates_gate_val (C : Circuit) (N : ℕ) (j : ℕ) (hj : j < C.gates.length) :
    (C.depths N).getD (N + j) 0 =
      (C.gates[j].inputs.map fun i =>
        if i < N + j then (C.depths N).getD i 0 else 0).foldr max 0 + 1 := by
  have hsplit : C.gates = C.gates.take j ++ [C.gates[j]] ++ C.gates.drop (j + 1) :=
    list_split_at C.gates j hj
  show (depthGates C.gates (List.replicate N 0)).getD (N + j) 0 = _
  have hpre_len : (depthGates (C.gates.take j) (List.replicate N 0)).length = N + j := by
    rw [depthGates_length, List.length_replicate, List.length_take, Nat.min_eq_left (by omega)]
  have hpre_eq : ∀ i, i < N + j →
      (depthGates (C.gates.take j) (List.replicate N 0)).getD i 0 =
        (depthGates C.gates (List.replicate N 0)).getD i 0 := by
    intro i hi
    conv_rhs => rw [hsplit, List.append_assoc, depthGates_append]
    symm
    exact depthGates_getD_lt _ _ i (by omega)
  have hval : (depthGates C.gates (List.replicate N 0)).getD (N + j) 0 =
      (C.gates[j].inputs.map fun i => (depthGates (C.gates.take j) (List.replicate N 0)).getD i 0).foldr max 0 + 1 := by
    conv_lhs => rw [hsplit, depthGates_append]
    rw [depthGates_getD_lt (C.gates.drop (j + 1)) _ _ (by rw [depthGates_append, depthGates_length, hpre_len]; simp)]
    rw [depthGates_append, depthGates_singleton]
    rw [List.getD, List.getElem?_append_right (by rw [hpre_len])]
    simp [hpre_len]
  rw [hval]
  congr 2
  apply List.map_congr_left
  intro i _
  by_cases hi : i < N + j
  · simp only [hi, ↓reduceIte]; exact hpre_eq i hi
  · simp only [hi, ↓reduceIte]
    simp [List.getD, List.getElem?_eq_none (by omega : (depthGates (C.gates.take j) (List.replicate N 0)).length ≤ i)]

private lemma le_foldr_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | ht
    · exact le_max_left _ _
    · exact le_trans (ih ht) (le_max_right _ _)

private lemma depth_input_lt (C : Circuit) (N j i : ℕ) (hj : j < C.gates.length)
    (hi_mem : i ∈ C.gates[j].inputs) (hi_lt : i < N + j) :
    (C.depths N).getD i 0 + 1 ≤ (C.depths N).getD (N + j) 0 := by
  rw [depthGates_gate_val C N j hj]
  have hmem : (C.depths N).getD i 0 ∈
      C.gates[j].inputs.map (fun u => if u < N + j then (C.depths N).getD u 0 else 0) := by
    rw [List.mem_map]
    exact ⟨i, hi_mem, by simp [hi_lt]⟩
  exact Nat.add_le_add_right (le_foldr_max hmem) 1

private lemma depth_gate_pos (C : Circuit) (N j : ℕ) (hj : j < C.gates.length) :
    1 ≤ (C.depths N).getD (N + j) 0 := by
  rw [depthGates_gate_val C N j hj]; omega

private lemma depth_zero_is_input (C : Circuit) (N i : ℕ) (hlt : i < N + C.gates.length)
    (hd : (C.depths N).getD i 0 = 0) : i < N := by
  by_contra hge
  push_neg at hge
  have hj : i - N < C.gates.length := by omega
  have hpos := depth_gate_pos C N (i - N) hj
  have heq : N + (i - N) = i := by omega
  rw [heq, hd] at hpos
  omega

private def allTris (n : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard 3

private lemma allTris_card (n : ℕ) : (allTris n).card = n.choose 3 := by
  simp [allTris]

private def triToEdges {n : ℕ} (S : Finset (Fin n)) : Finset (Fin (n.choose 2)) :=
  Finset.univ.filter (fun e : Fin (n.choose 2) =>
    ∃ i ∈ S, ∃ j ∈ S, ∃ h : i.1 < j.1, eFin i j h = e)

private lemma hasTri_triToEdges {n : ℕ} {S : Finset (Fin n)} (hS : S.card = 3) :
    hasTri (triToEdges S) := by
  refine ⟨S, hS, fun i hi j hj hij => ⟨hij, ?_⟩⟩
  simp only [triToEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨i, hi, j, hj, hij, rfl⟩

private lemma edge_in_triToEdges_iff {n : ℕ} {S : Finset (Fin n)} {i j : Fin n} (hij : i.1 < j.1) :
    eFin i j hij ∈ triToEdges S ↔ (i ∈ S ∧ j ∈ S) := by
  simp only [triToEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, b, hb, hab, heq⟩
    have h1 := edgeIdx_inj hab hij (congrArg Fin.val heq)
    have hai : a = i := Fin.ext h1.1
    have hbj : b = j := Fin.ext h1.2
    subst hai; subst hbj
    exact ⟨ha, hb⟩
  · rintro ⟨hi, hj⟩
    exact ⟨i, hi, j, hj, hij, rfl⟩

private lemma exists_tri_univ {n : ℕ} (hn : 3 ≤ n) :
    hasTri (Finset.univ : Finset (Fin (n.choose 2))) := by
  let S : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
  refine ⟨S, ?_, fun i _ j _ hij => ⟨hij, Finset.mem_univ _⟩⟩
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by intro h; simp at h
  have h02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by intro h; simp at h
  have h12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by intro h; simp at h
  simp [S, h01, h02, h12]

private lemma exists_tri_avoiding_edge {n : ℕ} (hn : 5 ≤ n) (e : Fin (n.choose 2)) :
    ∃ E : Finset (Fin (n.choose 2)), hasTri E ∧ e ∉ E := by
  rcases exists_edge_endpoints e with ⟨u, v, huv, rfl⟩
  let R : Finset (Fin n) := (Finset.univ.erase u).erase v
  have hRcard : 3 ≤ R.card := by
    have huv' : u ≠ v := fun h => by subst h; omega
    have hv_in : v ∈ (Finset.univ : Finset (Fin n)).erase u :=
      Finset.mem_erase.mpr ⟨huv'.symm, Finset.mem_univ v⟩
    rw [Finset.card_erase_of_mem hv_in, Finset.card_erase_of_mem (Finset.mem_univ u)]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  rcases Finset.exists_subset_card_eq hRcard with ⟨S, hSR, hSc⟩
  refine ⟨triToEdges S, hasTri_triToEdges hSc, ?_⟩
  intro hmem
  have huS : u ∈ S := ((edge_in_triToEdges_iff huv).mp hmem).1
  have huR : u ∈ R := hSR huS
  have : u ∈ (Finset.univ : Finset (Fin n)).erase u := (Finset.mem_erase.mp huR).2
  exact (Finset.mem_erase.mp this).1 rfl

private structure Term (n : ℕ) where
  pos : Finset (Fin (n.choose 2))
  neg : Finset (Fin (n.choose 2))
  deriving DecidableEq

private def Term.eval {n : ℕ} (T : Term n) (E : Finset (Fin (n.choose 2))) : Prop :=
  (∀ e ∈ T.pos, e ∈ E) ∧ (∀ e ∈ T.neg, e ∉ E)

private def gateTerm {n : ℕ} (g : Gate) : Term n :=
  { pos := Finset.univ.filter (fun e : Fin (n.choose 2) => e.1 ∈ g.inputs)
    neg := Finset.univ.filter (fun e : Fin (n.choose 2) => n.choose 2 + e.1 ∈ g.inputs) }

open Classical in
private noncomputable def and1Gates {n : ℕ} (C : Circuit) : Finset (Fin C.gates.length) :=
  Finset.univ.filter (fun k : Fin C.gates.length =>
    C.gates[k.1].op = GateOp.and ∧ (C.depths (2 * n.choose 2)).getD (2 * n.choose 2 + k.1) 0 = 1)

open Classical in
private noncomputable def allAnd1Terms {n : ℕ} (C : Circuit) : Finset (Term n) :=
  (and1Gates (n := n) C).image (fun k => gateTerm (n := n) C.gates[k.1])

private lemma depth1_and_dead_of_ge {n : ℕ} (C : Circuit) (k : ℕ) (hk : k < C.gates.length)
    (hop : C.gates[k].op = GateOp.and)
    (hge : ∃ u ∈ C.gates[k].inputs, 2 * n.choose 2 + k ≤ u)
    (E : Finset (Fin (n.choose 2))) :
    (C.wires (inp E)).getD (2 * n.choose 2 + k) false = false := by
  rcases hge with ⟨u, hu_mem, huge⟩
  rw [← inp_length E, evalGates_gate_val C (inp E) k hk, hop]
  simp only [GateOp.eval, inp_length]
  apply Bool.eq_false_iff.mpr
  intro ht
  rw [List.all_eq_true] at ht
  have h1 := ht _ (List.mem_map.mpr ⟨u, hu_mem, rfl⟩)
  simp [show ¬ u < 2 * n.choose 2 + k by omega] at h1

private lemma depth1_and_eval_of_lt {n : ℕ} (C : Circuit) (k : ℕ) (hk : k < C.gates.length)
    (hop : C.gates[k].op = GateOp.and)
    (hd : (C.depths (2 * n.choose 2)).getD (2 * n.choose 2 + k) 0 = 1)
    (hlt : ∀ u ∈ C.gates[k].inputs, u < 2 * n.choose 2 + k)
    (E : Finset (Fin (n.choose 2))) :
    ((C.wires (inp E)).getD (2 * n.choose 2 + k) false = true) ↔
      (gateTerm (n := n) C.gates[k]).eval E := by
  rw [← inp_length E, evalGates_gate_val C (inp E) k hk, hop]
  simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq, inp_length, Term.eval, gateTerm]
  constructor
  · intro hall
    constructor
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      have h1 := hall _ ⟨e.1, he, rfl⟩
      have he_lt : e.1 < 2 * n.choose 2 + k := by omega
      simp only [he_lt, ↓reduceIte] at h1
      rw [wires_getD_lt _ _ _ (by rw [inp_length]; omega), inp_getD_pos E e] at h1
      exact decide_eq_true_eq.mp h1
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      have h1 := hall _ ⟨n.choose 2 + e.1, he, rfl⟩
      have he_lt : n.choose 2 + e.1 < 2 * n.choose 2 + k := by omega
      simp only [he_lt, ↓reduceIte] at h1
      rw [wires_getD_lt _ _ _ (by rw [inp_length]; omega), inp_getD_neg E e] at h1
      simpa using h1
  · rintro ⟨hP, hN⟩ b ⟨u, hu_mem, rfl⟩
    have hult := hlt u hu_mem
    have hdu := depth_input_lt C (2 * n.choose 2) k u hk hu_mem hult
    have hdu0 : (C.depths (2 * n.choose 2)).getD u 0 = 0 := by omega
    have hu_inp : u < 2 * n.choose 2 := depth_zero_is_input C (2 * n.choose 2) u (by omega) hdu0
    simp only [hult, ↓reduceIte]
    rw [wires_getD_lt _ _ _ (by rw [inp_length]; exact hu_inp)]
    by_cases huM : u < n.choose 2
    · rw [inp_getD_pos E ⟨u, huM⟩]
      exact decide_eq_true (hP ⟨u, huM⟩ (by simp [hu_mem]))
    · have hu2 : u - n.choose 2 < n.choose 2 := by omega
      have heq : u = n.choose 2 + (u - n.choose 2) := by omega
      rw [heq, inp_getD_neg E ⟨u - n.choose 2, hu2⟩]
      have hne := hN ⟨u - n.choose 2, hu2⟩ (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rwa [← heq])
      simp [hne]

private lemma depth1_or_eval {n : ℕ} (C : Circuit) (k : ℕ) (hk : k < C.gates.length)
    (hop : C.gates[k].op = GateOp.or)
    (hd : (C.depths (2 * n.choose 2)).getD (2 * n.choose 2 + k) 0 = 1)
    (E : Finset (Fin (n.choose 2))) :
    ((C.wires (inp E)).getD (2 * n.choose 2 + k) false = true) ↔
      ((∃ e : Fin (n.choose 2), e.1 ∈ C.gates[k].inputs ∧ e ∈ E) ∨
       (∃ e : Fin (n.choose 2), n.choose 2 + e.1 ∈ C.gates[k].inputs ∧ e ∉ E)) := by
  rw [← inp_length E, evalGates_gate_val C (inp E) k hk, hop]
  simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq, inp_length]
  constructor
  · rintro ⟨_, ⟨u, hu_mem, rfl⟩, htrue⟩
    split at htrue
    · rename_i hult
      have hdu := depth_input_lt C (2 * n.choose 2) k u hk hu_mem hult
      have hdu0 : (C.depths (2 * n.choose 2)).getD u 0 = 0 := by omega
      have hu_inp : u < 2 * n.choose 2 := depth_zero_is_input C (2 * n.choose 2) u (by omega) hdu0
      rw [wires_getD_lt _ _ _ (by rw [inp_length]; exact hu_inp)] at htrue
      by_cases huM : u < n.choose 2
      · left
        refine ⟨⟨u, huM⟩, hu_mem, ?_⟩
        rw [inp_getD_pos E ⟨u, huM⟩] at htrue
        exact decide_eq_true_eq.mp htrue
      · right
        have hu2 : u - n.choose 2 < n.choose 2 := by omega
        have heq : u = n.choose 2 + (u - n.choose 2) := by omega
        refine ⟨⟨u - n.choose 2, hu2⟩, by rwa [← heq], ?_⟩
        rw [heq, inp_getD_neg E ⟨u - n.choose 2, hu2⟩] at htrue
        simpa using htrue
    · exact (Bool.false_ne_true htrue).elim
  · rintro (⟨e, he_mem, heE⟩ | ⟨e, he_mem, heE⟩)
    · refine ⟨true, ⟨e.1, he_mem, ?_⟩, rfl⟩
      have hlt : e.1 < 2 * n.choose 2 + k := by omega
      simp only [hlt, ↓reduceIte]
      rw [wires_getD_lt _ _ _ (by rw [inp_length]; omega), inp_getD_pos E e]
      exact decide_eq_true heE
    · refine ⟨true, ⟨n.choose 2 + e.1, he_mem, ?_⟩, rfl⟩
      have hlt : n.choose 2 + e.1 < 2 * n.choose 2 + k := by omega
      simp only [hlt, ↓reduceIte]
      rw [wires_getD_lt _ _ _ (by rw [inp_length]; omega), inp_getD_neg E e]
      simp [heE]

private structure DNF (n : ℕ) where
  pos : Finset (Fin (n.choose 2))
  neg : Finset (Fin (n.choose 2))
  terms : Finset (Term n)

private def DNF.eval {n : ℕ} (F : DNF n) (E : Finset (Fin (n.choose 2))) : Prop :=
  (∃ e ∈ F.pos, e ∈ E) ∨ (∃ e ∈ F.neg, e ∉ E) ∨ (∃ T ∈ F.terms, T.eval E)

private lemma depth2_or_extract {n : ℕ} (C : Circuit)
    (hAO : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or)
    (j : ℕ) (hj : j < C.gates.length)
    (hop : C.gates[j].op = GateOp.or)
    (hd : (C.depths (2 * n.choose 2)).getD (2 * n.choose 2 + j) 0 ≤ 2) :
    ∃ F : DNF n, F.terms ⊆ allAnd1Terms C ∧
      ∀ E : Finset (Fin (n.choose 2)),
        ((C.wires (inp E)).getD (2 * n.choose 2 + j) false = true) ↔ F.eval E := by
  classical
  let P_dir : Finset (Fin (n.choose 2)) := Finset.univ.filter (fun e => e.1 ∈ C.gates[j].inputs)
  let N_dir : Finset (Fin (n.choose 2)) := Finset.univ.filter (fun e => n.choose 2 + e.1 ∈ C.gates[j].inputs)
  let or1Idx : Finset (Fin C.gates.length) := Finset.univ.filter (fun k : Fin C.gates.length =>
    2 * n.choose 2 + k.1 ∈ C.gates[j].inputs ∧ k.1 < j ∧ C.gates[k.1].op = GateOp.or)
  let liveAnd1Idx : Finset (Fin C.gates.length) := Finset.univ.filter (fun k : Fin C.gates.length =>
    2 * n.choose 2 + k.1 ∈ C.gates[j].inputs ∧ k.1 < j ∧ C.gates[k.1].op = GateOp.and ∧
    ∀ u ∈ C.gates[k.1].inputs, u < 2 * n.choose 2 + k.1)
  let P : Finset (Fin (n.choose 2)) := P_dir ∪ or1Idx.biUnion (fun k =>
    Finset.univ.filter (fun e : Fin (n.choose 2) => e.1 ∈ C.gates[k.1].inputs))
  let N : Finset (Fin (n.choose 2)) := N_dir ∪ or1Idx.biUnion (fun k =>
    Finset.univ.filter (fun e : Fin (n.choose 2) => n.choose 2 + e.1 ∈ C.gates[k.1].inputs))
  let Ts : Finset (Term n) := liveAnd1Idx.image (fun k => gateTerm (n := n) C.gates[k.1])
  have hk_d1 : ∀ k : Fin C.gates.length, 2 * n.choose 2 + k.1 ∈ C.gates[j].inputs → k.1 < j →
      (C.depths (2 * n.choose 2)).getD (2 * n.choose 2 + k.1) 0 = 1 := by
    intro k hk_mem hkj
    have h1 := depth_input_lt C (2 * n.choose 2) j (2 * n.choose 2 + k.1) hj hk_mem (by omega)
    have h2 := depth_gate_pos C (2 * n.choose 2) k.1 k.2
    omega
  have hTsub : Ts ⊆ allAnd1Terms C := by
    intro T hT
    rcases Finset.mem_image.mp hT with ⟨k, hk, rfl⟩
    simp only [liveAnd1Idx, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.2.2.1, hk_d1 k hk.1 hk.2.1⟩, rfl⟩
  refine ⟨⟨P, N, Ts⟩, hTsub, fun E => ?_⟩
  rw [← inp_length E, evalGates_gate_val C (inp E) j hj, hop]
  simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq, inp_length, DNF.eval]
  constructor
  · rintro ⟨_, ⟨u, hu_mem, rfl⟩, htrue⟩
    split at htrue
    · rename_i hult
      by_cases hu_inp : u < 2 * n.choose 2
      · rw [wires_getD_lt _ _ _ (by rw [inp_length]; exact hu_inp)] at htrue
        by_cases huM : u < n.choose 2
        · left
          refine ⟨⟨u, huM⟩, Finset.mem_union_left _ (by simp [P_dir, hu_mem]), ?_⟩
          rw [inp_getD_pos E ⟨u, huM⟩] at htrue
          exact decide_eq_true_eq.mp htrue
        · right; left
          have hu2 : u - n.choose 2 < n.choose 2 := by omega
          have heq : u = n.choose 2 + (u - n.choose 2) := by omega
          refine ⟨⟨u - n.choose 2, hu2⟩, Finset.mem_union_left _ (by simp only [N_dir, Finset.mem_filter, Finset.mem_univ, true_and]; rwa [← heq]), ?_⟩
          rw [heq, inp_getD_neg E ⟨u - n.choose 2, hu2⟩] at htrue
          simpa using htrue
      · have hk_lt : u - 2 * n.choose 2 < C.gates.length := by omega
        let k : Fin C.gates.length := ⟨u - 2 * n.choose 2, hk_lt⟩
        have hueq : u = 2 * n.choose 2 + k.1 := by dsimp [k]; omega
        have hkj : k.1 < j := by dsimp [k]; omega
        rw [hueq] at hu_mem htrue
        rcases hAO C.gates[k.1] (List.getElem_mem k.2) with hkop | hkop
        · by_cases hlive : ∀ v ∈ C.gates[k.1].inputs, v < 2 * n.choose 2 + k.1
          · right; right
            have hk_in : k ∈ liveAnd1Idx := by simpa [liveAnd1Idx] using And.intro hu_mem (And.intro hkj (And.intro hkop hlive))
            refine ⟨gateTerm (n := n) C.gates[k.1], Finset.mem_image.mpr ⟨k, hk_in, rfl⟩, ?_⟩
            exact (depth1_and_eval_of_lt (n := n) C k.1 k.2 hkop (hk_d1 k hu_mem hkj) hlive E).mp htrue
          · push_neg at hlive
            have hd0 := depth1_and_dead_of_ge (n := n) C k.1 k.2 hkop hlive E
            rw [hd0] at htrue; exact (Bool.false_ne_true htrue).elim
        · have hk_in : k ∈ or1Idx := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hu_mem, hkj, hkop⟩
          rcases (depth1_or_eval C k.1 k.2 hkop (hk_d1 k hu_mem hkj) E).mp htrue with
            ⟨e, he_in, heE⟩ | ⟨e, he_in, heE⟩
          · left
            exact ⟨e, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, hk_in, by simp [he_in]⟩), heE⟩
          · right; left
            exact ⟨e, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, hk_in, by simp [he_in]⟩), heE⟩
    · exact (Bool.false_ne_true htrue).elim
  · rintro (⟨e, heP, heE⟩ | ⟨e, heN, heE⟩ | ⟨T, hT, hTE⟩)
    · rcases Finset.mem_union.mp heP with he1 | he2
      · simp only [P_dir, Finset.mem_filter, Finset.mem_univ, true_and] at he1
        refine ⟨true, ⟨e.1, he1, ?_⟩, rfl⟩
        have hlt : e.1 < 2 * n.choose 2 + j := by omega
        simp only [hlt, ↓reduceIte]
        rw [wires_getD_lt _ _ _ (by rw [inp_length]; omega), inp_getD_pos E e]
        exact decide_eq_true heE
      · rcases Finset.mem_biUnion.mp he2 with ⟨k, hk, hek⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hek
        have hk_f := (Finset.mem_filter.mp hk).2
        refine ⟨true, ⟨2 * n.choose 2 + k.1, hk_f.1, ?_⟩, rfl⟩
        have hlt : 2 * n.choose 2 + k.1 < 2 * n.choose 2 + j := by omega
        simp only [hlt, ↓reduceIte]
        exact (depth1_or_eval C k.1 k.2 hk_f.2.2 (hk_d1 k hk_f.1 hk_f.2.1) E).mpr (Or.inl ⟨e, hek, heE⟩)
    · rcases Finset.mem_union.mp heN with he1 | he2
      · simp only [N_dir, Finset.mem_filter, Finset.mem_univ, true_and] at he1
        refine ⟨true, ⟨n.choose 2 + e.1, he1, ?_⟩, rfl⟩
        have hlt : n.choose 2 + e.1 < 2 * n.choose 2 + j := by omega
        simp only [hlt, ↓reduceIte]
        rw [wires_getD_lt _ _ _ (by rw [inp_length]; omega), inp_getD_neg E e]
        simp [heE]
      · rcases Finset.mem_biUnion.mp he2 with ⟨k, hk, hek⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hek
        have hk_f := (Finset.mem_filter.mp hk).2
        refine ⟨true, ⟨2 * n.choose 2 + k.1, hk_f.1, ?_⟩, rfl⟩
        have hlt : 2 * n.choose 2 + k.1 < 2 * n.choose 2 + j := by omega
        simp only [hlt, ↓reduceIte]
        exact (depth1_or_eval C k.1 k.2 hk_f.2.2 (hk_d1 k hk_f.1 hk_f.2.1) E).mpr (Or.inr ⟨e, hek, heE⟩)
    · rcases Finset.mem_image.mp hT with ⟨k, hk, rfl⟩
      have hk_f : 2 * n.choose 2 + k.1 ∈ C.gates[j].inputs ∧ k.1 < j ∧ C.gates[k.1].op = GateOp.and ∧
          ∀ u ∈ C.gates[k.1].inputs, u < 2 * n.choose 2 + k.1 := by simpa [liveAnd1Idx] using hk
      refine ⟨true, ⟨2 * n.choose 2 + k.1, hk_f.1, ?_⟩, rfl⟩
      have hlt : 2 * n.choose 2 + k.1 < 2 * n.choose 2 + j := by omega
      simp only [hlt, ↓reduceIte]
      exact (depth1_and_eval_of_lt (n := n) C k.1 k.2 hk_f.2.2.1 (hk_d1 k hk_f.1 hk_f.2.1) hk_f.2.2.2 E).mpr hTE

private lemma complete_depth2_has_or_gate {n : ℕ} (C : Circuit) (hn : 5 ≤ n)
    (hAO : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or)
    (w : ℕ) (hw : w < 2 * n.choose 2 + C.gates.length)
    (hcomp : ∀ E : Finset (Fin (n.choose 2)), hasTri E → (C.wires (inp E)).getD w false = true)
    (hdep : (C.depths (2 * n.choose 2)).getD w 0 ≤ 2)
    (E : Finset (Fin (n.choose 2)))
    (hfalse : (C.wires (inp E)).getD w false = false) :
    ∃ j : Fin C.gates.length,
      C.gates[j.1].op = GateOp.or ∧
      (C.depths (2 * n.choose 2)).getD (2 * n.choose 2 + j.1) 0 ≤ 2 ∧
      (∀ E' : Finset (Fin (n.choose 2)), hasTri E' → (C.wires (inp E')).getD (2 * n.choose 2 + j.1) false = true) ∧
      (C.wires (inp E)).getD (2 * n.choose 2 + j.1) false = false := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hwinp : w < 2 * n.choose 2
    · exfalso
      by_cases hwM : w < n.choose 2
      · rcases exists_tri_avoiding_edge hn ⟨w, hwM⟩ with ⟨E', hE'tri, hE'not⟩
        have h1 := hcomp E' hE'tri
        rw [wires_getD_lt _ _ w (by rw [inp_length]; exact hwinp), inp_getD_pos E' ⟨w, hwM⟩] at h1
        exact hE'not (decide_eq_true_eq.mp h1)
      · have hw2 : w - n.choose 2 < n.choose 2 := by omega
        have heq : w = n.choose 2 + (w - n.choose 2) := by omega
        have h1 := hcomp Finset.univ (exists_tri_univ (by omega))
        rw [wires_getD_lt _ _ w (by rw [inp_length]; exact hwinp), heq, inp_getD_neg _ ⟨w - n.choose 2, hw2⟩] at h1
        simp at h1
    · have hjlt : w - 2 * n.choose 2 < C.gates.length := by omega
      let j : Fin C.gates.length := ⟨w - 2 * n.choose 2, hjlt⟩
      have hweq : w = 2 * n.choose 2 + j.1 := by dsimp [j]; omega
      rw [hweq] at hcomp hdep hfalse
      rcases hAO C.gates[j.1] (List.getElem_mem j.2) with hop | hop
      ·
        have hall_lt : ∀ u ∈ C.gates[j.1].inputs, u < 2 * n.choose 2 + j.1 := by
          intro u hu
          by_contra hge
          push_neg at hge
          have h1 := hcomp Finset.univ (exists_tri_univ (by omega))
          rw [← inp_length _, evalGates_gate_val C (inp Finset.univ) j.1 j.2, hop] at h1
          simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq, inp_length] at h1
          have h2 := h1 _ ⟨u, hu, rfl⟩
          simp [show ¬ u < 2 * n.choose 2 + j.1 by omega] at h2
        rw [← inp_length E, evalGates_gate_val C (inp E) j.1 j.2, hop] at hfalse
        simp only [GateOp.eval, inp_length] at hfalse
        have hnotall : ¬ (C.gates[j.1].inputs.map (fun i => if i < 2 * n.choose 2 + j.1 then (C.wires (inp E)).getD i false else false)).all id = true := by
          rw [hfalse]; exact Bool.false_ne_true
        rw [List.all_eq_true] at hnotall
        push_neg at hnotall
        rcases hnotall with ⟨b, hb_mem, hb_ne⟩
        rcases List.mem_map.mp hb_mem with ⟨u, hu_mem, rfl⟩
        have hult := hall_lt u hu_mem
        simp only [hult, ↓reduceIte, id_eq] at hb_ne
        have hu_false : (C.wires (inp E)).getD u false = false := Bool.eq_false_iff.mpr hb_ne
        have hdu := depth_input_lt C (2 * n.choose 2) j.1 u j.2 hu_mem hult
        have hucomp : ∀ E' : Finset (Fin (n.choose 2)), hasTri E' → (C.wires (inp E')).getD u false = true := by
          intro E' hE'
          have h1 := hcomp E' hE'
          rw [← inp_length E', evalGates_gate_val C (inp E') j.1 j.2, hop] at h1
          simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq, inp_length] at h1
          have h2 := h1 _ ⟨u, hu_mem, rfl⟩
          simpa [hult] using h2
        exact ih u (by omega) (by omega) hucomp (by omega) hu_false
      · exact ⟨j, hop, hdep, hcomp, hfalse⟩

private lemma card_tris_touching_vertex {n : ℕ} (v : Fin n) :
    ((allTris n).filter (fun S => v ∈ S)).card ≤ (n - 1).choose 2 := by
  let tgt : Finset (Finset (Fin n)) := (Finset.univ.erase v).powersetCard 2
  have htgt_card : tgt.card = (n - 1).choose 2 := by
    simp [tgt, Finset.card_erase_of_mem (Finset.mem_univ v)]
  have hmaps : Set.MapsTo (fun S : Finset (Fin n) => S.erase v)
      (((allTris n).filter (fun S => v ∈ S)) : Set (Finset (Fin n))) (tgt : Set (Finset (Fin n))) := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSall, hvS⟩
    have hSc : S.card = 3 := (Finset.mem_powersetCard.mp hSall).2
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro x hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
    · rw [Finset.card_erase_of_mem hvS, hSc]
  have hinj : Set.InjOn (fun S : Finset (Fin n) => S.erase v)
      (((allTris n).filter (fun S => v ∈ S)) : Set (Finset (Fin n))) := by
    intro S1 hS1 S2 hS2 heq
    dsimp only at heq
    have hv1 : v ∈ S1 := (Finset.mem_filter.mp hS1).2
    have hv2 : v ∈ S2 := (Finset.mem_filter.mp hS2).2
    rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, heq]
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  rwa [htgt_card] at this

private lemma card_tris_touching_set {n : ℕ} (U : Finset (Fin n)) :
    ((allTris n).filter (fun S => ¬ Disjoint S U)).card ≤ U.card * (n - 1).choose 2 := by
  classical
  have hsub : (allTris n).filter (fun S => ¬ Disjoint S U) ⊆
      U.biUnion (fun v => (allTris n).filter (fun S => v ∈ S)) := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSall, hnd⟩
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨v, hvS, hvU⟩
    exact Finset.mem_biUnion.mpr ⟨v, hvU, Finset.mem_filter.mpr ⟨hSall, hvS⟩⟩
  calc ((allTris n).filter (fun S => ¬ Disjoint S U)).card
      ≤ (U.biUnion (fun v => (allTris n).filter (fun S => v ∈ S))).card := Finset.card_le_card hsub
    _ ≤ ∑ v ∈ U, ((allTris n).filter (fun S => v ∈ S)).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ U, (n - 1).choose 2 := Finset.sum_le_sum (fun v _ => card_tris_touching_vertex v)
    _ = U.card * (n - 1).choose 2 := by simp

private lemma exists_disjoint_tris {n k : ℕ} (hn : 3 ≤ n) (hk : 18 * k < n)
    (G : Finset (Finset (Fin n))) (hGsub : G ⊆ allTris n) (hGcard : n.choose 3 < 2 * G.card) :
    ∃ Δ : Fin k → Finset (Fin n),
      (∀ a, Δ a ∈ G) ∧ (∀ a b, a ≠ b → Disjoint (Δ a) (Δ b)) := by
  classical
  have hident : n * (n - 1).choose 2 = n.choose 3 * 3 := by
    have h1 : n.choose 3 * 3 = n.choose 2 * (n - 2) := Nat.choose_succ_right_eq n 2
    have h2 : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      rcases (Nat.even_mul_pred_self n).two_dvd with ⟨q, hq⟩
      rw [hq]; omega
    have h3 : 2 * (n - 1).choose 2 = (n - 1) * (n - 2) := by
      rw [Nat.choose_two_right]
      have : n - 1 - 1 = n - 2 := by omega
      rw [this]
      rcases (Nat.even_mul_pred_self (n - 1)).two_dvd with ⟨q, hq⟩
      rw [this] at hq
      rw [hq]; omega
    have h4 : 2 * (n * (n - 1).choose 2) = 2 * (n.choose 3 * 3) := by
      calc 2 * (n * (n - 1).choose 2) = n * (2 * (n - 1).choose 2) := by ring
        _ = n * ((n - 1) * (n - 2)) := by rw [h3]
        _ = (n * (n - 1)) * (n - 2) := by ring
        _ = (2 * n.choose 2) * (n - 2) := by rw [← h2]
        _ = 2 * (n.choose 2 * (n - 2)) := by ring
        _ = 2 * (n.choose 3 * 3) := by rw [← h1]
    omega
  have hstep : ∀ m ≤ k, ∃ Δ : Fin m → Finset (Fin n),
      (∀ a, Δ a ∈ G) ∧ (∀ a b, a ≠ b → Disjoint (Δ a) (Δ b)) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
    | succ j ih =>
      intro hjk
      rcases ih (by omega) with ⟨Δ, hΔG, hΔd⟩
      let U : Finset (Fin n) := (Finset.univ : Finset (Fin j)).biUnion Δ
      have hUcard : U.card ≤ 3 * j := by
        calc U.card ≤ ∑ a : Fin j, (Δ a).card := Finset.card_biUnion_le
          _ = ∑ _a : Fin j, 3 := Finset.sum_congr rfl (fun a _ => (Finset.mem_powersetCard.mp (hGsub (hΔG a))).2)
          _ = 3 * j := by simp [Nat.mul_comm]
      let bad : Finset (Finset (Fin n)) := G.filter (fun S => ¬ Disjoint S U)
      have hbad_le : bad.card ≤ 3 * j * (n - 1).choose 2 := by
        have h1 : bad ⊆ (allTris n).filter (fun S => ¬ Disjoint S U) :=
          fun S hS => Finset.mem_filter.mpr ⟨hGsub (Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2⟩
        calc bad.card ≤ ((allTris n).filter (fun S => ¬ Disjoint S U)).card := Finset.card_le_card h1
          _ ≤ U.card * (n - 1).choose 2 := card_tris_touching_set U
          _ ≤ 3 * j * (n - 1).choose 2 := Nat.mul_le_mul_right _ hUcard
      have hch2_pos : 0 < (n - 1).choose 2 := by
        have : 1 ≤ (n - 1).choose 2 := by
          rw [Nat.choose_two_right]
          have : 2 ≤ (n - 1) * (n - 1 - 1) := by
            have h1 : 2 ≤ n - 1 := by omega
            have h2 : 1 ≤ n - 1 - 1 := by omega
            exact Nat.mul_le_mul h1 h2
          omega
        omega
      have hbad_lt : bad.card < G.card := by
        have h1 : 18 * j < n := by omega
        have h2 : 18 * j * (n - 1).choose 2 < n * (n - 1).choose 2 :=
          Nat.mul_lt_mul_of_pos_right h1 hch2_pos
        rw [hident] at h2
        have h3 : 6 * bad.card ≤ 18 * j * (n - 1).choose 2 := by nlinarith
        omega
      have hrem : (G \ bad).Nonempty := by
        apply Finset.card_pos.mp
        have hsub_b : bad ⊆ G := Finset.filter_subset _ _
        have hadd := Finset.card_sdiff_add_card_eq_card hsub_b
        omega
      rcases hrem with ⟨Snew, hSnew⟩
      have hSnewG : Snew ∈ G := (Finset.mem_sdiff.mp hSnew).1
      have hSnewDisj : Disjoint Snew U := by
        by_contra hnd
        exact (Finset.mem_sdiff.mp hSnew).2 (Finset.mem_filter.mpr ⟨hSnewG, hnd⟩)
      refine ⟨Fin.snoc Δ Snew, ?_, ?_⟩
      · intro a
        refine Fin.lastCases ?_ ?_ a
        · simpa using hSnewG
        · intro i; simpa using hΔG i
      · intro a b
        refine Fin.lastCases ?_ ?_ a
        · refine Fin.lastCases ?_ ?_ b
          · intro h; exact (h rfl).elim
          · intro i _
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            exact Disjoint.mono_right (Finset.subset_biUnion_of_mem Δ (Finset.mem_univ i)) hSnewDisj
        · intro i
          refine Fin.lastCases ?_ ?_ b
          · intro _
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            exact (Disjoint.mono_right (Finset.subset_biUnion_of_mem Δ (Finset.mem_univ i)) hSnewDisj).symm
          · intro l hne
            simp only [Fin.snoc_castSucc]
            exact hΔd i l (fun h => hne (by rw [h]))
  exact hstep k (le_refl k)

private lemma tri_ordered_verts {n : ℕ} {S : Finset (Fin n)} (hS : S.card = 3) :
    ∃ (v0 v1 v2 : Fin n), v0.1 < v1.1 ∧ v1.1 < v2.1 ∧ S = {v0, v1, v2} := by
  rcases Finset.card_eq_three.mp hS with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hab' : a.1 ≠ b.1 := Fin.val_ne_of_ne hab
  have hac' : a.1 ≠ c.1 := Fin.val_ne_of_ne hac
  have hbc' : b.1 ≠ c.1 := Fin.val_ne_of_ne hbc
  rcases lt_or_gt_of_ne hab' with h1 | h1 <;>
  rcases lt_or_gt_of_ne hac' with h2 | h2 <;>
  rcases lt_or_gt_of_ne hbc' with h3 | h3
  · exact ⟨a, b, c, h1, h3, rfl⟩
  · exact ⟨a, c, b, h2, h3, by ext x; simp; tauto⟩
  · omega
  · exact ⟨c, a, b, h2, h1, by ext x; simp; tauto⟩
  · exact ⟨b, a, c, h1, h2, by ext x; simp; tauto⟩
  · omega
  · exact ⟨b, c, a, h3, h2, by ext x; simp; tauto⟩
  · exact ⟨c, b, a, h3, h1, by ext x; simp; tauto⟩

private structure TriParam (n : ℕ) where
  S : Finset (Fin n)
  e : Fin 3 → Fin (n.choose 2)
  card_eq : S.card = 3
  inj : Function.Injective e
  edges_eq : triToEdges S = {e 0, e 1, e 2}

private noncomputable def mkTriParam {n : ℕ} (S : Finset (Fin n)) (hS : S.card = 3) : TriParam n := by
  classical
  have h := tri_ordered_verts hS
  let v0 := h.choose
  let v1 := h.choose_spec.choose
  let v2 := h.choose_spec.choose_spec.choose
  have hspec := h.choose_spec.choose_spec.choose_spec
  have h01 : v0.1 < v1.1 := hspec.1
  have h12 : v1.1 < v2.1 := hspec.2.1
  have h02 : v0.1 < v2.1 := lt_trans h01 h12
  have hSeq : S = {v0, v1, v2} := hspec.2.2
  let ef : Fin 3 → Fin (n.choose 2) := fun u =>
    match u with
    | ⟨0, _⟩ => eFin v1 v2 h12
    | ⟨1, _⟩ => eFin v0 v2 h02
    | ⟨2, _⟩ => eFin v0 v1 h01
  have hinj : Function.Injective ef := by
    intro u1 u2 heq
    fin_cases u1 <;> fin_cases u2 <;> try rfl
    · have := edgeIdx_inj h12 h02 (congrArg Fin.val heq); omega
    · have := edgeIdx_inj h12 h01 (congrArg Fin.val heq); omega
    · have := edgeIdx_inj h02 h12 (congrArg Fin.val heq); omega
    · have := edgeIdx_inj h02 h01 (congrArg Fin.val heq); omega
    · have := edgeIdx_inj h01 h12 (congrArg Fin.val heq); omega
    · have := edgeIdx_inj h01 h02 (congrArg Fin.val heq); omega
  have hedges : triToEdges S = {ef 0, ef 1, ef 2} := by
    ext ed
    rcases exists_edge_endpoints ed with ⟨x, y, hxy, rfl⟩
    rw [edge_in_triToEdges_iff hxy, hSeq]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hy⟩
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> try omega
      · right; right; exact Fin.ext rfl
      · right; left; exact Fin.ext rfl
      · left; exact Fin.ext rfl
    · rintro (heq | heq | heq)
      · have h1 := edgeIdx_inj hxy h12 (congrArg Fin.val heq)
        exact ⟨Or.inr (Or.inl (Fin.ext h1.1)), Or.inr (Or.inr (Fin.ext h1.2))⟩
      · have h1 := edgeIdx_inj hxy h02 (congrArg Fin.val heq)
        exact ⟨Or.inl (Fin.ext h1.1), Or.inr (Or.inr (Fin.ext h1.2))⟩
      · have h1 := edgeIdx_inj hxy h01 (congrArg Fin.val heq)
        exact ⟨Or.inl (Fin.ext h1.1), Or.inr (Or.inl (Fin.ext h1.2))⟩
  exact ⟨S, ef, hS, hinj, hedges⟩

private def Hgraph {n k : ℕ} (P : Fin k → TriParam n) (c : Fin k → Fin 3) :
    Finset (Fin (n.choose 2)) :=
  (Finset.univ : Finset (Fin k)).biUnion (fun a =>
    ((Finset.univ : Finset (Fin 3)).filter (fun u => u ≠ c a)).image (P a).e)

private lemma disjoint_triParam_edges {n k : ℕ} (P : Fin k → TriParam n)
    (hdisj : ∀ a b, a ≠ b → Disjoint (P a).S (P b).S)
    {a b : Fin k} {u v : Fin 3} (heq : (P a).e u = (P b).e v) : a = b ∧ u = v := by
  by_cases hab : a = b
  · subst hab
    exact ⟨rfl, (P a).inj heq⟩
  · exfalso
    have hmem_a : (P a).e u ∈ triToEdges (P a).S := by
      rw [(P a).edges_eq]; fin_cases u <;> simp
    have hmem_b : (P a).e u ∈ triToEdges (P b).S := by
      rw [heq, (P b).edges_eq]; fin_cases v <;> simp
    rcases exists_edge_endpoints ((P a).e u) with ⟨x, y, hxy, hxe⟩
    rw [← hxe, edge_in_triToEdges_iff hxy] at hmem_a hmem_b
    exact Finset.disjoint_left.mp (hdisj a b hab) hmem_a.1 hmem_b.1

private lemma mem_Hgraph_iff {n k : ℕ} (P : Fin k → TriParam n) (c : Fin k → Fin 3)
    (ed : Fin (n.choose 2)) :
    ed ∈ Hgraph P c ↔ ∃ (a : Fin k) (u : Fin 3), u ≠ c a ∧ (P a).e u = ed := by
  simp only [Hgraph, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter]

private lemma triEdge_mem_Hgraph_iff {n k : ℕ} (P : Fin k → TriParam n)
    (hdisj : ∀ a b, a ≠ b → Disjoint (P a).S (P b).S)
    (c : Fin k → Fin 3) (a : Fin k) (u : Fin 3) :
    (P a).e u ∈ Hgraph P c ↔ u ≠ c a := by
  rw [mem_Hgraph_iff]
  constructor
  · rintro ⟨b, v, hv, heq⟩
    rcases disjoint_triParam_edges P hdisj heq with ⟨rfl, rfl⟩
    exact hv
  · intro hu
    exact ⟨a, u, hu, rfl⟩

private lemma not_hasTri_Hgraph {n k : ℕ} (P : Fin k → TriParam n)
    (hdisj : ∀ a b, a ≠ b → Disjoint (P a).S (P b).S)
    (c : Fin k → Fin 3) : ¬ hasTri (Hgraph P c) := by
  rintro ⟨S, hSc, hS⟩
  rcases tri_ordered_verts hSc with ⟨v0, v1, v2, h01, h12, rfl⟩
  have h02 : v0.1 < v2.1 := lt_trans h01 h12
  have he01 : eFin v0 v1 h01 ∈ Hgraph P c := (hS v0 (by simp) v1 (by simp) h01).2
  have he02 : eFin v0 v2 h02 ∈ Hgraph P c := (hS v0 (by simp) v2 (by simp) h02).2
  rcases (mem_Hgraph_iff P c _).mp he01 with ⟨a, u1, _, h1eq⟩
  rcases (mem_Hgraph_iff P c _).mp he02 with ⟨b, u2, _, h2eq⟩
  have hm1 : eFin v0 v1 h01 ∈ triToEdges (P a).S := by
    rw [← h1eq, (P a).edges_eq]; fin_cases u1 <;> simp
  have hm2 : eFin v0 v2 h02 ∈ triToEdges (P b).S := by
    rw [← h2eq, (P b).edges_eq]; fin_cases u2 <;> simp
  have hv0a : v0 ∈ (P a).S := ((edge_in_triToEdges_iff h01).mp hm1).1
  have hv1a : v1 ∈ (P a).S := ((edge_in_triToEdges_iff h01).mp hm1).2
  have hv0b : v0 ∈ (P b).S := ((edge_in_triToEdges_iff h02).mp hm2).1
  have hv2b : v2 ∈ (P b).S := ((edge_in_triToEdges_iff h02).mp hm2).2
  have hab : a = b := by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj a b hne) hv0a hv0b
  subst hab
  have hsub : ({v0, v1, v2} : Finset (Fin n)) ⊆ (P a).S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hv0a
    · exact hv1a
    · exact hv2b
  have hSeq : ({v0, v1, v2} : Finset (Fin n)) = (P a).S :=
    Finset.eq_of_subset_of_card_le hsub (by rw [(P a).card_eq, hSc])
  have hmiss : (P a).e (c a) ∈ triToEdges ({v0, v1, v2} : Finset (Fin n)) := by
    rw [hSeq, (P a).edges_eq]; generalize c a = u; fin_cases u <;> simp
  rcases exists_edge_endpoints ((P a).e (c a)) with ⟨x, y, hxy, hxe⟩
  rw [← hxe, edge_in_triToEdges_iff hxy] at hmiss
  have hin : (P a).e (c a) ∈ Hgraph P c := by
    rw [← hxe]; exact (hS x hmiss.1 y hmiss.2 hxy).2
  exact (triEdge_mem_Hgraph_iff P hdisj c a (c a)).mp hin rfl

private lemma Hgraph_update_eq_erase {n k : ℕ} (P : Fin k → TriParam n)
    (hdisj : ∀ a b, a ≠ b → Disjoint (P a).S (P b).S)
    (c : Fin k → Fin 3) (a : Fin k) (v : Fin 3) :
    Hgraph P (Function.update c a v) = (Hgraph P c ∪ triToEdges (P a).S).erase ((P a).e v) := by
  ext ed
  simp only [Finset.mem_erase, Finset.mem_union, mem_Hgraph_iff]
  constructor
  · rintro ⟨b, u, hub, rfl⟩
    constructor
    · intro heq
      rcases disjoint_triParam_edges P hdisj heq with ⟨rfl, rfl⟩
      simp at hub
    · by_cases hba : b = a
      · subst hba
        right; rw [(P b).edges_eq]; fin_cases u <;> simp
      · left
        refine ⟨b, u, ?_, rfl⟩
        simpa [Function.update, hba] using hub
  · rintro ⟨hne, (⟨b, u, hub, rfl⟩ | htri)⟩
    · by_cases hba : b = a
      · subst hba
        refine ⟨b, u, ?_, rfl⟩
        simp only [Function.update_self]
        intro huv; subst huv; exact hne rfl
      · refine ⟨b, u, ?_, rfl⟩
        simpa [Function.update, hba] using hub
    · rw [(P a).edges_eq] at htri
      simp only [Finset.mem_insert, Finset.mem_singleton] at htri
      rcases htri with rfl | rfl | rfl
      · exact ⟨a, 0, by simp only [Function.update_self]; intro h; exact hne (by rw [h]), rfl⟩
      · exact ⟨a, 1, by simp only [Function.update_self]; intro h; exact hne (by rw [h]), rfl⟩
      · exact ⟨a, 2, by simp only [Function.update_self]; intro h; exact hne (by rw [h]), rfl⟩

private lemma unique_tri_in_Hgraph_union {n k : ℕ} (P : Fin k → TriParam n)
    (hdisj : ∀ a b, a ≠ b → Disjoint (P a).S (P b).S)
    (c : Fin k → Fin 3) (a : Fin k) (S : Finset (Fin n)) (hS : S ∈ allTris n)
    (hsub : triToEdges S ⊆ Hgraph P c ∪ triToEdges (P a).S) : S = (P a).S := by
  have hSc : S.card = 3 := (Finset.mem_powersetCard.mp hS).2
  rcases tri_ordered_verts hSc with ⟨v0, v1, v2, h01, h12, hSeq⟩
  have h02 : v0.1 < v2.1 := lt_trans h01 h12
  have hedge_in : ∀ (x y : Fin n) (hxy : x.1 < y.1), eFin x y hxy ∈ Hgraph P c ∪ triToEdges (P a).S →
      ∃ b : Fin k, x ∈ (P b).S ∧ y ∈ (P b).S := by
    intro x y hxy hmem
    rcases Finset.mem_union.mp hmem with hm1 | hm2
    · rcases (mem_Hgraph_iff P c _).mp hm1 with ⟨b, u, _, hbe⟩
      have hmt : eFin x y hxy ∈ triToEdges (P b).S := by
        rw [← hbe, (P b).edges_eq]; fin_cases u <;> simp
      exact ⟨b, (edge_in_triToEdges_iff hxy).mp hmt⟩
    · exact ⟨a, (edge_in_triToEdges_iff hxy).mp hm2⟩
  have he01 : eFin v0 v1 h01 ∈ Hgraph P c ∪ triToEdges (P a).S :=
    hsub ((edge_in_triToEdges_iff h01).mpr ⟨by rw [hSeq]; simp, by rw [hSeq]; simp⟩)
  have he02 : eFin v0 v2 h02 ∈ Hgraph P c ∪ triToEdges (P a).S :=
    hsub ((edge_in_triToEdges_iff h02).mpr ⟨by rw [hSeq]; simp, by rw [hSeq]; simp⟩)
  rcases hedge_in v0 v1 h01 he01 with ⟨b1, hv0b1, hv1b1⟩
  rcases hedge_in v0 v2 h02 he02 with ⟨b2, hv0b2, hv2b2⟩
  have hb12 : b1 = b2 := by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj b1 b2 hne) hv0b1 hv0b2
  subst hb12
  have hSsubP : S ⊆ (P b1).S := by
    rw [hSeq]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hS_eq_Pb1 : S = (P b1).S := Finset.eq_of_subset_of_card_le hSsubP (by rw [(P b1).card_eq, hSc])
  by_cases hba : b1 = a
  · rw [hS_eq_Pb1, hba]
  · exfalso
    have hmiss : (P b1).e (c b1) ∈ triToEdges S := by
      rw [hS_eq_Pb1, (P b1).edges_eq]; generalize c b1 = u; fin_cases u <;> simp
    rcases Finset.mem_union.mp (hsub hmiss) with hm1 | hm2
    · exact (triEdge_mem_Hgraph_iff P hdisj c b1 (c b1)).mp hm1 rfl
    · rw [(P a).edges_eq] at hm2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm2
      rcases hm2 with heq | heq | heq
      · exact hba (disjoint_triParam_edges P hdisj heq).1
      · exact hba (disjoint_triParam_edges P hdisj heq).1
      · exact hba (disjoint_triParam_edges P hdisj heq).1

private abbrev Box (k : ℕ) := Fin k → Finset (Fin 3)

private def boxSupp {k : ℕ} (B : Box k) : Finset (Fin k) :=
  Finset.univ.filter (fun a => B a ≠ Finset.univ)

private def memBox {k : ℕ} (B : Box k) (c : Fin k → Fin 3) : Prop :=
  ∀ a : Fin k, c a ∈ B a

private def survives {k : ℕ} (B : Box k) (J : Finset (Fin k)) (α : Fin k → Fin 3) : Prop :=
  ∀ a : Fin k, a ∉ J → α a ∈ B a

private def Restr (k L : ℕ) : Finset (Finset (Fin k) × (Fin k → Fin 3)) :=
  ((Finset.univ : Finset (Fin k)).powersetCard L ×ˢ Finset.univ).filter
    (fun p => ∀ a ∈ p.1, p.2 a = 0)

private lemma card_assign_zero_on {k : ℕ} (J : Finset (Fin k)) :
    ((Finset.univ : Finset (Fin k → Fin 3)).filter (fun α => ∀ a ∈ J, α a = 0)).card =
      3 ^ (k - J.card) := by
  let S (a : Fin k) : Finset (Fin 3) := if a ∈ J then {0} else Finset.univ
  have heq : (Finset.univ : Finset (Fin k → Fin 3)).filter (fun α => ∀ a ∈ J, α a = 0) =
      Fintype.piFinset S := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, S]
    constructor
    · intro h a
      split_ifs with ha
      · simp [h a ha]
      · exact Finset.mem_univ _
    · intro h a ha
      have := h a
      simp [ha] at this
      exact this
  rw [heq, Fintype.card_piFinset]
  have hprod : ∏ a : Fin k, (S a).card = ∏ a : Fin k, (if a ∈ J then 1 else 3) := by
    apply Finset.prod_congr rfl
    intro a _
    dsimp [S]
    split_ifs <;> simp
  rw [hprod, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have h1 : (Finset.univ.filter (fun a : Fin k => a ∉ J)).card = k - J.card := by
    have heq2 : Finset.univ.filter (fun a : Fin k => a ∉ J) = Finset.univ \ J := by
      ext a; simp
    rw [heq2]
    have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J)
    simp only [Finset.card_univ, Fintype.card_fin] at hadd
    omega
  exact h1

private lemma Restr_card (k L : ℕ) :
    (Restr k L).card = k.choose L * 3 ^ (k - L) := by
  classical
  have hsum : (Restr k L).card =
      ∑ J ∈ (Finset.univ : Finset (Fin k)).powersetCard L,
        ((Finset.univ : Finset (Fin k → Fin 3)).filter (fun α => ∀ a ∈ J, α a = 0)).card := by
    let P := (Finset.univ : Finset (Fin k)).powersetCard L
    have heq : Restr k L = P.biUnion (fun J =>
        ((Finset.univ : Finset (Fin k → Fin 3)).filter (fun α => ∀ a ∈ J, α a = 0)).image (fun α => (J, α))) := by
      ext ⟨J, α⟩
      simp only [Restr, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, and_true,
        Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨hJ, hα⟩; exact ⟨J, hJ, α, hα, rfl, rfl⟩
      · rintro ⟨J', hJ', α', hα', rfl, rfl⟩; exact ⟨hJ', hα'⟩
    rw [heq, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro J _
      exact Finset.card_image_of_injective _ (fun α1 α2 h => congrArg Prod.snd h)
    · intro J1 _ J2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, h2⟩
      exact hne (congrArg Prod.fst h2).symm
  rw [hsum]
  have hcongr : ∑ J ∈ (Finset.univ : Finset (Fin k)).powersetCard L,
      ((Finset.univ : Finset (Fin k → Fin 3)).filter (fun α => ∀ a ∈ J, α a = 0)).card =
      ∑ _J ∈ (Finset.univ : Finset (Fin k)).powersetCard L, 3 ^ (k - L) := by
    apply Finset.sum_congr rfl
    intro J hJ
    rw [card_assign_zero_on J, (Finset.mem_powersetCard.mp hJ).2]
  rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

open Classical in
private lemma wide_box_restrict_card {k L w : ℕ} (B : Box k) (hLw : L ≤ w)
    (hwide : w < (boxSupp B).card) :
    3 ^ (w - L) * ((Restr k L).filter (fun p : Finset (Fin k) × (Fin k → Fin 3) => survives B p.1 p.2)).card ≤
      2 ^ (w - L) * (Restr k L).card := by
  classical
  let P := (Finset.univ : Finset (Fin k)).powersetCard L
  have hfiber : ((Restr k L).filter (fun p : Finset (Fin k) × (Fin k → Fin 3) => survives B p.1 p.2)).card =
      ∑ J ∈ P, ((Finset.univ : Finset (Fin k → Fin 3)).filter
        (fun α => (∀ a ∈ J, α a = 0) ∧ survives B J α)).card := by
    have heq : (Restr k L).filter (fun p : Finset (Fin k) × (Fin k → Fin 3) => survives B p.1 p.2) =
        P.biUnion (fun J =>
          ((Finset.univ : Finset (Fin k → Fin 3)).filter
            (fun α => (∀ a ∈ J, α a = 0) ∧ survives B J α)).image (fun α => (J, α))) := by
      ext ⟨J, α⟩
      simp only [Restr, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, and_true,
        Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hJ, hα⟩, hsurv⟩; exact ⟨J, hJ, α, ⟨hα, hsurv⟩, rfl, rfl⟩
      · rintro ⟨J', hJ', α', ⟨hα', hsurv'⟩, rfl, rfl⟩; exact ⟨⟨hJ', hα'⟩, hsurv'⟩
    rw [heq, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro J _
      exact Finset.card_image_of_injective _ (fun α1 α2 h => congrArg Prod.snd h)
    · intro J1 _ J2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, h2⟩
      exact hne (congrArg Prod.fst h2).symm
  have hperJ : ∀ J ∈ P,
      3 ^ (w - L) * ((Finset.univ : Finset (Fin k → Fin 3)).filter
        (fun α => (∀ a ∈ J, α a = 0) ∧ survives B J α)).card ≤
      2 ^ (w - L) * 3 ^ (k - L) := by
    intro J hJ
    have hJc : J.card = L := (Finset.mem_powersetCard.mp hJ).2
    let allowed (a : Fin k) : Finset (Fin 3) := if a ∈ J then {0} else B a
    have heq : (Finset.univ : Finset (Fin k → Fin 3)).filter
        (fun α => (∀ a ∈ J, α a = 0) ∧ survives B J α) = Fintype.piFinset allowed := by
      ext α
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      simp only [Finset.mem_univ, true_and, allowed, survives]
      constructor
      · rintro ⟨h0, hs⟩ a
        split_ifs with ha
        · simp [h0 a ha]
        · exact hs a ha
      · intro h
        refine ⟨fun a ha => ?_, fun a ha => ?_⟩
        · have := h a; simp [ha] at this; exact this
        · have := h a; simp [ha] at this; exact this
    rw [heq, Fintype.card_piFinset]
    let Sout : Finset (Fin k) := boxSupp B \ J
    have hSout_card : w - L ≤ Sout.card := by
      have h1 : (boxSupp B).card ≤ Sout.card + J.card := by
        have hsub : boxSupp B ⊆ Sout ∪ J := by
          intro a ha
          by_cases haJ : a ∈ J
          · exact Finset.mem_union_right _ haJ
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, haJ⟩)
        exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      omega

    have hbound : (∏ a : Fin k, (allowed a).card) * 3 ^ Sout.card ≤
        2 ^ Sout.card * 3 ^ (k - L) := by
      have hle_each : ∀ a : Fin k,
          (allowed a).card * (if a ∈ Sout then 3 else 1) ≤
            (if a ∈ Sout then 2 else 1) * (if a ∈ J then 1 else 3) := by
        intro a
        by_cases haJ : a ∈ J
        · have haS : a ∉ Sout := fun h => (Finset.mem_sdiff.mp h).2 haJ
          simp [allowed, haJ, haS]
        · by_cases haS : a ∈ Sout
          · have hne : B a ≠ Finset.univ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp haS).1).2
            have hlt3 : (B a).card < 3 := by
              have hss : B a ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne⟩
              have := Finset.card_lt_card hss
              simpa using this
            simp only [allowed, haJ, ↓reduceIte, haS]
            omega
          · simp only [allowed, haJ, ↓reduceIte, haS, mul_one, one_mul]
            have := Finset.card_le_univ (B a)
            simpa using this
      have hprod_le : (∏ a : Fin k, (allowed a).card * (if a ∈ Sout then 3 else 1)) ≤
          (∏ a : Fin k, (if a ∈ Sout then 2 else 1) * (if a ∈ J then 1 else 3)) :=
        Finset.prod_le_prod' (fun a _ => hle_each a)
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod_le
      have h1 : ∏ a : Fin k, (if a ∈ Sout then 3 else 1) = 3 ^ Sout.card := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        congr 2; ext a; simp
      have h2 : ∏ a : Fin k, (if a ∈ Sout then 2 else 1) = 2 ^ Sout.card := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        congr 2; ext a; simp
      have h3 : ∏ a : Fin k, (if a ∈ J then 1 else 3) = 3 ^ (k - L) := by
        rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
        congr 1
        have heq2 : Finset.univ.filter (fun a : Fin k => a ∉ J) = Finset.univ \ J := by ext a; simp
        rw [heq2]
        have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J)
        simp only [Finset.card_univ, Fintype.card_fin] at hadd
        omega
      rwa [h1, h2, h3] at hprod_le

    have hmono : 3 ^ (w - L) * 2 ^ Sout.card ≤ 2 ^ (w - L) * 3 ^ Sout.card := by
      have hdiff : Sout.card = (w - L) + (Sout.card - (w - L)) := (Nat.add_sub_of_le hSout_card).symm
      rw [hdiff, pow_add, pow_add]
      have h23 : 2 ^ (Sout.card - (w - L)) ≤ 3 ^ (Sout.card - (w - L)) := Nat.pow_le_pow_left (by omega) _
      calc 3 ^ (w - L) * (2 ^ (w - L) * 2 ^ (Sout.card - (w - L)))
          = (3 ^ (w - L) * 2 ^ (w - L)) * 2 ^ (Sout.card - (w - L)) := by ring
        _ ≤ (3 ^ (w - L) * 2 ^ (w - L)) * 3 ^ (Sout.card - (w - L)) := Nat.mul_le_mul_left _ h23
        _ = 2 ^ (w - L) * (3 ^ (w - L) * 3 ^ (Sout.card - (w - L))) := by ring
    have hmul : (3 ^ (w - L) * ∏ a : Fin k, (allowed a).card) * 3 ^ Sout.card ≤
        (2 ^ (w - L) * 3 ^ (k - L)) * 3 ^ Sout.card := by
      calc (3 ^ (w - L) * ∏ a : Fin k, (allowed a).card) * 3 ^ Sout.card
          = 3 ^ (w - L) * ((∏ a : Fin k, (allowed a).card) * 3 ^ Sout.card) := by ring
        _ ≤ 3 ^ (w - L) * (2 ^ Sout.card * 3 ^ (k - L)) := Nat.mul_le_mul_left _ hbound
        _ = (3 ^ (w - L) * 2 ^ Sout.card) * 3 ^ (k - L) := by ring
        _ ≤ (2 ^ (w - L) * 3 ^ Sout.card) * 3 ^ (k - L) := Nat.mul_le_mul_right _ hmono
        _ = (2 ^ (w - L) * 3 ^ (k - L)) * 3 ^ Sout.card := by ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by omega : 0 < 3))
  rw [hfiber, Restr_card, Finset.mul_sum]
  calc ∑ J ∈ P, 3 ^ (w - L) * ((Finset.univ : Finset (Fin k → Fin 3)).filter
          (fun α => (∀ a ∈ J, α a = 0) ∧ survives B J α)).card
      ≤ ∑ _J ∈ P, 2 ^ (w - L) * 3 ^ (k - L) := Finset.sum_le_sum hperJ
    _ = P.card * (2 ^ (w - L) * 3 ^ (k - L)) := by simp
    _ = 2 ^ (w - L) * (k.choose L * 3 ^ (k - L)) := by
        simp only [P, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; ring

private def tagBlock {α : Type*} : List α → List (Bool × α)
  | [] => []
  | [x] => [(true, x)]
  | x :: xs => (false, x) :: tagBlock xs

private lemma tagBlock_length {α : Type*} (l : List α) : (tagBlock l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => simp only [tagBlock, List.length_cons] at ih ⊢; omega

private def splitFirstBlock {α : Type*} : List (Bool × α) → List α × List (Bool × α)
  | [] => ([], [])
  | (true, x) :: rest => ([x], rest)
  | (false, x) :: rest =>
    let r := splitFirstBlock rest
    (x :: r.1, r.2)

private lemma splitFirstBlock_tagBlock_append {α : Type*} (blk : List α) (hne : blk ≠ [])
    (rest : List (Bool × α)) :
    splitFirstBlock (tagBlock blk ++ rest) = (blk, rest) := by
  induction blk with
  | nil => exact (hne rfl).elim
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [tagBlock, List.cons_append, splitFirstBlock]
      rw [ih (List.cons_ne_nil y ys)]

private lemma splitFirstBlock_snd_lt {α : Type*} :
    ∀ (l : List (Bool × α)), l ≠ [] → (splitFirstBlock l).2.length < l.length
  | [], h => (h rfl).elim
  | (true, _) :: _, _ => by simp [splitFirstBlock]
  | (false, _) :: rest, _ => by
    cases rest with
    | nil => simp [splitFirstBlock]
    | cons p ps =>
      have ih := splitFirstBlock_snd_lt (p :: ps) (List.cons_ne_nil p ps)
      simp only [splitFirstBlock, List.length_cons] at ih ⊢
      omega

private def firstSatIdx {k : ℕ} (Bs : List (Box k)) (σ : Fin k → Fin 3) : Option ℕ :=
  (List.range Bs.length).find? (fun idx =>
    match Bs[idx]? with
    | some B => decide (∀ a : Fin k, σ a ∈ B a)
    | none => false)

private lemma firstSatIdx_eq_some {k : ℕ} (Bs : List (Box k)) (σ : Fin k → Fin 3)
    (j : ℕ) (hj : j < Bs.length)
    (hsat : memBox Bs[j] σ)
    (hmin : ∀ i (hi : i < j), ¬ memBox (Bs[i]'(by omega)) σ) :
    firstSatIdx Bs σ = some j := by
  unfold firstSatIdx
  rw [List.find?_eq_some_iff_append]
  refine ⟨?_, List.range j, (List.range (Bs.length - (j + 1))).map (· + (j + 1)), ?_, ?_⟩
  · simp only [List.getElem?_eq_getElem hj, decide_eq_true_eq]
    exact hsat
  · have h1 : Bs.length = (j + 1) + (Bs.length - (j + 1)) := by omega
    conv_lhs => rw [h1, List.range_add, List.range_succ]
    simp [List.append_assoc, Nat.add_comm]
  · intro i hi
    have hij : i < j := List.mem_range.mp hi
    have hilt : i < Bs.length := by omega
    simp only [List.getElem?_eq_getElem hilt, Bool.not_eq_true', decide_eq_false_iff_not]
    exact hmin i hij

private def suppList {k : ℕ} (B : Box k) : List (Fin k) :=
  (List.finRange k).filter (fun a => decide (B a ≠ Finset.univ))

private lemma mem_suppList_iff {k : ℕ} (B : Box k) (a : Fin k) :
    a ∈ suppList B ↔ a ∈ boxSupp B := by
  simp [suppList, boxSupp]

private lemma suppList_nodup {k : ℕ} (B : Box k) : (suppList B).Nodup :=
  (List.nodup_finRange k).filter _

private lemma suppList_length {k : ℕ} (B : Box k) : (suppList B).length = (boxSupp B).card := by
  have h1 : (suppList B).toFinset = boxSupp B := by
    ext a; simp [mem_suppList_iff]
  rw [← h1, List.toFinset_card_of_nodup (suppList_nodup B)]

private def applyUpdates {k : ℕ} (σ : Fin k → Fin 3) : List (Fin k × Fin 3) → (Fin k → Fin 3)
  | [] => σ
  | (a, v) :: rest => applyUpdates (Function.update σ a v) rest

private lemma applyUpdates_spec {k : ℕ} (σ : Fin k → Fin 3) (us : List (Fin k × Fin 3))
    (hnodup : (us.map Prod.fst).Nodup) (a : Fin k) :
    (∀ v, (a, v) ∈ us → applyUpdates σ us a = v) ∧
    ((∀ v, (a, v) ∉ us) → applyUpdates σ us a = σ a) := by
  induction us generalizing σ with
  | nil => simp [applyUpdates]
  | cons p rest ih =>
    rcases p with ⟨b, w⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hb_not, hrest_nd⟩
    have ih' := ih (Function.update σ b w) hrest_nd
    constructor
    · intro v hv
      rcases List.mem_cons.mp hv with heq | hmem
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        have hnot : ∀ v', (a, v') ∉ rest := fun v' hv' =>
          hb_not (List.mem_map.mpr ⟨(a, v'), hv', rfl⟩)
        rw [applyUpdates, ih'.2 hnot, Function.update_self]
      · exact ih'.1 v hmem
    · intro hnot
      have hne : a ≠ b := fun h => by subst h; exact hnot w (List.mem_cons_self ..)
      have hnot' : ∀ v', (a, v') ∉ rest := fun v' hv' => hnot v' (List.mem_cons_of_mem _ hv')
      rw [applyUpdates, ih'.2 hnot', Function.update_of_ne hne]

private def razDecode {k w : ℕ} (Bs : List (Box k)) (σ : Fin k → Fin 3)
    (aux : List (Bool × Fin w × Fin 3)) : Finset (Fin k) × (Fin k → Fin 3) :=
  if h : aux = [] then
    (∅, σ)
  else
    let sp := splitFirstBlock aux
    let blk := sp.1
    let rest := sp.2
    match firstSatIdx Bs σ with
    | none => (∅, σ)
    | some j =>
      match Bs[j]? with
      | none => (∅, σ)
      | some B =>
        let sl := suppList B
        let pairs : List (Fin k × Fin 3) := blk.filterMap (fun pv =>
          match sl[pv.1.1]? with
          | some a => some (a, pv.2)
          | none => none)
        let K : Finset (Fin k) := (pairs.map Prod.fst).toFinset
        let σ_prev := applyUpdates σ pairs
        let rec_res := razDecode Bs σ_prev rest
        let J := rec_res.1 ∪ K
        (J, fun a => if a ∈ J then 0 else σ a)
termination_by aux.length
decreasing_by
  exact splitFirstBlock_snd_lt aux h

open Classical in
private lemma razborov_narrow_card {k L w : ℕ} (hw : 1 ≤ w) (Bs : List (Box k))
    (hBne : ∀ B ∈ Bs, ∀ a : Fin k, (B a).Nonempty)
    (hBw : ∀ B ∈ Bs, (boxSupp B).card ≤ w)
    (GoodR : Finset (Fin k) → (Fin k → Fin 3) → Prop)
    (hhered : ∀ J α K (c0 : Fin k → Fin 3), K ⊆ J → (∀ a ∉ J, c0 a = α a) →
      (∀ B ∈ Bs, ¬ memBox B c0) → GoodR J α →
      GoodR (J \ K) (fun a => if a ∈ J \ K then 0 else if a ∈ K then c0 a else α a))
    (hex_narrow : ∀ J α, J.Nonempty → GoodR J α → ∃ B ∈ Bs, survives B J α)
    (havoid : ∀ J α, GoodR J α → ∃ c0 : Fin k → Fin 3, (∀ a ∉ J, c0 a = α a) ∧ (∀ B ∈ Bs, ¬ memBox B c0)) :
    ((Restr k L).filter (fun p : Finset (Fin k) × (Fin k → Fin 3) => GoodR p.1 p.2)).card ≤ 3 ^ k * (6 * w) ^ L := by
  classical

  have henc : ∀ m : ℕ, ∀ (J : Finset (Fin k)) (α : Fin k → Fin 3),
      J.card = m → (∀ a ∈ J, α a = 0) → GoodR J α →
      ∃ (σ : Fin k → Fin 3) (aux : List (Bool × Fin w × Fin 3)),
        aux.length = m ∧ (∀ a ∉ J, σ a = α a) ∧ razDecode Bs σ aux = (J, α) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro J α hJm hα0 hG
      by_cases hJ0 : J = ∅
      · subst hJ0
        have hm0 : m = 0 := by simpa using hJm.symm
        subst hm0
        refine ⟨α, [], rfl, fun _ _ => rfl, ?_⟩
        unfold razDecode; simp
      · have hJne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJ0
        rcases havoid J α hG with ⟨c0, hc0_ext, hc0_av⟩
        have hex_idx : ∃ j : ℕ, ∃ h : j < Bs.length, survives Bs[j] J α := by
          rcases hex_narrow J α hJne hG with ⟨B, hBmem, hBsurv⟩
          rcases List.getElem_of_mem hBmem with ⟨j, hj, rfl⟩
          exact ⟨j, hj, hBsurv⟩
        let j := Nat.find hex_idx
        have hj_spec : ∃ h : j < Bs.length, survives Bs[j] J α := Nat.find_spec hex_idx
        have hj_lt : j < Bs.length := hj_spec.1
        have hj_surv : survives Bs[j] J α := hj_spec.2
        have hj_min : ∀ i < j, ∀ hi : i < Bs.length, ¬ survives Bs[i] J α := by
          intro i hij hi hsi
          exact Nat.find_min hex_idx hij ⟨hi, hsi⟩
        let B := Bs[j]
        have hBmem : B ∈ Bs := List.getElem_mem hj_lt
        let K : Finset (Fin k) := boxSupp B ∩ J
        have hKsubJ : K ⊆ J := Finset.inter_subset_right
        have hKne : K.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          apply hc0_av B hBmem
          intro a
          by_cases haJ : a ∈ J
          · by_cases haS : a ∈ boxSupp B
            · exfalso
              have : a ∈ K := Finset.mem_inter.mpr ⟨haS, haJ⟩
              rw [hemp] at this; simp at this
            · simp only [boxSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at haS
              rw [haS]; exact Finset.mem_univ _
          · rw [hc0_ext a haJ]; exact hj_surv a haJ
        let J' := J \ K
        let α' : Fin k → Fin 3 := fun a => if a ∈ J' then 0 else if a ∈ K then c0 a else α a
        have hJ'card_lt : J'.card < m := by
          have h1 : J'.card + K.card = J.card := by
            rw [Finset.card_sdiff_add_card_eq_card hKsubJ]
          have h2 : 0 < K.card := Finset.card_pos.mpr hKne
          omega
        have hG' : GoodR J' α' := hhered J α K c0 hKsubJ hc0_ext hc0_av hG
        have hα'0 : ∀ a ∈ J', α' a = 0 := fun a ha => by simp [α', ha]
        rcases ih J'.card hJ'card_lt J' α' rfl hα'0 hG' with ⟨σ', aux', haux'_len, hσ'_ext, hdec'⟩

        let γ : Fin k → Fin 3 := fun a => (hBne B hBmem a).choose
        have hγ : ∀ a : Fin k, γ a ∈ B a := fun a => (hBne B hBmem a).choose_spec
        let σ : Fin k → Fin 3 := fun a => if a ∈ K then γ a else σ' a

        let sl := suppList B
        have hsl_len : sl.length ≤ w := by rw [suppList_length]; exact hBw B hBmem
        let idxList : List (Fin sl.length) := (List.finRange sl.length).filter (fun p => decide (sl[p.1] ∈ K))
        let blk : List (Fin w × Fin 3) := idxList.map (fun p => (⟨p.1, lt_of_lt_of_le p.2 hsl_len⟩, c0 sl[p.1]))
        have hblk_pairs : blk.filterMap (fun pv =>
            match sl[pv.1.1]? with
            | some a => some (a, pv.2)
            | none => none) = idxList.map (fun p => (sl[p.1], c0 sl[p.1])) := by
          dsimp only [blk]
          clear hJ'card_lt hG' hα'0 haux'_len hσ'_ext hdec' hγ hKsubJ hKne
          induction idxList with
          | nil => rfl
          | cons p ps ih =>
            simp only [List.map_cons, List.filterMap_cons, List.getElem?_eq_getElem p.2, ih]
        let pairs := idxList.map (fun p => (sl[p.1], c0 sl[p.1]))
        have hpairs_fst : pairs.map Prod.fst = sl.filter (fun a => decide (a ∈ K)) := by
          dsimp only [pairs, idxList]
          rw [List.map_map]
          change ((List.finRange sl.length).filter ((fun a => decide (a ∈ K)) ∘ (fun p : Fin sl.length => sl[p.1]))).map
            (fun p : Fin sl.length => sl[p.1]) = _
          rw [← List.filter_map]
          congr 1
          exact List.map_getElem_finRange sl
        have hpairs_nodup : (pairs.map Prod.fst).Nodup := by
          rw [hpairs_fst]
          exact (suppList_nodup B).filter _
        have hpairs_toFinset : (pairs.map Prod.fst).toFinset = K := by
          rw [hpairs_fst]
          ext a
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, sl, mem_suppList_iff]
          exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_inter.mp h).1, h⟩⟩
        have hblk_len : blk.length = K.card := by
          have h1 : blk.length = (pairs.map Prod.fst).length := by simp [blk, pairs]
          rw [h1, ← List.toFinset_card_of_nodup hpairs_nodup, hpairs_toFinset]
        have hblk_ne : blk ≠ [] := by
          intro hemp
          have : K.card = 0 := by rw [← hblk_len, hemp]; rfl
          exact Finset.card_ne_zero.mpr hKne this
        let aux : List (Bool × Fin w × Fin 3) := tagBlock blk ++ aux'
        have haux_len : aux.length = m := by
          rw [List.length_append, tagBlock_length, hblk_len, haux'_len]
          have h1 : J'.card + K.card = J.card := Finset.card_sdiff_add_card_eq_card hKsubJ
          omega
        have haux_ne : aux ≠ [] := by
          intro hemp
          have : aux.length = 0 := by rw [hemp]; rfl
          have : 0 < K.card := Finset.card_pos.mpr hKne
          have : K.card ≤ aux.length := by rw [List.length_append, tagBlock_length, hblk_len]; omega
          omega
        have hσ_ext : ∀ a ∉ J, σ a = α a := by
          intro a haJ
          have haK : a ∉ K := fun h => haJ (hKsubJ h)
          have haJ' : a ∉ J' := fun h => haJ (Finset.sdiff_subset h)
          simp only [σ, haK, ↓reduceIte]
          rw [hσ'_ext a haJ']
          simp [α', haJ', haK]

        have hσ_sat : memBox B σ := by
          intro a
          by_cases haK : a ∈ K
          · simp only [σ, haK, ↓reduceIte]; exact hγ a
          · by_cases haJ : a ∈ J
            · have haS : a ∉ boxSupp B := fun h => haK (Finset.mem_inter.mpr ⟨h, haJ⟩)
              simp only [boxSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at haS
              rw [haS]; exact Finset.mem_univ _
            · rw [hσ_ext a haJ]; exact hj_surv a haJ
        have hσ_min : ∀ i (hi : i < j), ¬ memBox (Bs[i]'(by omega)) σ := by
          intro i hij hsat
          have hilt : i < Bs.length := by omega
          apply hj_min i hij hilt
          intro a haJ
          rw [← hσ_ext a haJ]
          exact hsat a
        have hfsi : firstSatIdx Bs σ = some j := firstSatIdx_eq_some Bs σ j hj_lt hσ_sat hσ_min

        have hσ_prev : applyUpdates σ pairs = σ' := by
          funext a
          have hsp := applyUpdates_spec σ pairs hpairs_nodup a
          by_cases haK : a ∈ K
          · have ha_mem : a ∈ pairs.map Prod.fst := by
              rw [← List.mem_toFinset, hpairs_toFinset]; exact haK
            rcases List.mem_map.mp ha_mem with ⟨⟨a', v'⟩, hmem_p, rfl⟩
            rcases List.mem_map.mp hmem_p with ⟨p, _, hp_eq⟩
            rcases Prod.mk.inj hp_eq with ⟨ha_eq, hv_eq⟩
            have hmem_pair : (a', c0 a') ∈ pairs := by
              have hpair_eq : (a', c0 a') = (a', v') := by rw [← hv_eq, ha_eq]
              rwa [hpair_eq]
            rw [hsp.1 (c0 a') hmem_pair]
            have haJ' : a' ∉ J' := fun h => (Finset.mem_sdiff.mp h).2 haK
            rw [hσ'_ext a' haJ']
            simp [α', haJ', haK]
          · have hnot : ∀ v, (a, v) ∉ pairs := fun v hv =>
              haK (by rw [← hpairs_toFinset, List.mem_toFinset]; exact List.mem_map.mpr ⟨(a, v), hv, rfl⟩)
            rw [hsp.2 hnot]
            simp [σ, haK]

        have hdec : razDecode Bs σ aux = (J, α) := by
          conv_lhs => unfold razDecode
          rw [dif_neg haux_ne]
          simp only [aux, splitFirstBlock_tagBlock_append blk hblk_ne aux', hfsi,
            List.getElem?_eq_getElem hj_lt]
          change (let pairs' := blk.filterMap (fun pv =>
              match sl[pv.1.1]? with
              | some a => some (a, pv.2)
              | none => none)
            let K' := (pairs'.map Prod.fst).toFinset
            let σ_prev := applyUpdates σ pairs'
            let rec_res := razDecode Bs σ_prev aux'
            let J_rec := rec_res.1 ∪ K'
            (J_rec, fun a => if a ∈ J_rec then 0 else σ a)) = (J, α)
          simp only [hblk_pairs]
          change ((razDecode Bs (applyUpdates σ pairs) aux').1 ∪ (pairs.map Prod.fst).toFinset,
            fun a => if a ∈ (razDecode Bs (applyUpdates σ pairs) aux').1 ∪ (pairs.map Prod.fst).toFinset then 0 else σ a) = (J, α)
          rw [hpairs_toFinset, hσ_prev, hdec']
          have hJunion : J' ∪ K = J := Finset.sdiff_union_of_subset hKsubJ
          rw [hJunion]
          congr 1
          funext a
          by_cases haJ : a ∈ J
          · simp [haJ, hα0 a haJ]
          · simp [haJ, hσ_ext a haJ]
        exact ⟨σ, aux, haux_len, hσ_ext, hdec⟩

  let GoodSet := (Restr k L).filter (fun p : Finset (Fin k) × (Fin k → Fin 3) => GoodR p.1 p.2)
  let Target := (Finset.univ : Finset ((Fin k → Fin 3) × (Fin L → Bool × Fin w × Fin 3)))
  let encMap (p : Finset (Fin k) × (Fin k → Fin 3)) :
      (Fin k → Fin 3) × (Fin L → Bool × Fin w × Fin 3) :=
    if h : p ∈ GoodSet then
      have hpR : p ∈ Restr k L := (Finset.mem_filter.mp h).1
      have hG : GoodR p.1 p.2 := (Finset.mem_filter.mp h).2
      have hJc : p.1.card = L := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpR).1).1).2
      have hα0 : ∀ a ∈ p.1, p.2 a = 0 := (Finset.mem_filter.mp hpR).2
      have hex := henc L p.1 p.2 hJc hα0 hG
      let σ := hex.choose
      let aux := hex.choose_spec.choose
      have hlen : aux.length = L := hex.choose_spec.choose_spec.1
      (σ, fun i : Fin L => aux[i.1]'(by omega))
    else
      (fun _ => 0, fun _ => (false, ⟨0, by omega⟩, 0))
  have hinj : Set.InjOn encMap (GoodSet : Set _) := by
    intro p1 hp1 p2 hp2 heq
    have hp1' : p1 ∈ GoodSet := hp1
    have hp2' : p2 ∈ GoodSet := hp2
    simp only [encMap, hp1', hp2', ↓reduceDIte, Prod.mk.injEq] at heq
    have hp1R : p1 ∈ Restr k L := (Finset.mem_filter.mp hp1').1
    have hG1 : GoodR p1.1 p1.2 := (Finset.mem_filter.mp hp1').2
    have hJc1 : p1.1.card = L := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp1R).1).1).2
    have hα1 : ∀ a ∈ p1.1, p1.2 a = 0 := (Finset.mem_filter.mp hp1R).2
    have hp2R : p2 ∈ Restr k L := (Finset.mem_filter.mp hp2').1
    have hG2 : GoodR p2.1 p2.2 := (Finset.mem_filter.mp hp2').2
    have hJc2 : p2.1.card = L := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp2R).1).1).2
    have hα2 : ∀ a ∈ p2.1, p2.2 a = 0 := (Finset.mem_filter.mp hp2R).2
    have hex1 := henc L p1.1 p1.2 hJc1 hα1 hG1
    have hex2 := henc L p2.1 p2.2 hJc2 hα2 hG2
    let σ1 := hex1.choose
    let aux1 := hex1.choose_spec.choose
    let σ2 := hex2.choose
    let aux2 := hex2.choose_spec.choose
    have hσeq : σ1 = σ2 := heq.1
    have haux_eq : aux1 = aux2 := by
      apply List.ext_getElem
      · rw [hex1.choose_spec.choose_spec.1, hex2.choose_spec.choose_spec.1]
      · intro i h1 h2
        have hiL : i < L := by rw [← hex1.choose_spec.choose_spec.1]; exact h1
        exact congrFun heq.2 ⟨i, hiL⟩
    have hdec1 : razDecode Bs σ1 aux1 = (p1.1, p1.2) := hex1.choose_spec.choose_spec.2.2
    have hdec2 : razDecode Bs σ2 aux2 = (p2.1, p2.2) := hex2.choose_spec.choose_spec.2.2
    rw [hσeq, haux_eq] at hdec1
    have hpair : (p1.1, p1.2) = (p2.1, p2.2) := hdec1.symm.trans hdec2
    exact Prod.ext (congrArg Prod.fst hpair) (congrArg Prod.snd hpair)
  have hmaps : Set.MapsTo encMap (GoodSet : Set _) (Target : Set _) := fun _ _ => Finset.mem_univ _
  have hcard := Finset.card_le_card_of_injOn encMap hmaps hinj
  have htgt : Target.card = 3 ^ k * (6 * w) ^ L := by
    simp only [Target, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool]
    ring
  rw [htgt] at hcard
  exact hcard

private lemma pow_two_ge_quad (m : ℕ) (hm : 25 ≤ m) :
    30400 * m * m + 19 ≤ 2 ^ m := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 25 := ⟨m - 25, by omega⟩
  clear hm
  induction d with
  | zero => norm_num
  | succ j ih =>
    have hpow : 2 ^ (j + 1 + 25) = 2 * 2 ^ (j + 25) := by
      rw [show j + 1 + 25 = (j + 25) + 1 by omega, pow_succ]; ring
    rw [hpow]
    have hstep : 30400 * (j + 1 + 25) * (j + 1 + 25) + 19 ≤
        2 * (30400 * (j + 25) * (j + 25) + 19) := by nlinarith
    exact le_trans hstep (Nat.mul_le_mul_left 2 ih)

private lemma choose_mul_pow_ge (k L : ℕ) : (k - L) ^ L ≤ L ^ L * k.choose L := by
  have h1 : k.descFactorial L = L.factorial * k.choose L := Nat.descFactorial_eq_factorial_mul_choose k L
  have h2 : L.factorial ≤ L ^ L := Nat.factorial_le_pow L
  have h3 : (k - L) ^ L ≤ k.descFactorial L := by
    clear h1 h2
    induction L generalizing k with
    | zero => simp
    | succ r ih =>
      rw [Nat.descFactorial_succ, pow_succ, mul_comm]
      have hle : k - (r + 1) ≤ k - r := by omega
      have hpow : (k - (r + 1)) ^ r ≤ (k - r) ^ r := Nat.pow_le_pow_left hle r
      calc (k - (r + 1)) * (k - (r + 1)) ^ r
          ≤ (k - r) * (k - r) ^ r := Nat.mul_le_mul hle hpow
        _ ≤ (k - r) * k.descFactorial r := Nat.mul_le_mul_left _ (ih k)
  calc (k - L) ^ L ≤ k.descFactorial L := h3
    _ = L.factorial * k.choose L := h1
    _ ≤ L ^ L * k.choose L := Nat.mul_le_mul_right _ h2

private lemma numeric_contradiction {n r t BadW Rcard : ℕ}
    (hn : 2 ^ 25 ≤ n)
    (hrt : 2 * (r + t) < n.choose 3)
    (hRcard : Rcard = (n / 19).choose (4 * Nat.log 2 n) * 3 ^ (n / 19 - 4 * Nat.log 2 n))
    (hBadW : 3 ^ (11 * Nat.log 2 n - 4 * Nat.log 2 n) * BadW ≤
      t * 2 ^ (11 * Nat.log 2 n - 4 * Nat.log 2 n) * Rcard)
    (hRle : Rcard ≤ BadW + r * (3 ^ (n / 19) * (6 * (11 * Nat.log 2 n)) ^ (4 * Nat.log 2 n))) :
    False := by
  set m := Nat.log 2 n
  set k := n / 19
  set L := 4 * m
  set w := 11 * m
  have hm25 : 25 ≤ m := Nat.le_log_of_pow_le (by omega) hn
  have h2m_le : 2 ^ m ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_lt : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by omega) n
  have h2L_gt : 16 * n ^ 3 < 2 ^ L := by
    have h1 : (2 ^ (m + 1)) ^ 3 = 8 * (2 ^ m) ^ 3 := by rw [pow_succ]; ring
    have h2 : n ^ 3 < 8 * (2 ^ m) ^ 3 := by
      calc n ^ 3 < (2 ^ (m + 1)) ^ 3 := Nat.pow_lt_pow_left hn_lt (by omega)
        _ = 8 * (2 ^ m) ^ 3 := h1
    have h3 : 2 ^ L = (2 ^ m) ^ 4 := by dsimp [L]; rw [mul_comm, pow_mul]
    have h4 : 128 ≤ 2 ^ m := le_trans (by norm_num : 128 ≤ 2 ^ 25) (Nat.pow_le_pow_right (by omega) hm25)
    rw [h3]
    calc 16 * n ^ 3 < 16 * (8 * (2 ^ m) ^ 3) := Nat.mul_lt_mul_of_pos_left h2 (by omega)
      _ = 128 * (2 ^ m) ^ 3 := by ring
      _ ≤ 2 ^ m * (2 ^ m) ^ 3 := Nat.mul_le_mul_right _ h4
      _ = (2 ^ m) ^ 4 := by ring
  have hch3_le : n.choose 3 ≤ n ^ 3 := by
    have h1 : n.choose 3 * 6 = n * (n - 1) * (n - 2) := by
      have ha : n.choose 3 * 3 = n.choose 2 * (n - 2) := Nat.choose_succ_right_eq n 2
      have hb : n.choose 2 * 2 = n * (n - 1) := by
        rw [Nat.choose_two_right]
        rcases (Nat.even_mul_pred_self n).two_dvd with ⟨q, hq⟩
        rw [hq]; omega
      nlinarith
    have h2 : n * (n - 1) * (n - 2) ≤ n ^ 3 := by
      have : n * (n - 1) * (n - 2) ≤ n * n * n :=
        Nat.mul_le_mul (Nat.mul_le_mul_left n (by omega)) (by omega)
      simpa [pow_succ, pow_zero] using this
    omega
  have h2t : 2 * t < 2 ^ L := by
    have : 2 * t ≤ n ^ 3 := by omega
    omega
  have h2r : 2 * r < 2 ^ L := by
    have : 2 * r ≤ n ^ 3 := by omega
    omega
  have h36 : 36 * w * L + L ≤ k := by
    have hq := pow_two_ge_quad m hm25
    have h1 : 19 * (36 * w * L + L) + 19 ≤ 2 ^ m := by
      have ha : 19 * (36 * w * L + L) + 19 = 30096 * m * m + 76 * m + 19 := by dsimp [w, L]; ring
      have hb : 76 * m ≤ 304 * m * m := by nlinarith
      linarith
    have h19 : 19 * (36 * w * L + L) + 19 ≤ n := le_trans h1 h2m_le
    dsimp [k]; omega
  have hLk : L ≤ k := by omega
  have hR_pos : 0 < Rcard := by
    rw [hRcard]
    exact Nat.mul_pos (Nat.choose_pos hLk) (Nat.pow_pos (by omega))
  have hpart1 : 2 * BadW < Rcard := by
    have hwl : w - L = 7 * m := by dsimp [w, L]; omega
    have h23 : 2 ^ L * 2 ^ (7 * m) ≤ 3 ^ (7 * m) := by
      have hbase : 2 ^ 4 * 2 ^ 7 ≤ 3 ^ 7 := by norm_num
      have hpow := Nat.pow_le_pow_left hbase m
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hpow
      simpa [L, mul_comm] using hpow
    have h1 : 2 * t * 2 ^ (w - L) < 3 ^ (w - L) := by
      rw [hwl]
      calc 2 * t * 2 ^ (7 * m) < 2 ^ L * 2 ^ (7 * m) :=
            Nat.mul_lt_mul_of_pos_right h2t (Nat.pow_pos (by omega))
        _ ≤ 3 ^ (7 * m) := h23
    have h2 : 3 ^ (w - L) * (2 * BadW) < 3 ^ (w - L) * Rcard := by
      calc 3 ^ (w - L) * (2 * BadW)
          = 2 * (3 ^ (w - L) * BadW) := by ring
        _ ≤ 2 * (t * 2 ^ (w - L) * Rcard) := Nat.mul_le_mul_left 2 hBadW
        _ = (2 * t * 2 ^ (w - L)) * Rcard := by ring
        _ < 3 ^ (w - L) * Rcard := Nat.mul_lt_mul_of_pos_right h1 hR_pos
    exact Nat.lt_of_mul_lt_mul_left h2
  have hpart2 : 2 * (r * (3 ^ k * (6 * w) ^ L)) < Rcard := by
    have h2mul : 2 * (18 * w * L) ≤ k - L := by
      have : 2 * (18 * w * L) = 36 * w * L := by ring
      omega
    have hpow_le : 2 ^ L * (18 * w * L) ^ L ≤ (k - L) ^ L := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left h2mul L
    have hchoose := choose_mul_pow_ge k L
    have h3k : 3 ^ k = 3 ^ L * 3 ^ (k - L) := by
      rw [← pow_add, Nat.add_sub_of_le hLk]
    have hLHS : L ^ L * (2 * (r * (3 ^ k * (6 * w) ^ L))) < L ^ L * Rcard := by
      rw [hRcard, h3k]
      have hEq1 : L ^ L * (2 * (r * (3 ^ L * 3 ^ (k - L) * (6 * w) ^ L))) =
          (2 * r) * (18 * w * L) ^ L * 3 ^ (k - L) := by
        have h18 : (18 * w * L) ^ L = 3 ^ L * (6 * w) ^ L * L ^ L := by
          rw [show 18 * w * L = 3 * (6 * w) * L by ring, mul_pow, mul_pow]
        rw [h18]; ring
      rw [hEq1]
      have hpos1 : 0 < (18 * w * L) ^ L * 3 ^ (k - L) :=
        Nat.mul_pos (Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by dsimp [w]; omega)) (by dsimp [L]; omega)))
          (Nat.pow_pos (by omega))
      calc (2 * r) * (18 * w * L) ^ L * 3 ^ (k - L)
          = (2 * r) * ((18 * w * L) ^ L * 3 ^ (k - L)) := by ring
        _ < 2 ^ L * ((18 * w * L) ^ L * 3 ^ (k - L)) := Nat.mul_lt_mul_of_pos_right h2r hpos1
        _ = (2 ^ L * (18 * w * L) ^ L) * 3 ^ (k - L) := by ring
        _ ≤ (k - L) ^ L * 3 ^ (k - L) := Nat.mul_le_mul_right _ hpow_le
        _ ≤ (L ^ L * k.choose L) * 3 ^ (k - L) := Nat.mul_le_mul_right _ hchoose
        _ = L ^ L * (k.choose L * 3 ^ (k - L)) := by ring
    exact Nat.lt_of_mul_lt_mul_left hLHS
  omega

private lemma main_bound {n : ℕ} (C : Circuit) (hn : 2 ^ 25 ≤ n)
    (hAO : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or)
    (hdepth : C.depth (2 * n.choose 2) ≤ 3)
    (hout : 2 * n.choose 2 ≤ C.output ∧
      ∃ g : Gate, C.gates[C.output - 2 * n.choose 2]? = some g ∧ g.op = GateOp.and)
    (hspec : ∀ E : Finset (Fin (n.choose 2)),
      C.eval (inp E) = true ↔ hasTri E) :
    n.choose 3 ≤ 2 * C.size := by
  classical
  by_contra hlt
  push_neg at hlt
  rcases hout with ⟨hout_ge, g_out, hg_out_eq, hg_out_and⟩
  have hjout_lt : C.output - 2 * n.choose 2 < C.gates.length := by
    by_contra hge
    push_neg at hge
    rw [List.getElem?_eq_none hge] at hg_out_eq
    simp at hg_out_eq
  let jout := C.output - 2 * n.choose 2
  have hout_eq : C.output = 2 * n.choose 2 + jout := by dsimp [jout]; omega
  have hgout_op : C.gates[jout].op = GateOp.and := by
    have h1 : C.gates[jout]? = some C.gates[jout] := List.getElem?_eq_getElem hjout_lt
    rw [h1] at hg_out_eq
    injection hg_out_eq with heq
    rw [heq]; exact hg_out_and
  have hout_dep : (C.depths (2 * n.choose 2)).getD (2 * n.choose 2 + jout) 0 ≤ 3 := by
    rw [← hout_eq]; exact hdepth

  let OrG : Finset (Fin C.gates.length) := Finset.univ.filter (fun j : Fin C.gates.length =>
    C.gates[j.1].op = GateOp.or ∧ (C.depths (2 * n.choose 2)).getD (2 * n.choose 2 + j.1) 0 ≤ 2)
  let And1G : Finset (Fin C.gates.length) := and1Gates (n := n) C
  have hdisj_g : Disjoint OrG And1G := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 := (Finset.mem_filter.mp hj1).2.1
    have h2 := (Finset.mem_filter.mp hj2).2.1
    rw [h1] at h2; cases h2
  have hrt_le : OrG.card + And1G.card ≤ C.size := by
    have h1 : (OrG ∪ And1G).card ≤ (Finset.univ : Finset (Fin C.gates.length)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint hdisj_g, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  let r := OrG.card
  let t := And1G.card
  have hallAnd1_card : (allAnd1Terms (n := n) C).card ≤ t := by
    unfold allAnd1Terms; exact Finset.card_image_le

  let CompOrG : Finset (Fin C.gates.length) := OrG.filter (fun j =>
    ∀ E : Finset (Fin (n.choose 2)), hasTri E →
      (C.wires (inp E)).getD (2 * n.choose 2 + j.1) false = true)
  have hComp_card : CompOrG.card ≤ r := Finset.card_filter_le _ _

  have hcov_notTri : ∀ E : Finset (Fin (n.choose 2)), ¬ hasTri E →
      ∃ j ∈ CompOrG, (C.wires (inp E)).getD (2 * n.choose 2 + j.1) false = false := by
    intro E hE
    have hout_false : (C.wires (inp E)).getD (2 * n.choose 2 + jout) false = false := by
      rw [← hout_eq]
      exact Bool.eq_false_iff.mpr (fun ht => hE ((hspec E).mp ht))
    have hall_lt : ∀ u ∈ C.gates[jout].inputs, u < 2 * n.choose 2 + jout := by
      intro u hu
      by_contra hge
      push_neg at hge
      have h1 : (C.wires (inp (n := n) Finset.univ)).getD (2 * n.choose 2 + jout) false = true := by
        rw [← hout_eq]; exact (hspec Finset.univ).mpr (exists_tri_univ (by omega))
      rw [← inp_length (n := n) Finset.univ, evalGates_gate_val C (inp (n := n) Finset.univ) jout hjout_lt, hgout_op] at h1
      simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq, inp_length] at h1
      have h2 := h1 _ ⟨u, hu, rfl⟩
      simp [show ¬ u < 2 * n.choose 2 + jout by omega] at h2
    rw [← inp_length E, evalGates_gate_val C (inp E) jout hjout_lt, hgout_op] at hout_false
    simp only [GateOp.eval, inp_length] at hout_false
    have hnotall : ¬ (C.gates[jout].inputs.map (fun i => if i < 2 * n.choose 2 + jout then (C.wires (inp E)).getD i false else false)).all id = true := by
      rw [hout_false]; exact Bool.false_ne_true
    rw [List.all_eq_true] at hnotall
    push_neg at hnotall
    rcases hnotall with ⟨b, hb_mem, hb_ne⟩
    rcases List.mem_map.mp hb_mem with ⟨u, hu_mem, rfl⟩
    have hult := hall_lt u hu_mem
    simp only [hult, ↓reduceIte, id_eq] at hb_ne
    have hu_false : (C.wires (inp E)).getD u false = false := Bool.eq_false_iff.mpr hb_ne
    have hdu := depth_input_lt C (2 * n.choose 2) jout u hjout_lt hu_mem hult
    have hucomp : ∀ E' : Finset (Fin (n.choose 2)), hasTri E' → (C.wires (inp E')).getD u false = true := by
      intro E' hE'
      have h1 : (C.wires (inp E')).getD (2 * n.choose 2 + jout) false = true := by
        rw [← hout_eq]; exact (hspec E').mpr hE'
      rw [← inp_length E', evalGates_gate_val C (inp E') jout hjout_lt, hgout_op] at h1
      simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq, inp_length] at h1
      have h2 := h1 _ ⟨u, hu_mem, rfl⟩
      simpa [hult] using h2
    rcases complete_depth2_has_or_gate C (by omega) hAO u (by omega) hucomp (by omega) E hu_false with
      ⟨j, hjop, hjd, hjcomp, hjfalse⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjop, hjd⟩, hjcomp⟩, hjfalse⟩

  let trisIn (T : Term n) : Finset (Finset (Fin n)) :=
    (allTris n).filter (fun S => triToEdges S ⊆ T.pos)
  let badTris : Finset (Finset (Fin n)) :=
    (allAnd1Terms (n := n) C).biUnion (fun T => if (trisIn T).card = 1 then trisIn T else ∅)
  have hbad_card : badTris.card ≤ t := by
    calc badTris.card
        ≤ ∑ T ∈ allAnd1Terms (n := n) C, (if (trisIn T).card = 1 then trisIn T else ∅).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _T ∈ allAnd1Terms (n := n) C, 1 := Finset.sum_le_sum (fun T _ => by split_ifs with h <;> simp [h])
      _ = (allAnd1Terms (n := n) C).card := by simp
      _ ≤ t := hallAnd1_card
  let GoodTris : Finset (Finset (Fin n)) := allTris n \ badTris
  have hGood_card : n.choose 3 < 2 * GoodTris.card := by
    have h1 : n.choose 3 ≤ GoodTris.card + badTris.card := by
      have hsub : allTris n ⊆ GoodTris ∪ badTris := by
        intro S hS
        by_cases hb : S ∈ badTris
        · exact Finset.mem_union_right _ hb
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hS, hb⟩)
      rw [← allTris_card n]
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    omega

  let k := n / 19
  have hk18 : 18 * k < n := by dsimp [k]; omega
  rcases exists_disjoint_tris (by omega) hk18 GoodTris Finset.sdiff_subset hGood_card with ⟨Δ, hΔG, hΔdisj⟩
  let P : Fin k → TriParam n := fun a =>
    mkTriParam (Δ a) (Finset.mem_powersetCard.mp (Finset.sdiff_subset (hΔG a))).2
  have hP_S : ∀ a : Fin k, (P a).S = Δ a := fun a => rfl
  have hP_disj : ∀ a b, a ≠ b → Disjoint (P a).S (P b).S := hΔdisj

  let m := Nat.log 2 n
  have hm25 : 25 ≤ m := Nat.le_log_of_pow_le (by omega) hn
  let L := 4 * m
  let w := 11 * m
  have hw1 : 1 ≤ w := by dsimp [w]; omega
  have hLw : L ≤ w := by dsimp [L, w]; omega

  let unionEdges : Finset (Fin (n.choose 2)) :=
    (Finset.univ : Finset (Fin k)).biUnion (fun a => triToEdges (P a).S)
  let termBox (T : Term n) : Box k := fun a =>
    (Finset.univ : Finset (Fin 3)).filter (fun v =>
      (∀ u : Fin 3, (P a).e u ∈ T.pos → v ≠ u) ∧
      (∀ u : Fin 3, (P a).e u ∈ T.neg → v = u))
  have htermBox_iff : ∀ (T : Term n), T.pos ⊆ unionEdges →
      ∀ c : Fin k → Fin 3, T.eval (Hgraph P c) ↔ memBox (termBox T) c := by
    intro T hTsub c
    constructor
    · rintro ⟨hP, hN⟩ a
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro u hu
        exact ((triEdge_mem_Hgraph_iff P hP_disj c a u).mp (hP _ hu)).symm
      · intro u hu
        by_contra hne
        exact hN _ hu ((triEdge_mem_Hgraph_iff P hP_disj c a u).mpr (Ne.symm hne))
    · intro hmem
      constructor
      · intro ed hed
        have hedU := hTsub hed
        rcases Finset.mem_biUnion.mp hedU with ⟨a, _, hedA⟩
        rw [(P a).edges_eq] at hedA
        have hma := Finset.mem_filter.mp (hmem a)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hedA
        rcases hedA with rfl | rfl | rfl
        · exact (triEdge_mem_Hgraph_iff P hP_disj c a 0).mpr (hma.2.1 0 hed).symm
        · exact (triEdge_mem_Hgraph_iff P hP_disj c a 1).mpr (hma.2.1 1 hed).symm
        · exact (triEdge_mem_Hgraph_iff P hP_disj c a 2).mpr (hma.2.1 2 hed).symm
      · intro ed hed hedH
        rcases (mem_Hgraph_iff P c ed).mp hedH with ⟨a, u, hne, rfl⟩
        have hma := (Finset.mem_filter.mp (hmem a)).2.2 u hed
        exact hne hma.symm

  let wideBoxes : Finset (Box k) :=
    ((allAnd1Terms (n := n) C).filter (fun T =>
      T.pos ⊆ unionEdges ∧ (∀ a, (termBox T a).Nonempty) ∧ w < (boxSupp (termBox T)).card)).image termBox
  have hwide_card : wideBoxes.card ≤ t :=
    le_trans Finset.card_image_le (le_trans (Finset.card_filter_le _ _) hallAnd1_card)
  let BadWide : Finset (Finset (Fin k) × (Fin k → Fin 3)) :=
    (Restr k L).filter (fun p => ∃ B ∈ wideBoxes, survives B p.1 p.2)
  have hBadWide_le : 3 ^ (w - L) * BadWide.card ≤ t * 2 ^ (w - L) * (Restr k L).card := by
    have hsub : BadWide ⊆ wideBoxes.biUnion (fun B => (Restr k L).filter (fun p => survives B p.1 p.2)) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpR, B, hBw, hsurv⟩
      exact Finset.mem_biUnion.mpr ⟨B, hBw, Finset.mem_filter.mpr ⟨hpR, hsurv⟩⟩
    calc 3 ^ (w - L) * BadWide.card
        ≤ 3 ^ (w - L) * (wideBoxes.biUnion (fun B => (Restr k L).filter (fun p => survives B p.1 p.2))).card :=
          Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
      _ ≤ 3 ^ (w - L) * ∑ B ∈ wideBoxes, ((Restr k L).filter (fun p => survives B p.1 p.2)).card :=
          Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ B ∈ wideBoxes, 3 ^ (w - L) * ((Restr k L).filter (fun p => survives B p.1 p.2)).card :=
          Finset.mul_sum ..
      _ ≤ ∑ _B ∈ wideBoxes, 2 ^ (w - L) * (Restr k L).card := by
          apply Finset.sum_le_sum
          intro B hB
          rcases Finset.mem_image.mp hB with ⟨T, hT, rfl⟩
          exact wide_box_restrict_card (termBox T) hLw (Finset.mem_filter.mp hT).2.2.2
      _ = wideBoxes.card * (2 ^ (w - L) * (Restr k L).card) := by simp
      _ ≤ t * (2 ^ (w - L) * (Restr k L).card) := Nat.mul_le_mul_right _ hwide_card
      _ = t * 2 ^ (w - L) * (Restr k L).card := by ring

  let BadGate (j : Fin C.gates.length) : Finset (Finset (Fin k) × (Fin k → Fin 3)) :=
    (Restr k L).filter (fun p =>
      (∀ B ∈ wideBoxes, ¬ survives B p.1 p.2) ∧
      ∃ c0 : Fin k → Fin 3, (∀ a ∉ p.1, c0 a = p.2 a) ∧
        (C.wires (inp (Hgraph P c0))).getD (2 * n.choose 2 + j.1) false = false)
  have hBadGate_le : ∀ j ∈ CompOrG, (BadGate j).card ≤ 3 ^ k * (6 * w) ^ L := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjOr, hjcomp⟩
    rcases Finset.mem_filter.mp hjOr with ⟨_, hjop, hjd⟩
    rcases depth2_or_extract (n := n) C hAO j.1 j.2 hjop hjd with ⟨F, hFsub, hFeval⟩
    let Sset (c : Fin k → Fin 3) : Prop := ¬ F.eval (Hgraph P c)
    have hS_iff : ∀ c, ((C.wires (inp (Hgraph P c))).getD (2 * n.choose 2 + j.1) false = false) ↔ Sset c := by
      intro c
      rw [Bool.eq_false_iff]
      exact not_congr (hFeval (Hgraph P c))

    have hno_line : ∀ (c : Fin k → Fin 3) (a : Fin k), ∃ v : Fin 3, F.eval (Hgraph P (Function.update c a v)) := by
      intro c a
      by_contra hall
      push_neg at hall
      let Hstar := Hgraph P c ∪ triToEdges (P a).S
      have hHstar_tri : hasTri Hstar := by
        rcases hasTri_triToEdges (P a).card_eq with ⟨S, hSc, hS⟩
        exact ⟨S, hSc, fun x hx y hy hxy => ⟨hxy, Finset.mem_union_right _ (hS x hx y hy hxy).2⟩⟩
      have hFstar : F.eval Hstar := (hFeval Hstar).mp (hjcomp Hstar hHstar_tri)
      rcases hFstar with ⟨ed, hedP, hedH⟩ | ⟨ed, hedN, hedH⟩ | ⟨T, hTF, hTstar⟩
      ·
        have hexv : ∃ v : Fin 3, ed ≠ (P a).e v := by
          by_cases h0 : ed = (P a).e 0
          · exact ⟨1, fun h1 => by have := (P a).inj (h0.symm.trans h1); simp at this⟩
          · exact ⟨0, h0⟩
        rcases hexv with ⟨v, hv⟩
        have hed_in : ed ∈ Hgraph P (Function.update c a v) := by
          rw [Hgraph_update_eq_erase P hP_disj c a v]
          exact Finset.mem_erase.mpr ⟨hv, hedH⟩
        exact hall v (Or.inl ⟨ed, hedP, hed_in⟩)
      ·
        have hed_not : ed ∉ Hgraph P (Function.update c a 0) := by
          rw [Hgraph_update_eq_erase P hP_disj c a 0]
          intro hmem; exact hedH (Finset.mem_of_mem_erase hmem)
        exact hall 0 (Or.inr (Or.inl ⟨ed, hedN, hed_not⟩))
      ·
        have htri_sub : triToEdges (P a).S ⊆ T.pos := by
          have hall_v : ∀ v : Fin 3, (P a).e v ∈ T.pos := by
            intro v
            by_contra hnot
            apply hall v
            refine Or.inr (Or.inr ⟨T, hTF, ?_, ?_⟩)
            · intro ed hed
              rw [Hgraph_update_eq_erase P hP_disj c a v]
              refine Finset.mem_erase.mpr ⟨fun heq => hnot (heq ▸ hed), hTstar.1 ed hed⟩
            · intro ed hed hmem
              rw [Hgraph_update_eq_erase P hP_disj c a v] at hmem
              exact hTstar.2 ed hed (Finset.mem_of_mem_erase hmem)
          rw [(P a).edges_eq]
          intro ed hed
          simp only [Finset.mem_insert, Finset.mem_singleton] at hed
          rcases hed with rfl | rfl | rfl
          · exact hall_v 0
          · exact hall_v 1
          · exact hall_v 2
        have htris_eq : trisIn T = {(P a).S} := by
          ext S
          simp only [trisIn, Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hSall, hSsub⟩
            exact unique_tri_in_Hgraph_union P hP_disj c a S hSall (Finset.Subset.trans hSsub hTstar.1)
          · rintro rfl
            exact ⟨Finset.sdiff_subset (hΔG a), htri_sub⟩
        have hbad_mem : (P a).S ∈ badTris := by
          refine Finset.mem_biUnion.mpr ⟨T, hFsub hTF, ?_⟩
          rw [htris_eq]; simp
        exact (Finset.mem_sdiff.mp (hΔG a)).2 hbad_mem

    by_cases htriv : (∃ ed ∈ F.neg, ed ∉ unionEdges) ∨
        (∃ T ∈ F.terms, T.pos ⊆ unionEdges ∧ ∀ a : Fin k, termBox T a = Finset.univ)
    · have hemp : BadGate j = ∅ := by
        ext p
        simp only [BadGate, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        rintro _ _ ⟨c0, _, hc0f⟩
        rw [hS_iff c0] at hc0f
        apply hc0f
        rcases htriv with ⟨ed, hedN, hedU⟩ | ⟨T, hTF, hTsub, hTuniv⟩
        · refine Or.inr (Or.inl ⟨ed, hedN, fun hm => ?_⟩)
          rcases (mem_Hgraph_iff P c0 ed).mp hm with ⟨a, u, _, rfl⟩
          apply hedU
          refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, ?_⟩
          rw [(P a).edges_eq]; fin_cases u <;> simp
        · refine Or.inr (Or.inr ⟨T, hTF, (htermBox_iff T hTsub c0).mpr (fun a => by rw [hTuniv a]; exact Finset.mem_univ _)⟩)
      rw [hemp]; simp
    · push_neg at htriv

      let litPosBoxes : Finset (Box k) :=
        ((Finset.univ : Finset (Fin k × Fin 3)).filter (fun au => (P au.1).e au.2 ∈ F.pos)).image
          (fun au => fun b => if b = au.1 then Finset.univ.erase au.2 else Finset.univ)
      let litNegBoxes : Finset (Box k) :=
        ((Finset.univ : Finset (Fin k × Fin 3)).filter (fun au => (P au.1).e au.2 ∈ F.neg)).image
          (fun au => fun b => if b = au.1 then {au.2} else Finset.univ)
      let narrowTermBoxes : Finset (Box k) :=
        (F.terms.filter (fun T =>
          T.pos ⊆ unionEdges ∧ (∀ a, (termBox T a).Nonempty) ∧ (boxSupp (termBox T)).card ≤ w)).image termBox
      let narrowSet : Finset (Box k) := litPosBoxes ∪ litNegBoxes ∪ narrowTermBoxes
      let Bs : List (Box k) := narrowSet.toList
      have hBne : ∀ B ∈ Bs, ∀ a : Fin k, (B a).Nonempty := by
        intro B hB a
        have hB' : B ∈ narrowSet := Finset.mem_toList.mp hB
        rcases Finset.mem_union.mp hB' with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨⟨b, u⟩, _, rfl⟩
            dsimp only
            split_ifs
            · apply Finset.card_pos.mp; rw [Finset.card_erase_of_mem (Finset.mem_univ u)]; simp
            · exact Finset.univ_nonempty
          · rcases Finset.mem_image.mp h2 with ⟨⟨b, u⟩, _, rfl⟩
            dsimp only
            split_ifs
            · exact Finset.singleton_nonempty u
            · exact Finset.univ_nonempty
        · rcases Finset.mem_image.mp h3 with ⟨T, hT, rfl⟩
          exact (Finset.mem_filter.mp hT).2.2.1 a
      have hBw : ∀ B ∈ Bs, (boxSupp B).card ≤ w := by
        intro B hB
        have hB' : B ∈ narrowSet := Finset.mem_toList.mp hB
        rcases Finset.mem_union.mp hB' with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨⟨b, u⟩, _, rfl⟩
            have hsub : boxSupp (fun x => if x = b then Finset.univ.erase u else Finset.univ) ⊆ {b} := by
              intro x hx
              have hne := (Finset.mem_filter.mp hx).2
              by_contra hxb
              have hxb' : x ≠ b := Finset.notMem_singleton.mp hxb
              simp [hxb'] at hne
            exact le_trans (Finset.card_le_card hsub) (by simpa using hw1)
          · rcases Finset.mem_image.mp h2 with ⟨⟨b, u⟩, _, rfl⟩
            have hsub : boxSupp (fun x => if x = b then {u} else Finset.univ) ⊆ {b} := by
              intro x hx
              have hne := (Finset.mem_filter.mp hx).2
              by_contra hxb
              have hxb' : x ≠ b := Finset.notMem_singleton.mp hxb
              simp [hxb'] at hne
            exact le_trans (Finset.card_le_card hsub) (by simpa using hw1)
        · rcases Finset.mem_image.mp h3 with ⟨T, hT, rfl⟩
          exact (Finset.mem_filter.mp hT).2.2.2
      have hBs_sound : ∀ B ∈ Bs, ∀ c : Fin k → Fin 3, memBox B c → F.eval (Hgraph P c) := by
        intro B hB c hc
        have hB' : B ∈ narrowSet := Finset.mem_toList.mp hB
        rcases Finset.mem_union.mp hB' with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨⟨b, u⟩, hbu, rfl⟩
            have hmemP : (P b).e u ∈ F.pos := (Finset.mem_filter.mp hbu).2
            have hcb : c b ∈ Finset.univ.erase u := by simpa using hc b
            have hne : u ≠ c b := (Finset.mem_erase.mp hcb).1.symm
            exact Or.inl ⟨(P b).e u, hmemP, (triEdge_mem_Hgraph_iff P hP_disj c b u).mpr hne⟩
          · rcases Finset.mem_image.mp h2 with ⟨⟨b, u⟩, hbu, rfl⟩
            have hmemN : (P b).e u ∈ F.neg := (Finset.mem_filter.mp hbu).2
            have hcb : c b = u := by simpa using hc b
            exact Or.inr (Or.inl ⟨(P b).e u, hmemN, fun hm => (triEdge_mem_Hgraph_iff P hP_disj c b u).mp hm hcb.symm⟩)
        · rcases Finset.mem_image.mp h3 with ⟨T, hT, rfl⟩
          rcases Finset.mem_filter.mp hT with ⟨hTF, hTsub, _, _⟩
          exact Or.inr (Or.inr ⟨T, hTF, (htermBox_iff T hTsub c).mpr hc⟩)
      have hF_to_box : ∀ c : Fin k → Fin 3, F.eval (Hgraph P c) →
          (∃ B ∈ Bs, memBox B c) ∨ (∃ B ∈ wideBoxes, memBox B c) := by
        intro c hFc
        rcases hFc with ⟨ed, hedP, hedH⟩ | ⟨ed, hedN, hedH⟩ | ⟨T, hTF, hTc⟩
        · rcases (mem_Hgraph_iff P c ed).mp hedH with ⟨b, u, hne, rfl⟩
          left
          refine ⟨fun x => if x = b then Finset.univ.erase u else Finset.univ, ?_, ?_⟩
          · rw [show Bs = narrowSet.toList from rfl, Finset.mem_toList]
            apply Finset.mem_union_left
            apply Finset.mem_union_left
            exact Finset.mem_image.mpr ⟨(b, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hedP⟩, rfl⟩
          · intro x
            by_cases hxb : x = b
            · subst hxb; simp [hne.symm]
            · simp [hxb]
        · have hedU : ed ∈ unionEdges := htriv.1 ed hedN
          rcases Finset.mem_biUnion.mp hedU with ⟨b, _, hedB⟩
          rw [(P b).edges_eq] at hedB
          have hexu : ∃ u : Fin 3, (P b).e u = ed := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hedB
            rcases hedB with rfl | rfl | rfl
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
          rcases hexu with ⟨u, rfl⟩
          have hcb : c b = u := by
            by_contra hne
            exact hedH ((triEdge_mem_Hgraph_iff P hP_disj c b u).mpr (Ne.symm hne))
          left
          refine ⟨fun x => if x = b then {u} else Finset.univ, ?_, ?_⟩
          · rw [show Bs = narrowSet.toList from rfl, Finset.mem_toList]
            apply Finset.mem_union_left
            apply Finset.mem_union_right
            exact Finset.mem_image.mpr ⟨(b, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hedN⟩, rfl⟩
          · intro x
            by_cases hxb : x = b
            · subst hxb; simp [hcb]
            · simp [hxb]
        · have hTsub : T.pos ⊆ unionEdges := by
            intro ed hed
            rcases (mem_Hgraph_iff P c ed).mp (hTc.1 ed hed) with ⟨b, u, _, rfl⟩
            refine Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, ?_⟩
            rw [(P b).edges_eq]; fin_cases u <;> simp
          have hmemB : memBox (termBox T) c := (htermBox_iff T hTsub c).mp hTc
          have hneB : ∀ a : Fin k, (termBox T a).Nonempty := fun a => ⟨c a, hmemB a⟩
          by_cases hwideB : w < (boxSupp (termBox T)).card
          · right
            refine ⟨termBox T, Finset.mem_image.mpr ⟨T, Finset.mem_filter.mpr ⟨hFsub hTF, hTsub, hneB, hwideB⟩, rfl⟩, hmemB⟩
          · left
            refine ⟨termBox T, ?_, hmemB⟩
            rw [show Bs = narrowSet.toList from rfl, Finset.mem_toList]
            apply Finset.mem_union_right
            exact Finset.mem_image.mpr ⟨T, Finset.mem_filter.mpr ⟨hTF, hTsub, hneB, by omega⟩, rfl⟩
      let GoodR (J : Finset (Fin k)) (α : Fin k → Fin 3) : Prop :=
        (∀ B ∈ wideBoxes, ¬ survives B J α) ∧
        ∃ c0 : Fin k → Fin 3, (∀ a ∉ J, c0 a = α a) ∧ Sset c0
      have hhered : ∀ J α K (c0 : Fin k → Fin 3), K ⊆ J → (∀ a ∉ J, c0 a = α a) →
          (∀ B ∈ Bs, ¬ memBox B c0) → GoodR J α →
          GoodR (J \ K) (fun a => if a ∈ J \ K then 0 else if a ∈ K then c0 a else α a) := by
        intro J α K c0 hKJ hc0_ext hc0_av ⟨hnoW, _⟩
        constructor
        · intro B hBw hsurv
          apply hnoW B hBw
          intro a haJ
          have haK : a ∉ K := fun h => haJ (hKJ h)
          have haJ' : a ∉ J \ K := fun h => haJ (Finset.sdiff_subset h)
          have := hsurv a haJ'
          simpa [haJ', haK] using this
        · refine ⟨c0, ?_, ?_⟩
          · intro a haJ'
            by_cases haK : a ∈ K
            · simp [haJ', haK]
            · have haJ : a ∉ J := fun h => haJ' (Finset.mem_sdiff.mpr ⟨h, haK⟩)
              simp [haJ', haK, hc0_ext a haJ]
          · intro hFc0
            rcases hF_to_box c0 hFc0 with ⟨B, hB, hmem⟩ | ⟨B, hBw, hmem⟩
            · exact hc0_av B hB hmem
            · apply hnoW B hBw
              intro a haJ
              rw [← hc0_ext a haJ]; exact hmem a
      have hex_narrow : ∀ J α, J.Nonempty → GoodR J α → ∃ B ∈ Bs, survives B J α := by
        intro J α ⟨a, haJ⟩ ⟨hnoW, c0, hc0_ext, _⟩
        rcases hno_line c0 a with ⟨v, hFv⟩
        rcases hF_to_box (Function.update c0 a v) hFv with ⟨B, hB, hmem⟩ | ⟨B, hBw, hmem⟩
        · refine ⟨B, hB, fun b hbJ => ?_⟩
          have hba : b ≠ a := fun h => hbJ (h ▸ haJ)
          have := hmem b
          rwa [Function.update_of_ne hba, hc0_ext b hbJ] at this
        · exfalso
          apply hnoW B hBw
          intro b hbJ
          have hba : b ≠ a := fun h => hbJ (h ▸ haJ)
          have := hmem b
          rwa [Function.update_of_ne hba, hc0_ext b hbJ] at this
      have havoid : ∀ J α, GoodR J α →
          ∃ c0 : Fin k → Fin 3, (∀ a ∉ J, c0 a = α a) ∧ (∀ B ∈ Bs, ¬ memBox B c0) := by
        intro J α ⟨_, c0, hc0_ext, hc0S⟩
        exact ⟨c0, hc0_ext, fun B hB hmem => hc0S (hBs_sound B hB c0 hmem)⟩
      have hgate_eq : BadGate j = (Restr k L).filter (fun p => GoodR p.1 p.2) := by
        ext p
        simp only [BadGate, GoodR, Finset.mem_filter, hS_iff]
      rw [hgate_eq]
      convert razborov_narrow_card (L := L) hw1 Bs hBne hBw GoodR hhered hex_narrow havoid

  have hcov_R : Restr k L ⊆ BadWide ∪ CompOrG.biUnion BadGate := by
    intro p hpR
    by_cases hw_p : p ∈ BadWide
    · exact Finset.mem_union_left _ hw_p
    · apply Finset.mem_union_right
      have hnoW : ∀ B ∈ wideBoxes, ¬ survives B p.1 p.2 := by
        intro B hBw hsurv
        exact hw_p (Finset.mem_filter.mpr ⟨hpR, B, hBw, hsurv⟩)

      rcases hcov_notTri (Hgraph P p.2) (not_hasTri_Hgraph P hP_disj p.2) with ⟨j, hjC, hjf⟩
      exact Finset.mem_biUnion.mpr ⟨j, hjC, Finset.mem_filter.mpr ⟨hpR, hnoW, p.2, fun _ _ => rfl, hjf⟩⟩
  have hR_le : (Restr k L).card ≤ BadWide.card + r * (3 ^ k * (6 * w) ^ L) := by
    calc (Restr k L).card
        ≤ (BadWide ∪ CompOrG.biUnion BadGate).card := Finset.card_le_card hcov_R
      _ ≤ BadWide.card + (CompOrG.biUnion BadGate).card := Finset.card_union_le _ _
      _ ≤ BadWide.card + ∑ j ∈ CompOrG, (BadGate j).card := Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ BadWide.card + ∑ _j ∈ CompOrG, (3 ^ k * (6 * w) ^ L) :=
          Nat.add_le_add_left (Finset.sum_le_sum hBadGate_le) _
      _ = BadWide.card + CompOrG.card * (3 ^ k * (6 * w) ^ L) := by simp
      _ ≤ BadWide.card + r * (3 ^ k * (6 * w) ^ L) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hComp_card) _
  exact numeric_contradiction hn (by omega) (Restr_card k L) hBadWide_le hR_le

end PEqualNP.Outside.L_clb_788_aux

theorem PEqualNP.Outside.L_clb_788 : ∃ n0 : ℕ, ∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), n0 ≤ n →
  (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
  C.depth (2 * n.choose 2) ≤ 3 →
  (2 * n.choose 2 ≤ C.output ∧ ∃ g : PEqualNP.CircuitLowerBounds.Gate, C.gates[C.output - 2 * n.choose 2]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.and) →
  (∀ x : List Bool, x.length = n.choose 2 →
    (C.eval (x ++ x.map (fun b => !b)) = true ↔
      ∃ S : Finset (Fin n), S.card = 3 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
  n.choose 3 ≤ 2 * C.size := by
  refine ⟨2 ^ 25, fun n C hn hAO hdepth hout hspec => ?_⟩
  apply PEqualNP.Outside.L_clb_788_aux.main_bound C hn hAO hdepth hout
  intro E
  rw [PEqualNP.Outside.L_clb_788_aux.hasTri_iff_list]
  exact hspec (PEqualNP.Outside.L_clb_788_aux.graphList E) (PEqualNP.Outside.L_clb_788_aux.graphList_length E)
