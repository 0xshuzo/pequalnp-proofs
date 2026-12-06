import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_257

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

private def A257 (u v : Fin 5) : Bool :=
  (15153184 : ℕ).testBit (5 * u.val + v.val)

private def wit257 : Circuit :=
  { gates :=
      [ { op := GateOp.or, inputs := [0, 9] }
      , { op := GateOp.or, inputs := [1, 5] }
      , { op := GateOp.or, inputs := [10, 11] }
      , { op := GateOp.not, inputs := [12] }
      , { op := GateOp.and, inputs := [1, 5] }
      , { op := GateOp.or, inputs := [13, 14] } ]
    output := 15 }

private lemma wit257_fan : FanInTwo wit257 := by
  intro g hg
  simp only [wit257, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma wit257_rep : Represents A257 wit257 := by
  decide

private def isNot : GateOp → Bool
  | GateOp.not => true
  | _ => false

private lemma isNot_eq_true (op : GateOp) : isNot op = true ↔ op = GateOp.not := by
  cases op <;> simp [isNot]

private def effInputs (g : Gate) : List ℕ :=
  if isNot g.op then g.inputs.take 1 else g.inputs

private lemma effInputs_eval (g : Gate) (f : ℕ → Bool) :
    g.op.eval (g.inputs.map f) = g.op.eval ((effInputs g).map f) := by
  unfold effInputs
  cases h : g.op with
  | not =>
    simp only [isNot, ↓reduceIte, GateOp.eval]
    cases g.inputs <;> rfl
  | and => rfl
  | or => rfl
  | mod _ => rfl
  | maj => rfl

private lemma effInputs_len_le {C : Circuit} (hF : FanInTwo C) {j : ℕ} (hj : j < C.gates.length) :
    (effInputs (C.gates.getD j ⟨GateOp.or, []⟩)).length ≤
      if isNot (C.gates.getD j ⟨GateOp.or, []⟩).op = true then 1 else 2 := by
  have hg_mem : C.gates.getD j ⟨GateOp.or, []⟩ ∈ C.gates := by
    rw [List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj
  have hfg := hF _ hg_mem
  unfold effInputs
  split_ifs with hnot
  · simp only [List.length_take]; omega
  · exact hfg.2

private def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

private lemma wiresFrom_length (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [wiresFrom]
  | cons g tl ih =>
    simp only [wiresFrom, List.foldl_cons] at ih ⊢
    rw [ih, List.length_append, List.length_singleton, List.length_cons]
    omega

private lemma wiresFrom_append (gs1 gs2 : List Gate) (w : List Bool) :
    wiresFrom (gs1 ++ gs2) w = wiresFrom gs2 (wiresFrom gs1 w) := by
  simp only [wiresFrom, List.foldl_append]

private lemma wiresFrom_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g tl ih =>
    simp only [wiresFrom, List.foldl_cons] at ih ⊢
    have hlt : i < (w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]).length := by
      rw [List.length_append, List.length_singleton]; omega
    rw [ih _ hlt]
    rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hi]
    exact List.getElem_append_left hi

private lemma circuit_wires_getD_input (C : Circuit) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (C.wires x).getD i false = x.getD i false :=
  wiresFrom_getD_lt C.gates x i hi

private lemma circuit_wires_getD_gate (C : Circuit) (x : List Bool) (hx : x.length = 10)
    (j : ℕ) (hj : j < C.gates.length) :
    (C.wires x).getD (10 + j) false =
      (C.gates.getD j ⟨GateOp.or, []⟩).op.eval
        ((effInputs (C.gates.getD j ⟨GateOp.or, []⟩)).map
          (fun u => if u < 10 + j then (C.wires x).getD u false else false)) := by
  have hsplit : C.gates = C.gates.take j ++ C.gates[j] :: C.gates.drop (j + 1) := by
    have h1 := (List.take_append_drop j C.gates).symm
    have h2 : C.gates.drop j = C.gates[j] :: C.gates.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [h2] at h1
    exact h1
  have hlen_take : (C.gates.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj)
  let wj := wiresFrom (C.gates.take j) x
  have hwj_len : wj.length = 10 + j := by
    rw [wiresFrom_length, hx, hlen_take]
  have hcw : C.wires x = wiresFrom (C.gates.drop (j + 1))
      (wj ++ [C.gates[j].op.eval (C.gates[j].inputs.map fun u => wj.getD u false)]) := by
    change wiresFrom C.gates x = _
    conv_lhs => rw [hsplit]
    rw [wiresFrom_append]
    rfl
  have hlt1 : 10 + j < (wj ++ [C.gates[j].op.eval (C.gates[j].inputs.map fun u => wj.getD u false)]).length := by
    rw [List.length_append, List.length_singleton, hwj_len]; omega
  have hget : (C.wires x).getD (10 + j) false =
      C.gates[j].op.eval (C.gates[j].inputs.map fun u => wj.getD u false) := by
    rw [hcw, wiresFrom_getD_lt _ _ _ hlt1, List.getD_eq_getElem _ _ hlt1]
    simp [hwj_len]
  have hwj_eq : ∀ u : ℕ, wj.getD u false = if u < 10 + j then (C.wires x).getD u false else false := by
    intro u
    split_ifs with hu
    · have hu' : u < wj.length := by omega
      have hcw2 : C.wires x = wiresFrom (C.gates.drop j) wj := by
        change wiresFrom C.gates x = _
        conv_lhs => rw [← List.take_append_drop j C.gates]
        rw [wiresFrom_append]
      rw [hcw2, wiresFrom_getD_lt _ _ _ hu']
    · rw [List.getD_eq_default _ _ (by omega)]
  rw [hget, List.getD_eq_getElem _ _ hj, effInputs_eval]
  congr 1
  refine List.map_congr_left fun u _ => hwj_eq u

private def gateDeps (C : Circuit) (j : ℕ) : List ℕ :=
  (effInputs (C.gates.getD j ⟨GateOp.or, []⟩)).filter (· < 10 + j)

private def reachDown (C : Circuit) (root : ℕ) : ℕ → Finset ℕ
  | 0 => {root}
  | k + 1 =>
    let S := reachDown C root k
    let j := C.gates.length - 1 - k
    if 10 + j ∈ S ∧ j < C.gates.length then S ∪ (gateDeps C j).toFinset else S

private lemma reachDown_mono (C : Circuit) (root : ℕ) :
    ∀ k : ℕ, reachDown C root k ⊆ reachDown C root (k + 1) := by
  intro k
  dsimp only [reachDown]
  split_ifs
  · exact Finset.subset_union_left
  · exact Finset.Subset.rfl

private lemma reachDown_le (C : Circuit) (root : ℕ) {k1 k2 : ℕ} (h : k1 ≤ k2) :
    reachDown C root k1 ⊆ reachDown C root k2 := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans (reachDown_mono C root _)

private lemma reachDown_top_mem (C : Circuit) (root k : ℕ) :
    root ∈ reachDown C root k :=
  reachDown_le C root (Nat.zero_le k) (Finset.mem_singleton_self root)

private lemma reachDown_stable_above (C : Circuit) (root : ℕ) :
    ∀ (k : ℕ) (w : ℕ), 10 + (C.gates.length - 1 - k) ≤ w →
      (w ∈ reachDown C root (k + 1) ↔ w ∈ reachDown C root k) := by
  intro k w hw
  dsimp only [reachDown]
  split_ifs with hc
  · simp only [Finset.mem_union, List.mem_toFinset]
    constructor
    · rintro (h | h)
      · exact h
      · have hlt : w < 10 + (C.gates.length - 1 - k) := by
          simp only [gateDeps, List.mem_filter, decide_eq_true_eq] at h
          exact h.2
        omega
    · exact Or.inl
  · rfl

private lemma reachDown_stable_from (C : Circuit) (root : ℕ) (k0 k : ℕ) (w : ℕ)
    (hk : k0 ≤ k) (hw : 10 + (C.gates.length - 1 - k0) ≤ w) :
    w ∈ reachDown C root k ↔ w ∈ reachDown C root k0 := by
  induction k with
  | zero =>
    have : k0 = 0 := by omega
    subst this; rfl
  | succ m ih =>
    by_cases hkm : k0 ≤ m
    · have hwm : 10 + (C.gates.length - 1 - m) ≤ w := by omega
      rw [reachDown_stable_above C root m w hwm, ih hkm]
    · have : k0 = m + 1 := by omega
      subst this; rfl

private def reach (C : Circuit) (root : ℕ) : Finset ℕ :=
  reachDown C root C.gates.length

private lemma reach_closed (C : Circuit) (root j u : ℕ)
    (hj : j < C.gates.length) (hmem : 10 + j ∈ reach C root) (hu : u ∈ gateDeps C j) :
    u ∈ reach C root := by
  let k := C.gates.length - 1 - j
  have hk_le : k + 1 ≤ C.gates.length := by omega
  have hjeq : C.gates.length - 1 - k = j := by omega
  have hin_k : 10 + j ∈ reachDown C root k := by
    have hst := reachDown_stable_from C root k C.gates.length (10 + j) (by omega) (by omega)
    exact hst.mp hmem
  have hin_k1 : u ∈ reachDown C root (k + 1) := by
    dsimp only [reachDown]
    rw [hjeq]
    simp only [hin_k, hj, and_self, ↓reduceIte, Finset.mem_union, List.mem_toFinset]
    exact Or.inr hu
  exact reachDown_le C root hk_le hin_k1

private lemma reach_parent (C : Circuit) (root w : ℕ)
    (hw : w ∈ reach C root) (hne : w ≠ root) :
    ∃ j < C.gates.length, 10 + j ∈ reach C root ∧ w ∈ gateDeps C j := by
  have hgen : ∀ k : ℕ, k ≤ C.gates.length → w ∈ reachDown C root k → w ≠ root →
      ∃ j < C.gates.length, 10 + j ∈ reach C root ∧ w ∈ gateDeps C j := by
    intro k
    induction k with
    | zero =>
      intro _ hm hne'
      exact absurd (Finset.mem_singleton.mp hm) hne'
    | succ k ih =>
      intro hk hm hne'
      dsimp only [reachDown] at hm
      split_ifs at hm with hc
      · rcases Finset.mem_union.mp hm with h1 | h2
        · exact ih (by omega) h1 hne'
        · refine ⟨C.gates.length - 1 - k, hc.2, ?_, List.mem_toFinset.mp h2⟩
          exact reachDown_le C root (by omega) hc.1
      · exact ih (by omega) hm hne'
  exact hgen C.gates.length (le_refl _) hw hne

private lemma reach_le_top (C : Circuit) (root w : ℕ) (hw : w ∈ reach C root) : w ≤ root := by
  have hgen : ∀ k : ℕ, ∀ u ∈ reachDown C root k, u ≤ root := by
    intro k
    induction k with
    | zero =>
      intro u hu
      rw [Finset.mem_singleton.mp hu]
    | succ k ih =>
      intro u hu
      dsimp only [reachDown] at hu
      split_ifs at hu with hc
      · rcases Finset.mem_union.mp hu with h1 | h2
        · exact ih u h1
        · have hle1 := ih _ hc.1
          have hlt : u < 10 + (C.gates.length - 1 - k) := by
            have := List.mem_toFinset.mp h2
            simp only [gateDeps, List.mem_filter, decide_eq_true_eq] at this
            exact this.2
          omega
      · exact ih u hu
  exact hgen C.gates.length w hw

private def gAct (C : Circuit) (root : ℕ) : Finset ℕ :=
  (Finset.range C.gates.length).filter (fun j => 10 + j ∈ reach C root)

private def iAct (C : Circuit) (root : ℕ) : Finset ℕ :=
  (Finset.range 10).filter (fun i => i ∈ reach C root)

private def nAct (C : Circuit) (root : ℕ) : Finset ℕ :=
  (gAct C root).filter (fun j => isNot (C.gates.getD j ⟨GateOp.or, []⟩).op = true)

private lemma reach_eval_eq (C : Circuit) (root : ℕ) (x y : List Bool)
    (hx : x.length = 10) (hy : y.length = 10)
    (hagree : ∀ i ∈ iAct C root, x.getD i false = y.getD i false) :
    ∀ w ∈ reach C root, (C.wires x).getD w false = (C.wires y).getD w false := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases hlt10 : w < 10
    · rw [circuit_wires_getD_input C x w (by omega), circuit_wires_getD_input C y w (by omega)]
      exact hagree w (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt10, hw⟩)
    · by_cases hltG : w < 10 + C.gates.length
      · let j := w - 10
        have hj : j < C.gates.length := by omega
        have hwj : w = 10 + j := by omega
        rw [hwj, circuit_wires_getD_gate C x hx j hj, circuit_wires_getD_gate C y hy j hj]
        congr 1
        refine List.map_congr_left fun u hu => ?_
        split_ifs with hult
        · have hudep : u ∈ gateDeps C j := by
            simp only [gateDeps, List.mem_filter, decide_eq_true_eq]
            exact ⟨hu, hult⟩
          have huR : u ∈ reach C root := reach_closed C root j u hj (hwj ▸ hw) hudep
          exact ih u (by omega) huR
        · rfl
      · have hlenx : (C.wires x).length = 10 + C.gates.length := by
          change (wiresFrom C.gates x).length = _; rw [wiresFrom_length, hx]
        have hleny : (C.wires y).length = 10 + C.gates.length := by
          change (wiresFrom C.gates y).length = _; rw [wiresFrom_length, hy]
        rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]

private lemma gateOp_mono {op : GateOp} (h : op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (l1 l2 : List Bool) (hlen : l1.length = l2.length)
    (hle : ∀ k (hk1 : k < l1.length) (hk2 : k < l2.length), l1[k] ≤ l2[k]) :
    op.eval l1 ≤ op.eval l2 := by
  rcases h with rfl | rfl
  · simp only [GateOp.eval]
    cases h1 : l1.all id with
    | false => exact Bool.false_le _
    | true =>
      have ha : ∀ k (hk : k < l2.length), l2[k] = true := by
        intro k hk2
        have hk1 : k < l1.length := by omega
        have hv1 : l1[k] = true := by
          have := List.all_eq_true.mp h1 l1[k] (List.getElem_mem hk1)
          simpa using this
        have := hle k hk1 hk2
        rw [hv1] at this
        exact Bool.eq_true_of_true_le this
      have h2 : l2.all id = true := by
        rw [List.all_eq_true]
        intro b hb
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
        simpa using ha k hk
      rw [h2]
  · simp only [GateOp.eval]
    cases h1 : l1.any id with
    | false => exact Bool.false_le _
    | true =>
      obtain ⟨b, hb, hbt⟩ := List.any_eq_true.mp h1
      obtain ⟨k, hk1, rfl⟩ := List.getElem_of_mem hb
      have hk2 : k < l2.length := by omega
      have h2t : l2[k] = true := by
        have := hle k hk1 hk2
        simp only [id_eq] at hbt
        rw [hbt] at this
        exact Bool.eq_true_of_true_le this
      have h2 : l2.any id = true :=
        List.any_eq_true.mpr ⟨l2[k], List.getElem_mem hk2, by simpa using h2t⟩
      rw [h2]

private lemma reach_eval_mono (C : Circuit) (hF : FanInTwo C) (root : ℕ)
    (hnoNot : nAct C root = ∅) (x y : List Bool) (hx : x.length = 10) (hy : y.length = 10)
    (hle : ∀ i ∈ iAct C root, x.getD i false ≤ y.getD i false) :
    ∀ w ∈ reach C root, (C.wires x).getD w false ≤ (C.wires y).getD w false := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases hlt10 : w < 10
    · rw [circuit_wires_getD_input C x w (by omega), circuit_wires_getD_input C y w (by omega)]
      exact hle w (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt10, hw⟩)
    · by_cases hltG : w < 10 + C.gates.length
      · let j := w - 10
        have hj : j < C.gates.length := by omega
        have hwj : w = 10 + j := by omega
        have hjG : j ∈ gAct C root := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hwj ▸ hw⟩
        have hnot_ne : (C.gates.getD j ⟨GateOp.or, []⟩).op ≠ GateOp.not := by
          intro heq
          have hm : j ∈ nAct C root := Finset.mem_filter.mpr ⟨hjG, (isNot_eq_true _).mpr heq⟩
          rw [hnoNot] at hm
          exact Finset.notMem_empty _ hm
        have hmem_g : C.gates.getD j ⟨GateOp.or, []⟩ ∈ C.gates := by
          rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
        have hop_ao : (C.gates.getD j ⟨GateOp.or, []⟩).op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := by
          rcases (hF _ hmem_g).1 with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr h2
          · exact absurd h3 hnot_ne
        rw [hwj, circuit_wires_getD_gate C x hx j hj, circuit_wires_getD_gate C y hy j hj]
        refine gateOp_mono hop_ao _ _ (by simp) ?_
        intro k hk1 hk2
        simp only [List.getElem_map]
        split_ifs with hult
        · have hu_eff : (effInputs (C.gates.getD j ⟨GateOp.or, []⟩))[k]'(by simpa using hk1) ∈
              effInputs (C.gates.getD j ⟨GateOp.or, []⟩) := List.getElem_mem _
          have hudep : (effInputs (C.gates.getD j ⟨GateOp.or, []⟩))[k]'(by simpa using hk1) ∈ gateDeps C j := by
            simp only [gateDeps, List.mem_filter, decide_eq_true_eq]
            exact ⟨hu_eff, hult⟩
          exact ih _ (by omega) (reach_closed C root j _ hj (hwj ▸ hw) hudep)
        · exact le_rfl
      · have hlenx : (C.wires x).length = 10 + C.gates.length := by
          change (wiresFrom C.gates x).length = _; rw [wiresFrom_length, hx]
        rw [List.getD_eq_default _ _ (by omega)]
        exact Bool.false_le _

private def mult (C : Circuit) (root w : ℕ) : ℕ :=
  ∑ j ∈ gAct C root, (gateDeps C j).count w

private lemma list_sum_count_le_length (S : Finset ℕ) (l : List ℕ) :
    ∑ w ∈ S, l.count w ≤ l.length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.count_cons, List.length_cons]
    have hsum : ∑ w ∈ S, (tl.count w + if a == w then 1 else 0) =
        ∑ w ∈ S, tl.count w + ∑ w ∈ S, (if a == w then 1 else 0) := Finset.sum_add_distrib
    rw [hsum]
    have h1 : ∑ w ∈ S, (if a == w then 1 else 0) ≤ 1 := by
      have heq : ∑ w ∈ S, (if a == w then 1 else 0) = (S.filter (fun w => a == w)).card := by
        rw [Finset.card_filter]
      rw [heq]
      have hsub : S.filter (fun w => a == w) ⊆ {a} := by
        intro w hw
        have := (Finset.mem_filter.mp hw).2
        simp only [beq_iff_eq] at this
        exact Finset.mem_singleton.mpr this.symm
      calc (S.filter (fun w => a == w)).card ≤ ({a} : Finset ℕ).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton a
    omega

private lemma slot_bound (C : Circuit) (hF : FanInTwo C) (root jout : ℕ)
    (hroot : root = 10 + jout) (hjout : jout < C.gates.length) :
    let W := iAct C root ∪ ((gAct C root).erase jout).image (10 + ·)
    (∀ w ∈ W, 1 ≤ mult C root w) ∧
    (iAct C root).card + (nAct C root).card + ∑ w ∈ W, (mult C root w - 1) ≤ (gAct C root).card + 1 := by
  intro W
  have hjout_mem : jout ∈ gAct C root :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjout, hroot ▸ reachDown_top_mem C root C.gates.length⟩
  have hge1 : ∀ w ∈ W, 1 ≤ mult C root w := by
    intro w hw
    have hwR : w ∈ reach C root := by
      rcases Finset.mem_union.mp hw with h1 | h2
      · exact (Finset.mem_filter.mp h1).2
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2
        exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
    have hwne : w ≠ root := by
      rcases Finset.mem_union.mp hw with h1 | h2
      · have := Finset.mem_range.mp (Finset.mem_filter.mp h1).1; omega
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2
        have := (Finset.mem_erase.mp hj).1; omega
    obtain ⟨j, hjlt, hjR, hwdep⟩ := reach_parent C root w hwR hwne
    have hjG : j ∈ gAct C root := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjlt, hjR⟩
    have hcpos : 1 ≤ (gateDeps C j).count w := List.count_pos_iff.mpr hwdep
    calc 1 ≤ (gateDeps C j).count w := hcpos
      _ ≤ ∑ j' ∈ gAct C root, (gateDeps C j').count w :=
          Finset.single_le_sum (f := fun j' => (gateDeps C j').count w) (fun _ _ => Nat.zero_le _) hjG
  refine ⟨hge1, ?_⟩
  have hdisj : Disjoint (iAct C root) (((gAct C root).erase jout).image (10 + ·)) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h2
    omega
  have hWcard : W.card = (iAct C root).card + ((gAct C root).card - 1) := by
    rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun a b h => by omega),
        Finset.card_erase_of_mem hjout_mem]
  have hsum_split : W.card + ∑ w ∈ W, (mult C root w - 1) = ∑ w ∈ W, mult C root w := by
    have hcard_eq : W.card = ∑ _w ∈ W, (1 : ℕ) := by simp
    rw [hcard_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w hw => ?_
    have := hge1 w hw
    omega
  have hsum_le : ∑ w ∈ W, mult C root w ≤ ∑ j ∈ gAct C root, (gateDeps C j).length := by
    calc ∑ w ∈ W, mult C root w
        = ∑ j ∈ gAct C root, ∑ w ∈ W, (gateDeps C j).count w := by
            simp only [mult]; exact Finset.sum_comm
      _ ≤ ∑ j ∈ gAct C root, (gateDeps C j).length :=
            Finset.sum_le_sum fun j _ => list_sum_count_le_length W (gateDeps C j)
  have hlen_le : ∑ j ∈ gAct C root, (gateDeps C j).length + (nAct C root).card ≤ 2 * (gAct C root).card := by
    have h1 : ∀ j ∈ gAct C root,
        (gateDeps C j).length + (if isNot (C.gates.getD j ⟨GateOp.or, []⟩).op = true then 1 else 0) ≤ 2 := by
      intro j hj
      have hjlt := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have hfl : (gateDeps C j).length ≤ (effInputs (C.gates.getD j ⟨GateOp.or, []⟩)).length :=
        List.length_filter_le (· < 10 + j) (effInputs (C.gates.getD j ⟨GateOp.or, []⟩))
      have hel := effInputs_len_le hF hjlt
      by_cases hnot : isNot (C.gates.getD j ⟨GateOp.or, []⟩).op = true
      · rw [if_pos hnot] at hel ⊢; omega
      · rw [if_neg hnot] at hel ⊢; omega
    calc ∑ j ∈ gAct C root, (gateDeps C j).length + (nAct C root).card
        = ∑ j ∈ gAct C root, ((gateDeps C j).length +
            if isNot (C.gates.getD j ⟨GateOp.or, []⟩).op = true then 1 else 0) := by
          rw [Finset.sum_add_distrib, nAct, Finset.card_filter]
      _ ≤ ∑ j ∈ gAct C root, 2 := Finset.sum_le_sum h1
      _ = 2 * (gAct C root).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hgpos : 1 ≤ (gAct C root).card := Finset.card_pos.mpr ⟨jout, hjout_mem⟩
  omega

private lemma reach_subset_of_mem (C : Circuit) (root w : ℕ) (hw : w ∈ reach C root) :
    reach C w ⊆ reach C root := by
  have hgen : ∀ k : ℕ, reachDown C w k ⊆ reach C root := by
    intro k
    induction k with
    | zero =>
      intro u hu
      rw [Finset.mem_singleton.mp hu]
      exact hw
    | succ k ih =>
      intro u hu
      dsimp only [reachDown] at hu
      split_ifs at hu with hc
      · rcases Finset.mem_union.mp hu with h1 | h2
        · exact ih h1
        · exact reach_closed C root (C.gates.length - 1 - k) u hc.2 (ih hc.1) (List.mem_toFinset.mp h2)
      · exact ih hu
  exact hgen C.gates.length

private lemma reach_disjoint_of_mult_one (C : Circuit) (root jout j a b : ℕ)
    (hroot : root = 10 + jout)
    (hmult1 : ∀ w ∈ iAct C root ∪ ((gAct C root).erase jout).image (10 + ·), mult C root w = 1)
    (hjG : j ∈ gAct C root) (ha : a ∈ gateDeps C j) (hb : b ∈ gateDeps C j) (hab : a ≠ b) :
    Disjoint (reach C a) (reach C b) := by
  rw [Finset.disjoint_left]
  intro u0 hua0 hub0
  let S := reach C a ∩ reach C b
  have hSne : S.Nonempty := ⟨u0, Finset.mem_inter.mpr ⟨hua0, hub0⟩⟩
  obtain ⟨u, huS, humax⟩ := Finset.exists_max_image S id hSne
  have hua : u ∈ reach C a := (Finset.mem_inter.mp huS).1
  have hub : u ∈ reach C b := (Finset.mem_inter.mp huS).2
  have hjlt := Finset.mem_range.mp (Finset.mem_filter.mp hjG).1
  have hjR := (Finset.mem_filter.mp hjG).2
  have ha_lt : a < 10 + j := by
    simp only [gateDeps, List.mem_filter, decide_eq_true_eq] at ha; exact ha.2
  have hb_lt : b < 10 + j := by
    simp only [gateDeps, List.mem_filter, decide_eq_true_eq] at hb; exact hb.2
  have haR : a ∈ reach C root := reach_closed C root j a hjlt hjR ha
  have hbR : b ∈ reach C root := reach_closed C root j b hjlt hjR hb
  have huR : u ∈ reach C root := reach_subset_of_mem C root a haR hua
  have hule_a : u ≤ a := reach_le_top C a u hua
  have hule_b : u ≤ b := reach_le_top C b u hub
  have hj_le_out : 10 + j ≤ 10 + jout := hroot ▸ reach_le_top C root (10 + j) hjR
  have hu_in_W : u ∈ iAct C root ∪ ((gAct C root).erase jout).image (10 + ·) := by
    by_cases hlt10 : u < 10
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt10, huR⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u - 10, ?_, by omega⟩)
      refine Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
      have : 10 + (u - 10) = u := by omega
      rwa [this]
  have hmu1 : mult C root u = 1 := hmult1 u hu_in_W
  have htwo_parents : ∃ j1 ∈ gAct C root, ∃ j2 ∈ gAct C root, j1 ≠ j2 ∧
      u ∈ gateDeps C j1 ∧ u ∈ gateDeps C j2 := by
    by_cases hua_eq : u = a
    · have hub_ne : u ≠ b := hua_eq ▸ hab
      obtain ⟨j2, hj2lt, hj2R_b, huj2⟩ := reach_parent C b u hub hub_ne
      have hj2R : 10 + j2 ∈ reach C root := reach_subset_of_mem C root b hbR hj2R_b
      have hj2_le_b : 10 + j2 ≤ b := reach_le_top C b (10 + j2) hj2R_b
      exact ⟨j, hjG, j2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj2lt, hj2R⟩,
        by omega, hua_eq ▸ ha, huj2⟩
    · by_cases hub_eq : u = b
      · obtain ⟨j1, hj1lt, hj1R_a, huj1⟩ := reach_parent C a u hua hua_eq
        have hj1R : 10 + j1 ∈ reach C root := reach_subset_of_mem C root a haR hj1R_a
        have hj1_le_a : 10 + j1 ≤ a := reach_le_top C a (10 + j1) hj1R_a
        exact ⟨j1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj1lt, hj1R⟩, j, hjG,
          by omega, huj1, hub_eq ▸ hb⟩
      · obtain ⟨j1, hj1lt, hj1R_a, huj1⟩ := reach_parent C a u hua hua_eq
        obtain ⟨j2, hj2lt, hj2R_b, huj2⟩ := reach_parent C b u hub hub_eq
        have hj1R : 10 + j1 ∈ reach C root := reach_subset_of_mem C root a haR hj1R_a
        have hj2R : 10 + j2 ∈ reach C root := reach_subset_of_mem C root b hbR hj2R_b
        have hne12 : j1 ≠ j2 := by
          intro heq
          subst heq
          have hinS : 10 + j1 ∈ S := Finset.mem_inter.mpr ⟨hj1R_a, hj2R_b⟩
          have hle := humax (10 + j1) hinS
          have hult1 : u < 10 + j1 := by
            simp only [gateDeps, List.mem_filter, decide_eq_true_eq] at huj1; exact huj1.2
          simp only [id_eq] at hle
          omega
        exact ⟨j1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj1lt, hj1R⟩,
          j2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj2lt, hj2R⟩, hne12, huj1, huj2⟩
  obtain ⟨j1, hj1, j2, hj2, hne12, huj1, huj2⟩ := htwo_parents
  have hge2 : 2 ≤ mult C root u := by
    have hsub : ({j1, j2} : Finset ℕ) ⊆ gAct C root := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hj1
      · rw [Finset.mem_singleton.mp hx']; exact hj2
    have hsum2 : (gateDeps C j1).count u + (gateDeps C j2).count u ≤ mult C root u := by
      have hle := Finset.sum_le_sum_of_subset (f := fun j' => (gateDeps C j').count u) hsub
      rw [Finset.sum_pair hne12] at hle
      exact hle
    have hc1 : 1 ≤ (gateDeps C j1).count u := List.count_pos_iff.mpr huj1
    have hc2 : 1 ≤ (gateDeps C j2).count u := List.count_pos_iff.mpr huj2
    omega
  omega

private lemma unate_of_mult_one (C : Circuit) (hF : FanInTwo C) (root jout i0 : ℕ)
    (hroot : root = 10 + jout) (hjout : jout < C.gates.length)
    (hmult1 : ∀ w ∈ iAct C root ∪ ((gAct C root).erase jout).image (10 + ·), mult C root w = 1) :
    ∀ w ∈ reach C root, ∃ pol : Bool,
      ∀ x y : List Bool, x.length = 10 → y.length = 10 →
        (∀ i ∈ iAct C root, i ≠ i0 → x.getD i false = y.getD i false) →
        x.getD i0 false = false → y.getD i0 false = true →
        (if pol then (C.wires x).getD w false ≤ (C.wires y).getD w false
         else (C.wires y).getD w false ≤ (C.wires x).getD w false) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases hi0_in : i0 ∈ reach C w
    · by_cases hlt10 : w < 10
      · have hweq : w = i0 := by
          have := reach_le_top C w i0 hi0_in
          by_contra hne
          obtain ⟨j, _, hjR, _⟩ := reach_parent C w i0 hi0_in (Ne.symm hne)
          have := reach_le_top C w (10 + j) hjR
          omega
        subst hweq
        refine ⟨true, fun x y hx hy _ hxf hyt => ?_⟩
        simp only [↓reduceIte, circuit_wires_getD_input C x w (by omega),
          circuit_wires_getD_input C y w (by omega), hxf, hyt]
        exact Bool.false_le true
      · have hltG : w < 10 + C.gates.length := by
          have := reach_le_top C root w hw; omega
        let j := w - 10
        have hj : j < C.gates.length := by omega
        have hwj : w = 10 + j := by omega
        have hjG : j ∈ gAct C root := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hwj ▸ hw⟩
        have hmem_g : C.gates.getD j ⟨GateOp.or, []⟩ ∈ C.gates := by
          rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
        have hfg := hF _ hmem_g
        have hel := effInputs_len_le hF hj
        rcases hfg.1 with hop | hop | hop
        ·
          have hlen2 : (effInputs (C.gates.getD j ⟨GateOp.or, []⟩)).length ≤ 2 := by
            rw [hop] at hel; simp only [isNot] at hel; simpa using hel
          cases heff : effInputs (C.gates.getD j ⟨GateOp.or, []⟩) with
          | nil =>
            refine ⟨true, fun x y hx hy _ _ _ => ?_⟩
            simp only [↓reduceIte, hwj, circuit_wires_getD_gate C x hx j hj,
              circuit_wires_getD_gate C y hy j hj, heff, hop, List.map_nil, GateOp.eval, le_rfl]
          | cons a tl =>
            cases tl with
            | nil =>
              by_cases ha : a < 10 + j
              · have haR : a ∈ reach C root := reach_closed C root j a hj (hwj ▸ hw)
                  (by simp only [gateDeps, heff, List.mem_filter, List.mem_cons, List.not_mem_nil, decide_eq_true_eq, or_false]; exact ⟨trivial, ha⟩)
                obtain ⟨pol, hpol⟩ := ih a (by omega) haR
                refine ⟨pol, fun x y hx hy hag hxf hyt => ?_⟩
                have hp := hpol x y hx hy hag hxf hyt
                simp only [hwj, circuit_wires_getD_gate C x hx j hj,
                  circuit_wires_getD_gate C y hy j hj, heff, hop, List.map_cons, List.map_nil,
                  ha, ↓reduceIte, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true]
                exact hp
              · refine ⟨true, fun x y hx hy _ _ _ => ?_⟩
                simp only [↓reduceIte, hwj, circuit_wires_getD_gate C x hx j hj,
                  circuit_wires_getD_gate C y hy j hj, heff, hop, List.map_cons, List.map_nil,
                  ha, ↓reduceIte, GateOp.eval, le_rfl]
            | cons b tl2 =>
              have htl2 : tl2 = [] := by
                rw [heff] at hlen2; simp only [List.length_cons] at hlen2
                cases tl2 with | nil => rfl | cons _ _ => simp at hlen2
              subst htl2
              have ha_in : ∀ (ha : a < 10 + j), a ∈ gateDeps C j := fun ha => by simp only [gateDeps, heff, List.mem_filter, List.mem_cons, List.not_mem_nil, decide_eq_true_eq, or_false]; exact ⟨Or.inl trivial, ha⟩
              have hb_in : ∀ (hb : b < 10 + j), b ∈ gateDeps C j := fun hb => by simp only [gateDeps, heff, List.mem_filter, List.mem_cons, List.not_mem_nil, decide_eq_true_eq, or_false]; exact ⟨Or.inr trivial, hb⟩
              have hagree_if_not : ∀ u, u < 10 + j → u ∈ gateDeps C j → i0 ∉ reach C u →
                  ∀ x y : List Bool, x.length = 10 → y.length = 10 →
                    (∀ i ∈ iAct C root, i ≠ i0 → x.getD i false = y.getD i false) →
                    (C.wires x).getD u false = (C.wires y).getD u false := by
                intro u hult hudep hni0 x y hx hy hag
                have huR : u ∈ reach C root := reach_closed C root j u hj (hwj ▸ hw) hudep
                refine reach_eval_eq C u x y hx hy ?_ u (reachDown_top_mem C u C.gates.length)
                intro i hi
                have hiR_u := (Finset.mem_filter.mp hi).2
                have hiR : i ∈ reach C root := reach_subset_of_mem C root u huR hiR_u
                have hine : i ≠ i0 := fun h => hni0 (h ▸ hiR_u)
                exact hag i (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, hiR⟩) hine
              by_cases ha : a < 10 + j
              · by_cases hb : b < 10 + j
                · by_cases hab : a = b
                  · subst hab
                    have hcnt : 2 ≤ (gateDeps C j).count a := by
                      simp only [gateDeps, heff, List.count_filter, List.count_cons, List.count_nil, ha, decide_true, beq_self_eq_true, ↓reduceIte]; omega
                    have haR : a ∈ reach C root := reach_closed C root j a hj (hwj ▸ hw) (ha_in ha)
                    have ha_in_W : a ∈ iAct C root ∪ ((gAct C root).erase jout).image (10 + ·) := by
                      have hjle := hroot ▸ reach_le_top C root (10 + j) (hwj ▸ hw)
                      by_cases h10 : a < 10
                      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h10, haR⟩)
                      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a - 10, ?_, by omega⟩)
                        refine Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
                        have : 10 + (a - 10) = a := by omega
                        rwa [this]
                    have hm1 := hmult1 a ha_in_W
                    have hle : (gateDeps C j).count a ≤ mult C root a :=
                      Finset.single_le_sum (f := fun j' => (gateDeps C j').count a) (fun _ _ => Nat.zero_le _) hjG
                    omega
                  · have hdisj := reach_disjoint_of_mult_one C root jout j a b hroot hmult1 hjG (ha_in ha) (hb_in hb) hab
                    by_cases hia : i0 ∈ reach C a
                    · have hnib : i0 ∉ reach C b := Finset.disjoint_left.mp hdisj hia
                      obtain ⟨pol, hpol⟩ := ih a (by omega) (reach_closed C root j a hj (hwj ▸ hw) (ha_in ha))
                      refine ⟨pol, fun x y hx hy hag hxf hyt => ?_⟩
                      have hp := hpol x y hx hy hag hxf hyt
                      have hbeq := hagree_if_not b hb (hb_in hb) hnib x y hx hy hag
                      simp only [hwj, circuit_wires_getD_gate C x hx j hj,
                        circuit_wires_getD_gate C y hy j hj, heff, hop, List.map_cons, List.map_nil,
                        ha, hb, ↓reduceIte, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true, hbeq]
                      revert hp; cases pol <;> cases (C.wires x).getD a false <;> cases (C.wires y).getD a false <;> cases (C.wires y).getD b false <;> decide
                    · by_cases hib : i0 ∈ reach C b
                      · obtain ⟨pol, hpol⟩ := ih b (by omega) (reach_closed C root j b hj (hwj ▸ hw) (hb_in hb))
                        refine ⟨pol, fun x y hx hy hag hxf hyt => ?_⟩
                        have hp := hpol x y hx hy hag hxf hyt
                        have haeq := hagree_if_not a ha (ha_in ha) hia x y hx hy hag
                        simp only [hwj, circuit_wires_getD_gate C x hx j hj,
                          circuit_wires_getD_gate C y hy j hj, heff, hop, List.map_cons, List.map_nil,
                          ha, hb, ↓reduceIte, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true, haeq]
                        revert hp; cases pol <;> cases (C.wires y).getD a false <;> cases (C.wires x).getD b false <;> cases (C.wires y).getD b false <;> decide
                      · refine ⟨true, fun x y hx hy hag _ _ => ?_⟩
                        have haeq := hagree_if_not a ha (ha_in ha) hia x y hx hy hag
                        have hbeq := hagree_if_not b hb (hb_in hb) hib x y hx hy hag
                        simp only [↓reduceIte, hwj, circuit_wires_getD_gate C x hx j hj,
                          circuit_wires_getD_gate C y hy j hj, heff, hop, List.map_cons, List.map_nil,
                          ha, hb, ↓reduceIte, haeq, hbeq, le_rfl]
                · obtain ⟨pol, hpol⟩ := ih a (by omega) (reach_closed C root j a hj (hwj ▸ hw) (ha_in ha))
                  refine ⟨pol, fun x y hx hy hag hxf hyt => ?_⟩
                  have hp := hpol x y hx hy hag hxf hyt
                  simp only [hwj, circuit_wires_getD_gate C x hx j hj,
                    circuit_wires_getD_gate C y hy j hj, heff, hop, List.map_cons, List.map_nil,
                    ha, hb, ↓reduceIte, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true, Bool.and_false]
                  split_ifs <;> exact le_rfl
              · by_cases hb : b < 10 + j
                · obtain ⟨pol, hpol⟩ := ih b (by omega) (reach_closed C root j b hj (hwj ▸ hw) (hb_in hb))
                  refine ⟨pol, fun x y hx hy hag hxf hyt => ?_⟩
                  simp only [hwj, circuit_wires_getD_gate C x hx j hj,
                    circuit_wires_getD_gate C y hy j hj, heff, hop, List.map_cons, List.map_nil,
                    ha, hb, ↓reduceIte, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true, Bool.false_and]
                  split_ifs <;> exact le_rfl
                · refine ⟨true, fun x y hx hy _ _ _ => ?_⟩
                  simp only [↓reduceIte, hwj, circuit_wires_getD_gate C x hx j hj,
                    circuit_wires_getD_gate C y hy j hj, heff, hop, List.map_cons, List.map_nil,
                    ha, hb, ↓reduceIte, GateOp.eval, le_rfl]
        ·
          have hlen2 : (effInputs (C.gates.getD j ⟨GateOp.or, []⟩)).length ≤ 2 := by
            rw [hop] at hel; simp only [isNot] at hel; simpa using hel
          cases heff : effInputs (C.gates.getD j ⟨GateOp.or, []⟩) with
          | nil =>
            refine ⟨true, fun x y hx hy _ _ _ => ?_⟩
            simp only [↓reduceIte, hwj, circuit_wires_getD_gate C x hx j hj,
              circuit_wires_getD_gate C y hy j hj, heff, hop, List.map_nil, GateOp.eval, le_rfl]
          | cons a tl =>
            cases tl with
            | nil =>
              by_cases ha : a < 10 + j
              · have haR : a ∈ reach C root := reach_closed C root j a hj (hwj ▸ hw)
                  (by simp only [gateDeps, heff, List.mem_filter, List.mem_cons, List.not_mem_nil, decide_eq_true_eq, or_false]; exact ⟨trivial, ha⟩)
                obtain ⟨pol, hpol⟩ := ih a (by omega) haR
                refine ⟨pol, fun x y hx hy hag hxf hyt => ?_⟩
                have hp := hpol x y hx hy hag hxf hyt
                simp only [hwj, circuit_wires_getD_gate C x hx j hj,
                  circuit_wires_getD_gate C y hy j hj, heff, hop, List.map_cons, List.map_nil,
                  ha, ↓reduceIte, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false]
                exact hp
              · refine ⟨true, fun x y hx hy _ _ _ => ?_⟩
                simp only [↓reduceIte, hwj, circuit_wires_getD_gate C x hx j hj,
                  circuit_wires_getD_gate C y hy j hj, heff, hop, List.map_cons, List.map_nil,
                  ha, ↓reduceIte, GateOp.eval, le_rfl]
            | cons b tl2 =>
              have htl2 : tl2 = [] := by
                rw [heff] at hlen2; simp only [List.length_cons] at hlen2
                cases tl2 with | nil => rfl | cons _ _ => simp at hlen2
              subst htl2
              have ha_in : ∀ (ha : a < 10 + j), a ∈ gateDeps C j := fun ha => by simp only [gateDeps, heff, List.mem_filter, List.mem_cons, List.not_mem_nil, decide_eq_true_eq, or_false]; exact ⟨Or.inl trivial, ha⟩
              have hb_in : ∀ (hb : b < 10 + j), b ∈ gateDeps C j := fun hb => by simp only [gateDeps, heff, List.mem_filter, List.mem_cons, List.not_mem_nil, decide_eq_true_eq, or_false]; exact ⟨Or.inr trivial, hb⟩
              have hagree_if_not : ∀ u, u < 10 + j → u ∈ gateDeps C j → i0 ∉ reach C u →
                  ∀ x y : List Bool, x.length = 10 → y.length = 10 →
                    (∀ i ∈ iAct C root, i ≠ i0 → x.getD i false = y.getD i false) →
                    (C.wires x).getD u false = (C.wires y).getD u false := by
                intro u hult hudep hni0 x y hx hy hag
                have huR : u ∈ reach C root := reach_closed C root j u hj (hwj ▸ hw) hudep
                refine reach_eval_eq C u x y hx hy ?_ u (reachDown_top_mem C u C.gates.length)
                intro i hi
                have hiR_u := (Finset.mem_filter.mp hi).2
                have hiR : i ∈ reach C root := reach_subset_of_mem C root u huR hiR_u
                have hine : i ≠ i0 := fun h => hni0 (h ▸ hiR_u)
                exact hag i (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, hiR⟩) hine
              by_cases ha : a < 10 + j
              · by_cases hb : b < 10 + j
                · by_cases hab : a = b
                  · subst hab
                    have hcnt : 2 ≤ (gateDeps C j).count a := by simp only [gateDeps, heff, List.count_filter, List.count_cons, List.count_nil, ha, decide_true, beq_self_eq_true, ↓reduceIte]; omega
                    have haR : a ∈ reach C root := reach_closed C root j a hj (hwj ▸ hw) (ha_in ha)
                    have ha_in_W : a ∈ iAct C root ∪ ((gAct C root).erase jout).image (10 + ·) := by
                      have hjle := hroot ▸ reach_le_top C root (10 + j) (hwj ▸ hw)
                      by_cases h10 : a < 10
                      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h10, haR⟩)
                      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a - 10, ?_, by omega⟩)
                        refine Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
                        have : 10 + (a - 10) = a := by omega
                        rwa [this]
                    have hm1 := hmult1 a ha_in_W
                    have hle : (gateDeps C j).count a ≤ mult C root a :=
                      Finset.single_le_sum (f := fun j' => (gateDeps C j').count a) (fun _ _ => Nat.zero_le _) hjG
                    omega
                  · have hdisj := reach_disjoint_of_mult_one C root jout j a b hroot hmult1 hjG (ha_in ha) (hb_in hb) hab
                    by_cases hia : i0 ∈ reach C a
                    · have hnib : i0 ∉ reach C b := Finset.disjoint_left.mp hdisj hia
                      obtain ⟨pol, hpol⟩ := ih a (by omega) (reach_closed C root j a hj (hwj ▸ hw) (ha_in ha))
                      refine ⟨pol, fun x y hx hy hag hxf hyt => ?_⟩
                      have hp := hpol x y hx hy hag hxf hyt
                      have hbeq := hagree_if_not b hb (hb_in hb) hnib x y hx hy hag
                      simp only [hwj, circuit_wires_getD_gate C x hx j hj,
                        circuit_wires_getD_gate C y hy j hj, heff, hop, List.map_cons, List.map_nil,
                        ha, hb, ↓reduceIte, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false, hbeq]
                      revert hp; cases pol <;> cases (C.wires x).getD a false <;> cases (C.wires y).getD a false <;> cases (C.wires y).getD b false <;> decide
                    · by_cases hib : i0 ∈ reach C b
                      · obtain ⟨pol, hpol⟩ := ih b (by omega) (reach_closed C root j b hj (hwj ▸ hw) (hb_in hb))
                        refine ⟨pol, fun x y hx hy hag hxf hyt => ?_⟩
                        have hp := hpol x y hx hy hag hxf hyt
                        have haeq := hagree_if_not a ha (ha_in ha) hia x y hx hy hag
                        simp only [hwj, circuit_wires_getD_gate C x hx j hj,
                          circuit_wires_getD_gate C y hy j hj, heff, hop, List.map_cons, List.map_nil,
                          ha, hb, ↓reduceIte, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false, haeq]
                        revert hp; cases pol <;> cases (C.wires y).getD a false <;> cases (C.wires x).getD b false <;> cases (C.wires y).getD b false <;> decide
                      · refine ⟨true, fun x y hx hy hag _ _ => ?_⟩
                        have haeq := hagree_if_not a ha (ha_in ha) hia x y hx hy hag
                        have hbeq := hagree_if_not b hb (hb_in hb) hib x y hx hy hag
                        simp only [↓reduceIte, hwj, circuit_wires_getD_gate C x hx j hj,
                          circuit_wires_getD_gate C y hy j hj, heff, hop, List.map_cons, List.map_nil,
                          ha, hb, ↓reduceIte, haeq, hbeq, le_rfl]
                · obtain ⟨pol, hpol⟩ := ih a (by omega) (reach_closed C root j a hj (hwj ▸ hw) (ha_in ha))
                  refine ⟨pol, fun x y hx hy hag hxf hyt => ?_⟩
                  have hp := hpol x y hx hy hag hxf hyt
                  simp only [hwj, circuit_wires_getD_gate C x hx j hj,
                    circuit_wires_getD_gate C y hy j hj, heff, hop, List.map_cons, List.map_nil,
                    ha, hb, ↓reduceIte, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false]
                  exact hp
              · by_cases hb : b < 10 + j
                · obtain ⟨pol, hpol⟩ := ih b (by omega) (reach_closed C root j b hj (hwj ▸ hw) (hb_in hb))
                  refine ⟨pol, fun x y hx hy hag hxf hyt => ?_⟩
                  have hp := hpol x y hx hy hag hxf hyt
                  simp only [hwj, circuit_wires_getD_gate C x hx j hj,
                    circuit_wires_getD_gate C y hy j hj, heff, hop, List.map_cons, List.map_nil,
                    ha, hb, ↓reduceIte, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.false_or, Bool.or_false]
                  exact hp
                · refine ⟨true, fun x y hx hy _ _ _ => ?_⟩
                  simp only [↓reduceIte, hwj, circuit_wires_getD_gate C x hx j hj,
                    circuit_wires_getD_gate C y hy j hj, heff, hop, List.map_cons, List.map_nil,
                    ha, hb, ↓reduceIte, GateOp.eval, le_rfl]
        ·
          have hlen1 : (effInputs (C.gates.getD j ⟨GateOp.or, []⟩)).length ≤ 1 := by
            rw [hop] at hel; simp only [isNot] at hel; simpa using hel
          cases heff : effInputs (C.gates.getD j ⟨GateOp.or, []⟩) with
          | nil =>
            refine ⟨true, fun x y hx hy _ _ _ => ?_⟩
            simp only [↓reduceIte, hwj, circuit_wires_getD_gate C x hx j hj,
              circuit_wires_getD_gate C y hy j hj, heff, hop, List.map_nil, GateOp.eval, le_rfl]
          | cons a tl =>
            have htl : tl = [] := by
              rw [heff] at hlen1; simp only [List.length_cons] at hlen1
              cases tl with | nil => rfl | cons _ _ => simp at hlen1
            subst htl
            by_cases ha : a < 10 + j
            · have haR : a ∈ reach C root := reach_closed C root j a hj (hwj ▸ hw)
                (by simp only [gateDeps, heff, List.mem_filter, List.mem_cons, List.not_mem_nil, decide_eq_true_eq, or_false]; exact ⟨trivial, ha⟩)
              obtain ⟨pol, hpol⟩ := ih a (by omega) haR
              refine ⟨!pol, fun x y hx hy hag hxf hyt => ?_⟩
              have hp := hpol x y hx hy hag hxf hyt
              rw [hwj, circuit_wires_getD_gate C x hx j hj, circuit_wires_getD_gate C y hy j hj, heff, hop]
              simp only [List.map_cons, List.map_nil, ha, ↓reduceIte, GateOp.eval, List.headD_cons]
              revert hp; cases pol <;> cases (C.wires x).getD a false <;> cases (C.wires y).getD a false <;> decide
            · refine ⟨true, fun x y hx hy _ _ _ => ?_⟩
              simp only [↓reduceIte, hwj, circuit_wires_getD_gate C x hx j hj,
                circuit_wires_getD_gate C y hy j hj, heff, hop, List.map_cons, List.map_nil,
                ha, ↓reduceIte, GateOp.eval, le_rfl]
    · refine ⟨true, fun x y hx hy hag _ _ => ?_⟩
      simp only [↓reduceIte]
      have heq : (C.wires x).getD w false = (C.wires y).getD w false := by
        refine reach_eval_eq C w x y hx hy ?_ w (reachDown_top_mem C w C.gates.length)
        intro i hi
        have hiR_w := (Finset.mem_filter.mp hi).2
        have hiR : i ∈ reach C root := reach_subset_of_mem C root w hw hiR_w
        have hine : i ≠ i0 := fun h => hi0_in (h ▸ hiR_w)
        exact hag i (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, hiR⟩) hine
      rw [heq]

private lemma reach_eval_mono_one_not (C : Circuit) (hF : FanInTwo C) (root jnot : ℕ)
    (hnAct : nAct C root = {jnot}) (x y : List Bool) (hx : x.length = 10) (hy : y.length = 10)
    (hle_in : ∀ i ∈ iAct C root, x.getD i false ≤ y.getD i false)
    (hle_not : (C.wires x).getD (10 + jnot) false ≤ (C.wires y).getD (10 + jnot) false) :
    ∀ w ∈ reach C root, (C.wires x).getD w false ≤ (C.wires y).getD w false := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases hlt10 : w < 10
    · rw [circuit_wires_getD_input C x w (by omega), circuit_wires_getD_input C y w (by omega)]
      exact hle_in w (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt10, hw⟩)
    · by_cases hltG : w < 10 + C.gates.length
      · let j := w - 10
        have hj : j < C.gates.length := by omega
        have hwj : w = 10 + j := by omega
        by_cases hjnot : j = jnot
        · rw [hwj, hjnot]; exact hle_not
        · have hjG : j ∈ gAct C root := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hwj ▸ hw⟩
          have hnot_ne : (C.gates.getD j ⟨GateOp.or, []⟩).op ≠ GateOp.not := by
            intro heq
            have hm : j ∈ nAct C root := Finset.mem_filter.mpr ⟨hjG, (isNot_eq_true _).mpr heq⟩
            rw [hnAct, Finset.mem_singleton] at hm
            exact hjnot hm
          have hmem_g : C.gates.getD j ⟨GateOp.or, []⟩ ∈ C.gates := by
            rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
          have hop_ao : (C.gates.getD j ⟨GateOp.or, []⟩).op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := by
            rcases (hF _ hmem_g).1 with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr h2
            · exact absurd h3 hnot_ne
          rw [hwj, circuit_wires_getD_gate C x hx j hj, circuit_wires_getD_gate C y hy j hj]
          refine gateOp_mono hop_ao _ _ (by simp) ?_
          intro k hk1 hk2
          simp only [List.getElem_map]
          split_ifs with hult
          · have hu_eff := List.getElem_mem (show k < (effInputs (C.gates.getD j ⟨GateOp.or, []⟩)).length by simpa using hk1)
            have hudep : (effInputs (C.gates.getD j ⟨GateOp.or, []⟩))[k]'(by simpa using hk1) ∈ gateDeps C j := by
              simp only [gateDeps, List.mem_filter, decide_eq_true_eq]
              exact ⟨hu_eff, hult⟩
            exact ih _ (by omega) (reach_closed C root j _ hj (hwj ▸ hw) hudep)
          · exact le_rfl
      · have hlenx : (C.wires x).length = 10 + C.gates.length := by
          change (wiresFrom C.gates x).length = _; rw [wiresFrom_length, hx]
        rw [List.getD_eq_default _ _ (by omega)]
        exact Bool.false_le _

private lemma oneEach_len (u v : Fin 5) : (oneEach u v).length = 10 := by
  simp [oneEach]

private lemma oneEach_getD (u v : Fin 5) (i : ℕ) (hi : i < 10) :
    (oneEach u v).getD i false = if i < 5 then decide (i = u.val) else decide (i = 5 + v.val) := by
  fin_cases u <;> fin_cases v <;> interval_cases i <;> decide

private lemma reach_eval_eq_outside (C : Circuit) (root w2 i0 : ℕ)
    (hcut : ∀ j ∈ gAct C root, 10 + j ∉ reach C w2 → ∀ u ∈ gateDeps C j, u ≠ w2 → u ∉ reach C w2)
    (hi0_in : i0 ∈ reach C w2) (hi0_ne : i0 ≠ w2)
    (x y : List Bool) (hx : x.length = 10) (hy : y.length = 10)
    (hagree_in : ∀ i ∈ iAct C root, i ≠ i0 → x.getD i false = y.getD i false)
    (hagree_w2 : (C.wires x).getD w2 false = (C.wires y).getD w2 false) :
    ∀ w ∈ reach C root, (w = w2 ∨ w ∉ reach C w2) →
      (C.wires x).getD w false = (C.wires y).getD w false := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw hor
    rcases hor with rfl | hnout
    · exact hagree_w2
    · by_cases hlt10 : w < 10
      · have hne : w ≠ i0 := fun h => hnout (h ▸ hi0_in)
        rw [circuit_wires_getD_input C x w (by omega), circuit_wires_getD_input C y w (by omega)]
        exact hagree_in w (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt10, hw⟩) hne
      · by_cases hltG : w < 10 + C.gates.length
        · let j := w - 10
          have hj : j < C.gates.length := by omega
          have hwj : w = 10 + j := by omega
          have hjG : j ∈ gAct C root := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hwj ▸ hw⟩
          rw [hwj, circuit_wires_getD_gate C x hx j hj, circuit_wires_getD_gate C y hy j hj]
          congr 1
          refine List.map_congr_left fun u hu => ?_
          split_ifs with hult
          · have hudep : u ∈ gateDeps C j := by
              simp only [gateDeps, List.mem_filter, decide_eq_true_eq]
              exact ⟨hu, hult⟩
            have huR : u ∈ reach C root := reach_closed C root j u hj (hwj ▸ hw) hudep
            have hu_or : u = w2 ∨ u ∉ reach C w2 := by
              by_cases huw2 : u = w2
              · exact Or.inl huw2
              · exact Or.inr (hcut j hjG (hwj ▸ hnout) u hudep huw2)
            exact ih u (by omega) huR hu_or
          · rfl
        · have hlenx : (C.wires x).length = 10 + C.gates.length := by
            change (wiresFrom C.gates x).length = _; rw [wiresFrom_length, hx]
          have hleny : (C.wires y).length = 10 + C.gates.length := by
            change (wiresFrom C.gates y).length = _; rw [wiresFrom_length, hy]
          rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]

private lemma oneEach_tf (u1 v1 u2 v2 : Fin 5) (i : ℕ) (hi : i < 10)
    (h1 : (oneEach u1 v1).getD i false = true) (h2 : (oneEach u2 v2).getD i false = false) :
    i = u1.val ∨ i = 5 + v1.val := by
  rw [oneEach_getD _ _ i hi] at h1
  split_ifs at h1 <;> simp only [decide_eq_true_eq] at h1 <;> omega

private lemma oneEach_ne_or (u1 v1 u2 v2 : Fin 5) (i : ℕ) (hi : i < 10)
    (hne : (oneEach u1 v1).getD i false ≠ (oneEach u2 v2).getD i false) :
    (u1 ≠ u2 ∧ (i = u1.val ∨ i = u2.val)) ∨ (v1 ≠ v2 ∧ (i = 5 + v1.val ∨ i = 5 + v2.val)) := by
  rw [oneEach_getD _ _ i hi, oneEach_getD _ _ i hi] at hne
  split_ifs at hne with h5
  · left
    by_cases heq : u1 = u2
    · subst heq; exact absurd rfl hne
    · refine ⟨heq, ?_⟩
      by_cases h1 : i = u1.val
      · exact Or.inl h1
      · by_cases h2 : i = u2.val
        · exact Or.inr h2
        · simp only [h1, h2, decide_false] at hne; exact absurd rfl hne
  · right
    by_cases heq : v1 = v2
    · subst heq; exact absurd rfl hne
    · refine ⟨heq, ?_⟩
      by_cases h1 : i = 5 + v1.val
      · exact Or.inl h1
      · by_cases h2 : i = 5 + v2.val
        · exact Or.inr h2
        · simp only [h1, h2, decide_false] at hne; exact absurd rfl hne

private lemma oneEach_eq_of (u1 v1 u2 v2 : Fin 5) (i : ℕ) (hi : i < 10)
    (hu : u1 = u2 ∨ (i ≠ u1.val ∧ i ≠ u2.val))
    (hv : v1 = v2 ∨ (i ≠ 5 + v1.val ∧ i ≠ 5 + v2.val)) :
    (oneEach u1 v1).getD i false = (oneEach u2 v2).getD i false := by
  rw [oneEach_getD _ _ i hi, oneEach_getD _ _ i hi]
  split_ifs with h5
  · rcases hu with rfl | ⟨h1, h2⟩
    · rfl
    · simp only [h1, h2, decide_false]
  · rcases hv with rfl | ⟨h1, h2⟩
    · rfl
    · simp only [h1, h2, decide_false]

private lemma oneEach_le_of (u1 v1 u2 v2 : Fin 5) (i : ℕ) (hi : i < 10)
    (hu : u1 = u2 ∨ i ≠ u1.val) (hv : v1 = v2 ∨ i ≠ 5 + v1.val) :
    (oneEach u1 v1).getD i false ≤ (oneEach u2 v2).getD i false := by
  rw [oneEach_getD _ _ i hi, oneEach_getD _ _ i hi]
  split_ifs with h5
  · rcases hu with rfl | h1
    · exact le_rfl
    · simp only [h1, decide_false]; exact Bool.false_le _
  · rcases hv with rfl | h1
    · exact le_rfl
    · simp only [h1, decide_false]; exact Bool.false_le _

private lemma lb_257 (C : Circuit) (hF : FanInTwo C) (hR : Represents A257 C) : 6 ≤ C.size := by
  by_contra hlt6
  have hlt6' : C.size < 6 := Nat.lt_of_not_le hlt6
  have hsz : C.gates.length ≤ 5 := by unfold Circuit.size at hlt6'; omega

  have hdiff_in : ∀ (u1 v1 u2 v2 : Fin 5), A257 u1 v1 ≠ A257 u2 v2 →
      ∃ i ∈ iAct C C.output, (oneEach u1 v1).getD i false ≠ (oneEach u2 v2).getD i false := by
    intro u1 v1 u2 v2 hne
    by_contra hall
    push Not at hall
    have heq := reach_eval_eq C C.output (oneEach u1 v1) (oneEach u2 v2)
      (oneEach_len u1 v1) (oneEach_len u2 v2) hall C.output (reachDown_top_mem C C.output C.gates.length)
    change C.eval (oneEach u1 v1) = C.eval (oneEach u2 v2) at heq
    rw [hR u1 v1, hR u2 v2] at heq
    exact hne heq

  have hout_ge10 : 10 ≤ C.output := by
    by_contra hlt10
    have hlt10' : C.output < 10 := Nat.lt_of_not_le hlt10
    have h10 := hR (1 : Fin 5) (0 : Fin 5)
    have h21 := hR (2 : Fin 5) (1 : Fin 5)
    have h11 := hR (1 : Fin 5) (1 : Fin 5)
    unfold Circuit.eval at h10 h21 h11
    rw [circuit_wires_getD_input C _ _ (by rw [oneEach_len]; exact hlt10')] at h10 h21 h11
    have hA10 : A257 (1 : Fin 5) (0 : Fin 5) = true := by decide
    have hA21 : A257 (2 : Fin 5) (1 : Fin 5) = true := by decide
    have hA11 : A257 (1 : Fin 5) (1 : Fin 5) = false := by decide
    rw [hA10] at h10; rw [hA21] at h21; rw [hA11] at h11
    have h1 := oneEach_tf (1 : Fin 5) (0 : Fin 5) (1 : Fin 5) (1 : Fin 5) C.output hlt10' h10 h11
    have h2 := oneEach_tf (2 : Fin 5) (1 : Fin 5) (1 : Fin 5) (1 : Fin 5) C.output hlt10' h21 h11
    have h1' : C.output = 1 ∨ C.output = 5 := h1
    have h2' : C.output = 2 ∨ C.output = 6 := h2
    omega
  have hout_lt : C.output < 10 + C.gates.length := by
    by_contra hge
    have h10 := hR (1 : Fin 5) (0 : Fin 5)
    have hlen : (C.wires (oneEach (1 : Fin 5) (0 : Fin 5))).length = 10 + C.gates.length := by
      change (wiresFrom C.gates _).length = _; rw [wiresFrom_length, oneEach_len]
    have hdef : C.eval (oneEach (1 : Fin 5) (0 : Fin 5)) = false := by
      unfold Circuit.eval; exact List.getD_eq_default _ _ (by omega)
    rw [hdef] at h10
    have hA10 : A257 (1 : Fin 5) (0 : Fin 5) = true := by decide
    rw [hA10] at h10
    exact Bool.noConfusion h10
  let jout := C.output - 10
  have hjout : jout < C.gates.length := by omega
  have hroot : C.output = 10 + jout := by omega
  have hslot := slot_bound C hF C.output jout hroot hjout
  have hG_le : (gAct C C.output).card ≤ 5 := by
    calc (gAct C C.output).card ≤ (Finset.range C.gates.length).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = C.gates.length := Finset.card_range _
      _ ≤ 5 := hsz
  have hIN_le : (iAct C C.output).card + (nAct C C.output).card ≤ 6 := by
    have := hslot.2; omega

  have hnAct_ne : nAct C C.output ≠ ∅ := by
    intro hemp
    have hmono_pt : ∀ (u1 v1 u2 v2 : Fin 5), A257 u1 v1 = true → A257 u2 v2 = false →
        ∃ i ∈ iAct C C.output, (oneEach u1 v1).getD i false = true ∧ (oneEach u2 v2).getD i false = false := by
      intro u1 v1 u2 v2 ht hf
      by_contra hno
      push Not at hno
      have hle_in : ∀ i ∈ iAct C C.output, (oneEach u1 v1).getD i false ≤ (oneEach u2 v2).getD i false := by
        intro i hi
        cases h1 : (oneEach u1 v1).getD i false with
        | false => exact Bool.false_le _
        | true =>
          cases h2 : (oneEach u2 v2).getD i false with
          | true => exact le_rfl
          | false => exact absurd h2 (hno i hi h1)
      have hle := reach_eval_mono C hF C.output hemp (oneEach u1 v1) (oneEach u2 v2)
        (oneEach_len u1 v1) (oneEach_len u2 v2) hle_in C.output (reachDown_top_mem C C.output C.gates.length)
      change C.eval (oneEach u1 v1) ≤ C.eval (oneEach u2 v2) at hle
      rw [hR u1 v1, hR u2 v2, ht, hf] at hle
      exact absurd hle (by decide)
    have hin1 : 1 ∈ iAct C C.output := by
      obtain ⟨i, hi, h1, h2⟩ := hmono_pt (1 : Fin 5) (0 : Fin 5) (0 : Fin 5) (0 : Fin 5) (by decide) (by decide)
      have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hor := oneEach_ne_or (1 : Fin 5) (0 : Fin 5) (0 : Fin 5) (0 : Fin 5) i hilt (by rw [h1, h2]; decide)
      have htf := oneEach_tf (1 : Fin 5) (0 : Fin 5) (0 : Fin 5) (0 : Fin 5) i hilt h1 h2
      have : i = 1 := by
        rcases hor with ⟨_, h⟩ | ⟨hne, _⟩
        · rcases htf with h' | h' <;> omega
        · exact absurd rfl hne
      rwa [← this]
    have hin_row : ∀ k : Fin 5, k.val ∈ ({2, 3, 4} : Finset ℕ) → k.val ∈ iAct C C.output := by
      intro k hk
      have hAt : A257 k (1 : Fin 5) = true := by revert k hk; decide
      obtain ⟨i, hi, h1, h2⟩ := hmono_pt k (1 : Fin 5) (0 : Fin 5) (1 : Fin 5) hAt (by decide)
      have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hor := oneEach_ne_or k (1 : Fin 5) (0 : Fin 5) (1 : Fin 5) i hilt (by rw [h1, h2]; decide)
      have htf := oneEach_tf k (1 : Fin 5) (0 : Fin 5) (1 : Fin 5) i hilt h1 h2
      have hk0 : k.val ≠ 0 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega
      have : i = k.val := by
        rcases hor with ⟨_, h⟩ | ⟨hne, _⟩
        · rcases htf with h' | h' <;> omega
        · exact absurd rfl hne
      rwa [← this]
    have hin_col : ∀ m : Fin 5, m.val ∈ ({1, 2, 3} : Finset ℕ) → 5 + m.val ∈ iAct C C.output := by
      intro m hm
      have hAt : A257 (2 : Fin 5) m = true := by revert m hm; decide
      obtain ⟨i, hi, h1, h2⟩ := hmono_pt (2 : Fin 5) m (2 : Fin 5) (0 : Fin 5) hAt (by decide)
      have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hor := oneEach_ne_or (2 : Fin 5) m (2 : Fin 5) (0 : Fin 5) i hilt (by rw [h1, h2]; decide)
      have htf := oneEach_tf (2 : Fin 5) m (2 : Fin 5) (0 : Fin 5) i hilt h1 h2
      have hm0 : m.val ≠ 0 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega
      have : i = 5 + m.val := by
        rcases hor with ⟨hne, _⟩ | ⟨_, h⟩
        · exact absurd rfl hne
        · rcases htf with h' | h' <;> omega
      rwa [← this]
    have hsub7 : ({1, 2, 3, 4, 6, 7, 8} : Finset ℕ) ⊆ iAct C C.output := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hin1
      · exact hin_row (2 : Fin 5) (by decide)
      · exact hin_row (3 : Fin 5) (by decide)
      · exact hin_row (4 : Fin 5) (by decide)
      · exact hin_col (1 : Fin 5) (by decide)
      · exact hin_col (2 : Fin 5) (by decide)
      · exact hin_col (3 : Fin 5) (by decide)
    have h7 : 7 ≤ (iAct C C.output).card := by
      calc 7 = ({1, 2, 3, 4, 6, 7, 8} : Finset ℕ).card := by decide
        _ ≤ (iAct C C.output).card := Finset.card_le_card hsub7
    omega
  have hnAct_pos : 1 ≤ (nAct C C.output).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hnAct_ne)
  have hI_le5 : (iAct C C.output).card ≤ 5 := by omega

  have h01 : 0 ∈ iAct C C.output ∨ 1 ∈ iAct C C.output := by
    obtain ⟨i, hi, hne⟩ := hdiff_in (1 : Fin 5) (0 : Fin 5) (0 : Fin 5) (0 : Fin 5) (by decide)
    have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hor := oneEach_ne_or (1 : Fin 5) (0 : Fin 5) (0 : Fin 5) (0 : Fin 5) i hilt hne
    have : i = 0 ∨ i = 1 := by
      rcases hor with ⟨_, h⟩ | ⟨h, _⟩
      · omega
      · exact absurd rfl h
    rcases this with rfl | rfl
    · exact Or.inl hi
    · exact Or.inr hi
  have h59 : 5 ∈ iAct C C.output ∨ 9 ∈ iAct C C.output := by
    obtain ⟨i, hi, hne⟩ := hdiff_in (1 : Fin 5) (0 : Fin 5) (1 : Fin 5) (4 : Fin 5) (by decide)
    have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hor := oneEach_ne_or (1 : Fin 5) (0 : Fin 5) (1 : Fin 5) (4 : Fin 5) i hilt hne
    have : i = 5 ∨ i = 9 := by
      rcases hor with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd rfl h
      · omega
    rcases this with rfl | rfl
    · exact Or.inl hi
    · exact Or.inr hi

  have hnot_all_row : ∃ k : Fin 5, k.val ∈ ({2, 3, 4} : Finset ℕ) ∧ k.val ∉ iAct C C.output := by
    by_contra hall
    push Not at hall
    have h2 : 2 ∈ iAct C C.output := hall (2 : Fin 5) (by decide)
    have h3 : 3 ∈ iAct C C.output := hall (3 : Fin 5) (by decide)
    have h4 : 4 ∈ iAct C C.output := hall (4 : Fin 5) (by decide)

    have h6not : 6 ∉ iAct C C.output := by
      intro h6
      rcases h01 with h0 | h1 <;> rcases h59 with h5 | h9
      · have : ({0, 2, 3, 4, 5, 6} : Finset ℕ) ⊆ iAct C C.output := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
        have h6c := Finset.card_le_card this; have hc : ({0, 2, 3, 4, 5, 6} : Finset ℕ).card = 6 := by decide
        omega
      · have : ({0, 2, 3, 4, 6, 9} : Finset ℕ) ⊆ iAct C C.output := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
        have h6c := Finset.card_le_card this; have hc : ({0, 2, 3, 4, 6, 9} : Finset ℕ).card = 6 := by decide
        omega
      · have : ({1, 2, 3, 4, 5, 6} : Finset ℕ) ⊆ iAct C C.output := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
        have h6c := Finset.card_le_card this; have hc : ({1, 2, 3, 4, 5, 6} : Finset ℕ).card = 6 := by decide
        omega
      · have : ({1, 2, 3, 4, 6, 9} : Finset ℕ) ⊆ iAct C C.output := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
        have h6c := Finset.card_le_card this; have hc : ({1, 2, 3, 4, 6, 9} : Finset ℕ).card = 6 := by decide
        omega
    have h5in : 5 ∈ iAct C C.output := by
      obtain ⟨i, hi, hne⟩ := hdiff_in (2 : Fin 5) (1 : Fin 5) (2 : Fin 5) (0 : Fin 5) (by decide)
      have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hor := oneEach_ne_or (2 : Fin 5) (1 : Fin 5) (2 : Fin 5) (0 : Fin 5) i hilt hne
      have : i = 5 ∨ i = 6 := by
        rcases hor with ⟨h, _⟩ | ⟨_, h⟩
        · exact absurd rfl h
        · omega
      rcases this with rfl | rfl
      · exact hi
      · exact absurd hi h6not
    have h9in : 9 ∈ iAct C C.output := by
      obtain ⟨i, hi, hne⟩ := hdiff_in (2 : Fin 5) (1 : Fin 5) (2 : Fin 5) (4 : Fin 5) (by decide)
      have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hor := oneEach_ne_or (2 : Fin 5) (1 : Fin 5) (2 : Fin 5) (4 : Fin 5) i hilt hne
      have : i = 6 ∨ i = 9 := by
        rcases hor with ⟨h, _⟩ | ⟨_, h⟩
        · exact absurd rfl h
        · omega
      rcases this with rfl | rfl
      · exact absurd hi h6not
      · exact hi
    rcases h01 with h0 | h1
    · have : ({0, 2, 3, 4, 5, 9} : Finset ℕ) ⊆ iAct C C.output := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      have h6c := Finset.card_le_card this; have hc : ({0, 2, 3, 4, 5, 9} : Finset ℕ).card = 6 := by decide
      omega
    · have : ({1, 2, 3, 4, 5, 9} : Finset ℕ) ⊆ iAct C C.output := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      have h6c := Finset.card_le_card this; have hc : ({1, 2, 3, 4, 5, 9} : Finset ℕ).card = 6 := by decide
      omega

  have hnot_all_col : ∃ m : Fin 5, m.val ∈ ({1, 2, 3} : Finset ℕ) ∧ 5 + m.val ∉ iAct C C.output := by
    by_contra hall
    push Not at hall
    have h6 : 6 ∈ iAct C C.output := hall (1 : Fin 5) (by decide)
    have h7 : 7 ∈ iAct C C.output := hall (2 : Fin 5) (by decide)
    have h8 : 8 ∈ iAct C C.output := hall (3 : Fin 5) (by decide)
    have h2not : 2 ∉ iAct C C.output := by
      intro h2
      rcases h01 with h0 | h1 <;> rcases h59 with h5 | h9
      · have : ({0, 2, 5, 6, 7, 8} : Finset ℕ) ⊆ iAct C C.output := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
        have h6c := Finset.card_le_card this; have hc : ({0, 2, 5, 6, 7, 8} : Finset ℕ).card = 6 := by decide
        omega
      · have : ({0, 2, 6, 7, 8, 9} : Finset ℕ) ⊆ iAct C C.output := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
        have h6c := Finset.card_le_card this; have hc : ({0, 2, 6, 7, 8, 9} : Finset ℕ).card = 6 := by decide
        omega
      · have : ({1, 2, 5, 6, 7, 8} : Finset ℕ) ⊆ iAct C C.output := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
        have h6c := Finset.card_le_card this; have hc : ({1, 2, 5, 6, 7, 8} : Finset ℕ).card = 6 := by decide
        omega
      · have : ({1, 2, 6, 7, 8, 9} : Finset ℕ) ⊆ iAct C C.output := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
        have h6c := Finset.card_le_card this; have hc : ({1, 2, 6, 7, 8, 9} : Finset ℕ).card = 6 := by decide
        omega
    have h0in : 0 ∈ iAct C C.output := by
      obtain ⟨i, hi, hne⟩ := hdiff_in (2 : Fin 5) (1 : Fin 5) (0 : Fin 5) (1 : Fin 5) (by decide)
      have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hor := oneEach_ne_or (2 : Fin 5) (1 : Fin 5) (0 : Fin 5) (1 : Fin 5) i hilt hne
      have : i = 0 ∨ i = 2 := by
        rcases hor with ⟨_, h⟩ | ⟨h, _⟩
        · omega
        · exact absurd rfl h
      rcases this with rfl | rfl
      · exact hi
      · exact absurd hi h2not
    have h1in : 1 ∈ iAct C C.output := by
      obtain ⟨i, hi, hne⟩ := hdiff_in (2 : Fin 5) (1 : Fin 5) (1 : Fin 5) (1 : Fin 5) (by decide)
      have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hor := oneEach_ne_or (2 : Fin 5) (1 : Fin 5) (1 : Fin 5) (1 : Fin 5) i hilt hne
      have : i = 1 ∨ i = 2 := by
        rcases hor with ⟨_, h⟩ | ⟨h, _⟩
        · omega
        · exact absurd rfl h
      rcases this with rfl | rfl
      · exact hi
      · exact absurd hi h2not
    rcases h59 with h5 | h9
    · have : ({0, 1, 5, 6, 7, 8} : Finset ℕ) ⊆ iAct C C.output := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      have h6c := Finset.card_le_card this; have hc : ({0, 1, 5, 6, 7, 8} : Finset ℕ).card = 6 := by decide
      omega
    · have : ({0, 1, 6, 7, 8, 9} : Finset ℕ) ⊆ iAct C C.output := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      have h6c := Finset.card_le_card this; have hc : ({0, 1, 6, 7, 8, 9} : Finset ℕ).card = 6 := by decide
      omega
  obtain ⟨k, hk_set, hk_not⟩ := hnot_all_row
  obtain ⟨m, hm_set, hm_not⟩ := hnot_all_col
  have hAkm : A257 k m = true :=
    (by decide : ∀ a b : Fin 5, a.val ∈ ({2, 3, 4} : Finset ℕ) → b.val ∈ ({1, 2, 3} : Finset ℕ) → A257 a b = true) k m hk_set hm_set
  have hA0m : A257 (0 : Fin 5) m = false :=
    (by decide : ∀ b : Fin 5, b.val ∈ ({1, 2, 3} : Finset ℕ) → A257 (0 : Fin 5) b = false) m hm_set
  have hA1m : A257 (1 : Fin 5) m = false :=
    (by decide : ∀ b : Fin 5, b.val ∈ ({1, 2, 3} : Finset ℕ) → A257 (1 : Fin 5) b = false) m hm_set
  have hAk0 : A257 k (0 : Fin 5) = false :=
    (by decide : ∀ a : Fin 5, a.val ∈ ({2, 3, 4} : Finset ℕ) → A257 a (0 : Fin 5) = false) k hk_set
  have hAk4 : A257 k (4 : Fin 5) = false :=
    (by decide : ∀ a : Fin 5, a.val ∈ ({2, 3, 4} : Finset ℕ) → A257 a (4 : Fin 5) = false) k hk_set
  have hA10 : A257 (1 : Fin 5) (0 : Fin 5) = true := by decide

  have h0in : 0 ∈ iAct C C.output := by
    obtain ⟨i, hi, hne⟩ := hdiff_in k m (0 : Fin 5) m (by rw [hAkm, hA0m]; decide)
    have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hor := oneEach_ne_or k m (0 : Fin 5) m i hilt hne
    have : i = 0 ∨ i = k.val := by
      rcases hor with ⟨_, h⟩ | ⟨h, _⟩
      · omega
      · exact absurd rfl h
    rcases this with rfl | rfl
    · exact hi
    · exact absurd hi hk_not
  have h1in : 1 ∈ iAct C C.output := by
    obtain ⟨i, hi, hne⟩ := hdiff_in k m (1 : Fin 5) m (by rw [hAkm, hA1m]; decide)
    have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hor := oneEach_ne_or k m (1 : Fin 5) m i hilt hne
    have : i = 1 ∨ i = k.val := by
      rcases hor with ⟨_, h⟩ | ⟨h, _⟩
      · omega
      · exact absurd rfl h
    rcases this with rfl | rfl
    · exact hi
    · exact absurd hi hk_not
  have h5in : 5 ∈ iAct C C.output := by
    obtain ⟨i, hi, hne⟩ := hdiff_in k m k (0 : Fin 5) (by rw [hAkm, hAk0]; decide)
    have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hor := oneEach_ne_or k m k (0 : Fin 5) i hilt hne
    have : i = 5 ∨ i = 5 + m.val := by
      rcases hor with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd rfl h
      · omega
    rcases this with rfl | rfl
    · exact hi
    · exact absurd hi hm_not
  have h9in : 9 ∈ iAct C C.output := by
    obtain ⟨i, hi, hne⟩ := hdiff_in k m k (4 : Fin 5) (by rw [hAkm, hAk4]; decide)
    have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hor := oneEach_ne_or k m k (4 : Fin 5) i hilt hne
    have : i = 9 ∨ i = 5 + m.val := by
      rcases hor with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd rfl h
      · omega
    rcases this with rfl | rfl
    · exact hi
    · exact absurd hi hm_not
  have h4in : 4 ≤ (iAct C C.output).card := by
    have hsub4 : ({0, 1, 5, 9} : Finset ℕ) ⊆ iAct C C.output := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    calc 4 = ({0, 1, 5, 9} : Finset ℕ).card := by decide
      _ ≤ (iAct C C.output).card := Finset.card_le_card hsub4

  have hnAct_eq1 : (nAct C C.output).card = 1 := by
    by_contra hne1
    have hn2 : 2 ≤ (nAct C C.output).card := by omega
    have hsum0 : ∑ w ∈ iAct C C.output ∪ ((gAct C C.output).erase jout).image (10 + ·),
        (mult C C.output w - 1) = 0 := by
      have := hslot.2; omega
    have hmult1 : ∀ w ∈ iAct C C.output ∪ ((gAct C C.output).erase jout).image (10 + ·),
        mult C C.output w = 1 := by
      intro w hw
      have h0 : mult C C.output w - 1 = 0 := (Finset.sum_eq_zero_iff.mp hsum0) w hw
      have h1 := hslot.1 w hw
      omega
    obtain ⟨pol, hpol⟩ := unate_of_mult_one C hF C.output jout 1 hroot hjout hmult1 C.output
      (reachDown_top_mem C C.output C.gates.length)
    have hk1_ne : (1 : ℕ) ≠ k.val := by simp only [Finset.mem_insert, Finset.mem_singleton] at hk_set; omega
    have hp1 := hpol (oneEach k (0 : Fin 5)) (oneEach (1 : Fin 5) (0 : Fin 5))
      (oneEach_len _ _) (oneEach_len _ _)
      (by
        intro i hi hine
        have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have hik : i ≠ k.val := fun h => hk_not (h ▸ hi)
        exact oneEach_eq_of k (0 : Fin 5) (1 : Fin 5) (0 : Fin 5) i hilt (Or.inr ⟨hik, hine⟩) (Or.inl rfl))
      (by rw [oneEach_getD _ _ 1 (by omega)]; simp only [show (1 : ℕ) < 5 by omega, ↓reduceIte, hk1_ne, decide_false])
      (by rw [oneEach_getD _ _ 1 (by omega)]; rfl)
    have hp2 := hpol (oneEach k m) (oneEach (1 : Fin 5) m)
      (oneEach_len _ _) (oneEach_len _ _)
      (by
        intro i hi hine
        have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have hik : i ≠ k.val := fun h => hk_not (h ▸ hi)
        exact oneEach_eq_of k m (1 : Fin 5) m i hilt (Or.inr ⟨hik, hine⟩) (Or.inl rfl))
      (by rw [oneEach_getD _ _ 1 (by omega)]; simp only [show (1 : ℕ) < 5 by omega, ↓reduceIte, hk1_ne, decide_false])
      (by rw [oneEach_getD _ _ 1 (by omega)]; rfl)
    change (if pol then C.eval (oneEach k (0 : Fin 5)) ≤ C.eval (oneEach (1 : Fin 5) (0 : Fin 5))
      else C.eval (oneEach (1 : Fin 5) (0 : Fin 5)) ≤ C.eval (oneEach k (0 : Fin 5))) at hp1
    change (if pol then C.eval (oneEach k m) ≤ C.eval (oneEach (1 : Fin 5) m)
      else C.eval (oneEach (1 : Fin 5) m) ≤ C.eval (oneEach k m)) at hp2
    rw [hR k (0 : Fin 5), hR (1 : Fin 5) (0 : Fin 5), hAk0, hA10] at hp1
    rw [hR k m, hR (1 : Fin 5) m, hAkm, hA1m] at hp2
    revert hp1 hp2; cases pol <;> decide

  obtain ⟨jnot, hjnot_eq⟩ := Finset.card_eq_one.mp hnAct_eq1
  have hjnot_mem : jnot ∈ nAct C C.output := by rw [hjnot_eq]; exact Finset.mem_singleton_self _
  have hjnot_G : jnot ∈ gAct C C.output := (Finset.mem_filter.mp hjnot_mem).1
  have hjnot_lt : jnot < C.gates.length := Finset.mem_range.mp (Finset.mem_filter.mp hjnot_G).1
  have hjnot_R : 10 + jnot ∈ reach C C.output := (Finset.mem_filter.mp hjnot_G).2
  have hjnot_op : (C.gates.getD jnot ⟨GateOp.or, []⟩).op = GateOp.not :=
    (isNot_eq_true _).mp (Finset.mem_filter.mp hjnot_mem).2

  have hle_km : ∀ (u v : Fin 5), (u = (0 : Fin 5) ∧ v = m) ∨ (u = (1 : Fin 5) ∧ v = m) ∨
      (u = k ∧ v = (0 : Fin 5)) ∨ (u = k ∧ v = (4 : Fin 5)) →
      ∀ i ∈ iAct C C.output, (oneEach k m).getD i false ≤ (oneEach u v).getD i false := by
    intro u v hor i hi
    have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hik : i ≠ k.val := fun h => hk_not (h ▸ hi)
    have him : i ≠ 5 + m.val := fun h => hm_not (h ▸ hi)
    exact oneEach_le_of k m u v i hilt (Or.inr hik) (Or.inr him)

  have hnot_forced : ∀ (u v : Fin 5), ((u = (0 : Fin 5) ∧ v = m) ∨ (u = (1 : Fin 5) ∧ v = m) ∨
      (u = k ∧ v = (0 : Fin 5)) ∨ (u = k ∧ v = (4 : Fin 5))) →
      (C.wires (oneEach k m)).getD (10 + jnot) false = true ∧
      (C.wires (oneEach u v)).getD (10 + jnot) false = false := by
    intro u v hor
    have hAuv : A257 u v = false := by
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hA0m
      · exact hA1m
      · exact hAk0
      · exact hAk4
    by_contra hbad
    have hle_not : (C.wires (oneEach k m)).getD (10 + jnot) false ≤
        (C.wires (oneEach u v)).getD (10 + jnot) false := by
      revert hbad; cases (C.wires (oneEach k m)).getD (10 + jnot) false <;> cases (C.wires (oneEach u v)).getD (10 + jnot) false <;> decide
    have hle_out := reach_eval_mono_one_not C hF C.output jnot hjnot_eq
      (oneEach k m) (oneEach u v) (oneEach_len _ _) (oneEach_len _ _)
      (hle_km u v hor) hle_not C.output (reachDown_top_mem C C.output C.gates.length)
    change C.eval (oneEach k m) ≤ C.eval (oneEach u v) at hle_out
    rw [hR k m, hR u v, hAkm, hAuv] at hle_out
    exact absurd hle_out (by decide)
  have hnot_km : (C.wires (oneEach k m)).getD (10 + jnot) false = true :=
    (hnot_forced (0 : Fin 5) m (Or.inl ⟨rfl, rfl⟩)).1
  have hnot_0m : (C.wires (oneEach (0 : Fin 5) m)).getD (10 + jnot) false = false :=
    (hnot_forced (0 : Fin 5) m (Or.inl ⟨rfl, rfl⟩)).2
  have hnot_1m : (C.wires (oneEach (1 : Fin 5) m)).getD (10 + jnot) false = false :=
    (hnot_forced (1 : Fin 5) m (Or.inr (Or.inl ⟨rfl, rfl⟩))).2
  have hnot_k0 : (C.wires (oneEach k (0 : Fin 5))).getD (10 + jnot) false = false :=
    (hnot_forced k (0 : Fin 5) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))).2
  have hnot_k4 : (C.wires (oneEach k (4 : Fin 5))).getD (10 + jnot) false = false :=
    (hnot_forced k (4 : Fin 5) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))).2

  have hel_not := effInputs_len_le hF hjnot_lt
  rw [hjnot_op] at hel_not
  simp only [isNot, ↓reduceIte] at hel_not
  have hex_a : ∃ a : ℕ, a < 10 + jnot ∧ effInputs (C.gates.getD jnot ⟨GateOp.or, []⟩) = [a] := by
    cases heff : effInputs (C.gates.getD jnot ⟨GateOp.or, []⟩) with
    | nil =>
      rw [circuit_wires_getD_gate C _ (oneEach_len _ _) jnot hjnot_lt, heff, hjnot_op] at hnot_0m
      simp [GateOp.eval] at hnot_0m
    | cons a tl =>
      have htl : tl = [] := by
        rw [heff] at hel_not; simp only [List.length_cons] at hel_not
        cases tl with | nil => rfl | cons _ _ => simp at hel_not
      subst htl
      by_cases ha : a < 10 + jnot
      · exact ⟨a, ha, rfl⟩
      · rw [circuit_wires_getD_gate C _ (oneEach_len _ _) jnot hjnot_lt, heff, hjnot_op] at hnot_0m
        simp [ha, GateOp.eval] at hnot_0m
  obtain ⟨a, ha_lt, ha_eff⟩ := hex_a
  have hval_not : ∀ x : List Bool, x.length = 10 →
      (C.wires x).getD (10 + jnot) false = !((C.wires x).getD a false) := by
    intro x hx
    rw [circuit_wires_getD_gate C x hx jnot hjnot_lt, ha_eff, hjnot_op]
    simp [ha_lt, GateOp.eval]
  have ha_km : (C.wires (oneEach k m)).getD a false = false := by
    have hv := hval_not (oneEach k m) (oneEach_len _ _); rw [hnot_km] at hv; revert hv; cases (C.wires (oneEach k m)).getD a false <;> decide
  have ha_0m : (C.wires (oneEach (0 : Fin 5) m)).getD a false = true := by
    have hv := hval_not (oneEach (0 : Fin 5) m) (oneEach_len _ _); rw [hnot_0m] at hv; revert hv; cases (C.wires (oneEach (0 : Fin 5) m)).getD a false <;> decide
  have ha_1m : (C.wires (oneEach (1 : Fin 5) m)).getD a false = true := by
    have hv := hval_not (oneEach (1 : Fin 5) m) (oneEach_len _ _); rw [hnot_1m] at hv; revert hv; cases (C.wires (oneEach (1 : Fin 5) m)).getD a false <;> decide
  have ha_k0 : (C.wires (oneEach k (0 : Fin 5))).getD a false = true := by
    have hv := hval_not (oneEach k (0 : Fin 5)) (oneEach_len _ _); rw [hnot_k0] at hv; revert hv; cases (C.wires (oneEach k (0 : Fin 5))).getD a false <;> decide
  have ha_k4 : (C.wires (oneEach k (4 : Fin 5))).getD a false = true := by
    have hv := hval_not (oneEach k (4 : Fin 5)) (oneEach_len _ _); rw [hnot_k4] at hv; revert hv; cases (C.wires (oneEach k (4 : Fin 5))).getD a false <;> decide

  have haR : a ∈ reach C C.output :=
    reach_closed C C.output jnot a hjnot_lt hjnot_R (by simp only [gateDeps, ha_eff, List.mem_filter, List.mem_cons, List.not_mem_nil, decide_eq_true_eq, or_false]; exact ⟨trivial, ha_lt⟩)
  have hnAct_a : nAct C a = ∅ := by
    ext j
    simp only [nAct, gAct, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
    intro hj1 hj2
    have hja : 10 + j ≤ a := reach_le_top C a (10 + j) hj1.2
    have hjR : 10 + j ∈ reach C C.output := reach_subset_of_mem C C.output a haR hj1.2
    have hm : j ∈ nAct C C.output := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj1.1, hjR⟩, hj2⟩
    rw [hjnot_eq, Finset.mem_singleton] at hm
    omega

  have ha_10 : (C.wires (oneEach (1 : Fin 5) (0 : Fin 5))).getD a false = true := by
    have hle_in : ∀ i ∈ iAct C a, (oneEach (1 : Fin 5) m).getD i false ≤ (oneEach (1 : Fin 5) (0 : Fin 5)).getD i false := by
      intro i hi
      have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hiR : i ∈ iAct C C.output := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hilt, reach_subset_of_mem C C.output a haR (Finset.mem_filter.mp hi).2⟩
      have him : i ≠ 5 + m.val := fun h => hm_not (h ▸ hiR)
      exact oneEach_le_of (1 : Fin 5) m (1 : Fin 5) (0 : Fin 5) i hilt (Or.inl rfl) (Or.inr him)
    have hle := reach_eval_mono C hF a hnAct_a (oneEach (1 : Fin 5) m) (oneEach (1 : Fin 5) (0 : Fin 5))
      (oneEach_len _ _) (oneEach_len _ _) hle_in a (reachDown_top_mem C a C.gates.length)
    rw [ha_1m] at hle
    exact Bool.eq_true_of_true_le hle
  have hnot_10 : (C.wires (oneEach (1 : Fin 5) (0 : Fin 5))).getD (10 + jnot) false = false := by
    rw [hval_not _ (oneEach_len _ _), ha_10]; rfl

  have hjout_ne_jnot : jout ≠ jnot := by
    intro heq
    have h1 := hR (1 : Fin 5) (0 : Fin 5)
    unfold Circuit.eval at h1
    rw [hroot, heq, hnot_10, hA10] at h1
    exact Bool.noConfusion h1

  have hdiff_a : ∀ (u1 v1 u2 v2 : Fin 5),
      (C.wires (oneEach u1 v1)).getD a false ≠ (C.wires (oneEach u2 v2)).getD a false →
      ∃ i ∈ iAct C a, (oneEach u1 v1).getD i false ≠ (oneEach u2 v2).getD i false := by
    intro u1 v1 u2 v2 hne
    by_contra hall
    push Not at hall
    exact hne (reach_eval_eq C a (oneEach u1 v1) (oneEach u2 v2)
      (oneEach_len _ _) (oneEach_len _ _) hall a (reachDown_top_mem C a C.gates.length))
  have ha_sub_I : iAct C a ⊆ iAct C C.output := fun i hi =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, reach_subset_of_mem C C.output a haR (Finset.mem_filter.mp hi).2⟩
  have h0a : 0 ∈ iAct C a := by
    obtain ⟨i, hi, hne⟩ := hdiff_a (0 : Fin 5) m k m (by rw [ha_0m, ha_km]; decide)
    have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hik : i ≠ k.val := fun h => hk_not (h ▸ ha_sub_I hi)
    have hor := oneEach_ne_or (0 : Fin 5) m k m i hilt hne
    have : i = 0 := by
      rcases hor with ⟨_, h⟩ | ⟨h, _⟩
      · omega
      · exact absurd rfl h
    rwa [← this]
  have h1a : 1 ∈ iAct C a := by
    obtain ⟨i, hi, hne⟩ := hdiff_a (1 : Fin 5) m k m (by rw [ha_1m, ha_km]; decide)
    have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hik : i ≠ k.val := fun h => hk_not (h ▸ ha_sub_I hi)
    have hor := oneEach_ne_or (1 : Fin 5) m k m i hilt hne
    have : i = 1 := by
      rcases hor with ⟨_, h⟩ | ⟨h, _⟩
      · omega
      · exact absurd rfl h
    rwa [← this]
  have h5a : 5 ∈ iAct C a := by
    obtain ⟨i, hi, hne⟩ := hdiff_a k (0 : Fin 5) k m (by rw [ha_k0, ha_km]; decide)
    have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have him : i ≠ 5 + m.val := fun h => hm_not (h ▸ ha_sub_I hi)
    have hor := oneEach_ne_or k (0 : Fin 5) k m i hilt hne
    have : i = 5 := by
      rcases hor with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd rfl h
      · omega
    rwa [← this]
  have h9a : 9 ∈ iAct C a := by
    obtain ⟨i, hi, hne⟩ := hdiff_a k (4 : Fin 5) k m (by rw [ha_k4, ha_km]; decide)
    have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have him : i ≠ 5 + m.val := fun h => hm_not (h ▸ ha_sub_I hi)
    have hor := oneEach_ne_or k (4 : Fin 5) k m i hilt hne
    have : i = 9 := by
      rcases hor with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd rfl h
      · omega
    rwa [← this]
  have ha_ge10 : 10 ≤ a := by
    by_contra hlt10
    have hsub : iAct C a ⊆ {a} := by
      intro i hi
      have hiR := (Finset.mem_filter.mp hi).2
      have hle := reach_le_top C a i hiR
      by_contra hne
      obtain ⟨j, _, hjR, _⟩ := reach_parent C a i hiR (fun h => hne (Finset.mem_singleton.mpr h))
      have := reach_le_top C a (10 + j) hjR
      omega
    have h4 : 4 ≤ (iAct C a).card := by
      have : ({0, 1, 5, 9} : Finset ℕ) ⊆ iAct C a := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      calc 4 = ({0, 1, 5, 9} : Finset ℕ).card := by decide
        _ ≤ (iAct C a).card := Finset.card_le_card this
    have h1 : (iAct C a).card ≤ 1 := by
      calc (iAct C a).card ≤ ({a} : Finset ℕ).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton a
    omega
  let ja := a - 10
  have hja_lt : ja < C.gates.length := by omega
  have ha_eq : a = 10 + ja := by omega
  have hslot_a := slot_bound C hF a ja ha_eq hja_lt
  have hIa_ge4 : 4 ≤ (iAct C a).card := by
    have : ({0, 1, 5, 9} : Finset ℕ) ⊆ iAct C a := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    calc 4 = ({0, 1, 5, 9} : Finset ℕ).card := by decide
      _ ≤ (iAct C a).card := Finset.card_le_card this
  have hGa_ge3 : 3 ≤ (gAct C a).card := by have := hslot_a.2; omega

  have hGa_sub : gAct C a ⊆ gAct C C.output := fun j hj =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, reach_subset_of_mem C C.output a haR (Finset.mem_filter.mp hj).2⟩
  have hjnot_notin_Ga : jnot ∉ gAct C a := by
    intro hm
    have := reach_le_top C a (10 + jnot) (Finset.mem_filter.mp hm).2
    omega

  have hjout_notin_Ga : jout ∉ gAct C a := by
    intro hm
    have h1 := reach_le_top C a (10 + jout) (Finset.mem_filter.mp hm).2
    have h2 := hroot ▸ reach_le_top C C.output (10 + jnot) hjnot_R
    omega
  have hjout_G : jout ∈ gAct C C.output :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjout, hroot ▸ reachDown_top_mem C C.output C.gates.length⟩
  have hGa_eq : gAct C C.output = insert jout (insert jnot (gAct C a)) := by
    have hsub : insert jout (insert jnot (gAct C a)) ⊆ gAct C C.output := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact hjout_G
      · rcases Finset.mem_insert.mp hj' with rfl | hj''
        · exact hjnot_G
        · exact hGa_sub hj''
    have hcard_ins : (insert jout (insert jnot (gAct C a))).card = (gAct C a).card + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hjout_ne_jnot, hjout_notin_Ga]),
          Finset.card_insert_of_notMem hjnot_notin_Ga]
    have hle := Finset.card_le_card hsub
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hGa_card3 : (gAct C a).card = 3 := by
    have hcard_ins : (insert jout (insert jnot (gAct C a))).card = (gAct C a).card + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hjout_ne_jnot, hjout_notin_Ga]),
          Finset.card_insert_of_notMem hjnot_notin_Ga]
    rw [hGa_eq] at hG_le
    omega

  have hmono_non_not : ∀ w ∈ reach C C.output, w < 10 + jout → w ≠ 10 + jnot → nAct C w = ∅ := by
    intro w hw hlt hne
    ext j
    simp only [nAct, gAct, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
    intro hj1 hj2
    have hjR : 10 + j ∈ reach C C.output := reach_subset_of_mem C C.output w hw hj1.2
    have hm : j ∈ nAct C C.output := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj1.1, hjR⟩, hj2⟩
    rw [hjnot_eq, Finset.mem_singleton] at hm
    rw [hm] at hj1
    have hle := reach_le_top C w (10 + jnot) hj1.2

    have hwG : w < 10 ∨ w - 10 ∈ gAct C C.output := by
      by_cases h10 : w < 10
      · exact Or.inl h10
      · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩)
        have : 10 + (w - 10) = w := by omega
        rwa [this]
    rcases hwG with h10 | hwG'
    · omega
    · rw [hGa_eq] at hwG'
      rcases Finset.mem_insert.mp hwG' with heq1 | hwG''
      · omega
      · rcases Finset.mem_insert.mp hwG'' with heq2 | hwGa
        · omega
        · have := reach_le_top C a (10 + (w - 10)) (Finset.mem_filter.mp hwGa).2
          omega

  have hmon_km_le : ∀ w ∈ reach C C.output, w < 10 + jout → w ≠ 10 + jnot →
      (C.wires (oneEach k m)).getD w false ≤ (C.wires (oneEach (0 : Fin 5) m)).getD w false := by
    intro w hw hlt hne
    have hnw := hmono_non_not w hw hlt hne
    refine reach_eval_mono C hF w hnw (oneEach k m) (oneEach (0 : Fin 5) m)
      (oneEach_len _ _) (oneEach_len _ _) ?_ w (reachDown_top_mem C w C.gates.length)
    intro i hi
    exact hle_km (0 : Fin 5) m (Or.inl ⟨rfl, rfl⟩) i
      (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, reach_subset_of_mem C C.output w hw (Finset.mem_filter.mp hi).2⟩)

  have hjout_op_ne : (C.gates.getD jout ⟨GateOp.or, []⟩).op ≠ GateOp.not := by
    intro heq
    have hm : jout ∈ nAct C C.output := Finset.mem_filter.mpr ⟨hjout_G, (isNot_eq_true _).mpr heq⟩
    rw [hjnot_eq, Finset.mem_singleton] at hm
    exact hjout_ne_jnot hm
  have hjout_mem : C.gates.getD jout ⟨GateOp.or, []⟩ ∈ C.gates := by
    rw [List.getD_eq_getElem _ _ hjout]; exact List.getElem_mem hjout
  have hjout_ao : (C.gates.getD jout ⟨GateOp.or, []⟩).op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := by
    rcases (hF _ hjout_mem).1 with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · exact absurd h3 hjout_op_ne
  have hel_out := effInputs_len_le hF hjout
  have hel_out2 : (effInputs (C.gates.getD jout ⟨GateOp.or, []⟩)).length ≤ 2 := by
    split_ifs at hel_out with h
    · exact absurd ((isNot_eq_true _).mp h) hjout_op_ne
    · exact hel_out

  have hout_eval : ∀ u v : Fin 5, (C.wires (oneEach u v)).getD (10 + jout) false = A257 u v := by
    intro u v
    have := hR u v
    unfold Circuit.eval at this
    rwa [hroot] at this
  have h10_out := hout_eval (1 : Fin 5) (0 : Fin 5)
  have hkm_out := hout_eval k m
  have h0m_out := hout_eval (0 : Fin 5) m
  have h1m_out := hout_eval (1 : Fin 5) m
  have hk0_out := hout_eval k (0 : Fin 5)
  rw [hA10] at h10_out; rw [hAkm] at hkm_out; rw [hA0m] at h0m_out; rw [hA1m] at h1m_out; rw [hAk0] at hk0_out

  have hout_step : ∀ x : List Bool, x.length = 10 →
      (C.wires x).getD (10 + jout) false =
        (C.gates.getD jout ⟨GateOp.or, []⟩).op.eval
          ((effInputs (C.gates.getD jout ⟨GateOp.or, []⟩)).map
            (fun u => if u < 10 + jout then (C.wires x).getD u false else false)) :=
    fun x hx => circuit_wires_getD_gate C x hx jout hjout

  have hex_w2 : ∃ w2 : ℕ, w2 ∈ reach C a ∧
      (C.wires (oneEach (1 : Fin 5) (0 : Fin 5))).getD w2 false = true ∧
      (C.wires (oneEach (1 : Fin 5) m)).getD w2 false = false ∧
      (C.wires (oneEach k (0 : Fin 5))).getD w2 false = false ∧
      (C.wires (oneEach k m)).getD w2 false = false := by
    rcases hjout_ao with hop | hop
    ·

      have hall_km : ∀ u ∈ effInputs (C.gates.getD jout ⟨GateOp.or, []⟩),
          (if u < 10 + jout then (C.wires (oneEach k m)).getD u false else false) = true := by
        rw [hout_step _ (oneEach_len _ _), hop] at hkm_out
        simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq] at hkm_out
        intro u hu
        exact hkm_out _ ⟨u, hu, rfl⟩
      have hall_10 : ∀ u ∈ effInputs (C.gates.getD jout ⟨GateOp.or, []⟩),
          (if u < 10 + jout then (C.wires (oneEach (1 : Fin 5) (0 : Fin 5))).getD u false else false) = true := by
        rw [hout_step _ (oneEach_len _ _), hop] at h10_out
        simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq] at h10_out
        intro u hu
        exact h10_out _ ⟨u, hu, rfl⟩
      have hex_0m : ∃ u ∈ effInputs (C.gates.getD jout ⟨GateOp.or, []⟩),
          (if u < 10 + jout then (C.wires (oneEach (0 : Fin 5) m)).getD u false else false) = false := by
        rw [hout_step _ (oneEach_len _ _), hop] at h0m_out
        by_contra hno
        push Not at hno
        have hallt : GateOp.and.eval ((effInputs (C.gates.getD jout ⟨GateOp.or, []⟩)).map
            (fun u => if u < 10 + jout then (C.wires (oneEach (0 : Fin 5) m)).getD u false else false)) = true := by
          simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]
          rintro _ ⟨u, hu, rfl⟩
          exact Bool.eq_true_of_not_eq_false (hno u hu)
        rw [hallt] at h0m_out; exact Bool.noConfusion h0m_out
      obtain ⟨u, hu, hu0m⟩ := hex_0m
      have hukm := hall_km u hu
      have hult : u < 10 + jout := by by_contra h; simp [h] at hukm
      simp only [hult, ↓reduceIte] at hukm hu0m
      have huR : u ∈ reach C C.output :=
        reach_closed C C.output jout u hjout (hroot ▸ reachDown_top_mem C C.output C.gates.length)
          (by simp only [gateDeps, List.mem_filter, decide_eq_true_eq]; exact ⟨hu, hult⟩)
      have hunot : u = 10 + jnot := by
        by_contra hne
        have hle := hmon_km_le u huR hult hne
        rw [hukm, hu0m] at hle
        exact absurd hle (by decide)
      have hu10 := hall_10 u hu
      rw [if_pos hult, hunot, hnot_10] at hu10
      exact Bool.noConfusion hu10
    ·

      have hex_10 : ∃ w2 ∈ effInputs (C.gates.getD jout ⟨GateOp.or, []⟩),
          (if w2 < 10 + jout then (C.wires (oneEach (1 : Fin 5) (0 : Fin 5))).getD w2 false else false) = true := by
        rw [hout_step _ (oneEach_len _ _), hop] at h10_out
        simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq] at h10_out
        obtain ⟨_, ⟨w2, hw2, rfl⟩, ht⟩ := h10_out
        exact ⟨w2, hw2, ht⟩
      obtain ⟨w2, hw2_mem, hw2_10⟩ := hex_10
      have hw2_lt : w2 < 10 + jout := by by_contra h; simp [h] at hw2_10
      simp only [hw2_lt, ↓reduceIte] at hw2_10
      have hw2_false_of : ∀ u v : Fin 5, (C.wires (oneEach u v)).getD (10 + jout) false = false →
          (C.wires (oneEach u v)).getD w2 false = false := by
        intro u v hf
        rw [hout_step _ (oneEach_len _ _), hop] at hf
        by_contra ht
        have ht' : (C.wires (oneEach u v)).getD w2 false = true := by
          exact Bool.eq_true_of_not_eq_false ht
        have htr : GateOp.or.eval ((effInputs (C.gates.getD jout ⟨GateOp.or, []⟩)).map
            (fun z => if z < 10 + jout then (C.wires (oneEach u v)).getD z false else false)) = true := by
          simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
          exact ⟨true, ⟨w2, hw2_mem, by simp only [hw2_lt, ↓reduceIte, ht']⟩, rfl⟩
        rw [htr] at hf; exact Bool.noConfusion hf
      have hw2_0m := hw2_false_of (0 : Fin 5) m h0m_out
      have hw2_1m := hw2_false_of (1 : Fin 5) m h1m_out
      have hw2_k0 := hw2_false_of k (0 : Fin 5) hk0_out
      have hw2_ne_not : w2 ≠ 10 + jnot := by
        intro heq; rw [heq, hnot_10] at hw2_10; exact Bool.noConfusion hw2_10
      have hw2_R : w2 ∈ reach C C.output :=
        reach_closed C C.output jout w2 hjout (hroot ▸ reachDown_top_mem C C.output C.gates.length)
          (by simp only [gateDeps, List.mem_filter, decide_eq_true_eq]; exact ⟨hw2_mem, hw2_lt⟩)
      have hw2_km : (C.wires (oneEach k m)).getD w2 false = false := by
        have hle := hmon_km_le w2 hw2_R hw2_lt hw2_ne_not
        rw [hw2_0m] at hle
        revert hle; cases (C.wires (oneEach k m)).getD w2 false <;> decide
      have hw2_ge10 : 10 ≤ w2 := by
        by_contra hlt10
        have hw2lt10 : w2 < 10 := Nat.lt_of_not_le hlt10
        rw [circuit_wires_getD_input C _ _ (by rw [oneEach_len]; exact hw2lt10)] at hw2_10 hw2_1m hw2_k0
        have h1 := oneEach_ne_or (1 : Fin 5) (0 : Fin 5) (1 : Fin 5) m w2 hw2lt10 (by rw [hw2_10, hw2_1m]; decide)
        have h2 := oneEach_ne_or (1 : Fin 5) (0 : Fin 5) k (0 : Fin 5) w2 hw2lt10 (by rw [hw2_10, hw2_k0]; decide)
        have hm0 : m.val ≠ 0 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hm_set; omega
        have hk1 : k.val ≠ 1 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hk_set; omega
        rcases h1 with ⟨h, _⟩ | ⟨_, h1'⟩
        · exact absurd rfl h
        · rcases h2 with ⟨_, h2'⟩ | ⟨h, _⟩
          · omega
          · exact absurd rfl h
      have hw2_G : w2 - 10 ∈ gAct C C.output := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        have : 10 + (w2 - 10) = w2 := by omega
        rwa [this]
      rw [hGa_eq] at hw2_G
      have hw2_Ra : w2 ∈ reach C a := by
        rcases Finset.mem_insert.mp hw2_G with h1 | h'
        · omega
        · rcases Finset.mem_insert.mp h' with h2 | h3
          · omega
          · have hmem := (Finset.mem_filter.mp h3).2
            have : 10 + (w2 - 10) = w2 := by omega
            rwa [this] at hmem
      exact ⟨w2, hw2_Ra, hw2_10, hw2_1m, hw2_k0, hw2_km⟩
  obtain ⟨w2, hw2_Ra, hw2_10, hw2_1m, hw2_k0, hw2_km⟩ := hex_w2

  have h1_w2 : 1 ∈ reach C w2 := by
    by_contra hnot1
    have hagree : ∀ i ∈ iAct C w2, (oneEach (1 : Fin 5) (0 : Fin 5)).getD i false =
        (oneEach k (0 : Fin 5)).getD i false := by
      intro i hi
      have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hi_in_out : i ∈ iAct C C.output := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hilt, reach_subset_of_mem C C.output a haR (reach_subset_of_mem C a w2 hw2_Ra (Finset.mem_filter.mp hi).2)⟩
      have hik : i ≠ k.val := fun h => hk_not (h ▸ hi_in_out)
      have hi1 : i ≠ 1 := fun h => hnot1 (h ▸ (Finset.mem_filter.mp hi).2)
      exact oneEach_eq_of (1 : Fin 5) (0 : Fin 5) k (0 : Fin 5) i hilt (Or.inr ⟨hi1, hik⟩) (Or.inl rfl)
    have heq := reach_eval_eq C w2 (oneEach (1 : Fin 5) (0 : Fin 5)) (oneEach k (0 : Fin 5))
      (oneEach_len _ _) (oneEach_len _ _) hagree w2 (reachDown_top_mem C w2 C.gates.length)
    rw [hw2_10, hw2_k0] at heq
    exact Bool.noConfusion heq

  have hw2_ne_a : w2 ≠ a := by
    intro heq; rw [heq, ha_1m] at hw2_1m; exact Bool.noConfusion hw2_1m

  have hmult_a1 : ∀ w ∈ iAct C a ∪ ((gAct C a).erase ja).image (10 + ·), mult C a w = 1 := by
    have hsum0 : ∑ w ∈ iAct C a ∪ ((gAct C a).erase ja).image (10 + ·), (mult C a w - 1) = 0 := by
      have := hslot_a.2; omega
    intro w hw
    have h0 := (Finset.sum_eq_zero_iff.mp hsum0) w hw
    have h1 := hslot_a.1 w hw
    omega

  have hcut : ∀ j ∈ gAct C a, 10 + j ∉ reach C w2 → ∀ u ∈ gateDeps C j, u ≠ w2 → u ∉ reach C w2 := by
    intro j hjG hjnw2 u hudep hunew2 huw2
    obtain ⟨j2, hj2lt, hj2_w2, huj2⟩ := reach_parent C w2 u huw2 hunew2
    have hj2G : j2 ∈ gAct C a := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hj2lt, reach_subset_of_mem C a w2 hw2_Ra hj2_w2⟩
    have hne : j ≠ j2 := fun heq => hjnw2 (heq ▸ hj2_w2)
    have huR_a : u ∈ reach C a := reach_subset_of_mem C a w2 hw2_Ra huw2
    have hule : u ≤ w2 := reach_le_top C w2 u huw2
    have hw2_le : w2 ≤ a := reach_le_top C a w2 hw2_Ra
    have hu_lt_a : u < a := by
      rcases lt_or_eq_of_le hule with hlt | rfl
      · omega
      · exact absurd rfl hunew2
    have hu_in_Wa : u ∈ iAct C a ∪ ((gAct C a).erase ja).image (10 + ·) := by
      by_cases h10 : u < 10
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h10, huR_a⟩)
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u - 10, ?_, by omega⟩)
        refine Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
        have : 10 + (u - 10) = u := by omega
        rwa [this]
    have hmu1 := hmult_a1 u hu_in_Wa
    have hsub : ({j, j2} : Finset ℕ) ⊆ gAct C a := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hjG
      · rw [Finset.mem_singleton.mp hx']; exact hj2G
    have hsum2 := Finset.sum_le_sum_of_subset (f := fun j' => (gateDeps C j').count u) hsub
    rw [Finset.sum_pair hne] at hsum2
    have hc1 : 1 ≤ (gateDeps C j).count u := List.count_pos_iff.mpr hudep
    have hc2 : 1 ≤ (gateDeps C j2).count u := List.count_pos_iff.mpr huj2
    change (gateDeps C j).count u + (gateDeps C j2).count u ≤ mult C a u at hsum2
    omega
  have ha_notin_w2 : a ∉ reach C w2 := by
    intro hm
    have h1 := reach_le_top C w2 a hm
    have h2 := reach_le_top C a w2 hw2_Ra
    exact hw2_ne_a (le_antisymm h2 h1)
  have h1_ne_w2 : (1 : ℕ) ≠ w2 := by
    intro heq
    rw [← heq, circuit_wires_getD_input C _ _ (by rw [oneEach_len]; omega),
        oneEach_getD _ _ 1 (by omega)] at hw2_1m
    simp at hw2_1m
  have heq_a := reach_eval_eq_outside C a w2 1 hcut h1_w2 h1_ne_w2
    (oneEach (1 : Fin 5) m) (oneEach k m) (oneEach_len _ _) (oneEach_len _ _)
    (by
      intro i hi hine
      have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hik : i ≠ k.val := fun h => hk_not (h ▸ ha_sub_I hi)
      exact oneEach_eq_of (1 : Fin 5) m k m i hilt (Or.inr ⟨hine, hik⟩) (Or.inl rfl))
    (by rw [hw2_1m, hw2_km])
    a (reachDown_top_mem C a C.gates.length) (Or.inr ha_notin_w2)
  rw [ha_1m, ha_km] at heq_a
  exact Bool.noConfusion heq_a

end PEqualNP.Outside.L_clb_257

open PEqualNP.Outside.L_clb_257 in
theorem PEqualNP.Outside.L_clb_257 : let A : Fin 5 → Fin 5 → Bool := fun u v => (15153184 : ℕ).testBit (5 * u.val + v.val)
(∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size = 6 ∧ PEqualNP.Represents.Represents A C) ∧
  ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.Represents.Represents A C → 6 ≤ C.size := by
  refine ⟨⟨wit257, wit257_fan, rfl, wit257_rep⟩, fun C hF hR => lb_257 C hF hR⟩
