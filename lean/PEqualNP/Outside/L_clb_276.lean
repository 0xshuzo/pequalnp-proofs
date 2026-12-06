import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_276

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

private def A276 (u v : Fin 5) : Bool :=
  (33519649 : ℕ).testBit (5 * u.val + v.val)

private def wit276 : Circuit :=
  { gates :=
      [ { op := GateOp.or, inputs := [2, 3] }
      , { op := GateOp.or, inputs := [10, 5] }
      , { op := GateOp.or, inputs := [11, 4] }
      , { op := GateOp.and, inputs := [10, 5] }
      , { op := GateOp.not, inputs := [13] }
      , { op := GateOp.and, inputs := [12, 14] } ]
    output := 15 }

private lemma wit276_fan : FanInTwo wit276 := by
  intro g hg
  simp only [wit276, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma wit276_rep : Represents A276 wit276 := by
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

private lemma lb_276 (C : Circuit) (hF : FanInTwo C) (hR : Represents A276 C) : 6 ≤ C.size := by
  by_contra hlt6
  have hlt6' : C.size < 6 := Nat.lt_of_not_le hlt6
  have hsz : C.gates.length ≤ 5 := by unfold Circuit.size at hlt6'; omega
  have hdiff_in : ∀ (u1 v1 u2 v2 : Fin 5), A276 u1 v1 ≠ A276 u2 v2 →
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
    have h00 := hR (0 : Fin 5) (0 : Fin 5)
    have h21 := hR (2 : Fin 5) (1 : Fin 5)
    have h01 := hR (0 : Fin 5) (1 : Fin 5)
    unfold Circuit.eval at h00 h21 h01
    rw [circuit_wires_getD_input C _ _ (by rw [oneEach_len]; exact hlt10')] at h00 h21 h01
    have hA00 : A276 (0 : Fin 5) (0 : Fin 5) = true := by decide
    have hA21 : A276 (2 : Fin 5) (1 : Fin 5) = true := by decide
    have hA01 : A276 (0 : Fin 5) (1 : Fin 5) = false := by decide
    rw [hA00] at h00; rw [hA21] at h21; rw [hA01] at h01
    have h1 := oneEach_tf (0 : Fin 5) (0 : Fin 5) (0 : Fin 5) (1 : Fin 5) C.output hlt10' h00 h01
    have h2 := oneEach_tf (2 : Fin 5) (1 : Fin 5) (0 : Fin 5) (1 : Fin 5) C.output hlt10' h21 h01
    have h1' : C.output = 0 ∨ C.output = 5 := h1
    have h2' : C.output = 2 ∨ C.output = 6 := h2
    omega
  have hout_lt : C.output < 10 + C.gates.length := by
    by_contra hge
    have h00 := hR (0 : Fin 5) (0 : Fin 5)
    have hlen : (C.wires (oneEach (0 : Fin 5) (0 : Fin 5))).length = 10 + C.gates.length := by
      change (wiresFrom C.gates _).length = _; rw [wiresFrom_length, oneEach_len]
    have hdef : C.eval (oneEach (0 : Fin 5) (0 : Fin 5)) = false := by
      unfold Circuit.eval; exact List.getD_eq_default _ _ (by omega)
    rw [hdef] at h00
    have hA00 : A276 (0 : Fin 5) (0 : Fin 5) = true := by decide
    rw [hA00] at h00
    exact Bool.noConfusion h00
  let jout := C.output - 10
  have hjout : jout < C.gates.length := by omega
  have htop : C.output = 10 + jout := by omega
  have hslot := slot_bound C hF C.output jout htop hjout
  have hG_le : (gAct C C.output).card ≤ 5 := by
    calc (gAct C C.output).card ≤ (Finset.range C.gates.length).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = C.gates.length := Finset.card_range _
      _ ≤ 5 := hsz
  have hIN_le : (iAct C C.output).card + (nAct C C.output).card ≤ 6 := by
    have := hslot.2; omega
  have hrows : ({0, 1, 2, 3} : Finset ℕ) ⊆ iAct C C.output ∨
      ({0, 1, 4} : Finset ℕ) ⊆ iAct C C.output ∨ ({2, 3, 4} : Finset ℕ) ⊆ iAct C C.output := by
    by_cases h4 : 4 ∈ iAct C C.output
    · by_cases h01 : 0 ∈ iAct C C.output ∧ 1 ∈ iAct C C.output
      · right; left
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h01.1
        · exact h01.2
        · exact h4
      · right; right
        have hex01 : ∃ a : Fin 5, (a = (0 : Fin 5) ∨ a = (1 : Fin 5)) ∧ a.val ∉ iAct C C.output := by
          by_cases h0 : 0 ∈ iAct C C.output
          · exact ⟨(1 : Fin 5), Or.inr rfl, fun h1 => h01 ⟨h0, h1⟩⟩
          · exact ⟨(0 : Fin 5), Or.inl rfl, h0⟩
        obtain ⟨a, ha_or, ha_not⟩ := hex01
        have hAa0 : A276 a (0 : Fin 5) = true := by rcases ha_or with rfl | rfl <;> decide
        have h2 : 2 ∈ iAct C C.output := by
          obtain ⟨i, hi, hne⟩ := hdiff_in a (0 : Fin 5) (2 : Fin 5) (0 : Fin 5) (by rw [hAa0]; decide)
          have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          have hor := oneEach_ne_or a (0 : Fin 5) (2 : Fin 5) (0 : Fin 5) i hilt hne
          have : i = a.val ∨ i = 2 := by
            rcases hor with ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · exact absurd rfl h
          rcases this with rfl | rfl
          · exact absurd hi ha_not
          · exact hi
        have h3 : 3 ∈ iAct C C.output := by
          obtain ⟨i, hi, hne⟩ := hdiff_in a (0 : Fin 5) (3 : Fin 5) (0 : Fin 5) (by rw [hAa0]; decide)
          have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          have hor := oneEach_ne_or a (0 : Fin 5) (3 : Fin 5) (0 : Fin 5) i hilt hne
          have : i = a.val ∨ i = 3 := by
            rcases hor with ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · exact absurd rfl h
          rcases this with rfl | rfl
          · exact absurd hi ha_not
          · exact hi
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
    · left
      have h0 : 0 ∈ iAct C C.output := by
        obtain ⟨i, hi, hne⟩ := hdiff_in (0 : Fin 5) (1 : Fin 5) (4 : Fin 5) (1 : Fin 5) (by decide)
        have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have hor := oneEach_ne_or (0 : Fin 5) (1 : Fin 5) (4 : Fin 5) (1 : Fin 5) i hilt hne
        have : i = 0 ∨ i = 4 := by
          rcases hor with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd rfl h
        rcases this with rfl | rfl
        · exact hi
        · exact absurd hi h4
      have h1 : 1 ∈ iAct C C.output := by
        obtain ⟨i, hi, hne⟩ := hdiff_in (1 : Fin 5) (1 : Fin 5) (4 : Fin 5) (1 : Fin 5) (by decide)
        have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have hor := oneEach_ne_or (1 : Fin 5) (1 : Fin 5) (4 : Fin 5) (1 : Fin 5) i hilt hne
        have : i = 1 ∨ i = 4 := by
          rcases hor with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd rfl h
        rcases this with rfl | rfl
        · exact hi
        · exact absurd hi h4
      have h2 : 2 ∈ iAct C C.output := by
        obtain ⟨i, hi, hne⟩ := hdiff_in (2 : Fin 5) (0 : Fin 5) (4 : Fin 5) (0 : Fin 5) (by decide)
        have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have hor := oneEach_ne_or (2 : Fin 5) (0 : Fin 5) (4 : Fin 5) (0 : Fin 5) i hilt hne
        have : i = 2 ∨ i = 4 := by
          rcases hor with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd rfl h
        rcases this with rfl | rfl
        · exact hi
        · exact absurd hi h4
      have h3 : 3 ∈ iAct C C.output := by
        obtain ⟨i, hi, hne⟩ := hdiff_in (3 : Fin 5) (0 : Fin 5) (4 : Fin 5) (0 : Fin 5) (by decide)
        have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have hor := oneEach_ne_or (3 : Fin 5) (0 : Fin 5) (4 : Fin 5) (0 : Fin 5) i hilt hne
        have : i = 3 ∨ i = 4 := by
          rcases hor with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd rfl h
        rcases this with rfl | rfl
        · exact hi
        · exact absurd hi h4
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hrow_card : 3 ≤ ((iAct C C.output).filter (· < 5)).card := by
    rcases hrows with hsub | hsub | hsub
    · have hf : ({0, 1, 2, 3} : Finset ℕ) ⊆ (iAct C C.output).filter (· < 5) := fun x hx =>
        Finset.mem_filter.mpr ⟨hsub hx, by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega⟩
      have h4c := Finset.card_le_card hf
      have hc : ({0, 1, 2, 3} : Finset ℕ).card = 4 := by decide
      omega
    · have hf : ({0, 1, 4} : Finset ℕ) ⊆ (iAct C C.output).filter (· < 5) := fun x hx =>
        Finset.mem_filter.mpr ⟨hsub hx, by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega⟩
      have h3c := Finset.card_le_card hf
      have hc : ({0, 1, 4} : Finset ℕ).card = 3 := by decide
      omega
    · have hf : ({2, 3, 4} : Finset ℕ) ⊆ (iAct C C.output).filter (· < 5) := fun x hx =>
        Finset.mem_filter.mpr ⟨hsub hx, by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega⟩
      have h3c := Finset.card_le_card hf
      have hc : ({2, 3, 4} : Finset ℕ).card = 3 := by decide
      omega
  have hdisj_rc : Disjoint ((iAct C C.output).filter (· < 5)) ((iAct C C.output).filter (5 ≤ ·)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hcard_split : ((iAct C C.output).filter (· < 5)).card + ((iAct C C.output).filter (5 ≤ ·)).card ≤ (iAct C C.output).card := by
    rw [← Finset.card_union_of_disjoint hdisj_rc]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have h5in : 5 ∈ iAct C C.output := by
    by_contra h5not
    have h69 : ∀ m : Fin 5, m.val ∈ ({1, 2, 3, 4} : Finset ℕ) → 5 + m.val ∈ iAct C C.output := by
      intro m hm
      have hA0m : A276 (0 : Fin 5) m = false :=
        (by decide : ∀ b : Fin 5, b.val ∈ ({1, 2, 3, 4} : Finset ℕ) → A276 (0 : Fin 5) b = false) m hm
      obtain ⟨i, hi, hne⟩ := hdiff_in (0 : Fin 5) (0 : Fin 5) (0 : Fin 5) m (by rw [hA0m]; decide)
      have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hor := oneEach_ne_or (0 : Fin 5) (0 : Fin 5) (0 : Fin 5) m i hilt hne
      have : i = 5 ∨ i = 5 + m.val := by
        rcases hor with ⟨h, _⟩ | ⟨_, h⟩
        · exact absurd rfl h
        · exact h
      rcases this with rfl | rfl
      · exact absurd hi h5not
      · exact hi
    have hf : ({6, 7, 8, 9} : Finset ℕ) ⊆ (iAct C C.output).filter (5 ≤ ·) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨h69 (1 : Fin 5) (by decide), by omega⟩
      · exact Finset.mem_filter.mpr ⟨h69 (2 : Fin 5) (by decide), by omega⟩
      · exact Finset.mem_filter.mpr ⟨h69 (3 : Fin 5) (by decide), by omega⟩
      · exact Finset.mem_filter.mpr ⟨h69 (4 : Fin 5) (by decide), by omega⟩
    have h4c := Finset.card_le_card hf
    have hc : ({6, 7, 8, 9} : Finset ℕ).card = 4 := by decide
    omega
  have hex_m : ∃ m : Fin 5, m.val ∈ ({1, 2, 3, 4} : Finset ℕ) ∧ 5 + m.val ∉ iAct C C.output := by
    by_contra hall
    push Not at hall
    have hf : ({5, 6, 7, 8, 9} : Finset ℕ) ⊆ (iAct C C.output).filter (5 ≤ ·) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨h5in, by omega⟩
      · exact Finset.mem_filter.mpr ⟨hall (1 : Fin 5) (by decide), by omega⟩
      · exact Finset.mem_filter.mpr ⟨hall (2 : Fin 5) (by decide), by omega⟩
      · exact Finset.mem_filter.mpr ⟨hall (3 : Fin 5) (by decide), by omega⟩
      · exact Finset.mem_filter.mpr ⟨hall (4 : Fin 5) (by decide), by omega⟩
    have h5c := Finset.card_le_card hf
    have hc : ({5, 6, 7, 8, 9} : Finset ℕ).card = 5 := by decide
    omega
  obtain ⟨m, hm_set, hm_not⟩ := hex_m
  have hA0m : A276 (0 : Fin 5) m = false :=
    (by decide : ∀ b : Fin 5, b.val ∈ ({1, 2, 3, 4} : Finset ℕ) → A276 (0 : Fin 5) b = false) m hm_set
  have hA1m : A276 (1 : Fin 5) m = false :=
    (by decide : ∀ b : Fin 5, b.val ∈ ({1, 2, 3, 4} : Finset ℕ) → A276 (1 : Fin 5) b = false) m hm_set
  have hA2m : A276 (2 : Fin 5) m = true :=
    (by decide : ∀ b : Fin 5, b.val ∈ ({1, 2, 3, 4} : Finset ℕ) → A276 (2 : Fin 5) b = true) m hm_set
  have hA3m : A276 (3 : Fin 5) m = true :=
    (by decide : ∀ b : Fin 5, b.val ∈ ({1, 2, 3, 4} : Finset ℕ) → A276 (3 : Fin 5) b = true) m hm_set
  have hA4m : A276 (4 : Fin 5) m = true :=
    (by decide : ∀ b : Fin 5, b.val ∈ ({1, 2, 3, 4} : Finset ℕ) → A276 (4 : Fin 5) b = true) m hm_set
  have hA00 : A276 (0 : Fin 5) (0 : Fin 5) = true := by decide
  have hA10 : A276 (1 : Fin 5) (0 : Fin 5) = true := by decide
  have hA20 : A276 (2 : Fin 5) (0 : Fin 5) = false := by decide
  have hA30 : A276 (3 : Fin 5) (0 : Fin 5) = false := by decide
  have hA40 : A276 (4 : Fin 5) (0 : Fin 5) = true := by decide
  have hI_ge4 : 4 ≤ (iAct C C.output).card := by
    have h5f : 1 ≤ ((iAct C C.output).filter (5 ≤ ·)).card :=
      Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨h5in, by omega⟩⟩
    omega
  have hnAct_ne : nAct C C.output ≠ ∅ := by
    intro hemp
    have hle_in : ∀ i ∈ iAct C C.output, (oneEach (2 : Fin 5) m).getD i false ≤ (oneEach (2 : Fin 5) (0 : Fin 5)).getD i false := by
      intro i hi
      have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have him : i ≠ 5 + m.val := fun h => hm_not (h ▸ hi)
      exact oneEach_le_of (2 : Fin 5) m (2 : Fin 5) (0 : Fin 5) i hilt (Or.inl rfl) (Or.inr him)
    have hle := reach_eval_mono C hF C.output hemp (oneEach (2 : Fin 5) m) (oneEach (2 : Fin 5) (0 : Fin 5))
      (oneEach_len _ _) (oneEach_len _ _) hle_in C.output (reachDown_top_mem C C.output C.gates.length)
    change C.eval (oneEach (2 : Fin 5) m) ≤ C.eval (oneEach (2 : Fin 5) (0 : Fin 5)) at hle
    rw [hR (2 : Fin 5) m, hR (2 : Fin 5) (0 : Fin 5), hA2m, hA20] at hle
    exact absurd hle (by decide)
  have hnAct_pos : 1 ≤ (nAct C C.output).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hnAct_ne)
  have hnot_sum0 : ∑ w ∈ iAct C C.output ∪ ((gAct C C.output).erase jout).image (10 + ·), (mult C C.output w - 1) ≠ 0 := by
    intro hsum0
    have hmult1 : ∀ w ∈ iAct C C.output ∪ ((gAct C C.output).erase jout).image (10 + ·), mult C C.output w = 1 := by
      intro w hw
      have h0 : mult C C.output w - 1 = 0 := (Finset.sum_eq_zero_iff.mp hsum0) w hw
      have h1 := hslot.1 w hw
      omega
    obtain ⟨pol, hpol⟩ := unate_of_mult_one C hF C.output jout 5 htop hjout hmult1 C.output
      (reachDown_top_mem C C.output C.gates.length)
    have hm0 : (5 : ℕ) ≠ 5 + m.val := by simp only [Finset.mem_insert, Finset.mem_singleton] at hm_set; omega
    have hp1 := hpol (oneEach (0 : Fin 5) m) (oneEach (0 : Fin 5) (0 : Fin 5)) (oneEach_len _ _) (oneEach_len _ _)
      (fun i hi hine => oneEach_eq_of (0 : Fin 5) m (0 : Fin 5) (0 : Fin 5) i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
        (Or.inl rfl) (Or.inr ⟨fun h => hm_not (h ▸ hi), hine⟩))
      (by rw [oneEach_getD _ _ 5 (by omega)]; simp only [show ¬(5 < 5) by omega, ↓reduceIte, hm0, decide_false])
      (by rw [oneEach_getD _ _ 5 (by omega)]; rfl)
    have hp2 := hpol (oneEach (2 : Fin 5) m) (oneEach (2 : Fin 5) (0 : Fin 5)) (oneEach_len _ _) (oneEach_len _ _)
      (fun i hi hine => oneEach_eq_of (2 : Fin 5) m (2 : Fin 5) (0 : Fin 5) i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
        (Or.inl rfl) (Or.inr ⟨fun h => hm_not (h ▸ hi), hine⟩))
      (by rw [oneEach_getD _ _ 5 (by omega)]; simp only [show ¬(5 < 5) by omega, ↓reduceIte, hm0, decide_false])
      (by rw [oneEach_getD _ _ 5 (by omega)]; rfl)
    change (if pol then C.eval (oneEach (0 : Fin 5) m) ≤ C.eval (oneEach (0 : Fin 5) (0 : Fin 5))
      else C.eval (oneEach (0 : Fin 5) (0 : Fin 5)) ≤ C.eval (oneEach (0 : Fin 5) m)) at hp1
    change (if pol then C.eval (oneEach (2 : Fin 5) m) ≤ C.eval (oneEach (2 : Fin 5) (0 : Fin 5))
      else C.eval (oneEach (2 : Fin 5) (0 : Fin 5)) ≤ C.eval (oneEach (2 : Fin 5) m)) at hp2
    rw [hR (0 : Fin 5) m, hR (0 : Fin 5) (0 : Fin 5), hA0m, hA00] at hp1
    rw [hR (2 : Fin 5) m, hR (2 : Fin 5) (0 : Fin 5), hA2m, hA20] at hp2
    revert hp1 hp2; cases pol <;> decide
  have hI_eq4 : (iAct C C.output).card = 4 := by have := hslot.2; omega
  have hnAct_eq1 : (nAct C C.output).card = 1 := by have := hslot.2; omega
  have hG_eq5 : (gAct C C.output).card = 5 := by have := hslot.2; omega
  have hiAct_cases : iAct C C.output = {2, 3, 4, 5} ∨ iAct C C.output = {0, 1, 4, 5} := by
    rcases hrows with hsub | hsub | hsub
    · exfalso
      have h5sub : ({0, 1, 2, 3, 5} : Finset ℕ) ⊆ iAct C C.output := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact hsub (by decide)
        · exact hsub (by decide)
        · exact hsub (by decide)
        · exact hsub (by decide)
        · exact h5in
      have h5c := Finset.card_le_card h5sub
      have hc : ({0, 1, 2, 3, 5} : Finset ℕ).card = 5 := by decide
      omega
    · right
      have hsub4 : ({0, 1, 4, 5} : Finset ℕ) ⊆ iAct C C.output := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hsub (by decide)
        · exact hsub (by decide)
        · exact hsub (by decide)
        · exact h5in
      exact (Finset.eq_of_subset_of_card_le hsub4 (by rw [hI_eq4]; decide)).symm
    · left
      have hsub4 : ({2, 3, 4, 5} : Finset ℕ) ⊆ iAct C C.output := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hsub (by decide)
        · exact hsub (by decide)
        · exact hsub (by decide)
        · exact h5in
      exact (Finset.eq_of_subset_of_card_le hsub4 (by rw [hI_eq4]; decide)).symm
  obtain ⟨jnot, hjnot_eq⟩ := Finset.card_eq_one.mp hnAct_eq1
  have hjnot_mem : jnot ∈ nAct C C.output := by rw [hjnot_eq]; exact Finset.mem_singleton_self _
  have hjnot_G : jnot ∈ gAct C C.output := (Finset.mem_filter.mp hjnot_mem).1
  have hjnot_lt : jnot < C.gates.length := Finset.mem_range.mp (Finset.mem_filter.mp hjnot_G).1
  have hjnot_R : 10 + jnot ∈ reach C C.output := (Finset.mem_filter.mp hjnot_G).2
  have hjnot_op : (C.gates.getD jnot ⟨GateOp.or, []⟩).op = GateOp.not :=
    (isNot_eq_true _).mp (Finset.mem_filter.mp hjnot_mem).2
  have hjout_G : jout ∈ gAct C C.output :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjout, htop ▸ reachDown_top_mem C C.output C.gates.length⟩
  have hnot_nonconst : ∀ x y : List Bool, x.length = 10 → y.length = 10 →
      (C.wires x).getD (10 + jnot) false ≠ (C.wires y).getD (10 + jnot) false →
      ∃ a : ℕ, a < 10 + jnot ∧ effInputs (C.gates.getD jnot ⟨GateOp.or, []⟩) = [a] ∧
        ∀ z : List Bool, z.length = 10 → (C.wires z).getD (10 + jnot) false = !((C.wires z).getD a false) := by
    intro x y hx hy hne
    have hel_not := effInputs_len_le hF hjnot_lt
    rw [hjnot_op] at hel_not; simp only [isNot, ↓reduceIte] at hel_not
    cases heff : effInputs (C.gates.getD jnot ⟨GateOp.or, []⟩) with
    | nil =>
      rw [circuit_wires_getD_gate C x hx jnot hjnot_lt, circuit_wires_getD_gate C y hy jnot hjnot_lt, heff, hjnot_op] at hne
      exact absurd rfl hne
    | cons a tl =>
      have htl : tl = [] := by
        rw [heff] at hel_not; simp only [List.length_cons] at hel_not
        cases tl with | nil => rfl | cons _ _ => simp at hel_not
      subst htl
      by_cases ha : a < 10 + jnot
      · refine ⟨a, ha, rfl, fun z hz => ?_⟩
        rw [circuit_wires_getD_gate C z hz jnot hjnot_lt, heff, hjnot_op]
        simp [ha, GateOp.eval]
      · rw [circuit_wires_getD_gate C x hx jnot hjnot_lt, circuit_wires_getD_gate C y hy jnot hjnot_lt, heff, hjnot_op] at hne
        simp [ha, GateOp.eval] at hne
  have hout_eval : ∀ u v : Fin 5, (C.wires (oneEach u v)).getD (10 + jout) false = A276 u v := by
    intro u v; have := hR u v; unfold Circuit.eval at this; rwa [htop] at this
  have hout_step : ∀ x : List Bool, x.length = 10 →
      (C.wires x).getD (10 + jout) false =
        (C.gates.getD jout ⟨GateOp.or, []⟩).op.eval
          ((effInputs (C.gates.getD jout ⟨GateOp.or, []⟩)).map
            (fun u => if u < 10 + jout then (C.wires x).getD u false else false)) :=
    fun x hx => circuit_wires_getD_gate C x hx jout hjout
  have hdiff_w : ∀ (w : ℕ) (u1 v1 u2 v2 : Fin 5),
      (C.wires (oneEach u1 v1)).getD w false ≠ (C.wires (oneEach u2 v2)).getD w false →
      ∃ i ∈ iAct C w, (oneEach u1 v1).getD i false ≠ (oneEach u2 v2).getD i false := by
    intro w u1 v1 u2 v2 hne
    by_contra hall; push Not at hall
    exact hne (reach_eval_eq C w (oneEach u1 v1) (oneEach u2 v2)
      (oneEach_len _ _) (oneEach_len _ _) hall w (reachDown_top_mem C w C.gates.length))
  have hmon_of_not_not : ∀ w ∈ reach C C.output, 10 + jnot ∉ reach C w → nAct C w = ∅ := by
    intro w hw hnn
    ext j
    simp only [nAct, gAct, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
    intro hj1 hj2
    have hjR : 10 + j ∈ reach C C.output := reach_subset_of_mem C C.output w hw hj1.2
    have hm : j ∈ nAct C C.output := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj1.1, hjR⟩, hj2⟩
    rw [hjnot_eq, Finset.mem_singleton] at hm
    exact hnn (hm ▸ hj1.2)
  have hsub_iact : ∀ w ∈ reach C C.output, iAct C w ⊆ iAct C C.output := fun w hw i hi =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, reach_subset_of_mem C C.output w hw (Finset.mem_filter.mp hi).2⟩
  have hsub_gact : ∀ w ∈ reach C C.output, gAct C w ⊆ gAct C C.output := fun w hw j hj =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, reach_subset_of_mem C C.output w hw (Finset.mem_filter.mp hj).2⟩
  have hsmall_of_sub_a : ∀ (a : ℕ) (haR : a ∈ reach C C.output) (ha10 : 10 ≤ a),
      (gAct C a).card = 2 → ∀ z ∈ reach C a ∪ iAct C C.output, z ≠ a → (iAct C z).card ≤ 2 := by
    intro a haR ha10 hGa2 z hz hne
    by_cases hz10 : z < 10
    · have hsub : iAct C z ⊆ {z} := by
        intro i hi
        have hiR := (Finset.mem_filter.mp hi).2
        by_contra hiz
        obtain ⟨j, _, hjR, _⟩ := reach_parent C z i hiR (fun h => hiz (Finset.mem_singleton.mpr h))
        have := reach_le_top C z (10 + j) hjR
        omega
      calc (iAct C z).card ≤ ({z} : Finset ℕ).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton z
        _ ≤ 2 := by omega
    · have hzRa : z ∈ reach C a := by
        rcases Finset.mem_union.mp hz with h1 | h2
        · exact h1
        · have := Finset.mem_range.mp (Finset.mem_filter.mp h2).1; omega
      have ha_lt : a < 10 + C.gates.length := by
        have := reach_le_top C C.output a haR; omega
      have hza_le : z ≤ a := reach_le_top C a z hzRa
      let jz := z - 10
      have hjz_lt : jz < C.gates.length := by omega
      have hz_eq : z = 10 + jz := by omega
      let ja := a - 10
      have hja_G : ja ∈ gAct C a :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by have : 10 + ja = a := (by omega); rw [this]; exact reachDown_top_mem C a C.gates.length⟩
      have hGz_sub : gAct C z ⊆ (gAct C a).erase ja := by
        intro j hj
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, reach_subset_of_mem C a z hzRa (Finset.mem_filter.mp hj).2⟩⟩
        have := reach_le_top C z (10 + j) (Finset.mem_filter.mp hj).2
        omega
      have hGz_le1 : (gAct C z).card ≤ 1 := by
        have := Finset.card_le_card hGz_sub
        rw [Finset.card_erase_of_mem hja_G, hGa2] at this
        exact this
      have hsz_z := (slot_bound C hF z jz hz_eq hjz_lt).2
      omega
  have hiact_ge_gact : ∀ w ∈ reach C C.output, 3 ≤ (iAct C w).card → 10 ≤ w ∧ (iAct C w).card - 1 ≤ (gAct C w).card := by
    intro w hw h3
    have hw10 : 10 ≤ w := by
      by_contra hlt10
      have hsub : iAct C w ⊆ {w} := by
        intro i hi
        have hiR := (Finset.mem_filter.mp hi).2
        by_contra hiw
        obtain ⟨j, _, hjR, _⟩ := reach_parent C w i hiR (fun h => hiw (Finset.mem_singleton.mpr h))
        have := reach_le_top C w (10 + j) hjR
        omega
      have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this; omega
    have hw_lt : w < 10 + C.gates.length := by have := reach_le_top C C.output w hw; omega
    have hsl := (slot_bound C hF w (w - 10) (by omega) (by omega)).2
    exact ⟨hw10, by omega⟩
  have hforbid_not_in_ga : ∀ (a : ℕ), a < 10 + jnot → jnot ∉ gAct C a ∧ jout ∉ gAct C a := by
    intro a halt
    have h1 : jnot ∉ gAct C a := fun hm => by have := reach_le_top C a (10 + jnot) (Finset.mem_filter.mp hm).2; omega
    have h2 : jout ∉ gAct C a := fun hm => by
      have ha1 := reach_le_top C a (10 + jout) (Finset.mem_filter.mp hm).2
      have ha2 := htop ▸ reach_le_top C C.output (10 + jnot) hjnot_R
      omega
    exact ⟨h1, h2⟩
  rcases hiAct_cases with hI2345 | hI0145
  ·
    have hleA : ∀ (u1 v1 u2 v2 : Fin 5),
        ((u1 = (0 : Fin 5) ∨ u1 = (1 : Fin 5)) ∨ u1 = u2) → (v1 = m ∨ v1 = v2) →
        ∀ i ∈ iAct C C.output, (oneEach u1 v1).getD i false ≤ (oneEach u2 v2).getD i false := by
      intro u1 v1 u2 v2 hu hv i hi
      have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      rw [hI2345] at hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      have hu' : u1 = u2 ∨ i ≠ u1.val := by
        rcases hu with (rfl | rfl) | rfl
        · right; omega
        · right; omega
        · left; rfl
      have hv' : v1 = v2 ∨ i ≠ 5 + v1.val := by
        rcases hv with hv1 | hv1
        · right; rw [hv1]; have : m.val ∈ ({1, 2, 3, 4} : Finset ℕ) := hm_set; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
        · left; exact hv1
      exact oneEach_le_of u1 v1 u2 v2 i hilt hu' hv'
    have hnot_forceA : ∀ (u1 v1 u2 v2 : Fin 5), A276 u1 v1 = true → A276 u2 v2 = false →
        ((u1 = (0 : Fin 5) ∨ u1 = (1 : Fin 5)) ∨ u1 = u2) → (v1 = m ∨ v1 = v2) →
        (C.wires (oneEach u1 v1)).getD (10 + jnot) false = true ∧ (C.wires (oneEach u2 v2)).getD (10 + jnot) false = false := by
      intro u1 v1 u2 v2 ht hf hu hv
      by_contra hbad
      have hle_not : (C.wires (oneEach u1 v1)).getD (10 + jnot) false ≤ (C.wires (oneEach u2 v2)).getD (10 + jnot) false := by
        revert hbad; cases (C.wires (oneEach u1 v1)).getD (10 + jnot) false <;> cases (C.wires (oneEach u2 v2)).getD (10 + jnot) false <;> decide
      have hle := reach_eval_mono_one_not C hF C.output jnot hjnot_eq (oneEach u1 v1) (oneEach u2 v2)
        (oneEach_len _ _) (oneEach_len _ _) (hleA u1 v1 u2 v2 hu hv) hle_not C.output (reachDown_top_mem C C.output C.gates.length)
      change C.eval (oneEach u1 v1) ≤ C.eval (oneEach u2 v2) at hle
      rw [hR u1 v1, hR u2 v2, ht, hf] at hle
      exact absurd hle (by decide)
    have hn_00 : (C.wires (oneEach (0 : Fin 5) (0 : Fin 5))).getD (10 + jnot) false = true :=
      (hnot_forceA (0 : Fin 5) (0 : Fin 5) (2 : Fin 5) (0 : Fin 5) hA00 hA20 (Or.inl (Or.inl rfl)) (Or.inr rfl)).1
    have hn_20 : (C.wires (oneEach (2 : Fin 5) (0 : Fin 5))).getD (10 + jnot) false = false :=
      (hnot_forceA (0 : Fin 5) (0 : Fin 5) (2 : Fin 5) (0 : Fin 5) hA00 hA20 (Or.inl (Or.inl rfl)) (Or.inr rfl)).2
    have hn_30 : (C.wires (oneEach (3 : Fin 5) (0 : Fin 5))).getD (10 + jnot) false = false :=
      (hnot_forceA (0 : Fin 5) (0 : Fin 5) (3 : Fin 5) (0 : Fin 5) hA00 hA30 (Or.inl (Or.inl rfl)) (Or.inr rfl)).2
    have hn_2m : (C.wires (oneEach (2 : Fin 5) m)).getD (10 + jnot) false = true :=
      (hnot_forceA (2 : Fin 5) m (2 : Fin 5) (0 : Fin 5) hA2m hA20 (Or.inr rfl) (Or.inl rfl)).1
    have hn_3m : (C.wires (oneEach (3 : Fin 5) m)).getD (10 + jnot) false = true :=
      (hnot_forceA (3 : Fin 5) m (3 : Fin 5) (0 : Fin 5) hA3m hA30 (Or.inr rfl) (Or.inl rfl)).1
    obtain ⟨a, ha_lt, ha_eff, hval_not⟩ := hnot_nonconst (oneEach (0 : Fin 5) (0 : Fin 5)) (oneEach (2 : Fin 5) (0 : Fin 5))
      (oneEach_len _ _) (oneEach_len _ _) (by rw [hn_00, hn_20]; decide)
    have haR : a ∈ reach C C.output :=
      reach_closed C C.output jnot a hjnot_lt hjnot_R
        (by simp only [gateDeps, ha_eff, List.mem_filter, List.mem_cons, List.not_mem_nil, decide_eq_true_eq, or_false]; exact ⟨trivial, ha_lt⟩)
    have hnAct_a : nAct C a = ∅ := hmon_of_not_not a haR (fun hm => by have := reach_le_top C a (10 + jnot) hm; omega)
    have ha_00 : (C.wires (oneEach (0 : Fin 5) (0 : Fin 5))).getD a false = false := by
      have hv := hval_not (oneEach (0 : Fin 5) (0 : Fin 5)) (oneEach_len _ _); rw [hn_00] at hv; revert hv; cases (C.wires (oneEach (0 : Fin 5) (0 : Fin 5))).getD a false <;> decide
    have ha_20 : (C.wires (oneEach (2 : Fin 5) (0 : Fin 5))).getD a false = true := by
      have hv := hval_not (oneEach (2 : Fin 5) (0 : Fin 5)) (oneEach_len _ _); rw [hn_20] at hv; revert hv; cases (C.wires (oneEach (2 : Fin 5) (0 : Fin 5))).getD a false <;> decide
    have ha_30 : (C.wires (oneEach (3 : Fin 5) (0 : Fin 5))).getD a false = true := by
      have hv := hval_not (oneEach (3 : Fin 5) (0 : Fin 5)) (oneEach_len _ _); rw [hn_30] at hv; revert hv; cases (C.wires (oneEach (3 : Fin 5) (0 : Fin 5))).getD a false <;> decide
    have ha_2m : (C.wires (oneEach (2 : Fin 5) m)).getD a false = false := by
      have hv := hval_not (oneEach (2 : Fin 5) m) (oneEach_len _ _); rw [hn_2m] at hv; revert hv; cases (C.wires (oneEach (2 : Fin 5) m)).getD a false <;> decide
    have ha_3m : (C.wires (oneEach (3 : Fin 5) m)).getD a false = false := by
      have hv := hval_not (oneEach (3 : Fin 5) m) (oneEach_len _ _); rw [hn_3m] at hv; revert hv; cases (C.wires (oneEach (3 : Fin 5) m)).getD a false <;> decide
    have ha_0m : (C.wires (oneEach (0 : Fin 5) m)).getD a false = false := by
      have hle := reach_eval_mono C hF a hnAct_a (oneEach (0 : Fin 5) m) (oneEach (0 : Fin 5) (0 : Fin 5))
        (oneEach_len _ _) (oneEach_len _ _)
        (fun i hi => hleA (0 : Fin 5) m (0 : Fin 5) (0 : Fin 5) (Or.inr rfl) (Or.inl rfl) i (hsub_iact a haR hi))
        a (reachDown_top_mem C a C.gates.length)
      rw [ha_00] at hle; revert hle; cases (C.wires (oneEach (0 : Fin 5) m)).getD a false <;> decide
    have hn_0m : (C.wires (oneEach (0 : Fin 5) m)).getD (10 + jnot) false = true := by
      rw [hval_not _ (oneEach_len _ _), ha_0m]; rfl
    have hjout_ne_jnot : jout ≠ jnot := by
      intro heq; have h1 := hout_eval (0 : Fin 5) m; rw [heq, hn_0m, hA0m] at h1; exact Bool.noConfusion h1
    have h2a : 2 ∈ iAct C a := by
      obtain ⟨i, hi, hne⟩ := hdiff_w a (2 : Fin 5) (0 : Fin 5) (0 : Fin 5) (0 : Fin 5) (by rw [ha_20, ha_00]; decide)
      have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hiout := hsub_iact a haR hi; rw [hI2345] at hiout; simp only [Finset.mem_insert, Finset.mem_singleton] at hiout
      have hor := oneEach_ne_or (2 : Fin 5) (0 : Fin 5) (0 : Fin 5) (0 : Fin 5) i hilt hne
      have : i = 2 := by
        rcases hor with ⟨_, h⟩ | ⟨h, _⟩
        · omega
        · exact absurd rfl h
      rwa [← this]
    have h3a : 3 ∈ iAct C a := by
      obtain ⟨i, hi, hne⟩ := hdiff_w a (3 : Fin 5) (0 : Fin 5) (0 : Fin 5) (0 : Fin 5) (by rw [ha_30, ha_00]; decide)
      have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hiout := hsub_iact a haR hi; rw [hI2345] at hiout; simp only [Finset.mem_insert, Finset.mem_singleton] at hiout
      have hor := oneEach_ne_or (3 : Fin 5) (0 : Fin 5) (0 : Fin 5) (0 : Fin 5) i hilt hne
      have : i = 3 := by
        rcases hor with ⟨_, h⟩ | ⟨h, _⟩
        · omega
        · exact absurd rfl h
      rwa [← this]
    have h5a : 5 ∈ iAct C a := by
      obtain ⟨i, hi, hne⟩ := hdiff_w a (2 : Fin 5) (0 : Fin 5) (2 : Fin 5) m (by rw [ha_20, ha_2m]; decide)
      have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hiout := hsub_iact a haR hi; rw [hI2345] at hiout; simp only [Finset.mem_insert, Finset.mem_singleton] at hiout
      have hor := oneEach_ne_or (2 : Fin 5) (0 : Fin 5) (2 : Fin 5) m i hilt hne
      have : i = 5 := by
        rcases hor with ⟨h, _⟩ | ⟨_, h⟩
        · exact absurd rfl h
        · have : m.val ∈ ({1, 2, 3, 4} : Finset ℕ) := hm_set; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
      rwa [← this]
    have hIa_ge3 : 3 ≤ (iAct C a).card := by
      have hsub : ({2, 3, 5} : Finset ℕ) ⊆ iAct C a := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      calc 3 = ({2, 3, 5} : Finset ℕ).card := by decide
        _ ≤ (iAct C a).card := Finset.card_le_card hsub
    obtain ⟨ha10, hGa_ge2⟩ := hiact_ge_gact a haR hIa_ge3
    have hGa_ge2' : 2 ≤ (gAct C a).card := by omega
    have hjout_op_ne : (C.gates.getD jout ⟨GateOp.or, []⟩).op ≠ GateOp.not := by
      intro heq
      have hm : jout ∈ nAct C C.output := Finset.mem_filter.mpr ⟨hjout_G, (isNot_eq_true _).mpr heq⟩
      rw [hjnot_eq, Finset.mem_singleton] at hm; exact hjout_ne_jnot hm
    have hjout_ao : (C.gates.getD jout ⟨GateOp.or, []⟩).op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := by
      have hmem : C.gates.getD jout ⟨GateOp.or, []⟩ ∈ C.gates := by rw [List.getD_eq_getElem _ _ hjout]; exact List.getElem_mem hjout
      rcases (hF _ hmem).1 with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr h2
      · exact absurd h3 hjout_op_ne

    have hkill_j1A : ∀ w ∈ reach C C.output, w < 10 + jout → 10 + jnot ∈ reach C w →
        (C.wires (oneEach (0 : Fin 5) m)).getD w false = false →
        (C.wires (oneEach (0 : Fin 5) (0 : Fin 5))).getD w false = true →
        (C.wires (oneEach (2 : Fin 5) m)).getD w false = true →
        (C.wires (oneEach (3 : Fin 5) m)).getD w false = true → False := by
      intro w hw hwlt hnotw hw0m hw00 hw2m hw3m
      have hw_ne_not : w ≠ 10 + jnot := by intro h; rw [h, hn_0m] at hw0m; exact Bool.noConfusion hw0m
      have hw10 : 10 ≤ w := by have := reach_le_top C w (10 + jnot) hnotw; omega
      let j1 := w - 10
      have hj1_lt : j1 < C.gates.length := by omega
      have hw_eq : w = 10 + j1 := by omega
      have hj1_G : j1 ∈ gAct C C.output := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj1_lt, hw_eq ▸ hw⟩
      have hj1_not_Ga : j1 ∉ gAct C a := fun hm => by
        have h1 := reach_le_top C a (10 + j1) (Finset.mem_filter.mp hm).2
        have h2 := reach_le_top C w (10 + jnot) hnotw
        omega
      have hj1_ne_not : j1 ≠ jnot := by omega
      have hj1_ne_out : j1 ≠ jout := by omega
      obtain ⟨hjnot_not_Ga, hjout_not_Ga⟩ := hforbid_not_in_ga a ha_lt
      have hsub_all : insert jout (insert jnot (insert j1 (gAct C a))) ⊆ gAct C C.output := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact hjout_G
        · rcases Finset.mem_insert.mp hx1 with rfl | hx2
          · exact hjnot_G
          · rcases Finset.mem_insert.mp hx2 with rfl | hx3
            · exact hj1_G
            · exact hsub_gact a haR hx3
      have hcard_all : (insert jout (insert jnot (insert j1 (gAct C a)))).card = (gAct C a).card + 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hjout_ne_jnot, hj1_ne_out.symm, hjout_not_Ga]),
            Finset.card_insert_of_notMem (by simp [hj1_ne_not.symm, hjnot_not_Ga]),
            Finset.card_insert_of_notMem hj1_not_Ga]
      have hGa2 : (gAct C a).card = 2 := by have := Finset.card_le_card hsub_all; omega
      have hG_eq : gAct C C.output = insert jout (insert jnot (insert j1 (gAct C a))) :=
        (Finset.eq_of_subset_of_card_le hsub_all (by omega)).symm
      have hj1_not_op : (C.gates.getD j1 ⟨GateOp.or, []⟩).op ≠ GateOp.not := by
        intro heq
        have hm : j1 ∈ nAct C C.output := Finset.mem_filter.mpr ⟨hj1_G, (isNot_eq_true _).mpr heq⟩
        rw [hjnot_eq, Finset.mem_singleton] at hm; exact hj1_ne_not hm
      have hj1_ao : (C.gates.getD j1 ⟨GateOp.or, []⟩).op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := by
        have hmem : C.gates.getD j1 ⟨GateOp.or, []⟩ ∈ C.gates := by rw [List.getD_eq_getElem _ _ hj1_lt]; exact List.getElem_mem hj1_lt
        rcases (hF _ hmem).1 with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr h2
        · exact absurd h3 hj1_not_op
      have hdep_in : ∀ u ∈ gateDeps C j1, u = 10 + jnot ∨ u ∈ reach C a ∪ iAct C C.output := by
        intro u hu
        have hult : u < 10 + j1 := by simp only [gateDeps, List.mem_filter, decide_eq_true_eq] at hu; exact hu.2
        have huR : u ∈ reach C C.output := reach_closed C C.output j1 u hj1_lt (hw_eq ▸ hw) hu
        by_cases hu10 : u < 10
        · exact Or.inr (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu10, huR⟩))
        · have huG : u - 10 ∈ gAct C C.output := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), by have : 10 + (u - 10) = u := (by omega); rwa [this]⟩
          rw [hG_eq] at huG
          rcases Finset.mem_insert.mp huG with h1 | h1
          · omega
          · rcases Finset.mem_insert.mp h1 with h2 | h2
            · left; omega
            · rcases Finset.mem_insert.mp h2 with h3 | h3
              · omega
              · right; apply Finset.mem_union_left
                have hmem := (Finset.mem_filter.mp h3).2
                have : 10 + (u - 10) = u := by omega
                rwa [this] at hmem
      have hnot_dep : 10 + jnot ∈ gateDeps C j1 := by
        obtain ⟨j', hj'lt, hj'w, hnot_dep'⟩ := reach_parent C w (10 + jnot) hnotw hw_ne_not.symm
        have hj'G : j' ∈ gAct C C.output := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj'lt, reach_subset_of_mem C C.output w hw hj'w⟩
        have hj'le : 10 + j' ≤ 10 + j1 := hw_eq ▸ reach_le_top C w (10 + j') hj'w
        have hj'gt : 10 + jnot < 10 + j' := by simp only [gateDeps, List.mem_filter, decide_eq_true_eq] at hnot_dep'; exact hnot_dep'.2
        rw [hG_eq] at hj'G
        rcases Finset.mem_insert.mp hj'G with rfl | h1
        · omega
        · rcases Finset.mem_insert.mp h1 with rfl | h2
          · omega
          · rcases Finset.mem_insert.mp h2 with rfl | h3
            · exact hnot_dep'
            · have := reach_le_top C a (10 + j') (Finset.mem_filter.mp h3).2; omega
      have hnot_eff : 10 + jnot ∈ effInputs (C.gates.getD j1 ⟨GateOp.or, []⟩) := by
        simp only [gateDeps, List.mem_filter] at hnot_dep; exact hnot_dep.1
      have hnot_lt_j1 : 10 + jnot < 10 + j1 := by
        simp only [gateDeps, List.mem_filter, decide_eq_true_eq] at hnot_dep; exact hnot_dep.2
      rcases hj1_ao with hop1 | hop1
      ·
        rw [hw_eq, circuit_wires_getD_gate C _ (oneEach_len _ _) j1 hj1_lt, hop1] at hw0m hw00 hw2m hw3m
        have hex_u1 : ∃ u1 ∈ effInputs (C.gates.getD j1 ⟨GateOp.or, []⟩),
            (if u1 < 10 + j1 then (C.wires (oneEach (0 : Fin 5) m)).getD u1 false else false) = false := by
          by_contra hno; push Not at hno
          have ht : GateOp.and.eval ((effInputs (C.gates.getD j1 ⟨GateOp.or, []⟩)).map
              (fun u => if u < 10 + j1 then (C.wires (oneEach (0 : Fin 5) m)).getD u false else false)) = true := by
            simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]
            rintro _ ⟨u, hu, rfl⟩; exact Bool.eq_true_of_not_eq_false (hno u hu)
          rw [ht] at hw0m; exact Bool.noConfusion hw0m
        obtain ⟨u1, hu1_eff, hu1_0m⟩ := hex_u1
        have hall1 : ∀ x : List Bool, GateOp.and.eval ((effInputs (C.gates.getD j1 ⟨GateOp.or, []⟩)).map
            (fun u => if u < 10 + j1 then (C.wires x).getD u false else false)) = true →
            (if u1 < 10 + j1 then (C.wires x).getD u1 false else false) = true := by
          intro x ht; simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq] at ht
          exact ht _ ⟨u1, hu1_eff, rfl⟩
        have hu1_00 := hall1 _ hw00
        have hu1_2m := hall1 _ hw2m
        have hu1_3m := hall1 _ hw3m
        have hu1_lt : u1 < 10 + j1 := by by_contra h; simp [h] at hu1_00
        simp only [hu1_lt, ↓reduceIte] at hu1_0m hu1_00 hu1_2m hu1_3m
        have hu1_dep : u1 ∈ gateDeps C j1 := by simp only [gateDeps, List.mem_filter, decide_eq_true_eq]; exact ⟨hu1_eff, hu1_lt⟩
        have hu1_ne_not : u1 ≠ 10 + jnot := by intro h; rw [h, hn_0m] at hu1_0m; exact Bool.noConfusion hu1_0m
        have hu1_in : u1 ∈ reach C a ∪ iAct C C.output := (hdep_in u1 hu1_dep).resolve_left hu1_ne_not
        have hu1_ne_a : u1 ≠ a := by intro h; rw [h, ha_00] at hu1_00; exact Bool.noConfusion hu1_00
        have hu1_le2 := hsmall_of_sub_a a haR ha10 hGa2 u1 hu1_in hu1_ne_a
        have hu1R : u1 ∈ reach C C.output := reach_closed C C.output j1 u1 hj1_lt (hw_eq ▸ hw) hu1_dep
        have h2u : 2 ∈ iAct C u1 := by
          obtain ⟨i, hi, hne⟩ := hdiff_w u1 (2 : Fin 5) m (0 : Fin 5) m (by rw [hu1_2m, hu1_0m]; decide)
          have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          have hiout := hsub_iact u1 hu1R hi; rw [hI2345] at hiout; simp only [Finset.mem_insert, Finset.mem_singleton] at hiout
          have hor := oneEach_ne_or (2 : Fin 5) m (0 : Fin 5) m i hilt hne
          have : i = 2 := by
            rcases hor with ⟨_, h⟩ | ⟨h, _⟩
            · omega
            · exact absurd rfl h
          rwa [← this]
        have h3u : 3 ∈ iAct C u1 := by
          obtain ⟨i, hi, hne⟩ := hdiff_w u1 (3 : Fin 5) m (0 : Fin 5) m (by rw [hu1_3m, hu1_0m]; decide)
          have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          have hiout := hsub_iact u1 hu1R hi; rw [hI2345] at hiout; simp only [Finset.mem_insert, Finset.mem_singleton] at hiout
          have hor := oneEach_ne_or (3 : Fin 5) m (0 : Fin 5) m i hilt hne
          have : i = 3 := by
            rcases hor with ⟨_, h⟩ | ⟨h, _⟩
            · omega
            · exact absurd rfl h
          rwa [← this]
        have h5u : 5 ∈ iAct C u1 := by
          obtain ⟨i, hi, hne⟩ := hdiff_w u1 (0 : Fin 5) (0 : Fin 5) (0 : Fin 5) m (by rw [hu1_00, hu1_0m]; decide)
          have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          have hiout := hsub_iact u1 hu1R hi; rw [hI2345] at hiout; simp only [Finset.mem_insert, Finset.mem_singleton] at hiout
          have hor := oneEach_ne_or (0 : Fin 5) (0 : Fin 5) (0 : Fin 5) m i hilt hne
          have : i = 5 := by
            rcases hor with ⟨h, _⟩ | ⟨_, h⟩
            · exact absurd rfl h
            · have : m.val ∈ ({1, 2, 3, 4} : Finset ℕ) := hm_set; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
          rwa [← this]
        have hsub3 : ({2, 3, 5} : Finset ℕ) ⊆ iAct C u1 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
        have h3c := Finset.card_le_card hsub3; have hc : ({2, 3, 5} : Finset ℕ).card = 3 := by decide
        omega
      ·
        rw [hw_eq, circuit_wires_getD_gate C _ (oneEach_len _ _) j1 hj1_lt, hop1] at hw0m
        have ht : GateOp.or.eval ((effInputs (C.gates.getD j1 ⟨GateOp.or, []⟩)).map
            (fun u => if u < 10 + j1 then (C.wires (oneEach (0 : Fin 5) m)).getD u false else false)) = true := by
          simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
          exact ⟨true, ⟨10 + jnot, hnot_eff, by simp only [hnot_lt_j1, ↓reduceIte, hn_0m]⟩, rfl⟩
        rw [ht] at hw0m; exact Bool.noConfusion hw0m
    rcases hjout_ao with hop | hop
    ·
      have h0m_out := hout_eval (0 : Fin 5) m; rw [hA0m] at h0m_out
      have h00_out := hout_eval (0 : Fin 5) (0 : Fin 5); rw [hA00] at h00_out
      have h2m_out := hout_eval (2 : Fin 5) m; rw [hA2m] at h2m_out
      have h3m_out := hout_eval (3 : Fin 5) m; rw [hA3m] at h3m_out
      have h4m_out := hout_eval (4 : Fin 5) m; rw [hA4m] at h4m_out
      rw [hout_step _ (oneEach_len _ _), hop] at h0m_out h00_out h2m_out h3m_out h4m_out
      have hex_u : ∃ u ∈ effInputs (C.gates.getD jout ⟨GateOp.or, []⟩),
          (if u < 10 + jout then (C.wires (oneEach (0 : Fin 5) m)).getD u false else false) = false := by
        by_contra hno; push Not at hno
        have ht : GateOp.and.eval ((effInputs (C.gates.getD jout ⟨GateOp.or, []⟩)).map
            (fun u => if u < 10 + jout then (C.wires (oneEach (0 : Fin 5) m)).getD u false else false)) = true := by
          simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]
          rintro _ ⟨u, hu, rfl⟩; exact Bool.eq_true_of_not_eq_false (hno u hu)
        rw [ht] at h0m_out; exact Bool.noConfusion h0m_out
      obtain ⟨u, hu_eff, hu0m⟩ := hex_u
      have hall_out : ∀ x : List Bool, GateOp.and.eval ((effInputs (C.gates.getD jout ⟨GateOp.or, []⟩)).map
          (fun z => if z < 10 + jout then (C.wires x).getD z false else false)) = true →
          (if u < 10 + jout then (C.wires x).getD u false else false) = true := by
        intro x ht; simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq] at ht; exact ht _ ⟨u, hu_eff, rfl⟩
      have hu00 := hall_out _ h00_out
      have hu2m := hall_out _ h2m_out
      have hu3m := hall_out _ h3m_out
      have hu4m := hall_out _ h4m_out
      have hult : u < 10 + jout := by by_contra h; simp [h] at hu00
      simp only [hult, ↓reduceIte] at hu0m hu00 hu2m hu3m hu4m
      have huR : u ∈ reach C C.output := reach_closed C C.output jout u hjout (htop ▸ reachDown_top_mem C C.output C.gates.length)
        (by simp only [gateDeps, List.mem_filter, decide_eq_true_eq]; exact ⟨hu_eff, hult⟩)
      by_cases hnotu : 10 + jnot ∈ reach C u
      · exact hkill_j1A u huR hult hnotu hu0m hu00 hu2m hu3m
      ·
        have h2u : 2 ∈ iAct C u := by
          obtain ⟨i, hi, hne⟩ := hdiff_w u (2 : Fin 5) m (0 : Fin 5) m (by rw [hu2m, hu0m]; decide)
          have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          have hiout := hsub_iact u huR hi; rw [hI2345] at hiout; simp only [Finset.mem_insert, Finset.mem_singleton] at hiout
          have hor := oneEach_ne_or (2 : Fin 5) m (0 : Fin 5) m i hilt hne
          have : i = 2 := by
            rcases hor with ⟨_, h⟩ | ⟨h, _⟩
            · omega
            · exact absurd rfl h
          rwa [← this]
        have h3u : 3 ∈ iAct C u := by
          obtain ⟨i, hi, hne⟩ := hdiff_w u (3 : Fin 5) m (0 : Fin 5) m (by rw [hu3m, hu0m]; decide)
          have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          have hiout := hsub_iact u huR hi; rw [hI2345] at hiout; simp only [Finset.mem_insert, Finset.mem_singleton] at hiout
          have hor := oneEach_ne_or (3 : Fin 5) m (0 : Fin 5) m i hilt hne
          have : i = 3 := by
            rcases hor with ⟨_, h⟩ | ⟨h, _⟩
            · omega
            · exact absurd rfl h
          rwa [← this]
        have h4u : 4 ∈ iAct C u := by
          obtain ⟨i, hi, hne⟩ := hdiff_w u (4 : Fin 5) m (0 : Fin 5) m (by rw [hu4m, hu0m]; decide)
          have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          have hiout := hsub_iact u huR hi; rw [hI2345] at hiout; simp only [Finset.mem_insert, Finset.mem_singleton] at hiout
          have hor := oneEach_ne_or (4 : Fin 5) m (0 : Fin 5) m i hilt hne
          have : i = 4 := by
            rcases hor with ⟨_, h⟩ | ⟨h, _⟩
            · omega
            · exact absurd rfl h
          rwa [← this]
        have h5u : 5 ∈ iAct C u := by
          obtain ⟨i, hi, hne⟩ := hdiff_w u (0 : Fin 5) (0 : Fin 5) (0 : Fin 5) m (by rw [hu00, hu0m]; decide)
          have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          have hiout := hsub_iact u huR hi; rw [hI2345] at hiout; simp only [Finset.mem_insert, Finset.mem_singleton] at hiout
          have hor := oneEach_ne_or (0 : Fin 5) (0 : Fin 5) (0 : Fin 5) m i hilt hne
          have : i = 5 := by
            rcases hor with ⟨h, _⟩ | ⟨_, h⟩
            · exact absurd rfl h
            · have : m.val ∈ ({1, 2, 3, 4} : Finset ℕ) := hm_set; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
          rwa [← this]
        have hIu_ge4 : 4 ≤ (iAct C u).card := by
          have hsub : ({2, 3, 4, 5} : Finset ℕ) ⊆ iAct C u := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption
          calc 4 = ({2, 3, 4, 5} : Finset ℕ).card := by decide
            _ ≤ (iAct C u).card := Finset.card_le_card hsub
        obtain ⟨hu10, hGu_ge3⟩ := hiact_ge_gact u huR (by omega)
        let ju := u - 10
        have hju_lt : ju < C.gates.length := by omega
        have hu_eq : u = 10 + ju := by omega
        have hslot_u := slot_bound C hF u ju hu_eq hju_lt
        have hjout_not_Gu : jout ∉ gAct C u := fun hm => by have := reach_le_top C u (10 + jout) (Finset.mem_filter.mp hm).2; omega
        have hjnot_not_Gu : jnot ∉ gAct C u := fun hm => hnotu (Finset.mem_filter.mp hm).2
        have hsub_u : insert jout (insert jnot (gAct C u)) ⊆ gAct C C.output := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact hjout_G
          · rcases Finset.mem_insert.mp hx1 with rfl | hx2
            · exact hjnot_G
            · exact hsub_gact u huR hx2
        have hcard_u : (insert jout (insert jnot (gAct C u))).card = (gAct C u).card + 2 := by
          rw [Finset.card_insert_of_notMem (by simp [hjout_ne_jnot, hjout_not_Gu]),
              Finset.card_insert_of_notMem hjnot_not_Gu]
        have hGu3 : (gAct C u).card = 3 := by have := Finset.card_le_card hsub_u; omega
        have hGu_eq : gAct C C.output = insert jout (insert jnot (gAct C u)) :=
          (Finset.eq_of_subset_of_card_le hsub_u (by omega)).symm
        have ha_in_Gu : a - 10 ∈ gAct C u := by
          have ha_ltG : a - 10 < C.gates.length := by have := reach_le_top C C.output a haR; omega
          have haG : a - 10 ∈ gAct C C.output := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr ha_ltG, by have : 10 + (a - 10) = a := (by omega); rwa [this]⟩
          rw [hGu_eq] at haG
          rcases Finset.mem_insert.mp haG with h1 | h1
          · have := htop ▸ reach_le_top C C.output (10 + jnot) hjnot_R; omega
          · rcases Finset.mem_insert.mp h1 with h2 | h2
            · omega
            · exact h2
        have ha_in_Ru : a ∈ reach C u := by
          have := (Finset.mem_filter.mp ha_in_Gu).2; have h10 : 10 + (a - 10) = a := (by omega); rwa [h10] at this
        have hmult_u1 : ∀ w ∈ iAct C u ∪ ((gAct C u).erase ju).image (10 + ·), mult C u w = 1 := by
          have hsum0 : ∑ w ∈ iAct C u ∪ ((gAct C u).erase ju).image (10 + ·), (mult C u w - 1) = 0 := by
            have := hslot_u.2; omega
          intro w hw; have h0 := (Finset.sum_eq_zero_iff.mp hsum0) w hw; have h1 := hslot_u.1 w hw; omega
        have ha_ne_u : a ≠ u := by intro h; rw [h, hu00] at ha_00; exact Bool.noConfusion ha_00
        have hu_notin_a : u ∉ reach C a := fun hm => ha_ne_u (le_antisymm (reach_le_top C u a ha_in_Ru) (reach_le_top C a u hm))
        have hcut : ∀ j ∈ gAct C u, 10 + j ∉ reach C a → ∀ z ∈ gateDeps C j, z ≠ a → z ∉ reach C a := by
          intro j hjG hjna z hzdep hzne hza
          obtain ⟨j2, hj2lt, hj2a, hzj2⟩ := reach_parent C a z hza hzne
          have hj2G : j2 ∈ gAct C u := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj2lt, reach_subset_of_mem C u a ha_in_Ru hj2a⟩
          have hne : j ≠ j2 := fun h => hjna (h ▸ hj2a)
          have hzRu : z ∈ reach C u := reach_subset_of_mem C u a ha_in_Ru hza
          have hzle : z ≤ a := reach_le_top C a z hza
          have hale : a ≤ u := reach_le_top C u a ha_in_Ru
          have hzlt : z < u := by
            rcases lt_or_eq_of_le hzle with h | h
            · omega
            · exact absurd h hzne
          have hzW : z ∈ iAct C u ∪ ((gAct C u).erase ju).image (10 + ·) := by
            by_cases hz10 : z < 10
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hz10, hzRu⟩)
            · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z - 10, ?_, by omega⟩)
              refine Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
              have : 10 + (z - 10) = z := (by omega); rwa [this]
          have hmu1 := hmult_u1 z hzW
          have hsub : ({j, j2} : Finset ℕ) ⊆ gAct C u := by
            intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hjG
            · rw [Finset.mem_singleton.mp hx']; exact hj2G
          have hsum2 := Finset.sum_le_sum_of_subset (f := fun j' => (gateDeps C j').count z) hsub
          rw [Finset.sum_pair hne] at hsum2
          have hc1 : 1 ≤ (gateDeps C j).count z := List.count_pos_iff.mpr hzdep
          have hc2 : 1 ≤ (gateDeps C j2).count z := List.count_pos_iff.mpr hzj2
          change (gateDeps C j).count z + (gateDeps C j2).count z ≤ mult C u z at hsum2
          omega
        have heq_u := reach_eval_eq_outside C u a 2 hcut (Finset.mem_filter.mp h2a).2 (by omega)
          (oneEach (0 : Fin 5) m) (oneEach (2 : Fin 5) m) (oneEach_len _ _) (oneEach_len _ _)
          (fun i hi hi2 => by
            have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
            have hiout := hsub_iact u huR hi; rw [hI2345] at hiout; simp only [Finset.mem_insert, Finset.mem_singleton] at hiout
            exact oneEach_eq_of (0 : Fin 5) m (2 : Fin 5) m i hilt (Or.inr ⟨by omega, hi2⟩) (Or.inl rfl))
          (by rw [ha_0m, ha_2m]) u (reachDown_top_mem C u C.gates.length) (Or.inr hu_notin_a)
        rw [hu0m, hu2m] at heq_u; exact Bool.noConfusion heq_u
    ·
      have h0m_out := hout_eval (0 : Fin 5) m; rw [hA0m] at h0m_out
      have h20_out := hout_eval (2 : Fin 5) (0 : Fin 5); rw [hA20] at h20_out
      have h30_out := hout_eval (3 : Fin 5) (0 : Fin 5); rw [hA30] at h30_out
      have h00_out := hout_eval (0 : Fin 5) (0 : Fin 5); rw [hA00] at h00_out
      have h2m_out := hout_eval (2 : Fin 5) m; rw [hA2m] at h2m_out
      have h3m_out := hout_eval (3 : Fin 5) m; rw [hA3m] at h3m_out
      have hfalse_in : ∀ (u v : Fin 5) (w : ℕ), w ∈ effInputs (C.gates.getD jout ⟨GateOp.or, []⟩) → w < 10 + jout →
          (C.wires (oneEach u v)).getD (10 + jout) false = false → (C.wires (oneEach u v)).getD w false = false := by
        intro u v w hw hwlt hf
        rw [hout_step _ (oneEach_len _ _), hop] at hf
        by_contra ht
        have ht' := Bool.eq_true_of_not_eq_false ht
        have htr : GateOp.or.eval ((effInputs (C.gates.getD jout ⟨GateOp.or, []⟩)).map
            (fun z => if z < 10 + jout then (C.wires (oneEach u v)).getD z false else false)) = true := by
          simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
          exact ⟨true, ⟨w, hw, by simp only [hwlt, ↓reduceIte, ht']⟩, rfl⟩
        rw [htr] at hf; exact Bool.noConfusion hf
      have hex_nonmon : ∀ (u v : Fin 5), (C.wires (oneEach u v)).getD (10 + jout) false = true →
          ((u = (0 : Fin 5) ∧ v = (0 : Fin 5)) ∨ (u = (2 : Fin 5) ∧ v = m) ∨ (u = (3 : Fin 5) ∧ v = m)) →
          ∃ w ∈ effInputs (C.gates.getD jout ⟨GateOp.or, []⟩), w < 10 + jout ∧
            (C.wires (oneEach u v)).getD w false = true ∧ 10 + jnot ∈ reach C w := by
        intro u v ht huv
        rw [hout_step _ (oneEach_len _ _), hop] at ht
        simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq] at ht
        obtain ⟨_, ⟨w, hw_eff, rfl⟩, hwt⟩ := ht
        have hwlt : w < 10 + jout := by by_contra h; simp [h] at hwt
        simp only [hwlt, ↓reduceIte] at hwt
        refine ⟨w, hw_eff, hwlt, hwt, ?_⟩
        by_contra hnotw
        have hwR : w ∈ reach C C.output := reach_closed C C.output jout w hjout (htop ▸ reachDown_top_mem C C.output C.gates.length)
          (by simp only [gateDeps, List.mem_filter, decide_eq_true_eq]; exact ⟨hw_eff, hwlt⟩)
        have hnw := hmon_of_not_not w hwR hnotw
        rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
        · rw [hu, hv] at hwt
          have hle := reach_eval_mono C hF w hnw (oneEach (0 : Fin 5) (0 : Fin 5)) (oneEach (2 : Fin 5) (0 : Fin 5))
            (oneEach_len _ _) (oneEach_len _ _) (fun i hi => hleA (0 : Fin 5) (0 : Fin 5) (2 : Fin 5) (0 : Fin 5) (Or.inl (Or.inl rfl)) (Or.inr rfl) i (hsub_iact w hwR hi))
            w (reachDown_top_mem C w C.gates.length)
          rw [hwt, hfalse_in (2 : Fin 5) (0 : Fin 5) w hw_eff hwlt h20_out] at hle; exact absurd hle (by decide)
        · rw [hu, hv] at hwt
          have hle := reach_eval_mono C hF w hnw (oneEach (2 : Fin 5) m) (oneEach (2 : Fin 5) (0 : Fin 5))
            (oneEach_len _ _) (oneEach_len _ _) (fun i hi => hleA (2 : Fin 5) m (2 : Fin 5) (0 : Fin 5) (Or.inr rfl) (Or.inl rfl) i (hsub_iact w hwR hi))
            w (reachDown_top_mem C w C.gates.length)
          rw [hwt, hfalse_in (2 : Fin 5) (0 : Fin 5) w hw_eff hwlt h20_out] at hle; exact absurd hle (by decide)
        · rw [hu, hv] at hwt
          have hle := reach_eval_mono C hF w hnw (oneEach (3 : Fin 5) m) (oneEach (3 : Fin 5) (0 : Fin 5))
            (oneEach_len _ _) (oneEach_len _ _) (fun i hi => hleA (3 : Fin 5) m (3 : Fin 5) (0 : Fin 5) (Or.inr rfl) (Or.inl rfl) i (hsub_iact w hwR hi))
            w (reachDown_top_mem C w C.gates.length)
          rw [hwt, hfalse_in (3 : Fin 5) (0 : Fin 5) w hw_eff hwlt h30_out] at hle; exact absurd hle (by decide)
      obtain ⟨w1, hw1_eff, hw1_lt, hw1_00, hnotw1⟩ := hex_nonmon (0 : Fin 5) (0 : Fin 5) h00_out (Or.inl ⟨rfl, rfl⟩)
      obtain ⟨w2, hw2_eff, hw2_lt, hw2_2m, hnotw2⟩ := hex_nonmon (2 : Fin 5) m h2m_out (Or.inr (Or.inl ⟨rfl, rfl⟩))
      obtain ⟨w3, hw3_eff, hw3_lt, hw3_3m, hnotw3⟩ := hex_nonmon (3 : Fin 5) m h3m_out (Or.inr (Or.inr ⟨rfl, rfl⟩))
      have hw_uniq : ∀ w, w ∈ effInputs (C.gates.getD jout ⟨GateOp.or, []⟩) → w < 10 + jout → 10 + jnot ∈ reach C w → w = w1 := by
        intro w hw_eff hw_lt hnotw
        have hwR : w ∈ reach C C.output := reach_closed C C.output jout w hjout (htop ▸ reachDown_top_mem C C.output C.gates.length)
          (by simp only [gateDeps, List.mem_filter, decide_eq_true_eq]; exact ⟨hw_eff, hw_lt⟩)
        have hw1R : w1 ∈ reach C C.output := reach_closed C C.output jout w1 hjout (htop ▸ reachDown_top_mem C C.output C.gates.length)
          (by simp only [gateDeps, List.mem_filter, decide_eq_true_eq]; exact ⟨hw1_eff, hw1_lt⟩)
        have hw_ne_not : w ≠ 10 + jnot := by intro h; have := hfalse_in (0 : Fin 5) m w hw_eff hw_lt h0m_out; rw [h, hn_0m] at this; exact Bool.noConfusion this
        have hw1_ne_not : w1 ≠ 10 + jnot := by intro h; have := hfalse_in (0 : Fin 5) m w1 hw1_eff hw1_lt h0m_out; rw [h, hn_0m] at this; exact Bool.noConfusion this
        have hw10 : 10 ≤ w := by have := reach_le_top C w (10 + jnot) hnotw; omega
        have hw110 : 10 ≤ w1 := by have := reach_le_top C w1 (10 + jnot) hnotw1; omega
        by_contra hne
        obtain ⟨hjnot_not_Ga, hjout_not_Ga⟩ := hforbid_not_in_ga a ha_lt
        have hjw_G : w - 10 ∈ gAct C C.output := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by have : 10 + (w - 10) = w := (by omega); rwa [this]⟩
        have hjw1_G : w1 - 10 ∈ gAct C C.output := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by have : 10 + (w1 - 10) = w1 := (by omega); rwa [this]⟩
        have hjw_nGa : w - 10 ∉ gAct C a := fun hm => by have := reach_le_top C a (10 + (w - 10)) (Finset.mem_filter.mp hm).2; have := reach_le_top C w (10 + jnot) hnotw; omega
        have hjw1_nGa : w1 - 10 ∉ gAct C a := fun hm => by have := reach_le_top C a (10 + (w1 - 10)) (Finset.mem_filter.mp hm).2; have := reach_le_top C w1 (10 + jnot) hnotw1; omega
        have hsub : insert jout (insert jnot (insert (w - 10) (insert (w1 - 10) (gAct C a)))) ⊆ gAct C C.output := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | h1
          · exact hjout_G
          · rcases Finset.mem_insert.mp h1 with rfl | h2
            · exact hjnot_G
            · rcases Finset.mem_insert.mp h2 with rfl | h3
              · exact hjw_G
              · rcases Finset.mem_insert.mp h3 with rfl | h4
                · exact hjw1_G
                · exact hsub_gact a haR h4
        have hcard : (insert jout (insert jnot (insert (w - 10) (insert (w1 - 10) (gAct C a))))).card = (gAct C a).card + 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hjout_ne_jnot, show jout ≠ w - 10 by omega, show jout ≠ w1 - 10 by omega, hjout_not_Ga]),
              Finset.card_insert_of_notMem (by simp [show jnot ≠ w - 10 by omega, show jnot ≠ w1 - 10 by omega, hjnot_not_Ga]),
              Finset.card_insert_of_notMem (by simp [show w - 10 ≠ w1 - 10 by omega, hjw_nGa]),
              Finset.card_insert_of_notMem hjw1_nGa]
        have := Finset.card_le_card hsub; omega
      have hw2_eq := hw_uniq w2 hw2_eff hw2_lt hnotw2
      have hw3_eq := hw_uniq w3 hw3_eff hw3_lt hnotw3
      rw [hw2_eq] at hw2_2m; rw [hw3_eq] at hw3_3m
      have hw1R : w1 ∈ reach C C.output := reach_closed C C.output jout w1 hjout (htop ▸ reachDown_top_mem C C.output C.gates.length)
        (by simp only [gateDeps, List.mem_filter, decide_eq_true_eq]; exact ⟨hw1_eff, hw1_lt⟩)
      exact hkill_j1A w1 hw1R hw1_lt hnotw1 (hfalse_in (0 : Fin 5) m w1 hw1_eff hw1_lt h0m_out) hw1_00 hw2_2m hw3_3m
  ·
    have hleB : ∀ (u1 v1 u2 v2 : Fin 5),
        ((u1 = (2 : Fin 5) ∨ u1 = (3 : Fin 5)) ∨ u1 = u2) → (v1 = m ∨ v1 = v2) →
        ∀ i ∈ iAct C C.output, (oneEach u1 v1).getD i false ≤ (oneEach u2 v2).getD i false := by
      intro u1 v1 u2 v2 hu hv i hi
      have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      rw [hI0145] at hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      have hu' : u1 = u2 ∨ i ≠ u1.val := by
        rcases hu with (rfl | rfl) | rfl
        · right; omega
        · right; omega
        · left; rfl
      have hv' : v1 = v2 ∨ i ≠ 5 + v1.val := by
        rcases hv with hv1 | hv1
        · right; rw [hv1]; have : m.val ∈ ({1, 2, 3, 4} : Finset ℕ) := hm_set; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
        · left; exact hv1
      exact oneEach_le_of u1 v1 u2 v2 i hilt hu' hv'
    have hnot_forceB : ∀ (u1 v1 u2 v2 : Fin 5), A276 u1 v1 = true → A276 u2 v2 = false →
        ((u1 = (2 : Fin 5) ∨ u1 = (3 : Fin 5)) ∨ u1 = u2) → (v1 = m ∨ v1 = v2) →
        (C.wires (oneEach u1 v1)).getD (10 + jnot) false = true ∧ (C.wires (oneEach u2 v2)).getD (10 + jnot) false = false := by
      intro u1 v1 u2 v2 ht hf hu hv
      by_contra hbad
      have hle_not : (C.wires (oneEach u1 v1)).getD (10 + jnot) false ≤ (C.wires (oneEach u2 v2)).getD (10 + jnot) false := by
        revert hbad; cases (C.wires (oneEach u1 v1)).getD (10 + jnot) false <;> cases (C.wires (oneEach u2 v2)).getD (10 + jnot) false <;> decide
      have hle := reach_eval_mono_one_not C hF C.output jnot hjnot_eq (oneEach u1 v1) (oneEach u2 v2)
        (oneEach_len _ _) (oneEach_len _ _) (hleB u1 v1 u2 v2 hu hv) hle_not C.output (reachDown_top_mem C C.output C.gates.length)
      change C.eval (oneEach u1 v1) ≤ C.eval (oneEach u2 v2) at hle
      rw [hR u1 v1, hR u2 v2, ht, hf] at hle
      exact absurd hle (by decide)
    have hn_2m : (C.wires (oneEach (2 : Fin 5) m)).getD (10 + jnot) false = true :=
      (hnot_forceB (2 : Fin 5) m (0 : Fin 5) m hA2m hA0m (Or.inl (Or.inl rfl)) (Or.inl rfl)).1
    have hn_0m : (C.wires (oneEach (0 : Fin 5) m)).getD (10 + jnot) false = false :=
      (hnot_forceB (2 : Fin 5) m (0 : Fin 5) m hA2m hA0m (Or.inl (Or.inl rfl)) (Or.inl rfl)).2
    have hn_1m : (C.wires (oneEach (1 : Fin 5) m)).getD (10 + jnot) false = false :=
      (hnot_forceB (2 : Fin 5) m (1 : Fin 5) m hA2m hA1m (Or.inl (Or.inl rfl)) (Or.inl rfl)).2
    have hn_20 : (C.wires (oneEach (2 : Fin 5) (0 : Fin 5))).getD (10 + jnot) false = false :=
      (hnot_forceB (2 : Fin 5) m (2 : Fin 5) (0 : Fin 5) hA2m hA20 (Or.inr rfl) (Or.inl rfl)).2
    obtain ⟨a, ha_lt, ha_eff, hval_not⟩ := hnot_nonconst (oneEach (2 : Fin 5) m) (oneEach (0 : Fin 5) m)
      (oneEach_len _ _) (oneEach_len _ _) (by rw [hn_2m, hn_0m]; decide)
    have haR : a ∈ reach C C.output :=
      reach_closed C C.output jnot a hjnot_lt hjnot_R
        (by simp only [gateDeps, ha_eff, List.mem_filter, List.mem_cons, List.not_mem_nil, decide_eq_true_eq, or_false]; exact ⟨trivial, ha_lt⟩)
    have hnAct_a : nAct C a = ∅ := hmon_of_not_not a haR (fun hm => by have := reach_le_top C a (10 + jnot) hm; omega)
    have ha_2m : (C.wires (oneEach (2 : Fin 5) m)).getD a false = false := by
      have hv := hval_not (oneEach (2 : Fin 5) m) (oneEach_len _ _); rw [hn_2m] at hv; revert hv; cases (C.wires (oneEach (2 : Fin 5) m)).getD a false <;> decide
    have ha_0m : (C.wires (oneEach (0 : Fin 5) m)).getD a false = true := by
      have hv := hval_not (oneEach (0 : Fin 5) m) (oneEach_len _ _); rw [hn_0m] at hv; revert hv; cases (C.wires (oneEach (0 : Fin 5) m)).getD a false <;> decide
    have ha_1m : (C.wires (oneEach (1 : Fin 5) m)).getD a false = true := by
      have hv := hval_not (oneEach (1 : Fin 5) m) (oneEach_len _ _); rw [hn_1m] at hv; revert hv; cases (C.wires (oneEach (1 : Fin 5) m)).getD a false <;> decide
    have ha_20 : (C.wires (oneEach (2 : Fin 5) (0 : Fin 5))).getD a false = true := by
      have hv := hval_not (oneEach (2 : Fin 5) (0 : Fin 5)) (oneEach_len _ _); rw [hn_20] at hv; revert hv; cases (C.wires (oneEach (2 : Fin 5) (0 : Fin 5))).getD a false <;> decide
    have ha_00 : (C.wires (oneEach (0 : Fin 5) (0 : Fin 5))).getD a false = true := by
      have hle := reach_eval_mono C hF a hnAct_a (oneEach (0 : Fin 5) m) (oneEach (0 : Fin 5) (0 : Fin 5))
        (oneEach_len _ _) (oneEach_len _ _) (fun i hi => hleB (0 : Fin 5) m (0 : Fin 5) (0 : Fin 5) (Or.inr rfl) (Or.inl rfl) i (hsub_iact a haR hi))
        a (reachDown_top_mem C a C.gates.length)
      rw [ha_0m] at hle; exact Bool.eq_true_of_true_le hle
    have ha_10 : (C.wires (oneEach (1 : Fin 5) (0 : Fin 5))).getD a false = true := by
      have hle := reach_eval_mono C hF a hnAct_a (oneEach (1 : Fin 5) m) (oneEach (1 : Fin 5) (0 : Fin 5))
        (oneEach_len _ _) (oneEach_len _ _) (fun i hi => hleB (1 : Fin 5) m (1 : Fin 5) (0 : Fin 5) (Or.inr rfl) (Or.inl rfl) i (hsub_iact a haR hi))
        a (reachDown_top_mem C a C.gates.length)
      rw [ha_1m] at hle; exact Bool.eq_true_of_true_le hle
    have ha_40 : (C.wires (oneEach (4 : Fin 5) (0 : Fin 5))).getD a false = true := by
      have hle := reach_eval_mono C hF a hnAct_a (oneEach (2 : Fin 5) (0 : Fin 5)) (oneEach (4 : Fin 5) (0 : Fin 5))
        (oneEach_len _ _) (oneEach_len _ _) (fun i hi => hleB (2 : Fin 5) (0 : Fin 5) (4 : Fin 5) (0 : Fin 5) (Or.inl (Or.inl rfl)) (Or.inr rfl) i (hsub_iact a haR hi))
        a (reachDown_top_mem C a C.gates.length)
      rw [ha_20] at hle; exact Bool.eq_true_of_true_le hle
    have hn_00 : (C.wires (oneEach (0 : Fin 5) (0 : Fin 5))).getD (10 + jnot) false = false := by rw [hval_not _ (oneEach_len _ _), ha_00]; rfl
    have hn_10 : (C.wires (oneEach (1 : Fin 5) (0 : Fin 5))).getD (10 + jnot) false = false := by rw [hval_not _ (oneEach_len _ _), ha_10]; rfl
    have hn_40 : (C.wires (oneEach (4 : Fin 5) (0 : Fin 5))).getD (10 + jnot) false = false := by rw [hval_not _ (oneEach_len _ _), ha_40]; rfl
    have hjout_ne_jnot : jout ≠ jnot := by
      intro heq; have h1 := hout_eval (0 : Fin 5) (0 : Fin 5); rw [heq, hn_00, hA00] at h1; exact Bool.noConfusion h1
    have h0a : 0 ∈ iAct C a := by
      obtain ⟨i, hi, hne⟩ := hdiff_w a (0 : Fin 5) m (2 : Fin 5) m (by rw [ha_0m, ha_2m]; decide)
      have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hiout := hsub_iact a haR hi; rw [hI0145] at hiout; simp only [Finset.mem_insert, Finset.mem_singleton] at hiout
      have hor := oneEach_ne_or (0 : Fin 5) m (2 : Fin 5) m i hilt hne
      have : i = 0 := by
        rcases hor with ⟨_, h⟩ | ⟨h, _⟩
        · omega
        · exact absurd rfl h
      rwa [← this]
    have h1a : 1 ∈ iAct C a := by
      obtain ⟨i, hi, hne⟩ := hdiff_w a (1 : Fin 5) m (2 : Fin 5) m (by rw [ha_1m, ha_2m]; decide)
      have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hiout := hsub_iact a haR hi; rw [hI0145] at hiout; simp only [Finset.mem_insert, Finset.mem_singleton] at hiout
      have hor := oneEach_ne_or (1 : Fin 5) m (2 : Fin 5) m i hilt hne
      have : i = 1 := by
        rcases hor with ⟨_, h⟩ | ⟨h, _⟩
        · omega
        · exact absurd rfl h
      rwa [← this]
    have h5a : 5 ∈ iAct C a := by
      obtain ⟨i, hi, hne⟩ := hdiff_w a (2 : Fin 5) (0 : Fin 5) (2 : Fin 5) m (by rw [ha_20, ha_2m]; decide)
      have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hiout := hsub_iact a haR hi; rw [hI0145] at hiout; simp only [Finset.mem_insert, Finset.mem_singleton] at hiout
      have hor := oneEach_ne_or (2 : Fin 5) (0 : Fin 5) (2 : Fin 5) m i hilt hne
      have : i = 5 := by
        rcases hor with ⟨h, _⟩ | ⟨_, h⟩
        · exact absurd rfl h
        · have : m.val ∈ ({1, 2, 3, 4} : Finset ℕ) := hm_set; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
      rwa [← this]
    have hIa_ge3 : 3 ≤ (iAct C a).card := by
      have hsub : ({0, 1, 5} : Finset ℕ) ⊆ iAct C a := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
      calc 3 = ({0, 1, 5} : Finset ℕ).card := by decide
        _ ≤ (iAct C a).card := Finset.card_le_card hsub
    obtain ⟨ha10, hGa_ge2⟩ := hiact_ge_gact a haR hIa_ge3
    have hGa_ge2' : 2 ≤ (gAct C a).card := by omega
    have hjout_op_ne : (C.gates.getD jout ⟨GateOp.or, []⟩).op ≠ GateOp.not := by
      intro heq
      have hm : jout ∈ nAct C C.output := Finset.mem_filter.mpr ⟨hjout_G, (isNot_eq_true _).mpr heq⟩
      rw [hjnot_eq, Finset.mem_singleton] at hm; exact hjout_ne_jnot hm
    have hjout_ao : (C.gates.getD jout ⟨GateOp.or, []⟩).op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := by
      have hmem : C.gates.getD jout ⟨GateOp.or, []⟩ ∈ C.gates := by rw [List.getD_eq_getElem _ _ hjout]; exact List.getElem_mem hjout
      rcases (hF _ hmem).1 with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr h2
      · exact absurd h3 hjout_op_ne

    have hcover1 : ∀ z ∈ reach C C.output, (iAct C z).card ≤ 2 →
        (C.wires (oneEach (0 : Fin 5) m)).getD z false = false →
        (C.wires (oneEach (1 : Fin 5) m)).getD z false = false →
        (C.wires (oneEach (2 : Fin 5) (0 : Fin 5))).getD z false = false →
        ((C.wires (oneEach (0 : Fin 5) (0 : Fin 5))).getD z false = true →
          (C.wires (oneEach (1 : Fin 5) (0 : Fin 5))).getD z false = false ∧ (C.wires (oneEach (4 : Fin 5) (0 : Fin 5))).getD z false = false) ∧
        ((C.wires (oneEach (1 : Fin 5) (0 : Fin 5))).getD z false = true →
          (C.wires (oneEach (4 : Fin 5) (0 : Fin 5))).getD z false = false) := by
      intro z hz hz2 hz0m hz1m hz20
      have h5_of : ∀ (u : Fin 5), (u = (0 : Fin 5) ∨ u = (1 : Fin 5)) →
          (C.wires (oneEach u (0 : Fin 5))).getD z false = true → 5 ∈ iAct C z := by
        intro u hu ht
        have hfm : (C.wires (oneEach u m)).getD z false = false := by rcases hu with rfl | rfl; exact hz0m; exact hz1m
        obtain ⟨i, hi, hne⟩ := hdiff_w z u (0 : Fin 5) u m (by rw [ht, hfm]; decide)
        have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have hiout := hsub_iact z hz hi; rw [hI0145] at hiout; simp only [Finset.mem_insert, Finset.mem_singleton] at hiout
        have hor := oneEach_ne_or u (0 : Fin 5) u m i hilt hne
        have : i = 5 := by
          rcases hor with ⟨h, _⟩ | ⟨_, h⟩
          · exact absurd rfl h
          · have : m.val ∈ ({1, 2, 3, 4} : Finset ℕ) := hm_set; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
        rwa [← this]
      have hu_of : ∀ (u : Fin 5), u.val ∈ ({0, 1, 4} : Finset ℕ) →
          (C.wires (oneEach u (0 : Fin 5))).getD z false = true → u.val ∈ iAct C z := by
        intro u hu ht
        obtain ⟨i, hi, hne⟩ := hdiff_w z u (0 : Fin 5) (2 : Fin 5) (0 : Fin 5) (by rw [ht, hz20]; decide)
        have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have hiout := hsub_iact z hz hi; rw [hI0145] at hiout; simp only [Finset.mem_insert, Finset.mem_singleton] at hiout
        have hor := oneEach_ne_or u (0 : Fin 5) (2 : Fin 5) (0 : Fin 5) i hilt hne
        have : i = u.val := by
          rcases hor with ⟨_, h⟩ | ⟨h, _⟩
          · omega
          · exact absurd rfl h
        rwa [← this]
      constructor
      · intro h0t
        have h0z := hu_of (0 : Fin 5) (by decide) h0t
        have h5z := h5_of (0 : Fin 5) (Or.inl rfl) h0t
        constructor
        · by_contra h1ne; have h1t := Bool.eq_true_of_not_eq_false h1ne
          have h1z := hu_of (1 : Fin 5) (by decide) h1t
          have hsub : ({0, 1, 5} : Finset ℕ) ⊆ iAct C z := by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
          have h3 := Finset.card_le_card hsub; have hc : ({0, 1, 5} : Finset ℕ).card = 3 := by decide
          omega
        · by_contra h4ne; have h4t := Bool.eq_true_of_not_eq_false h4ne
          have h4z := hu_of (4 : Fin 5) (by decide) h4t
          have hsub : ({0, 4, 5} : Finset ℕ) ⊆ iAct C z := by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
          have h3 := Finset.card_le_card hsub; have hc : ({0, 4, 5} : Finset ℕ).card = 3 := by decide
          omega
      · intro h1t
        have h1z := hu_of (1 : Fin 5) (by decide) h1t
        have h5z := h5_of (1 : Fin 5) (Or.inr rfl) h1t
        by_contra h4ne; have h4t := Bool.eq_true_of_not_eq_false h4ne
        have h4z := hu_of (4 : Fin 5) (by decide) h4t
        have hsub : ({1, 4, 5} : Finset ℕ) ⊆ iAct C z := by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
        have h3 := Finset.card_le_card hsub; have hc : ({1, 4, 5} : Finset ℕ).card = 3 := by decide
        omega

    have hj1B_cover : ∀ w ∈ reach C C.output, w < 10 + jout → 10 + jnot ∈ reach C w → w ≠ 10 + jnot →
        (C.wires (oneEach (0 : Fin 5) m)).getD w false = false →
        (C.wires (oneEach (1 : Fin 5) m)).getD w false = false →
        (C.wires (oneEach (2 : Fin 5) (0 : Fin 5))).getD w false = false →
        (gAct C a).card = 2 ∧
        ((C.wires (oneEach (0 : Fin 5) (0 : Fin 5))).getD w false = true →
          (C.wires (oneEach (1 : Fin 5) (0 : Fin 5))).getD w false = false ∧ (C.wires (oneEach (4 : Fin 5) (0 : Fin 5))).getD w false = false) ∧
        ((C.wires (oneEach (1 : Fin 5) (0 : Fin 5))).getD w false = true →
          (C.wires (oneEach (4 : Fin 5) (0 : Fin 5))).getD w false = false) := by
      intro w hw hwlt hnotw hw_ne_not hw0m hw1m hw20
      have hw10 : 10 ≤ w := by have := reach_le_top C w (10 + jnot) hnotw; omega
      let j1 := w - 10
      have hj1_lt : j1 < C.gates.length := by omega
      have hw_eq : w = 10 + j1 := by omega
      have hj1_G : j1 ∈ gAct C C.output := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj1_lt, hw_eq ▸ hw⟩
      have hj1_not_Ga : j1 ∉ gAct C a := fun hm => by have := reach_le_top C a (10 + j1) (Finset.mem_filter.mp hm).2; have := reach_le_top C w (10 + jnot) hnotw; omega
      have hj1_ne_not : j1 ≠ jnot := by omega
      have hj1_ne_out : j1 ≠ jout := by omega
      obtain ⟨hjnot_not_Ga, hjout_not_Ga⟩ := hforbid_not_in_ga a ha_lt
      have hsub_all : insert jout (insert jnot (insert j1 (gAct C a))) ⊆ gAct C C.output := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact hjout_G
        · rcases Finset.mem_insert.mp hx1 with rfl | hx2
          · exact hjnot_G
          · rcases Finset.mem_insert.mp hx2 with rfl | hx3
            · exact hj1_G
            · exact hsub_gact a haR hx3
      have hcard_all : (insert jout (insert jnot (insert j1 (gAct C a)))).card = (gAct C a).card + 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hjout_ne_jnot, hj1_ne_out.symm, hjout_not_Ga]),
            Finset.card_insert_of_notMem (by simp [hj1_ne_not.symm, hjnot_not_Ga]),
            Finset.card_insert_of_notMem hj1_not_Ga]
      have hGa2 : (gAct C a).card = 2 := by have := Finset.card_le_card hsub_all; omega
      have hG_eq : gAct C C.output = insert jout (insert jnot (insert j1 (gAct C a))) :=
        (Finset.eq_of_subset_of_card_le hsub_all (by omega)).symm
      refine ⟨hGa2, ?_⟩
      have hj1_not_op : (C.gates.getD j1 ⟨GateOp.or, []⟩).op ≠ GateOp.not := by
        intro heq; have hm : j1 ∈ nAct C C.output := Finset.mem_filter.mpr ⟨hj1_G, (isNot_eq_true _).mpr heq⟩
        rw [hjnot_eq, Finset.mem_singleton] at hm; exact hj1_ne_not hm
      have hj1_ao : (C.gates.getD j1 ⟨GateOp.or, []⟩).op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := by
        have hmem : C.gates.getD j1 ⟨GateOp.or, []⟩ ∈ C.gates := by rw [List.getD_eq_getElem _ _ hj1_lt]; exact List.getElem_mem hj1_lt
        rcases (hF _ hmem).1 with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr h2
        · exact absurd h3 hj1_not_op
      have hnot_dep : 10 + jnot ∈ gateDeps C j1 := by
        obtain ⟨j', hj'lt, hj'w, hnot_dep'⟩ := reach_parent C w (10 + jnot) hnotw hw_ne_not.symm
        have hj'G : j' ∈ gAct C C.output := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj'lt, reach_subset_of_mem C C.output w hw hj'w⟩
        have hj'le : 10 + j' ≤ 10 + j1 := hw_eq ▸ reach_le_top C w (10 + j') hj'w
        have hj'gt : 10 + jnot < 10 + j' := by simp only [gateDeps, List.mem_filter, decide_eq_true_eq] at hnot_dep'; exact hnot_dep'.2
        rw [hG_eq] at hj'G
        rcases Finset.mem_insert.mp hj'G with rfl | h1
        · omega
        · rcases Finset.mem_insert.mp h1 with rfl | h2
          · omega
          · rcases Finset.mem_insert.mp h2 with rfl | h3
            · exact hnot_dep'
            · have := reach_le_top C a (10 + j') (Finset.mem_filter.mp h3).2; omega
      have hnot_eff : 10 + jnot ∈ effInputs (C.gates.getD j1 ⟨GateOp.or, []⟩) := by simp only [gateDeps, List.mem_filter] at hnot_dep; exact hnot_dep.1
      have hnot_lt_j1 : 10 + jnot < 10 + j1 := by simp only [gateDeps, List.mem_filter, decide_eq_true_eq] at hnot_dep; exact hnot_dep.2
      rcases hj1_ao with hop1 | hop1
      ·
        have hfalse_and : ∀ x : List Bool, x.length = 10 → (C.wires x).getD (10 + jnot) false = false → (C.wires x).getD w false = false := by
          intro x hx hnf
          rw [hw_eq, circuit_wires_getD_gate C x hx j1 hj1_lt, hop1]
          by_contra ht; have ht' := Bool.eq_true_of_not_eq_false ht
          simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq] at ht'
          have h1 := ht' _ ⟨10 + jnot, hnot_eff, rfl⟩
          simp only [hnot_lt_j1, ↓reduceIte, hnf] at h1; exact Bool.noConfusion h1
        exact ⟨fun h0 => by rw [hfalse_and _ (oneEach_len _ _) hn_00] at h0; exact Bool.noConfusion h0,
               fun h1 => by rw [hfalse_and _ (oneEach_len _ _) hn_10] at h1; exact Bool.noConfusion h1⟩
      ·
        have hel1 := effInputs_len_le hF hj1_lt
        rw [hop1] at hel1; simp only [isNot, ↓reduceIte] at hel1
        have hother_or : ∀ x : List Bool, x.length = 10 → (C.wires x).getD (10 + jnot) false = false →
            (C.wires x).getD w false = true →
            ∃ u1 ∈ effInputs (C.gates.getD j1 ⟨GateOp.or, []⟩), u1 ≠ 10 + jnot ∧ u1 < 10 + j1 ∧ (C.wires x).getD u1 false = true := by
          intro x hx hnf hwt
          rw [hw_eq, circuit_wires_getD_gate C x hx j1 hj1_lt, hop1] at hwt
          simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq] at hwt
          obtain ⟨_, ⟨u1, hu1_eff, rfl⟩, hu1t⟩ := hwt
          have hu1lt : u1 < 10 + j1 := by by_contra h; simp [h] at hu1t
          simp only [hu1lt, ↓reduceIte] at hu1t
          have hu1ne : u1 ≠ 10 + jnot := by intro h; rw [h, hnf] at hu1t; exact Bool.noConfusion hu1t
          exact ⟨u1, hu1_eff, hu1ne, hu1lt, hu1t⟩
        have huniq_u1 : ∀ u1 u2, u1 ∈ effInputs (C.gates.getD j1 ⟨GateOp.or, []⟩) → u2 ∈ effInputs (C.gates.getD j1 ⟨GateOp.or, []⟩) →
            u1 ≠ 10 + jnot → u2 ≠ 10 + jnot → u1 = u2 := by
          intro u1 u2 h1 h2 hn1 hn2
          cases heff : effInputs (C.gates.getD j1 ⟨GateOp.or, []⟩) with
          | nil => rw [heff] at h1; simp at h1
          | cons p tl =>
            cases tl with
            | nil => rw [heff] at h1 h2; simp at h1 h2; rw [h1, h2]
            | cons q tl2 =>
              have htl2 : tl2 = [] := by rw [heff] at hel1; simp only [List.length_cons] at hel1; cases tl2 with | nil => rfl | cons _ _ => simp at hel1
              subst htl2; rw [heff] at hnot_eff h1 h2
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hnot_eff h1 h2
              rcases hnot_eff with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | rfl | exact absurd rfl hn1 | exact absurd rfl hn2
        have hu1_false : ∀ u1, u1 ∈ effInputs (C.gates.getD j1 ⟨GateOp.or, []⟩) → u1 < 10 + j1 →
            ∀ x : List Bool, x.length = 10 → (C.wires x).getD w false = false → (C.wires x).getD u1 false = false := by
          intro u1 hu1 hu1lt x hx hwf
          rw [hw_eq, circuit_wires_getD_gate C x hx j1 hj1_lt, hop1] at hwf
          by_contra ht; have ht' := Bool.eq_true_of_not_eq_false ht
          have htr : GateOp.or.eval ((effInputs (C.gates.getD j1 ⟨GateOp.or, []⟩)).map
              (fun z => if z < 10 + j1 then (C.wires x).getD z false else false)) = true := by
            simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
            exact ⟨true, ⟨u1, hu1, by simp only [hu1lt, ↓reduceIte, ht']⟩, rfl⟩
          rw [htr] at hwf; exact Bool.noConfusion hwf
        have hu1_le2 : ∀ u1, u1 ∈ effInputs (C.gates.getD j1 ⟨GateOp.or, []⟩) → u1 < 10 + j1 → u1 ≠ 10 + jnot →
            u1 ∈ reach C C.output ∧ (iAct C u1).card ≤ 2 := by
          intro u1 hu1 hu1lt hu1ne
          have hu1dep : u1 ∈ gateDeps C j1 := by simp only [gateDeps, List.mem_filter, decide_eq_true_eq]; exact ⟨hu1, hu1lt⟩
          have hu1R : u1 ∈ reach C C.output := reach_closed C C.output j1 u1 hj1_lt (hw_eq ▸ hw) hu1dep
          have hu1in : u1 ∈ reach C a ∪ iAct C C.output := by
            by_cases h10 : u1 < 10
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h10, hu1R⟩)
            · have huG : u1 - 10 ∈ gAct C C.output := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by have : 10 + (u1 - 10) = u1 := (by omega); rwa [this]⟩
              rw [hG_eq] at huG
              rcases Finset.mem_insert.mp huG with h1 | h1
              · omega
              · rcases Finset.mem_insert.mp h1 with h2 | h2
                · omega
                · rcases Finset.mem_insert.mp h2 with h3 | h3
                  · omega
                  · apply Finset.mem_union_left; have hm := (Finset.mem_filter.mp h3).2; have : 10 + (u1 - 10) = u1 := (by omega); rwa [this] at hm
          have hu1_ne_a : u1 ≠ a := by intro h; have := hu1_false u1 hu1 hu1lt _ (oneEach_len _ _) hw0m; rw [h, ha_0m] at this; exact Bool.noConfusion this
          exact ⟨hu1R, hsmall_of_sub_a a haR ha10 hGa2 u1 hu1in hu1_ne_a⟩
        constructor
        · intro h0t
          obtain ⟨u1, hu1, hu1ne, hu1lt, hu1_00⟩ := hother_or _ (oneEach_len _ _) hn_00 h0t
          obtain ⟨hu1R, hu1_2⟩ := hu1_le2 u1 hu1 hu1lt hu1ne
          have hcov := (hcover1 u1 hu1R hu1_2 (hu1_false u1 hu1 hu1lt _ (oneEach_len _ _) hw0m)
            (hu1_false u1 hu1 hu1lt _ (oneEach_len _ _) hw1m) (hu1_false u1 hu1 hu1lt _ (oneEach_len _ _) hw20)).1 hu1_00
          constructor
          · by_contra h1ne; obtain ⟨u2, hu2, hu2ne, _, hu2_10⟩ := hother_or _ (oneEach_len _ _) hn_10 (Bool.eq_true_of_not_eq_false h1ne)
            rw [huniq_u1 u2 u1 hu2 hu1 hu2ne hu1ne, hcov.1] at hu2_10; exact Bool.noConfusion hu2_10
          · by_contra h4ne; obtain ⟨u2, hu2, hu2ne, _, hu2_40⟩ := hother_or _ (oneEach_len _ _) hn_40 (Bool.eq_true_of_not_eq_false h4ne)
            rw [huniq_u1 u2 u1 hu2 hu1 hu2ne hu1ne, hcov.2] at hu2_40; exact Bool.noConfusion hu2_40
        · intro h1t
          obtain ⟨u1, hu1, hu1ne, hu1lt, hu1_10⟩ := hother_or _ (oneEach_len _ _) hn_10 h1t
          obtain ⟨hu1R, hu1_2⟩ := hu1_le2 u1 hu1 hu1lt hu1ne
          have hcov := (hcover1 u1 hu1R hu1_2 (hu1_false u1 hu1 hu1lt _ (oneEach_len _ _) hw0m)
            (hu1_false u1 hu1 hu1lt _ (oneEach_len _ _) hw1m) (hu1_false u1 hu1 hu1lt _ (oneEach_len _ _) hw20)).2 hu1_10
          by_contra h4ne; obtain ⟨u2, hu2, hu2ne, _, hu2_40⟩ := hother_or _ (oneEach_len _ _) hn_40 (Bool.eq_true_of_not_eq_false h4ne)
          rw [huniq_u1 u2 u1 hu2 hu1 hu2ne hu1ne, hcov] at hu2_40; exact Bool.noConfusion hu2_40
    rcases hjout_ao with hop | hop
    ·
      have h2m_out := hout_eval (2 : Fin 5) m; rw [hA2m] at h2m_out
      have h00_out := hout_eval (0 : Fin 5) (0 : Fin 5); rw [hA00] at h00_out
      have h10_out := hout_eval (1 : Fin 5) (0 : Fin 5); rw [hA10] at h10_out
      have h40_out := hout_eval (4 : Fin 5) (0 : Fin 5); rw [hA40] at h40_out
      have h0m_out := hout_eval (0 : Fin 5) m; rw [hA0m] at h0m_out
      have h1m_out := hout_eval (1 : Fin 5) m; rw [hA1m] at h1m_out
      have h20_out := hout_eval (2 : Fin 5) (0 : Fin 5); rw [hA20] at h20_out
      have htrue_in : ∀ (u v : Fin 5) (w : ℕ), w ∈ effInputs (C.gates.getD jout ⟨GateOp.or, []⟩) →
          (C.wires (oneEach u v)).getD (10 + jout) false = true →
          (if w < 10 + jout then (C.wires (oneEach u v)).getD w false else false) = true := by
        intro u v w hw ht; rw [hout_step _ (oneEach_len _ _), hop] at ht
        simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq] at ht; exact ht _ ⟨w, hw, rfl⟩
      have hex_nonmon : ∀ (u v : Fin 5), (C.wires (oneEach u v)).getD (10 + jout) false = false →
          ∃ w ∈ effInputs (C.gates.getD jout ⟨GateOp.or, []⟩), w < 10 + jout ∧
            (C.wires (oneEach u v)).getD w false = false ∧ 10 + jnot ∈ reach C w ∧ w ≠ 10 + jnot := by
        intro u v hf
        rw [hout_step _ (oneEach_len _ _), hop] at hf
        have hex : ∃ w ∈ effInputs (C.gates.getD jout ⟨GateOp.or, []⟩),
            (if w < 10 + jout then (C.wires (oneEach u v)).getD w false else false) = false := by
          by_contra hno; push Not at hno
          have ht : GateOp.and.eval ((effInputs (C.gates.getD jout ⟨GateOp.or, []⟩)).map
              (fun z => if z < 10 + jout then (C.wires (oneEach u v)).getD z false else false)) = true := by
            simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]
            rintro _ ⟨z, hz, rfl⟩; exact Bool.eq_true_of_not_eq_false (hno z hz)
          rw [ht] at hf; exact Bool.noConfusion hf
        obtain ⟨w, hw_eff, hwf⟩ := hex
        have hw00 := htrue_in (0 : Fin 5) (0 : Fin 5) w hw_eff h00_out
        have hwlt : w < 10 + jout := by by_contra h; simp [h] at hw00
        simp only [hwlt, ↓reduceIte] at hwf hw00
        have hw2m := htrue_in (2 : Fin 5) m w hw_eff h2m_out; simp only [hwlt, ↓reduceIte] at hw2m
        have hw_ne_not : w ≠ 10 + jnot := by intro h; rw [h, hn_00] at hw00; exact Bool.noConfusion hw00
        have hnotw : 10 + jnot ∈ reach C w := by
          by_contra hnn
          have hwR : w ∈ reach C C.output := reach_closed C C.output jout w hjout (htop ▸ reachDown_top_mem C C.output C.gates.length)
            (by simp only [gateDeps, List.mem_filter, decide_eq_true_eq]; exact ⟨hw_eff, hwlt⟩)
          have hle := reach_eval_mono C hF w (hmon_of_not_not w hwR hnn) (oneEach (2 : Fin 5) m) (oneEach u v)
            (oneEach_len _ _) (oneEach_len _ _)
            (fun i hi => hleB (2 : Fin 5) m u v (Or.inl (Or.inl rfl)) (Or.inl rfl) i (hsub_iact w hwR hi))
            w (reachDown_top_mem C w C.gates.length)
          rw [hw2m, hwf] at hle; exact absurd hle (by decide)
        exact ⟨w, hw_eff, hwlt, hwf, hnotw, hw_ne_not⟩
      obtain ⟨w1, hw1_eff, hw1_lt, hw1_0m, hnotw1, hw1_ne_not⟩ := hex_nonmon (0 : Fin 5) m h0m_out
      obtain ⟨w2, hw2_eff, hw2_lt, hw2_1m, hnotw2, hw2_ne_not⟩ := hex_nonmon (1 : Fin 5) m h1m_out
      obtain ⟨w3, hw3_eff, hw3_lt, hw3_20, hnotw3, hw3_ne_not⟩ := hex_nonmon (2 : Fin 5) (0 : Fin 5) h20_out
      have hw_uniq : ∀ w, w ∈ effInputs (C.gates.getD jout ⟨GateOp.or, []⟩) → w < 10 + jout → 10 + jnot ∈ reach C w → w ≠ 10 + jnot → w = w1 := by
        intro w hw_eff hw_lt hnotw hne_not
        have hwR : w ∈ reach C C.output := reach_closed C C.output jout w hjout (htop ▸ reachDown_top_mem C C.output C.gates.length)
          (by simp only [gateDeps, List.mem_filter, decide_eq_true_eq]; exact ⟨hw_eff, hw_lt⟩)
        have hw1R : w1 ∈ reach C C.output := reach_closed C C.output jout w1 hjout (htop ▸ reachDown_top_mem C C.output C.gates.length)
          (by simp only [gateDeps, List.mem_filter, decide_eq_true_eq]; exact ⟨hw1_eff, hw1_lt⟩)
        have hw10 : 10 ≤ w := by have := reach_le_top C w (10 + jnot) hnotw; omega
        have hw110 : 10 ≤ w1 := by have := reach_le_top C w1 (10 + jnot) hnotw1; omega
        by_contra hne
        obtain ⟨hjnot_not_Ga, hjout_not_Ga⟩ := hforbid_not_in_ga a ha_lt
        have hjw_G : w - 10 ∈ gAct C C.output := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by have : 10 + (w - 10) = w := (by omega); rwa [this]⟩
        have hjw1_G : w1 - 10 ∈ gAct C C.output := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by have : 10 + (w1 - 10) = w1 := (by omega); rwa [this]⟩
        have hjw_nGa : w - 10 ∉ gAct C a := fun hm => by have := reach_le_top C a (10 + (w - 10)) (Finset.mem_filter.mp hm).2; have := reach_le_top C w (10 + jnot) hnotw; omega
        have hjw1_nGa : w1 - 10 ∉ gAct C a := fun hm => by have := reach_le_top C a (10 + (w1 - 10)) (Finset.mem_filter.mp hm).2; have := reach_le_top C w1 (10 + jnot) hnotw1; omega
        have hsub : insert jout (insert jnot (insert (w - 10) (insert (w1 - 10) (gAct C a)))) ⊆ gAct C C.output := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | h1
          · exact hjout_G
          · rcases Finset.mem_insert.mp h1 with rfl | h2
            · exact hjnot_G
            · rcases Finset.mem_insert.mp h2 with rfl | h3
              · exact hjw_G
              · rcases Finset.mem_insert.mp h3 with rfl | h4
                · exact hjw1_G
                · exact hsub_gact a haR h4
        have hcard : (insert jout (insert jnot (insert (w - 10) (insert (w1 - 10) (gAct C a))))).card = (gAct C a).card + 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hjout_ne_jnot, show jout ≠ w - 10 by omega, show jout ≠ w1 - 10 by omega, hjout_not_Ga]),
              Finset.card_insert_of_notMem (by simp [show jnot ≠ w - 10 by omega, show jnot ≠ w1 - 10 by omega, hjnot_not_Ga]),
              Finset.card_insert_of_notMem (by simp [show w - 10 ≠ w1 - 10 by omega, hjw_nGa]),
              Finset.card_insert_of_notMem hjw1_nGa]
        have := Finset.card_le_card hsub; omega
      rw [hw_uniq w2 hw2_eff hw2_lt hnotw2 hw2_ne_not] at hw2_1m
      rw [hw_uniq w3 hw3_eff hw3_lt hnotw3 hw3_ne_not] at hw3_20
      have hw1R : w1 ∈ reach C C.output := reach_closed C C.output jout w1 hjout (htop ▸ reachDown_top_mem C C.output C.gates.length)
        (by simp only [gateDeps, List.mem_filter, decide_eq_true_eq]; exact ⟨hw1_eff, hw1_lt⟩)
      have hcov := hj1B_cover w1 hw1R hw1_lt hnotw1 hw1_ne_not hw1_0m hw2_1m hw3_20
      have hw1_00 := htrue_in (0 : Fin 5) (0 : Fin 5) w1 hw1_eff h00_out; simp only [hw1_lt, ↓reduceIte] at hw1_00
      have hw1_10 := htrue_in (1 : Fin 5) (0 : Fin 5) w1 hw1_eff h10_out; simp only [hw1_lt, ↓reduceIte] at hw1_10
      have := (hcov.2.1 hw1_00).1; rw [this] at hw1_10; exact Bool.noConfusion hw1_10
    ·
      have h0m_out := hout_eval (0 : Fin 5) m; rw [hA0m] at h0m_out
      have h1m_out := hout_eval (1 : Fin 5) m; rw [hA1m] at h1m_out
      have h20_out := hout_eval (2 : Fin 5) (0 : Fin 5); rw [hA20] at h20_out
      have h00_out := hout_eval (0 : Fin 5) (0 : Fin 5); rw [hA00] at h00_out
      have h10_out := hout_eval (1 : Fin 5) (0 : Fin 5); rw [hA10] at h10_out
      have h40_out := hout_eval (4 : Fin 5) (0 : Fin 5); rw [hA40] at h40_out
      have h2m_out := hout_eval (2 : Fin 5) m; rw [hA2m] at h2m_out
      have hfalse_in : ∀ (u v : Fin 5) (w : ℕ), w ∈ effInputs (C.gates.getD jout ⟨GateOp.or, []⟩) → w < 10 + jout →
          (C.wires (oneEach u v)).getD (10 + jout) false = false → (C.wires (oneEach u v)).getD w false = false := by
        intro u v w hw hwlt hf
        rw [hout_step _ (oneEach_len _ _), hop] at hf
        by_contra ht; have ht' := Bool.eq_true_of_not_eq_false ht
        have htr : GateOp.or.eval ((effInputs (C.gates.getD jout ⟨GateOp.or, []⟩)).map
            (fun z => if z < 10 + jout then (C.wires (oneEach u v)).getD z false else false)) = true := by
          simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
          exact ⟨true, ⟨w, hw, by simp only [hwlt, ↓reduceIte, ht']⟩, rfl⟩
        rw [htr] at hf; exact Bool.noConfusion hf
      have hex_true : ∀ (u v : Fin 5), (C.wires (oneEach u v)).getD (10 + jout) false = true →
          ∃ w ∈ effInputs (C.gates.getD jout ⟨GateOp.or, []⟩), w < 10 + jout ∧ (C.wires (oneEach u v)).getD w false = true := by
        intro u v ht; rw [hout_step _ (oneEach_len _ _), hop] at ht
        simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq] at ht
        obtain ⟨_, ⟨w, hw, rfl⟩, hwt⟩ := ht
        have hwlt : w < 10 + jout := by by_contra h; simp [h] at hwt
        simp only [hwlt, ↓reduceIte] at hwt; exact ⟨w, hw, hwlt, hwt⟩
      obtain ⟨w0, hw0_eff, hw0_lt, hw0_00⟩ := hex_true (0 : Fin 5) (0 : Fin 5) h00_out
      obtain ⟨w1, hw1_eff, hw1_lt, hw1_10⟩ := hex_true (1 : Fin 5) (0 : Fin 5) h10_out
      obtain ⟨w4, hw4_eff, hw4_lt, hw4_40⟩ := hex_true (4 : Fin 5) (0 : Fin 5) h40_out
      have hel_out := effInputs_len_le hF hjout; rw [hop] at hel_out; simp only [isNot, ↓reduceIte] at hel_out

      have hkill_mon3 : ∀ w ∈ effInputs (C.gates.getD jout ⟨GateOp.or, []⟩), w < 10 + jout → 10 + jnot ∉ reach C w →
          (C.wires (oneEach (0 : Fin 5) (0 : Fin 5))).getD w false = true →
          (C.wires (oneEach (1 : Fin 5) (0 : Fin 5))).getD w false = true →
          (C.wires (oneEach (4 : Fin 5) (0 : Fin 5))).getD w false = true → False := by
        intro w hw_eff hwlt hnotw h0t h1t h4t
        have hwR : w ∈ reach C C.output := reach_closed C C.output jout w hjout (htop ▸ reachDown_top_mem C C.output C.gates.length)
          (by simp only [gateDeps, List.mem_filter, decide_eq_true_eq]; exact ⟨hw_eff, hwlt⟩)
        have hw0m := hfalse_in (0 : Fin 5) m w hw_eff hwlt h0m_out
        have hw20 := hfalse_in (2 : Fin 5) (0 : Fin 5) w hw_eff hwlt h20_out
        have h0w : 0 ∈ iAct C w := by
          obtain ⟨i, hi, hne⟩ := hdiff_w w (0 : Fin 5) (0 : Fin 5) (2 : Fin 5) (0 : Fin 5) (by rw [h0t, hw20]; decide)
          have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          have hiout := hsub_iact w hwR hi; rw [hI0145] at hiout; simp only [Finset.mem_insert, Finset.mem_singleton] at hiout
          have hor := oneEach_ne_or (0 : Fin 5) (0 : Fin 5) (2 : Fin 5) (0 : Fin 5) i hilt hne
          have : i = 0 := by
            rcases hor with ⟨_, h⟩ | ⟨h, _⟩
            · omega
            · exact absurd rfl h
          rwa [← this]
        have h1w : 1 ∈ iAct C w := by
          obtain ⟨i, hi, hne⟩ := hdiff_w w (1 : Fin 5) (0 : Fin 5) (2 : Fin 5) (0 : Fin 5) (by rw [h1t, hw20]; decide)
          have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          have hiout := hsub_iact w hwR hi; rw [hI0145] at hiout; simp only [Finset.mem_insert, Finset.mem_singleton] at hiout
          have hor := oneEach_ne_or (1 : Fin 5) (0 : Fin 5) (2 : Fin 5) (0 : Fin 5) i hilt hne
          have : i = 1 := by
            rcases hor with ⟨_, h⟩ | ⟨h, _⟩
            · omega
            · exact absurd rfl h
          rwa [← this]
        have h4w : 4 ∈ iAct C w := by
          obtain ⟨i, hi, hne⟩ := hdiff_w w (4 : Fin 5) (0 : Fin 5) (2 : Fin 5) (0 : Fin 5) (by rw [h4t, hw20]; decide)
          have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          have hiout := hsub_iact w hwR hi; rw [hI0145] at hiout; simp only [Finset.mem_insert, Finset.mem_singleton] at hiout
          have hor := oneEach_ne_or (4 : Fin 5) (0 : Fin 5) (2 : Fin 5) (0 : Fin 5) i hilt hne
          have : i = 4 := by
            rcases hor with ⟨_, h⟩ | ⟨h, _⟩
            · omega
            · exact absurd rfl h
          rwa [← this]
        have h5w : 5 ∈ iAct C w := by
          obtain ⟨i, hi, hne⟩ := hdiff_w w (0 : Fin 5) (0 : Fin 5) (0 : Fin 5) m (by rw [h0t, hw0m]; decide)
          have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          have hiout := hsub_iact w hwR hi; rw [hI0145] at hiout; simp only [Finset.mem_insert, Finset.mem_singleton] at hiout
          have hor := oneEach_ne_or (0 : Fin 5) (0 : Fin 5) (0 : Fin 5) m i hilt hne
          have : i = 5 := by
            rcases hor with ⟨h, _⟩ | ⟨_, h⟩
            · exact absurd rfl h
            · have : m.val ∈ ({1, 2, 3, 4} : Finset ℕ) := hm_set; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
          rwa [← this]
        have hIw_ge4 : 4 ≤ (iAct C w).card := by
          have hsub : ({0, 1, 4, 5} : Finset ℕ) ⊆ iAct C w := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption
          calc 4 = ({0, 1, 4, 5} : Finset ℕ).card := by decide
            _ ≤ (iAct C w).card := Finset.card_le_card hsub
        obtain ⟨hw10, hGw_ge3⟩ := hiact_ge_gact w hwR (by omega)
        let jw := w - 10
        have hjw_lt : jw < C.gates.length := by omega
        have hw_eq : w = 10 + jw := by omega
        have hslot_w := slot_bound C hF w jw hw_eq hjw_lt
        have hjout_not_Gw : jout ∉ gAct C w := fun hm => by have := reach_le_top C w (10 + jout) (Finset.mem_filter.mp hm).2; omega
        have hjnot_not_Gw : jnot ∉ gAct C w := fun hm => hnotw (Finset.mem_filter.mp hm).2
        have hsub_w : insert jout (insert jnot (gAct C w)) ⊆ gAct C C.output := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact hjout_G
          · rcases Finset.mem_insert.mp hx1 with rfl | hx2
            · exact hjnot_G
            · exact hsub_gact w hwR hx2
        have hcard_w : (insert jout (insert jnot (gAct C w))).card = (gAct C w).card + 2 := by
          rw [Finset.card_insert_of_notMem (by simp [hjout_ne_jnot, hjout_not_Gw]),
              Finset.card_insert_of_notMem hjnot_not_Gw]
        have hGw3 : (gAct C w).card = 3 := by have := Finset.card_le_card hsub_w; omega
        have hGw_eq : gAct C C.output = insert jout (insert jnot (gAct C w)) :=
          (Finset.eq_of_subset_of_card_le hsub_w (by omega)).symm
        have ha_in_Gw : a - 10 ∈ gAct C w := by
          have ha_ltG : a - 10 < C.gates.length := by have := reach_le_top C C.output a haR; omega
          have haG : a - 10 ∈ gAct C C.output := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_ltG, by have : 10 + (a - 10) = a := (by omega); rwa [this]⟩
          rw [hGw_eq] at haG
          rcases Finset.mem_insert.mp haG with h1 | h1
          · have := htop ▸ reach_le_top C C.output (10 + jnot) hjnot_R; omega
          · rcases Finset.mem_insert.mp h1 with h2 | h2
            · omega
            · exact h2
        have ha_in_Rw : a ∈ reach C w := by have := (Finset.mem_filter.mp ha_in_Gw).2; have h10 : 10 + (a - 10) = a := (by omega); rwa [h10] at this
        have hmult_w1 : ∀ z ∈ iAct C w ∪ ((gAct C w).erase jw).image (10 + ·), mult C w z = 1 := by
          have hsum0 : ∑ z ∈ iAct C w ∪ ((gAct C w).erase jw).image (10 + ·), (mult C w z - 1) = 0 := by have := hslot_w.2; omega
          intro z hz; have h0 := (Finset.sum_eq_zero_iff.mp hsum0) z hz; have h1 := hslot_w.1 z hz; omega
        have ha_ne_w : a ≠ w := by intro h; rw [h, hw20] at ha_20; exact Bool.noConfusion ha_20
        have hw_notin_a : w ∉ reach C a := fun hm => ha_ne_w (le_antisymm (reach_le_top C w a ha_in_Rw) (reach_le_top C a w hm))
        have hcut : ∀ j ∈ gAct C w, 10 + j ∉ reach C a → ∀ z ∈ gateDeps C j, z ≠ a → z ∉ reach C a := by
          intro j hjG hjna z hzdep hzne hza
          obtain ⟨j2, hj2lt, hj2a, hzj2⟩ := reach_parent C a z hza hzne
          have hj2G : j2 ∈ gAct C w := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj2lt, reach_subset_of_mem C w a ha_in_Rw hj2a⟩
          have hne : j ≠ j2 := fun h => hjna (h ▸ hj2a)
          have hzRw : z ∈ reach C w := reach_subset_of_mem C w a ha_in_Rw hza
          have hzle : z ≤ a := reach_le_top C a z hza
          have hale : a ≤ w := reach_le_top C w a ha_in_Rw
          have hzlt : z < w := by
            rcases lt_or_eq_of_le hzle with h | h
            · omega
            · exact absurd h hzne
          have hzW : z ∈ iAct C w ∪ ((gAct C w).erase jw).image (10 + ·) := by
            by_cases hz10 : z < 10
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hz10, hzRw⟩)
            · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z - 10, ?_, by omega⟩)
              refine Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
              have : 10 + (z - 10) = z := (by omega); rwa [this]
          have hmu1 := hmult_w1 z hzW
          have hsub : ({j, j2} : Finset ℕ) ⊆ gAct C w := by
            intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hjG
            · rw [Finset.mem_singleton.mp hx']; exact hj2G
          have hsum2 := Finset.sum_le_sum_of_subset (f := fun j' => (gateDeps C j').count z) hsub
          rw [Finset.sum_pair hne] at hsum2
          have hc1 : 1 ≤ (gateDeps C j).count z := List.count_pos_iff.mpr hzdep
          have hc2 : 1 ≤ (gateDeps C j2).count z := List.count_pos_iff.mpr hzj2
          change (gateDeps C j).count z + (gateDeps C j2).count z ≤ mult C w z at hsum2
          omega
        have heq_w := reach_eval_eq_outside C w a 0 hcut (Finset.mem_filter.mp h0a).2 (by omega)
          (oneEach (2 : Fin 5) (0 : Fin 5)) (oneEach (0 : Fin 5) (0 : Fin 5)) (oneEach_len _ _) (oneEach_len _ _)
          (fun i hi hi0 => by
            have hilt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
            have hiout := hsub_iact w hwR hi; rw [hI0145] at hiout; simp only [Finset.mem_insert, Finset.mem_singleton] at hiout
            exact oneEach_eq_of (2 : Fin 5) (0 : Fin 5) (0 : Fin 5) (0 : Fin 5) i hilt (Or.inr ⟨by omega, hi0⟩) (Or.inl rfl))
          (by rw [ha_20, ha_00]) w (reachDown_top_mem C w C.gates.length) (Or.inr hw_notin_a)
        rw [hw20, h0t] at heq_w; exact Bool.noConfusion heq_w

      obtain ⟨v, hv_eff, hv_lt, hv_2m⟩ := hex_true (2 : Fin 5) m h2m_out
      have hvR : v ∈ reach C C.output := reach_closed C C.output jout v hjout (htop ▸ reachDown_top_mem C C.output C.gates.length)
        (by simp only [gateDeps, List.mem_filter, decide_eq_true_eq]; exact ⟨hv_eff, hv_lt⟩)
      have hv_nonmon : 10 + jnot ∈ reach C v := by
        by_contra hnn
        have hle := reach_eval_mono C hF v (hmon_of_not_not v hvR hnn) (oneEach (2 : Fin 5) m) (oneEach (0 : Fin 5) m)
          (oneEach_len _ _) (oneEach_len _ _) (fun i hi => hleB (2 : Fin 5) m (0 : Fin 5) m (Or.inl (Or.inl rfl)) (Or.inl rfl) i (hsub_iact v hvR hi))
          v (reachDown_top_mem C v C.gates.length)
        rw [hv_2m, hfalse_in (0 : Fin 5) m v hv_eff hv_lt h0m_out] at hle; exact absurd hle (by decide)

      by_cases hv_eq : v = 10 + jnot
      ·

        have hw_ne_v : ∀ w, w ∈ effInputs (C.gates.getD jout ⟨GateOp.or, []⟩) →
            ((C.wires (oneEach (0 : Fin 5) (0 : Fin 5))).getD w false = true ∨
             (C.wires (oneEach (1 : Fin 5) (0 : Fin 5))).getD w false = true ∨
             (C.wires (oneEach (4 : Fin 5) (0 : Fin 5))).getD w false = true) → w ≠ v := by
          intro w _ hor h; subst h; rw [hv_eq] at hor
          rcases hor with h | h | h
          · rw [hn_00] at h; exact Bool.noConfusion h
          · rw [hn_10] at h; exact Bool.noConfusion h
          · rw [hn_40] at h; exact Bool.noConfusion h
        have huniq : ∀ p q, p ∈ effInputs (C.gates.getD jout ⟨GateOp.or, []⟩) → q ∈ effInputs (C.gates.getD jout ⟨GateOp.or, []⟩) →
            p ≠ v → q ≠ v → p = q := by
          intro p q hp hq hpn hqn
          cases heff : effInputs (C.gates.getD jout ⟨GateOp.or, []⟩) with
          | nil => rw [heff] at hp; simp at hp
          | cons a1 tl =>
            cases tl with
            | nil => rw [heff] at hp hq; simp at hp hq; rw [hp, hq]
            | cons a2 tl2 =>
              have htl2 : tl2 = [] := by rw [heff] at hel_out; simp only [List.length_cons] at hel_out; cases tl2 with | nil => rfl | cons _ _ => simp at hel_out
              subst htl2; rw [heff] at hv_eff hp hq
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_eff hp hq
              rcases hv_eff with rfl | rfl <;> rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
                first | rfl | exact absurd rfl hpn | exact absurd rfl hqn
        have h10_eq : w1 = w0 := huniq w1 w0 hw1_eff hw0_eff (hw_ne_v w1 hw1_eff (Or.inr (Or.inl hw1_10))) (hw_ne_v w0 hw0_eff (Or.inl hw0_00))
        have h40_eq : w4 = w0 := huniq w4 w0 hw4_eff hw0_eff (hw_ne_v w4 hw4_eff (Or.inr (Or.inr hw4_40))) (hw_ne_v w0 hw0_eff (Or.inl hw0_00))
        rw [h10_eq] at hw1_10; rw [h40_eq] at hw4_40
        by_cases hnot0 : 10 + jnot ∈ reach C w0
        · have hw0R : w0 ∈ reach C C.output := reach_closed C C.output jout w0 hjout (htop ▸ reachDown_top_mem C C.output C.gates.length)
            (by simp only [gateDeps, List.mem_filter, decide_eq_true_eq]; exact ⟨hw0_eff, hw0_lt⟩)
          have hne0 : w0 ≠ 10 + jnot := hv_eq ▸ hw_ne_v w0 hw0_eff (Or.inl hw0_00)
          have hcov := hj1B_cover w0 hw0R hw0_lt hnot0 hne0 (hfalse_in (0 : Fin 5) m w0 hw0_eff hw0_lt h0m_out)
            (hfalse_in (1 : Fin 5) m w0 hw0_eff hw0_lt h1m_out) (hfalse_in (2 : Fin 5) (0 : Fin 5) w0 hw0_eff hw0_lt h20_out)
          have := (hcov.2.1 hw0_00).1; rw [this] at hw1_10; exact Bool.noConfusion hw1_10
        · exact hkill_mon3 w0 hw0_eff hw0_lt hnot0 hw0_00 hw1_10 hw4_40
      ·
        have hv_cov := hj1B_cover v hvR hv_lt hv_nonmon hv_eq (hfalse_in (0 : Fin 5) m v hv_eff hv_lt h0m_out)
          (hfalse_in (1 : Fin 5) m v hv_eff hv_lt h1m_out) (hfalse_in (2 : Fin 5) (0 : Fin 5) v hv_eff hv_lt h20_out)
        have hGa2 : (gAct C a).card = 2 := hv_cov.1
        have hv10 : 10 ≤ v := by have := reach_le_top C v (10 + jnot) hv_nonmon; omega
        have hv_not_Ga : v - 10 ∉ gAct C a := fun hm => by have := reach_le_top C a (10 + (v - 10)) (Finset.mem_filter.mp hm).2; have := reach_le_top C v (10 + jnot) hv_nonmon; omega
        obtain ⟨hjnot_not_Ga, hjout_not_Ga⟩ := hforbid_not_in_ga a ha_lt
        have hv_G : v - 10 ∈ gAct C C.output := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by have : 10 + (v - 10) = v := (by omega); rwa [this]⟩
        have hsub_all : insert jout (insert jnot (insert (v - 10) (gAct C a))) ⊆ gAct C C.output := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | h1
          · exact hjout_G
          · rcases Finset.mem_insert.mp h1 with rfl | h2
            · exact hjnot_G
            · rcases Finset.mem_insert.mp h2 with rfl | h3
              · exact hv_G
              · exact hsub_gact a haR h3
        have hcard_all : (insert jout (insert jnot (insert (v - 10) (gAct C a)))).card = 5 := by
          rw [Finset.card_insert_of_notMem (by simp [hjout_ne_jnot, show jout ≠ v - 10 by omega, hjout_not_Ga]),
              Finset.card_insert_of_notMem (by simp [show jnot ≠ v - 10 by omega, hjnot_not_Ga]),
              Finset.card_insert_of_notMem hv_not_Ga, hGa2]
        have hG_eq : gAct C C.output = insert jout (insert jnot (insert (v - 10) (gAct C a))) :=
          (Finset.eq_of_subset_of_card_le hsub_all (by omega)).symm

        have hinput_cov1 : ∀ w ∈ effInputs (C.gates.getD jout ⟨GateOp.or, []⟩), w < 10 + jout →
            ((C.wires (oneEach (0 : Fin 5) (0 : Fin 5))).getD w false = true →
              (C.wires (oneEach (1 : Fin 5) (0 : Fin 5))).getD w false = false ∧ (C.wires (oneEach (4 : Fin 5) (0 : Fin 5))).getD w false = false) ∧
            ((C.wires (oneEach (1 : Fin 5) (0 : Fin 5))).getD w false = true →
              (C.wires (oneEach (4 : Fin 5) (0 : Fin 5))).getD w false = false) := by
          intro w hw_eff hw_lt
          by_cases hwv : w = v
          · rw [hwv]; exact hv_cov.2
          · by_cases hwnot : w = 10 + jnot
            · rw [hwnot]
              exact ⟨fun h => by rw [hn_00] at h; exact Bool.noConfusion h, fun h => by rw [hn_10] at h; exact Bool.noConfusion h⟩
            · have hwR : w ∈ reach C C.output := reach_closed C C.output jout w hjout (htop ▸ reachDown_top_mem C C.output C.gates.length)
                (by simp only [gateDeps, List.mem_filter, decide_eq_true_eq]; exact ⟨hw_eff, hw_lt⟩)
              have hwin : w ∈ reach C a ∪ iAct C C.output := by
                by_cases h10 : w < 10
                · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h10, hwR⟩)
                · have hwG : w - 10 ∈ gAct C C.output := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by have : 10 + (w - 10) = w := (by omega); rwa [this]⟩
                  rw [hG_eq] at hwG
                  rcases Finset.mem_insert.mp hwG with h1 | h1
                  · omega
                  · rcases Finset.mem_insert.mp h1 with h2 | h2
                    · omega
                    · rcases Finset.mem_insert.mp h2 with h3 | h3
                      · omega
                      · apply Finset.mem_union_left; have hm := (Finset.mem_filter.mp h3).2; have : 10 + (w - 10) = w := (by omega); rwa [this] at hm
              have hw_ne_a : w ≠ a := by intro h; have := hfalse_in (0 : Fin 5) m w hw_eff hw_lt h0m_out; rw [h, ha_0m] at this; exact Bool.noConfusion this
              exact hcover1 w hwR (hsmall_of_sub_a a haR ha10 hGa2 w hwin hw_ne_a)
                (hfalse_in (0 : Fin 5) m w hw_eff hw_lt h0m_out) (hfalse_in (1 : Fin 5) m w hw_eff hw_lt h1m_out)
                (hfalse_in (2 : Fin 5) (0 : Fin 5) w hw_eff hw_lt h20_out)

        have hpig : w0 = w1 ∨ w0 = w4 ∨ w1 = w4 := by
          cases heff : effInputs (C.gates.getD jout ⟨GateOp.or, []⟩) with
          | nil => rw [heff] at hw0_eff; simp at hw0_eff
          | cons p tl =>
            cases tl with
            | nil => rw [heff] at hw0_eff hw1_eff; simp at hw0_eff hw1_eff; left; rw [hw0_eff, hw1_eff]
            | cons q tl2 =>
              have htl2 : tl2 = [] := by rw [heff] at hel_out; simp only [List.length_cons] at hel_out; cases tl2 with | nil => rfl | cons _ _ => simp at hel_out
              subst htl2; rw [heff] at hw0_eff hw1_eff hw4_eff
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hw0_eff hw1_eff hw4_eff
              rcases hw0_eff with rfl | rfl <;> rcases hw1_eff with rfl | rfl <;> rcases hw4_eff with rfl | rfl <;> simp
        rcases hpig with h01 | h04 | h14
        · have := ((hinput_cov1 w0 hw0_eff hw0_lt).1 hw0_00).1; rw [← h01, this] at hw1_10; exact Bool.noConfusion hw1_10
        · have := ((hinput_cov1 w0 hw0_eff hw0_lt).1 hw0_00).2; rw [← h04, this] at hw4_40; exact Bool.noConfusion hw4_40
        · have := (hinput_cov1 w1 hw1_eff hw1_lt).2 hw1_10; rw [← h14, this] at hw4_40; exact Bool.noConfusion hw4_40

end PEqualNP.Outside.L_clb_276

open PEqualNP.Outside.L_clb_276 in
theorem PEqualNP.Outside.L_clb_276 : let A : Fin 5 → Fin 5 → Bool := fun u v => (33519649 : ℕ).testBit (5 * u.val + v.val)
(∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size = 6 ∧ PEqualNP.Represents.Represents A C) ∧
  ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.Represents.Represents A C → 6 ≤ C.size := by
  refine ⟨⟨wit276, wit276_fan, rfl, wit276_rep⟩, fun C hF hR => lb_276 C hF hR⟩
