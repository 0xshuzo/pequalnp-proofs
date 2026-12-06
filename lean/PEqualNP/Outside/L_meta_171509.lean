import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171509

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def target : Fin 5 → Fin 5 → Bool :=
  fun u v => (10683392 : ℕ).testBit (5 * u.val + v.val)

def gateStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl gateStep x := rfl

lemma foldl_gateStep_length (gs : List Gate) (x : List Bool) :
    (gs.foldl gateStep x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, gateStep, List.length_append, List.length_cons, List.length_nil]
    omega

lemma foldl_gateStep_getD_prefix (gs : List Gate) (x : List Bool) (w : ℕ) (hw : w < x.length) :
    (gs.foldl gateStep x).getD w false = x.getD w false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    have hx : w < (gateStep x g).length := by
      simp only [gateStep, List.length_append, List.length_singleton]
      omega
    rw [List.foldl_cons, ih (gateStep x g) hx]
    simp only [gateStep, List.getD_eq_getElem?_getD, List.getElem?_append_left hw]

lemma foldl_gateStep_getD_ge (gs : List Gate) (x : List Bool) (w : ℕ)
    (hw : x.length + gs.length ≤ w) :
    (gs.foldl gateStep x).getD w false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
  · rfl
  · rw [foldl_gateStep_length]; exact hw

lemma foldl_gateStep_getD_gate (gs : List Gate) (x : List Bool) (hx : x.length = 10)
    (w : ℕ) (hw1 : 10 ≤ w) (hw2 : w - 10 < gs.length) :
    (gs.foldl gateStep x).getD w false =
      gs[w - 10].op.eval (gs[w - 10].inputs.map fun i =>
        if i < w then (gs.foldl gateStep x).getD i false else false) := by
  have hsplit : gs = gs.take (w - 10) ++ gs[w - 10] :: gs.drop (w - 10 + 1) := by
    have h1 := (List.take_append_drop (w - 10) gs).symm
    have h2 : gs.drop (w - 10) = gs[w - 10] :: gs.drop (w - 10 + 1) :=
      List.drop_eq_getElem_cons hw2
    rw [h2] at h1
    exact h1
  set ws := (gs.take (w - 10)).foldl gateStep x with hws
  have hws_len : ws.length = w := by
    rw [hws, foldl_gateStep_length, hx, List.length_take_of_le (by omega)]
    omega
  have hpref : ∀ i, i < w → (gs.foldl gateStep x).getD i false = ws.getD i false := by
    intro i hi
    conv_lhs => rw [hsplit, List.foldl_append]
    rw [foldl_gateStep_getD_prefix _ ws i (by omega)]
  have hval : (gs.foldl gateStep x).getD w false =
      gs[w - 10].op.eval (gs[w - 10].inputs.map fun i => ws.getD i false) := by
    conv_lhs => rw [hsplit, List.foldl_append, List.foldl_cons]
    have hlen2 : w < (gateStep ws gs[w - 10]).length := by
      simp only [gateStep, List.length_append, List.length_singleton, hws_len]
      omega
    rw [foldl_gateStep_getD_prefix _ (gateStep ws gs[w - 10]) w hlen2]
    simp only [gateStep, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (le_of_eq hws_len), hws_len, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]
  rw [hval]
  congr 1
  apply List.map_congr_left
  intro i _
  by_cases hi : i < w
  · simp only [hi, ↓reduceIte]
    exact (hpref i hi).symm
  · simp only [hi, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

def children (gs : List Gate) (w : ℕ) : Finset ℕ :=
  if h : 10 ≤ w ∧ w - 10 < gs.length then
    (gs[w - 10].inputs.filter (· < w)).toFinset
  else ∅

lemma mem_children_lt {gs : List Gate} {w i : ℕ} (hi : i ∈ children gs w) : i < w := by
  unfold children at hi
  split_ifs at hi with h
  · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hi
    exact hi.2
  · simp at hi

def reachWires (gs : List Gate) (w : ℕ) : Finset ℕ :=
  if w < 10 then {w}
  else if w - 10 < gs.length then
    insert w ((children gs w).biUnion fun i =>
      if i < w then reachWires gs i else ∅)
  else ∅
termination_by w

def reachInputs (gs : List Gate) (w : ℕ) : Finset ℕ :=
  (reachWires gs w).filter (· < 10)

def reachGates (gs : List Gate) (w : ℕ) : Finset ℕ :=
  (reachWires gs w).filter (10 ≤ ·)

lemma reachWires_lt_ten (gs : List Gate) {w : ℕ} (hw : w < 10) :
    reachWires gs w = {w} := by
  rw [reachWires]
  simp [hw]

lemma reachWires_gate (gs : List Gate) {w : ℕ} (hw1 : 10 ≤ w) (hw2 : w - 10 < gs.length) :
    reachWires gs w = insert w ((children gs w).biUnion fun i => reachWires gs i) := by
  rw [reachWires]
  simp only [show ¬ w < 10 by omega, ↓reduceIte, hw2]
  congr 1
  apply Finset.biUnion_congr rfl
  intro i hi
  simp [mem_children_lt hi]

lemma reachWires_ge (gs : List Gate) {w : ℕ} (hw : 10 + gs.length ≤ w) :
    reachWires gs w = ∅ := by
  rw [reachWires]
  simp [show ¬ w < 10 by omega, show ¬ w - 10 < gs.length by omega]

lemma mem_reachWires_le (gs : List Gate) : ∀ w v, v ∈ reachWires gs w → v ≤ w := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro v hv
    by_cases hw1 : w < 10
    · rw [reachWires_lt_ten gs hw1] at hv
      simp only [Finset.mem_singleton] at hv
      omega
    · by_cases hw2 : w - 10 < gs.length
      · rw [reachWires_gate gs (by omega) hw2, Finset.mem_insert, Finset.mem_biUnion] at hv
        rcases hv with rfl | ⟨i, hi, hvi⟩
        · exact le_rfl
        · have hilt : i < w := mem_children_lt hi
          exact le_trans (ih i hilt v hvi) (le_of_lt hilt)
      · rw [reachWires_ge gs (by omega)] at hv
        simp at hv

lemma mem_reachWires_lt_len (gs : List Gate) : ∀ w v, v ∈ reachWires gs w → v < 10 + gs.length := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro v hv
    by_cases hw1 : w < 10
    · rw [reachWires_lt_ten gs hw1] at hv
      simp only [Finset.mem_singleton] at hv
      omega
    · by_cases hw2 : w - 10 < gs.length
      · rw [reachWires_gate gs (by omega) hw2, Finset.mem_insert, Finset.mem_biUnion] at hv
        rcases hv with rfl | ⟨i, hi, hvi⟩
        · omega
        · exact ih i (mem_children_lt hi) v hvi
      · rw [reachWires_ge gs (by omega)] at hv
        simp at hv

lemma reachWires_subset_of_child (gs : List Gate) {w i : ℕ} (hw1 : 10 ≤ w) (hw2 : w - 10 < gs.length)
    (hi : i ∈ children gs w) : reachWires gs i ⊆ reachWires gs w := by
  intro v hv
  rw [reachWires_gate gs hw1 hw2, Finset.mem_insert, Finset.mem_biUnion]
  exact Or.inr ⟨i, hi, hv⟩

lemma reachInputs_subset_of_child (gs : List Gate) {w i : ℕ} (hw1 : 10 ≤ w)
    (hw2 : w - 10 < gs.length) (hi : i ∈ children gs w) :
    reachInputs gs i ⊆ reachInputs gs w :=
  Finset.filter_subset_filter _ (reachWires_subset_of_child gs hw1 hw2 hi)

lemma reachGates_subset_of_child (gs : List Gate) {w i : ℕ} (hw1 : 10 ≤ w)
    (hw2 : w - 10 < gs.length) (hi : i ∈ children gs w) :
    reachGates gs i ⊆ reachGates gs w :=
  Finset.filter_subset_filter _ (reachWires_subset_of_child gs hw1 hw2 hi)

lemma reachWires_erase_subset (gs : List Gate) :
    ∀ w, (reachWires gs w).erase w ⊆ (reachGates gs w).biUnion (children gs) := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro v hv
    rw [Finset.mem_erase] at hv
    rcases hv with ⟨hne, hv⟩
    by_cases hw1 : w < 10
    · rw [reachWires_lt_ten gs hw1] at hv
      simp only [Finset.mem_singleton] at hv
      exact absurd hv hne
    · by_cases hw2 : w - 10 < gs.length
      · rw [reachWires_gate gs (by omega) hw2, Finset.mem_insert, Finset.mem_biUnion] at hv
        rcases hv with rfl | ⟨i, hi, hvi⟩
        · exact absurd rfl hne
        · rw [Finset.mem_biUnion]
          by_cases hvi_eq : v = i
          · subst hvi_eq
            refine ⟨w, ?_, hi⟩
            rw [reachGates, Finset.mem_filter]
            refine ⟨?_, by omega⟩
            rw [reachWires_gate gs (by omega) hw2]
            exact Finset.mem_insert_self w _
          · have hmem : v ∈ (reachWires gs i).erase i := Finset.mem_erase.mpr ⟨hvi_eq, hvi⟩
            have hbi := ih i (mem_children_lt hi) hmem
            rw [Finset.mem_biUnion] at hbi
            rcases hbi with ⟨g, hg, hvg⟩
            exact ⟨g, reachGates_subset_of_child gs (by omega) hw2 hi hg, hvg⟩
      · rw [reachWires_ge gs (by omega)] at hv
        simp at hv

lemma reachGates_card_le (gs : List Gate) (w : ℕ) : (reachGates gs w).card ≤ gs.length := by
  have hsub : reachGates gs w ⊆ Finset.Ico 10 (10 + gs.length) := by
    intro g hg
    rw [reachGates, Finset.mem_filter] at hg
    rw [Finset.mem_Ico]
    exact ⟨hg.2, mem_reachWires_lt_len gs w g hg.1⟩
  have hc := Finset.card_le_card hsub
  simp only [Nat.card_Ico, Nat.add_sub_cancel_left] at hc
  exact hc

lemma eval_mono (gs : List Gate) (hm : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (x y : List Bool) (hx : x.length = 10) (hy : y.length = 10) :
    ∀ w, (∀ i ∈ reachInputs gs w, x.getD i false = true → y.getD i false = true) →
      (gs.foldl gateStep x).getD w false = true →
      (gs.foldl gateStep y).getD w false = true := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hxy htrue
    by_cases hw1 : w < 10
    · rw [foldl_gateStep_getD_prefix gs x w (by omega)] at htrue
      rw [foldl_gateStep_getD_prefix gs y w (by omega)]
      apply hxy w
      rw [reachInputs, Finset.mem_filter, reachWires_lt_ten gs hw1]
      exact ⟨Finset.mem_singleton_self w, hw1⟩
      exact htrue
    · by_cases hw2 : w - 10 < gs.length
      · rw [foldl_gateStep_getD_gate gs x hx w (by omega) hw2] at htrue
        rw [foldl_gateStep_getD_gate gs y hy w (by omega) hw2]
        have hgm := hm gs[w - 10] (List.getElem_mem hw2)
        have hstep_i : ∀ i ∈ gs[w - 10].inputs,
            (if i < w then (gs.foldl gateStep x).getD i false else false) = true →
            (if i < w then (gs.foldl gateStep y).getD i false else false) = true := by
          intro i hi hxi
          by_cases hilt : i < w
          · simp only [hilt, ↓reduceIte] at hxi ⊢
            have hich : i ∈ children gs w := by
              simp [children, show 10 ≤ w by omega, hw2, hi, hilt]
            exact ih i hilt (fun k hk => hxy k (reachInputs_subset_of_child gs (by omega) hw2 hich hk)) hxi
          · simp only [hilt, ↓reduceIte] at hxi
            simp at hxi
        have hop_or : gs[w - 10].op = GateOp.and ∨ gs[w - 10].op = GateOp.or := by
          simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hgm.1
        rcases hop_or with hop | hop
        · rw [hop] at htrue ⊢
          simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq, forall_exists_index,
            and_imp, forall_apply_eq_imp_iff₂] at htrue ⊢
          intro i hi
          exact hstep_i i hi (htrue i hi)
        · rw [hop] at htrue ⊢
          simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq] at htrue ⊢
          rcases htrue with ⟨_, ⟨i, hi, rfl⟩, hxi⟩
          exact ⟨_, ⟨i, hi, rfl⟩, hstep_i i hi hxi⟩
      · rw [foldl_gateStep_getD_ge gs x w (by omega)] at htrue
        simp at htrue

lemma oneEach_length (u v : Fin 5) : (oneEach u v).length = 10 := by
  simp [oneEach]

lemma oneEach_getD_true_iff (u v : Fin 5) (i : ℕ) :
    (oneEach u v).getD i false = true ↔ i = u.val ∨ i = 5 + v.val := by
  by_cases hi : i < 10
  · fin_cases u <;> fin_cases v <;> interval_cases i <;> decide
  · have hnone : (oneEach u v).getD i false = false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
      · rfl
      · rw [oneEach_length]; omega
    rw [hnone]
    constructor
    · intro h; simp at h
    · intro h; omega

lemma mem_reachInputs_of_pair (C : Circuit) (hm : Monotone2 C) (hrep : Represents target C)
    (u1 v1 u2 v2 : Fin 5) (k : ℕ)
    (ht1 : target u1 v1 = true) (ht2 : target u2 v2 = false)
    (hdiff : ∀ i, i ≠ k → (oneEach u1 v1).getD i false = true → (oneEach u2 v2).getD i false = true) :
    k ∈ reachInputs C.gates C.output := by
  by_contra hk
  have h1 : (C.gates.foldl gateStep (oneEach u1 v1)).getD C.output false = true := by
    have := hrep u1 v1
    rw [Circuit.eval, wires_eq_foldl] at this
    rw [this, ht1]
  have h2 : (C.gates.foldl gateStep (oneEach u2 v2)).getD C.output false = true :=
    eval_mono C.gates hm (oneEach u1 v1) (oneEach u2 v2) (oneEach_length u1 v1)
      (oneEach_length u2 v2) C.output (fun i hi => hdiff i (fun heq => hk (heq ▸ hi))) h1
  have h3 := hrep u2 v2
  rw [Circuit.eval, wires_eq_foldl] at h3
  rw [h2, ht2] at h3
  simp at h3

lemma essential_subset (C : Circuit) (hm : Monotone2 C) (hrep : Represents target C) :
    ({2, 3, 4, 5, 6, 7, 8} : Finset ℕ) ⊆ reachInputs C.gates C.output := by
  have h2 : 2 ∈ reachInputs C.gates C.output :=
    mem_reachInputs_of_pair C hm hrep 2 0 0 0 2 (by decide) (by decide) (by
      intro i hne hi
      rw [oneEach_getD_true_iff] at hi ⊢
      omega)
  have h3 : 3 ∈ reachInputs C.gates C.output :=
    mem_reachInputs_of_pair C hm hrep 3 1 0 1 3 (by decide) (by decide) (by
      intro i hne hi
      rw [oneEach_getD_true_iff] at hi ⊢
      omega)
  have h4 : 4 ∈ reachInputs C.gates C.output :=
    mem_reachInputs_of_pair C hm hrep 4 1 0 1 4 (by decide) (by decide) (by
      intro i hne hi
      rw [oneEach_getD_true_iff] at hi ⊢
      omega)
  have h5 : 5 ∈ reachInputs C.gates C.output :=
    mem_reachInputs_of_pair C hm hrep 2 0 2 1 5 (by decide) (by decide) (by
      intro i hne hi
      rw [oneEach_getD_true_iff] at hi ⊢
      omega)
  have h6 : 6 ∈ reachInputs C.gates C.output :=
    mem_reachInputs_of_pair C hm hrep 3 1 3 0 6 (by decide) (by decide) (by
      intro i hne hi
      rw [oneEach_getD_true_iff] at hi ⊢
      omega)
  have h7 : 7 ∈ reachInputs C.gates C.output :=
    mem_reachInputs_of_pair C hm hrep 3 2 3 0 7 (by decide) (by decide) (by
      intro i hne hi
      rw [oneEach_getD_true_iff] at hi ⊢
      omega)
  have h8 : 8 ∈ reachInputs C.gates C.output :=
    mem_reachInputs_of_pair C hm hrep 4 3 4 0 8 (by decide) (by decide) (by
      intro i hne hi
      rw [oneEach_getD_true_iff] at hi ⊢
      omega)
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

lemma children_card_le_two (gs : List Gate)
    (hm : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (w : ℕ) : (children gs w).card ≤ 2 := by
  unfold children
  split_ifs with h
  · calc ((gs[w - 10].inputs.filter (· < w)).toFinset).card
        ≤ (gs[w - 10].inputs.filter (· < w)).length := List.toFinset_card_le _
      _ ≤ gs[w - 10].inputs.length := List.length_filter_le _ _
      _ ≤ 2 := (hm gs[w - 10] (List.getElem_mem h.2)).2
  · simp

lemma pairwiseDisjoint_of_card_biUnion_eq_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → Finset β)
    (heq : (s.biUnion f).card = ∑ a ∈ s, (f a).card) :
    ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (f a) (f b) := by
  intro a ha b hb hne
  rw [Finset.disjoint_left]
  intro x hxa hxb
  have hsub : f b ⊆ (s.erase a).biUnion f := by
    intro y hy
    exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_erase.mpr ⟨hne.symm, hb⟩, hy⟩
  have hmem : x ∈ (s.erase a).biUnion f := hsub hxb
  have huni : s.biUnion f = f a ∪ (s.erase a).biUnion f := by
    rw [← Finset.biUnion_insert, Finset.insert_erase ha]
  have hlt : (f a ∪ (s.erase a).biUnion f).card < (f a).card + ((s.erase a).biUnion f).card := by
    have h1 := Finset.card_union_add_card_inter (f a) ((s.erase a).biUnion f)
    have hpos : 0 < (f a ∩ (s.erase a).biUnion f).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxa, hmem⟩⟩
    omega
  have hle : ((s.erase a).biUnion f).card ≤ ∑ c ∈ s.erase a, (f c).card :=
    Finset.card_biUnion_le
  have hsum : (f a).card + ∑ c ∈ s.erase a, (f c).card = ∑ c ∈ s, (f c).card :=
    Finset.add_sum_erase s (fun c => (f c).card) ha
  rw [huni] at heq
  omega

lemma gate_inputs_pair_of_children_card_two (gs : List Gate)
    (hm : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (w : ℕ) (hc : (children gs w).card = 2) :
    ∃ (_ : 10 ≤ w) (hw2 : w - 10 < gs.length) (a b : ℕ),
      gs[w - 10].inputs = [a, b] ∧ a < w ∧ b < w ∧ a ≠ b ∧ children gs w = {a, b} := by
  have hcond : 10 ≤ w ∧ w - 10 < gs.length := by
    by_contra h
    unfold children at hc
    simp only [h, ↓reduceDIte, Finset.card_empty] at hc
    omega
  refine ⟨hcond.1, hcond.2, ?_⟩
  have hlen_le : gs[w - 10].inputs.length ≤ 2 := (hm gs[w - 10] (List.getElem_mem hcond.2)).2
  have hcard : ((gs[w - 10].inputs.filter (· < w)).toFinset).card = 2 := by
    simpa [children, hcond] using hc
  have hflen : (gs[w - 10].inputs.filter (· < w)).length = 2 := by
    have h1 := List.toFinset_card_le (gs[w - 10].inputs.filter (· < w))
    have h2 := List.length_filter_le (fun x => decide (x < w)) gs[w - 10].inputs
    omega
  have hlen : gs[w - 10].inputs.length = 2 := by
    have h2 := List.length_filter_le (fun x => decide (x < w)) gs[w - 10].inputs
    omega
  cases hlist : gs[w - 10].inputs with
  | nil => simp [hlist] at hlen
  | cons a rest =>
    cases rest with
    | nil => simp [hlist] at hlen
    | cons b rest2 =>
      cases rest2 with
      | cons c rest3 => simp [hlist] at hlen
      | nil =>
        rw [hlist] at hflen hcard
        have ha : a < w := by
          by_contra hna
          have : ([b].filter (· < w)).length = 2 := by simpa [hna] using hflen
          have hle1 : ([b].filter (· < w)).length ≤ 1 := by
            simpa using List.length_filter_le (fun x => decide (x < w)) [b]
          omega
        have hb : b < w := by
          by_contra hnb
          have : ([a, b].filter (· < w)).length = 1 := by simp [ha, hnb]
          omega
        have hch_eq : children gs w = {a, b} := by
          unfold children
          simp [hcond, hlist, ha, hb]
        have hne : a ≠ b := by
          intro hab
          subst hab
          rw [hch_eq] at hc
          simp at hc
        exact ⟨a, b, rfl, ha, hb, hne, hch_eq⟩

lemma reachWires_subset_of_mem (gs : List Gate) :
    ∀ out w, w ∈ reachWires gs out → reachWires gs w ⊆ reachWires gs out := by
  intro out
  induction out using Nat.strongRecOn with
  | ind o ih =>
    intro w hw
    by_cases ho1 : o < 10
    · rw [reachWires_lt_ten gs ho1] at hw
      simp only [Finset.mem_singleton] at hw
      subst hw
      exact Finset.Subset.rfl
    · by_cases ho2 : o - 10 < gs.length
      · rw [reachWires_gate gs (by omega) ho2, Finset.mem_insert, Finset.mem_biUnion] at hw
        rcases hw with rfl | ⟨j, hj, hwj⟩
        · exact Finset.Subset.rfl
        · exact Finset.Subset.trans (ih j (mem_children_lt hj) w hwj)
            (reachWires_subset_of_child gs (by omega) ho2 hj)
      · rw [reachWires_ge gs (by omega)] at hw
        simp at hw

lemma reachInputs_nonempty_of_all_two (gs : List Gate) (out : ℕ)
    (hcard : ∀ g ∈ reachGates gs out, (children gs g).card = 2) :
    ∀ w ∈ reachWires gs out, (reachInputs gs w).Nonempty := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hw
    by_cases hw1 : w < 10
    · refine ⟨w, ?_⟩
      rw [reachInputs, Finset.mem_filter, reachWires_lt_ten gs hw1]
      exact ⟨Finset.mem_singleton_self w, hw1⟩
    · have hw2 : w - 10 < gs.length := by
        have := mem_reachWires_lt_len gs out w hw
        omega
      have hwg : w ∈ reachGates gs out := by
        rw [reachGates, Finset.mem_filter]
        exact ⟨hw, by omega⟩
      have hc2 : (children gs w).card = 2 := hcard w hwg
      have hne : (children gs w).Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨i, hi⟩
      have hilt : i < w := mem_children_lt hi
      have hi_mem : i ∈ reachWires gs out := by
        exact reachWires_subset_of_mem gs out w hw (reachWires_subset_of_child gs (by omega) hw2 hi (by
          by_cases hi1 : i < 10
          · rw [reachWires_lt_ten gs hi1]; exact Finset.mem_singleton_self i
          · rw [reachWires_gate gs (by omega) (by omega)]; exact Finset.mem_insert_self i _))
      rcases ih i hilt hi_mem with ⟨k, hk⟩
      exact ⟨k, reachInputs_subset_of_child gs (by omega) hw2 hi hk⟩

lemma eval_allFalse (gs : List Gate) (out : ℕ)
    (hm : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hcard : ∀ g ∈ reachGates gs out, (children gs g).card = 2) :
    ∀ w ∈ reachWires gs out,
      (gs.foldl gateStep (List.replicate 10 false)).getD w false = false := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hw
    by_cases hw1 : w < 10
    · rw [foldl_gateStep_getD_prefix gs (List.replicate 10 false) w (by simp; omega)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      simp [hw1]
    · have hwg : w ∈ reachGates gs out := Finset.mem_filter.mpr ⟨hw, by omega⟩
      rcases gate_inputs_pair_of_children_card_two gs hm w (hcard w hwg) with
        ⟨hw1', hw2', a, b, hlist, ha, hb, _, hch⟩
      rw [foldl_gateStep_getD_gate gs (List.replicate 10 false) (by simp) w hw1' hw2', hlist]
      have ha_in : a ∈ reachWires gs out := by
        have hsub := reachWires_subset_of_mem gs out w hw
        have hach : a ∈ children gs w := by rw [hch]; simp
        apply hsub
        apply reachWires_subset_of_child gs hw1' hw2' hach
        by_cases ha1 : a < 10
        · rw [reachWires_lt_ten gs ha1]; exact Finset.mem_singleton_self a
        · rw [reachWires_gate gs (by omega) (by omega)]; exact Finset.mem_insert_self a _
      have hb_in : b ∈ reachWires gs out := by
        have hsub := reachWires_subset_of_mem gs out w hw
        have hbch : b ∈ children gs w := by rw [hch]; simp
        apply hsub
        apply reachWires_subset_of_child gs hw1' hw2' hbch
        by_cases hb1 : b < 10
        · rw [reachWires_lt_ten gs hb1]; exact Finset.mem_singleton_self b
        · rw [reachWires_gate gs (by omega) (by omega)]; exact Finset.mem_insert_self b _
      have hfa := ih a ha ha_in
      have hfb := ih b hb hb_in
      simp only [List.map_cons, List.map_nil, ha, hb, ↓reduceIte, hfa, hfb]
      have hop_or : gs[w - 10].op = GateOp.and ∨ gs[w - 10].op = GateOp.or := by
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
          (hm gs[w - 10] (List.getElem_mem hw2')).1
      rcases hop_or with hop | hop <;> simp [hop, GateOp.eval]

lemma exists_true_input_of_eval_true (gs : List Gate) (out : ℕ)
    (hm : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hcard : ∀ g ∈ reachGates gs out, (children gs g).card = 2)
    (x : List Bool) (hx : x.length = 10)
    (w : ℕ) (hw : w ∈ reachWires gs out)
    (htrue : (gs.foldl gateStep x).getD w false = true) :
    ∃ i ∈ reachInputs gs w, x.getD i false = true := by
  by_contra hnone
  have hfalse : (gs.foldl gateStep (List.replicate 10 false)).getD w false = true := by
    apply eval_mono gs hm x (List.replicate 10 false) hx (by simp) w
    · intro i hi hxi
      exact absurd ⟨i, hi, hxi⟩ hnone
    · exact htrue
  have hall := eval_allFalse gs out hm hcard w hw
  rw [hall] at hfalse
  simp at hfalse

lemma sibling_disjoint (gs : List Gate) (w a b : ℕ)
    (hw1 : 10 ≤ w) (hw2 : w - 10 < gs.length)
    (hwg : w ∈ reachGates gs w)
    (ha_ch : a ∈ children gs w) (hb_ch : b ∈ children gs w)
    (ha_lt : a < w) (hb_lt : b < w) (hab_ne : a ≠ b)
    (hdisj_ch : ∀ g1 ∈ reachGates gs w, ∀ g2 ∈ reachGates gs w,
      g1 ≠ g2 → Disjoint (children gs g1) (children gs g2)) :
    Disjoint (reachWires gs a) (reachWires gs b) := by
  rw [Finset.disjoint_iff_inter_eq_empty]
  by_contra hne
  have hnon : (reachWires gs a ∩ reachWires gs b).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr hne
  set v := (reachWires gs a ∩ reachWires gs b).max' hnon with hv_def
  have hv_mem : v ∈ reachWires gs a ∩ reachWires gs b := Finset.max'_mem _ hnon
  have hva : v ∈ reachWires gs a := (Finset.mem_inter.mp hv_mem).1
  have hvb : v ∈ reachWires gs b := (Finset.mem_inter.mp hv_mem).2
  have hpar_a : ∃ g1 ∈ reachGates gs w, v ∈ children gs g1 ∧
      (g1 = w ∧ v = a ∨ g1 ∈ reachGates gs a) := by
    by_cases hva_eq : v = a
    · exact ⟨w, hwg, hva_eq ▸ ha_ch, Or.inl ⟨rfl, hva_eq⟩⟩
    · have hmem := reachWires_erase_subset gs a (Finset.mem_erase.mpr ⟨hva_eq, hva⟩)
      rw [Finset.mem_biUnion] at hmem
      rcases hmem with ⟨g1, hg1, hv1⟩
      exact ⟨g1, reachGates_subset_of_child gs hw1 hw2 ha_ch hg1, hv1, Or.inr hg1⟩
  have hpar_b : ∃ g2 ∈ reachGates gs w, v ∈ children gs g2 ∧
      (g2 = w ∧ v = b ∨ g2 ∈ reachGates gs b) := by
    by_cases hvb_eq : v = b
    · exact ⟨w, hwg, hvb_eq ▸ hb_ch, Or.inl ⟨rfl, hvb_eq⟩⟩
    · have hmem := reachWires_erase_subset gs b (Finset.mem_erase.mpr ⟨hvb_eq, hvb⟩)
      rw [Finset.mem_biUnion] at hmem
      rcases hmem with ⟨g2, hg2, hv2⟩
      exact ⟨g2, reachGates_subset_of_child gs hw1 hw2 hb_ch hg2, hv2, Or.inr hg2⟩
  rcases hpar_a with ⟨g1, hg1_out, hvg1, hg1_case⟩
  rcases hpar_b with ⟨g2, hg2_out, hvg2, hg2_case⟩
  have hg_eq : g1 = g2 := by
    by_contra hne_g
    exact Finset.disjoint_left.mp (hdisj_ch g1 hg1_out g2 hg2_out hne_g) hvg1 hvg2
  subst hg_eq
  rcases hg1_case with ⟨hgo1, hva_eq⟩ | hg1_a
  · rcases hg2_case with ⟨_, hvb_eq⟩ | hg1_b
    · exact hab_ne (hva_eq.symm.trans hvb_eq)
    · have hle_b : g1 ≤ b := mem_reachWires_le gs b g1 (Finset.mem_filter.mp hg1_b).1
      omega
  · rcases hg2_case with ⟨hgo2, _⟩ | hg1_b
    · have hle_a : g1 ≤ a := mem_reachWires_le gs a g1 (Finset.mem_filter.mp hg1_a).1
      omega
    · have hlt_g : v < g1 := mem_children_lt hvg1
      have hg_inter : g1 ∈ reachWires gs a ∩ reachWires gs b :=
        Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hg1_a).1, (Finset.mem_filter.mp hg1_b).1⟩
      have hg_le : g1 ≤ v := Finset.le_max' _ g1 hg_inter
      omega

def val (gs : List Gate) (w : ℕ) (u v : Fin 5) : Bool :=
  (gs.foldl gateStep (oneEach u v)).getD w false

lemma val_transfer (gs : List Gate) (hm : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (w : ℕ) (u v p q : Fin 5)
    (hu : u.val ∈ reachInputs gs w → u.val = p.val)
    (hv : 5 + v.val ∈ reachInputs gs w → v.val = q.val)
    (ht : val gs w u v = true) : val gs w p q = true := by
  apply eval_mono gs hm (oneEach u v) (oneEach p q) (oneEach_length u v) (oneEach_length p q) w _ ht
  intro i hi hxi
  rw [oneEach_getD_true_iff] at hxi ⊢
  rcases hxi with rfl | rfl
  · exact Or.inl (hu hi)
  · exact Or.inr (by rw [hv hi])

lemma active_endpoint (gs : List Gate) (out w : ℕ)
    (hm : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hcard : ∀ g ∈ reachGates gs out, (children gs g).card = 2)
    (hw : w ∈ reachWires gs out) (u v : Fin 5) (ht : val gs w u v = true) :
    u.val ∈ reachInputs gs w ∨ 5 + v.val ∈ reachInputs gs w := by
  rcases exists_true_input_of_eval_true gs out hm hcard (oneEach u v) (oneEach_length u v) w hw ht with
    ⟨i, hi, hx⟩
  rw [oneEach_getD_true_iff] at hx
  rcases hx with rfl | rfl
  · exact Or.inl hi
  · exact Or.inr hi

lemma split_wire (gs : List Gate) (out w : ℕ)
    (hm : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hcard : ∀ g ∈ reachGates gs out, (children gs g).card = 2)
    (hd : ∀ g1 ∈ reachGates gs out, ∀ g2 ∈ reachGates gs out,
      g1 ≠ g2 → Disjoint (children gs g1) (children gs g2))
    (hw : w ∈ reachGates gs out) :
    ∃ a b : ℕ,
      a ∈ reachWires gs out ∧ b ∈ reachWires gs out ∧
      Disjoint (reachInputs gs a) (reachInputs gs b) ∧
      reachInputs gs a ∪ reachInputs gs b = reachInputs gs w ∧
      (reachInputs gs a).Nonempty ∧ (reachInputs gs b).Nonempty ∧
      ((∀ u v, val gs w u v = (val gs a u v && val gs b u v)) ∨
       (∀ u v, val gs w u v = (val gs a u v || val gs b u v))) := by
  rcases gate_inputs_pair_of_children_card_two gs hm w (hcard w hw) with
    ⟨hw1, hw2, a, b, hl, ha, hb, hne, hch⟩
  have hwg : w ∈ reachGates gs w := by
    rw [reachGates, Finset.mem_filter, reachWires_gate gs hw1 hw2]
    exact ⟨Finset.mem_insert_self _ _, hw1⟩
  have hsub := reachWires_subset_of_mem gs out w (Finset.mem_filter.mp hw).1
  have hsubg : reachGates gs w ⊆ reachGates gs out := Finset.filter_subset_filter _ hsub
  have hac : a ∈ children gs w := by rw [hch]; simp
  have hbc : b ∈ children gs w := by rw [hch]; simp
  have ha_in : a ∈ reachWires gs out := by
    apply hsub
    apply reachWires_subset_of_child gs hw1 hw2 hac
    by_cases h : a < 10
    · rw [reachWires_lt_ten gs h]; exact Finset.mem_singleton_self _
    · rw [reachWires_gate gs (by omega) (by omega)]; exact Finset.mem_insert_self _ _
  have hb_in : b ∈ reachWires gs out := by
    apply hsub
    apply reachWires_subset_of_child gs hw1 hw2 hbc
    by_cases h : b < 10
    · rw [reachWires_lt_ten gs h]; exact Finset.mem_singleton_self _
    · rw [reachWires_gate gs (by omega) (by omega)]; exact Finset.mem_insert_self _ _
  have hdw := sibling_disjoint gs w a b hw1 hw2 hwg hac hbc ha hb hne
    (fun g1 hg1 g2 hg2 h => hd g1 (hsubg hg1) g2 (hsubg hg2) h)
  refine ⟨a, b, ha_in, hb_in, Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdw,
    ?_, reachInputs_nonempty_of_all_two gs out hcard a ha_in,
    reachInputs_nonempty_of_all_two gs out hcard b hb_in, ?_⟩
  · ext i
    simp only [reachInputs, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hi, hlt⟩ | ⟨hi, hlt⟩)
      · exact ⟨reachWires_subset_of_child gs hw1 hw2 hac hi, hlt⟩
      · exact ⟨reachWires_subset_of_child gs hw1 hw2 hbc hi, hlt⟩
    · rintro ⟨hi, hlt⟩
      rw [reachWires_gate gs hw1 hw2, hch, Finset.mem_insert, Finset.mem_biUnion] at hi
      rcases hi with rfl | ⟨j, hj, hij⟩
      · omega
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact Or.inl ⟨hij, hlt⟩
        · exact Or.inr ⟨hij, hlt⟩
  · have hop : gs[w - 10].op = GateOp.and ∨ gs[w - 10].op = GateOp.or := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using (hm gs[w - 10] (List.getElem_mem hw2)).1
    rcases hop with hop | hop
    · left
      intro u v
      unfold val
      rw [foldl_gateStep_getD_gate gs (oneEach u v) (oneEach_length u v) w hw1 hw2, hl, hop]
      simp [ha, hb, GateOp.eval]
    · right
      intro u v
      unfold val
      rw [foldl_gateStep_getD_gate gs (oneEach u v) (oneEach_length u v) w hw1 hw2, hl, hop]
      simp [ha, hb, GateOp.eval]

lemma both_endpoints (gs : List Gate)
    (hm : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (w : ℕ) (u v : Fin 5)
    (hzrow : val gs w 0 v = false) (hzcol : val gs w u 4 = false)
    (ht : val gs w u v = true) :
    u.val ∈ reachInputs gs w ∧ 5 + v.val ∈ reachInputs gs w := by
  constructor
  · by_contra hn
    have h := val_transfer gs hm w u v 0 v (fun h => False.elim (hn h)) (fun _ => rfl) ht
    rw [hzrow] at h
    contradiction
  · by_contra hn
    have h := val_transfer gs hm w u v u 4 (fun _ => rfl) (fun h => False.elim (hn h)) ht
    rw [hzcol] at h
    contradiction

lemma or_endpoint (gs : List Gate)
    (hm : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (f : Fin 5 → Fin 5 → Bool) (a b : ℕ)
    (hd : Disjoint (reachInputs gs a) (reachInputs gs b))
    (hev : ∀ u v, f u v = (val gs a u v || val gs b u v))
    (hzr : ∀ v, f 0 v = false) (hzc : ∀ u, f u 4 = false)
    (u v : Fin 5) (ht : f u v = true) :
    u.val ∈ reachInputs gs a ↔ 5 + v.val ∈ reachInputs gs a := by
  have hr := hev 0 v
  rw [hzr, eq_comm, Bool.or_eq_false_iff] at hr
  have hc := hev u 4
  rw [hzc, eq_comm, Bool.or_eq_false_iff] at hc
  have h := hev u v
  rw [ht, eq_comm, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨hu, hv⟩ := both_endpoints gs hm a u v hr.1 hc.1 h
    exact ⟨fun _ => hv, fun _ => hu⟩
  · obtain ⟨hu, hv⟩ := both_endpoints gs hm b u v hr.2 hc.2 h
    exact ⟨fun hu' => False.elim (Finset.disjoint_left.mp hd hu' hu),
      fun hv' => False.elim (Finset.disjoint_left.mp hd hv' hv)⟩

lemma and_bad_side (gs : List Gate)
    (hm : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (f : Fin 5 → Fin 5 → Bool) (a b : ℕ)
    (hd : Disjoint (reachInputs gs a) (reachInputs gs b))
    (hev : ∀ u v, f u v = (val gs a u v && val gs b u v))
    (hed : ∀ u v : Fin 5, f u v = true →
      (u.val ∈ reachInputs gs a ∨ 5 + v.val ∈ reachInputs gs a) ∧
      (u.val ∈ reachInputs gs b ∨ 5 + v.val ∈ reachInputs gs b))
    (h31 : f 3 1 = true) (h41 : f 4 1 = true) (h32 : f 3 2 = true)
    (h42 : f 4 2 = false) (h3a : 3 ∈ reachInputs gs a) : False := by
  have h3b := Finset.disjoint_left.mp hd h3a
  have e31 := hed 3 1 h31
  have e41 := hed 4 1 h41
  have e32 := hed 3 2 h32
  change (3 ∈ reachInputs gs a ∨ 6 ∈ reachInputs gs a) ∧
    (3 ∈ reachInputs gs b ∨ 6 ∈ reachInputs gs b) at e31
  change (4 ∈ reachInputs gs a ∨ 6 ∈ reachInputs gs a) ∧
    (4 ∈ reachInputs gs b ∨ 6 ∈ reachInputs gs b) at e41
  change (3 ∈ reachInputs gs a ∨ 7 ∈ reachInputs gs a) ∧
    (3 ∈ reachInputs gs b ∨ 7 ∈ reachInputs gs b) at e32
  have h6b : 6 ∈ reachInputs gs b := e31.2.resolve_left h3b
  have h6a := Finset.disjoint_right.mp hd h6b
  have h4a : 4 ∈ reachInputs gs a := e41.1.resolve_right h6a
  have ha := hev 4 1
  rw [h41, eq_comm, Bool.and_eq_true] at ha
  have hb := hev 3 2
  rw [h32, eq_comm, Bool.and_eq_true] at hb
  have ha42 : val gs a 4 2 = true :=
    val_transfer gs hm a 4 1 4 2 (fun _ => rfl) (fun h => False.elim (h6a h)) ha.1
  have hb42 : val gs b 4 2 = true :=
    val_transfer gs hm b 3 2 4 2 (fun h => False.elim (h3b h)) (fun _ => rfl) hb.2
  have h := hev 4 2
  rw [h42, ha42, hb42] at h
  simp at h

lemma and_bad (gs : List Gate) (out a b : ℕ)
    (hm : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hcard : ∀ g ∈ reachGates gs out, (children gs g).card = 2)
    (ha : a ∈ reachWires gs out) (hb : b ∈ reachWires gs out)
    (f : Fin 5 → Fin 5 → Bool)
    (hd : Disjoint (reachInputs gs a) (reachInputs gs b))
    (hev : ∀ u v, f u v = (val gs a u v && val gs b u v))
    (h31 : f 3 1 = true) (h41 : f 4 1 = true) (h32 : f 3 2 = true)
    (h42 : f 4 2 = false) : False := by
  have hed : ∀ u v : Fin 5, f u v = true →
      (u.val ∈ reachInputs gs a ∨ 5 + v.val ∈ reachInputs gs a) ∧
      (u.val ∈ reachInputs gs b ∨ 5 + v.val ∈ reachInputs gs b) := by
    intro u v ht
    have h := hev u v
    rw [ht, eq_comm, Bool.and_eq_true] at h
    exact ⟨active_endpoint gs out a hm hcard ha u v h.1,
      active_endpoint gs out b hm hcard hb u v h.2⟩
  have he := hed 3 1 h31
  change (3 ∈ reachInputs gs a ∨ 6 ∈ reachInputs gs a) ∧
    (3 ∈ reachInputs gs b ∨ 6 ∈ reachInputs gs b) at he
  by_cases h3a : 3 ∈ reachInputs gs a
  · exact and_bad_side gs hm f a b hd hev hed h31 h41 h32 h42 h3a
  · have h6a := he.1.resolve_left h3a
    have h6b := Finset.disjoint_left.mp hd h6a
    have h3b := he.2.resolve_right h6b
    exact and_bad_side gs hm f b a hd.symm (fun u v => by rw [hev, Bool.and_comm])
      (fun u v ht => (hed u v ht).symm) h31 h41 h32 h42 h3b

def largeSide : Finset ℕ := {3, 4, 6, 7, 8}

lemma path_members (gs : List Gate)
    (hm : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (f : Fin 5 → Fin 5 → Bool) (a b : ℕ)
    (hd : Disjoint (reachInputs gs a) (reachInputs gs b))
    (hev : ∀ u v, f u v = (val gs a u v || val gs b u v))
    (hzr : ∀ v, f 0 v = false) (hzc : ∀ u, f u 4 = false)
    (h31 : f 3 1 = true) (h41 : f 4 1 = true)
    (h32 : f 3 2 = true) (h43 : f 4 3 = true) :
    ∀ i ∈ largeSide, (i ∈ reachInputs gs a ↔ 3 ∈ reachInputs gs a) := by
  have e31 : 3 ∈ reachInputs gs a ↔ 6 ∈ reachInputs gs a :=
    or_endpoint gs hm f a b hd hev hzr hzc 3 1 h31
  have e41 : 4 ∈ reachInputs gs a ↔ 6 ∈ reachInputs gs a :=
    or_endpoint gs hm f a b hd hev hzr hzc 4 1 h41
  have e32 : 3 ∈ reachInputs gs a ↔ 7 ∈ reachInputs gs a :=
    or_endpoint gs hm f a b hd hev hzr hzc 3 2 h32
  have e43 : 4 ∈ reachInputs gs a ↔ 8 ∈ reachInputs gs a :=
    or_endpoint gs hm f a b hd hev hzr hzc 4 3 h43
  intro i hi
  simp only [largeSide, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> tauto

def subTarget : Fin 5 → Fin 5 → Bool :=
  fun u v => (10682368 : ℕ).testBit (5 * u.val + v.val)

lemma large_or_bad (gs : List Gate)
    (hm : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (a b : ℕ)
    (hd : Disjoint (reachInputs gs a) (reachInputs gs b))
    (hu : reachInputs gs a ∪ reachInputs gs b = largeSide)
    (ha : (reachInputs gs a).Nonempty) (hb : (reachInputs gs b).Nonempty)
    (hev : ∀ u v, subTarget u v = (val gs a u v || val gs b u v)) : False := by
  have hp := path_members gs hm subTarget a b hd hev
    (by intro v; fin_cases v <;> decide) (by intro u; fin_cases u <;> decide)
    (by decide) (by decide) (by decide) (by decide)
  by_cases h : 3 ∈ reachInputs gs a
  · obtain ⟨i, hi⟩ := hb
    have hi' : i ∈ largeSide := by rw [← hu]; exact Finset.mem_union_right _ hi
    exact Finset.disjoint_left.mp hd ((hp i hi').mpr h) hi
  · obtain ⟨i, hi⟩ := ha
    have hi' : i ∈ largeSide := by rw [← hu]; exact Finset.mem_union_left _ hi
    exact h ((hp i hi').mp hi)

lemma top_partition_side (gs : List Gate)
    (hm : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (a b : ℕ)
    (hd : Disjoint (reachInputs gs a) (reachInputs gs b))
    (hu : reachInputs gs a ∪ reachInputs gs b = {2, 3, 4, 5, 6, 7, 8})
    (hb : (reachInputs gs b).Nonempty)
    (hev : ∀ u v, target u v = (val gs a u v || val gs b u v))
    (h3 : 3 ∈ reachInputs gs a) :
    reachInputs gs a = largeSide ∧ reachInputs gs b = {2, 5} := by
  have hp := path_members gs hm target a b hd hev
    (by intro v; fin_cases v <;> decide) (by intro u; fin_cases u <;> decide)
    (by decide) (by decide) (by decide) (by decide)
  have e25 : 2 ∈ reachInputs gs a ↔ 5 ∈ reachInputs gs a :=
    or_endpoint gs hm target a b hd hev
      (by intro v; fin_cases v <;> decide) (by intro u; fin_cases u <;> decide)
      2 0 (by decide)
  have hlarge : largeSide ⊆ reachInputs gs a := fun i hi => (hp i hi).mpr h3
  have h2 : 2 ∉ reachInputs gs a := by
    intro h2
    obtain ⟨i, hi⟩ := hb
    have hiu : i ∈ ({2, 3, 4, 5, 6, 7, 8} : Finset ℕ) := by
      rw [← hu]; exact Finset.mem_union_right _ hi
    have hia : i ∈ reachInputs gs a := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hiu
      rcases hiu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h2
      · exact h3
      · exact hlarge (by decide)
      · exact e25.mp h2
      · exact hlarge (by decide)
      · exact hlarge (by decide)
      · exact hlarge (by decide)
    exact Finset.disjoint_left.mp hd hia hi
  have h5 : 5 ∉ reachInputs gs a := fun h => h2 (e25.mpr h)
  have haeq : reachInputs gs a = largeSide := by
    apply Finset.Subset.antisymm _ hlarge
    intro i hi
    have hiu : i ∈ ({2, 3, 4, 5, 6, 7, 8} : Finset ℕ) := by
      rw [← hu]; exact Finset.mem_union_left _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiu
    rcases hiu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim (h2 hi)
    · decide
    · decide
    · exact False.elim (h5 hi)
    · decide
    · decide
    · decide
  refine ⟨haeq, ?_⟩
  ext i
  constructor
  · intro hi
    have hn : i ∉ largeSide := by
      intro h
      exact Finset.disjoint_left.mp hd (hlarge h) hi
    have hiu : i ∈ ({2, 3, 4, 5, 6, 7, 8} : Finset ℕ) := by
      rw [← hu]; exact Finset.mem_union_right _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiu
    rcases hiu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · exact False.elim (hn (by decide))
    · exact False.elim (hn (by decide))
    · decide
    · exact False.elim (hn (by decide))
    · exact False.elim (hn (by decide))
    · exact False.elim (hn (by decide))
  · intro hi
    have hiu : i ∈ reachInputs gs a ∪ reachInputs gs b := by
      rw [hu]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> decide
    have hin : i ∉ reachInputs gs a := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> assumption
    exact (Finset.mem_union.mp hiu).resolve_left hin

lemma large_val (gs : List Gate) (out a b : ℕ)
    (hm : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hcard : ∀ g ∈ reachGates gs out, (children gs g).card = 2)
    (ha : a ∈ reachWires gs out)
    (hA : reachInputs gs a = largeSide) (hB : reachInputs gs b = {2, 5})
    (hev : ∀ u v, target u v = (val gs a u v || val gs b u v)) :
    ∀ u v, val gs a u v = subTarget u v := by
  have hb0 : ∀ v, val gs b 0 v = false := by
    intro v
    have h := hev 0 v
    have ht : target 0 v = false := by fin_cases v <;> decide
    rw [ht, eq_comm, Bool.or_eq_false_iff] at h
    exact h.2
  have hb4 : ∀ u, val gs b u 4 = false := by
    intro u
    have h := hev u 4
    have ht : target u 4 = false := by fin_cases u <;> decide
    rw [ht, eq_comm, Bool.or_eq_false_iff] at h
    exact h.2
  have hbtrue : ∀ u v, val gs b u v = true → u = 2 ∧ v = 0 := by
    intro u v ht
    have h := both_endpoints gs hm b u v (hb0 v) (hb4 u) ht
    rw [hB] at h
    fin_cases u <;> fin_cases v <;> simp_all
  have ha20 : val gs a 2 0 = false := by
    by_contra hn
    have ht : val gs a 2 0 = true := by cases h : val gs a 2 0 <;> simp_all
    have h := active_endpoint gs out a hm hcard ha 2 0 ht
    rw [hA] at h
    exact (by decide : ¬ (2 ∈ largeSide ∨ 5 ∈ largeSide)) h
  intro u v
  by_cases h : u = 2 ∧ v = 0
  · rcases h with ⟨rfl, rfl⟩
    rw [ha20]
    decide
  · have hb : val gs b u v = false := by
      by_contra hn
      have ht : val gs b u v = true := by cases hh : val gs b u v <;> simp_all
      exact h (hbtrue u v ht)
    have he := hev u v
    rw [hb, Bool.or_false] at he
    rw [← he]
    fin_cases u <;> fin_cases v <;> first | decide | simp_all
lemma main_refute : ¬ RepSizeAtMost target 6 := by
  rintro ⟨C, hm, hsz, hrep⟩
  have hess : ({2, 3, 4, 5, 6, 7, 8} : Finset ℕ) ⊆ reachInputs C.gates C.output :=
    essential_subset C hm hrep
  have hI_ge : 7 ≤ (reachInputs C.gates C.output).card := by
    have := Finset.card_le_card hess
    simpa using this
  have hG_le : (reachGates C.gates C.output).card ≤ 6 := by
    have h1 := reachGates_card_le C.gates C.output
    have h2 : C.gates.length ≤ 6 := hsz
    omega
  have hout_in : C.output ∈ reachWires C.gates C.output := by
    by_cases h1 : C.output < 10
    · rw [reachWires_lt_ten C.gates h1]; exact Finset.mem_singleton_self _
    · by_cases h2 : C.output - 10 < C.gates.length
      · rw [reachWires_gate C.gates (by omega) h2]; exact Finset.mem_insert_self _ _
      · have hemp : reachInputs C.gates C.output = ∅ := by
          rw [reachInputs, reachWires_ge C.gates (by omega)]; rfl
        rw [hemp] at hI_ge
        simp at hI_ge
  have hV_card : (reachWires C.gates C.output).card =
      (reachInputs C.gates C.output).card + (reachGates C.gates C.output).card := by
    have hdj : Disjoint (reachInputs C.gates C.output) (reachGates C.gates C.output) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [reachInputs, reachGates, Finset.mem_filter] at hx1 hx2
      omega
    rw [← Finset.card_union_of_disjoint hdj]
    congr 1
    ext x
    simp only [reachInputs, reachGates, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      by_cases hlt : x < 10
      · exact Or.inl ⟨hx, hlt⟩
      · exact Or.inr ⟨hx, by omega⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have herase_card : ((reachWires C.gates C.output).erase C.output).card =
      (reachInputs C.gates C.output).card + (reachGates C.gates C.output).card - 1 := by
    rw [Finset.card_erase_of_mem hout_in, hV_card]
  have hbi_ge : (reachInputs C.gates C.output).card + (reachGates C.gates C.output).card - 1 ≤
      ((reachGates C.gates C.output).biUnion (children C.gates)).card := by
    rw [← herase_card]
    exact Finset.card_le_card (reachWires_erase_subset C.gates C.output)
  have hbi_le_sum : ((reachGates C.gates C.output).biUnion (children C.gates)).card ≤
      ∑ g ∈ reachGates C.gates C.output, (children C.gates g).card :=
    Finset.card_biUnion_le
  have hsum_le : ∑ g ∈ reachGates C.gates C.output, (children C.gates g).card ≤
      2 * (reachGates C.gates C.output).card := by
    calc ∑ g ∈ reachGates C.gates C.output, (children C.gates g).card
        ≤ ∑ _g ∈ reachGates C.gates C.output, 2 :=
          Finset.sum_le_sum (fun g _ => children_card_le_two C.gates hm g)
      _ = 2 * (reachGates C.gates C.output).card := by
          simp [Nat.mul_comm]
  have hI_eq_7 : (reachInputs C.gates C.output).card = 7 := by omega
  have hG_eq_6 : (reachGates C.gates C.output).card = 6 := by omega
  have hbi_eq_sum : ((reachGates C.gates C.output).biUnion (children C.gates)).card =
      ∑ g ∈ reachGates C.gates C.output, (children C.gates g).card := by omega
  have hsum_eq : ∑ g ∈ reachGates C.gates C.output, (children C.gates g).card =
      ∑ _g ∈ reachGates C.gates C.output, 2 := by
    have : ∑ _g ∈ reachGates C.gates C.output, 2 = 2 * (reachGates C.gates C.output).card := by
      simp [Nat.mul_comm]
    omega
  have hch_two : ∀ g ∈ reachGates C.gates C.output, (children C.gates g).card = 2 := by
    intro g hg
    by_contra hne
    have hlt : (children C.gates g).card < 2 :=
      lt_of_le_of_ne (children_card_le_two C.gates hm g) hne
    have hslt : ∑ x ∈ reachGates C.gates C.output, (children C.gates x).card <
        ∑ _x ∈ reachGates C.gates C.output, 2 :=
      Finset.sum_lt_sum (fun x _ => children_card_le_two C.gates hm x) ⟨g, hg, hlt⟩
    omega
  have hdisj_ch : ∀ g1 ∈ reachGates C.gates C.output, ∀ g2 ∈ reachGates C.gates C.output,
      g1 ≠ g2 → Disjoint (children C.gates g1) (children C.gates g2) :=
    pairwiseDisjoint_of_card_biUnion_eq_sum (reachGates C.gates C.output) (children C.gates) hbi_eq_sum
  have hI_eq : reachInputs C.gates C.output = {2, 3, 4, 5, 6, 7, 8} :=
    (Finset.eq_of_subset_of_card_le hess (by simp [hI_eq_7])).symm
  have hout_ge : 10 ≤ C.output := by
    by_contra hlt
    have hlt' : C.output < 10 := by omega
    have : reachInputs C.gates C.output = {C.output} := by
      rw [reachInputs, reachWires_lt_ten C.gates hlt']
      simp [hlt']
    rw [this] at hI_eq_7
    simp at hI_eq_7
  have hout_g : C.output ∈ reachGates C.gates C.output :=
    Finset.mem_filter.mpr ⟨hout_in, hout_ge⟩
  have hev : ∀ u v, val C.gates C.output u v = target u v := by
    intro u v
    have h := hrep u v
    rw [Circuit.eval, wires_eq_foldl] at h
    exact h
  obtain ⟨a, b, ha, hb, hd, hu, han, hbn, hand | hor⟩ :=
    split_wire C.gates C.output C.output hm hch_two hdisj_ch hout_g
  · exact and_bad C.gates C.output a b hm hch_two ha hb target hd
      (fun u v => (hev u v).symm.trans (hand u v))
      (by decide) (by decide) (by decide) (by decide)
  · have ht : ∀ u v, target u v = (val C.gates a u v || val C.gates b u v) :=
      fun u v => (hev u v).symm.trans (hor u v)
    rw [hI_eq] at hu
    have h3 : 3 ∈ reachInputs C.gates a ∪ reachInputs C.gates b := by rw [hu]; decide
    obtain ⟨w, hw, hW, hval⟩ : ∃ w, w ∈ reachWires C.gates C.output ∧
        reachInputs C.gates w = largeSide ∧ ∀ u v, val C.gates w u v = subTarget u v := by
      rcases Finset.mem_union.mp h3 with h3a | h3b
      · obtain ⟨hA, hB⟩ := top_partition_side C.gates hm a b hd hu hbn ht h3a
        exact ⟨a, ha, hA, large_val C.gates C.output a b hm hch_two ha hA hB ht⟩
      · have hu' : reachInputs C.gates b ∪ reachInputs C.gates a = {2,3,4,5,6,7,8} := by
          rw [Finset.union_comm, hu]
        have ht' : ∀ u v, target u v = (val C.gates b u v || val C.gates a u v) :=
          fun u v => by rw [ht, Bool.or_comm]
        obtain ⟨hB, hA⟩ := top_partition_side C.gates hm b a hd.symm hu' han ht' h3b
        exact ⟨b, hb, hB, large_val C.gates C.output b a hm hch_two hb hB hA ht'⟩
    have hw10 : 10 ≤ w := by
      by_contra hn
      have hwlt : w < 10 := by omega
      have hsing : reachInputs C.gates w = {w} := by
        rw [reachInputs, reachWires_lt_ten C.gates hwlt]
        simp [hwlt]
      have h := congrArg Finset.card (hsing.symm.trans hW)
      have hc : largeSide.card = 5 := by decide
      rw [hc, Finset.card_singleton] at h
      omega
    have hwg : w ∈ reachGates C.gates C.output := Finset.mem_filter.mpr ⟨hw, hw10⟩
    obtain ⟨c, d, hc, hd, hdis, hu, hcn, hdn, hand | hor⟩ :=
      split_wire C.gates C.output w hm hch_two hdisj_ch hwg
    · exact and_bad C.gates C.output c d hm hch_two hc hd subTarget hdis
        (fun u v => (hval u v).symm.trans (hand u v))
        (by decide) (by decide) (by decide) (by decide)
    · rw [hW] at hu
      exact large_or_bad C.gates hm c d hdis hu hcn hdn
        (fun u v => (hval u v).symm.trans (hor u v))

end PEqualNP.Outside.L_meta_171509

theorem PEqualNP.Outside.L_meta_171509 : ¬ (PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 5 => (10683392 : ℕ).testBit (5 * u.val + v.val)) 6) :=
  PEqualNP.Outside.L_meta_171509.main_refute
