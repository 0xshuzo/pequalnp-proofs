import PEqualNP.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace PEqualNP.Outside.L_meta_171501_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def gateStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma length_foldl_gateStep (gs : List Gate) (x : List Bool) :
    (gs.foldl gateStep x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, gateStep, List.length_append, List.length_cons, List.length_nil]
    omega

lemma getD_foldl_gateStep_lt (gs : List Gate) (x : List Bool) (k : ℕ) (hk : k < x.length) :
    (gs.foldl gateStep x).getD k false = x.getD k false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hlen : k < (gateStep x g).length := by
      simp only [gateStep, List.length_append, List.length_cons, List.length_nil]
      omega
    rw [ih (gateStep x g) hlen]
    simp only [gateStep, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

lemma wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl gateStep x := rfl

lemma length_wires (C : Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.size :=
  length_foldl_gateStep C.gates x

lemma getD_wires_lt (C : Circuit) (x : List Bool) (k : ℕ) (hk : k < x.length) :
    (C.wires x).getD k false = x.getD k false :=
  getD_foldl_gateStep_lt C.gates x k hk

lemma getD_wires_ge (C : Circuit) (x : List Bool) (k : ℕ) (hk : x.length + C.size ≤ k) :
    (C.wires x).getD k false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [length_wires]; exact hk)]
  rfl

lemma getD_wires_gate (C : Circuit) (x : List Bool) (i : ℕ) (hi : i < C.gates.length) :
    (C.wires x).getD (x.length + i) false =
      (C.gates[i]'hi).op.eval
        ((C.gates[i]'hi).inputs.map fun j =>
          if j < x.length + i then (C.wires x).getD j false else false) := by
  have hsplit : C.gates = C.gates.take i ++ (C.gates[i]'hi) :: C.gates.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  let w0 := (C.gates.take i).foldl gateStep x
  have hw0_len : w0.length = x.length + i := by
    rw [length_foldl_gateStep, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  have hw_eq : C.wires x = (C.gates.drop (i + 1)).foldl gateStep (gateStep w0 (C.gates[i]'hi)) := by
    rw [wires_eq_foldl]
    conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_cons]
  have hw_lt : ∀ j < x.length + i, (C.wires x).getD j false = w0.getD j false := by
    intro j hj
    rw [hw_eq, getD_foldl_gateStep_lt]
    · simp only [gateStep, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (hw0_len ▸ hj)]
    · simp only [gateStep, List.length_append, List.length_cons, List.length_nil, hw0_len]
      omega
  have hstep_val : (C.wires x).getD (x.length + i) false =
      (gateStep w0 (C.gates[i]'hi)).getD (x.length + i) false := by
    rw [hw_eq]
    exact getD_foldl_gateStep_lt _ _ _ (by
      simp only [gateStep, List.length_append, List.length_cons, List.length_nil, hw0_len]; omega)
  rw [hstep_val]
  simp only [gateStep, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), hw0_len, Nat.sub_self]
  simp only [List.getElem?_cons_zero, Option.getD_some]
  congr 1
  apply List.map_congr_left
  intro j _
  by_cases hj : j < x.length + i
  · simp only [hj, ↓reduceIte]
    have := hw_lt j hj
    simp only [List.getD_eq_getElem?_getD] at this
    exact this.symm
  · simp only [hj, ↓reduceIte]
    rw [List.getElem?_eq_none (by omega)]
    rfl

def inputsOf (C : Circuit) (N w : ℕ) : Finset ℕ :=
  if h : N ≤ w ∧ w < N + C.gates.length then
    ((C.gates[w - N]'(by omega)).inputs.filter (· < w)).toFinset
  else ∅

lemma mem_inputsOf_lt {C : Circuit} {N w u : ℕ} (hu : u ∈ inputsOf C N w) : u < w := by
  unfold inputsOf at hu
  split_ifs at hu with h
  · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hu
    exact hu.2
  · simp at hu

lemma inputsOf_nonempty_bounds {C : Circuit} {N w : ℕ} (h : (inputsOf C N w).Nonempty) :
    N ≤ w ∧ w < N + C.gates.length := by
  by_contra hnb
  unfold inputsOf at h
  simp only [hnb, ↓reduceDIte] at h
  simp at h

def reach (C : Circuit) (N : ℕ) (w : ℕ) : Finset ℕ :=
  insert w ((inputsOf C N w).biUnion fun u => if _ : u < w then reach C N u else ∅)
termination_by w

lemma reach_eq (C : Circuit) (N w : ℕ) :
    reach C N w = insert w ((inputsOf C N w).biUnion (reach C N)) := by
  rw [reach]
  congr 1
  apply Finset.biUnion_congr rfl
  intro u hu
  simp only [mem_inputsOf_lt hu, ↓reduceDIte]

lemma mem_reach_self (C : Circuit) (N w : ℕ) : w ∈ reach C N w := by
  rw [reach_eq]; exact Finset.mem_insert_self _ _

lemma mem_reach_le {C : Circuit} {N w u : ℕ} (hu : u ∈ reach C N w) : u ≤ w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    rw [reach_eq, Finset.mem_insert, Finset.mem_biUnion] at hu
    rcases hu with rfl | ⟨v, hv, huv⟩
    · exact le_rfl
    · exact le_trans (ih v (mem_inputsOf_lt hv) huv) (le_of_lt (mem_inputsOf_lt hv))

lemma reach_subset_of_mem {C : Circuit} {N w v : ℕ} (hv : v ∈ reach C N w) :
    reach C N v ⊆ reach C N w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    rw [reach_eq, Finset.mem_insert, Finset.mem_biUnion] at hv
    rcases hv with rfl | ⟨u, hu, hvu⟩
    · exact Finset.Subset.rfl
    · intro z hz
      have hzu : z ∈ reach C N u := ih u (mem_inputsOf_lt hu) hvu hz
      rw [reach_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨u, hu, hzu⟩)

def leaves (C : Circuit) (N w : ℕ) : Finset ℕ :=
  (reach C N w).filter (· < N)

def activeGates (C : Circuit) (N w : ℕ) : Finset ℕ :=
  (Finset.range C.gates.length).filter (fun i => N + i ∈ reach C N w)

lemma mem_activeGates {C : Circuit} {N w i : ℕ} :
    i ∈ activeGates C N w ↔ i < C.gates.length ∧ N + i ∈ reach C N w := by
  unfold activeGates
  rw [Finset.mem_filter, Finset.mem_range]

lemma reach_erase_subset_biUnion (C : Circuit) (N w : ℕ) :
    (reach C N w).erase w ⊆ (activeGates C N w).biUnion (fun i => inputsOf C N (N + i)) := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro z hz
    rw [Finset.mem_erase] at hz
    rcases hz with ⟨hne, hzw⟩
    rw [reach_eq, Finset.mem_insert, Finset.mem_biUnion] at hzw
    rcases hzw with rfl | ⟨v, hv, hzv⟩
    · exact absurd rfl hne
    · have hbounds := inputsOf_nonempty_bounds ⟨v, hv⟩
      by_cases hzeq : z = v
      · subst hzeq
        rw [Finset.mem_biUnion]
        refine ⟨w - N, ?_, ?_⟩
        · rw [mem_activeGates]
          refine ⟨by omega, ?_⟩
          have : N + (w - N) = w := by omega
          rw [this]; exact mem_reach_self C N w
        · have : N + (w - N) = w := by omega
          rw [this]; exact hv
      · have hsub := ih v (mem_inputsOf_lt hv) (Finset.mem_erase.mpr ⟨hzeq, hzv⟩)
        rw [Finset.mem_biUnion] at hsub ⊢
        rcases hsub with ⟨i, hi, hzi⟩
        refine ⟨i, ?_, hzi⟩
        rw [mem_activeGates] at hi ⊢
        refine ⟨hi.1, ?_⟩
        have hvr : v ∈ reach C N w := by
          rw [reach_eq]; exact Finset.mem_insert_of_mem
            (Finset.mem_biUnion.mpr ⟨v, hv, mem_reach_self _ _ _⟩)
        exact reach_subset_of_mem hvr hi.2

lemma gateOp_mono {op : GateOp} (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    {l1 l2 : List Bool} (hlen : l1.length = l2.length)
    (hle : ∀ k (hk : k < l1.length), l1[k]'hk ≤ l2[k]'(hlen ▸ hk)) :
    op.eval l1 ≤ op.eval l2 := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, Bool.le_iff_imp, List.all_eq_true, id_eq]
    intro h1 b hb
    rw [List.mem_iff_getElem] at hb
    rcases hb with ⟨k, hk, rfl⟩
    have hk1 : k < l1.length := hlen.symm ▸ hk
    have := h1 (l1[k]'hk1) (List.getElem_mem hk1)
    have hle_k := hle k hk1
    rw [this] at hle_k
    exact Bool.eq_true_of_true_le hle_k
  · simp only [GateOp.eval, Bool.le_iff_imp, List.any_eq_true, id_eq]
    rintro ⟨b, hb, rfl⟩
    rw [List.mem_iff_getElem] at hb
    rcases hb with ⟨k, hk, heq⟩
    have hk2 : k < l2.length := hlen ▸ hk
    refine ⟨l2[k]'hk2, List.getElem_mem hk2, ?_⟩
    have hle_k := hle k hk
    rw [heq] at hle_k
    exact Bool.eq_true_of_true_le hle_k

lemma val_mono {C : Circuit} (hM : Monotone2 C) {N : ℕ} {x y : List Bool}
    (hx : x.length = N) (hy : y.length = N) (w : ℕ)
    (hle : ∀ j ∈ leaves C N w, x.getD j false ≤ y.getD j false) :
    (C.wires x).getD w false ≤ (C.wires y).getD w false := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hw1 : w < N
    · rw [getD_wires_lt C x w (hx.symm ▸ hw1), getD_wires_lt C y w (hy.symm ▸ hw1)]
      exact hle w (Finset.mem_filter.mpr ⟨mem_reach_self C N w, hw1⟩)
    · by_cases hw2 : w < N + C.gates.length
      · have hi : w - N < C.gates.length := by omega
        have hx' : x.length + (w - N) = w := by omega
        have hy' : y.length + (w - N) = w := by omega
        have hgx := getD_wires_gate C x (w - N) hi
        have hgy := getD_wires_gate C y (w - N) hi
        rw [hx'] at hgx
        rw [hy'] at hgy
        rw [hgx, hgy]
        have hop := (hM (C.gates[w - N]'hi) (List.getElem_mem hi)).1
        apply gateOp_mono hop (by simp)
        intro k hk
        simp only [List.length_map] at hk
        simp only [List.getElem_map]
        set u := (C.gates[w - N]'hi).inputs[k]'hk
        by_cases hu : u < w
        · simp only [hu, ↓reduceIte]
          apply ih u hu
          intro j hj
          apply hle j
          simp only [leaves, Finset.mem_filter] at hj ⊢
          refine ⟨?_, hj.2⟩
          rw [reach_eq]
          apply Finset.mem_insert_of_mem
          rw [Finset.mem_biUnion]
          refine ⟨u, ?_, hj.1⟩
          unfold inputsOf
          have hwb : N ≤ w ∧ w < N + C.gates.length := ⟨by omega, hw2⟩
          simp only [hwb, and_self, ↓reduceDIte, List.mem_toFinset, List.mem_filter,
            decide_eq_true_eq]
          exact ⟨List.getElem_mem hk, hu⟩
        · simp only [hu, ↓reduceIte, le_rfl]
      · rw [getD_wires_ge C x w (by simp only [Circuit.size]; omega),
          getD_wires_ge C y w (by simp only [Circuit.size]; omega)]

lemma val_eq_of_eq_on_leaves {C : Circuit} (hM : Monotone2 C) {N : ℕ} {x y : List Bool}
    (hx : x.length = N) (hy : y.length = N) (w : ℕ)
    (heq : ∀ j ∈ leaves C N w, x.getD j false = y.getD j false) :
    (C.wires x).getD w false = (C.wires y).getD w false := by
  apply le_antisymm
  · exact val_mono hM hx hy w (fun j hj => (heq j hj).le)
  · exact val_mono hM hy hx w (fun j hj => (heq j hj).symm.le)

lemma length_oneEach {n m : ℕ} (u : Fin n) (v : Fin m) :
    (oneEach u v).length = n + m := by
  simp [oneEach]

lemma getD_oneEach_left {n m : ℕ} (u : Fin n) (v : Fin m) {j : ℕ} (hj : j < n) :
    (oneEach u v).getD j false = decide (j = u.val) := by
  simp only [oneEach, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp [hj])]
  simp [hj, Fin.ext_iff]

lemma getD_oneEach_right {n m : ℕ} (u : Fin n) (v : Fin m) {j : ℕ} (hj1 : n ≤ j) (hj2 : j < n + m) :
    (oneEach u v).getD j false = decide (j = n + v.val) := by
  simp only [oneEach, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp [hj1])]
  simp only [List.length_ofFn, List.getElem?_ofFn]
  have hlt : j - n < m := by omega
  simp only [hlt, ↓reduceDIte, Option.getD_some, decide_eq_decide, Fin.ext_iff]
  omega

lemma inputsOf_card_le_two {C : Circuit} (hM : Monotone2 C) (N w : ℕ) :
    (inputsOf C N w).card ≤ 2 := by
  unfold inputsOf
  split_ifs with h
  · have hi : w - N < C.gates.length := by omega
    calc (((C.gates[w - N]'hi).inputs.filter (· < w)).toFinset).card
        ≤ ((C.gates[w - N]'hi).inputs.filter (· < w)).length := List.toFinset_card_le _
      _ ≤ (C.gates[w - N]'hi).inputs.length := List.length_filter_le _ _
      _ ≤ 2 := (hM (C.gates[w - N]'hi) (List.getElem_mem hi)).2
  · simp

lemma inputsOf_eq_gate {C : Circuit} {N i : ℕ} (hi : i < C.gates.length) :
    inputsOf C N (N + i) = ((C.gates[i]'hi).inputs.filter (· < N + i)).toFinset := by
  unfold inputsOf
  have hb : N ≤ N + i ∧ N + i < N + C.gates.length := ⟨Nat.le_add_right N i, by omega⟩
  simp only [hb, and_self, ↓reduceDIte, Nat.add_sub_cancel_left]

lemma inputsOf_card_eq_two_spec {C : Circuit} (hM : Monotone2 C) {N i : ℕ}
    (hi : i < C.gates.length) (hcard : (inputsOf C N (N + i)).card = 2) :
    ∃ a b : ℕ, a < N + i ∧ b < N + i ∧ a ≠ b ∧
      (C.gates[i]'hi).inputs = [a, b] ∧ inputsOf C N (N + i) = {a, b} := by
  have hdef := inputsOf_eq_gate (N := N) hi
  have hlen_le : (C.gates[i]'hi).inputs.length ≤ 2 := (hM (C.gates[i]'hi) (List.getElem_mem hi)).2
  have hflt_le : ((C.gates[i]'hi).inputs.filter (· < N + i)).length ≤ (C.gates[i]'hi).inputs.length :=
    List.length_filter_le _ _
  have hto_le : (((C.gates[i]'hi).inputs.filter (· < N + i)).toFinset).card ≤
      ((C.gates[i]'hi).inputs.filter (· < N + i)).length := List.toFinset_card_le _
  rw [← hdef, hcard] at hto_le
  have hlen2 : (C.gates[i]'hi).inputs.length = 2 := by omega
  have hflt2 : ((C.gates[i]'hi).inputs.filter (· < N + i)).length = 2 := by omega
  match hlist : (C.gates[i]'hi).inputs with
  | [a, b] =>
    rw [hlist] at hflt2 hdef
    have ha : a < N + i := by
      by_contra hna
      have hfl : List.filter (fun x => decide (x < N + i)) [a, b] =
          List.filter (fun x => decide (x < N + i)) [b] := by
        simp [hna]
      rw [hfl] at hflt2
      have h1 := List.length_filter_le (fun x => decide (x < N + i)) [b]
      simp only [List.length_cons, List.length_nil] at h1
      omega
    have hb' : b < N + i := by
      by_contra hnb
      simp [ha, hnb] at hflt2
    have hset : inputsOf C N (N + i) = {a, b} := by
      rw [hdef]
      simp [ha, hb']
    have hne : a ≠ b := by
      intro heq; subst heq; rw [hset] at hcard; simp at hcard
    exact ⟨a, b, ha, hb', hne, rfl, hset⟩
  | [] => simp [hlist] at hlen2
  | [_] => simp [hlist] at hlen2
  | _ :: _ :: _ :: _ => simp [hlist] at hlen2

lemma pairwiseDisjoint_of_card_biUnion_eq_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {f : α → Finset β}
    (heq : (s.biUnion f).card = ∑ a ∈ s, (f a).card) :
    Set.PairwiseDisjoint (s : Set α) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hat] at heq
    have hle_union : (f a ∪ t.biUnion f).card ≤ (f a).card + (t.biUnion f).card :=
      Finset.card_union_le _ _
    have hle_sum : (t.biUnion f).card ≤ ∑ x ∈ t, (f x).card := Finset.card_biUnion_le
    have hsum_t : (t.biUnion f).card = ∑ x ∈ t, (f x).card := by omega
    have hunion_eq : (f a ∪ t.biUnion f).card = (f a).card + (t.biUnion f).card := by omega
    have hdisj : Disjoint (f a) (t.biUnion f) := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      have hcard := Finset.card_union_add_card_inter (f a) (t.biUnion f)
      have h0 : (f a ∩ t.biUnion f).card = 0 := by omega
      exact Finset.card_eq_zero.mp h0
    have iht := ih hsum_t
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with rfl | hxt <;> rcases hy with rfl | hyt
    · exact absurd rfl hxy
    · exact Disjoint.mono_right (Finset.subset_biUnion_of_mem f hyt) hdisj
    · exact (Disjoint.mono_right (Finset.subset_biUnion_of_mem f hxt) hdisj).symm
    · exact iht hxt hyt hxy

lemma val_eq_false_of_false_on_leaves {C : Circuit} (hM : Monotone2 C) {N out : ℕ}
    (hall2 : ∀ i ∈ activeGates C N out, (inputsOf C N (N + i)).card = 2)
    (hout_lt : out < N + C.gates.length) {x : List Bool} (hx : x.length = N) :
    ∀ w ∈ reach C N out, (∀ j ∈ leaves C N w, x.getD j false = false) →
      (C.wires x).getD w false = false := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw hfalse
    by_cases hw1 : w < N
    · rw [getD_wires_lt C x w (hx.symm ▸ hw1)]
      exact hfalse w (Finset.mem_filter.mpr ⟨mem_reach_self C N w, hw1⟩)
    · have hw_le : w ≤ out := mem_reach_le hw
      have hi : w - N < C.gates.length := by omega
      have hw_eq : N + (w - N) = w := by omega
      have hmem_ag : w - N ∈ activeGates C N out :=
        mem_activeGates.mpr ⟨hi, hw_eq.symm ▸ hw⟩
      have hcard2 := hall2 (w - N) hmem_ag
      rcases inputsOf_card_eq_two_spec hM hi hcard2 with ⟨a, b, ha, hb, _, hlist, hset⟩
      rw [hw_eq] at ha hb hset
      have hgx := getD_wires_gate C x (w - N) hi
      have hx' : x.length + (w - N) = w := by omega
      rw [hx', hlist] at hgx
      rw [hgx]
      have ha_r : a ∈ reach C N w := by
        rw [reach_eq]; exact Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨a, by rw [hset]; simp, mem_reach_self _ _ _⟩)
      have hb_r : b ∈ reach C N w := by
        rw [reach_eq]; exact Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨b, by rw [hset]; simp, mem_reach_self _ _ _⟩)
      have hva : (C.wires x).getD a false = false :=
        ih a ha (reach_subset_of_mem hw ha_r) (fun j hj => hfalse j
          (Finset.mem_filter.mpr ⟨reach_subset_of_mem ha_r (Finset.mem_filter.mp hj).1,
            (Finset.mem_filter.mp hj).2⟩))
      have hvb : (C.wires x).getD b false = false :=
        ih b hb (reach_subset_of_mem hw hb_r) (fun j hj => hfalse j
          (Finset.mem_filter.mpr ⟨reach_subset_of_mem hb_r (Finset.mem_filter.mp hj).1,
            (Finset.mem_filter.mp hj).2⟩))
      simp only [List.map_cons, List.map_nil, ha, hb, ↓reduceIte, hva, hvb]
      have hop := (hM (C.gates[w - N]'hi) (List.getElem_mem hi)).1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
      rcases hop with hop | hop <;> simp [hop, GateOp.eval]

lemma leaves_nonempty_of_all2 {C : Circuit} (hM : Monotone2 C) {N out : ℕ}
    (hall2 : ∀ i ∈ activeGates C N out, (inputsOf C N (N + i)).card = 2)
    (hout_lt : out < N + C.gates.length) :
    ∀ w ∈ reach C N out, (leaves C N w).Nonempty := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases hw1 : w < N
    · exact ⟨w, Finset.mem_filter.mpr ⟨mem_reach_self C N w, hw1⟩⟩
    · have hw_le : w ≤ out := mem_reach_le hw
      have hi : w - N < C.gates.length := by omega
      have hw_eq : N + (w - N) = w := by omega
      have hmem_ag : w - N ∈ activeGates C N out :=
        mem_activeGates.mpr ⟨hi, hw_eq.symm ▸ hw⟩
      rcases inputsOf_card_eq_two_spec hM hi (hall2 (w - N) hmem_ag) with ⟨a, _, ha, _, _, _, hset⟩
      rw [hw_eq] at ha hset
      have ha_r : a ∈ reach C N w := by
        rw [reach_eq]; exact Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨a, by rw [hset]; simp, mem_reach_self _ _ _⟩)
      rcases ih a ha (reach_subset_of_mem hw ha_r) with ⟨j, hj⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨reach_subset_of_mem ha_r (Finset.mem_filter.mp hj).1,
        (Finset.mem_filter.mp hj).2⟩⟩

theorem readOnceTightness {n m : ℕ} (A : Fin n → Fin m → Bool)
    (U_act : Finset (Fin n)) (V_act : Finset (Fin m))
    (u0 : Fin n) (v0 : Fin m)
    (hu0 : ∀ v, A u0 v = false)
    (hv0 : ∀ u, A u v0 = false)
    (hU : ∀ u ∈ U_act, ∃ v, A u v = true)
    (hV : ∀ v ∈ V_act, ∃ u, A u v = true)
    (hconn : ∀ S : Finset ℕ,
      S ⊆ U_act.image Fin.val ∪ V_act.image (fun v => n + v.val) →
      S.Nonempty →
      ((U_act.image Fin.val ∪ V_act.image (fun v => n + v.val)) \ S).Nonempty →
      ∃ u ∈ U_act, ∃ v ∈ V_act, A u v = true ∧
        ((u.val ∈ S ∧ n + v.val ∉ S) ∨ (u.val ∉ S ∧ n + v.val ∈ S)))
    (hnonbic : ∃ u ∈ U_act, ∃ v ∈ V_act, A u v = false) :
    ¬ RepSizeAtMost A (U_act.card + V_act.card - 1) := by
  rintro ⟨C, hM, hsize, hrep⟩
  have hsize' : C.gates.length ≤ U_act.card + V_act.card - 1 := hsize
  set N := n + m
  set U_w : Finset ℕ := U_act.image Fin.val
  set V_w : Finset ℕ := V_act.image (fun v => n + v.val)
  set W_act : Finset ℕ := U_w ∪ V_w
  have hUV_disj : Disjoint U_w V_w := by
    rw [Finset.disjoint_left]
    intro x hxU hxV
    simp only [U_w, V_w, Finset.mem_image] at hxU hxV
    rcases hxU with ⟨u, _, rfl⟩
    rcases hxV with ⟨v, _, hv⟩
    omega
  have hU_card : U_w.card = U_act.card :=
    Finset.card_image_of_injective U_act Fin.val_injective
  have hV_card : V_w.card = V_act.card :=
    Finset.card_image_of_injective V_act (fun a b h => Fin.ext (by omega))
  have hW_card : W_act.card = U_act.card + V_act.card := by
    rw [Finset.card_union_of_disjoint hUV_disj, hU_card, hV_card]
  rcases hnonbic with ⟨uStar, huStar, vStar, hvStar, hAStar⟩
  have hW_ge2 : 2 ≤ W_act.card := by
    rw [hW_card]
    have h1 : 1 ≤ U_act.card := Finset.card_pos.mpr ⟨uStar, huStar⟩
    have h2 : 1 ≤ V_act.card := Finset.card_pos.mpr ⟨vStar, hvStar⟩
    omega
  have hW_sub : W_act ⊆ leaves C N C.output := by
    intro w hw
    simp only [W_act, Finset.mem_union, U_w, V_w, Finset.mem_image] at hw
    rcases hw with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩
    · by_contra hnot
      rcases hU u hu with ⟨v, huv⟩
      have hle := val_mono hM (length_oneEach u v) (length_oneEach u0 v) C.output (by
        intro j hj
        have hjlt : j < N := (Finset.mem_filter.mp hj).2
        by_cases hjn : j < n
        · rw [getD_oneEach_left u v hjn]
          have hjne : j ≠ u.val := fun heq => hnot (heq ▸ hj)
          simp [hjne]
        · rw [getD_oneEach_right u v (by omega) hjlt, getD_oneEach_right u0 v (by omega) hjlt])
      have hev1 : (C.wires (oneEach u v)).getD C.output false = true := by
        simpa [Circuit.eval, huv] using hrep u v
      have hev0 : (C.wires (oneEach u0 v)).getD C.output false = false := by
        simpa [Circuit.eval, hu0 v] using hrep u0 v
      rw [hev1, hev0] at hle
      exact absurd hle (by decide)
    · by_contra hnot
      rcases hV v hv with ⟨u, huv⟩
      have hle := val_mono hM (length_oneEach u v) (length_oneEach u v0) C.output (by
        intro j hj
        have hjlt : j < N := (Finset.mem_filter.mp hj).2
        by_cases hjn : j < n
        · rw [getD_oneEach_left u v hjn, getD_oneEach_left u v0 hjn]
        · rw [getD_oneEach_right u v (by omega) hjlt]
          have hjne : j ≠ n + v.val := fun heq => hnot (heq ▸ hj)
          simp [hjne])
      have hev1 : (C.wires (oneEach u v)).getD C.output false = true := by
        simpa [Circuit.eval, huv] using hrep u v
      have hev0 : (C.wires (oneEach u v0)).getD C.output false = false := by
        simpa [Circuit.eval, hv0 u] using hrep u v0
      rw [hev1, hev0] at hle
      exact absurd hle (by decide)
  have hout_bounds : N ≤ C.output ∧ C.output < N + C.gates.length := by
    by_contra hnb
    have hreach1 : reach C N C.output = {C.output} := by
      rw [reach_eq]
      unfold inputsOf
      simp only [hnb, ↓reduceDIte, Finset.biUnion_empty]
      rfl
    have hcard_le1 : (leaves C N C.output).card ≤ 1 := by
      calc (leaves C N C.output).card ≤ (reach C N C.output).card := Finset.card_filter_le _ _
        _ = 1 := by rw [hreach1]; simp
    have hW_le := Finset.card_le_card hW_sub
    omega
  set G_r := activeGates C N C.output
  have hG_le : G_r.card ≤ C.gates.length := by
    calc G_r.card ≤ (Finset.range C.gates.length).card := Finset.card_filter_le _ _
      _ = C.gates.length := Finset.card_range _
  have hdisj_LG : Disjoint (leaves C N C.output) (G_r.image (N + ·)) := by
    rw [Finset.disjoint_left]
    intro x hxL hxG
    have hx1 : x < N := (Finset.mem_filter.mp hxL).2
    rcases Finset.mem_image.mp hxG with ⟨i, _, rfl⟩
    omega
  have hLG_sub : leaves C N C.output ∪ G_r.image (N + ·) ⊆ reach C N C.output := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxL | hxG
    · exact (Finset.mem_filter.mp hxL).1
    · rcases Finset.mem_image.mp hxG with ⟨i, hi, rfl⟩
      exact (mem_activeGates.mp hi).2
  have hG_img_card : (G_r.image (N + ·)).card = G_r.card :=
    Finset.card_image_of_injective G_r (fun a b h => by omega)
  have hcard_chain1 : W_act.card + G_r.card ≤ (reach C N C.output).card := by
    calc W_act.card + G_r.card
        ≤ (leaves C N C.output).card + (G_r.image (N + ·)).card := by
          rw [hG_img_card]; exact Nat.add_le_add_right (Finset.card_le_card hW_sub) _
      _ = (leaves C N C.output ∪ G_r.image (N + ·)).card :=
          (Finset.card_union_of_disjoint hdisj_LG).symm
      _ ≤ (reach C N C.output).card := Finset.card_le_card hLG_sub
  have herase_card : ((reach C N C.output).erase C.output).card + 1 = (reach C N C.output).card :=
    Finset.card_erase_add_one (mem_reach_self C N C.output)
  have hbi_le1 : ((reach C N C.output).erase C.output).card ≤
      (G_r.biUnion (fun i => inputsOf C N (N + i))).card :=
    Finset.card_le_card (reach_erase_subset_biUnion C N C.output)
  have hbi_le2 : (G_r.biUnion (fun i => inputsOf C N (N + i))).card ≤
      ∑ i ∈ G_r, (inputsOf C N (N + i)).card := Finset.card_biUnion_le
  have hsum_le : ∑ i ∈ G_r, (inputsOf C N (N + i)).card ≤ 2 * G_r.card := by
    calc ∑ i ∈ G_r, (inputsOf C N (N + i)).card
        ≤ ∑ _i ∈ G_r, 2 := Finset.sum_le_sum (fun i _ => inputsOf_card_le_two hM N (N + i))
      _ = 2 * G_r.card := by simp [Nat.mul_comm]
  have hleaves_eq : leaves C N C.output = W_act := by
    refine (Finset.eq_of_subset_of_card_le hW_sub ?_).symm
    have h1 := Finset.card_le_card hLG_sub
    rw [Finset.card_union_of_disjoint hdisj_LG, hG_img_card] at h1
    omega
  have hbi_eq : (G_r.biUnion (fun i => inputsOf C N (N + i))).card =
      ∑ i ∈ G_r, (inputsOf C N (N + i)).card := by omega
  have hsum_eq : ∑ i ∈ G_r, (inputsOf C N (N + i)).card = 2 * G_r.card := by omega
  have hPD : Set.PairwiseDisjoint (G_r : Set ℕ) (fun i => inputsOf C N (N + i)) :=
    pairwiseDisjoint_of_card_biUnion_eq_sum hbi_eq
  have hall2 : ∀ i ∈ G_r, (inputsOf C N (N + i)).card = 2 := by
    intro i hi
    by_contra hne
    have hlt : (inputsOf C N (N + i)).card < 2 :=
      Nat.lt_of_le_of_ne (inputsOf_card_le_two hM N (N + i)) hne
    have hlt_sum : ∑ j ∈ G_r, (inputsOf C N (N + j)).card < ∑ _j ∈ G_r, 2 :=
      Finset.sum_lt_sum (fun j _ => inputsOf_card_le_two hM N (N + j)) ⟨i, hi, hlt⟩
    simp only [Finset.sum_const, smul_eq_mul, Nat.mul_comm] at hlt_sum
    omega
  set iOut := C.output - N
  have hiOut_lt : iOut < C.gates.length := by omega
  have hout_eq : N + iOut = C.output := by omega
  have hiOut_mem : iOut ∈ G_r :=
    mem_activeGates.mpr ⟨hiOut_lt, hout_eq.symm ▸ mem_reach_self C N C.output⟩
  rcases inputsOf_card_eq_two_spec hM hiOut_lt (hall2 iOut hiOut_mem) with
    ⟨a, b, ha_lt, hb_lt, hab_ne, hout_inputs, hout_inSet⟩
  rw [hout_eq] at ha_lt hb_lt hout_inSet
  have ha_reach : a ∈ reach C N C.output := by
    rw [reach_eq]; exact Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨a, by rw [hout_inSet]; simp, mem_reach_self _ _ _⟩)
  have hb_reach : b ∈ reach C N C.output := by
    rw [reach_eq]; exact Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨b, by rw [hout_inSet]; simp, mem_reach_self _ _ _⟩)
  have hreach_disj : Disjoint (reach C N a) (reach C N b) := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne
    have hne' : (reach C N a ∩ reach C N b).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    let z := (reach C N a ∩ reach C N b).max' hne'
    have hz_mem : z ∈ reach C N a ∩ reach C N b := Finset.max'_mem _ hne'
    have hza : z ∈ reach C N a := (Finset.mem_inter.mp hz_mem).1
    have hzb : z ∈ reach C N b := (Finset.mem_inter.mp hz_mem).2
    by_cases hza_eq : z = a
    · have hab : a ∈ reach C N b := hza_eq ▸ hzb
      have hsub := reach_erase_subset_biUnion C N b (Finset.mem_erase.mpr ⟨hab_ne, hab⟩)
      rw [Finset.mem_biUnion] at hsub
      rcases hsub with ⟨j, hj, haj⟩
      have hj_G : j ∈ G_r := by
        rw [mem_activeGates] at hj ⊢
        exact ⟨hj.1, reach_subset_of_mem hb_reach hj.2⟩
      have hj_ne : j ≠ iOut := by
        have hle := mem_reach_le (mem_activeGates.mp hj).2
        omega
      have hdisj := hPD hiOut_mem hj_G hj_ne.symm
      exact Finset.disjoint_left.mp hdisj (by dsimp only; rw [hout_eq, hout_inSet]; simp) haj
    · by_cases hzb_eq : z = b
      · have hba : b ∈ reach C N a := hzb_eq ▸ hza
        have hsub := reach_erase_subset_biUnion C N a (Finset.mem_erase.mpr ⟨hab_ne.symm, hba⟩)
        rw [Finset.mem_biUnion] at hsub
        rcases hsub with ⟨j, hj, hbj⟩
        have hj_G : j ∈ G_r := by
          rw [mem_activeGates] at hj ⊢
          exact ⟨hj.1, reach_subset_of_mem ha_reach hj.2⟩
        have hj_ne : j ≠ iOut := by
          have hle := mem_reach_le (mem_activeGates.mp hj).2
          omega
        have hdisj := hPD hiOut_mem hj_G hj_ne.symm
        exact Finset.disjoint_left.mp hdisj (by dsimp only; rw [hout_eq, hout_inSet]; simp) hbj
      · have hs1 := reach_erase_subset_biUnion C N a (Finset.mem_erase.mpr ⟨hza_eq, hza⟩)
        have hs2 := reach_erase_subset_biUnion C N b (Finset.mem_erase.mpr ⟨hzb_eq, hzb⟩)
        rw [Finset.mem_biUnion] at hs1 hs2
        rcases hs1 with ⟨i1, hi1, hzi1⟩
        rcases hs2 with ⟨i2, hi2, hzi2⟩
        have hi1_G : i1 ∈ G_r := by
          rw [mem_activeGates] at hi1 ⊢
          exact ⟨hi1.1, reach_subset_of_mem ha_reach hi1.2⟩
        have hi2_G : i2 ∈ G_r := by
          rw [mem_activeGates] at hi2 ⊢
          exact ⟨hi2.1, reach_subset_of_mem hb_reach hi2.2⟩
        have hi12 : i1 = i2 := by
          by_contra hne12
          exact Finset.disjoint_left.mp (hPD hi1_G hi2_G hne12) hzi1 hzi2
        subst hi12
        have hmem_inter : N + i1 ∈ reach C N a ∩ reach C N b :=
          Finset.mem_inter.mpr ⟨(mem_activeGates.mp hi1).2, (mem_activeGates.mp hi2).2⟩
        have hle_max : N + i1 ≤ z := Finset.le_max' _ _ hmem_inter
        have hlt_z : z < N + i1 := mem_inputsOf_lt hzi1
        omega
  set L := leaves C N a
  set R := leaves C N b
  have hLR_disj : Disjoint L R :=
    Finset.disjoint_filter_filter hreach_disj
  have hLR_union : L ∪ R = W_act := by
    rw [← hleaves_eq]
    ext j
    simp only [L, R, leaves, Finset.mem_union, Finset.mem_filter]
    rw [reach_eq C N C.output, hout_inSet]
    simp only [Finset.biUnion_insert, Finset.singleton_biUnion, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro (⟨hja, hjlt⟩ | ⟨hjb, hjlt⟩)
      · exact ⟨Or.inr (Or.inl hja), hjlt⟩
      · exact ⟨Or.inr (Or.inr hjb), hjlt⟩
    · rintro ⟨rfl | hja | hjb, hjlt⟩
      · omega
      · exact Or.inl ⟨hja, hjlt⟩
      · exact Or.inr ⟨hjb, hjlt⟩
  have hL_ne : L.Nonempty := leaves_nonempty_of_all2 hM hall2 hout_bounds.2 a ha_reach
  have hR_ne : R.Nonempty := leaves_nonempty_of_all2 hM hall2 hout_bounds.2 b hb_reach
  have hu0_not_W : u0.val ∉ W_act := by
    intro hmem
    simp only [W_act, U_w, V_w, Finset.mem_union, Finset.mem_image] at hmem
    rcases hmem with ⟨u, hu, heq⟩ | ⟨v, _, heq⟩
    · have hu_eq : u = u0 := Fin.ext heq
      rcases hU u hu with ⟨v, hv⟩
      rw [hu_eq, hu0 v] at hv; simp at hv
    · omega
  have hv0_not_W : n + v0.val ∉ W_act := by
    intro hmem
    simp only [W_act, U_w, V_w, Finset.mem_union, Finset.mem_image] at hmem
    rcases hmem with ⟨u, _, heq⟩ | ⟨v, hv, heq⟩
    · omega
    · have hv_eq : v = v0 := Fin.ext (by omega)
      rcases hV v hv with ⟨u, hu⟩
      rw [hv_eq, hv0 u] at hu; simp at hu
  have heval_out : ∀ x : List Bool, x.length = N →
      (C.wires x).getD C.output false =
        (C.gates[iOut]'hiOut_lt).op.eval [(C.wires x).getD a false, (C.wires x).getD b false] := by
    intro x hx
    have hgx := getD_wires_gate C x iOut hiOut_lt
    have hx' : x.length + iOut = C.output := by omega
    rw [hx', hout_inputs] at hgx
    simpa [ha_lt, hb_lt] using hgx
  rcases (hM (C.gates[iOut]'hiOut_lt) (List.getElem_mem hiOut_lt)).1 with hop | hop
  · have hsplit_edge : ∀ u ∈ U_act, ∀ v ∈ V_act, A u v = true →
        (u.val ∈ L ∧ n + v.val ∈ R) ∨ (u.val ∈ R ∧ n + v.val ∈ L) := by
      intro u hu v hv huv
      have hboth : (C.wires (oneEach u v)).getD a false = true ∧
          (C.wires (oneEach u v)).getD b false = true := by
        have h1 := hrep u v
        rw [Circuit.eval, heval_out (oneEach u v) (length_oneEach u v), hop] at h1
        simpa [GateOp.eval, huv] using h1
      have hL_hit : ∃ j ∈ L, (oneEach u v).getD j false = true := by
        by_contra hno
        push Not at hno
        have hf := val_eq_false_of_false_on_leaves hM hall2 hout_bounds.2 (length_oneEach u v)
          a ha_reach (fun j hj => Bool.eq_false_iff.mpr (hno j hj))
        rw [hf] at hboth; simp at hboth
      have hR_hit : ∃ j ∈ R, (oneEach u v).getD j false = true := by
        by_contra hno
        push Not at hno
        have hf := val_eq_false_of_false_on_leaves hM hall2 hout_bounds.2 (length_oneEach u v)
          b hb_reach (fun j hj => Bool.eq_false_iff.mpr (hno j hj))
        rw [hf] at hboth; simp at hboth
      rcases hL_hit with ⟨jL, hjL, hjLt⟩
      rcases hR_hit with ⟨jR, hjR, hjRt⟩
      have hjL_or : jL = u.val ∨ jL = n + v.val := by
        have hjlt : jL < N := (Finset.mem_filter.mp hjL).2
        by_cases hjn : jL < n
        · rw [getD_oneEach_left u v hjn] at hjLt; exact Or.inl (of_decide_eq_true hjLt)
        · rw [getD_oneEach_right u v (by omega) hjlt] at hjLt; exact Or.inr (of_decide_eq_true hjLt)
      have hjR_or : jR = u.val ∨ jR = n + v.val := by
        have hjlt : jR < N := (Finset.mem_filter.mp hjR).2
        by_cases hjn : jR < n
        · rw [getD_oneEach_left u v hjn] at hjRt; exact Or.inl (of_decide_eq_true hjRt)
        · rw [getD_oneEach_right u v (by omega) hjlt] at hjRt; exact Or.inr (of_decide_eq_true hjRt)
      rcases hjL_or with rfl | rfl <;> rcases hjR_or with heq | heq
      · exact absurd hjR (Finset.disjoint_left.mp hLR_disj (heq ▸ hjL))
      · exact Or.inl ⟨hjL, heq ▸ hjR⟩
      · exact Or.inr ⟨heq ▸ hjR, hjL⟩
      · exact absurd hjR (Finset.disjoint_left.mp hLR_disj (heq ▸ hjL))
    set S : Finset ℕ := (L ∩ U_w) ∪ (R ∩ V_w)
    have hS_sub : S ⊆ W_act := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · exact Finset.mem_union_left _ (Finset.mem_inter.mp hx1).2
      · exact Finset.mem_union_right _ (Finset.mem_inter.mp hx2).2
    have hno_cross : ¬ (S.Nonempty ∧ (W_act \ S).Nonempty) := by
      rintro ⟨hSne, hCne⟩
      rcases hconn S hS_sub hSne hCne with ⟨u, hu, v, hv, huv, hcr⟩
      have huW : u.val ∈ U_w := Finset.mem_image.mpr ⟨u, hu, rfl⟩
      have hvW : n + v.val ∈ V_w := Finset.mem_image.mpr ⟨v, hv, rfl⟩
      rcases hsplit_edge u hu v hv huv with ⟨huL, hvR⟩ | ⟨huR, hvL⟩
      · have huS : u.val ∈ S := Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨huL, huW⟩)
        have hvS : n + v.val ∈ S := Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvR, hvW⟩)
        rcases hcr with ⟨_, hnv⟩ | ⟨hnu, _⟩
        · exact hnv hvS
        · exact hnu huS
      · have hnuS : u.val ∉ S := by
          intro hmem
          rcases Finset.mem_union.mp hmem with h1 | h2
          · exact Finset.disjoint_left.mp hLR_disj (Finset.mem_inter.mp h1).1 huR
          · exact Finset.disjoint_left.mp hUV_disj huW (Finset.mem_inter.mp h2).2
        have hnvS : n + v.val ∉ S := by
          intro hmem
          rcases Finset.mem_union.mp hmem with h1 | h2
          · exact Finset.disjoint_left.mp hUV_disj (Finset.mem_inter.mp h1).2 hvW
          · exact Finset.disjoint_left.mp hLR_disj hvL (Finset.mem_inter.mp h2).1
        rcases hcr with ⟨huS, _⟩ | ⟨_, hvS⟩
        · exact hnuS huS
        · exact hnvS hvS
    rcases hU uStar huStar with ⟨v1, hv1⟩
    rcases hV vStar hvStar with ⟨u1, hu1⟩
    have hcontra_case : (L = U_w ∧ R = V_w) ∨ (L = V_w ∧ R = U_w) := by
      by_cases hSe : S.Nonempty
      · have hCe : W_act \ S = ∅ := by
          by_contra hne
          exact hno_cross ⟨hSe, Finset.nonempty_iff_ne_empty.mpr hne⟩
        have hW_sub_S : W_act ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hCe
        left
        constructor
        · ext x
          constructor
          · intro hxL
            have hxW : x ∈ W_act := hLR_union ▸ Finset.mem_union_left _ hxL
            rcases Finset.mem_union.mp (hW_sub_S hxW) with h1 | h2
            · exact (Finset.mem_inter.mp h1).2
            · exact absurd (Finset.mem_inter.mp h2).1 (Finset.disjoint_left.mp hLR_disj hxL)
          · intro hxU
            rcases Finset.mem_union.mp (hW_sub_S (Finset.mem_union_left _ hxU)) with h1 | h2
            · exact (Finset.mem_inter.mp h1).1
            · exact absurd (Finset.mem_inter.mp h2).2 (Finset.disjoint_left.mp hUV_disj hxU)
        · ext x
          constructor
          · intro hxR
            have hxW : x ∈ W_act := hLR_union ▸ Finset.mem_union_right _ hxR
            rcases Finset.mem_union.mp (hW_sub_S hxW) with h1 | h2
            · exact absurd hxR (Finset.disjoint_left.mp hLR_disj (Finset.mem_inter.mp h1).1)
            · exact (Finset.mem_inter.mp h2).2
          · intro hxV
            rcases Finset.mem_union.mp (hW_sub_S (Finset.mem_union_right _ hxV)) with h1 | h2
            · exact absurd hxV (Finset.disjoint_left.mp hUV_disj (Finset.mem_inter.mp h1).2)
            · exact (Finset.mem_inter.mp h2).1
      · have hS_emp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSe
        right
        constructor
        · ext x
          constructor
          · intro hxL
            have hxW : x ∈ W_act := hLR_union ▸ Finset.mem_union_left _ hxL
            rcases Finset.mem_union.mp hxW with hxU | hxV
            · have : x ∈ S := Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxL, hxU⟩)
              rw [hS_emp] at this; simp at this
            · exact hxV
          · intro hxV
            have hxW : x ∈ L ∪ R := hLR_union.symm ▸ Finset.mem_union_right _ hxV
            rcases Finset.mem_union.mp hxW with hxL | hxR
            · exact hxL
            · have : x ∈ S := Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxR, hxV⟩)
              rw [hS_emp] at this; simp at this
        · ext x
          constructor
          · intro hxR
            have hxW : x ∈ W_act := hLR_union ▸ Finset.mem_union_right _ hxR
            rcases Finset.mem_union.mp hxW with hxU | hxV
            · exact hxU
            · have : x ∈ S := Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxR, hxV⟩)
              rw [hS_emp] at this; simp at this
          · intro hxU
            have hxW : x ∈ L ∪ R := hLR_union.symm ▸ Finset.mem_union_left _ hxU
            rcases Finset.mem_union.mp hxW with hxL | hxR
            · have : x ∈ S := Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxL, hxU⟩)
              rw [hS_emp] at this; simp at this
            · exact hxR
    have h1 := hrep uStar v1
    rw [Circuit.eval, heval_out _ (length_oneEach uStar v1), hop] at h1
    simp only [GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true, hv1,
      Bool.and_eq_true] at h1
    have h2 := hrep u1 vStar
    rw [Circuit.eval, heval_out _ (length_oneEach u1 vStar), hop] at h2
    simp only [GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true, hu1,
      Bool.and_eq_true] at h2
    have hstar := hrep uStar vStar
    rw [Circuit.eval, heval_out _ (length_oneEach uStar vStar), hop] at hstar
    simp only [GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true, hAStar] at hstar
    rcases hcontra_case with ⟨hLU, hRV⟩ | ⟨hLV, hRU⟩
    · have ha_t : (C.wires (oneEach uStar vStar)).getD a false = true := by
        rw [val_eq_of_eq_on_leaves hM (length_oneEach uStar vStar) (length_oneEach uStar v1) a]
        · exact h1.1
        · intro j hj
          have hjU : j ∈ U_w := hLU ▸ hj
          rcases Finset.mem_image.mp hjU with ⟨u, _, rfl⟩
          rw [getD_oneEach_left uStar vStar u.isLt, getD_oneEach_left uStar v1 u.isLt]
      have hb_t : (C.wires (oneEach uStar vStar)).getD b false = true := by
        rw [val_eq_of_eq_on_leaves hM (length_oneEach uStar vStar) (length_oneEach u1 vStar) b]
        · exact h2.2
        · intro j hj
          have hjV : j ∈ V_w := hRV ▸ hj
          rcases Finset.mem_image.mp hjV with ⟨v, _, rfl⟩
          rw [getD_oneEach_right uStar vStar (Nat.le_add_right n v.val) (by omega),
            getD_oneEach_right u1 vStar (Nat.le_add_right n v.val) (by omega)]
      rw [ha_t, hb_t] at hstar; simp at hstar
    · have ha_t : (C.wires (oneEach uStar vStar)).getD a false = true := by
        rw [val_eq_of_eq_on_leaves hM (length_oneEach uStar vStar) (length_oneEach u1 vStar) a]
        · exact h2.1
        · intro j hj
          have hjV : j ∈ V_w := hLV ▸ hj
          rcases Finset.mem_image.mp hjV with ⟨v, _, rfl⟩
          rw [getD_oneEach_right uStar vStar (Nat.le_add_right n v.val) (by omega),
            getD_oneEach_right u1 vStar (Nat.le_add_right n v.val) (by omega)]
      have hb_t : (C.wires (oneEach uStar vStar)).getD b false = true := by
        rw [val_eq_of_eq_on_leaves hM (length_oneEach uStar vStar) (length_oneEach uStar v1) b]
        · exact h1.2
        · intro j hj
          have hjU : j ∈ U_w := hRU ▸ hj
          rcases Finset.mem_image.mp hjU with ⟨u, _, rfl⟩
          rw [getD_oneEach_left uStar vStar u.isLt, getD_oneEach_left uStar v1 u.isLt]
      rw [ha_t, hb_t] at hstar; simp at hstar
  · have hL_sub : L ⊆ W_act := by rw [← hLR_union]; exact Finset.subset_union_left
    have hR_eq : W_act \ L = R := by
      rw [← hLR_union, Finset.union_sdiff_cancel_left hLR_disj]
    rcases hconn L hL_sub hL_ne (hR_eq.symm ▸ hR_ne) with ⟨u, hu, v, hv, huv, hcr⟩
    have h1 := hrep u v
    rw [Circuit.eval, heval_out _ (length_oneEach u v), hop] at h1
    simp only [GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false, huv,
      Bool.or_eq_true] at h1
    rcases hcr with ⟨huL, hnvL⟩ | ⟨hnuL, hvL⟩
    · rcases h1 with ha_t | hb_t
      · have ha0 : (C.wires (oneEach u v0)).getD a false = true := by
          rw [val_eq_of_eq_on_leaves hM (length_oneEach u v0) (length_oneEach u v) a]
          · exact ha_t
          · intro j hj
            have hjlt : j < N := (Finset.mem_filter.mp hj).2
            by_cases hjn : j < n
            · rw [getD_oneEach_left u v0 hjn, getD_oneEach_left u v hjn]
            · rw [getD_oneEach_right u v0 (by omega) hjlt, getD_oneEach_right u v (by omega) hjlt]
              have hne1 : j ≠ n + v0.val := fun heq => hv0_not_W (heq ▸ hL_sub hj)
              have hne2 : j ≠ n + v.val := fun heq => hnvL (heq ▸ hj)
              simp [hne1, hne2]
        have h0 := hrep u v0
        rw [Circuit.eval, heval_out _ (length_oneEach u v0), hop, ha0] at h0
        simp [GateOp.eval, hv0 u] at h0
      · have hb0 : (C.wires (oneEach u0 v)).getD b false = true := by
          rw [val_eq_of_eq_on_leaves hM (length_oneEach u0 v) (length_oneEach u v) b]
          · exact hb_t
          · intro j hj
            have hjlt : j < N := (Finset.mem_filter.mp hj).2
            by_cases hjn : j < n
            · rw [getD_oneEach_left u0 v hjn, getD_oneEach_left u v hjn]
              have hne1 : j ≠ u0.val := fun heq => hu0_not_W (heq ▸ hLR_union ▸ Finset.mem_union_right _ hj)
              have hne2 : j ≠ u.val := fun heq => Finset.disjoint_left.mp hLR_disj huL (heq ▸ hj)
              simp [hne1, hne2]
            · rw [getD_oneEach_right u0 v (by omega) hjlt, getD_oneEach_right u v (by omega) hjlt]
        have h0 := hrep u0 v
        rw [Circuit.eval, heval_out _ (length_oneEach u0 v), hop, hb0] at h0
        simp [GateOp.eval, hu0 v] at h0
    · rcases h1 with ha_t | hb_t
      · have ha0 : (C.wires (oneEach u0 v)).getD a false = true := by
          rw [val_eq_of_eq_on_leaves hM (length_oneEach u0 v) (length_oneEach u v) a]
          · exact ha_t
          · intro j hj
            have hjlt : j < N := (Finset.mem_filter.mp hj).2
            by_cases hjn : j < n
            · rw [getD_oneEach_left u0 v hjn, getD_oneEach_left u v hjn]
              have hne1 : j ≠ u0.val := fun heq => hu0_not_W (heq ▸ hL_sub hj)
              have hne2 : j ≠ u.val := fun heq => hnuL (heq ▸ hj)
              simp [hne1, hne2]
            · rw [getD_oneEach_right u0 v (by omega) hjlt, getD_oneEach_right u v (by omega) hjlt]
        have h0 := hrep u0 v
        rw [Circuit.eval, heval_out _ (length_oneEach u0 v), hop, ha0] at h0
        simp [GateOp.eval, hu0 v] at h0
      · have hb0 : (C.wires (oneEach u v0)).getD b false = true := by
          rw [val_eq_of_eq_on_leaves hM (length_oneEach u v0) (length_oneEach u v) b]
          · exact hb_t
          · intro j hj
            have hjlt : j < N := (Finset.mem_filter.mp hj).2
            by_cases hjn : j < n
            · rw [getD_oneEach_left u v0 hjn, getD_oneEach_left u v hjn]
            · rw [getD_oneEach_right u v0 (by omega) hjlt, getD_oneEach_right u v (by omega) hjlt]
              have hne1 : j ≠ n + v0.val := fun heq => hv0_not_W (heq ▸ hLR_union ▸ Finset.mem_union_right _ hj)
              have hne2 : j ≠ n + v.val := fun heq => Finset.disjoint_left.mp hLR_disj hvL (heq ▸ hj)
              simp [hne1, hne2]
        have h0 := hrep u v0
        rw [Circuit.eval, heval_out _ (length_oneEach u v0), hop, hb0] at h0
        simp [GateOp.eval, hv0 u] at h0

def mat171501 : Fin 5 → Fin 5 → Bool :=
  fun u v => (7373824 : ℕ).testBit (5 * u.val + v.val)

lemma conn171501 :
    ∀ S : Finset ℕ,
      S ⊆ ({2, 3, 4} : Finset (Fin 5)).image Fin.val ∪
          ({0, 1, 2} : Finset (Fin 5)).image (fun v => 5 + v.val) →
      S.Nonempty →
      ((({2, 3, 4} : Finset (Fin 5)).image Fin.val ∪
          ({0, 1, 2} : Finset (Fin 5)).image (fun v => 5 + v.val)) \ S).Nonempty →
      ∃ u ∈ ({2, 3, 4} : Finset (Fin 5)), ∃ v ∈ ({0, 1, 2} : Finset (Fin 5)),
        mat171501 u v = true ∧
        ((u.val ∈ S ∧ 5 + v.val ∉ S) ∨ (u.val ∉ S ∧ 5 + v.val ∈ S)) := by
  intro S hSsub hSne hCne
  have hW : ({2, 3, 4} : Finset (Fin 5)).image Fin.val ∪
      ({0, 1, 2} : Finset (Fin 5)).image (fun v => 5 + v.val) = {2, 3, 4, 5, 6, 7} := by decide
  rw [hW] at hSsub hCne
  by_cases h5 : 5 ∈ S
  · rcases hCne with ⟨x, hx⟩
    rw [Finset.mem_sdiff] at hx
    rcases hx with ⟨hxW, hxS⟩
    have hx_cases : x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by
      simpa using hxW
    rcases hx_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, by decide, 0, by decide, by decide, Or.inr ⟨hxS, h5⟩⟩
    · exact ⟨3, by decide, 0, by decide, by decide, Or.inr ⟨hxS, h5⟩⟩
    · exact ⟨4, by decide, 0, by decide, by decide, Or.inr ⟨hxS, h5⟩⟩
    · exact absurd h5 hxS
    · by_cases h4 : 4 ∈ S
      · exact ⟨4, by decide, 1, by decide, by decide, Or.inl ⟨h4, hxS⟩⟩
      · exact ⟨4, by decide, 0, by decide, by decide, Or.inr ⟨h4, h5⟩⟩
    · by_cases h4 : 4 ∈ S
      · exact ⟨4, by decide, 2, by decide, by decide, Or.inl ⟨h4, hxS⟩⟩
      · exact ⟨4, by decide, 0, by decide, by decide, Or.inr ⟨h4, h5⟩⟩
  · rcases hSne with ⟨x, hxS⟩
    have hxW := hSsub hxS
    have hx_cases : x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by
      simpa using hxW
    rcases hx_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, by decide, 0, by decide, by decide, Or.inl ⟨hxS, h5⟩⟩
    · exact ⟨3, by decide, 0, by decide, by decide, Or.inl ⟨hxS, h5⟩⟩
    · exact ⟨4, by decide, 0, by decide, by decide, Or.inl ⟨hxS, h5⟩⟩
    · exact absurd hxS h5
    · by_cases h4 : 4 ∈ S
      · exact ⟨4, by decide, 0, by decide, by decide, Or.inl ⟨h4, h5⟩⟩
      · exact ⟨4, by decide, 1, by decide, by decide, Or.inr ⟨h4, hxS⟩⟩
    · by_cases h4 : 4 ∈ S
      · exact ⟨4, by decide, 0, by decide, by decide, Or.inl ⟨h4, h5⟩⟩
      · exact ⟨4, by decide, 2, by decide, by decide, Or.inr ⟨h4, hxS⟩⟩

end PEqualNP.Outside.L_meta_171501_aux

theorem PEqualNP.Outside.L_meta_171501 : (¬ (PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 5 => (7373824 : ℕ).testBit (5 * u.val + v.val)) 5)) := by
  exact PEqualNP.Outside.L_meta_171501_aux.readOnceTightness
    PEqualNP.Outside.L_meta_171501_aux.mat171501
    {2, 3, 4} {0, 1, 2} 0 3
    (by decide) (by decide) (by decide) (by decide)
    PEqualNP.Outside.L_meta_171501_aux.conn171501
    (by decide)
