import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_6969
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

lemma no_tri {n : ℕ} (G : SimpleGraph (Fin n))
    (hg : ∀ (x5 : Fin n) (x6 : G.Walk x5 x5), x6.IsCycle → 7 ≤ x6.length)
    (a b c : Fin n) (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : False := by
  have := hg a (.cons hab (.cons hbc (.cons hca .nil)))
  have hne1 := hab.ne; have hne2 := hbc.ne; have hne3 := hca.ne
  simp [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.isPath_def, hne1, hne2, hne3,
    hne1.symm, hne2.symm, hne3.symm, Sym2.eq_iff] at this

lemma no_c4 {n : ℕ} (G : SimpleGraph (Fin n))
    (hg : ∀ (x5 : Fin n) (x6 : G.Walk x5 x5), x6.IsCycle → 7 ≤ x6.length)
    (a b w1 w2 : Fin n) (hab : a ≠ b) (hw : w1 ≠ w2) (h1 : G.Adj a w1) (h2 : G.Adj w1 b)
    (h3 : G.Adj b w2) (h4 : G.Adj w2 a) : False := by
  have := hg a (.cons h1 (.cons h2 (.cons h3 (.cons h4 .nil))))
  have e1 := h1.ne; have e2 := h2.ne; have e3 := h3.ne; have e4 := h4.ne
  simp [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.isPath_def, e1, e2, e3, e4,
    e1.symm, e2.symm, e3.symm, e4.symm, hab, hab.symm, hw, hw.symm, Sym2.eq_iff] at this

lemma pick {n : ℕ} (G : SimpleGraph (Fin n))
    (hd : ∀ x : Fin n, (G.neighborSet x).ncard = 3)
    (hg : ∀ (x5 : Fin n) (x6 : G.Walk x5 x5), x6.IsCycle → 7 ≤ x6.length)
    (v u : Fin n) (huv : u ≠ v) : ∃ w, G.Adj v w ∧ w ≠ u ∧ ¬ G.Adj u w := by
  classical
  by_contra hcon
  push_neg at hcon
  have h3 := hd v
  rw [Set.ncard_eq_three] at h3
  obtain ⟨p, q, r, hpq, hpr, hqr, hS⟩ := h3
  have hp : G.Adj v p := by
    have : p ∈ G.neighborSet v := by rw [hS]; simp
    exact this
  have hq : G.Adj v q := by
    have : q ∈ G.neighborSet v := by rw [hS]; simp
    exact this
  have hr : G.Adj v r := by
    have : r ∈ G.neighborSet v := by rw [hS]; simp
    exact this

  have key : ∀ w1 w2, G.Adj v w1 → G.Adj v w2 → w1 ≠ w2 → w1 ≠ u → w2 ≠ u → False := by
    intro w1 w2 a1 a2 hne n1 n2
    have b1 := hcon w1 a1 n1
    have b2 := hcon w2 a2 n2
    exact no_c4 G hg u v w1 w2 huv hne b1 a1.symm a2 b2.symm
  by_cases h1 : p = u
  · subst h1; exact key q r hq hr hqr (Ne.symm hpq) (Ne.symm hpr)
  · by_cases h2 : q = u
    · subst h2; exact key p r hp hr hpr h1 (Ne.symm hqr)
    · exact key p q hp hq hpq h1 h2

lemma nbr {n : ℕ} (G : SimpleGraph (Fin n))
    (hd : ∀ x : Fin n, (G.neighborSet x).ncard = 3) (v u : Fin n) : ∃ w, G.Adj v w ∧ w ≠ u := by
  have h3 := hd v
  rw [Set.ncard_eq_three] at h3
  obtain ⟨p, q, r, hpq, hpr, hqr, hS⟩ := h3
  have hp : G.Adj v p := by
    have : p ∈ G.neighborSet v := by rw [hS]; simp
    exact this
  have hq : G.Adj v q := by
    have : q ∈ G.neighborSet v := by rw [hS]; simp
    exact this
  by_cases h : p = u
  · exact ⟨q, hq, by rw [← h]; exact Ne.symm hpq⟩
  · exact ⟨p, hp, h⟩

def wr (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

def gv (g : Gate) (W : List Bool) (k : ℕ) : Bool :=
  g.op.eval (g.inputs.map fun i => if i < k then W.getD i false else false)

lemma wr_append (gs : List Gate) (g : Gate) (x : List Bool) :
    wr (gs ++ [g]) x = wr gs x ++ [g.op.eval (g.inputs.map fun i => (wr gs x).getD i false)] := by
  simp [wr, List.foldl_append]

lemma wr_length (gs : List Gate) (x : List Bool) : (wr gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [wr]
  | append_singleton gs g ih => simp [wr_append, ih]; omega

lemma getD_app_lt (W V : List Bool) (i : ℕ) (h : i < W.length) :
    (W ++ V).getD i false = W.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

lemma getD_ge (W : List Bool) (i : ℕ) (h : W.length ≤ i) : W.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

lemma wr_input (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (wr gs x).getD i false = x.getD i false := by
  induction gs using List.reverseRecOn with
  | nil => simp [wr]
  | append_singleton gs g ih =>
    rw [wr_append, getD_app_lt _ _ _ (by rw [wr_length]; omega), ih]

lemma gv_congr (g : Gate) (W1 W2 : List Bool) (k : ℕ)
    (h : ∀ i ∈ g.inputs, i < k → W1.getD i false = W2.getD i false) : gv g W1 k = gv g W2 k := by
  unfold gv
  congr 1
  apply List.map_congr_left
  intro i hi
  split_ifs with hk
  · exact h i hi hk
  · rfl

lemma wr_gate (gs : List Gate) (x : List Bool) (j : ℕ) (hj : j < gs.length) :
    (wr gs x).getD (x.length + j) false = gv (gs[j]) (wr gs x) (x.length + j) := by
  induction gs using List.reverseRecOn generalizing j with
  | nil => simp at hj
  | append_singleton gs g ih =>
    have hl := wr_length gs x
    simp only [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_or_ge j gs.length with h | h
    · rw [wr_append, getD_app_lt _ _ _ (by omega), ih j h, List.getElem_append_left h]
      apply gv_congr
      intro i _ hi
      rw [getD_app_lt _ _ _ (by omega)]
    · have hj' : j = gs.length := by omega
      subst hj'
      rw [List.getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      rw [wr_append]
      have : (wr gs x ++ [g.op.eval (g.inputs.map fun i => (wr gs x).getD i false)]).getD
          (x.length + gs.length) false = g.op.eval (g.inputs.map fun i => (wr gs x).getD i false) := by
        simp [List.getD_eq_getElem?_getD, hl]
      rw [this]
      unfold gv
      congr 1
      apply List.map_congr_left
      intro i _
      split_ifs with hk
      · rw [getD_app_lt _ _ _ (by omega)]
      · rw [getD_ge _ _ (by omega)]

lemma wr_unique (gs : List Gate) (x L : List Bool) (hlen : L.length = x.length + gs.length)
    (hin : ∀ i < x.length, L.getD i false = x.getD i false)
    (hg : ∀ (j : ℕ) (hj : j < gs.length), L.getD (x.length + j) false = gv gs[j] L (x.length + j)) :
    wr gs x = L := by
  have key : ∀ i, (wr gs x).getD i false = L.getD i false := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      rcases Nat.lt_or_ge i x.length with h | h
      · rw [wr_input _ _ _ h, hin i h]
      · rcases Nat.lt_or_ge i (x.length + gs.length) with h2 | h2
        · obtain ⟨j, rfl⟩ : ∃ j, i = x.length + j := ⟨i - x.length, by omega⟩
          rw [wr_gate _ _ _ (by omega), hg j (by omega)]
          apply gv_congr
          intro i' _ hi'
          exact ih i' hi'
        · rw [getD_ge _ _ (by rw [wr_length]; omega), getD_ge _ _ (by omega)]
  apply List.ext_getElem (by rw [wr_length, hlen])
  intro i h1 h2
  have := key i
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

lemma getD_eraseIdx (l : List Bool) (k m : ℕ) :
    (l.eraseIdx k).getD m false = if m < k then l.getD m false else l.getD (m+1) false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eraseIdx]
  split_ifs <;> rfl

def sig (n s p t : ℕ) (i : ℕ) : ℕ :=
  if i < n + p then i else if i = n + p then (if t < n + p then t else n + s)
  else if i < n + s then i - 1 else n + s

def tau (n s p t j i : ℕ) : ℕ := if i < n + j then sig n s p t i else n + s

def mapG (n s p t j : ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (tau n s p t j)⟩

def delG (n : ℕ) (C : Circuit) (p t : ℕ) : Circuit :=
  ⟨(C.gates.mapIdx (fun j g => mapG n C.gates.length p t j g)).eraseIdx p,
    sig n C.gates.length p t C.output⟩

lemma delG_len (n : ℕ) (C : Circuit) (p t : ℕ) (hp : p < C.gates.length) :
    (delG n C p t).gates.length = C.gates.length - 1 := by
  simp [delG, List.length_eraseIdx, hp]

lemma delG_get (n : ℕ) (C : Circuit) (p t j' : ℕ) (hj : j' < (delG n C p t).gates.length) :
    (delG n C p t).gates[j'] = mapG n C.gates.length p t (if j' < p then j' else j' + 1)
      (C.gates[if j' < p then j' else j' + 1]'(by
        have := List.length_eraseIdx_le (C.gates.mapIdx (fun j g => mapG n C.gates.length p t j g)) p
        simp only [delG] at hj
        rw [List.length_eraseIdx] at hj
        simp only [List.length_mapIdx] at hj
        split_ifs at hj ⊢ <;> omega)) := by
  simp only [delG, List.getElem_eraseIdx, List.getElem_mapIdx]
  split_ifs <;> rfl

lemma delG_fan (n : ℕ) (C : Circuit) (p t : ℕ) (hC : FanInTwo C) : FanInTwo (delG n C p t) := by
  intro g hg
  have hg' := List.mem_of_mem_eraseIdx hg
  rw [List.mem_mapIdx] at hg'
  obtain ⟨j, hj, rfl⟩ := hg'
  have := hC _ (List.getElem_mem hj)
  simpa [mapG] using this

theorem delG_wires (n : ℕ) (C : Circuit) (p t : ℕ) (hp : p < C.gates.length) (X : List Bool)
    (hX : X.length = n) (hno : ∀ g ∈ C.gates, n + p ∉ g.inputs) :
    ∀ i, i ≠ n + p → (wr (delG n C p t).gates X).getD (sig n C.gates.length p t i) false =
      (wr C.gates X).getD i false := by
  set s := C.gates.length with hs
  set W := wr C.gates X with hW
  have hWl : W.length = n + s := by rw [hW, wr_length, hX]
  set L := W.eraseIdx (n + p) with hL
  have hLl : L.length = n + s - 1 := by
    rw [hL, List.length_eraseIdx]; split_ifs <;> omega
  have keyL : ∀ i, i ≠ n + p → L.getD (sig n s p t i) false = W.getD i false := by
    intro i hip
    unfold sig
    by_cases h1 : i < n + p
    · rw [if_pos h1, hL, getD_eraseIdx, if_pos h1]
    · rw [if_neg h1, if_neg hip]
      by_cases h4 : i < n + s
      · rw [if_pos h4, hL, getD_eraseIdx, if_neg (by omega)]; congr 1; omega
      · rw [if_neg h4, getD_ge _ _ (by omega), getD_ge _ _ (by omega)]
  have hDl := delG_len n C p t hp
  have heq : wr (delG n C p t).gates X = L := by
    apply wr_unique
    · rw [hLl, hDl, hX]; omega
    · intro i hi
      rw [hL, getD_eraseIdx, if_pos (by omega), hW, wr_input _ _ _ hi]
    · intro j' hj'
      rw [delG_get]
      rw [hX]
      rw [hDl] at hj'
      have hjs : (if j' < p then j' else j' + 1) < s := by split_ifs <;> omega
      have e1 : L.getD (n + j') false = W.getD (n + (if j' < p then j' else j' + 1)) false := by
        rw [hL, getD_eraseIdx]; split_ifs <;> first | rfl | omega | (congr 1; omega)
      have hg := wr_gate C.gates X _ hjs
      rw [hX] at hg
      rw [e1, hW, hg, ← hW]
      have hno' := hno _ (List.getElem_mem hjs)
      unfold gv mapG
      simp only [List.map_map]
      congr 1
      apply List.map_congr_left
      intro i hiin
      have hip : i ≠ n + p := fun h => hno' (h ▸ hiin)
      simp only [Function.comp]
      generalize hJ : (if j' < p then j' else j' + 1) = J
      generalize hT : tau n C.gates.length p t J i = T
      have hT' : T = if i < n + J then sig n s p t i else n + s := by rw [← hT]; rfl
      by_cases hi : i < n + J
      · rw [if_pos hi] at hT'
        rw [if_pos hi]
        subst hT'
        by_cases hlt : sig n s p t i < n + j'
        · rw [if_pos hlt, keyL i hip]
        · rw [if_neg hlt]
          have : i = n + p ∧ ¬ t < n + p := by
            unfold sig at hlt
            split_ifs at hJ <;> split_ifs at hlt <;> omega
          exact absurd this.1 hip
      · rw [if_neg hi] at hT'
        rw [if_neg hi, hT', if_neg (by omega)]
  intro i hip
  rw [heq, keyL i hip]

lemma no_dead (n : ℕ) (C : Circuit) (hmin : IsMinimalCircuit n C) (p : ℕ) (hp : p < C.gates.length) :
    n + p ∈ C.output :: C.gates.flatMap Gate.inputs := by
  by_contra hc
  simp only [List.mem_cons, List.mem_flatMap, not_or, not_exists, not_and] at hc
  obtain ⟨ho, hno⟩ := hc
  have hf : circuitFun n (delG n C p 0) = circuitFun n C := by
    funext x
    show (wr (delG n C p 0).gates (List.ofFn x)).getD (sig n C.gates.length p 0 C.output) false =
      (wr C.gates (List.ofFn x)).getD C.output false
    exact delG_wires n C p 0 hp _ (List.length_ofFn) (fun g hg h => hno g hg h) C.output (Ne.symm ho)
  have := hmin.2 _ (delG_fan n C p 0 hmin.1) hf
  have hl := delG_len n C p 0 hp
  simp only [Circuit.size] at this
  omega

def eff (g : Gate) : List ℕ := List.take (bif g.op.eval [false] then 1 else 2) g.inputs

lemma gv_eff (g : Gate) (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hl : g.inputs.length ≤ 2) (W1 W2 : List Bool) (k : ℕ)
    (h : ∀ i ∈ eff g, i < k → W1.getD i false = W2.getD i false) : gv g W1 k = gv g W2 k := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · apply gv_congr
    intro i hi hk
    apply h i _ hk
    simp only [eff, GateOp.eval]
    simpa [List.take_of_length_le hl] using hi
  · apply gv_congr
    intro i hi hk
    apply h i _ hk
    simp only [eff, GateOp.eval]
    simpa [List.take_of_length_le hl] using hi
  · cases ins with
    | nil => rfl
    | cons a t =>
      have ha := h a (by simp [eff, GateOp.eval])
      simp only [gv, GateOp.eval, List.map_cons, List.headD_cons]
      split_ifs with hk
      · rw [ha hk]
      · rfl

lemma agree (gs : List Gate)
    (hF : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (X Y : List Bool) (n v : ℕ) (hX : X.length = n) (hY : Y.length = n)
    (hXY : ∀ i, i ≠ v → X.getD i false = Y.getD i false)
    (hg : ∀ (j : ℕ) (hj : j < gs.length),
      v ∉ eff gs[j] ∨ (wr gs X).getD (n + j) false = (wr gs Y).getD (n + j) false) :
    ∀ i, i ≠ v → (wr gs X).getD i false = (wr gs Y).getD i false := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hiv
    rcases Nat.lt_or_ge i n with h | h
    · rw [wr_input _ _ _ (by omega), wr_input _ _ _ (by omega), hXY i hiv]
    · rcases Nat.lt_or_ge i (n + gs.length) with h2 | h2
      · obtain ⟨j, rfl⟩ : ∃ j, i = n + j := ⟨i - n, by omega⟩
        rcases hg j (by omega) with hv | hv
        · have e1 := wr_gate gs X j (by omega)
          have e2 := wr_gate gs Y j (by omega)
          rw [hX] at e1; rw [hY] at e2
          rw [e1, e2]
          have hgg := hF _ (List.getElem_mem (show j < gs.length by omega))
          apply gv_eff _ hgg.1 hgg.2
          intro i' hi' hk
          exact ih i' hk (fun h => hv (h ▸ hi'))
        · exact hv
      · rw [getD_ge _ _ (by rw [wr_length]; omega), getD_ge _ _ (by rw [wr_length]; omega)]

lemma sum_count_le (S : Finset ℕ) (M : List ℕ) : ∑ i ∈ S, M.count i ≤ M.length := by
  induction M with
  | nil => simp
  | cons b M ih =>
    simp only [List.count_cons, Finset.sum_add_distrib, List.length_cons]
    have : ∑ i ∈ S, (if (b == i) = true then 1 else 0) ≤ 1 := by
      simp only [beq_iff_eq]
      rw [Finset.sum_ite_eq]
      split_ifs <;> omega
    omega

lemma ofFn_getD {n : ℕ} (x : Fin n → Bool) (i : ℕ) (hi : i < n) :
    (List.ofFn x).getD i false = x ⟨i, hi⟩ := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi]

lemma ofFn_getD' {n : ℕ} (x y : Fin n → Bool) (v : Fin n) (h : ∀ i, i ≠ v → x i = y i) :
    ∀ i, i ≠ (v : ℕ) → (List.ofFn x).getD i false = (List.ofFn y).getD i false := by
  intro i hi
  rcases Nat.lt_or_ge i n with h1 | h1
  · rw [ofFn_getD _ _ h1, ofFn_getD _ _ h1]
    apply h
    intro e; apply hi; rw [← e]
  · rw [getD_ge _ _ (by simp; omega), getD_ge _ _ (by simp; omega)]

lemma gv_and_false (g : Gate) (hop : g.op = GateOp.and) (W : List Bool) (k u : ℕ)
    (hu : u ∈ g.inputs) (hk : u < k) (hW : W.getD u false = false) : gv g W k = false := by
  simp only [gv, hop, GateOp.eval, List.all_eq_false, List.mem_map]
  exact ⟨_, ⟨u, hu, rfl⟩, by simp only [if_pos hk, hW]; decide⟩

lemma gv_or_true (g : Gate) (hop : g.op = GateOp.or) (W : List Bool) (k u : ℕ)
    (hu : u ∈ g.inputs) (hk : u < k) (hW : W.getD u false = true) : gv g W k = true := by
  simp only [gv, hop, GateOp.eval, List.any_eq_true, List.mem_map]
  exact ⟨_, ⟨u, hu, rfl⟩, by simp only [if_pos hk]; exact hW⟩

lemma other_mem {α : Type} (L l1 l2 : List α) (a : α) (h : L = l1 ++ a :: l2) (j : ℕ)
    (hj : j < L.length) (hne : j ≠ l1.length) : L[j] ∈ l1 ++ l2 := by
  subst h
  rcases Nat.lt_or_ge j l1.length with h1 | h1
  · rw [List.getElem_append_left h1]; exact List.mem_append_left _ (List.getElem_mem _)
  · rw [List.getElem_append_right h1]
    obtain ⟨k, hk⟩ : ∃ k, j - l1.length = k + 1 := ⟨j - l1.length - 1, by omega⟩
    simp only [hk, List.getElem_cons_succ]
    exact List.mem_append_right _ (List.getElem_mem _)

lemma self_idx {α : Type} (L l1 l2 : List α) (a : α) (h : L = l1 ++ a :: l2)
    (hj : l1.length < L.length) : L[l1.length] = a := by
  subst h; simp

end PEqualNP.Outside.L_meta_6969

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_6969

theorem PEqualNP.Outside.L_meta_6969 :
∀ (x1 : ℕ) (x2 : SimpleGraph (Fin x1)) (x3 : PEqualNP.CircuitLowerBounds.Circuit),   (∀ (x4 : Fin x1), (x2.neighborSet x4).ncard = (3 : ℕ)) →     (∀ (x5 : Fin x1) (x6 : x2.Walk x5 x5), x6.IsCycle → (7 : ℕ) ≤ x6.length) →       (∀ (x6 : Fin x1 → Bool), x3.eval (List.ofFn x6) = Bool.true ↔ ∃ (x7 : Fin x1) (x8 : Fin x1), x2.Adj x7 x8 ∧ x6 x7 = Bool.true ∧ x6 x8 = Bool.true) →         PEqualNP.MetaComplexity.IsMinimalCircuit x1 x3 →           x3.size + (1 : ℕ) < (2 : ℕ) * x1 →             have x9 : PEqualNP.CircuitLowerBounds.Gate → List ℕ := fun (x9 : PEqualNP.CircuitLowerBounds.Gate) => List.take (bif x9.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) x9.inputs;             have x10 : Fin x1 → ℕ := fun (x10 : Fin x1) => List.countP (fun (x11 : PEqualNP.CircuitLowerBounds.Gate) => (x9 x11).contains ↑x10) x3.gates;             (∀ (x11 : Fin x1), (1 : ℕ) ≤ x10 x11) ∧ ∃ (x11 : Fin x1), List.count (↑x11) (x3.output :: List.flatMap PEqualNP.CircuitLowerBounds.Gate.inputs x3.gates) = (1 : ℕ) ∧ ∀ x12 ∈ x3.gates, x12.op ≠ PEqualNP.CircuitLowerBounds.GateOp.not → ↑x11 ∈ x12.inputs → ∀ x16 ∈ x12.inputs, x16 = ↑x11 ∨ x1 ≤ x16 := by
  intro n G C hd hgirth hf hmin hs
  dsimp only
  classical
  have hF := hmin.1
  have hfun : ∀ x : Fin n → Bool, (wr C.gates (List.ofFn x)).getD C.output false = true ↔
      ∃ a b, G.Adj a b ∧ x a = true ∧ x b = true := hf
  have hout : ∀ v : Fin n, C.output ≠ (v : ℕ) := by
    intro v h
    have := (hfun (fun i => decide (i = v))).1 (by
      rw [h, wr_input _ _ _ (by simp), ofFn_getD _ _ v.2]; simp)
    obtain ⟨a, b, hab, ha, hb⟩ := this
    simp only [decide_eq_true_eq] at ha hb
    subst ha hb
    exact hab.ne rfl
  have sens : ∀ (v : Fin n) (x y : Fin n → Bool), (∀ i, i ≠ v → x i = y i) →
      (∀ (j : ℕ) (hj : j < C.gates.length), (v : ℕ) ∉ eff C.gates[j] ∨
        (wr C.gates (List.ofFn x)).getD (n + j) false = (wr C.gates (List.ofFn y)).getD (n + j) false) →
      (wr C.gates (List.ofFn x)).getD C.output false = (wr C.gates (List.ofFn y)).getD C.output false :=
    fun v x y hxy hg => agree C.gates hF (List.ofFn x) (List.ofFn y) n v (by simp) (by simp)
      (ofFn_getD' x y v hxy) hg C.output (hout v)
  have hP1 : ∀ v : Fin n, ∃ g ∈ C.gates, (v : ℕ) ∈ eff g := by
    intro v
    by_contra hc
    simp only [not_exists, not_and] at hc
    obtain ⟨w, hvw, -⟩ := nbr G hd v v
    have hvw' : w ≠ v := hvw.ne.symm
    have e := sens v (fun i => decide (i = v ∨ i = w)) (fun i => decide (i = w))
      (by intro i hi; simp [hi]) (fun j hj => Or.inl (hc _ (List.getElem_mem hj)))
    have h1 := (hfun (fun i => decide (i = v ∨ i = w))).2 ⟨v, w, hvw, by simp, by simp⟩
    rw [e] at h1
    obtain ⟨a, b, hab, ha, hb⟩ := (hfun _).1 h1
    simp only [decide_eq_true_eq] at ha hb
    subst ha hb
    exact hab.ne rfl
  have hM : ∀ v : Fin n, (v : ℕ) ∈ C.output :: C.gates.flatMap Gate.inputs := by
    intro v
    obtain ⟨g, hg, hv⟩ := hP1 v
    exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨g, hg, List.mem_of_mem_take hv⟩)
  refine ⟨?_, ?_⟩
  · intro v
    obtain ⟨g, hg, hv⟩ := hP1 v
    apply List.countP_pos_iff.2
    refine ⟨g, hg, ?_⟩
    simpa [eff] using hv
  have hex : ∃ v : Fin n, (C.output :: C.gates.flatMap Gate.inputs).count (v : ℕ) = 1 := by
    by_contra hc
    simp only [not_exists] at hc
    set M := C.output :: C.gates.flatMap Gate.inputs with hMdef
    have h2 : ∀ v : Fin n, 2 ≤ M.count (v : ℕ) := by
      intro v
      have := List.count_pos_iff.2 (hM v)
      have := hc v
      omega
    have h1 : ∀ j < C.gates.length, 1 ≤ M.count (n + j) :=
      fun j hj => List.count_pos_iff.2 (no_dead n C hmin j hj)
    have hsum := sum_count_le (Finset.range (n + C.gates.length)) M
    rw [Finset.sum_range_add] at hsum
    have l1 : ∑ i ∈ Finset.range n, 2 ≤ ∑ i ∈ Finset.range n, M.count i :=
      Finset.sum_le_sum (fun i hi => h2 ⟨i, Finset.mem_range.1 hi⟩)
    have l2 : ∑ i ∈ Finset.range C.gates.length, 1 ≤ ∑ i ∈ Finset.range C.gates.length, M.count (n + i) :=
      Finset.sum_le_sum (fun i hi => h1 i (Finset.mem_range.1 hi))
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at l1 l2
    have hlen : M.length ≤ 1 + 2 * C.gates.length := by
      rw [hMdef, List.length_cons, List.length_flatMap]
      have := List.sum_le_length_nsmul (C.gates.map (fun g => g.inputs.length)) 2
        (by
          intro a ha
          obtain ⟨g, hg, rfl⟩ := List.mem_map.1 ha
          exact (hF g hg).2)
      simp only [List.length_map, smul_eq_mul] at this
      omega
    simp only [Circuit.size] at hs
    omega
  obtain ⟨v, hv1⟩ := hex
  refine ⟨v, hv1, ?_⟩
  intro g hg hop hvin u hu
  by_contra hcon
  simp only [not_or, not_le] at hcon
  obtain ⟨hne, hun⟩ := hcon
  obtain ⟨l1, l2, heq⟩ := List.append_of_mem hg
  have hcnt := hv1
  rw [heq] at hcnt
  simp only [List.count_cons, List.flatMap_append, List.flatMap_cons, List.count_append] at hcnt
  have hgc := List.count_pos_iff.2 hvin
  have hz1 : List.count (v : ℕ) (l1.flatMap Gate.inputs) = 0 := by omega
  have hz2 : List.count (v : ℕ) (l2.flatMap Gate.inputs) = 0 := by omega
  rw [List.count_eq_zero] at hz1 hz2
  have hoth : ∀ g' ∈ l1 ++ l2, (v : ℕ) ∉ g'.inputs := by
    intro g' hg' hm
    rcases List.mem_append.1 hg' with h | h
    · exact hz1 (List.mem_flatMap.2 ⟨g', h, hm⟩)
    · exact hz2 (List.mem_flatMap.2 ⟨g', h, hm⟩)
  have hql : l1.length < C.gates.length := by rw [heq]; simp
  have hgq : C.gates[l1.length] = g := self_idx _ _ _ _ heq hql
  have hgop : g.op = GateOp.and ∨ g.op = GateOp.or := by
    have := (hF g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hop
  set u' : Fin n := ⟨u, hun⟩ with hu'
  have hu'v : u' ≠ v := by
    intro h; apply hne; rw [← h]

  have wire_q : ∀ x y : Fin n → Bool,
      (g.op = GateOp.and → x u' = false ∧ y u' = false) →
      (g.op = GateOp.or → x u' = true ∧ y u' = true) →
      (wr C.gates (List.ofFn x)).getD (n + l1.length) false =
        (wr C.gates (List.ofFn y)).getD (n + l1.length) false := by
    intro x y ha ho
    have e1 := wr_gate C.gates (List.ofFn x) _ hql
    have e2 := wr_gate C.gates (List.ofFn y) _ hql
    simp only [List.length_ofFn] at e1 e2
    rw [e1, e2, hgq]
    have hWx : (wr C.gates (List.ofFn x)).getD u false = x u' := by
      rw [wr_input _ _ _ (by simp; omega), ofFn_getD _ _ hun]
    have hWy : (wr C.gates (List.ofFn y)).getD u false = y u' := by
      rw [wr_input _ _ _ (by simp; omega), ofFn_getD _ _ hun]
    rcases hgop with h | h
    · obtain ⟨hx, hy⟩ := ha h
      rw [gv_and_false g h _ _ u hu (by omega) (by rw [hWx, hx]),
        gv_and_false g h _ _ u hu (by omega) (by rw [hWy, hy])]
    · obtain ⟨hx, hy⟩ := ho h
      rw [gv_or_true g h _ _ u hu (by omega) (by rw [hWx, hx]),
        gv_or_true g h _ _ u hu (by omega) (by rw [hWy, hy])]
  have hgj : ∀ x y : Fin n → Bool,
      (g.op = GateOp.and → x u' = false ∧ y u' = false) →
      (g.op = GateOp.or → x u' = true ∧ y u' = true) →
      ∀ (j : ℕ) (hj : j < C.gates.length), (v : ℕ) ∉ eff C.gates[j] ∨
        (wr C.gates (List.ofFn x)).getD (n + j) false = (wr C.gates (List.ofFn y)).getD (n + j) false := by
    intro x y ha ho j hj
    by_cases hjq : j = l1.length
    · subst hjq; exact Or.inr (wire_q x y ha ho)
    · left
      intro hm
      exact hoth _ (other_mem _ _ _ _ heq j hj hjq) (List.mem_of_mem_take hm)
  rcases hgop with hand | hor
  · obtain ⟨w, hvw, hwu⟩ := nbr G hd v u'
    have hwv : w ≠ v := hvw.ne.symm
    have e := sens v (fun i => decide (i = v ∨ i = w)) (fun i => decide (i = w))
      (by intro i hi; simp [hi])
      (hgj _ _ (fun _ => by simp [hu'v, Ne.symm hwu]) (fun h => by rw [hand] at h; cases h))
    have h1 := (hfun (fun i => decide (i = v ∨ i = w))).2 ⟨v, w, hvw, by simp, by simp⟩
    rw [e] at h1
    obtain ⟨a, b, hab, ha, hb⟩ := (hfun _).1 h1
    simp only [decide_eq_true_eq] at ha hb
    subst ha hb
    exact hab.ne rfl
  · obtain ⟨w, hvw, hwu, hnadj⟩ := pick G hd hgirth v u' hu'v
    have hwv : w ≠ v := hvw.ne.symm
    have e := sens v (fun i => decide (i = v ∨ i = u' ∨ i = w)) (fun i => decide (i = u' ∨ i = w))
      (by intro i hi; simp [hi])
      (hgj _ _ (fun h => by rw [hor] at h; cases h) (fun _ => by simp))
    have h1 := (hfun (fun i => decide (i = v ∨ i = u' ∨ i = w))).2 ⟨v, w, hvw, by simp, by simp⟩
    rw [e] at h1
    obtain ⟨a, b, hab, ha, hb⟩ := (hfun _).1 h1
    simp only [decide_eq_true_eq] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hab.ne rfl
    · exact hnadj hab
    · exact hnadj hab.symm
    · exact hab.ne rfl
