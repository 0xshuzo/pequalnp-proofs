import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_6549
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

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

lemma gv_mono (g : Gate) (hop : g.op = GateOp.and ∨ g.op = GateOp.or) (W1 W2 : List Bool) (k : ℕ)
    (h : ∀ i ∈ g.inputs, i < k → W1.getD i false ≤ W2.getD i false) : gv g W1 k ≤ gv g W2 k := by
  rw [Bool.le_iff_imp]
  rcases hop with ho | ho <;> simp only [gv, ho, GateOp.eval, List.all_eq_true, List.any_eq_true,
    List.mem_map, id]
  · intro H b ⟨i, hi, hb⟩
    subst hb
    have := H _ ⟨i, hi, rfl⟩
    split_ifs at this ⊢ with hk
    · exact (Bool.le_iff_imp.mp (h i hi hk)) this
  · rintro ⟨b, ⟨i, hi, rfl⟩, hb⟩
    refine ⟨_, ⟨i, hi, rfl⟩, ?_⟩
    split_ifs at hb ⊢ with hk
    · exact (Bool.le_iff_imp.mp (h i hi hk)) hb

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

lemma delG_mono (n : ℕ) (C : Circuit) (p t : ℕ) (hC : Monotone2 C) : Monotone2 (delG n C p t) := by
  intro g hg
  have hg' := List.mem_of_mem_eraseIdx hg
  rw [List.mem_mapIdx] at hg'
  obtain ⟨j, hj, rfl⟩ := hg'
  have := hC _ (List.getElem_mem hj)
  simpa [mapG] using this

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

theorem delG_wires (n : ℕ) (C : Circuit) (p t : ℕ) (hp : p < C.gates.length) (X : List Bool)
    (hX : X.length = n)
    (ht : (wr C.gates X).getD (n + p) false =
      if t < n + p then (wr C.gates X).getD t false else false) :
    ∀ i, (wr (delG n C p t).gates X).getD (sig n C.gates.length p t i) false =
      (wr C.gates X).getD i false := by
  set s := C.gates.length with hs
  set W := wr C.gates X with hW
  have hWl : W.length = n + s := by rw [hW, wr_length, hX]
  set L := W.eraseIdx (n + p) with hL
  have hLl : L.length = n + s - 1 := by
    rw [hL, List.length_eraseIdx]; split_ifs <;> omega
  have keyL : ∀ i, L.getD (sig n s p t i) false = W.getD i false := by
    intro i
    unfold sig
    split_ifs with h1 h2 h3 h4
    · rw [hL, getD_eraseIdx, if_pos h1]
    · subst h2; rw [ht, if_pos h3, hL, getD_eraseIdx, if_pos h3]
    · subst h2; rw [ht, if_neg h3, getD_ge _ _ (by omega)]
    · rw [hL, getD_eraseIdx, if_neg (by omega)]; congr 1; omega
    · rw [getD_ge _ _ (by omega), getD_ge _ _ (by omega)]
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
      unfold gv mapG
      simp only [List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      simp only [Function.comp]
      generalize hJ : (if j' < p then j' else j' + 1) = J
      generalize hT : tau n C.gates.length p t J i = T
      have hT' : T = if i < n + J then sig n s p t i else n + s := by rw [← hT]; rfl
      by_cases hi : i < n + J
      · rw [if_pos hi] at hT'
        rw [if_pos hi]
        subst hT'
        by_cases hlt : sig n s p t i < n + j'
        · rw [if_pos hlt, keyL]
        · rw [if_neg hlt]
          have : i = n + p ∧ ¬ t < n + p := by
            unfold sig at hlt
            split_ifs at hJ <;> split_ifs at hlt <;> omega
          rw [this.1, ht, if_neg this.2]
      · rw [if_neg hi] at hT'
        rw [if_neg hi, hT', if_neg (by omega)]
  intro i
  rw [heq, keyL]

def kill (C : Circuit) (q : ℕ) : Circuit := ⟨PEqualNP.NotPremium.replaceByConst C.gates q false, C.output⟩

lemma kill_len (C : Circuit) (q : ℕ) : (kill C q).gates.length = C.gates.length := by
  simp [kill, PEqualNP.NotPremium.replaceByConst]

lemma kill_mono (C : Circuit) (q : ℕ) (hC : Monotone2 C) : Monotone2 (kill C q) := by
  intro g hg
  rcases List.mem_or_eq_of_mem_set hg with h | h
  · exact hC g h
  · subst h; simp [PEqualNP.NotPremium.constGate]

lemma kill_get (C : Circuit) (q j : ℕ) (hj : j < (kill C q).gates.length) :
    (kill C q).gates[j] = if q = j then PEqualNP.NotPremium.constGate false
      else C.gates[j]'(by rw [kill_len] at hj; exact hj) := by
  simp [kill, PEqualNP.NotPremium.replaceByConst, List.getElem_set]

lemma gv_const (W : List Bool) (k : ℕ) : gv (PEqualNP.NotPremium.constGate false) W k = false := by
  simp [gv, PEqualNP.NotPremium.constGate, GateOp.eval]

lemma kill_le (C : Circuit) (q : ℕ) (hC : Monotone2 C) (X : List Bool) :
    ∀ i, (wr (kill C q).gates X).getD i false ≤ (wr C.gates X).getD i false := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have hl := kill_len C q
    rcases Nat.lt_or_ge i X.length with h | h
    · rw [wr_input _ _ _ h, wr_input _ _ _ h]
    · rcases Nat.lt_or_ge i (X.length + C.gates.length) with h2 | h2
      · obtain ⟨j, rfl⟩ : ∃ j, i = X.length + j := ⟨i - X.length, by omega⟩
        rw [wr_gate _ _ _ (by omega), wr_gate _ _ _ (by omega), kill_get]
        split_ifs with hqj
        · rw [gv_const]; exact Bool.false_le _
        · have hm := hC _ (List.getElem_mem (by omega : j < C.gates.length))
          have hop : (C.gates[j]).op = GateOp.and ∨ (C.gates[j]).op = GateOp.or := by
            simpa using hm.1
          exact gv_mono _ hop _ _ _ (fun i' _ hi' => ih i' hi')
      · rw [getD_ge _ _ (by rw [wr_length]; omega), getD_ge _ _ (by rw [wr_length]; omega)]

lemma kill_q (C : Circuit) (q : ℕ) (hq : q < C.gates.length) (X : List Bool) :
    (wr (kill C q).gates X).getD (X.length + q) false = false := by
  rw [wr_gate _ _ _ (by rw [kill_len]; exact hq), kill_get, if_pos rfl, gv_const]

lemma kill_eq (C : Circuit) (q : ℕ) (X : List Bool)
    (hnu : ∀ c (hc : c < C.gates.length), q < c → X.length + q ∉ (C.gates[c]).inputs) :
    ∀ i, i ≠ X.length + q → (wr (kill C q).gates X).getD i false = (wr C.gates X).getD i false := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hiq
    have hl := kill_len C q
    rcases Nat.lt_or_ge i X.length with h | h
    · rw [wr_input _ _ _ h, wr_input _ _ _ h]
    · rcases Nat.lt_or_ge i (X.length + C.gates.length) with h2 | h2
      · obtain ⟨j, rfl⟩ : ∃ j, i = X.length + j := ⟨i - X.length, by omega⟩
        rw [wr_gate _ _ _ (by omega), wr_gate _ _ _ (by omega), kill_get, if_neg (by omega)]
        apply gv_congr
        intro i' hm hi'
        apply ih i' hi'
        rintro rfl
        exact hnu j (by omega) (by omega) hm
      · rw [getD_ge _ _ (by rw [wr_length]; omega), getD_ge _ _ (by rw [wr_length]; omega)]

lemma gate_dead (g : Gate) (hop : g.op = GateOp.and ∨ g.op = GateOp.or) (hl : g.inputs.length ≤ 2)
    (N k : ℕ) (hN : N ∈ g.inputs) (hk : k ≤ N) :
    ∃ t, ∀ W : List Bool, gv g W k = if t < k then W.getD t false else false := by
  obtain ⟨op, ins⟩ := g
  simp only at hop hl hN
  rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · simp at hN
  · simp at hN
    subst hN
    refine ⟨k, fun W => ?_⟩
    rcases hop with rfl | rfl <;> simp [gv, GateOp.eval] <;> omega
  · simp at hN
    rcases hop with rfl | rfl
    · refine ⟨k, fun W => ?_⟩
      rcases hN with rfl | rfl <;> simp [gv, GateOp.eval] <;> intro h <;> omega
    · rcases hN with rfl | rfl
      · refine ⟨b, fun W => ?_⟩
        simp [gv, GateOp.eval]; intro h; omega
      · refine ⟨a, fun W => ?_⟩
        simp [gv, GateOp.eval]; intro h; omega
  · simp at hl

lemma cf_eq (n : ℕ) (C : Circuit) (x : Fin n → Bool) :
    circuitFun n C x = (wr C.gates (List.ofFn x)).getD C.output false := rfl

lemma delG_fun (n : ℕ) (C : Circuit) (p t : ℕ) (hp : p < C.gates.length)
    (ht : ∀ x : Fin n → Bool, (wr C.gates (List.ofFn x)).getD (n + p) false =
      if t < n + p then (wr C.gates (List.ofFn x)).getD t false else false) :
    ∀ x, circuitFun n (delG n C p t) x = circuitFun n C x := by
  intro x
  rw [cf_eq, cf_eq]
  exact delG_wires n C p t hp (List.ofFn x) (List.length_ofFn) (ht x) C.output

def subI (v N i : ℕ) : ℕ := if i = v then N else i

def subC (v N : ℕ) (C : Circuit) : Circuit :=
  ⟨C.gates.map (fun g => (⟨g.op, g.inputs.map (subI v N)⟩ : Gate)), subI v N C.output⟩

lemma subC_len (v N : ℕ) (C : Circuit) : (subC v N C).gates.length = C.gates.length := by
  simp [subC]

lemma subC_mono (v N : ℕ) (C : Circuit) (hC : Monotone2 C) : Monotone2 (subC v N C) := by
  intro g hg
  simp only [subC, List.mem_map] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  have := hC g' hg'
  simpa using this

lemma subC_get (v N : ℕ) (C : Circuit) (j : ℕ) (hj : j < (subC v N C).gates.length) :
    (subC v N C).gates[j] = ⟨(C.gates[j]'(by rw [subC_len] at hj; exact hj)).op,
      (C.gates[j]'(by rw [subC_len] at hj; exact hj)).inputs.map (subI v N)⟩ := by
  simp [subC]

lemma subC_wires (n v N : ℕ) (C : Circuit) (hv : v < n) (hN : n + C.gates.length ≤ N)
    (X X' : List Bool) (hX : X.length = n) (hX' : X'.length = n)
    (hxx : ∀ i < n, i ≠ v → X.getD i false = X'.getD i false) (hv' : X'.getD v false = false) :
    ∀ i, i ≠ v → (wr (subC v N C).gates X).getD i false = (wr C.gates X').getD i false := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hiv
    have hl := subC_len v N C
    rcases Nat.lt_or_ge i n with h | h
    · rw [wr_input _ _ _ (by omega), wr_input _ _ _ (by omega)]
      exact hxx i h hiv
    · rcases Nat.lt_or_ge i (n + C.gates.length) with h2 | h2
      · obtain ⟨j, rfl⟩ : ∃ j, i = n + j := ⟨i - n, by omega⟩
        have e1 := wr_gate (subC v N C).gates X j (by omega)
        have e2 := wr_gate C.gates X' j (by omega)
        rw [hX] at e1
        rw [hX'] at e2
        rw [e1, e2, subC_get]
        unfold gv
        simp only [List.map_map]
        congr 1
        apply List.map_congr_left
        intro a ha
        simp only [Function.comp]
        by_cases hav : a = v
        · subst hav
          have e : subI a N a = N := by simp [subI]
          rw [e, if_neg (by omega), if_pos (by omega), wr_input _ _ _ (by omega), hv']
        · have e : subI v N a = a := by simp [subI, hav]
          rw [e]
          split_ifs with hk
          · exact ih a (by omega) hav
          · rfl
      · rw [getD_ge _ _ (by rw [wr_length]; omega), getD_ge _ _ (by rw [wr_length]; omega)]

lemma ofFn_getD {n : ℕ} (x : Fin n → Bool) (i : ℕ) (h : i < n) :
    (List.ofFn x).getD i false = x ⟨i, h⟩ := by
  simp [List.getD_eq_getElem?_getD, h]

lemma subC_fun (n : ℕ) (C : Circuit) (v : Fin n) (N : ℕ) (hN : n + C.gates.length ≤ N) :
    ∀ x, circuitFun n (subC v.val N C) x = circuitFun n C (Function.update x v false) := by
  intro x
  rw [cf_eq, cf_eq]
  have hvn := v.isLt
  have hv' : (List.ofFn (Function.update x v false)).getD v.val false = false := by
    rw [ofFn_getD _ _ hvn]; simp
  show (wr (subC v.val N C).gates (List.ofFn x)).getD (subI v.val N C.output) false = _
  unfold subI
  split_ifs with ho
  · rw [getD_ge _ _ (by rw [wr_length, subC_len, List.length_ofFn]; omega), ho,
      wr_input _ _ _ (by rw [List.length_ofFn]; omega), hv']
  · apply subC_wires n v.val N C hvn hN _ _ List.length_ofFn List.length_ofFn _ hv' _ ho
    intro i hi hiv
    rw [ofFn_getD _ _ hi, ofFn_getD _ _ hi, Function.update_of_ne]
    intro h
    apply hiv
    rw [← h]

lemma subC_self (v N : ℕ) (C : Circuit) (hg : ∀ g ∈ C.gates, v ∉ g.inputs) (ho : C.output ≠ v) :
    subC v N C = C := by
  obtain ⟨gs, o⟩ := C
  simp only [subC, subI, if_neg ho]
  congr 1
  conv_rhs => rw [← List.map_id gs]
  apply List.map_congr_left
  intro g hgm
  obtain ⟨op, ins⟩ := g
  simp only [id]
  congr 1
  conv_rhs => rw [← List.map_id ins]
  apply List.map_congr_left
  intro i hi
  have : i ≠ v := by
    rintro rfl
    exact hg _ hgm hi
  simp [subI, this]

lemma del_one (n : ℕ) (C : Circuit) (hC : Monotone2 C) (p : ℕ) (hp : p < C.gates.length)
    (N : ℕ) (hN : N ∈ (C.gates[p]).inputs) (hk : n + p ≤ N) :
    ∃ D : Circuit, Monotone2 D ∧ D.size + 1 = C.size ∧ circuitFun n D = circuitFun n C := by
  have hm := hC _ (List.getElem_mem hp)
  have hop : (C.gates[p]).op = GateOp.and ∨ (C.gates[p]).op = GateOp.or := by simpa using hm.1
  obtain ⟨t, ht⟩ := gate_dead _ hop hm.2 N (n + p) hN hk
  refine ⟨delG n C p t, delG_mono _ _ _ _ hC, ?_, funext (delG_fun n C p t hp ?_)⟩
  · show (delG n C p t).gates.length + 1 = C.gates.length
    rw [delG_len _ _ _ _ hp]; omega
  · intro x
    have := wr_gate C.gates (List.ofFn x) p hp
    rw [List.length_ofFn] at this
    rw [this, ht]

lemma needs_v (n : ℕ) (f2 : (Fin n → Bool) → Bool) (v : Fin n)
    (h2 : ∃ x, f2 x ≠ f2 (Function.update x v false)) (h3 : ∃ x, x v = true ∧ f2 x = false)
    (D : Circuit) (hD : circuitFun n D = f2) : ∃ g ∈ D.gates, v.val ∈ g.inputs := by
  by_contra hno
  push_neg at hno
  by_cases ho : D.output = v.val
  · obtain ⟨x, hx1, hx2⟩ := h3
    have : circuitFun n D x = true := by
      rw [cf_eq, ho, wr_input _ _ _ (by rw [List.length_ofFn]; exact v.isLt), ofFn_getD _ _ v.isLt]
      exact hx1
    rw [hD, hx2] at this
    exact Bool.false_ne_true this
  · obtain ⟨x, hx⟩ := h2
    have := subC_fun n D v (n + D.gates.length) le_rfl x
    rw [subC_self _ _ _ hno ho, hD] at this
    exact hx this

lemma two_of_filter {α : Type} (P : α → Bool) :
    ∀ (l : List α) (g1 g2 : α) (r : List α), l.filter P = g1 :: g2 :: r →
      ∃ p q, ∃ (hpq : p < q) (hq : q < l.length), P (l[p]) = true ∧ P (l[q]) = true := by
  intro l
  induction l with
  | nil => intro g1 g2 r h; simp at h
  | cons a l ih =>
    intro g1 g2 r h
    by_cases hPa : P a = true
    · rw [List.filter_cons_of_pos hPa] at h
      simp only [List.cons.injEq] at h
      have hm : g2 ∈ l.filter P := by rw [h.2]; simp
      rw [List.mem_filter] at hm
      obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hm.1
      exact ⟨0, q + 1, by omega, by simp; omega, by simpa using hPa, by simpa using hm.2⟩
    · rw [List.filter_cons_of_neg hPa] at h
      obtain ⟨p, q, hpq, hq, h1, h2⟩ := ih g1 g2 r h
      exact ⟨p + 1, q + 1, by omega, by simp; omega, by simpa using h1, by simpa using h2⟩

lemma filter_two {α : Type} (P : α → Bool) :
    ∀ (l : List α) (p q : ℕ) (hpq : p < q) (hq : q < l.length), P (l[p]) = true → P (l[q]) = true →
      2 ≤ (l.filter P).length := by
  intro l
  induction l with
  | nil => intro p q _ hq; simp at hq
  | cons a l ih =>
    intro p q hpq hq h1 h2
    rcases p with _ | p
    · simp at h1
      rw [List.filter_cons_of_pos h1, List.length_cons]
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      simp at h2 hq
      have : l[q'] ∈ l.filter P := List.mem_filter.mpr ⟨List.getElem_mem _, h2⟩
      have := List.length_pos_of_mem this
      omega
    · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      simp at h1 h2 hq
      have := ih p q' (by omega) hq h1 h2
      by_cases hPa : P a = true
      · rw [List.filter_cons_of_pos hPa, List.length_cons]; omega
      · rw [List.filter_cons_of_neg hPa]; exact this

lemma lower (n : ℕ) (f2 f3 : (Fin n → Bool) → Bool) (v : Fin n)
    (h1 : ∀ x, f2 (Function.update x v false) = f3 x)
    (h2 : ∃ x, f2 x ≠ f2 (Function.update x v false)) (h3 : ∃ x, x v = true ∧ f2 x = false)
    (s : ℕ) (hmin : ∀ D, Monotone2 D → circuitFun n D = f3 → s ≤ D.size)
    (D : Circuit) (hD : Monotone2 D) (hDf : circuitFun n D = f2) : s + 1 ≤ D.size := by
  obtain ⟨g, hg, hv⟩ := needs_v n f2 v h2 h3 D hDf
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hg
  have hp' : p < (subC v.val (n + D.gates.length) D).gates.length := by rw [subC_len]; exact hp
  obtain ⟨D', hD'm, hD's, hD'f⟩ := del_one n (subC v.val (n + D.gates.length) D) (subC_mono _ _ _ hD)
    p hp' (n + D.gates.length) (by
      rw [subC_get]
      simp only [List.mem_map]
      exact ⟨v.val, hv, by simp [subI]⟩) (by omega)
  have : circuitFun n D' = f3 := by
    rw [hD'f]
    funext x
    rw [subC_fun n D v _ le_rfl, hDf, h1]
  have := hmin D' hD'm this
  have e : (subC v.val (n + D.gates.length) D).size = D.size := subC_len _ _ _
  omega

lemma core (n : ℕ) (f2 f3 : (Fin n → Bool) → Bool) (v : Fin n)
    (h1 : ∀ x, f2 (Function.update x v false) = f3 x)
    (h2 : ∃ x, f2 x ≠ f2 (Function.update x v false)) (h3 : ∃ x, x v = true ∧ f2 x = false)
    (h4 : ∃ x, f3 x = true)
    (s : ℕ) (hmin : ∀ D, Monotone2 D → circuitFun n D = f3 → s ≤ D.size)
    (E : Circuit) (hEm : Monotone2 E) (hEf : circuitFun n E = f2) (hEs : E.size < s + 2) :
    IsMinimalMonoCircuit n E ∧ E.size = s + 1 ∧
      List.map Gate.op (List.filter (fun (g : Gate) => decide (v.val ∈ g.inputs)) E.gates) =
        [GateOp.or] := by
  have hlow := lower n f2 f3 v h1 h2 h3 s hmin
  have hl := hlow E hEm hEf
  have hsz : E.size = s + 1 := by omega
  refine ⟨⟨hEm, fun D hD hDf => by have := hlow D hD (hDf.trans hEf); omega⟩, hsz, ?_⟩
  have hS : E.gates.length = s + 1 := hsz
  set S := E.gates.length with hSdef
  set N := n + S with hN
  set E0 := subC v.val N E with hE0
  have hE0l : E0.gates.length = S := subC_len _ _ _
  have hE0m : Monotone2 E0 := subC_mono _ _ _ hEm
  have hE0f : circuitFun n E0 = f3 := by
    funext x; rw [hE0, subC_fun n E v N le_rfl, hEf, h1]
  have hvn := v.isLt
  have hE0g : ∀ j (hj : j < E0.gates.length), E0.gates[j] = ⟨(E.gates[j]'(by omega)).op,
      (E.gates[j]'(by omega)).inputs.map (subI v.val N)⟩ := fun j hj => subC_get v.val N E j hj
  have memN : ∀ j (hj : j < S), v.val ∈ (E.gates[j]).inputs →
      N ∈ (E0.gates[j]'(by omega)).inputs := by
    intro j hj hv
    rw [hE0g j (by omega)]
    simp only [List.mem_map]
    exact ⟨v.val, hv, by simp [subI]⟩

  have finish : ∀ D : Circuit, Monotone2 D → circuitFun n D = f3 → D.size + 2 ≤ S → False := by
    intro D hD hDf hDs
    have := hmin D hD hDf
    omega
  set P := fun (g : Gate) => decide (v.val ∈ g.inputs) with hP
  match hF : E.gates.filter P with
  | [] =>
    exfalso
    obtain ⟨g, hg, hv⟩ := needs_v n f2 v h2 h3 E hEf
    have : g ∈ E.gates.filter P := List.mem_filter.mpr ⟨hg, by simp [hP, hv]⟩
    rw [hF] at this
    simp at this
  | g1 :: g2 :: r =>
    exfalso
    obtain ⟨p, q, hpq, hq, hpP, hqP⟩ := two_of_filter P E.gates g1 g2 r hF
    simp only [hP, decide_eq_true_eq] at hpP hqP
    have hq0 : q < E0.gates.length := by omega
    have hm := hE0m _ (List.getElem_mem hq0)
    have hop : (E0.gates[q]).op = GateOp.and ∨ (E0.gates[q]).op = GateOp.or := by simpa using hm.1
    obtain ⟨t, ht⟩ := gate_dead _ hop hm.2 N (n + q) (memN q hq hqP) (by omega)
    set D1 := delG n E0 q t with hD1
    have hD1f : ∀ x, circuitFun n D1 x = circuitFun n E0 x := by
      apply delG_fun n E0 q t hq0
      intro x
      have := wr_gate E0.gates (List.ofFn x) q hq0
      rw [List.length_ofFn] at this
      rw [this, ht]
    have hD1l : D1.gates.length = S - 1 := by rw [hD1, delG_len _ _ _ _ hq0, hE0l]
    have hp1 : p < D1.gates.length := by omega
    have hg' : D1.gates[p] = mapG n E0.gates.length q t p (E0.gates[p]'(by omega)) := by
      refine (delG_get n E0 q t p hp1).trans ?_
      have e : (if p < q then p else p + 1) = p := by simp [hpq]
      simp only [e]
    have hNin : n + S ∈ (D1.gates[p]).inputs := by
      rw [hg']
      simp only [mapG, List.mem_map]
      refine ⟨N, memN p (by omega) hpP, ?_⟩
      simp [tau, hE0l, hN]
      omega
    obtain ⟨D2, hD2m, hD2s, hD2f⟩ := del_one n D1 (delG_mono _ _ _ _ hE0m) p hp1 (n + S) hNin
      (by omega)
    apply finish D2 hD2m (by rw [hD2f, funext hD1f, hE0f])
    show D2.size + 2 ≤ S
    have : D1.size = S - 1 := hD1l
    omega
  | [g] =>
    have hgm : g ∈ E.gates.filter P := by rw [hF]; simp
    rw [List.mem_filter] at hgm
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hgm.1
    have hpv : v.val ∈ (E.gates[p]).inputs := by simpa [hP] using hgm.2
    have huniq : ∀ j (hj : j < S), j ≠ p → v.val ∉ (E.gates[j]).inputs := by
      intro j hj hjp hjv
      have hjP : P (E.gates[j]) = true := by simp [hP, hjv]
      have hpP : P (E.gates[p]) = true := hgm.2
      rcases Nat.lt_or_gt_of_ne hjp with h | h
      · have := filter_two P E.gates j p h hp hjP hpP
        rw [hF] at this; simp at this
      · have := filter_two P E.gates p j h hj hpP hjP
        rw [hF] at this; simp at this
    have hmE := hEm _ (List.getElem_mem hp)
    have hop : (E.gates[p]).op = GateOp.and ∨ (E.gates[p]).op = GateOp.or := by simpa using hmE.1
    rcases hop with hand | hor
    · exfalso
      have hp0 : p < E0.gates.length := by omega
      have hz : ∀ x : Fin n → Bool, (wr E0.gates (List.ofFn x)).getD (n + p) false = false := by
        intro x
        have := wr_gate E0.gates (List.ofFn x) p hp0
        rw [List.length_ofFn] at this
        rw [this]
        have hN0 := memN p hp hpv
        have e0 : E0.gates[p] = ⟨GateOp.and, (E.gates[p]).inputs.map (subI v.val N)⟩ := by
          rw [hE0g p hp0, hand]
        rw [e0] at hN0 ⊢
        simp only [gv, GateOp.eval, List.all_eq_false]
        refine ⟨false, ?_, by simp⟩
        rw [List.mem_map]
        refine ⟨N, hN0, ?_⟩
        simp only [ite_eq_right_iff]
        intro h; omega
      by_cases hc : ∃ c, ∃ hc : c < S, p < c ∧ n + p ∈ (E.gates[c]).inputs
      · obtain ⟨c, hc, hpc, hin⟩ := hc
        set D1 := delG n E0 p (n + S) with hD1
        have hD1f : ∀ x, circuitFun n D1 x = circuitFun n E0 x := by
          apply delG_fun n E0 p (n + S) hp0
          intro x
          rw [hz, if_neg (by omega)]
        have hD1l : D1.gates.length = S - 1 := by rw [hD1, delG_len _ _ _ _ hp0, hE0l]
        have hc1 : c - 1 < D1.gates.length := by omega
        have hg' : D1.gates[c - 1] = mapG n E0.gates.length p (n + S) c (E0.gates[c]'(by omega)) := by
          refine (delG_get n E0 p (n + S) (c - 1) hc1).trans ?_
          have e : (if c - 1 < p then c - 1 else c - 1 + 1) = c := by split_ifs <;> omega
          simp only [e]
        have hNin : n + S ∈ (D1.gates[c - 1]).inputs := by
          rw [hg']
          simp only [mapG, List.mem_map]
          refine ⟨n + p, ?_, ?_⟩
          · rw [hE0g c (by omega)]
            simp only [List.mem_map]
            exact ⟨n + p, hin, by simp [subI]; omega⟩
          · simp [tau, sig, hE0l]
            all_goals omega
        obtain ⟨D2, hD2m, hD2s, hD2f⟩ := del_one n D1 (delG_mono _ _ _ _ hE0m) (c - 1) hc1 (n + S)
          hNin (by omega)
        apply finish D2 hD2m (by rw [hD2f, funext hD1f, hE0f])
        show D2.size + 2 ≤ S
        have : D1.size = S - 1 := hD1l
        omega
      · simp only [not_exists, not_and] at hc
        by_cases ho : E.output = n + p
        · obtain ⟨x, hx⟩ := h4
          have : circuitFun n E0 x = false := by
            rw [cf_eq]
            have : E0.output = n + p := by
              show subI v.val N E.output = n + p
              simp [subI, ho]; omega
            rw [this, hz]
          rw [hE0f, hx] at this
          simp at this
        · set K := kill E p with hK
          have hKf : circuitFun n K = f2 := by
            rw [← hEf]
            funext x
            rw [cf_eq, cf_eq]
            have := kill_eq E p (List.ofFn x) (fun c hc' hpc => by
              rw [List.length_ofFn]; exact hc c hc' hpc) E.output (by rw [List.length_ofFn]; exact ho)
            exact this
          obtain ⟨g, hg, hv⟩ := needs_v n f2 v h2 h3 K hKf
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
          rw [kill_get] at hv
          split_ifs at hv with hpj
          · simp [PEqualNP.NotPremium.constGate] at hv
          · rw [kill_len] at hj
            exact huniq j hj (Ne.symm hpj) hv
    · simp [hor]

lemma gF {n : ℕ} (K : SimpleGraph (Fin n)) [DecidableRel K.Adj] (x : Fin n → Bool) :
    NestedCover.graphFun K ∅ x = true ↔ ∃ a b, K.Adj a b ∧ x a = true ∧ x b = true := by
  simp [NestedCover.graphFun]

lemma graph_facts {n : ℕ} (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (z u : Fin n) (hdeg : G.degree z = 1) (hadj : G.Adj z u) (hH : H = G.deleteEdges {s(z, u)})
    (hedge : ∃ a b, H.Adj a b) :
    (∀ x, NestedCover.graphFun G ∅ (Function.update x z false) = NestedCover.graphFun H ∅ x) ∧
    (∃ x, NestedCover.graphFun G ∅ x ≠ NestedCover.graphFun G ∅ (Function.update x z false)) ∧
    (∃ x : Fin n → Bool, x z = true ∧ NestedCover.graphFun G ∅ x = false) ∧
    (∃ x, NestedCover.graphFun H ∅ x = true) := by
  have hnb : ∀ w, G.Adj z w → w = u := by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hdeg
    intro w hw
    have h1 : w ∈ G.neighborFinset z := (G.mem_neighborFinset z w).mpr hw
    have h2 : u ∈ G.neighborFinset z := (G.mem_neighborFinset z u).mpr hadj
    rw [ha, Finset.mem_singleton] at h1 h2
    rw [h1, h2]
  have hHadj : ∀ a b, H.Adj a b ↔ G.Adj a b ∧ ¬ s(a, b) = s(z, u) := by
    intro a b
    subst hH
    simp
  have h1 : ∀ x, NestedCover.graphFun G ∅ (Function.update x z false) =
      NestedCover.graphFun H ∅ x := by
    intro x
    rw [Bool.eq_iff_iff, gF, gF]
    constructor
    · rintro ⟨a, b, hab, ha, hb⟩
      have haz : a ≠ z := by rintro rfl; simp at ha
      have hbz : b ≠ z := by rintro rfl; simp at hb
      rw [Function.update_of_ne haz] at ha
      rw [Function.update_of_ne hbz] at hb
      refine ⟨a, b, (hHadj a b).mpr ⟨hab, ?_⟩, ha, hb⟩
      intro he
      rcases Sym2.eq_iff.mp he with ⟨h, _⟩ | ⟨_, h⟩
      · exact haz h
      · exact hbz h
    · rintro ⟨a, b, hab, ha, hb⟩
      rw [hHadj] at hab
      have haz : a ≠ z := by
        rintro rfl
        exact hab.2 (by rw [hnb b hab.1])
      have hbz : b ≠ z := by
        rintro rfl
        have := hnb a hab.1.symm
        subst this
        exact hab.2 Sym2.eq_swap
      exact ⟨a, b, hab.1, by rw [Function.update_of_ne haz]; exact ha,
        by rw [Function.update_of_ne hbz]; exact hb⟩
  refine ⟨h1, ?_, ?_, ?_⟩
  · refine ⟨fun i => decide (i = z ∨ i = u), ?_⟩
    rw [h1]
    have e1 : NestedCover.graphFun G ∅ (fun i => decide (i = z ∨ i = u)) = true :=
      (gF _ _).mpr ⟨z, u, hadj, by simp, by simp⟩
    have e2 : NestedCover.graphFun H ∅ (fun i => decide (i = z ∨ i = u)) = false := by
      rw [← Bool.not_eq_true, gF]
      rintro ⟨a, b, hab, ha, hb⟩
      rw [hHadj] at hab
      simp only [decide_eq_true_eq] at ha hb
      apply hab.2
      have hne := hab.1.ne
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hne
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hne
    rw [e1, e2]; simp
  · refine ⟨fun i => decide (i = z), by simp, ?_⟩
    rw [← Bool.not_eq_true, gF]
    rintro ⟨a, b, hab, ha, hb⟩
    simp only [decide_eq_true_eq] at ha hb
    subst ha hb
    exact hab.ne rfl
  · obtain ⟨a, b, hab⟩ := hedge
    exact ⟨fun i => decide (i = a ∨ i = b), (gF _ _).mpr ⟨a, b, hab, by simp, by simp⟩⟩

end PEqualNP.Outside.L_meta_6549

theorem PEqualNP.Outside.L_meta_6549 :
∀ (x1 : ℕ) (x2 x3 : SimpleGraph (Fin x1)) [x4 : DecidableRel x2.Adj] [x5 : DecidableRel x3.Adj] (x6 x7 : Fin x1), x2.degree x6 = (1 : ℕ) → x2.Adj x6 x7 → x3 = x2.deleteEdges {s(x6, x7)} → (∃ (x11 : Fin x1) (x12 : Fin x1), x3.Adj x11 x12) → ∀ (x12 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.IsMinimalMonoCircuit x1 x12 → PEqualNP.MetaComplexity.circuitFun x1 x12 = PEqualNP.MetaComplexity.NestedCover.graphFun x3 ∅ → (∃ (x15 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 x15 ∧ PEqualNP.MetaComplexity.circuitFun x1 x15 = PEqualNP.MetaComplexity.NestedCover.graphFun x2 ∅ ∧ x15.size < x12.size + (2 : ℕ)) → ∃ (x16 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.IsMinimalMonoCircuit x1 x16 ∧ PEqualNP.MetaComplexity.circuitFun x1 x16 = PEqualNP.MetaComplexity.NestedCover.graphFun x2 ∅ ∧ x16.size = x12.size + (1 : ℕ) ∧ List.map PEqualNP.CircuitLowerBounds.Gate.op (List.filter (fun (x17 : PEqualNP.CircuitLowerBounds.Gate) => Decidable.decide (↑x6 ∈ x17.inputs)) x16.gates) = [PEqualNP.CircuitLowerBounds.GateOp.or] := by
  intro n G H iG iH z u hdeg hadj hH hedge M hM hMf hE
  obtain ⟨E, hEm, hEf, hEs⟩ := hE
  have hmin : ∀ D, PEqualNP.MetaComplexity.Monotone2 D →
      PEqualNP.MetaComplexity.circuitFun n D = PEqualNP.MetaComplexity.NestedCover.graphFun H ∅ →
      M.size ≤ D.size := fun D hD hDf => hM.2 D hD (hDf.trans hMf.symm)
  obtain ⟨h1, h2, h3, h4⟩ := PEqualNP.Outside.L_meta_6549.graph_facts G H z u hdeg hadj hH hedge
  obtain ⟨a, b, c⟩ := PEqualNP.Outside.L_meta_6549.core n _ _ z h1 h2 h3 h4 M.size hmin E hEm hEf hEs
  exact ⟨E, a, hEf, b, c⟩
