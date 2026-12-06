import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_6520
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


def SS {α : Type} (n : ℕ) (P : Finset α) (inp : α → Fin n → Bool) (C : Circuit) : Finset α :=
  {a ∈ P | circuitFun n C (inp a) = true}

lemma cf_eq (n : ℕ) (C : Circuit) (x : Fin n → Bool) :
    circuitFun n C x = (wr C.gates (List.ofFn x)).getD C.output false := rfl

lemma SS_sub {α : Type} (n : ℕ) (P : Finset α) (inp : α → Fin n → Bool) (C D : Circuit)
    (h : ∀ x, circuitFun n D x ≤ circuitFun n C x) : SS n P inp D ⊆ SS n P inp C := by
  intro a ha
  simp only [SS, Finset.mem_filter] at ha ⊢
  refine ⟨ha.1, ?_⟩
  have := h (inp a)
  rw [ha.2] at this
  exact Bool.eq_true_of_true_le this

lemma SS_eq {α : Type} (n : ℕ) (P : Finset α) (inp : α → Fin n → Bool) (C D : Circuit)
    (h : ∀ x, circuitFun n D x = circuitFun n C x) : SS n P inp D = SS n P inp C := by
  simp only [SS, h]

lemma delG_fun (n : ℕ) (C : Circuit) (p t : ℕ) (hp : p < C.gates.length)
    (ht : ∀ x : Fin n → Bool, (wr C.gates (List.ofFn x)).getD (n + p) false =
      if t < n + p then (wr C.gates (List.ofFn x)).getD t false else false) :
    ∀ x, circuitFun n (delG n C p t) x = circuitFun n C x := by
  intro x
  rw [cf_eq, cf_eq]
  exact delG_wires n C p t hp (List.ofFn x) (List.length_ofFn) (ht x) C.output

lemma step {α : Type} [DecidableEq α] (n : ℕ) (P : Finset α) (inp : α → Fin n → Bool) (C : Circuit)
    (hC : Monotone2 C) (q : ℕ) (hq : q < C.size) (h2 : 2 ≤ (SS n P inp C).card)
    (hd : (SS n P inp C \ SS n P inp (kill C q)).card ≤ 1) :
    ∃ C', Monotone2 C' ∧ (∀ x, circuitFun n C' x ≤ circuitFun n C x) ∧ C'.size < C.size ∧
      2 * (SS n P inp C).card + C'.size ≤ 2 * (SS n P inp C').card + C.size := by
  set s := C.gates.length with hs
  have hqs : q < s := hq
  have hsz : C.size = s := rfl
  set K := kill C q with hK
  have hKl : K.gates.length = s := kill_len C q
  have hKle : ∀ x, circuitFun n K x ≤ circuitFun n C x := fun x => by
    rw [cf_eq, cf_eq]; exact kill_le C q hC _ _
  have hsub := SS_sub n P inp C K hKle
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  have hKq : ∀ x : Fin n → Bool, (wr K.gates (List.ofFn x)).getD (n + q) false = false := by
    intro x
    have := kill_q C q hqs (List.ofFn x)
    rwa [List.length_ofFn] at this
  set K1 := delG n K q (n + s) with hK1
  have hK1f : ∀ x, circuitFun n K1 x = circuitFun n K x :=
    delG_fun n K q (n + s) (by omega) (fun x => by rw [hKq, if_neg (by omega)])
  have hK1l : K1.gates.length = s - 1 := by rw [hK1, delG_len _ _ _ _ (by omega), hKl]
  have hK1m : Monotone2 K1 := delG_mono _ _ _ _ (kill_mono C q hC)
  have hSK1 := SS_eq n P inp K K1 hK1f
  rcases Nat.lt_or_ge (SS n P inp C \ SS n P inp K).card 1 with hd0 | hd1
  · refine ⟨K1, hK1m, fun x => (hK1f x).symm ▸ hKle x, ?_, ?_⟩
    · show K1.gates.length < s; omega
    · show _ + K1.gates.length ≤ _ + s
      rw [hSK1]; omega
  · have hd1' : (SS n P inp C \ SS n P inp K).card = 1 := by omega
    by_cases hu : ∃ c, ∃ hc : c < s, q < c ∧ n + q ∈ (C.gates[c]).inputs
    · obtain ⟨c, hc, hqc, hin⟩ := hu
      have hc1 : c - 1 < K1.gates.length := by omega
      have hg' : K1.gates[c - 1] = mapG n K.gates.length q (n + s) c (C.gates[c]) := by
        refine (delG_get n K q (n + s) (c - 1) hc1).trans ?_
        have e : (if c - 1 < q then c - 1 else c - 1 + 1) = c := by split_ifs <;> omega
        simp only [e]
        congr 1
        rw [kill_get, if_neg (by omega)]
      have hmc := hC _ (List.getElem_mem hc)
      have hop : (K1.gates[c - 1]).op = GateOp.and ∨ (K1.gates[c - 1]).op = GateOp.or := by
        rw [hg']; simpa [mapG] using hmc.1
      have hlen : (K1.gates[c - 1]).inputs.length ≤ 2 := by
        rw [hg']; simpa [mapG] using hmc.2
      have hN : n + s ∈ (K1.gates[c - 1]).inputs := by
        rw [hg']
        simp only [mapG, List.mem_map]
        refine ⟨n + q, hin, ?_⟩
        simp [tau, sig, hKl]
      obtain ⟨t2, ht2⟩ := gate_dead _ hop hlen (n + s) (n + (c - 1)) hN (by omega)
      set D := delG n K1 (c - 1) t2 with hD
      have hDf : ∀ x, circuitFun n D x = circuitFun n K1 x := by
        apply delG_fun n K1 (c - 1) t2 hc1
        intro x
        have := wr_gate K1.gates (List.ofFn x) (c - 1) hc1
        rw [List.length_ofFn] at this
        rw [this, ht2]
      have hDl : D.gates.length = s - 2 := by rw [hD, delG_len _ _ _ _ hc1, hK1l]; omega
      have hSD := SS_eq n P inp K1 D hDf
      refine ⟨D, delG_mono _ _ _ _ hK1m, fun x => by rw [hDf, hK1f]; exact hKle x, ?_, ?_⟩
      · show D.gates.length < s; omega
      · show _ + D.gates.length ≤ _ + s
        rw [hSD, hSK1]; omega
    · simp only [not_exists, not_and] at hu
      by_cases ho : C.output = n + q
      · have hK0 : SS n P inp K = ∅ := by
          ext a
          simp only [SS, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro _
          rw [cf_eq]
          show ¬ (wr K.gates (List.ofFn (inp a))).getD C.output false = true
          rw [ho, hKq]; simp
        rw [hK0, Finset.sdiff_empty] at hd1'
        omega
      · have hKC : ∀ x, circuitFun n K x = circuitFun n C x := by
          intro x
          rw [cf_eq, cf_eq]
          have := kill_eq C q (List.ofFn x) (fun c hc hqc => by
            rw [List.length_ofFn]; exact hu c hc hqc) C.output (by rw [List.length_ofFn]; exact ho)
          exact this
        have hSKC := SS_eq n P inp C K hKC
        rw [hSKC, Finset.sdiff_self, Finset.card_empty] at hd1'
        omega


theorem main {α : Type} [DecidableEq α] (n : ℕ) (P : Finset α) (inp : α → Fin n → Bool) :
    ∀ m (C : Circuit), C.size = m → Monotone2 C → ∃ D : Circuit, Monotone2 D ∧
      circuitFun n D ≤ circuitFun n C ∧ D.size ≤ C.size ∧
      2 * (SS n P inp C).card + D.size ≤ 2 * (SS n P inp D).card + C.size ∧
      ((SS n P inp D).card ≤ 1 ∨ ∀ q < D.size,
        2 ≤ (SS n P inp D \ SS n P inp (kill D q)).card) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro C hm hC
    by_cases hg : (SS n P inp C).card ≤ 1 ∨ ∀ q < C.size, 2 ≤ (SS n P inp C \ SS n P inp (kill C q)).card
    · exact ⟨C, hC, le_refl _, le_refl _, le_refl _, hg⟩
    · simp only [not_or, not_forall, not_le] at hg
      obtain ⟨h2, q, hq, hd⟩ := hg
      obtain ⟨C', hC'm, hC'f, hC's, hC'c⟩ := step n P inp C hC q hq (by omega) (by omega)
      obtain ⟨D, hDm, hDf, hDs, hDc, hDg⟩ := ih C'.size (by omega) C' rfl hC'm
      refine ⟨D, hDm, fun x => le_trans (hDf x) (hC'f x), by omega, by omega, hDg⟩

end PEqualNP.Outside.L_meta_6520

theorem PEqualNP.Outside.L_meta_6520 :
∀ (x1 x2 : ℕ) (x3 : Finset (Fin x2 × Fin x2)) (x4 : Fin x2 × Fin x2 → Fin x1 → Bool),   have x5 : PEqualNP.CircuitLowerBounds.Circuit → Finset (Fin x2 × Fin x2) := fun (x5 : PEqualNP.CircuitLowerBounds.Circuit) => {x6 ∈ x3 | PEqualNP.MetaComplexity.circuitFun x1 x5 (x4 x6) = Bool.true};   ∀ (x6 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 x6 → ∃ (x8 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 x8 ∧ PEqualNP.MetaComplexity.circuitFun x1 x8 ≤ PEqualNP.MetaComplexity.circuitFun x1 x6 ∧ x8.size ≤ x6.size ∧ (2 : ℕ) * (x5 x6).card + x8.size ≤ (2 : ℕ) * (x5 x8).card + x6.size ∧ ((x5 x8).card ≤ (1 : ℕ) ∨ ∀ x9 < x8.size, (2 : ℕ) ≤ (x5 x8 \ x5 { gates := PEqualNP.NotPremium.replaceByConst x8.gates x9 Bool.false, output := x8.output : PEqualNP.CircuitLowerBounds.Circuit }).card) := by
  intro x1 x2 x3 x4 x5 x6 hx6
  exact PEqualNP.Outside.L_meta_6520.main x1 x3 x4 _ x6 rfl hx6
