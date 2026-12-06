import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24490

open PEqualNP.CircuitLowerBounds
open Classical

noncomputable def nAnd (C : Circuit) : ℕ :=
  (C.gates.filter (fun g => decide (g.op = GateOp.and ∧ g.inputs.length = 2))).length

noncomputable def nOr (C : Circuit) : ℕ :=
  (C.gates.filter (fun g => decide (g.op = GateOp.or ∧ g.inputs.length = 2))).length

def wiresStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def wiresPrefix (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl wiresStep x

lemma wiresPrefix_length (gs : List Gate) (x : List Bool) :
    (wiresPrefix gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [wiresPrefix]
  | cons g rest ih =>
    simp only [wiresPrefix, List.foldl_cons, List.length_cons]
    change (wiresPrefix rest (wiresStep x g)).length = x.length + (rest.length + 1)
    rw [ih]
    simp only [wiresStep, List.length_append, List.length_singleton]
    omega

lemma wiresPrefix_append (gs1 gs2 : List Gate) (x : List Bool) :
    wiresPrefix (gs1 ++ gs2) x = wiresPrefix gs2 (wiresPrefix gs1 x) := by
  simp [wiresPrefix, List.foldl_append]

lemma wiresPrefix_getD_prefix (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (wiresPrefix gs x).getD i false = x.getD i false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g rest ih =>
    simp only [wiresPrefix, List.foldl_cons]
    have hi' : i < (wiresStep x g).length := by simp [wiresStep]; omega
    change (wiresPrefix rest (wiresStep x g)).getD i false = x.getD i false
    rw [ih (wiresStep x g) hi']
    simp [wiresStep, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma wiresPrefix_getD_gate (gs : List Gate) (x : List Bool) (j : ℕ) (hj : j < gs.length) :
    let g := gs.getD j ⟨GateOp.or, []⟩
    let prev := wiresPrefix (gs.take j) x
    (wiresPrefix gs x).getD (x.length + j) false =
      g.op.eval (g.inputs.map fun i => prev.getD i false) := by
  intro g prev
  have hsplit : gs = gs.take j ++ [g] ++ gs.drop (j + 1) := by
    have h1 : gs.drop j = g :: gs.drop (j + 1) := by
      have hg_eq : g = gs[j] := by
        simp [g, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      rw [hg_eq]
      exact List.drop_eq_getElem_cons hj
    rw [List.append_assoc, List.singleton_append, ← h1, List.take_append_drop]
  conv_lhs => rw [hsplit]
  rw [wiresPrefix_append, wiresPrefix_append]
  have hlen_prev : prev.length = x.length + j := by
    dsimp only [prev]
    rw [wiresPrefix_length, List.length_take, min_eq_left (by omega)]
  have hlen1 : (wiresPrefix [g] prev).length = x.length + j + 1 := by
    rw [wiresPrefix_length, hlen_prev]
    simp
  rw [wiresPrefix_getD_prefix _ _ (x.length + j) (by rw [hlen1]; omega)]
  change (prev ++ [g.op.eval (g.inputs.map fun i => prev.getD i false)]).getD (x.length + j) false =
    g.op.eval (g.inputs.map fun i => prev.getD i false)
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : prev.length ≤ x.length + j),
    hlen_prev]

lemma wiresPrefix_getD_eq_take (gs : List Gate) (x : List Bool) (k i : ℕ)
    (hi : i < x.length + k) (hk : k ≤ gs.length) :
    (wiresPrefix gs x).getD i false = (wiresPrefix (gs.take k) x).getD i false := by
  have hsplit : gs = gs.take k ++ gs.drop k := (List.take_append_drop k gs).symm
  conv_lhs => rw [hsplit]
  rw [wiresPrefix_append]
  have hlen : (wiresPrefix (gs.take k) x).length = x.length + k := by
    rw [wiresPrefix_length, List.length_take, min_eq_left hk]
  exact wiresPrefix_getD_prefix (gs.drop k) (wiresPrefix (gs.take k) x) i (by omega)

lemma circuit_wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresPrefix C.gates x := rfl

def buildGates (m : ℕ) : List Gate :=
  let n := 2 * m + 2
  let pairs : List Gate := (List.range m).map (fun i => ⟨GateOp.and, [i, m + i]⟩)
  let andChain : List Gate := (List.range (m - 1)).map (fun k =>
    if k = 0 then ⟨GateOp.and, [n, n + 1]⟩
    else ⟨GateOp.and, [n + m + (k - 1), n + (k + 1)]⟩)
  let orChain : List Gate := (List.range (m - 1)).map (fun k =>
    if k = 0 then ⟨GateOp.or, [n, n + 1]⟩
    else ⟨GateOp.or, [n + (2 * m - 1) + (k - 1), n + (k + 1)]⟩)
  pairs ++ andChain ++ orChain

def buildCircuit (m : ℕ) : Circuit :=
  ⟨buildGates m, 0⟩

lemma buildCircuit_size (m : ℕ) (hm : 2 ≤ m) : (buildCircuit m).size = 3 * m - 2 := by
  simp only [Circuit.size, buildCircuit, buildGates, List.length_append, List.length_map,
    List.length_range]
  omega

lemma buildCircuit_notCount (m : ℕ) : PEqualNP.NotBracket.notCount (buildCircuit m) = 0 := by
  unfold PEqualNP.NotBracket.notCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro g hg
  simp only [buildCircuit, buildGates, List.mem_append, List.mem_map, List.mem_range] at hg
  rcases hg with (⟨i, _, rfl⟩ | ⟨k, _, rfl⟩) | ⟨k, _, rfl⟩
  · simp
  · split_ifs <;> simp
  · split_ifs <;> simp

lemma buildCircuit_fanInTwo (m : ℕ) : PEqualNP.MetaComplexity.FanInTwo (buildCircuit m) := by
  intro g hg
  simp only [buildCircuit, buildGates, List.mem_append, List.mem_map, List.mem_range] at hg
  rcases hg with (⟨i, _, rfl⟩ | ⟨k, _, rfl⟩) | ⟨k, _, rfl⟩
  · simp
  · split_ifs <;> simp
  · split_ifs <;> simp

lemma buildGates_getD (m : ℕ) (hm : 2 ≤ m) (j : ℕ) (hj : j < 3 * m - 2) :
    let n := 2 * m + 2
    (buildGates m).getD j ⟨GateOp.or, []⟩ =
      if j < m then ⟨GateOp.and, [j, m + j]⟩
      else if j < 2 * m - 1 then
        let k := j - m
        if k = 0 then ⟨GateOp.and, [n, n + 1]⟩
        else ⟨GateOp.and, [n + m + (k - 1), n + (k + 1)]⟩
      else
        let k := j - (2 * m - 1)
        if k = 0 then ⟨GateOp.or, [n, n + 1]⟩
        else ⟨GateOp.or, [n + (2 * m - 1) + (k - 1), n + (k + 1)]⟩ := by
  intro n
  unfold buildGates
  let pairs : List Gate := (List.range m).map (fun i => ⟨GateOp.and, [i, m + i]⟩)
  let andChain : List Gate := (List.range (m - 1)).map (fun k =>
    if k = 0 then ⟨GateOp.and, [n, n + 1]⟩
    else ⟨GateOp.and, [n + m + (k - 1), n + (k + 1)]⟩)
  let orChain : List Gate := (List.range (m - 1)).map (fun k =>
    if k = 0 then ⟨GateOp.or, [n, n + 1]⟩
    else ⟨GateOp.or, [n + (2 * m - 1) + (k - 1), n + (k + 1)]⟩)
  change (pairs ++ andChain ++ orChain).getD j ⟨GateOp.or, []⟩ = _
  by_cases h1 : j < m
  · rw [if_pos h1]
    have hl : j < pairs.length := by simp [pairs, h1]
    rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_left hl]
    simp [pairs, List.getElem?_range h1]
  · rw [if_neg h1]
    by_cases h2 : j < 2 * m - 1
    · rw [if_pos h2]
      have hl1 : pairs.length ≤ j := by simp [pairs]; omega
      have hl2 : j - pairs.length < andChain.length := by simp [pairs, andChain]; omega
      have hlenp : pairs.length = m := by simp [pairs]
      rw [List.getD_eq_getElem?_getD, List.append_assoc,
        List.getElem?_append_right hl1, List.getElem?_append_left hl2, hlenp]
      simp [andChain, List.getElem?_range (by omega : j - m < m - 1)]
    · rw [if_neg h2]
      have hl1 : (pairs ++ andChain).length ≤ j := by simp [pairs, andChain]; omega
      have hlen12 : (pairs ++ andChain).length = 2 * m - 1 := by simp [pairs, andChain]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hl1, hlen12]
      simp [orChain, List.getElem?_range (by omega : j - (2 * m - 1) < m - 1)]

lemma buildCircuit_readsBack (m : ℕ) (hm : 2 ≤ m) :
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * m + 2) (buildCircuit m) := by
  intro j hj i hi
  have hj' : j < 3 * m - 2 := by
    have := buildCircuit_size m hm
    unfold Circuit.size at this
    omega
  change i ∈ ((buildGates m).getD j ⟨GateOp.or, []⟩).inputs at hi
  rw [buildGates_getD m hm j hj'] at hi
  dsimp only at hi
  split_ifs at hi <;> simp at hi <;> omega

lemma buildCircuit_correct (m : ℕ) (hm : 2 ≤ m) (x y : Fin m → Bool) :
    let z := (buildCircuit m).wires (List.ofFn x ++ List.ofFn y ++ [false, true])
    z.getD (2 * m + 2 + (2 * m - 2)) false = decide (∀ i, x i = true ∧ y i = true) ∧
    z.getD (2 * m + 2 + (3 * m - 3)) false = decide (∃ i, x i = true ∧ y i = true) := by
  intro z
  let inp := List.ofFn x ++ List.ofFn y ++ [false, true]
  have hinp_len : inp.length = 2 * m + 2 := by simp [inp]; omega
  let n := 2 * m + 2
  have hget_x : ∀ i : Fin m, z.getD i.val false = x i := by
    intro i
    dsimp only [z]
    rw [circuit_wires_eq, wiresPrefix_getD_prefix _ inp i.val (by omega)]
    have hl : i.val < (List.ofFn x).length := by simp
    simp [inp, List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_left hl]
  have hget_y : ∀ i : Fin m, z.getD (m + i.val) false = y i := by
    intro i
    dsimp only [z]
    rw [circuit_wires_eq, wiresPrefix_getD_prefix _ inp (m + i.val) (by omega)]
    have hl1 : (List.ofFn x).length ≤ m + i.val := by simp
    have hlenx : (List.ofFn x).length = m := by simp
    have hl2 : i.val < (List.ofFn y).length := by simp
    simp [inp, List.getD_eq_getElem?_getD, List.append_assoc,
      List.getElem?_append_right hl1, hlenx, List.getElem?_append_left hl2]
  have hgs_len : (buildGates m).length = 3 * m - 2 := buildCircuit_size m hm
  have hpair_val : ∀ i : Fin m, z.getD (n + i.val) false = (x i && y i) := by
    intro i
    change (wiresPrefix (buildGates m) inp).getD (2 * m + 2 + i.val) false = (x i && y i)
    rw [← hinp_len]
    have hgate := wiresPrefix_getD_gate (buildGates m) inp i.val (by rw [hgs_len]; omega)
    rw [hgate, buildGates_getD m hm i.val (by omega)]
    have hlt : i.val < m := i.isLt
    simp only [hlt, ↓reduceIte, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
    have h1 : (wiresPrefix ((buildGates m).take i.val) inp).getD i.val false = z.getD i.val false := by
      rw [← wiresPrefix_getD_eq_take (buildGates m) inp i.val i.val (by omega) (by rw [hgs_len]; omega)]
      rfl
    have h2 : (wiresPrefix ((buildGates m).take i.val) inp).getD (m + i.val) false = z.getD (m + i.val) false := by
      rw [← wiresPrefix_getD_eq_take (buildGates m) inp i.val (m + i.val) (by omega) (by rw [hgs_len]; omega)]
      rfl
    rw [h1, h2, hget_x i, hget_y i]
  have hand_val : ∀ k : ℕ, (hk : k < m - 1) →
      z.getD (n + (m + k)) false = decide (∀ i : Fin m, i.val ≤ k + 1 → x i = true ∧ y i = true) := by
    intro k
    induction k with
    | zero =>
      intro hk
      change (wiresPrefix (buildGates m) inp).getD (2 * m + 2 + (m + 0)) false = _
      rw [← hinp_len, Nat.add_zero]
      rw [wiresPrefix_getD_gate (buildGates m) inp m (by rw [hgs_len]; omega)]
      rw [buildGates_getD m hm m (by omega)]
      have hn1 : ¬ (m < m) := by omega
      have hn2 : m < 2 * m - 1 := by omega
      simp only [hn1, hn2, ↓reduceIte, Nat.sub_self, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
      have h1 : (wiresPrefix ((buildGates m).take m) inp).getD (2 * m + 2) false = z.getD (n + (⟨0, by omega⟩ : Fin m).val) false := by
        rw [← wiresPrefix_getD_eq_take (buildGates m) inp m (2 * m + 2) (by omega) (by rw [hgs_len]; omega)]; rfl
      have h2 : (wiresPrefix ((buildGates m).take m) inp).getD (2 * m + 2 + 1) false = z.getD (n + (⟨1, by omega⟩ : Fin m).val) false := by
        rw [← wiresPrefix_getD_eq_take (buildGates m) inp m (2 * m + 2 + 1) (by omega) (by rw [hgs_len]; omega)]; rfl
      rw [h1, h2, hpair_val ⟨0, by omega⟩, hpair_val ⟨1, by omega⟩]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨h0x, h0y⟩, ⟨h1x, h1y⟩⟩ i hi
        have : i.val = 0 ∨ i.val = 1 := by omega
        rcases this with h0 | h1
        · have : i = ⟨0, by omega⟩ := Fin.ext h0; rw [this]; exact ⟨h0x, h0y⟩
        · have : i = ⟨1, by omega⟩ := Fin.ext h1; rw [this]; exact ⟨h1x, h1y⟩
      · intro hall
        exact ⟨hall ⟨0, by omega⟩ (by simp), hall ⟨1, by omega⟩ (by simp)⟩
    | succ k ih =>
      intro hk
      change (wiresPrefix (buildGates m) inp).getD (2 * m + 2 + (m + (k + 1))) false = _
      rw [← hinp_len]
      rw [wiresPrefix_getD_gate (buildGates m) inp (m + (k + 1)) (by rw [hgs_len]; omega)]
      rw [buildGates_getD m hm (m + (k + 1)) (by omega)]
      have hn1 : ¬ (m + (k + 1) < m) := by omega
      have hn2 : m + (k + 1) < 2 * m - 1 := by omega
      have hn3 : ¬ (m + (k + 1) - m = 0) := by omega
      simp only [hn1, hn2, hn3, ↓reduceIte, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
      have hidx1 : 2 * m + 2 + m + (m + (k + 1) - m - 1) = n + (m + k) := by dsimp only [n]; omega
      have hidx2 : 2 * m + 2 + (m + (k + 1) - m + 1) = n + (⟨k + 2, by omega⟩ : Fin m).val := by dsimp only [n]; omega
      rw [hidx1, hidx2]
      have h1 : (wiresPrefix ((buildGates m).take (m + (k + 1))) inp).getD (n + (m + k)) false =
          z.getD (n + (m + k)) false := by
        rw [← wiresPrefix_getD_eq_take (buildGates m) inp (m + (k + 1)) (n + (m + k)) (by dsimp only [n]; omega) (by rw [hgs_len]; omega)]; rfl
      have h2 : (wiresPrefix ((buildGates m).take (m + (k + 1))) inp).getD (n + (⟨k + 2, by omega⟩ : Fin m).val) false =
          z.getD (n + (⟨k + 2, by omega⟩ : Fin m).val) false := by
        rw [← wiresPrefix_getD_eq_take (buildGates m) inp (m + (k + 1)) (n + (⟨k + 2, by omega⟩ : Fin m).val) (by dsimp only [n]; omega) (by rw [hgs_len]; omega)]; rfl
      rw [h1, h2, ih (by omega), hpair_val ⟨k + 2, by omega⟩]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hprev, hnew⟩ i hi
        by_cases hle : i.val ≤ k + 1
        · exact hprev i hle
        · have : i = ⟨k + 2, by omega⟩ := Fin.ext (by omega)
          rw [this]; exact hnew
      · intro hall
        exact ⟨fun i hi => hall i (by omega), hall ⟨k + 2, by omega⟩ (by omega)⟩
  have hor_val : ∀ k : ℕ, (hk : k < m - 1) →
      z.getD (n + (2 * m - 1 + k)) false = decide (∃ i : Fin m, i.val ≤ k + 1 ∧ x i = true ∧ y i = true) := by
    intro k
    induction k with
    | zero =>
      intro hk
      change (wiresPrefix (buildGates m) inp).getD (2 * m + 2 + (2 * m - 1 + 0)) false = _
      rw [← hinp_len, Nat.add_zero]
      rw [wiresPrefix_getD_gate (buildGates m) inp (2 * m - 1) (by rw [hgs_len]; omega)]
      rw [buildGates_getD m hm (2 * m - 1) (by omega)]
      have hn1 : ¬ (2 * m - 1 < m) := by omega
      have hn2 : ¬ (2 * m - 1 < 2 * m - 1) := by omega
      simp only [hn1, hn2, ↓reduceIte, Nat.sub_self, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false]
      have h1 : (wiresPrefix ((buildGates m).take (2 * m - 1)) inp).getD (2 * m + 2) false = z.getD (n + (⟨0, by omega⟩ : Fin m).val) false := by
        rw [← wiresPrefix_getD_eq_take (buildGates m) inp (2 * m - 1) (2 * m + 2) (by omega) (by rw [hgs_len]; omega)]; rfl
      have h2 : (wiresPrefix ((buildGates m).take (2 * m - 1)) inp).getD (2 * m + 2 + 1) false = z.getD (n + (⟨1, by omega⟩ : Fin m).val) false := by
        rw [← wiresPrefix_getD_eq_take (buildGates m) inp (2 * m - 1) (2 * m + 2 + 1) (by omega) (by rw [hgs_len]; omega)]; rfl
      rw [h1, h2, hpair_val ⟨0, by omega⟩, hpair_val ⟨1, by omega⟩]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
        · exact ⟨⟨0, by omega⟩, by simp, hx, hy⟩
        · exact ⟨⟨1, by omega⟩, by simp, hx, hy⟩
      · rintro ⟨i, hi, hx, hy⟩
        have : i.val = 0 ∨ i.val = 1 := by omega
        rcases this with h0 | h1
        · left; have : i = ⟨0, by omega⟩ := Fin.ext h0; rw [← this]; exact ⟨hx, hy⟩
        · right; have : i = ⟨1, by omega⟩ := Fin.ext h1; rw [← this]; exact ⟨hx, hy⟩
    | succ k ih =>
      intro hk
      change (wiresPrefix (buildGates m) inp).getD (2 * m + 2 + (2 * m - 1 + (k + 1))) false = _
      rw [← hinp_len]
      rw [wiresPrefix_getD_gate (buildGates m) inp (2 * m - 1 + (k + 1)) (by rw [hgs_len]; omega)]
      rw [buildGates_getD m hm (2 * m - 1 + (k + 1)) (by omega)]
      have hn1 : ¬ (2 * m - 1 + (k + 1) < m) := by omega
      have hn2 : ¬ (2 * m - 1 + (k + 1) < 2 * m - 1) := by omega
      have hn3 : ¬ (2 * m - 1 + (k + 1) - (2 * m - 1) = 0) := by omega
      simp only [hn1, hn2, hn3, ↓reduceIte, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false]
      have hidx1 : 2 * m + 2 + (2 * m - 1) + (2 * m - 1 + (k + 1) - (2 * m - 1) - 1) = n + (2 * m - 1 + k) := by dsimp only [n]; omega
      have hidx2 : 2 * m + 2 + (2 * m - 1 + (k + 1) - (2 * m - 1) + 1) = n + (⟨k + 2, by omega⟩ : Fin m).val := by dsimp only [n]; omega
      rw [hidx1, hidx2]
      have h1 : (wiresPrefix ((buildGates m).take (2 * m - 1 + (k + 1))) inp).getD (n + (2 * m - 1 + k)) false =
          z.getD (n + (2 * m - 1 + k)) false := by
        rw [← wiresPrefix_getD_eq_take (buildGates m) inp (2 * m - 1 + (k + 1)) (n + (2 * m - 1 + k)) (by dsimp only [n]; omega) (by rw [hgs_len]; omega)]; rfl
      have h2 : (wiresPrefix ((buildGates m).take (2 * m - 1 + (k + 1))) inp).getD (n + (⟨k + 2, by omega⟩ : Fin m).val) false =
          z.getD (n + (⟨k + 2, by omega⟩ : Fin m).val) false := by
        rw [← wiresPrefix_getD_eq_take (buildGates m) inp (2 * m - 1 + (k + 1)) (n + (⟨k + 2, by omega⟩ : Fin m).val) (by dsimp only [n]; omega) (by rw [hgs_len]; omega)]; rfl
      rw [h1, h2, ih (by omega), hpair_val ⟨k + 2, by omega⟩]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨i, hi, hx, hy⟩ | ⟨hx, hy⟩)
        · exact ⟨i, by omega, hx, hy⟩
        · exact ⟨⟨k + 2, by omega⟩, by omega, hx, hy⟩
      · rintro ⟨i, hi, hx, hy⟩
        by_cases hle : i.val ≤ k + 1
        · left; exact ⟨i, hle, hx, hy⟩
        · right; have : i = ⟨k + 2, by omega⟩ := Fin.ext (by omega); rw [← this]; exact ⟨hx, hy⟩
  constructor
  · have h := hand_val (m - 2) (by omega)
    rw [show m + (m - 2) = 2 * m - 2 by omega] at h
    rw [h]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun hall i => hall i (by omega), fun hall i _ => hall i⟩
  · have h := hor_val (m - 2) (by omega)
    rw [show 2 * m - 1 + (m - 2) = 3 * m - 3 by omega] at h
    rw [h]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun ⟨i, _, hx, hy⟩ => ⟨i, hx, hy⟩, fun ⟨i, hx, hy⟩ => ⟨i, by omega, hx, hy⟩⟩

noncomputable def replaceNotGates (x0 : List Bool) (gs : List Gate) : List Gate :=
  let w0 := wiresPrefix gs x0
  (List.range gs.length).map (fun j =>
    let g := gs.getD j ⟨GateOp.or, []⟩
    if g.op = GateOp.not then
      if w0.getD (x0.length + j) false then ⟨GateOp.and, []⟩ else ⟨GateOp.or, []⟩
    else g)

noncomputable def replaceNot (C : Circuit) (x0 : List Bool) : Circuit :=
  ⟨replaceNotGates x0 C.gates, C.output⟩

lemma replaceNot_length (C : Circuit) (x0 : List Bool) :
    (replaceNot C x0).gates.length = C.gates.length := by
  simp [replaceNot, replaceNotGates]

lemma replaceNot_gateAt (C : Circuit) (x0 : List Bool) (j : ℕ) (hj : j < C.gates.length) :
    (replaceNot C x0).gates.getD j ⟨GateOp.or, []⟩ =
    let g := C.gates.getD j ⟨GateOp.or, []⟩
    if g.op = GateOp.not then
      if (C.wires x0).getD (x0.length + j) false then ⟨GateOp.and, []⟩ else ⟨GateOp.or, []⟩
    else g := by
  simp [replaceNot, replaceNotGates, circuit_wires_eq, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hj]

lemma replaceNot_noNot (C : Circuit) (x0 : List Bool)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C) :
    ∀ g ∈ (replaceNot C x0).gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [replaceNot, replaceNotGates, List.mem_map, List.mem_range] at hg
  rcases hg with ⟨j, hj, rfl⟩
  have hmem : C.gates.getD j ⟨GateOp.or, []⟩ ∈ C.gates := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact List.getElem_mem hj
  rcases hfan _ hmem with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  split_ifs with hnot hval
  · exact ⟨Or.inl rfl, by simp⟩
  · exact ⟨Or.inr rfl, by simp⟩
  · rcases hop with h | h | h
    · exact ⟨Or.inl h, hlen⟩
    · exact ⟨Or.inr h, hlen⟩
    · exact absurd h hnot

lemma replaceNot_readsBack (n : ℕ) (C : Circuit) (x0 : List Bool)
    (hrb : PEqualNP.MetaComplexity.NestedCover.ReadsBack n C) :
    PEqualNP.MetaComplexity.NestedCover.ReadsBack n (replaceNot C x0) := by
  intro j hj i hi
  rw [replaceNot_length] at hj
  simp only [PEqualNP.MetaComplexity.NestedCover.gateAt] at hi
  rw [replaceNot_gateAt C x0 j hj] at hi
  by_cases hnot : (C.gates.getD j ⟨GateOp.or, []⟩).op = GateOp.not
  · simp only [hnot, ↓reduceIte] at hi
    cases hval : (C.wires x0).getD (x0.length + j) false <;> rw [hval] at hi <;> simp at hi
  · simp only [hnot, ↓reduceIte] at hi
    exact hrb j hj i hi

lemma replaceNot_nAnd (C : Circuit) (x0 : List Bool) : nAnd (replaceNot C x0) = nAnd C := by
  unfold nAnd replaceNot replaceNotGates
  have h : ∀ (l : List Gate) (w0 : List Bool) (offset : ℕ),
      ((List.range l.length).map (fun j =>
        let g := l.getD j ⟨GateOp.or, []⟩
        if g.op = GateOp.not then
          if w0.getD (offset + j) false then ⟨GateOp.and, []⟩ else ⟨GateOp.or, []⟩
        else g)).filter (fun g => decide (g.op = GateOp.and ∧ g.inputs.length = 2)) =
      l.filter (fun g => decide (g.op = GateOp.and ∧ g.inputs.length = 2)) := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons g rest ih =>
      intro w0 offset
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      have htail : (List.range rest.length).map ((fun j =>
          let g' := (g :: rest).getD j ⟨GateOp.or, []⟩
          if g'.op = GateOp.not then
            if w0.getD (offset + j) false then ⟨GateOp.and, []⟩ else ⟨GateOp.or, []⟩
          else g') ∘ Nat.succ) =
          (List.range rest.length).map (fun j =>
            let g' := rest.getD j ⟨GateOp.or, []⟩
            if g'.op = GateOp.not then
              if w0.getD (offset + 1 + j) false then ⟨GateOp.and, []⟩ else ⟨GateOp.or, []⟩
            else g') := by
        refine List.map_congr_left fun j _ => ?_
        simp only [Function.comp_apply, List.getD_cons_succ, show offset + (j + 1) = offset + 1 + j by omega]
      rw [htail, List.filter_cons, List.filter_cons, ih w0 (offset + 1)]
      simp only [List.getD_cons_zero]
      by_cases hnot : g.op = GateOp.not
      · simp only [hnot, ↓reduceIte]
        cases w0.getD (offset + 0) false <;> simp
      · simp [hnot]
  rw [h C.gates (wiresPrefix C.gates x0) x0.length]

lemma replaceNot_nOr (C : Circuit) (x0 : List Bool) : nOr (replaceNot C x0) = nOr C := by
  unfold nOr replaceNot replaceNotGates
  have h : ∀ (l : List Gate) (w0 : List Bool) (offset : ℕ),
      ((List.range l.length).map (fun j =>
        let g := l.getD j ⟨GateOp.or, []⟩
        if g.op = GateOp.not then
          if w0.getD (offset + j) false then ⟨GateOp.and, []⟩ else ⟨GateOp.or, []⟩
        else g)).filter (fun g => decide (g.op = GateOp.or ∧ g.inputs.length = 2)) =
      l.filter (fun g => decide (g.op = GateOp.or ∧ g.inputs.length = 2)) := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons g rest ih =>
      intro w0 offset
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      have htail : (List.range rest.length).map ((fun j =>
          let g' := (g :: rest).getD j ⟨GateOp.or, []⟩
          if g'.op = GateOp.not then
            if w0.getD (offset + j) false then ⟨GateOp.and, []⟩ else ⟨GateOp.or, []⟩
          else g') ∘ Nat.succ) =
          (List.range rest.length).map (fun j =>
            let g' := rest.getD j ⟨GateOp.or, []⟩
            if g'.op = GateOp.not then
              if w0.getD (offset + 1 + j) false then ⟨GateOp.and, []⟩ else ⟨GateOp.or, []⟩
            else g') := by
        refine List.map_congr_left fun j _ => ?_
        simp only [Function.comp_apply, List.getD_cons_succ, show offset + (j + 1) = offset + 1 + j by omega]
      rw [htail, List.filter_cons, List.filter_cons, ih w0 (offset + 1)]
      simp only [List.getD_cons_zero]
      by_cases hnot : g.op = GateOp.not
      · simp only [hnot, ↓reduceIte]
        cases w0.getD (offset + 0) false <;> simp
      · simp [hnot]
  rw [h C.gates (wiresPrefix C.gates x0) x0.length]

lemma gate_eval_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (l1 l2 : List Bool) (hlen : l1.length = l2.length)
    (hle : ∀ i < l1.length, l1.getD i false = true → l2.getD i false = true) :
    op.eval l1 = true → op.eval l2 = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_eq_true, id_eq]
    intro h b hb
    rcases List.mem_iff_get.mp hb with ⟨⟨i, hi⟩, rfl⟩
    have h1 := h (l1.get ⟨i, by omega⟩) (List.get_mem _ _)
    have h1' : l1.getD i false = true := by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < l1.length)] using h1
    have h2' := hle i (by omega) h1'
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using h2'
  · simp only [GateOp.eval, List.any_eq_true, id_eq]
    rintro ⟨b, hb, rfl⟩
    rcases List.mem_iff_get.mp hb with ⟨⟨i, hi⟩, heq⟩
    have h1' : l1.getD i false = true := by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using heq
    have h2' := hle i hi h1'
    refine ⟨l2.get ⟨i, by omega⟩, List.get_mem _ _, ?_⟩
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < l2.length)] using h2'

lemma replaceNot_wires_x0 (C : Circuit) (x0 : List Bool)
    (hrb : PEqualNP.MetaComplexity.NestedCover.ReadsBack x0.length C) :
    ∀ w < x0.length + C.gates.length,
      ((replaceNot C x0).wires x0).getD w false = (C.wires x0).getD w false := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases hlt : w < x0.length
    · rw [circuit_wires_eq, circuit_wires_eq,
        wiresPrefix_getD_prefix _ x0 w hlt, wiresPrefix_getD_prefix _ x0 w hlt]
    · let j := w - x0.length
      have hj : j < C.gates.length := by omega
      have hw_eq : w = x0.length + j := by omega
      rw [hw_eq, circuit_wires_eq, circuit_wires_eq]
      rw [wiresPrefix_getD_gate (replaceNot C x0).gates x0 j (by rw [replaceNot_length]; exact hj)]
      rw [replaceNot_gateAt C x0 j hj]
      by_cases hnot : (C.gates.getD j ⟨GateOp.or, []⟩).op = GateOp.not
      · simp only [hnot, ↓reduceIte]
        cases hval : (C.wires x0).getD (x0.length + j) false
        · simp [GateOp.eval, circuit_wires_eq] at hval ⊢
          exact hval
        · simp [GateOp.eval, circuit_wires_eq] at hval ⊢
          exact hval
      · simp only [hnot, ↓reduceIte]
        rw [wiresPrefix_getD_gate C.gates x0 j hj]
        congr 1
        refine List.map_congr_left fun i hi => ?_
        have hilt : i < x0.length + j := hrb j hj i hi
        have h1 : (wiresPrefix ((replaceNot C x0).gates.take j) x0).getD i false =
            ((replaceNot C x0).wires x0).getD i false :=
          (wiresPrefix_getD_eq_take (replaceNot C x0).gates x0 j i hilt (by rw [replaceNot_length]; omega)).symm
        have h2 : (wiresPrefix (C.gates.take j) x0).getD i false = (C.wires x0).getD i false :=
          (wiresPrefix_getD_eq_take C.gates x0 j i hilt (by omega)).symm
        rw [h1, h2]
        exact ih i (by omega) (by omega)

lemma noNot_before_not_gate (C : Circuit) (hnot1 : PEqualNP.NotBracket.notCount C ≤ 1)
    (j : ℕ) (hj : j < C.gates.length)
    (hgj : (C.gates.getD j ⟨GateOp.or, []⟩).op = GateOp.not) :
    ∀ k < j, (C.gates.getD k ⟨GateOp.or, []⟩).op ≠ GateOp.not := by
  intro k hk hgk
  have hge2 : ∀ (P : Gate → Bool) (l : List Gate) (a b : ℕ), a < b → b < l.length →
      P (l.getD a ⟨GateOp.or, []⟩) = true →
      P (l.getD b ⟨GateOp.or, []⟩) = true →
      2 ≤ (l.filter P).length := by
    intro P l
    induction l with
    | nil => intro a b _ hb; simp at hb
    | cons g rest ih =>
      intro a b hab hb ha hb'
      cases a with
      | zero =>
        cases b with
        | zero => omega
        | succ b =>
          simp only [List.getD_cons_zero] at ha
          simp only [List.getD_cons_succ] at hb'
          rw [List.filter_cons, ha]
          simp only [↓reduceIte, List.length_cons]
          have hmem : rest.getD b ⟨GateOp.or, []⟩ ∈ rest.filter P := by
            rw [List.mem_filter]
            refine ⟨?_, hb'⟩
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at hb; omega : b < rest.length), Option.getD_some]
            exact List.getElem_mem _
          have hpos : 0 < (rest.filter P).length := List.length_pos_of_mem hmem
          omega
      | succ a =>
        cases b with
        | zero => omega
        | succ b =>
          simp only [List.getD_cons_succ] at ha hb'
          rw [List.filter_cons]
          have hih := ih a b (by omega) (by simp at hb; omega) ha hb'
          split_ifs <;> simp <;> omega
  have h2 := hge2 (fun g => decide (g.op = GateOp.not)) C.gates k j hk hj
    (by simp only [decide_eq_true_eq]; exact hgk) (by simp only [decide_eq_true_eq]; exact hgj)
  have hlen_eq : (C.gates.filter (fun g => decide (g.op = GateOp.not))).length =
      PEqualNP.NotBracket.notCount C := by
    unfold PEqualNP.NotBracket.notCount
    congr 1
    refine List.filter_congr fun g _ => ?_
    by_cases h : g.op = GateOp.not <;> simp [h]
  omega

lemma wires_mono_prefix (C : Circuit) (x1 x2 : List Bool) (hlen : x1.length = x2.length)
    (hle : ∀ i < x1.length, x1.getD i false = true → x2.getD i false = true)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hrb : PEqualNP.MetaComplexity.NestedCover.ReadsBack x1.length C)
    (m : ℕ) (hno : ∀ k < m, (C.gates.getD k ⟨GateOp.or, []⟩).op ≠ GateOp.not) :
    ∀ w < x1.length + m, w < x1.length + C.gates.length →
      (C.wires x1).getD w false = true → (C.wires x2).getD w false = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hwm hw h1
    by_cases hlt : w < x1.length
    · rw [circuit_wires_eq, wiresPrefix_getD_prefix _ x1 w hlt] at h1
      rw [circuit_wires_eq, wiresPrefix_getD_prefix _ x2 w (by omega)]
      exact hle w hlt h1
    · let j := w - x1.length
      have hj : j < C.gates.length := by omega
      have hjm : j < m := by omega
      have hw_eq : w = x1.length + j := by omega
      rw [hw_eq, circuit_wires_eq, wiresPrefix_getD_gate C.gates x1 j hj] at h1
      rw [hw_eq, hlen, circuit_wires_eq, wiresPrefix_getD_gate C.gates x2 j hj]
      have hmem : C.gates.getD j ⟨GateOp.or, []⟩ ∈ C.gates := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        exact List.getElem_mem hj
      have hop : (C.gates.getD j ⟨GateOp.or, []⟩).op = GateOp.and ∨
          (C.gates.getD j ⟨GateOp.or, []⟩).op = GateOp.or := by
        rcases (hfan _ hmem).1 with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h (hno j hjm)
      refine gate_eval_mono _ hop _ _ (by simp) ?_ h1
      intro idx hidx hval
      simp only [List.length_map] at hidx
      let g := C.gates.getD j ⟨GateOp.or, []⟩
      have hidx' : idx < g.inputs.length := hidx
      let u := g.inputs[idx]
      have hu_mem : u ∈ g.inputs := List.getElem_mem hidx'
      have hu_lt : u < x1.length + j := hrb j hj u hu_mem
      have hget1 : (g.inputs.map fun i => (wiresPrefix (C.gates.take j) x1).getD i false).getD idx false =
          (C.wires x1).getD u false := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx',
          Option.map_some, Option.getD_some]
        exact (wiresPrefix_getD_eq_take C.gates x1 j u hu_lt (by omega)).symm
      have hget2 : (g.inputs.map fun i => (wiresPrefix (C.gates.take j) x2).getD i false).getD idx false =
          (C.wires x2).getD u false := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx',
          Option.map_some, Option.getD_some]
        exact (wiresPrefix_getD_eq_take C.gates x2 j u (by omega) (by omega)).symm
      rw [hget1] at hval
      rw [hget2]
      exact ih u (by omega) (by omega) (by omega) hval

lemma replaceNot_ge_of_le (C : Circuit) (x0 x : List Bool) (hlen : x0.length = x.length)
    (hle : ∀ i < x0.length, x0.getD i false = true → x.getD i false = true)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hrb : PEqualNP.MetaComplexity.NestedCover.ReadsBack x0.length C)
    (hnot1 : PEqualNP.NotBracket.notCount C ≤ 1) :
    ∀ w < x0.length + C.gates.length,
      (C.wires x).getD w false = true → ((replaceNot C x0).wires x).getD w false = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw hC
    by_cases hlt : w < x0.length
    · rw [circuit_wires_eq, wiresPrefix_getD_prefix _ x w (by omega)] at hC ⊢
      exact hC
    · let j := w - x0.length
      have hj : j < C.gates.length := by omega
      have hw_eq : w = x0.length + j := by omega
      rw [hw_eq, hlen, circuit_wires_eq, wiresPrefix_getD_gate (replaceNot C x0).gates x j
        (by rw [replaceNot_length]; exact hj)]
      rw [replaceNot_gateAt C x0 j hj]
      by_cases hnot : (C.gates.getD j ⟨GateOp.or, []⟩).op = GateOp.not
      · simp only [hnot, ↓reduceIte]
        have hno := noNot_before_not_gate C hnot1 j hj hnot
        have hC0 : (C.wires x0).getD (x0.length + j) false = true := by
          rw [hw_eq, hlen, circuit_wires_eq, wiresPrefix_getD_gate C.gates x j hj] at hC
          rw [circuit_wires_eq, wiresPrefix_getD_gate C.gates x0 j hj]
          simp only [hnot, GateOp.eval] at hC ⊢
          cases hins : (C.gates.getD j ⟨GateOp.or, []⟩).inputs with
          | nil => simp
          | cons u rest =>
            rw [hins] at hC
            simp only [List.map_cons, List.headD_cons, Bool.not_eq_true'] at hC ⊢
            have hu_mem : u ∈ (C.gates.getD j ⟨GateOp.or, []⟩).inputs := by rw [hins]; exact List.mem_cons_self
            have hu_lt : u < x0.length + j := hrb j hj u hu_mem
            have h1 : (wiresPrefix (C.gates.take j) x).getD u false = (C.wires x).getD u false :=
              (wiresPrefix_getD_eq_take C.gates x j u (by omega) (by omega)).symm
            have h0 : (wiresPrefix (C.gates.take j) x0).getD u false = (C.wires x0).getD u false :=
              (wiresPrefix_getD_eq_take C.gates x0 j u hu_lt (by omega)).symm
            rw [h1] at hC
            rw [h0]
            cases hv0 : (C.wires x0).getD u false
            · rfl
            · exfalso
              have hvx := wires_mono_prefix C x0 x hlen hle hfan hrb j hno u hu_lt (by omega) hv0
              rw [hvx] at hC; cases hC
        rw [hC0]
        simp [GateOp.eval]
      · simp only [hnot, ↓reduceIte]
        rw [hw_eq, hlen, circuit_wires_eq, wiresPrefix_getD_gate C.gates x j hj] at hC
        have hmem : C.gates.getD j ⟨GateOp.or, []⟩ ∈ C.gates := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
          exact List.getElem_mem hj
        have hop : (C.gates.getD j ⟨GateOp.or, []⟩).op = GateOp.and ∨
            (C.gates.getD j ⟨GateOp.or, []⟩).op = GateOp.or := by
          rcases (hfan _ hmem).1 with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd h hnot
        refine gate_eval_mono _ hop _ _ (by simp) ?_ hC
        intro idx hidx hval
        simp only [List.length_map] at hidx
        let g := C.gates.getD j ⟨GateOp.or, []⟩
        have hidx' : idx < g.inputs.length := hidx
        let u := g.inputs[idx]
        have hu_mem : u ∈ g.inputs := List.getElem_mem hidx'
        have hu_lt : u < x0.length + j := hrb j hj u hu_mem
        have hget1 : (g.inputs.map fun i => (wiresPrefix (C.gates.take j) x).getD i false).getD idx false =
            (C.wires x).getD u false := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx',
            Option.map_some, Option.getD_some]
          exact (wiresPrefix_getD_eq_take C.gates x j u (by omega) (by omega)).symm
        have hget2 : (g.inputs.map fun i => (wiresPrefix ((replaceNot C x0).gates.take j) x).getD i false).getD idx false =
            ((replaceNot C x0).wires x).getD u false := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx',
            Option.map_some, Option.getD_some]
          exact (wiresPrefix_getD_eq_take (replaceNot C x0).gates x j u (by omega) (by rw [replaceNot_length]; omega)).symm
        rw [hget1] at hval
        rw [hget2]
        exact ih u (by omega) (by omega) hval

lemma replaceNot_le_of_ge (C : Circuit) (x0 x : List Bool) (hlen : x.length = x0.length)
    (hle : ∀ i < x.length, x.getD i false = true → x0.getD i false = true)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hrb : PEqualNP.MetaComplexity.NestedCover.ReadsBack x0.length C)
    (hnot1 : PEqualNP.NotBracket.notCount C ≤ 1) :
    ∀ w < x0.length + C.gates.length,
      ((replaceNot C x0).wires x).getD w false = true → (C.wires x).getD w false = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw hM
    by_cases hlt : w < x0.length
    · rw [circuit_wires_eq, wiresPrefix_getD_prefix _ x w (by omega)] at hM ⊢
      exact hM
    · let j := w - x0.length
      have hj : j < C.gates.length := by omega
      have hw_eq : w = x0.length + j := by omega
      rw [hw_eq, ← hlen, circuit_wires_eq, wiresPrefix_getD_gate (replaceNot C x0).gates x j
        (by rw [replaceNot_length]; exact hj)] at hM
      rw [replaceNot_gateAt C x0 j hj] at hM
      rw [hw_eq, ← hlen, circuit_wires_eq, wiresPrefix_getD_gate C.gates x j hj]
      by_cases hnot : (C.gates.getD j ⟨GateOp.or, []⟩).op = GateOp.not
      · simp only [hnot, ↓reduceIte] at hM
        have hC0 : (C.wires x0).getD (x0.length + j) false = true := by
          cases hv0 : (C.wires x0).getD (x0.length + j) false
          · rw [hv0] at hM; simp [GateOp.eval] at hM
          · rfl
        have hno := noNot_before_not_gate C hnot1 j hj hnot
        rw [circuit_wires_eq, wiresPrefix_getD_gate C.gates x0 j hj] at hC0
        simp only [hnot, GateOp.eval] at hC0 ⊢
        cases hins : (C.gates.getD j ⟨GateOp.or, []⟩).inputs with
        | nil => simp
        | cons u rest =>
          rw [hins] at hC0
          simp only [List.map_cons, List.headD_cons, Bool.not_eq_true'] at hC0 ⊢
          have hu_mem : u ∈ (C.gates.getD j ⟨GateOp.or, []⟩).inputs := by rw [hins]; exact List.mem_cons_self
          have hu_lt : u < x0.length + j := hrb j hj u hu_mem
          have h1 : (wiresPrefix (C.gates.take j) x).getD u false = (C.wires x).getD u false :=
            (wiresPrefix_getD_eq_take C.gates x j u (by omega) (by omega)).symm
          have h0 : (wiresPrefix (C.gates.take j) x0).getD u false = (C.wires x0).getD u false :=
            (wiresPrefix_getD_eq_take C.gates x0 j u hu_lt (by omega)).symm
          rw [h0] at hC0
          rw [h1]
          cases hvx : (C.wires x).getD u false
          · rfl
          · exfalso
            have hv0 := wires_mono_prefix C x x0 hlen hle hfan (by rw [hlen]; exact hrb) j hno u (by omega) (by omega) hvx
            rw [hv0] at hC0; cases hC0
      · simp only [hnot, ↓reduceIte] at hM
        have hmem : C.gates.getD j ⟨GateOp.or, []⟩ ∈ C.gates := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
          exact List.getElem_mem hj
        have hop : (C.gates.getD j ⟨GateOp.or, []⟩).op = GateOp.and ∨
            (C.gates.getD j ⟨GateOp.or, []⟩).op = GateOp.or := by
          rcases (hfan _ hmem).1 with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd h hnot
        refine gate_eval_mono _ hop _ _ (by simp) ?_ hM
        intro idx hidx hval
        simp only [List.length_map] at hidx
        let g := C.gates.getD j ⟨GateOp.or, []⟩
        have hidx' : idx < g.inputs.length := hidx
        let u := g.inputs[idx]
        have hu_mem : u ∈ g.inputs := List.getElem_mem hidx'
        have hu_lt : u < x0.length + j := hrb j hj u hu_mem
        have hget1 : (g.inputs.map fun i => (wiresPrefix ((replaceNot C x0).gates.take j) x).getD i false).getD idx false =
            ((replaceNot C x0).wires x).getD u false := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx',
            Option.map_some, Option.getD_some]
          exact (wiresPrefix_getD_eq_take (replaceNot C x0).gates x j u (by omega) (by rw [replaceNot_length]; omega)).symm
        have hget2 : (g.inputs.map fun i => (wiresPrefix (C.gates.take j) x).getD i false).getD idx false =
            (C.wires x).getD u false := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx',
            Option.map_some, Option.getD_some]
          exact (wiresPrefix_getD_eq_take C.gates x j u (by omega) (by omega)).symm
        rw [hget1] at hval
        rw [hget2]
        exact ih u (by omega) (by omega) hval

lemma merge_image_card {k : ℕ} (c : Fin k → ℕ) (a b : ℕ) :
    (Finset.univ.image c).card ≤ (Finset.univ.image (fun x => if c x = b then a else c x)).card + 1 := by
  have hsub : Finset.univ.image c ⊆ insert b (Finset.univ.image (fun x => if c x = b then a else c x)) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩
    by_cases hxb : c x = b
    · rw [hxb]; exact Finset.mem_insert_self b _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, by simp [hxb]⟩)
  exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)

lemma monotone_nOr_lower {n k : ℕ} (hk : 1 ≤ k) (M : Circuit)
    (hmono : ∀ g ∈ M.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (hrb : PEqualNP.MetaComplexity.NestedCover.ReadsBack n M)
    (x0 : List Bool) (hx0 : x0.length = n)
    (T : Fin k → List Bool) (hT : ∀ i, (T i).length = n)
    (hinit : ∀ w < n, x0.getD w false = false →
      ∀ i j : Fin k, (T i).getD w false = true → (T j).getD w false = true → i = j)
    (q : ℕ) (hq : q < n + M.gates.length)
    (hq0 : (M.wires x0).getD q false = false)
    (hqT : ∀ i : Fin k, (M.wires (T i)).getD q false = true) :
    k - 1 ≤ nOr M := by
  have hinv : ∀ r ≤ M.gates.length, ∃ c : Fin k → ℕ,
      k ≤ (Finset.univ.image c).card +
        ((M.gates.take r).filter (fun g => decide (g.op = GateOp.or ∧ g.inputs.length = 2))).length ∧
      ∀ w < n + r, (M.wires x0).getD w false = false →
        ∀ i j : Fin k, (M.wires (T i)).getD w false = true → (M.wires (T j)).getD w false = true →
          c i = c j := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨fun i => i.val, ?_, ?_⟩
      · simp only [List.take_zero, List.filter_nil, List.length_nil, add_zero]
        rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_fin]
      · intro w hw h0 i j hi hj
        rw [circuit_wires_eq, wiresPrefix_getD_prefix _ x0 w (by omega)] at h0
        rw [circuit_wires_eq, wiresPrefix_getD_prefix _ (T i) w (by rw [hT]; omega)] at hi
        rw [circuit_wires_eq, wiresPrefix_getD_prefix _ (T j) w (by rw [hT]; omega)] at hj
        exact congrArg Fin.val (hinit w (by omega) h0 i j hi hj)
    | succ r ih =>
      intro hr
      rcases ih (by omega) with ⟨c, hcard, hcol⟩
      let g := M.gates.getD r ⟨GateOp.or, []⟩
      have htake : M.gates.take (r + 1) = M.gates.take r ++ [g] := by
        have hget : M.gates[r]? = some g := by
          simp [g, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : r < M.gates.length)]
        exact List.take_succ_eq_append_getElem (by omega : r < M.gates.length) ▸ by
          simp [g, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : r < M.gates.length)]
      have hfilt : ((M.gates.take (r + 1)).filter (fun g => decide (g.op = GateOp.or ∧ g.inputs.length = 2))).length =
          ((M.gates.take r).filter (fun g => decide (g.op = GateOp.or ∧ g.inputs.length = 2))).length +
          (if g.op = GateOp.or ∧ g.inputs.length = 2 then 1 else 0) := by
        rw [htake, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
        by_cases h : g.op = GateOp.or ∧ g.inputs.length = 2 <;> simp [h]
      have hval_eval : ∀ x : List Bool, x.length = n →
          (M.wires x).getD (n + r) false = g.op.eval (g.inputs.map fun u => (M.wires x).getD u false) := by
        intro x hx
        rw [circuit_wires_eq, ← hx, wiresPrefix_getD_gate M.gates x r (by omega)]
        congr 1
        refine List.map_congr_left fun u hu => ?_
        have hult : u < n + r := hrb r (by omega) u hu
        exact (wiresPrefix_getD_eq_take M.gates x r u (by omega) (by omega)).symm
      have hg_mem : g ∈ M.gates := by
        simp only [g, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : r < M.gates.length), Option.getD_some]
        exact List.getElem_mem _
      rcases hmono g hg_mem with ⟨hop, hglen⟩
      by_cases hw0 : (M.wires x0).getD (n + r) false = false
      · cases hins : g.inputs with
        | nil =>
          refine ⟨c, by rw [hfilt]; omega, ?_⟩
          intro w hw h0 i j hi hj
          by_cases hlt : w < n + r
          · exact hcol w hlt h0 i j hi hj
          · have hweq : w = n + r := by omega
            subst hweq
            rw [hval_eval (T i) (hT i), hins] at hi
            rw [hval_eval x0 hx0, hins] at h0
            rcases hop with h | h <;> simp [h, GateOp.eval] at h0 hi
        | cons u rest =>
          cases rest with
          | nil =>
            refine ⟨c, by rw [hfilt]; omega, ?_⟩
            intro w hw h0 i j hi hj
            by_cases hlt : w < n + r
            · exact hcol w hlt h0 i j hi hj
            · have hweq : w = n + r := by omega
              subst hweq
              have hult : u < n + r := hrb r (by omega) u (by change u ∈ g.inputs; simp [hins])
              rw [hval_eval x0 hx0, hins] at h0
              rw [hval_eval (T i) (hT i), hins] at hi
              rw [hval_eval (T j) (hT j), hins] at hj
              rcases hop with h | h <;> simp [h, GateOp.eval] at h0 hi hj
              · exact hcol u hult h0 i j hi hj
              · exact hcol u hult h0 i j hi hj
          | cons v rest2 =>
            cases rest2 with
            | cons _ _ => simp [hins] at hglen
            | nil =>
              have hult : u < n + r := hrb r (by omega) u (by change u ∈ g.inputs; simp [hins])
              have hvlt : v < n + r := hrb r (by omega) v (by change v ∈ g.inputs; simp [hins])
              rcases hop with hand | hor
              ·
                refine ⟨c, by rw [hfilt]; omega, ?_⟩
                intro w hw h0 i j hi hj
                by_cases hlt : w < n + r
                · exact hcol w hlt h0 i j hi hj
                · have hweq : w = n + r := by omega
                  subst hweq
                  rw [hval_eval x0 hx0, hins, hand] at h0
                  rw [hval_eval (T i) (hT i), hins, hand] at hi
                  rw [hval_eval (T j) (hT j), hins, hand] at hj
                  simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
                    id_eq, Bool.and_true, Bool.and_eq_false_iff, Bool.and_eq_true] at h0 hi hj
                  rcases h0 with hu0 | hv0
                  · exact hcol u hult hu0 i j hi.1 hj.1
                  · exact hcol v hvlt hv0 i j hi.2 hj.2
              ·
                have h0_uv := hw0
                rw [hval_eval x0 hx0, hins, hor] at h0_uv
                simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
                  id_eq, Bool.or_false, Bool.or_eq_false_iff] at h0_uv
                have hfilt1 : ((M.gates.take (r + 1)).filter (fun g => decide (g.op = GateOp.or ∧ g.inputs.length = 2))).length =
                    ((M.gates.take r).filter (fun g => decide (g.op = GateOp.or ∧ g.inputs.length = 2))).length + 1 := by
                  rw [hfilt, if_pos ⟨hor, by simp [hins]⟩]
                by_cases hexu : ∃ i0 : Fin k, (M.wires (T i0)).getD u false = true
                · by_cases hexv : ∃ j0 : Fin k, (M.wires (T j0)).getD v false = true
                  · rcases hexu with ⟨i0, hi0⟩
                    rcases hexv with ⟨j0, hj0⟩
                    let c' : Fin k → ℕ := fun x => if c x = c j0 then c i0 else c x
                    refine ⟨c', ?_, ?_⟩
                    · have hm : (Finset.univ.image c).card ≤ (Finset.univ.image c').card + 1 :=
                        merge_image_card c (c i0) (c j0)
                      rw [hfilt1]; omega
                    · intro w hw h0 i j hi hj
                      by_cases hlt : w < n + r
                      · have heq := hcol w hlt h0 i j hi hj
                        simp [c', heq]
                      · have hweq : w = n + r := by omega
                        subst hweq
                        rw [hval_eval (T i) (hT i), hins, hor] at hi
                        rw [hval_eval (T j) (hT j), hins, hor] at hj
                        simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
                          id_eq, Bool.or_false, Bool.or_eq_true] at hi hj
                        have hci : c' i = c i0 := by
                          rcases hi with hiu | hiv
                          · have := hcol u hult h0_uv.1 i i0 hiu hi0
                            dsimp only [c']; split_ifs <;> omega
                          · have := hcol v hvlt h0_uv.2 i j0 hiv hj0
                            dsimp only [c']; simp [this]
                        have hcj : c' j = c i0 := by
                          rcases hj with hju | hjv
                          · have := hcol u hult h0_uv.1 j i0 hju hi0
                            dsimp only [c']; split_ifs <;> omega
                          · have := hcol v hvlt h0_uv.2 j j0 hjv hj0
                            dsimp only [c']; simp [this]
                        rw [hci, hcj]
                  · refine ⟨c, by rw [hfilt1]; omega, ?_⟩
                    intro w hw h0 i j hi hj
                    by_cases hlt : w < n + r
                    · exact hcol w hlt h0 i j hi hj
                    · have hweq : w = n + r := by omega
                      subst hweq
                      rw [hval_eval (T i) (hT i), hins, hor] at hi
                      rw [hval_eval (T j) (hT j), hins, hor] at hj
                      simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
                        id_eq, Bool.or_false, Bool.or_eq_true] at hi hj
                      rcases hi with hiu | hiv
                      · rcases hj with hju | hjv
                        · exact hcol u hult h0_uv.1 i j hiu hju
                        · exact absurd ⟨j, hjv⟩ hexv
                      · exact absurd ⟨i, hiv⟩ hexv
                · refine ⟨c, by rw [hfilt1]; omega, ?_⟩
                  intro w hw h0 i j hi hj
                  by_cases hlt : w < n + r
                  · exact hcol w hlt h0 i j hi hj
                  · have hweq : w = n + r := by omega
                    subst hweq
                    rw [hval_eval (T i) (hT i), hins, hor] at hi
                    rw [hval_eval (T j) (hT j), hins, hor] at hj
                    simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
                      id_eq, Bool.or_false, Bool.or_eq_true] at hi hj
                    rcases hi with hiu | hiv
                    · exact absurd ⟨i, hiu⟩ hexu
                    · rcases hj with hju | hjv
                      · exact absurd ⟨j, hju⟩ hexu
                      · exact hcol v hvlt h0_uv.2 i j hiv hjv
      · refine ⟨c, by rw [hfilt]; omega, ?_⟩
        intro w hw h0 i j hi hj
        by_cases hlt : w < n + r
        · exact hcol w hlt h0 i j hi hj
        · have hweq : w = n + r := by omega
          subst hweq
          exact absurd h0 hw0
  rcases hinv M.gates.length le_rfl with ⟨c, hcard, hcol⟩
  rw [List.take_length] at hcard
  have hconst : ∀ i : Fin k, c i = c ⟨0, by omega⟩ :=
    fun i => hcol q hq hq0 i ⟨0, by omega⟩ (hqT i) (hqT ⟨0, by omega⟩)
  have himg : Finset.univ.image c = {c ⟨0, by omega⟩} := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; exact hconst i
    · rintro rfl; exact ⟨⟨0, by omega⟩, rfl⟩
  rw [himg, Finset.card_singleton] at hcard
  unfold nOr
  omega

lemma monotone_nAnd_lower {n k : ℕ} (hk : 1 ≤ k) (M : Circuit)
    (hmono : ∀ g ∈ M.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (hrb : PEqualNP.MetaComplexity.NestedCover.ReadsBack n M)
    (x0 : List Bool) (hx0 : x0.length = n)
    (T : Fin k → List Bool) (hT : ∀ i, (T i).length = n)
    (hinit : ∀ w < n, x0.getD w false = true →
      ∀ i j : Fin k, (T i).getD w false = false → (T j).getD w false = false → i = j)
    (p : ℕ) (hp : p < n + M.gates.length)
    (hp0 : (M.wires x0).getD p false = true)
    (hpT : ∀ i : Fin k, (M.wires (T i)).getD p false = false) :
    k - 1 ≤ nAnd M := by
  have hinv : ∀ r ≤ M.gates.length, ∃ c : Fin k → ℕ,
      k ≤ (Finset.univ.image c).card +
        ((M.gates.take r).filter (fun g => decide (g.op = GateOp.and ∧ g.inputs.length = 2))).length ∧
      ∀ w < n + r, (M.wires x0).getD w false = true →
        ∀ i j : Fin k, (M.wires (T i)).getD w false = false → (M.wires (T j)).getD w false = false →
          c i = c j := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨fun i => i.val, ?_, ?_⟩
      · simp only [List.take_zero, List.filter_nil, List.length_nil, add_zero]
        rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_fin]
      · intro w hw h0 i j hi hj
        rw [circuit_wires_eq, wiresPrefix_getD_prefix _ x0 w (by omega)] at h0
        rw [circuit_wires_eq, wiresPrefix_getD_prefix _ (T i) w (by rw [hT]; omega)] at hi
        rw [circuit_wires_eq, wiresPrefix_getD_prefix _ (T j) w (by rw [hT]; omega)] at hj
        exact congrArg Fin.val (hinit w (by omega) h0 i j hi hj)
    | succ r ih =>
      intro hr
      rcases ih (by omega) with ⟨c, hcard, hcol⟩
      let g := M.gates.getD r ⟨GateOp.or, []⟩
      have htake : M.gates.take (r + 1) = M.gates.take r ++ [g] := by
        exact List.take_succ_eq_append_getElem (by omega : r < M.gates.length) ▸ by
          simp [g, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : r < M.gates.length)]
      have hfilt : ((M.gates.take (r + 1)).filter (fun g => decide (g.op = GateOp.and ∧ g.inputs.length = 2))).length =
          ((M.gates.take r).filter (fun g => decide (g.op = GateOp.and ∧ g.inputs.length = 2))).length +
          (if g.op = GateOp.and ∧ g.inputs.length = 2 then 1 else 0) := by
        rw [htake, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
        by_cases h : g.op = GateOp.and ∧ g.inputs.length = 2 <;> simp [h]
      have hval_eval : ∀ x : List Bool, x.length = n →
          (M.wires x).getD (n + r) false = g.op.eval (g.inputs.map fun u => (M.wires x).getD u false) := by
        intro x hx
        rw [circuit_wires_eq, ← hx, wiresPrefix_getD_gate M.gates x r (by omega)]
        congr 1
        refine List.map_congr_left fun u hu => ?_
        have hult : u < n + r := hrb r (by omega) u hu
        exact (wiresPrefix_getD_eq_take M.gates x r u (by omega) (by omega)).symm
      have hg_mem : g ∈ M.gates := by
        simp only [g, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : r < M.gates.length), Option.getD_some]
        exact List.getElem_mem _
      rcases hmono g hg_mem with ⟨hop, hglen⟩
      by_cases hw0 : (M.wires x0).getD (n + r) false = true
      · cases hins : g.inputs with
        | nil =>
          refine ⟨c, by rw [hfilt]; omega, ?_⟩
          intro w hw h0 i j hi hj
          by_cases hlt : w < n + r
          · exact hcol w hlt h0 i j hi hj
          · have hweq : w = n + r := by omega
            subst hweq
            rw [hval_eval (T i) (hT i), hins] at hi
            rw [hval_eval x0 hx0, hins] at h0
            rcases hop with h | h <;> simp [h, GateOp.eval] at h0 hi
        | cons u rest =>
          cases rest with
          | nil =>
            refine ⟨c, by rw [hfilt]; omega, ?_⟩
            intro w hw h0 i j hi hj
            by_cases hlt : w < n + r
            · exact hcol w hlt h0 i j hi hj
            · have hweq : w = n + r := by omega
              subst hweq
              have hult : u < n + r := hrb r (by omega) u (by change u ∈ g.inputs; simp [hins])
              rw [hval_eval x0 hx0, hins] at h0
              rw [hval_eval (T i) (hT i), hins] at hi
              rw [hval_eval (T j) (hT j), hins] at hj
              rcases hop with h | h <;> simp [h, GateOp.eval] at h0 hi hj
              · exact hcol u hult h0 i j hi hj
              · exact hcol u hult h0 i j hi hj
          | cons v rest2 =>
            cases rest2 with
            | cons _ _ => simp [hins] at hglen
            | nil =>
              have hult : u < n + r := hrb r (by omega) u (by change u ∈ g.inputs; simp [hins])
              have hvlt : v < n + r := hrb r (by omega) v (by change v ∈ g.inputs; simp [hins])
              rcases hop with hand | hor
              ·
                have h0_uv := hw0
                rw [hval_eval x0 hx0, hins, hand] at h0_uv
                simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
                  id_eq, Bool.and_true, Bool.and_eq_true] at h0_uv
                have hfilt1 : ((M.gates.take (r + 1)).filter (fun g => decide (g.op = GateOp.and ∧ g.inputs.length = 2))).length =
                    ((M.gates.take r).filter (fun g => decide (g.op = GateOp.and ∧ g.inputs.length = 2))).length + 1 := by
                  rw [hfilt, if_pos ⟨hand, by simp [hins]⟩]
                by_cases hexu : ∃ i0 : Fin k, (M.wires (T i0)).getD u false = false
                · by_cases hexv : ∃ j0 : Fin k, (M.wires (T j0)).getD v false = false
                  · rcases hexu with ⟨i0, hi0⟩
                    rcases hexv with ⟨j0, hj0⟩
                    let c' : Fin k → ℕ := fun x => if c x = c j0 then c i0 else c x
                    refine ⟨c', ?_, ?_⟩
                    · have hm : (Finset.univ.image c).card ≤ (Finset.univ.image c').card + 1 :=
                        merge_image_card c (c i0) (c j0)
                      rw [hfilt1]; omega
                    · intro w hw h0 i j hi hj
                      by_cases hlt : w < n + r
                      · have heq := hcol w hlt h0 i j hi hj
                        simp [c', heq]
                      · have hweq : w = n + r := by omega
                        subst hweq
                        rw [hval_eval (T i) (hT i), hins, hand] at hi
                        rw [hval_eval (T j) (hT j), hins, hand] at hj
                        simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
                          id_eq, Bool.and_true, Bool.and_eq_false_iff] at hi hj
                        have hci : c' i = c i0 := by
                          rcases hi with hiu | hiv
                          · have := hcol u hult h0_uv.1 i i0 hiu hi0
                            dsimp only [c']; split_ifs <;> omega
                          · have := hcol v hvlt h0_uv.2 i j0 hiv hj0
                            dsimp only [c']; simp [this]
                        have hcj : c' j = c i0 := by
                          rcases hj with hju | hjv
                          · have := hcol u hult h0_uv.1 j i0 hju hi0
                            dsimp only [c']; split_ifs <;> omega
                          · have := hcol v hvlt h0_uv.2 j j0 hjv hj0
                            dsimp only [c']; simp [this]
                        rw [hci, hcj]
                  · refine ⟨c, by rw [hfilt1]; omega, ?_⟩
                    intro w hw h0 i j hi hj
                    by_cases hlt : w < n + r
                    · exact hcol w hlt h0 i j hi hj
                    · have hweq : w = n + r := by omega
                      subst hweq
                      rw [hval_eval (T i) (hT i), hins, hand] at hi
                      rw [hval_eval (T j) (hT j), hins, hand] at hj
                      simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
                        id_eq, Bool.and_true, Bool.and_eq_false_iff] at hi hj
                      rcases hi with hiu | hiv
                      · rcases hj with hju | hjv
                        · exact hcol u hult h0_uv.1 i j hiu hju
                        · exact absurd ⟨j, hjv⟩ hexv
                      · exact absurd ⟨i, hiv⟩ hexv
                · refine ⟨c, by rw [hfilt1]; omega, ?_⟩
                  intro w hw h0 i j hi hj
                  by_cases hlt : w < n + r
                  · exact hcol w hlt h0 i j hi hj
                  · have hweq : w = n + r := by omega
                    subst hweq
                    rw [hval_eval (T i) (hT i), hins, hand] at hi
                    rw [hval_eval (T j) (hT j), hins, hand] at hj
                    simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
                      id_eq, Bool.and_true, Bool.and_eq_false_iff] at hi hj
                    rcases hi with hiu | hiv
                    · exact absurd ⟨i, hiu⟩ hexu
                    · rcases hj with hju | hjv
                      · exact absurd ⟨j, hju⟩ hexu
                      · exact hcol v hvlt h0_uv.2 i j hiv hjv
              ·
                refine ⟨c, by rw [hfilt]; omega, ?_⟩
                intro w hw h0 i j hi hj
                by_cases hlt : w < n + r
                · exact hcol w hlt h0 i j hi hj
                · have hweq : w = n + r := by omega
                  subst hweq
                  rw [hval_eval x0 hx0, hins, hor] at h0
                  rw [hval_eval (T i) (hT i), hins, hor] at hi
                  rw [hval_eval (T j) (hT j), hins, hor] at hj
                  simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
                    id_eq, Bool.or_false, Bool.or_eq_true, Bool.or_eq_false_iff] at h0 hi hj
                  rcases h0 with hu0 | hv0
                  · exact hcol u hult hu0 i j hi.1 hj.1
                  · exact hcol v hvlt hv0 i j hi.2 hj.2
      · refine ⟨c, by rw [hfilt]; omega, ?_⟩
        intro w hw h0 i j hi hj
        by_cases hlt : w < n + r
        · exact hcol w hlt h0 i j hi hj
        · have hweq : w = n + r := by omega
          subst hweq
          exact absurd h0 hw0
  rcases hinv M.gates.length le_rfl with ⟨c, hcard, hcol⟩
  rw [List.take_length] at hcard
  have hconst : ∀ i : Fin k, c i = c ⟨0, by omega⟩ :=
    fun i => hcol p hp hp0 i ⟨0, by omega⟩ (hpT i) (hpT ⟨0, by omega⟩)
  have himg : Finset.univ.image c = {c ⟨0, by omega⟩} := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; exact hconst i
    · rintro rfl; exact ⟨⟨0, by omega⟩, rfl⟩
  rw [himg, Finset.card_singleton] at hcard
  unfold nAnd
  omega

lemma disjoint_counts_le_size (C : Circuit) :
    nAnd C + nOr C + PEqualNP.NotBracket.notCount C ≤ C.size := by
  unfold nAnd nOr PEqualNP.NotBracket.notCount Circuit.size
  have h : ∀ l : List Gate,
      (l.filter (fun g => decide (g.op = GateOp.and ∧ g.inputs.length = 2))).length +
      (l.filter (fun g => decide (g.op = GateOp.or ∧ g.inputs.length = 2))).length +
      (l.filter (fun g => decide (g.op = GateOp.not))).length ≤ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons g rest ih =>
      simp only [List.filter_cons, List.length_cons]
      cases hg : g.op <;> by_cases hlen : g.inputs.length = 2 <;>
        simp only [hlen, decide_true, decide_false, and_true, and_false, true_and, false_and,
          ↓reduceIte, List.length_cons, reduceCtorEq] <;> omega
  have hnot_eq : (C.gates.filter (fun g => decide (g.op = GateOp.not))).length =
      (C.gates.filter (fun g => @decide (g.op = GateOp.not) (PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq g.op GateOp.not))).length := by
    congr 1
    refine List.filter_congr fun g _ => ?_
    by_cases h' : g.op = GateOp.not <;> simp [h']
  have hC := h C.gates
  omega

lemma getD_inp {m : ℕ} (x y : Fin m → Bool) (w : ℕ) :
    (List.ofFn x ++ List.ofFn y ++ [false, true]).getD w false =
      if h1 : w < m then x ⟨w, h1⟩
      else if h2 : w < 2 * m then y ⟨w - m, by omega⟩
      else if w = 2 * m + 1 then true
      else false := by
  by_cases h1 : w < m
  · rw [dif_pos h1]
    have hl : w < (List.ofFn x).length := by simp [h1]
    rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_left hl]
    simp [h1]
  · rw [dif_neg h1]
    by_cases h2 : w < 2 * m
    · rw [dif_pos h2]
      have hl1 : (List.ofFn x).length ≤ w := by simp; omega
      have hlenx : (List.ofFn x).length = m := by simp
      have hl2 : w - m < (List.ofFn y).length := by simp; omega
      rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right hl1, hlenx,
        List.getElem?_append_left hl2]
      simp [show w - m < m by omega]
    · rw [dif_neg h2]
      have hlen12 : (List.ofFn x ++ List.ofFn y).length = 2 * m := by simp; omega
      have hl12 : (List.ofFn x ++ List.ofFn y).length ≤ w := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hl12, hlen12]
      by_cases h3 : w = 2 * m + 1
      · rw [if_pos h3, show w - 2 * m = 1 by omega]; rfl
      · rw [if_neg h3]
        by_cases h4 : w = 2 * m
        · rw [show w - 2 * m = 0 by omega]; rfl
        · have hge2 : 2 ≤ w - 2 * m := by omega
          rw [List.getElem?_eq_none (by simp; omega)]; rfl

lemma main_proof (m : ℕ) (hm : 2 ≤ m) :
    let realizes := fun (C : Circuit) =>
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * m + 2) C ∧
      ∃ p q : Fin (2 * m + 2 + C.size), ∀ x y : Fin m → Bool,
        let z := C.wires (List.ofFn x ++ List.ofFn y ++ [false, true])
        z.getD p.val false = decide (∀ i, x i = true ∧ y i = true) ∧
        z.getD q.val false = decide (∃ i, x i = true ∧ y i = true)
    (∃ C, realizes C ∧ PEqualNP.NotBracket.notCount C = 0 ∧ C.size = 3 * m - 2) ∧
    ∀ C, realizes C → PEqualNP.NotBracket.notCount C ≤ 1 →
      2 * m - 1 ≤ nAnd C ∧ m - 1 ≤ nOr C ∧
      3 * m - 2 + PEqualNP.NotBracket.notCount C ≤ C.size := by
  intro realizes
  constructor
  · refine ⟨buildCircuit m, ?_, buildCircuit_notCount m, buildCircuit_size m hm⟩
    refine ⟨buildCircuit_fanInTwo m, buildCircuit_readsBack m hm, ?_⟩
    have hsz := buildCircuit_size m hm
    refine ⟨⟨2 * m + 2 + (2 * m - 2), by omega⟩, ⟨2 * m + 2 + (3 * m - 3), by omega⟩, ?_⟩
    intro x y
    exact buildCircuit_correct m hm x y
  · intro C hreal hnot1
    rcases hreal with ⟨hfan, hrb, p, q, hpq⟩
    have hAnd : 2 * m - 1 ≤ nAnd C := by
      let x1 : List Bool := List.ofFn (fun _ : Fin m => true) ++ List.ofFn (fun _ : Fin m => true) ++ [false, true]
      have hx1_len : x1.length = 2 * m + 2 := by simp [x1]; omega
      let M := replaceNot C x1
      rw [← replaceNot_nAnd C x1]
      let tx : Fin (2 * m) → Fin m → Bool := fun idx i =>
        if idx.val < m then decide (i.val ≠ idx.val) else true
      let ty : Fin (2 * m) → Fin m → Bool := fun idx i =>
        if idx.val < m then true else decide (i.val ≠ idx.val - m)
      let T : Fin (2 * m) → List Bool := fun idx =>
        List.ofFn (tx idx) ++ List.ofFn (ty idx) ++ [false, true]
      have hT_len : ∀ idx, (T idx).length = 2 * m + 2 := by
        intro idx; simp [T]; omega
      have hT_le : ∀ idx, ∀ w < (T idx).length, (T idx).getD w false = true → x1.getD w false = true := by
        intro idx w hw htw
        rw [show x1 = List.ofFn (fun _ : Fin m => true) ++ List.ofFn (fun _ : Fin m => true) ++ [false, true] from rfl, getD_inp]
        rw [show T idx = List.ofFn (tx idx) ++ List.ofFn (ty idx) ++ [false, true] from rfl, getD_inp] at htw
        split_ifs at htw ⊢ <;> simp_all
      have hinit : ∀ w < 2 * m + 2, x1.getD w false = true →
          ∀ i j : Fin (2 * m), (T i).getD w false = false → (T j).getD w false = false → i = j := by
        intro w hw hx1w i j hi hj
        rw [show x1 = List.ofFn (fun _ : Fin m => true) ++ List.ofFn (fun _ : Fin m => true) ++ [false, true] from rfl, getD_inp] at hx1w
        have hgetT : ∀ idx : Fin (2 * m), (T idx).getD w false = false → idx.val = w := by
          intro idx hidx
          rw [show T idx = List.ofFn (tx idx) ++ List.ofFn (ty idx) ++ [false, true] from rfl, getD_inp] at hidx
          by_cases h1 : w < m
          · rw [dif_pos h1] at hidx
            dsimp only [tx] at hidx
            by_cases hi1 : idx.val < m
            · rw [if_pos hi1] at hidx
              simp only [decide_eq_false_iff_not, not_not] at hidx
              omega
            · rw [if_neg hi1] at hidx; cases hidx
          · rw [dif_neg h1] at hidx
            by_cases h2 : w < 2 * m
            · rw [dif_pos h2] at hidx
              dsimp only [ty] at hidx
              by_cases hi1 : idx.val < m
              · rw [if_pos hi1] at hidx; cases hidx
              · rw [if_neg hi1] at hidx
                simp only [decide_eq_false_iff_not, not_not] at hidx
                omega
            · rw [dif_neg h2] at hidx
              by_cases h3 : w = 2 * m + 1
              · rw [if_pos h3] at hidx; cases hidx
              · rw [dif_neg h1, dif_neg h2, if_neg h3] at hx1w; cases hx1w
        exact Fin.ext (by rw [hgetT i hi, hgetT j hj])
      have hp0 : (M.wires x1).getD p.val false = true := by
        rw [replaceNot_wires_x0 C x1 (by rw [hx1_len]; exact hrb) p.val (by rw [hx1_len]; exact p.isLt)]
        have h := (hpq (fun _ => true) (fun _ => true)).1
        rw [show x1 = List.ofFn (fun _ : Fin m => true) ++ List.ofFn (fun _ : Fin m => true) ++ [false, true] from rfl, h]
        simp
      have hpT : ∀ idx : Fin (2 * m), (M.wires (T idx)).getD p.val false = false := by
        intro idx
        cases hval : (M.wires (T idx)).getD p.val false
        · rfl
        · exfalso
          have hC_true := replaceNot_le_of_ge C x1 (T idx) (by rw [hT_len, hx1_len]) (hT_le idx)
            hfan (by rw [hx1_len]; exact hrb) hnot1 p.val (by rw [hx1_len]; exact p.isLt) hval
          have h := (hpq (tx idx) (ty idx)).1
          rw [show T idx = List.ofFn (tx idx) ++ List.ofFn (ty idx) ++ [false, true] from rfl, h] at hC_true
          simp only [decide_eq_true_eq] at hC_true
          by_cases hlt : idx.val < m
          · have hbad := (hC_true ⟨idx.val, hlt⟩).1
            simp [tx, hlt] at hbad
          · have hbad := (hC_true ⟨idx.val - m, by omega⟩).2
            simp [ty, hlt] at hbad
      exact monotone_nAnd_lower (by omega) M
        (replaceNot_noNot C x1 hfan)
        (replaceNot_readsBack (2 * m + 2) C x1 hrb)
        x1 hx1_len T hT_len hinit p.val
        (by rw [replaceNot_length]; exact p.isLt) hp0 hpT
    have hOr : m - 1 ≤ nOr C := by
      let x0 : List Bool := List.ofFn (fun _ : Fin m => false) ++ List.ofFn (fun _ : Fin m => false) ++ [false, true]
      have hx0_len : x0.length = 2 * m + 2 := by simp [x0]; omega
      let M := replaceNot C x0
      rw [← replaceNot_nOr C x0]
      let T : Fin m → List Bool := fun idx =>
        List.ofFn (fun i : Fin m => decide (i = idx)) ++
        List.ofFn (fun i : Fin m => decide (i = idx)) ++ [false, true]
      have hT_len : ∀ idx, (T idx).length = 2 * m + 2 := by
        intro idx; simp [T]; omega
      have hx0_le : ∀ idx, ∀ w < x0.length, x0.getD w false = true → (T idx).getD w false = true := by
        intro idx w hw hx0w
        rw [show x0 = List.ofFn (fun _ : Fin m => false) ++ List.ofFn (fun _ : Fin m => false) ++ [false, true] from rfl, getD_inp] at hx0w
        rw [show T idx = List.ofFn (fun i : Fin m => decide (i = idx)) ++ List.ofFn (fun i : Fin m => decide (i = idx)) ++ [false, true] from rfl, getD_inp]
        split_ifs at hx0w ⊢ <;> simp_all
      have hinit : ∀ w < 2 * m + 2, x0.getD w false = false →
          ∀ i j : Fin m, (T i).getD w false = true → (T j).getD w false = true → i = j := by
        intro w hw hx0w i j hi hj
        rw [show x0 = List.ofFn (fun _ : Fin m => false) ++ List.ofFn (fun _ : Fin m => false) ++ [false, true] from rfl, getD_inp] at hx0w
        have hgetT : ∀ idx : Fin m, (T idx).getD w false = true →
            (w < m ∧ idx.val = w) ∨ (m ≤ w ∧ w < 2 * m ∧ idx.val = w - m) := by
          intro idx hidx
          rw [show T idx = List.ofFn (fun i : Fin m => decide (i = idx)) ++ List.ofFn (fun i : Fin m => decide (i = idx)) ++ [false, true] from rfl, getD_inp] at hidx
          by_cases h1 : w < m
          · rw [dif_pos h1] at hidx
            simp only [decide_eq_true_eq] at hidx
            left; exact ⟨h1, by rw [← hidx]⟩
          · rw [dif_neg h1] at hidx
            by_cases h2 : w < 2 * m
            · rw [dif_pos h2] at hidx
              simp only [decide_eq_true_eq] at hidx
              right; exact ⟨by omega, h2, by rw [← hidx]⟩
            · rw [dif_neg h2] at hidx
              by_cases h3 : w = 2 * m + 1
              · rw [dif_neg h1, dif_neg h2, if_pos h3] at hx0w; cases hx0w
              · rw [if_neg h3] at hidx; cases hidx
        rcases hgetT i hi with ⟨h1, hi'⟩ | ⟨h1, h2, hi'⟩
        · rcases hgetT j hj with ⟨_, hj'⟩ | ⟨h3, _, _⟩
          · exact Fin.ext (by omega)
          · omega
        · rcases hgetT j hj with ⟨h3, _⟩ | ⟨_, _, hj'⟩
          · omega
          · exact Fin.ext (by omega)
      have hq0 : (M.wires x0).getD q.val false = false := by
        rw [replaceNot_wires_x0 C x0 (by rw [hx0_len]; exact hrb) q.val (by rw [hx0_len]; exact q.isLt)]
        have h := (hpq (fun _ => false) (fun _ => false)).2
        rw [show x0 = List.ofFn (fun _ : Fin m => false) ++ List.ofFn (fun _ : Fin m => false) ++ [false, true] from rfl, h]
        simp
      have hqT : ∀ idx : Fin m, (M.wires (T idx)).getD q.val false = true := by
        intro idx
        have hC := (hpq (fun i => decide (i = idx)) (fun i => decide (i = idx))).2
        have hC_true : (C.wires (T idx)).getD q.val false = true := by
          rw [show T idx = List.ofFn (fun i => decide (i = idx)) ++ List.ofFn (fun i => decide (i = idx)) ++ [false, true] from rfl, hC]
          simp only [decide_eq_true_eq]
          exact ⟨idx, by simp, by simp⟩
        exact replaceNot_ge_of_le C x0 (T idx)
          (by rw [hx0_len, hT_len]) (hx0_le idx) hfan (by rw [hx0_len]; exact hrb) hnot1
          q.val (by rw [hx0_len]; exact q.isLt) hC_true
      exact monotone_nOr_lower (by omega) M
        (replaceNot_noNot C x0 hfan)
        (replaceNot_readsBack (2 * m + 2) C x0 hrb)
        x0 hx0_len T hT_len hinit q.val
        (by rw [replaceNot_length]; exact q.isLt) hq0 hqT
    have htot := disjoint_counts_le_size C
    exact ⟨hAnd, hOr, by omega⟩

end PEqualNP.Outside.L_lib_24490

theorem PEqualNP.Outside.L_lib_24490 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m : Nat, 2 ≤ m →
  let realizes := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*m+2) C ∧
    ∃ p q : Fin (2*m+2+C.size), ∀ x y : Fin m → Bool,
      let z := C.wires (List.ofFn x ++ List.ofFn y ++ [false,true])
      z.getD p.val false = decide (∀ i, x i = true ∧ y i = true) ∧
      z.getD q.val false = decide (∃ i, x i = true ∧ y i = true)
  let nAnd := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    (C.gates.filter (fun g => decide (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ g.inputs.length = 2))).length
  let nOr := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    (C.gates.filter (fun g => decide (g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2))).length
  (∃ C, realizes C ∧ PEqualNP.NotBracket.notCount C = 0 ∧ C.size = 3*m-2) ∧
  ∀ C, realizes C → PEqualNP.NotBracket.notCount C ≤ 1 →
    2*m-1 ≤ nAnd C ∧ m-1 ≤ nOr C ∧
    3*m-2 + PEqualNP.NotBracket.notCount C ≤ C.size) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro m hm
  have h := PEqualNP.Outside.L_lib_24490.main_proof m hm
  have hdec_eq : ∀ (P : Prop) (d1 d2 : Decidable P), @decide P d1 = @decide P d2 := by
    intro P d1 d2
    cases d1 with
    | isFalse h1 =>
      cases d2 with
      | isFalse _ => rfl
      | isTrue h2 => exact absurd h2 h1
    | isTrue h1 =>
      cases d2 with
      | isFalse h2 => exact absurd h1 h2
      | isTrue _ => rfl
  have hnAnd_eq : ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
      (C.gates.filter (fun g => @decide (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ g.inputs.length = 2) (Classical.propDecidable _))).length =
      PEqualNP.Outside.L_lib_24490.nAnd C := by
    intro C
    unfold PEqualNP.Outside.L_lib_24490.nAnd
    congr 1
    exact List.filter_congr fun g _ => hdec_eq _ _ _
  have hnOr_eq : ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
      (C.gates.filter (fun g => @decide (g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) (Classical.propDecidable _))).length =
      PEqualNP.Outside.L_lib_24490.nOr C := by
    intro C
    unfold PEqualNP.Outside.L_lib_24490.nOr
    congr 1
    exact List.filter_congr fun g _ => hdec_eq _ _ _
  constructor
  · rcases h.1 with ⟨C, ⟨h1, h2, p, q, hpq⟩, hnot, hsz⟩
    refine ⟨C, ⟨h1, h2, p, q, fun x y => ?_⟩, hnot, hsz⟩
    exact ⟨(hpq x y).1.trans (hdec_eq _ _ _), (hpq x y).2.trans (hdec_eq _ _ _)⟩
  · intro C hC hnot
    rcases hC with ⟨h1, h2, p, q, hpq⟩
    have hres := h.2 C ⟨h1, h2, p, q, fun x y =>
      ⟨(hpq x y).1.trans (hdec_eq _ _ _), (hpq x y).2.trans (hdec_eq _ _ _)⟩⟩ hnot
    dsimp only
    rw [hnAnd_eq C, hnOr_eq C]
    exact hres
