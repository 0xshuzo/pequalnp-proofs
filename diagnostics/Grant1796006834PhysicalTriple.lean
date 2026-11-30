import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9792.PartialOwners

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
  PEqualNP.EdgeOwnership PEqualNP.CleanedNonEdge PEqualNP.TopForm PEqualNP.ReadK

private lemma no_four_cycle {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hNoC4 : NoFourCycle G) {a b w1 w2 : Fin n} (hab : a ≠ b) (hw : w1 ≠ w2)
    (haw1 : G.Adj a w1) (haw2 : G.Adj a w2) (hbw1 : G.Adj b w1) (hbw2 : G.Adj b w2) : False := by
  have hle : (Finset.univ.filter fun w => G.Adj a w ∧ G.Adj b w).card ≤ 1 := hNoC4 a b hab
  have h1 : w1 ∈ Finset.univ.filter fun w => G.Adj a w ∧ G.Adj b w := by
    simp [haw1, hbw1]
  have h2 : w2 ∈ Finset.univ.filter fun w => G.Adj a w ∧ G.Adj b w := by
    simp [haw2, hbw2]
  have hgt : 1 < (Finset.univ.filter fun w => G.Adj a w ∧ G.Adj b w).card :=
    Finset.one_lt_card.mpr ⟨w1, h1, w2, h2, hw⟩
  omega

private lemma foldl_append_length {α β : Type*} (f : List β → α → β) (l : List α) (acc : List β) :
    (l.foldl (fun w g => w ++ [f w g]) acc).length = acc.length + l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, List.length_append, List.length_singleton]
    omega

private lemma foldl_append_getD_lt {α β : Type*} (f : List β → α → β) (l : List α) (acc : List β)
    (d : β) (k : ℕ) (hk : k < acc.length) :
    (l.foldl (fun w g => w ++ [f w g]) acc).getD k d = acc.getD k d := by
  induction l generalizing acc with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    have hk' : k < (acc ++ [f acc a]).length := by
      rw [List.length_append, List.length_singleton]
      omega
    rw [ih (acc ++ [f acc a]) hk']
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left hk]

private lemma foldl_append_getD_gate {α β : Type*} (f : List β → α → β) (l : List α) (acc : List β)
    (d : β) (j : ℕ) (hj : j < l.length) (defaultA : α) :
    (l.foldl (fun w g => w ++ [f w g]) acc).getD (acc.length + j) d =
      f ((l.take j).foldl (fun w g => w ++ [f w g]) acc) (l.getD j defaultA) := by
  have hsplit : l = l.take j ++ l[j] :: l.drop (j + 1) := by
    have h1 := (List.take_append_drop j l).symm
    have h2 : l.drop j = l[j] :: l.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [← h2]
    exact h1
  have hget : l.getD j defaultA = l[j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rfl
  rw [hget]
  conv_lhs => rw [hsplit]
  rw [List.foldl_append, List.foldl_cons]
  set pre := (l.take j).foldl (fun w g => w ++ [f w g]) acc
  have hprelen : pre.length = acc.length + j := by
    rw [foldl_append_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
  have hlt : acc.length + j < (pre ++ [f pre l[j]]).length := by
    rw [List.length_append, List.length_singleton, hprelen]
    omega
  rw [foldl_append_getD_lt f (l.drop (j + 1)) (pre ++ [f pre l[j]]) d (acc.length + j) hlt]
  rw [List.getD_eq_getElem?_getD, ← hprelen]
  simp

private lemma foldl_append_take_getD {α β : Type*} (f : List β → α → β) (l : List α) (acc : List β)
    (d : β) (j i : ℕ) (hj : j ≤ l.length) (hi : i < acc.length + j) :
    ((l.take j).foldl (fun w g => w ++ [f w g]) acc).getD i d =
      (l.foldl (fun w g => w ++ [f w g]) acc).getD i d := by
  have hsplit : l = l.take j ++ l.drop j := (List.take_append_drop j l).symm
  conv_rhs => rw [hsplit, List.foldl_append]
  have hprelen : ((l.take j).foldl (fun w g => w ++ [f w g]) acc).length = acc.length + j := by
    rw [foldl_append_length, List.length_take, Nat.min_eq_left hj]
  rw [foldl_append_getD_lt f (l.drop j) _ d i (hprelen ▸ hi)]

private lemma inputs_eq_pair {n : ℕ} {C : Circuit} (hAO : IsAO2 n C)
    {j : ℕ} (hj : j < C.gates.length) :
    (gateAt C j).inputs = [opnd C j 0, opnd C j 1] := by
  have hmem : gateAt C j ∈ C.gates := by
    unfold gateAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    exact List.getElem_mem hj
  have hlen : (gateAt C j).inputs.length = 2 := hAO.2.2 _ hmem
  unfold opnd
  rcases h : (gateAt C j).inputs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩
  · simp [h] at hlen
  · simp [h] at hlen
  · simp
  · simp [h] at hlen

private lemma opnd_mem_inputs {n : ℕ} {C : Circuit} (hAO : IsAO2 n C)
    {j : ℕ} (hj : j < C.gates.length) (b : Fin 2) :
    opnd C j b ∈ (gateAt C j).inputs := by
  rw [inputs_eq_pair hAO hj]
  fin_cases b <;> simp

private lemma opnd_lt {n : ℕ} {C : Circuit} (hAO : IsAO2 n C)
    {j : ℕ} (hj : j < C.gates.length) (b : Fin 2) :
    opnd C j b < n + j :=
  hAO.2.1 j hj _ (opnd_mem_inputs hAO hj b)

private lemma wires_length (n : ℕ) (C : Circuit) (x : Fin n → Bool) :
    (C.wires (List.ofFn x)).length = n + C.gates.length := by
  unfold Circuit.wires
  rw [foldl_append_length, List.length_ofFn]

private lemma wireVal_input {n : ℕ} (C : Circuit) (i : Fin n) (x : Fin n → Bool) :
    wireVal n C i.val x = x i := by
  unfold wireVal Circuit.wires
  have hi : i.val < (List.ofFn x).length := by rw [List.length_ofFn]; exact i.isLt
  rw [foldl_append_getD_lt _ C.gates (List.ofFn x) false i.val hi]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  simp

private lemma wireVal_ge {n : ℕ} (C : Circuit) {w : ℕ} (hw : n + C.gates.length ≤ w)
    (x : Fin n → Bool) :
    wireVal n C w x = false := by
  unfold wireVal
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
  · rfl
  · rw [wires_length]; exact hw

private lemma wireVal_gate {n : ℕ} {C : Circuit} (hAO : IsAO2 n C)
    {j : ℕ} (hj : j < C.gates.length) (x : Fin n → Bool) :
    wireVal n C (n + j) x =
      (gateAt C j).op.eval ((gateAt C j).inputs.map fun w => wireVal n C w x) := by
  unfold wireVal Circuit.wires
  have hgate := foldl_append_getD_gate
    (fun w g => g.op.eval (g.inputs.map fun i => w.getD i false))
    C.gates (List.ofFn x) false j hj ⟨GateOp.or, []⟩
  rw [List.length_ofFn] at hgate
  rw [hgate]
  change (gateAt C j).op.eval
      ((gateAt C j).inputs.map fun i =>
        ((C.gates.take j).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
          (List.ofFn x)).getD i false) =
    (gateAt C j).op.eval
      ((gateAt C j).inputs.map fun i =>
        (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
          (List.ofFn x)).getD i false)
  congr 1
  apply List.map_congr_left
  intro i hi
  have hilt : i < (List.ofFn x).length + j := by
    rw [List.length_ofFn]
    exact hAO.2.1 j hj i hi
  exact foldl_append_take_getD _ C.gates (List.ofFn x) false j i (Nat.le_of_lt hj) hilt

private lemma wireVal_and {n : ℕ} {C : Circuit} (hAO : IsAO2 n C)
    {j : ℕ} (hj : j < C.gates.length) (hop : (gateAt C j).op = GateOp.and) (x : Fin n → Bool) :
    wireVal n C (n + j) x =
      (wireVal n C (opnd C j 0) x && wireVal n C (opnd C j 1) x) := by
  rw [wireVal_gate hAO hj, hop, inputs_eq_pair hAO hj]
  simp [GateOp.eval]

private lemma wireVal_or {n : ℕ} {C : Circuit} (hAO : IsAO2 n C)
    {j : ℕ} (hj : j < C.gates.length) (hop : (gateAt C j).op = GateOp.or) (x : Fin n → Bool) :
    wireVal n C (n + j) x =
      (wireVal n C (opnd C j 0) x || wireVal n C (opnd C j 1) x) := by
  rw [wireVal_gate hAO hj, hop, inputs_eq_pair hAO hj]
  simp [GateOp.eval]

private lemma circuitFun_eq_wireVal {n : ℕ} (C : Circuit) (x : Fin n → Bool) :
    circuitFun n C x = wireVal n C C.output x := rfl

private lemma orSets_length (n : ℕ) (C : Circuit) :
    (orSets n C).length = C.gates.length := by
  unfold orSets orStep
  rw [foldl_append_length]
  simp

private lemma orSets_getD_ge (n : ℕ) (C : Circuit) {j : ℕ} (hj : C.gates.length ≤ j) :
    (orSets n C).getD j [] = [] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
  · rfl
  · rw [orSets_length]; exact hj

private lemma orSets_getD_lt_or (n : ℕ) (C : Circuit) {j : ℕ} (hj : j < C.gates.length)
    (hop : (gateAt C j).op = GateOp.or) :
    (orSets n C).getD j [] =
      j :: ((gateAt C j).inputs.filter (fun w => decide (n ≤ w ∧ w < n + j))).flatMap
        (fun w => (orSets n C).getD (w - n) []) := by
  let _ : DecidableEq GateOp := gateOpDecEq
  unfold orSets orStep
  have h := foldl_append_getD_gate
    (fun cs (g : Gate) => cs.length :: (if g.op = GateOp.or then
      (g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + cs.length))).flatMap
        (fun w => cs.getD (w - n) [])
      else []))
    C.gates [] [] j hj ⟨GateOp.or, []⟩
  simp only [List.length_nil, Nat.zero_add] at h
  rw [h]
  set pre := (C.gates.take j).foldl
    (fun cs (g : Gate) => cs ++ [cs.length :: (if g.op = GateOp.or then
      (g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + cs.length))).flatMap
        (fun w => cs.getD (w - n) [])
      else [])]) []
  have hprelen : pre.length = j := by
    rw [foldl_append_length, List.length_nil, Nat.zero_add, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hj)]
  change pre.length :: (if (gateAt C j).op = GateOp.or then
      ((gateAt C j).inputs.filter (fun w => decide (n ≤ w ∧ w < n + pre.length))).flatMap
        (fun w => pre.getD (w - n) [])
      else []) = _
  rw [hprelen, ite_eq_left_of_eq_true _ _ (eq_true hop)]
  congr 1
  apply List.flatMap_congr
  intro w hw
  rw [List.mem_filter, decide_eq_true_eq] at hw
  have hlt : w - n < ([] : List (List ℕ)).length + j := by simp; omega
  exact foldl_append_take_getD _ C.gates [] [] j (w - n) (Nat.le_of_lt hj) hlt

private lemma orSets_getD_lt_not_or (n : ℕ) (C : Circuit) {j : ℕ} (hj : j < C.gates.length)
    (hop : (gateAt C j).op ≠ GateOp.or) :
    (orSets n C).getD j [] = [j] := by
  let _ : DecidableEq GateOp := gateOpDecEq
  unfold orSets orStep
  have h := foldl_append_getD_gate
    (fun cs (g : Gate) => cs.length :: (if g.op = GateOp.or then
      (g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + cs.length))).flatMap
        (fun w => cs.getD (w - n) [])
      else []))
    C.gates [] [] j hj ⟨GateOp.or, []⟩
  simp only [List.length_nil, Nat.zero_add] at h
  rw [h]
  set pre := (C.gates.take j).foldl
    (fun cs (g : Gate) => cs ++ [cs.length :: (if g.op = GateOp.or then
      (g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + cs.length))).flatMap
        (fun w => cs.getD (w - n) [])
      else [])]) []
  have hprelen : pre.length = j := by
    rw [foldl_append_length, List.length_nil, Nat.zero_add, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hj)]
  change pre.length :: (if (gateAt C j).op = GateOp.or then
      ((gateAt C j).inputs.filter (fun w => decide (n ≤ w ∧ w < n + pre.length))).flatMap
        (fun w => pre.getD (w - n) [])
      else []) = [j]
  rw [hprelen, ite_eq_right_of_eq_false _ _ (eq_false hop)]

private lemma orReaches_iff {n : ℕ} {C : Circuit} (hAO : IsAO2 n C) (w g : ℕ) :
    OrReaches n C w g ↔
      ∃ j < C.gates.length, w = n + j ∧
        (g = j ∨ ((gateAt C j).op = GateOp.or ∧ ∃ b : Fin 2, OrReaches n C (opnd C j b) g)) := by
  constructor
  · rintro ⟨hnw, hmem⟩
    have hlt : w - n < C.gates.length := by
      by_contra hge
      push Not at hge
      rw [orSets_getD_ge n C hge] at hmem
      simp at hmem
    refine ⟨w - n, hlt, by omega, ?_⟩
    by_cases hop : (gateAt C (w - n)).op = GateOp.or
    · rw [orSets_getD_lt_or n C hlt hop, List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · exact Or.inl rfl
      · right
        rw [List.mem_flatMap] at hmem
        rcases hmem with ⟨u, hu, hgu⟩
        rw [List.mem_filter, decide_eq_true_eq] at hu
        rw [inputs_eq_pair hAO hlt] at hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu.1 with rfl | rfl
        · exact ⟨hop, 0, hu.2.1, hgu⟩
        · exact ⟨hop, 1, hu.2.1, hgu⟩
    · rw [orSets_getD_lt_not_or n C hlt hop, List.mem_singleton] at hmem
      exact Or.inl hmem
  · rintro ⟨j, hj, rfl, hcase⟩
    refine ⟨Nat.le_add_right n j, ?_⟩
    rw [Nat.add_sub_cancel_left]
    rcases hcase with rfl | ⟨hop, b, hnu, hgu⟩
    · by_cases hop : (gateAt C g).op = GateOp.or
      · rw [orSets_getD_lt_or n C hj hop]; exact List.mem_cons_self
      · rw [orSets_getD_lt_not_or n C hj hop]; exact List.mem_singleton_self g
    · rw [orSets_getD_lt_or n C hj hop, List.mem_cons]
      right
      rw [List.mem_flatMap]
      refine ⟨opnd C j b, ?_, hgu⟩
      rw [List.mem_filter, decide_eq_true_eq]
      exact ⟨opnd_mem_inputs hAO hj b, hnu, opnd_lt hAO hj b⟩

private lemma orReaches_self {n : ℕ} {C : Circuit} (hAO : IsAO2 n C)
    {j : ℕ} (hj : j < C.gates.length) :
    OrReaches n C (n + j) j :=
  (orReaches_iff hAO (n + j) j).mpr ⟨j, hj, rfl, Or.inl rfl⟩

private lemma orReaches_le {n : ℕ} {C : Circuit} (hAO : IsAO2 n C) :
    ∀ w g : ℕ, OrReaches n C w g → n + g ≤ w ∧ g < C.gates.length := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro g hwg
    rw [orReaches_iff hAO] at hwg
    rcases hwg with ⟨j, hj, rfl, rfl | ⟨_, b, hb⟩⟩
    · exact ⟨le_rfl, hj⟩
    · have hlt : opnd C j b < n + j := opnd_lt hAO hj b
      have hrec := ih _ hlt g hb
      exact ⟨by omega, hrec.2⟩

private lemma orReaches_trans {n : ℕ} {C : Circuit} (hAO : IsAO2 n C) :
    ∀ w g h : ℕ, OrReaches n C w g → OrReaches n C (n + g) h → OrReaches n C w h := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro g h hwg hgh
    rw [orReaches_iff hAO] at hwg
    rcases hwg with ⟨j, hj, rfl, rfl | ⟨hop, b, hb⟩⟩
    · exact hgh
    · have hrec := ih _ (opnd_lt hAO hj b) g h hb hgh
      exact (orReaches_iff hAO (n + j) h).mpr ⟨j, hj, rfl, Or.inr ⟨hop, b, hrec⟩⟩

private lemma orReaches_parent {n : ℕ} {C : Circuit} (hAO : IsAO2 n C) :
    ∀ w g : ℕ, OrReaches n C w g →
      w = n + g ∨
        ∃ h < C.gates.length, (gateAt C h).op = GateOp.or ∧ OrReaches n C w h ∧
          ∃ b : Fin 2, opnd C h b = n + g := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro g hwg
    rw [orReaches_iff hAO] at hwg
    rcases hwg with ⟨j, hj, rfl, rfl | ⟨hop, b, hb⟩⟩
    · exact Or.inl rfl
    · right
      rcases ih _ (opnd_lt hAO hj b) g hb with hEq | ⟨h, hh, hhop, hreach, b', hb'⟩
      · exact ⟨j, hj, hop, orReaches_self hAO hj, b, hEq⟩
      · exact ⟨h, hh, hhop, (orReaches_iff hAO (n + j) h).mpr ⟨j, hj, rfl, Or.inr ⟨hop, b, hreach⟩⟩, b', hb'⟩

private lemma wireVal_of_orReaches {n : ℕ} {C : Circuit} (hAO : IsAO2 n C) :
    ∀ w g : ℕ, OrReaches n C w g →
      ∀ x : Fin n → Bool, wireVal n C (n + g) x = true → wireVal n C w x = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro g hwg x hxg
    rw [orReaches_iff hAO] at hwg
    rcases hwg with ⟨j, hj, rfl, rfl | ⟨hop, b, hb⟩⟩
    · exact hxg
    · have hsub := ih _ (opnd_lt hAO hj b) g hb x hxg
      rw [wireVal_or hAO hj hop, Bool.or_eq_true]
      fin_cases b
      · exact Or.inl hsub
      · exact Or.inr hsub

private lemma orIn_input {n : ℕ} {C : Circuit} (i : Fin n) :
    orIn n C i.val = {i} := by
  ext u
  unfold orIn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro (hu | ⟨k, _, ⟨hni, _⟩, _, _⟩)
    · exact Fin.ext hu
    · omega
  · rintro rfl
    exact Or.inl rfl

private lemma orIn_ge {n : ℕ} {C : Circuit} (hAO : IsAO2 n C) {w : ℕ}
    (hw : n + C.gates.length ≤ w) :
    orIn n C w = ∅ := by
  ext u
  unfold orIn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  rintro (hu | ⟨k, _, hwk, _, _⟩)
  · omega
  · rw [orReaches_iff hAO] at hwk
    rcases hwk with ⟨j, hj, rfl, _⟩
    omega

private lemma orIn_and {n : ℕ} {C : Circuit} (hAO : IsAO2 n C) {j : ℕ}
    (hj : j < C.gates.length) (hop : (gateAt C j).op = GateOp.and) :
    orIn n C (n + j) = ∅ := by
  ext u
  unfold orIn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  rintro (hu | ⟨k, _, hjk, hkop, _⟩)
  · omega
  · rw [orReaches_iff hAO] at hjk
    rcases hjk with ⟨j', _, heq, hcase⟩
    have hjj' : j' = j := by omega
    subst hjj'
    rcases hcase with rfl | ⟨hor, _⟩
    · rw [hop] at hkop; cases hkop
    · rw [hop] at hor; cases hor

private lemma orIn_or {n : ℕ} {C : Circuit} (hAO : IsAO2 n C) {j : ℕ}
    (hj : j < C.gates.length) (hop : (gateAt C j).op = GateOp.or) :
    orIn n C (n + j) = orIn n C (opnd C j 0) ∪ orIn n C (opnd C j 1) := by
  ext u
  unfold orIn
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (hu | ⟨k, hk, hjk, hkop, huk⟩)
    · omega
    · rw [orReaches_iff hAO] at hjk
      rcases hjk with ⟨j', _, heq, hcase⟩
      have hjj' : j' = j := by omega
      subst hjj'
      rcases hcase with rfl | ⟨_, b, hb⟩
      · rw [inputs_eq_pair hAO hj] at huk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at huk
        rcases huk with h0 | h1
        · exact Or.inl (Or.inl h0)
        · exact Or.inr (Or.inl h1)
      · fin_cases b
        · exact Or.inl (Or.inr ⟨k, hk, hb, hkop, huk⟩)
        · exact Or.inr (Or.inr ⟨k, hk, hb, hkop, huk⟩)
  · rintro ((h0 | ⟨k, hk, h0k, hkop, huk⟩) | (h1 | ⟨k, hk, h1k, hkop, huk⟩))
    · right
      refine ⟨j, hj, orReaches_self hAO hj, hop, ?_⟩
      rw [h0]
      exact opnd_mem_inputs hAO hj 0
    · right
      refine ⟨k, hk, ?_, hkop, huk⟩
      exact (orReaches_iff hAO (n + j) k).mpr ⟨j, hj, rfl, Or.inr ⟨hop, 0, h0k⟩⟩
    · right
      refine ⟨j, hj, orReaches_self hAO hj, hop, ?_⟩
      rw [h1]
      exact opnd_mem_inputs hAO hj 1
    · right
      refine ⟨k, hk, ?_, hkop, huk⟩
      exact (orReaches_iff hAO (n + j) k).mpr ⟨j, hj, rfl, Or.inr ⟨hop, 1, h1k⟩⟩

private lemma orIn_subset_of_orReaches {n : ℕ} {C : Circuit} (hAO : IsAO2 n C)
    {w g : ℕ} (hwg : OrReaches n C w g) :
    orIn n C (n + g) ⊆ orIn n C w := by
  intro u hu
  unfold orIn at hu ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  rcases hu with hEq | ⟨k, hk, hgk, hkop, huk⟩
  · omega
  · exact Or.inr ⟨k, hk, orReaches_trans hAO w g k hwg hgk, hkop, huk⟩

private lemma wireVal_true_of_mem_orIn {n : ℕ} {C : Circuit} (hAO : IsAO2 n C)
    {i : Fin n} {x : Fin n → Bool} (hxi : x i = true) :
    ∀ w : ℕ, i ∈ orIn n C w → wireVal n C w x = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hi
    by_cases hlt : w < n
    · have heq : orIn n C w = {⟨w, hlt⟩} := orIn_input ⟨w, hlt⟩
      rw [heq, Finset.mem_singleton] at hi
      subst hi
      exact (wireVal_input C ⟨w, hlt⟩ x).trans hxi
    · by_cases hge : n + C.gates.length ≤ w
      · rw [orIn_ge hAO hge] at hi
        simp at hi
      · set j := w - n
        have hw : w = n + j := by omega
        have hj : j < C.gates.length := by omega
        have hmem : gateAt C j ∈ C.gates := by
          unfold gateAt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
          exact List.getElem_mem hj
        rw [hw] at hi ⊢
        rcases hAO.1 _ hmem with hop | hop
        · rw [orIn_and hAO hj hop] at hi
          simp at hi
        · rw [orIn_or hAO hj hop, Finset.mem_union] at hi
          rw [wireVal_or hAO hj hop, Bool.or_eq_true]
          rcases hi with h0 | h1
          · exact Or.inl (ih _ (hw ▸ opnd_lt hAO hj 0) h0)
          · exact Or.inr (ih _ (hw ▸ opnd_lt hAO hj 1) h1)

open Classical in
private noncomputable def bigOrReach (n : ℕ) (C : Circuit) (W : Finset ℕ) : Finset ℕ :=
  (Finset.range C.gates.length).filter fun g =>
    (gateAt C g).op = GateOp.or ∧ 2 ≤ (orIn n C (n + g)).card ∧ ∃ w ∈ W, OrReaches n C w g

def arrives {n : Nat} (C : Circuit) (x : Fin n→Bool) (j : Nat) : Prop :=
  j<C.gates.length ∧ (gateAt C j).op=GateOp.and ∧ wireVal n C (n+j) x=true

theorem reachedSource {n : Nat} {C : Circuit} (ao : IsAO2 n C) (x : Fin n→Bool) (w : Nat)
    (on : wireVal n C w x=true) :
    (∃i∈orIn n C w,x i=true) ∨ ∃j, OrReaches n C w j ∧ arrives C x j := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases h : w<n
    · let i : Fin n := ⟨w,h⟩
      have hw : orIn n C w={i} := orIn_input i
      exact Or.inl ⟨i,by simpa only [hw] using Finset.mem_singleton_self i,(wireVal_input C i x).symm.trans on⟩
    · by_cases far : n+C.gates.length≤w
      · rw [wireVal_ge C far x] at on
        cases on
      · obtain ⟨j,rfl⟩ : ∃j,w=n+j := ⟨w-n,by omega⟩
        have hj : j<C.gates.length := by omega
        have elt : gateAt C j∈C.gates := by
          unfold gateAt
          rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
          exact List.getElem_mem hj
        rcases ao.1 _ elt with a|b
        · exact Or.inr ⟨j,orReaches_self ao hj,hj,a,on⟩
        · rw [wireVal_or ao hj b,Bool.or_eq_true] at on
          rw [orIn_or ao hj b]
          rcases on with l|r
          · rcases ih _ (opnd_lt ao hj 0) l with ⟨i,hi,hit⟩|⟨t,ht,hit⟩
            · exact Or.inl ⟨i,Finset.mem_union_left _ hi,hit⟩
            · exact Or.inr ⟨t,(orReaches_iff ao _ _).mpr ⟨j,hj,rfl,Or.inr ⟨b,0,ht⟩⟩,hit⟩
          · rcases ih _ (opnd_lt ao hj 1) r with ⟨i,hi,hit⟩|⟨t,ht,hit⟩
            · exact Or.inl ⟨i,Finset.mem_union_right _ hi,hit⟩
            · exact Or.inr ⟨t,(orReaches_iff ao _ _).mpr ⟨j,hj,rfl,Or.inr ⟨b,1,ht⟩⟩,hit⟩


def raw {n : Nat} (C : Circuit) (x : Fin n → Bool) (w : Nat) : Prop :=
  ∃i∈orIn n C w, x i=true

def core {n : Nat} (C : Circuit) (x : Fin n → Bool) (h : Nat) : Prop :=
  raw C x (opnd C h 0) ∧ raw C x (opnd C h 1)

def terminal (n : Nat) (C : Circuit) (j : Nat) : Prop :=
  j<C.gates.length ∧ (gateAt C j).op=GateOp.and ∧ OrReaches n C C.output j

def onePort {n : Nat} (C : Circuit) (x : Fin n→Bool) (h w : Nat) : Prop :=
  raw C x w ∨ (OrReaches n C w h ∧ core C x h)

theorem one_hidden {n : Nat} {C : Circuit} (ao : IsAO2 n C) (x : Fin n→Bool)
    {h : Nat} (hl : h<C.gates.length) (andh : (gateAt C h).op=GateOp.and)
    (only : ∀ j, j<C.gates.length → (gateAt C j).op=GateOp.and → j=h ∨ OrReaches n C C.output j) :
    (wireVal n C C.output x=true) ↔ raw C x C.output ∨
      ∃j,terminal n C j ∧ onePort C x h (opnd C j 0) ∧ onePort C x h (opnd C j 1) := by
  classical
  have rtrue {w : Nat} (rr : raw C x w) : wireVal n C w x=true := by
    obtain ⟨i,hi,hx⟩ := rr
    exact wireVal_true_of_mem_orIn ao hx _ hi
  constructor
  · intro on
    obtain r|⟨j,reach,ar⟩ := reachedSource ao x C.output on
    · exact Or.inl r
    · right
      have ex : ∃j, terminal n C j ∧ wireVal n C (n+j) x=true :=
        ⟨j,⟨ar.1,ar.2.1,reach⟩,ar.2.2⟩
      let z := Nat.find ex
      obtain ⟨tz,hit⟩ := Nat.find_spec ex
      change terminal n C z at tz
      change wireVal n C (n+z) x=true at hit
      have pre {t w : Nat} (rw' : OrReaches n C w t) (lt : w<n+z) (at' : arrives C x t) : t=h := by
        rcases only t at'.1 at'.2.1 with eq|reach
        · exact eq
        · have ge : z≤t := Nat.find_min' ex ⟨⟨at'.1,at'.2.1,reach⟩,at'.2.2⟩
          have le := (orReaches_le ao _ _ rw').1
          omega
      have port (k : Fin 2) (yes : wireVal n C (opnd C z k) x=true) :
          onePort C x h (opnd C z k) := by
        rcases reachedSource ao x _ yes with a|⟨t,re,ar'⟩
        · exact Or.inl a
        · have eq := pre re (opnd_lt ao tz.1 k) ar'
          subst t
          refine Or.inr ⟨re,?_⟩
          have below := (orReaches_le ao _ _ re).1
          have first := opnd_lt ao tz.1 k
          have hand := ar'.2.2
          rw [wireVal_and ao hl andh,Bool.and_eq_true] at hand
          have pure (b : Fin 2) (yb : wireVal n C (opnd C h b) x=true) :
              raw C x (opnd C h b) := by
            rcases reachedSource ao x _ yb with live|⟨q,rq,aq⟩
            · exact live
            · have strict := opnd_lt ao hl b
              have eql := pre rq (by omega) aq
              have upper := (orReaches_le ao _ _ rq).1
              omega
          exact ⟨pure 0 hand.1,pure 1 hand.2⟩
      rw [wireVal_and ao tz.1 tz.2.1,Bool.and_eq_true] at hit
      exact ⟨z,tz,port 0 hit.1,port 1 hit.2⟩
  · rintro (raw'|⟨j,t,l,r⟩)
    · exact rtrue raw'
    · apply wireVal_of_orReaches ao _ _ t.2.2 x
      rw [wireVal_and ao t.1 t.2.1,Bool.and_eq_true]
      have ptrue {w : Nat} (z : onePort C x h w) : wireVal n C w x=true := by
        rcases z with hit|⟨re,hs⟩
        · exact rtrue hit
        · apply wireVal_of_orReaches ao _ _ re x
          rw [wireVal_and ao hl andh,Bool.and_eq_true]
          exact ⟨rtrue hs.1,rtrue hs.2⟩
      exact ⟨ptrue l,ptrue r⟩
end PEqualNP.Outside.L_meta_9792.PartialOwners

namespace PEqualNP.Outside.L_meta_9792.PartialOwners
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
  PEqualNP.EdgeOwnership PEqualNP.CleanedNonEdge PEqualNP.TopForm PEqualNP.ReadK

def liftedPort {n : ℕ} (C : Circuit) (h w : ℕ) : Option (Fin n) → Prop
  | none => OrReaches n C w h
  | some i => i ∈ orIn n C w

def liftedBit {n : ℕ} (C : Circuit) (h : ℕ) (x : Fin n → Bool) : Option (Fin n) → Prop
  | none => core C x h
  | some i => x i=true

theorem liftPort {n : ℕ} (C : Circuit) (x : Fin n→Bool) (h w : ℕ) :
    onePort C x h w ↔ ∃ p, liftedPort C h w p ∧ liftedBit C h x p := by
  constructor
  · rintro (⟨p,mem,hit⟩|⟨path,coreHit⟩)
    · exact ⟨some p,mem,hit⟩
    · exact ⟨none,path,coreHit⟩
  · rintro ⟨(_|p),mem,hit⟩
    · exact Or.inr ⟨mem,hit⟩
    · exact Or.inl ⟨p,mem,hit⟩

def liftedEdge {n : ℕ} (C : Circuit) (h : ℕ) (p q : Option (Fin n)) : Prop :=
  ∃ j, terminal n C j ∧ liftedPort C h (opnd C j 0) p ∧ liftedPort C h (opnd C j 1) q

theorem liftedBank {n : ℕ} {C : Circuit} (ao : IsAO2 n C)
    {h : ℕ} (hl : h<C.gates.length) (ah : (gateAt C h).op=GateOp.and)
    (only : ∀ j, j<C.gates.length → (gateAt C j).op=GateOp.and → j=h ∨ OrReaches n C C.output j)
    (x : Fin n→Bool) :
    wireVal n C C.output x=true ↔ raw C x C.output ∨
      ∃ p q, liftedEdge C h p q ∧ liftedBit C h x p ∧ liftedBit C h x q := by
  rw [one_hidden ao x hl ah only]
  constructor
  · rintro (b|⟨j,t,hp,hq⟩)
    · exact Or.inl b
    · obtain ⟨p,ep,ap⟩ := (liftPort C x h _).mp hp
      obtain ⟨q,eq,aq⟩ := (liftPort C x h _).mp hq
      exact Or.inr ⟨p,q,⟨j,t,ep,eq⟩,ap,aq⟩
  · rintro (b|⟨p,q,⟨j,t,ep,eq⟩,ap,aq⟩)
    · exact Or.inl b
    · exact Or.inr ⟨j,t,(liftPort C x h _).mpr ⟨p,ep,ap⟩,
        (liftPort C x h _).mpr ⟨q,eq,aq⟩⟩

theorem everyPair {n : ℕ} {C : Circuit} (ao : IsAO2 n C)
    {h : ℕ} (hl : h<C.gates.length) (ah : (gateAt C h).op=GateOp.and)
    (only : ∀ j, j<C.gates.length → (gateAt C j).op=GateOp.and → j=h ∨ OrReaches n C C.output j)
    {p q : Option (Fin n)} (pair : liftedEdge C h p q) (x : Fin n → Bool)
    (hp : liftedBit C h x p) (hq : liftedBit C h x q) : wireVal n C C.output x=true :=
  (liftedBank ao hl ah only x).mpr (Or.inr ⟨p,q,pair,hp,hq⟩)

end PEqualNP.Outside.L_meta_9792.PartialOwners
namespace PEqualNP.Outside.L_meta_9792.PartialOwners
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
  PEqualNP.EdgeOwnership PEqualNP.CleanedNonEdge PEqualNP.TopForm PEqualNP.ReadK

/-- The third mask consists of raw names having the guard as a physical
partner at an exposed AND. Either orientation of that gate is allowed. -/
def receiver {n : ℕ} (C : Circuit) (h : ℕ) (v : Fin n) :=
  liftedEdge C h none (some v) ∨ liftedEdge C h (some v) none

theorem physicalTriple {n : ℕ} {C : Circuit} (ao : IsAO2 n C)
    {h : ℕ} (hl : h<C.gates.length) (ah : (gateAt C h).op=GateOp.and)
    (only : ∀ j, j<C.gates.length → (gateAt C j).op=GateOp.and → j=h ∨ OrReaches n C C.output j)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (spec : ∀ x : Fin n→Bool, circuitFun n C x=decide (∃u v : Fin n,G.Adj u v ∧ x u=true ∧ x v=true))
    (on : Fin n → Prop) {a b c : Fin n}
    (A : a ∈ orIn n C (opnd C h 0)) (B : b ∈ orIn n C (opnd C h 1))
    (R : receiver C h c) (p : on a) (q : on b) (w : on c) :
    ∃ i j, G.Adj i j ∧ on i ∧ on j := by
  classical
  let x : Fin n → Bool := fun v=>decide (on v)
  have coreHit : liftedBit C h x none :=
    ⟨⟨a,A,by simpa [x] using p⟩,⟨b,B,by simpa [x] using q⟩⟩
  have rawHit : liftedBit C h x (some c) := by
    change decide (on c)=true
    exact decide_eq_true w
  have out : circuitFun n C x=true := by
    rcases R with l|r
    · exact everyPair ao hl ah only l x coreHit rawHit
    · exact everyPair ao hl ah only r x rawHit coreHit
  rw [spec,decide_eq_true_eq] at out
  simpa [x] using out
end PEqualNP.Outside.L_meta_9792.PartialOwners
