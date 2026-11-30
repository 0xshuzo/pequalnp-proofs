import PEqualNP.Defs
namespace Grant9792.ThreeDyads
abbrev I := Fin 3
def good {V : Type} (feature : I → V → Bool) (x y : V) :=
  ∀ k, feature k x=true ∨ feature k y=true
def owns {V : Type} (feature : I → V → Bool) (k : I) (x : V) :=
  ∀ t, t≠k → feature t x=true
theorem majority : ∀ a b : I → Bool, (∀ k, a k=true ∨ b k=true) →
    ∃ k : I, (∀ t, t≠k → a t=true) ∨ (∀ t, t≠k → b t=true) := by decide +kernel

theorem avoidThree {V : Type} (G : SimpleGraph V) (feature : I → V → Bool)
    (sound : ∀ x y, good feature x y → G.Adj x y)
    (tri : ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → False)
    (square : ∀ a b u v, a≠b → u≠v → G.Adj a u → G.Adj a v →
      G.Adj b u → G.Adj b v → False)
    (p q : I → V)
    (dis : ∀ i j, i≠j → p i≠p j ∧ p i≠q j ∧ q i≠p j ∧ q i≠q j)
    (hit : ∀ i, good feature (p i) (q i)) : False := by
  classical
  have select (i : I) : ∃ k : I, ∃ a b : V,
      ((a=p i ∧ b=q i) ∨ (a=q i ∧ b=p i)) ∧ owns feature k a ∧ feature k b=true := by
    obtain ⟨k,own|own⟩ := majority (fun t=>feature t (p i)) (fun t=>feature t (q i)) (hit i)
    · refine ⟨k,p i,q i,Or.inl ⟨rfl,rfl⟩,own,?_⟩
      rcases hit i k with hk|hk
      · exfalso
        apply (fun adj : G.Adj (p i) (p i) => (G.ne_of_adj adj) rfl)
        apply sound
        intro t
        by_cases e : t=k
        · exact Or.inl (by simpa only [e] using hk)
        · exact Or.inl (own t e)
      · exact hk
    · refine ⟨k,q i,p i,Or.inr ⟨rfl,rfl⟩,own,?_⟩
      rcases hit i k with hk|hk
      · exact hk
      · exfalso
        apply (fun adj : G.Adj (q i) (q i) => (G.ne_of_adj adj) rfl)
        apply sound
        intro t
        by_cases e : t=k
        · exact Or.inl (by simpa only [e] using hk)
        · exact Or.inl (own t e)
  choose k a b side own tag using select
  have dis' (i j : I) (ne : i≠j) : a i≠a j ∧ b i≠b j := by
    obtain ⟨pp,pq,qp,qq⟩:=dis i j ne
    rcases side i with ⟨ai,bi⟩|⟨ai,bi⟩ <;> rcases side j with ⟨aj,bj⟩|⟨aj,bj⟩ <;> rw [ai,bi,aj,bj] <;> tauto
  have same (i j : I) (e : k i=k j) : G.Adj (a i) (b j) := by
    apply sound
    intro t
    by_cases eq : t=k i
    · exact Or.inr (by simpa only [eq,e] using tag j)
    · exact Or.inl (own i t eq)
  have diff (i j : I) (ne : k i≠k j) : G.Adj (a i) (a j) := by
    apply sound
    intro t
    by_cases eq : t=k i
    · exact Or.inr (own j t (fun h=>ne (eq.symm.trans h)))
    · exact Or.inl (own i t eq)
  have inj : Function.Injective k := by
    intro i j eq
    by_contra ne
    have d:=dis' i j ne
    exact square _ _ _ _ d.1 d.2 (same i i rfl) (same i j eq)
      (same j i eq.symm) (same j j rfl)
  exact tri _ _ _ (diff 0 1 (fun e=>(by decide : (0:I)≠1) (inj e)))
    (diff 0 2 (fun e=>(by decide : (0:I)≠2) (inj e)))
    (diff 1 2 (fun e=>(by decide : (1:I)≠2) (inj e)))
end Grant9792.ThreeDyads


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
def tap {n : Nat} (C : Circuit) (u v : Fin n) : Prop :=
  ∃ a < C.gates.length, (gateAt C a).op = GateOp.and ∧ OrReaches n C C.output a ∧
    ((u ∈ side C a 0 ∧ v ∈ side C a 1) ∨ (v ∈ side C a 0 ∧ u ∈ side C a 1))
def response {n : Nat} (C : Circuit) (h : Nat) (p : Fin n) : Prop :=
  ∃ j, terminal n C j ∧
    ((OrReaches n C (opnd C j 0) h ∧ p∈orIn n C (opnd C j 1)) ∨
     (p∈orIn n C (opnd C j 0) ∧ OrReaches n C (opnd C j 1) h) ∨
     (OrReaches n C (opnd C j 0) h ∧ OrReaches n C (opnd C j 1) h))

theorem pair_raw {n : Nat} (C : Circuit) (u v : Fin n) (w : Nat) :
    raw C (pairInput u v) w ↔ u∈orIn n C w ∨ v∈orIn n C w := by
  constructor
  · rintro ⟨i,hi,x⟩
    simp only [pairInput,decide_eq_true_eq] at x
    rcases x with rfl|rfl
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (a|b)
    · exact ⟨u,a,by simp [pairInput]⟩
    · exact ⟨v,b,by simp [pairInput]⟩

def ternary {n : Nat} (C : Circuit) (h : Nat) (u v : Fin n) : Prop :=
  core C (pairInput u v) h ∧ (response C h u ∨ response C h v)

theorem exposedPairs {n : Nat} {C : Circuit} (ao : IsAO2 n C) {h : Nat}
    (hl : h<C.gates.length) (andh : (gateAt C h).op=GateOp.and)
    (only : ∀ j, j<C.gates.length → (gateAt C j).op=GateOp.and → j=h ∨ OrReaches n C C.output j)
    (u v : Fin n) :
    (wireVal n C C.output (pairInput u v)=true) ↔ raw C (pairInput u v) C.output ∨
      (∃j,terminal n C j ∧ raw C (pairInput u v) (opnd C j 0) ∧ raw C (pairInput u v) (opnd C j 1)) ∨
      ternary C h u v := by
  rw [one_hidden ao _ hl andh only]
  constructor
  · rintro (out|⟨j,tz,L,R⟩)
    · exact Or.inl out
    right
    rcases L with a|⟨l,H⟩ <;> rcases R with b|⟨r,K⟩
    · exact Or.inl ⟨j,tz,a,b⟩
    · rcases (pair_raw _ _ _ _).mp a with a|a
      · exact Or.inr ⟨K,Or.inl ⟨j,tz,Or.inr (Or.inl ⟨a,r⟩)⟩⟩
      · exact Or.inr ⟨K,Or.inr ⟨j,tz,Or.inr (Or.inl ⟨a,r⟩)⟩⟩
    · rcases (pair_raw _ _ _ _).mp b with b|b
      · exact Or.inr ⟨H,Or.inl ⟨j,tz,Or.inl ⟨l,b⟩⟩⟩
      · exact Or.inr ⟨H,Or.inr ⟨j,tz,Or.inl ⟨l,b⟩⟩⟩
    · exact Or.inr ⟨H,Or.inl ⟨j,tz,Or.inr (Or.inr ⟨l,r⟩)⟩⟩
  · rintro (out|⟨j,tz,a,b⟩|⟨H,resp⟩)
    · exact Or.inl out
    · exact Or.inr ⟨j,tz,Or.inl a,Or.inl b⟩
    · right
      have help (p : Fin n) (eq : p=u ∨ p=v) (r : response C h p) :
          ∃ j,terminal n C j ∧ onePort C (pairInput u v) h (opnd C j 0) ∧ onePort C (pairInput u v) h (opnd C j 1) := by
        obtain ⟨j,tz,l⟩:=r
        have live : pairInput u v p=true := by simpa only [pairInput,decide_eq_true_eq] using eq
        rcases l with ⟨ac,bc⟩|⟨ac,bc⟩|⟨ac,bc⟩
        · exact ⟨j,tz,Or.inr ⟨ac,H⟩,Or.inl ⟨p,bc,live⟩⟩
        · exact ⟨j,tz,Or.inl ⟨p,ac,live⟩,Or.inr ⟨bc,H⟩⟩
        · exact ⟨j,tz,Or.inr ⟨ac,H⟩,Or.inr ⟨bc,H⟩⟩
      exact resp.elim (help u (Or.inl rfl)) (help v (Or.inr rfl))

theorem physicalColors {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {C : Circuit} (ao : IsAO2 n C)
    (ok : ∀ x : Fin n→Bool, circuitFun n C x=decide (∃u v : Fin n,G.Adj u v ∧ x u=true ∧ x v=true))
    {h : Nat} (hl : h<C.gates.length) (andh : (gateAt C h).op=GateOp.and)
    (only : ∀ j, j<C.gates.length → (gateAt C j).op=GateOp.and → j=h ∨ OrReaches n C C.output j) :
    ∃ f : Fin 3 → Fin n → Bool,
      (∀ u v,Grant9792.ThreeDyads.good f u v → G.Adj u v) ∧
      (∀ u v,G.Adj u v → tap C u v ∨ Grant9792.ThreeDyads.good f u v) := by
  classical
  let f : Fin 3 → Fin n → Bool := fun k p=> if k=0 then decide (p∈orIn n C (opnd C h 0))
    else if k=1 then decide (p∈orIn n C (opnd C h 1)) else decide (response C h p)
  have colors (u v : Fin n) : Grant9792.ThreeDyads.good f u v ↔ ternary C h u v := by
    simp only [Grant9792.ThreeDyads.good,ternary,core,pair_raw]
    constructor
    · intro a
      have x := a 0
      have y := a 1
      have z := a 2
      exact ⟨⟨by simpa [f] using x,by simpa [f] using y⟩,by simpa [f] using z⟩
    · rintro ⟨⟨x,y⟩,z⟩ k
      fin_cases k <;> simp [f] <;> assumption
  have edge (u v : Fin n) : wireVal n C C.output (pairInput u v)=true ↔ G.Adj u v := by
    change circuitFun n C _=true ↔ _
    rw [ok,decide_eq_true_eq]
    constructor
    · rintro ⟨p,q,pq,hp,hq⟩
      simp only [pairInput,decide_eq_true_eq] at hp hq
      rcases hp with rfl|rfl <;> rcases hq with rfl|rfl
      · exact False.elim ((G.ne_of_adj pq) rfl)
      · exact pq
      · exact pq.symm
      · exact False.elim ((G.ne_of_adj pq) rfl)
    · intro uv
      exact ⟨u,v,uv,by simp [pairInput],by simp [pairInput]⟩
  refine ⟨f,?_,?_⟩
  · intro u v g
    exact (edge u v).mp ((exposedPairs ao hl andh only u v).mpr (Or.inr (Or.inr ((colors u v).mp g))))
  · intro u v uv
    rcases (exposedPairs ao hl andh only u v).mp ((edge u v).mpr uv) with raw'|⟨j,tz,l,r⟩|tern
    · obtain ⟨p,hp,_⟩:=raw'
      have pos := wireVal_true_of_mem_orIn (x:=pairInput p p) ao (by simp [pairInput]) C.output hp
      exact False.elim ((G.ne_of_adj ((edge p p).mp pos)) rfl)
    · left
      refine ⟨j,tz.1,tz.2.1,tz.2.2,?_⟩
      have refute (p : Fin n) (a : p∈orIn n C (opnd C j 0)) (b : p∈orIn n C (opnd C j 1)) : False := by
        have t : wireVal n C (n+j) (pairInput p p)=true := by
          rw [wireVal_and ao tz.1 tz.2.1,Bool.and_eq_true]
          exact ⟨wireVal_true_of_mem_orIn ao (by simp [pairInput]) _ a,wireVal_true_of_mem_orIn ao (by simp [pairInput]) _ b⟩
        exact (G.ne_of_adj ((edge p p).mp (wireVal_of_orReaches ao _ _ tz.2.2 _ t))) rfl
      rcases (pair_raw _ _ _ _).mp l with a|a <;> rcases (pair_raw _ _ _ _).mp r with b|b
      · exact False.elim (refute _ a b)
      · exact Or.inl ⟨a,b⟩
      · exact Or.inr ⟨a,b⟩
      · exact False.elim (refute _ a b)
    · exact Or.inr ((colors u v).mpr tern)

end PEqualNP.Outside.L_meta_9792.PartialOwners
