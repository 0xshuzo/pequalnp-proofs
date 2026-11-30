import PEqualNP.Defs
namespace Grant9792.ThreeDyads
abbrev I := Fin 3
def good {V : Type} (feature : I → V → Bool) (x y : V) :=
  ∀ k, feature k x=true ∨ feature k y=true
def owns {V : Type} (feature : I → V → Bool) (k : I) (x : V) :=
  ∀ t, t≠k → feature t x=true
theorem majority : ∀ a b : I → Bool, (∀ k, a k=true ∨ b k=true) →
    ∃ k : I, (∀ t, t≠k → a t=true) ∨ (∀ t, t≠k → b t=true) := by decide +kernel


theorem endpoint {V : Type} (G : SimpleGraph V) (f : I→V→Bool)
    (sound : ∀x y,good f x y → G.Adj x y) (x y : V) (h : good f x y) :
    ∃ k : I, ∃ a b : V, ((a=x ∧ b=y) ∨ (a=y ∧ b=x)) ∧ owns f k a ∧ f k b=true := by
  have kill {t : V} {k : I} (o : owns f k t) (bit : f k t=true) : False := by
    apply (fun e : G.Adj t t => (G.ne_of_adj e) rfl)
    apply sound
    intro i
    by_cases eq : i=k
    · exact Or.inl (by simpa only [eq] using bit)
    · exact Or.inl (o i eq)
  obtain ⟨k,o|o⟩ := majority (fun i=>f i x) (fun i=>f i y) h
  · refine ⟨k,x,y,Or.inl ⟨rfl,rfl⟩,o,(h k).resolve_left (kill o)⟩
  · exact ⟨k,y,x,Or.inr ⟨rfl,rfl⟩,o,(h k).resolve_right (kill o)⟩

theorem doubleStar {V : Type} (G : SimpleGraph V) (f : I→V→Bool)
    (sound : ∀ x y, good f x y → G.Adj x y)
    (tri : ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → False)
    (square : ∀ a b u v, a≠b → u≠v → G.Adj a u → G.Adj a v → G.Adj b u → G.Adj b v → False)
    (x y z w : V) (sep : x≠z ∧ x≠w ∧ y≠z ∧ y≠w) (g : good f x y) (h : good f z w) :
    ∃ a b : V, good f a b ∧ (a=x ∨ a=y) ∧ (b=z ∨ b=w) ∧
      ∀ p q, good f p q → p=a ∨ q=a ∨ p=b ∨ q=b := by
  classical
  obtain ⟨i,a,A,s,oa,tagA⟩ := endpoint G f sound x y g
  obtain ⟨j,b,B,t,ob,tagB⟩ := endpoint G f sound z w h
  have sep' : a≠b ∧ A≠B ∧ A≠b ∧ B≠a := by
    rcases s with ⟨a1,a2⟩|⟨a1,a2⟩ <;> rcases t with ⟨b1,b2⟩|⟨b1,b2⟩ <;>
      rw [a1,a2,b1,b2] <;> grind
  have ownBit {k : I} {u v : V} (O : owns f k u) (T : f k v=true) : good f u v := by
    intro i
    by_cases eq : i=k
    · exact Or.inr (by simpa only [eq] using T)
    · exact Or.inl (O i eq)
  have different {k l : I} {u v : V} (O : owns f k u) (P : owns f l v) (ne : k≠l) : good f u v := by
    intro i
    by_cases eq : i=k
    · exact Or.inr (P i (fun h=>ne (eq.symm.trans h)))
    · exact Or.inl (O i eq)
  have ij : i≠j := by
    intro eq
    subst j
    exact square a b A B sep'.1 sep'.2.1 (sound _ _ (ownBit oa tagA))
      (sound _ _ (ownBit oa tagB)) (sound _ _ (ownBit ob tagA)) (sound _ _ (ownBit ob tagB))
  have ab := different oa ob ij
  refine ⟨a,b,ab,?_,?_,?_⟩
  · rcases s with ss|ss
    · exact Or.inl ss.1
    · exact Or.inr ss.1
  · rcases t with tt|tt
    · exact Or.inl tt.1
    · exact Or.inr tt.1
  · intro p q hg
    obtain ⟨k,c,d,orient,oc,_⟩:=endpoint G f sound p q hg
    have center : c=a ∨ c=b := by
      by_cases hi : k=i
      · left
        subst k
        by_contra ne
        exact square c a A b ne sep'.2.2.1 (sound _ _ (ownBit oc tagA))
          (sound _ _ (different oc ob ij)) (sound _ _ (ownBit oa tagA)) (sound _ _ ab)
      by_cases hj : k=j
      · right
        subst k
        by_contra ne
        exact square c b B a ne sep'.2.2.2 (sound _ _ (ownBit oc tagB))
          (sound _ _ (different oc oa (Ne.symm ij))) (sound _ _ (ownBit ob tagB)) (sound _ _ ab).symm
      exact False.elim (tri a b c (sound _ _ ab) (sound _ _ (different oa oc (Ne.symm hi)))
        (sound _ _ (different ob oc (Ne.symm hj))))
    rcases orient with ⟨pp,_⟩|⟨qq,_⟩ <;> grind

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

private lemma leaf_count_bound {n : ℕ} {C : Circuit} (hAO : IsAO2 n C) :
    ∀ k : ℕ, ∀ W : Finset ℕ, (bigOrReach n C W).card = k →
      (W.biUnion (orIn n C)).card ≤ W.card + k := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro W hk
    by_cases hne : (bigOrReach n C W).Nonempty
    · set M := bigOrReach n C W
      set m := M.max' hne
      have hmM : m ∈ M := Finset.max'_mem M hne
      have hm_props : m < C.gates.length ∧ (gateAt C m).op = GateOp.or ∧
          2 ≤ (orIn n C (n + m)).card ∧ ∃ w ∈ W, OrReaches n C w m := by
        simpa [M, bigOrReach, Finset.mem_filter, Finset.mem_range] using hmM
      have hmax_unique : ∀ w ∈ W, OrReaches n C w m → w = n + m := by
        intro w hw hwm
        have hle := orReaches_le hAO w m hwm
        rw [orReaches_iff hAO] at hwm
        rcases hwm with ⟨j, hj, rfl, hcase⟩
        by_contra hne_w
        have hmj : m ≠ j := fun h => hne_w (by omega)
        rcases hcase with hEq | ⟨hjop, b, hb⟩
        · exact hmj hEq
        · have hjM : j ∈ M := by
            simp only [M, bigOrReach, Finset.mem_filter, Finset.mem_range]
            refine ⟨hj, hjop, ?_, n + j, hw, orReaches_self hAO hj⟩
            have hsub : orIn n C (n + m) ⊆ orIn n C (n + j) :=
              orIn_subset_of_orReaches hAO
                ((orReaches_iff hAO (n + j) m).mpr ⟨j, hj, rfl, Or.inr ⟨hjop, b, hb⟩⟩)
            exact le_trans hm_props.2.2.1 (Finset.card_le_card hsub)
          have hjle : j ≤ m := Finset.le_max' M j hjM
          omega
      have hnmW : n + m ∈ W := by
        rcases hm_props.2.2.2 with ⟨w, hw, hwm⟩
        rwa [hmax_unique w hw hwm] at hw
      set W' : Finset ℕ := insert (opnd C m 0) (insert (opnd C m 1) (W.erase (n + m)))
      have hbi : W.biUnion (orIn n C) ⊆ W'.biUnion (orIn n C) := by
        intro u hu
        rw [Finset.mem_biUnion] at hu ⊢
        rcases hu with ⟨w, hw, huw⟩
        by_cases hwm : w = n + m
        · subst hwm
          rw [orIn_or hAO hm_props.1 hm_props.2.1, Finset.mem_union] at huw
          rcases huw with h0 | h1
          · exact ⟨opnd C m 0, by simp [W'], h0⟩
          · exact ⟨opnd C m 1, by simp [W'], h1⟩
        · exact ⟨w, by simp [W', hw, hwm], huw⟩
      have hW'card : W'.card ≤ W.card + 1 := by
        have h1 : W'.card ≤ (insert (opnd C m 1) (W.erase (n + m))).card + 1 :=
          Finset.card_insert_le _ _
        have h2 : (insert (opnd C m 1) (W.erase (n + m))).card ≤ (W.erase (n + m)).card + 1 :=
          Finset.card_insert_le _ _
        have h3 : (W.erase (n + m)).card + 1 = W.card := Finset.card_erase_add_one hnmW
        omega
      have hM'sub : bigOrReach n C W' ⊆ M.erase m := by
        intro g hg
        simp only [bigOrReach, Finset.mem_filter, Finset.mem_range] at hg
        rcases hg with ⟨hglt, hgop, hgcard, w', hw', hw'g⟩
        rw [Finset.mem_erase]
        have hgM : g ∈ M := by
          simp only [M, bigOrReach, Finset.mem_filter, Finset.mem_range]
          refine ⟨hglt, hgop, hgcard, ?_⟩
          simp only [W', Finset.mem_insert, Finset.mem_erase] at hw'
          rcases hw' with rfl | rfl | ⟨_, hw'W⟩
          · exact ⟨n + m, hnmW,
              (orReaches_iff hAO (n + m) g).mpr ⟨m, hm_props.1, rfl, Or.inr ⟨hm_props.2.1, 0, hw'g⟩⟩⟩
          · exact ⟨n + m, hnmW,
              (orReaches_iff hAO (n + m) g).mpr ⟨m, hm_props.1, rfl, Or.inr ⟨hm_props.2.1, 1, hw'g⟩⟩⟩
          · exact ⟨w', hw'W, hw'g⟩
        refine ⟨?_, hgM⟩
        intro hgm
        subst hgm
        simp only [W', Finset.mem_insert, Finset.mem_erase] at hw'
        rcases hw' with rfl | rfl | ⟨hne', hw'W⟩
        · have hle := (orReaches_le hAO _ _ hw'g).1
          have hlt := opnd_lt hAO hm_props.1 0
          omega
        · have hle := (orReaches_le hAO _ _ hw'g).1
          have hlt := opnd_lt hAO hm_props.1 1
          omega
        · exact hne' (hmax_unique w' hw'W hw'g)
      have hM'card_le : (bigOrReach n C W').card ≤ (M.erase m).card :=
        Finset.card_le_card hM'sub
      have hMerase : (M.erase m).card + 1 = k := by
        rw [Finset.card_erase_add_one hmM, hk]
      have hM'lt : (bigOrReach n C W').card < k := by omega
      have hrec := ih _ hM'lt W' rfl
      have hbi_card : (W.biUnion (orIn n C)).card ≤ (W'.biUnion (orIn n C)).card :=
        Finset.card_le_card hbi
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hle1 : ∀ w ∈ W, (orIn n C w).card ≤ 1 := by
        intro w hw
        by_contra hgt
        push Not at hgt
        have hge2 : 2 ≤ (orIn n C w).card := hgt
        by_cases hlt : w < n
        · have heq : orIn n C w = {⟨w, hlt⟩} := orIn_input ⟨w, hlt⟩
          rw [heq, Finset.card_singleton] at hge2
          omega
        · by_cases hge : n + C.gates.length ≤ w
          · rw [orIn_ge hAO hge, Finset.card_empty] at hge2
            omega
          · set j := w - n
            have hwEq : w = n + j := by omega
            have hj : j < C.gates.length := by omega
            have hmem : gateAt C j ∈ C.gates := by
              unfold gateAt
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
              exact List.getElem_mem hj
            rw [hwEq] at hge2 hw
            rcases hAO.1 _ hmem with hop | hop
            · rw [orIn_and hAO hj hop, Finset.card_empty] at hge2
              omega
            · have hjM : j ∈ bigOrReach n C W := by
                simp only [bigOrReach, Finset.mem_filter, Finset.mem_range]
                exact ⟨hj, hop, hge2, n + j, hw, orReaches_self hAO hj⟩
              rw [hne] at hjM
              simp at hjM
      have hbi : (W.biUnion (orIn n C)).card ≤ ∑ w ∈ W, (orIn n C w).card :=
        Finset.card_biUnion_le
      have hsum : ∑ w ∈ W, (orIn n C w).card ≤ ∑ _w ∈ W, 1 :=
        Finset.sum_le_sum hle1
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
      omega

private lemma mem_insertNew {A : List (List ℕ)} {u v : List ℕ} :
    v ∈ insertNew A u ↔ v ∈ A ∨ v = u := by
  unfold insertNew
  split_ifs with h
  · constructor
    · intro hv; exact Or.inl hv
    · rintro (hv | rfl)
      · exact hv
      · exact h
  · simp

private lemma mem_foldl_insertNew {l acc : List (List ℕ)} {v : List ℕ} :
    v ∈ l.foldl insertNew acc ↔ v ∈ acc ∨ v ∈ l := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih, mem_insertNew]
    tauto

private lemma mem_andStep {k : ℕ} {A B : List (List ℕ)} {v : List ℕ} :
    v ∈ andStep k A B ↔ ∃ u ∈ A, ∃ w ∈ B, v = capAdd k u w := by
  unfold andStep
  rw [mem_foldl_insertNew]
  simp only [List.not_mem_nil, false_or, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨u, hu, w, hw, rfl⟩
    exact ⟨u, hu, w, hw, rfl⟩
  · rintro ⟨u, hu, w, hw, rfl⟩
    exact ⟨u, hu, w, hw, rfl⟩

private def BelowG (n : ℕ) (G : SimpleGraph (Fin n)) (C : Circuit) (g : ℕ) : Prop :=
  ∀ x : Fin n → Bool, wireVal n C (n + g) x = true →
    ∃ u v : Fin n, G.Adj u v ∧ x u = true ∧ x v = true

private lemma belowG_of_orReaches {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {C : Circuit} (hAO : IsAO2 n C)
    (hcomp : ∀ x : Fin n → Bool, circuitFun n C x =
      decide (∃ u v : Fin n, G.Adj u v ∧ x u = true ∧ x v = true))
    {g : ℕ} (hreach : OrReaches n C C.output g) :
    BelowG n G C g := by
  intro x hxg
  have hout : wireVal n C C.output x = true := wireVal_of_orReaches hAO C.output g hreach x hxg
  have hcf : circuitFun n C x = true := hout
  rw [hcomp, decide_eq_true_eq] at hcf
  exact hcf

private lemma adj_of_and_orReaches {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {C : Circuit} (hAO : IsAO2 n C)
    (hcomp : ∀ x : Fin n → Bool, circuitFun n C x =
      decide (∃ u v : Fin n, G.Adj u v ∧ x u = true ∧ x v = true))
    {a : ℕ} (ha : a < C.gates.length) (hop : (gateAt C a).op = GateOp.and)
    (hreach : OrReaches n C C.output a) {u v : Fin n}
    (hu : u ∈ side C a 0) (hv : v ∈ side C a 1) :
    G.Adj u v := by
  have h0 : wireVal n C (opnd C a 0) (pairInput u v) = true :=
    wireVal_true_of_mem_orIn hAO (by simp [pairInput]) _ hu
  have h1 : wireVal n C (opnd C a 1) (pairInput u v) = true :=
    wireVal_true_of_mem_orIn hAO (by simp [pairInput]) _ hv
  have ha_val : wireVal n C (n + a) (pairInput u v) = true := by
    rw [wireVal_and hAO ha hop, Bool.and_eq_true]
    exact ⟨h0, h1⟩
  rcases belowG_of_orReaches hAO hcomp hreach (pairInput u v) ha_val with ⟨p, q, hpq, hp, hq⟩
  simp only [pairInput, decide_eq_true_eq] at hp hq
  have hne : p ≠ q := G.ne_of_adj hpq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · exact absurd rfl hne
  · exact hpq
  · exact hpq.symm
  · exact absurd rfl hne

def tap {n : Nat} (C : Circuit) (u v : Fin n) : Prop :=
  ∃ a < C.gates.length, (gateAt C a).op = GateOp.and ∧ OrReaches n C C.output a ∧
    ((u ∈ side C a 0 ∧ v ∈ side C a 1) ∨ (v ∈ side C a 0 ∧ u ∈ side C a 1))
noncomputable def hidden (n : Nat) (C : Circuit) : Finset Nat := by
  classical
  exact (Finset.range C.gates.length).filter (fun a => (gateAt C a).op=GateOp.and ∧ ¬OrReaches n C C.output a)

theorem pricedPartial (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (C : Circuit) (hNoC4 : NoFourCycle G) (hAO : IsAO2 n C)
    (hcomp : ∀ x : Fin n → Bool, circuitFun n C x =
      decide (∃ u v : Fin n, G.Adj u v ∧ x u = true ∧ x v = true))
    (supported : ∀u v : Fin n,H.Adj u v → tap C u v) :
    ∃ S : Finset (Fin n), (∀ u v : Fin n, H.Adj u v → u ∈ S ∨ v ∈ S) ∧
      H.edgeFinset.card + S.card + (hidden n C).card ≤ C.size + 1 := by
  classical
  by_cases hempty : H.edgeFinset = ∅
  · refine ⟨∅, ?_, ?_⟩
    · intro u v huv
      have hmem : s(u, v) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
      rw [hempty] at hmem
      simp at hmem
    · have fee : (hidden n C).card≤C.gates.length := by
        have sub : hidden n C ⊆ Finset.range C.gates.length := Finset.filter_subset _ _
        simpa using Finset.card_le_card sub
      simp only [hempty,Finset.card_empty,Nat.add_zero,Nat.zero_add]
      change (hidden n C).card ≤ C.gates.length + 1
      omega
  · have hne_edges : H.edgeFinset.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
    rcases hne_edges with ⟨e0, he0⟩
    have hn_pos : 0 < n := by
      rcases e0 with ⟨u0, v0⟩
      exact Fin.pos u0
    let v0 : Fin n := ⟨0, hn_pos⟩
    let A_used : Finset ℕ := (Finset.range C.gates.length).filter fun a =>
      (gateAt C a).op = GateOp.and ∧ OrReaches n C C.output a ∧
      (side (n := n) C a 0).Nonempty ∧ (side (n := n) C a 1).Nonempty
    let OrTop : Finset ℕ := (Finset.range C.gates.length).filter fun g =>
      (gateAt C g).op = GateOp.or ∧ OrReaches n C C.output g
    let OrBot : Finset ℕ := (Finset.range C.gates.length).filter fun g =>
      (gateAt C g).op = GateOp.or ∧ ¬ BelowG n G C g
    have hA_star : ∀ a ∈ A_used, (side (n := n) C a 0).card = 1 ∨ (side (n := n) C a 1).card = 1 := by
      intro a ha
      simp only [A_used, Finset.mem_filter, Finset.mem_range] at ha
      rcases ha with ⟨halt, haop, hreach, hne0, hne1⟩
      by_contra hboth
      push Not at hboth
      have hpos0 : 0 < (side (n := n) C a 0).card := Finset.Nonempty.card_pos hne0
      have hpos1 : 0 < (side (n := n) C a 1).card := Finset.Nonempty.card_pos hne1
      have hgt0 : 1 < (side (n := n) C a 0).card := by omega
      have hgt1 : 1 < (side (n := n) C a 1).card := by omega
      rcases Finset.one_lt_card.mp hgt0 with ⟨u1, hu1, u2, hu2, hune⟩
      rcases Finset.one_lt_card.mp hgt1 with ⟨w1, hw1, w2, hw2, hwne⟩
      exact no_four_cycle hNoC4 hune hwne
        (adj_of_and_orReaches hAO hcomp halt haop hreach hu1 hw1)
        (adj_of_and_orReaches hAO hcomp halt haop hreach hu1 hw2)
        (adj_of_and_orReaches hAO hcomp halt haop hreach hu2 hw1)
        (adj_of_and_orReaches hAO hcomp halt haop hreach hu2 hw2)
    let ctrSide : ℕ → Fin 2 := fun a => if (side (n := n) C a 0).card = 1 then 0 else 1
    let leafSide : ℕ → Fin 2 := fun a => 1 - ctrSide a
    let ctr : ℕ → Fin n := fun a =>
      if h : (side (n := n) C a (ctrSide a)).Nonempty then h.choose else v0
    have hctr_eq : ∀ a ∈ A_used, side (n := n) C a (ctrSide a) = {ctr a} := by
      intro a ha
      have hcard1 : (side (n := n) C a (ctrSide a)).card = 1 := by
        simp only [ctrSide]
        split_ifs with h0
        · exact h0
        · exact (hA_star a ha).resolve_left h0
      have hne_c : (side (n := n) C a (ctrSide a)).Nonempty :=
        Finset.card_pos.mp (by omega)
      have hmem_c : ctr a ∈ side (n := n) C a (ctrSide a) := by
        simp only [ctr, hne_c, ↓reduceDIte]
        exact hne_c.choose_spec
      rcases Finset.card_eq_one.mp hcard1 with ⟨c, hc⟩
      rw [hc, Finset.mem_singleton] at hmem_c
      rw [hc, hmem_c]
    have hctr_adj : ∀ a ∈ A_used, ∀ u ∈ side (n := n) C a (leafSide a), G.Adj (ctr a) u := by
      intro a ha u hu
      have hA_mem := ha
      simp only [A_used, Finset.mem_filter, Finset.mem_range] at hA_mem
      rcases hA_mem with ⟨halt, haop, hreach, _, _⟩
      have hc_mem : ctr a ∈ side (n := n) C a (ctrSide a) := by
        rw [hctr_eq a ha]; exact Finset.mem_singleton_self _
      have hcs : ctrSide a = 0 ∨ ctrSide a = 1 := by simp only [ctrSide]; split_ifs <;> simp
      rcases hcs with h0 | h1
      · have hl : leafSide a = 1 := by simp [leafSide, h0]
        rw [h0] at hc_mem
        rw [hl] at hu
        exact adj_of_and_orReaches hAO hcomp halt haop hreach hc_mem hu
      · have hl : leafSide a = 0 := by simp [leafSide, h1]
        rw [h1] at hc_mem
        rw [hl] at hu
        exact (adj_of_and_orReaches hAO hcomp halt haop hreach hu hc_mem).symm
    let S : Finset (Fin n) := A_used.image ctr
    have hS_le : S.card ≤ A_used.card := Finset.card_image_le
    have hS_cover : ∀ u v : Fin n, H.Adj u v → u ∈ S ∨ v ∈ S := by
      intro u v huv
      rcases supported _ _ huv with ⟨a, ha, hop, hreach, hside⟩
      have haA : a ∈ A_used := by
        simp only [A_used, Finset.mem_filter, Finset.mem_range]
        rcases hside with ⟨hu0, hv1⟩ | ⟨hv0, hu1⟩
        · exact ⟨ha, hop, hreach, ⟨u, hu0⟩, ⟨v, hv1⟩⟩
        · exact ⟨ha, hop, hreach, ⟨v, hv0⟩, ⟨u, hu1⟩⟩
      have hcs : ctrSide a = 0 ∨ ctrSide a = 1 := by simp only [ctrSide]; split_ifs <;> simp
      have hceq := hctr_eq a haA
      rcases hcs with h0 | h1
      · rw [h0] at hceq
        rcases hside with ⟨hu0, _⟩ | ⟨hv0, _⟩
        · rw [hceq, Finset.mem_singleton] at hu0
          exact Or.inl (Finset.mem_image.mpr ⟨a, haA, hu0.symm⟩)
        · rw [hceq, Finset.mem_singleton] at hv0
          exact Or.inr (Finset.mem_image.mpr ⟨a, haA, hv0.symm⟩)
      · rw [h1] at hceq
        rcases hside with ⟨_, hv1⟩ | ⟨_, hu1⟩
        · rw [hceq, Finset.mem_singleton] at hv1
          exact Or.inr (Finset.mem_image.mpr ⟨a, haA, hv1.symm⟩)
        · rw [hceq, Finset.mem_singleton] at hu1
          exact Or.inl (Finset.mem_image.mpr ⟨a, haA, hu1.symm⟩)
    have hdisj_A_OrTop : Disjoint A_used OrTop := by
      rw [Finset.disjoint_left]
      intro g hg1 hg2
      simp only [A_used, OrTop, Finset.mem_filter, Finset.mem_range] at hg1 hg2
      rw [hg1.2.1] at hg2
      cases hg2.2.1
    have hdisj_A_OrBot : Disjoint A_used OrBot := by
      rw [Finset.disjoint_left]
      intro g hg1 hg2
      simp only [A_used, OrBot, Finset.mem_filter, Finset.mem_range] at hg1 hg2
      rw [hg1.2.1] at hg2
      cases hg2.2.1
    have hdisj_OrTop_OrBot : Disjoint OrTop OrBot := by
      rw [Finset.disjoint_left]
      intro g hg1 hg2
      simp only [OrTop, OrBot, Finset.mem_filter, Finset.mem_range] at hg1 hg2
      exact hg2.2.2 (belowG_of_orReaches hAO hcomp hg1.2.2)
    have hsum_gates : A_used.card + OrTop.card + OrBot.card + (hidden n C).card ≤ C.gates.length := by
      have hdisj1 : Disjoint (A_used ∪ OrTop) OrBot :=
        Finset.disjoint_union_left.mpr ⟨hdisj_A_OrBot, hdisj_OrTop_OrBot⟩
      have hcard_u : (A_used ∪ OrTop ∪ OrBot).card = A_used.card + OrTop.card + OrBot.card := by
        rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj_A_OrTop]
      rw [← hcard_u]
      have keep : A_used ∪ OrTop ∪ OrBot ⊆ Finset.range C.gates.length \ hidden n C := by
        intro g hg
        have mem : (g∈A_used ∨ g∈OrTop) ∨ g∈OrBot := by simpa only [Finset.mem_union] using hg
        rcases mem with (ha|ht)|hb
        · obtain ⟨hr,tag,reach,_,_⟩ := Finset.mem_filter.mp ha
          exact Finset.mem_sdiff.mpr ⟨hr,fun hd=>(Finset.mem_filter.mp hd).2.2 reach⟩
        · obtain ⟨hr,tag,_⟩ := Finset.mem_filter.mp ht
          refine Finset.mem_sdiff.mpr ⟨hr,fun hd=>?_⟩
          have hop := (Finset.mem_filter.mp hd).2.1
          rw [tag] at hop
          cases hop
        · obtain ⟨hr,tag,_⟩ := Finset.mem_filter.mp hb
          refine Finset.mem_sdiff.mpr ⟨hr,fun hd=>?_⟩
          have hop := (Finset.mem_filter.mp hd).2.1
          rw [tag] at hop
          cases hop
      have hs : hidden n C ⊆ Finset.range C.gates.length := Finset.filter_subset _ _
      have cc := Finset.card_le_card keep
      have hh := Finset.card_le_card hs
      rw [Finset.card_sdiff_of_subset hs,Finset.card_range] at cc
      rw [Finset.card_range] at hh
      omega
    have hA_le_OrTop : A_used.card ≤ OrTop.card + 1 := by
      let U : Finset ℕ := A_used ∪ OrTop
      let V : Finset ℕ := U.image fun g => n + g
      have hV_card : V.card = A_used.card + OrTop.card := by
        have hinj : Function.Injective (fun g : ℕ => n + g) := add_right_injective n
        rw [Finset.card_image_of_injective U hinj, Finset.card_union_of_disjoint hdisj_A_OrTop]
      have hV_sub : V ⊆ insert C.output
          ((OrTop ×ˢ (Finset.univ : Finset (Fin 2))).image fun p => opnd C p.1 p.2) := by
        intro w hw
        simp only [V, Finset.mem_image] at hw
        rcases hw with ⟨g, hgU, rfl⟩
        have hreach : OrReaches n C C.output g := by
          simp only [U, A_used, OrTop, Finset.mem_union, Finset.mem_filter, Finset.mem_range] at hgU
          rcases hgU with hgA | hgO
          · exact hgA.2.2.1
          · exact hgO.2.2
        rw [Finset.mem_insert]
        rcases orReaches_parent hAO C.output g hreach with hEq | ⟨h, hh, hhop, hhreach, b, hb⟩
        · exact Or.inl hEq.symm
        · right
          rw [Finset.mem_image]
          refine ⟨(h, b), ?_, hb⟩
          rw [Finset.mem_product]
          refine ⟨?_, Finset.mem_univ b⟩
          simp only [OrTop, Finset.mem_filter, Finset.mem_range]
          exact ⟨hh, hhop, hhreach⟩
      have hcard_le : V.card ≤ OrTop.card * 2 + 1 := by
        calc V.card
            ≤ (insert C.output
                ((OrTop ×ˢ (Finset.univ : Finset (Fin 2))).image fun p => opnd C p.1 p.2)).card :=
              Finset.card_le_card hV_sub
          _ ≤ ((OrTop ×ˢ (Finset.univ : Finset (Fin 2))).image fun p => opnd C p.1 p.2).card + 1 :=
              Finset.card_insert_le _ _
          _ ≤ (OrTop ×ˢ (Finset.univ : Finset (Fin 2))).card + 1 :=
              Nat.add_le_add_right Finset.card_image_le 1
          _ = OrTop.card * 2 + 1 := by simp [Finset.card_product]
      omega
    let Kc : Fin n → Finset ℕ := fun c => A_used.filter fun a => ctr a = c
    let Wc : Fin n → Finset ℕ := fun c => (Kc c).image fun a => opnd C a (leafSide a)
    let Lc : Fin n → Finset (Fin n) := fun c => (Wc c).biUnion (orIn n C)
    let Mc : Fin n → Finset ℕ := fun c => bigOrReach n C (Wc c)
    have hE_sub : H.edgeFinset ⊆ S.biUnion fun c => (Lc c).image fun u => s(c, u) := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : H.Adj u v := SimpleGraph.mem_edgeFinset.mp he
        rcases supported _ _ huv with ⟨a, ha, hop, hreach, hside⟩
        have haA : a ∈ A_used := by
          simp only [A_used, Finset.mem_filter, Finset.mem_range]
          rcases hside with ⟨hu0, hv1⟩ | ⟨hv0, hu1⟩
          · exact ⟨ha, hop, hreach, ⟨u, hu0⟩, ⟨v, hv1⟩⟩
          · exact ⟨ha, hop, hreach, ⟨v, hv0⟩, ⟨u, hu1⟩⟩
        have hcS : ctr a ∈ S := Finset.mem_image.mpr ⟨a, haA, rfl⟩
        have haK : a ∈ Kc (ctr a) := by
          simp [Kc, haA]
        have hwW : opnd C a (leafSide a) ∈ Wc (ctr a) :=
          Finset.mem_image.mpr ⟨a, haK, rfl⟩
        rw [Finset.mem_biUnion]
        refine ⟨ctr a, hcS, ?_⟩
        rw [Finset.mem_image]
        have hcs : ctrSide a = 0 ∨ ctrSide a = 1 := by simp only [ctrSide]; split_ifs <;> simp
        have hceq := hctr_eq a haA
        rcases hcs with h0 | h1
        · have hl : leafSide a = 1 := by simp [leafSide, h0]
          rw [h0] at hceq
          rcases hside with ⟨hu0, hv1⟩ | ⟨hv0, hu1⟩
          · rw [hceq, Finset.mem_singleton] at hu0
            refine ⟨v, ?_, by rw [hu0]⟩
            rw [Finset.mem_biUnion]
            exact ⟨opnd C a (leafSide a), hwW, by rw [hl]; exact hv1⟩
          · rw [hceq, Finset.mem_singleton] at hv0
            refine ⟨u, ?_, by rw [hv0, Sym2.eq_swap]⟩
            rw [Finset.mem_biUnion]
            exact ⟨opnd C a (leafSide a), hwW, by rw [hl]; exact hu1⟩
        · have hl : leafSide a = 0 := by simp [leafSide, h1]
          rw [h1] at hceq
          rcases hside with ⟨hu0, hv1⟩ | ⟨hv0, hu1⟩
          · rw [hceq, Finset.mem_singleton] at hv1
            refine ⟨u, ?_, by rw [hv1, Sym2.eq_swap]⟩
            rw [Finset.mem_biUnion]
            exact ⟨opnd C a (leafSide a), hwW, by rw [hl]; exact hu0⟩
          · rw [hceq, Finset.mem_singleton] at hu1
            refine ⟨v, ?_, by rw [hu1]⟩
            rw [Finset.mem_biUnion]
            exact ⟨opnd C a (leafSide a), hwW, by rw [hl]; exact hv0⟩
    have hE_le : H.edgeFinset.card ≤ ∑ c ∈ S, (Lc c).card := by
      calc H.edgeFinset.card
          ≤ (S.biUnion fun c => (Lc c).image fun u => s(c, u)).card := Finset.card_le_card hE_sub
        _ ≤ ∑ c ∈ S, ((Lc c).image fun u => s(c, u)).card := Finset.card_biUnion_le
        _ ≤ ∑ c ∈ S, (Lc c).card := Finset.sum_le_sum fun c _ => Finset.card_image_le
    have hLc_le : ∀ c ∈ S, (Lc c).card ≤ (Kc c).card + (Mc c).card := by
      intro c _
      have h1 := leaf_count_bound hAO (Mc c).card (Wc c) rfl
      have h2 : (Wc c).card ≤ (Kc c).card := Finset.card_image_le
      exact le_trans h1 (Nat.add_le_add_right h2 _)
    have hK_disj : Set.PairwiseDisjoint (S : Set (Fin n)) Kc := by
      intro c1 _ c2 _ hne
      change Disjoint (Kc c1) (Kc c2)
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      simp only [Kc, Finset.mem_filter] at ha1 ha2
      exact hne (ha1.2.symm.trans ha2.2)
    have hsum_K : ∑ c ∈ S, (Kc c).card ≤ A_used.card := by
      rw [← Finset.card_biUnion hK_disj]
      apply Finset.card_le_card
      intro a ha
      rw [Finset.mem_biUnion] at ha
      rcases ha with ⟨c, _, hac⟩
      exact (Finset.mem_filter.mp hac).1
    have hM_sub : ∀ c ∈ S, Mc c ⊆ OrBot := by
      intro c _ g hg
      simp only [Mc, bigOrReach, Finset.mem_filter, Finset.mem_range] at hg
      rcases hg with ⟨hglt, hgop, hgcard, _, _, _⟩
      simp only [OrBot, Finset.mem_filter, Finset.mem_range]
      refine ⟨hglt, hgop, ?_⟩
      intro hbelow
      have hne_g : (orIn n C (n + g)).Nonempty := Finset.card_pos.mp (by omega)
      rcases hne_g with ⟨u, hu⟩
      have hval : wireVal n C (n + g) (fun i => decide (i = u)) = true :=
        wireVal_true_of_mem_orIn hAO (by simp) (n + g) hu
      rcases hbelow (fun i => decide (i = u)) hval with ⟨p, q, hpq, hp, hq⟩
      simp only [decide_eq_true_eq] at hp hq
      subst hp; subst hq
      exact absurd rfl (G.ne_of_adj hpq)
    have hM_disj : Set.PairwiseDisjoint (S : Set (Fin n)) Mc := by
      intro c1 _ c2 _ hne
      change Disjoint (Mc c1) (Mc c2)
      rw [Finset.disjoint_left]
      intro g hg1 hg2
      simp only [Mc, bigOrReach, Finset.mem_filter, Finset.mem_range] at hg1 hg2
      rcases hg1 with ⟨_, _, hgcard, w1, hw1, hw1g⟩
      rcases hg2 with ⟨_, _, _, w2, hw2, hw2g⟩
      simp only [Wc, Finset.mem_image] at hw1 hw2
      rcases hw1 with ⟨a1, ha1, rfl⟩
      rcases hw2 with ⟨a2, ha2, rfl⟩
      simp only [Kc, Finset.mem_filter] at ha1 ha2
      have hgt1 : 1 < (orIn n C (n + g)).card := by omega
      rcases Finset.one_lt_card.mp hgt1 with ⟨u1, hu1, u2, hu2, hune⟩
      have hsub1 : orIn n C (n + g) ⊆ side C a1 (leafSide a1) := orIn_subset_of_orReaches hAO hw1g
      have hsub2 : orIn n C (n + g) ⊆ side C a2 (leafSide a2) := orIn_subset_of_orReaches hAO hw2g
      have h1u1 : G.Adj c1 u1 := ha1.2 ▸ hctr_adj a1 ha1.1 u1 (hsub1 hu1)
      have h1u2 : G.Adj c1 u2 := ha1.2 ▸ hctr_adj a1 ha1.1 u2 (hsub1 hu2)
      have h2u1 : G.Adj c2 u1 := ha2.2 ▸ hctr_adj a2 ha2.1 u1 (hsub2 hu1)
      have h2u2 : G.Adj c2 u2 := ha2.2 ▸ hctr_adj a2 ha2.1 u2 (hsub2 hu2)
      exact no_four_cycle hNoC4 hne hune h1u1 h1u2 h2u1 h2u2
    have hsum_M : ∑ c ∈ S, (Mc c).card ≤ OrBot.card := by
      rw [← Finset.card_biUnion hM_disj]
      apply Finset.card_le_card
      intro g hg
      rw [Finset.mem_biUnion] at hg
      rcases hg with ⟨c, hcS, hgc⟩
      exact hM_sub c hcS hgc
    have hE_bound : H.edgeFinset.card ≤ A_used.card + OrBot.card := by
      calc H.edgeFinset.card
          ≤ ∑ c ∈ S, (Lc c).card := hE_le
        _ ≤ ∑ c ∈ S, ((Kc c).card + (Mc c).card) := Finset.sum_le_sum hLc_le
        _ = (∑ c ∈ S, (Kc c).card) + ∑ c ∈ S, (Mc c).card := Finset.sum_add_distrib
        _ ≤ A_used.card + OrBot.card := Nat.add_le_add hsum_K hsum_M
    refine ⟨S, hS_cover, ?_⟩
    change H.edgeFinset.card + S.card + (hidden n C).card ≤ C.gates.length + 1
    omega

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
namespace PEqualNP.Outside.L_meta_9792.PartialBoard
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm PEqualNP.ReadK
set_option maxRecDepth 32768
set_option maxHeartbeats 0
abbrev V := Fin 24
def edges : List (Nat × Nat) := [(0, 15), (0, 21), (0, 23), (1, 16), (1, 22), (2, 13), (2, 17), (2, 23), (3, 13), (3, 14), (3, 18), (4, 14), (4, 15), (4, 19), (5, 13), (5, 15), (5, 16), (5, 20), (6, 14), (6, 16), (6, 17), (6, 21), (7, 15), (7, 17), (7, 18), (7, 22), (8, 16), (8, 18), (8, 19), (8, 23), (9, 17), (9, 19), (9, 20), (10, 18), (10, 20), (10, 21), (11, 13), (11, 19), (11, 21), (11, 22), (12, 14), (12, 20), (12, 22), (12, 23)]
def rel (a b : V) := (a.val,b.val) ∈ edges ∨ (b.val,a.val) ∈ edges
instance (a b : V) : Decidable (rel a b) := by unfold rel; infer_instance
def G : SimpleGraph V where
  Adj := rel
  symm := ⟨fun a b h => Or.symm h⟩
  loopless := by
    have h : ∀ a : V, ¬rel a a := by decide +kernel
    exact ⟨h⟩
instance : DecidableRel G.Adj := fun a b => inferInstanceAs (Decidable (rel a b))

theorem c4 : NoFourCycle G := by decide +kernel
theorem edgeCount : G.edgeFinset.card = 44 := by decide +kernel


def pruned (a b : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x≠a ∧ x≠b ∧ y≠a ∧ y≠b
  symm := ⟨fun x y h => ⟨h.1.symm,h.2.2.2.1,h.2.2.2.2,h.2.1,h.2.2.1⟩⟩
  loopless := ⟨fun x h => (G.ne_of_adj h.1) rfl⟩
instance (a b : V) : DecidableRel (pruned a b).Adj := fun x y =>
  inferInstanceAs (Decidable (G.Adj x y ∧ x≠a ∧ x≠b ∧ y≠a ∧ y≠b))
def endpoint (t : Fin 44) : V × V := (edges.map (fun e => ((⟨e.1 % 24, Nat.mod_lt _ (by decide)⟩ : V),(⟨e.2 % 24, Nat.mod_lt _ (by decide)⟩ : V)))).getD t.val (0,0)
theorem indexed : ∀ a b : V,G.Adj a b → ∃ t, endpoint t=(a,b) ∨ endpoint t=(b,a) := by decide +kernel
def pairs : Array (Array Nat) := #[#[85,110,208,185,258,235,140,165,46,71],#[85,158,135,208,185,258,115,236,46,71],#[61,86,183,208,233,258,115,140,165,46],#[85,110,135,161,258,211,236,21,190,71],#[85,158,135,208,185,258,115,236,21,71],#[86,111,208,185,258,235,140,165,46,23],#[85,110,183,208,258,235,140,165,46,23],#[85,158,135,208,185,258,115,236,21,46],#[158,111,208,185,258,235,140,21,46,71],#[133,183,208,161,258,115,236,21,46,71],#[133,110,183,208,65,235,260,165,46,23],#[85,183,208,161,258,235,140,21,46,71],#[85,158,208,185,258,235,140,21,46,71],#[85,158,135,208,185,258,236,21,46,71],#[86,111,160,185,258,211,236,21,46,71],#[61,86,160,185,258,115,236,21,46,215],#[85,158,183,65,258,115,236,21,46,215],#[85,158,111,208,185,258,235,21,46,71],#[85,111,40,65,258,235,140,21,190,215],#[85,110,183,65,258,235,140,21,46,215],#[85,110,183,136,258,211,236,21,46,71],#[85,110,183,208,65,258,235,140,46,23],#[133,86,208,161,258,115,236,21,46,71],#[85,158,111,208,258,235,140,21,46,71],#[133,86,111,208,65,235,260,165,46,23],#[85,110,135,40,65,258,211,236,165,23],#[133,86,183,161,258,115,236,21,46,71],#[61,86,135,40,233,115,260,165,190,23],#[85,110,135,40,65,258,236,165,190,23],#[133,86,183,160,65,258,115,236,21,46],#[85,158,183,208,258,115,140,21,46,71],#[85,110,183,160,65,258,140,21,46,215],#[85,158,135,208,185,258,115,21,46,71],#[85,158,183,208,233,115,140,21,46,71],#[133,86,183,160,233,210,115,21,46,71],#[61,86,183,160,233,210,115,140,46,23],#[110,183,160,233,90,211,140,21,46,71],#[85,110,183,160,233,210,140,21,46,71],#[61,86,183,160,233,210,115,140,46,23],#[85,158,183,40,233,210,115,140,21,71],#[85,183,160,233,210,115,140,21,46,71],#[133,86,183,160,233,210,115,21,46,71],#[85,158,183,40,233,210,115,140,21,71],#[61,86,183,160,233,210,115,140,21,46]]

def num (t : Fin 44) (i : Fin 10) := (pairs[t.val]?.getD #[])[i.val]?.getD 0
def L (t : Fin 44) (i : Fin 10) : V := ⟨(num t i / 24)%24,Nat.mod_lt _ (by decide)⟩
def R (t : Fin 44) (i : Fin 10) : V := ⟨num t i%24,Nat.mod_lt _ (by decide)⟩
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
theorem matched : ∀ t i, (pruned (endpoint t).1 (endpoint t).2).Adj (L t i) (R t i) := by decide +kernel
theorem separate : ∀ t i j, i≠j →
  L t i ≠ L t j ∧ L t i ≠ R t j ∧ R t i ≠ L t j ∧ R t i ≠ R t j := by decide +kernel
theorem cardinal : ∀ t, 37≤(pruned (endpoint t).1 (endpoint t).2).edgeFinset.card := by decide +kernel
theorem price (t : Fin 44) (S : Finset V) (cov : ∀ x y, (pruned (endpoint t).1 (endpoint t).2).Adj x y → x∈S ∨ y∈S) : 10≤S.card := by
  classical
  let pick (i : Fin 10) : V := if L t i∈S then L t i else R t i
  have mem (i : Fin 10) : pick i∈S := by
    by_cases h : L t i∈S
    · simpa [pick,h] using h
    · simpa [pick,h] using (cov _ _ (matched t i)).resolve_left h
  have inj : Function.Injective pick := by
    intro i j eq
    by_contra ne
    obtain ⟨a,b,c,d⟩:=separate t i j ne
    by_cases hi : L t i∈S <;> by_cases hj : L t j∈S <;> simp only [pick,hi,hj,ite_true,ite_false] at eq
    · exact a eq
    · exact b eq
    · exact c eq
    · exact d eq
  let emb (i : Fin 10) : {v // v∈S} := ⟨pick i,mem i⟩
  have h:=Fintype.card_le_of_injective emb (fun i j e=>inj (congrArg Subtype.val e))
  simpa only [Fintype.card_fin,Fintype.card_coe] using h
end PEqualNP.Outside.L_meta_9792.PartialBoard
namespace PEqualNP.Outside.L_meta_9792.PartialBoard
open PEqualNP.Outside.L_meta_9792.PartialOwners
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.CleanedNonEdge PEqualNP.TopForm PEqualNP.ReadK
theorem triangleFree : ∀ x y z : V, G.Adj x y → G.Adj x z → G.Adj y z → False := by decide +kernel
theorem squareFree : ∀ a b u v : V, a≠b → u≠v → G.Adj a u → G.Adj a v → G.Adj b u → G.Adj b v → False := by
  intro a b u v ab uv au av bu bv
  have both : ∀ z ∈ ({u,v} : Finset V), G.Adj a z ∧ G.Adj b z := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact ⟨au,bu⟩
    · exact ⟨av,bv⟩
  have sub : ({u,v} : Finset V) ⊆ Finset.univ.filter (fun z => G.Adj a z ∧ G.Adj b z) := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,both z hz⟩
  have sz := Finset.card_le_card sub
  have upper := c4 a b ab
  have two : ({u,v} : Finset V).card=2 := by simp [uv]
  omega
theorem centers (f : Fin 3→V→Bool) (sound : ∀ x y, Grant9792.ThreeDyads.good f x y → G.Adj x y) :
    ∃t : Fin 44,∀p q, Grant9792.ThreeDyads.good f p q →
      p=(endpoint t).1 ∨ p=(endpoint t).2 ∨ q=(endpoint t).1 ∨ q=(endpoint t).2 := by
  classical
  let good := Grant9792.ThreeDyads.good f
  have ex : ∃a b,G.Adj a b ∧ (∀p q,good p q → p=a ∨ p=b ∨ q=a ∨ q=b) := by
    by_cases two : ∃x y z w, x≠z ∧ x≠w ∧ y≠z ∧ y≠w ∧ good x y ∧ good z w
    · obtain ⟨x,y,z,w,xz,xw,yz,yw,g,h⟩:=two
      obtain ⟨a,b,edge,_,_,all⟩:=Grant9792.ThreeDyads.doubleStar G f sound triangleFree squareFree x y z w ⟨xz,xw,yz,yw⟩ g h
      exact ⟨a,b,sound a b edge,fun p q h=>by have := all p q h; tauto⟩
    · by_cases some : ∃a b,good a b
      · obtain ⟨a,b,e⟩:=some
        refine ⟨a,b,sound _ _ e,?_⟩
        intro p q h
        by_contra gap
        push_neg at gap
        exact two ⟨p,q,a,b,gap.1,gap.2.1,gap.2.2.1,gap.2.2.2,h,e⟩
      · exact ⟨0,15,by decide +kernel,fun p q h=>False.elim (some ⟨p,q,h⟩)⟩
  obtain ⟨a,b,adj,all⟩:=ex
  obtain ⟨t,ht|ht⟩:=indexed a b adj
  · exact ⟨t,fun p q h=>by simpa only [ht] using all p q h⟩
  · refine ⟨t,?_⟩
    intro p q h
    rw [ht]
    have := all p q h
    tauto
theorem shared47 (C : Circuit) (ao : IsAO2 24 C)
    (ok : ∀ x : V→Bool, circuitFun 24 C x=decide (∃u v : V,G.Adj u v ∧ x u=true ∧ x v=true))
    (hiddenOne : (hidden 24 C).card=1) : 47≤C.size := by
  classical
  obtain ⟨h,eq⟩:=Finset.card_eq_one.mp hiddenOne
  have inside : h∈hidden 24 C := by simp [eq]
  obtain ⟨size,op,_⟩ := Finset.mem_filter.mp inside
  have only (j : Nat) (sz : j<C.gates.length) (oj : (gateAt C j).op=GateOp.and) :
      j=h ∨ OrReaches 24 C C.output j := by
    by_cases reach : OrReaches 24 C C.output j
    · exact Or.inr reach
    · have mem : j∈hidden 24 C := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr sz,oj,reach⟩
      exact Or.inl (by simpa only [eq,Finset.mem_singleton] using mem)
  obtain ⟨f,safe,cover⟩:=physicalColors ao ok (Finset.mem_range.mp size) op only
  obtain ⟨t,keep⟩:=centers f safe
  let H := pruned (endpoint t).1 (endpoint t).2
  have yes (u v : V) (e : H.Adj u v) : tap C u v := by
    rcases cover _ _ e.1 with hit|g
    · exact hit
    · have h':=keep _ _ g
      rcases e with ⟨_,n1,n2,n3,n4⟩
      tauto
  obtain ⟨S,cov,budget⟩ := pricedPartial 24 G H C c4 ao ok yes
  have a := cardinal t
  have b := price t S cov
  change (pruned (endpoint t).1 (endpoint t).2).edgeFinset.card + S.card + (hidden 24 C).card ≤ C.size+1 at budget
  omega
end PEqualNP.Outside.L_meta_9792.PartialBoard
