import PEqualNP.Defs


namespace PEqualNP.Outside.L_meta_18963.D18961
namespace S90
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover
open PEqualNP.EdgeOwnership PEqualNP.CleanedNonEdge PEqualNP.TopForm

def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl stepWire x := rfl

lemma foldl_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl stepWire w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hlt : i < (stepWire w g).length := by simp [stepWire]; omega
    rw [ih (stepWire w g) hlt]
    simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_ge (w : List Bool) (i : ℕ) (hi : w.length ≤ i) : w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

lemma foldl_getD_gate (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < gs.length) :
    (gs.foldl stepWire w).getD (w.length + j) false =
      (gs[j]).op.eval ((gs[j]).inputs.map fun i =>
        if i < w.length + j then (gs.foldl stepWire w).getD i false else false) := by
  induction gs generalizing w j with
  | nil => simp at hj
  | cons g gs ih =>
    rw [List.foldl_cons]
    cases j with
    | zero =>
      have h1 : w.length < (stepWire w g).length := by simp [stepWire]
      rw [Nat.add_zero, foldl_getD_lt gs (stepWire w g) w.length h1]
      simp only [List.getElem_cons_zero]
      have h2 : (stepWire w g).getD w.length false =
          g.op.eval (g.inputs.map fun i => w.getD i false) := by
        simp [stepWire, List.getD_eq_getElem?_getD]
      rw [h2]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases hi : i < w.length
      · rw [ite_eq_left hi, foldl_getD_lt gs (stepWire w g) i (by simp [stepWire]; omega)]
        simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      · rw [ite_eq_right hi]; exact getD_ge w i (by omega)
    | succ j =>
      have hj' : j < gs.length := by simpa using hj
      have key := ih (stepWire w g) j hj'
      have hl : (stepWire w g).length = w.length + 1 := by simp [stepWire]
      rw [hl] at key
      have e : w.length + (j + 1) = w.length + 1 + j := by omega
      simp only [List.getElem_cons_succ]
      rw [e]
      exact key

def val (C : Circuit) (x : List Bool) (u : ℕ) : Bool := (C.wires x).getD u false

lemma gateAt_eq {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j = C.gates[j] := by
  simp [gateAt, List.getD_eq_getElem?_getD, hj]

lemma gateAt_mem {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j ∈ C.gates := by
  rw [gateAt_eq hj]; exact List.getElem_mem hj

lemma val_input {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ} (hu : u < n) :
    val C x u = x.getD u false := by
  unfold val; rw [wires_eq_foldl]; exact foldl_getD_lt _ _ _ (by omega)

lemma val_gate {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {j : ℕ}
    (hj : j < C.gates.length) :
    val C x (n + j) = (gateAt C j).op.eval ((gateAt C j).inputs.map fun i =>
      if i < n + j then val C x i else false) := by
  subst hx
  rw [gateAt_eq hj]
  exact foldl_getD_gate C.gates x j hj

lemma val_or {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {r : ℕ}
    (hr : r < C.gates.length) (hop : (gateAt C r).op = GateOp.or) :
    val C x (n + r) = true ↔ ∃ i ∈ (gateAt C r).inputs, i < n + r ∧ val C x i = true := by
  rw [val_gate hx hr, hop]
  simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
  constructor
  · rintro ⟨i, hi, h⟩
    by_cases hlt : i < n + r
    · rw [ite_eq_left hlt] at h; exact ⟨i, hi, hlt, h⟩
    · rw [ite_eq_right hlt] at h; cases h
  · rintro ⟨i, hi, hlt, h⟩
    exact ⟨i, hi, by rw [ite_eq_left hlt]; exact h⟩

lemma val_and {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {r : ℕ}
    (hr : r < C.gates.length) (hop : (gateAt C r).op = GateOp.and) :
    val C x (n + r) = true ↔ ∀ i ∈ (gateAt C r).inputs, i < n + r ∧ val C x i = true := by
  rw [val_gate hx hr, hop]
  simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
  constructor
  · intro h i hi
    have h' := h i hi
    by_cases hlt : i < n + r
    · rw [ite_eq_left hlt] at h'; exact ⟨hlt, h'⟩
    · rw [ite_eq_right hlt] at h'; cases h'
  · intro h i hi
    rw [ite_eq_left (h i hi).1]; exact (h i hi).2

lemma val_ofFn {n : ℕ} (C : Circuit) (x : Fin n → Bool) (u : Fin n) :
    val C (List.ofFn x) u.val = x u := by
  rw [val_input (n := n) (by simp) u.isLt]
  simp [List.getD_eq_getElem?_getD]

def OrStep (n : ℕ) (C : Circuit) (w w' : ℕ) : Prop :=
  ∃ k, k < C.gates.length ∧ w = n + k ∧ (gateAt C k).op = GateOp.or ∧
    w' ∈ (gateAt C k).inputs ∧ w' < n + k

lemma orStep_up {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {w w' : ℕ}
    (h : Relation.ReflTransGen (OrStep n C) w w') (hv : val C x w' = true) :
    val C x w = true := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hv
  | head hstep _ ih =>
    obtain ⟨k, hk, rfl, hop, hin, hlt⟩ := hstep
    exact (val_or hx hk hop).mpr ⟨_, hin, hlt, ih⟩


lemma pairInput_left {n : ℕ} (u v : Fin n) : pairInput u v u = true := by
  simp [pairInput]


lemma pairInput_right {n : ℕ} (u v : Fin n) : pairInput u v v = true := by
  simp [pairInput]


lemma pairInput_true {n : ℕ} (u v w : Fin n) : pairInput u v w = true ↔ w = u ∨ w = v := by
  simp [pairInput]


lemma graphFun_pair {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) :
    graphFun G ∅ (pairInput u v) = true ↔ G.Adj u v := by
  simp only [graphFun, Finset.notMem_empty, false_and, exists_false, decide_false,
    Bool.false_or, decide_eq_true_eq, pairInput_true]
  constructor
  · rintro ⟨a, b, hab, ha, hb⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (G.irrefl hab).elim
    · exact hab
    · exact hab.symm
    · exact (G.irrefl hab).elim
  · intro h
    exact ⟨u, v, h, Or.inl rfl, Or.inr rfl⟩


lemma reach_var_val {n : ℕ} {C : Circuit} (x : Fin n → Bool) (p : ℕ) (t : Fin n)
    (hr : Relation.ReflTransGen (OrStep n C) p t.val) (ht : x t = true) :
    val C (List.ofFn x) p = true :=
  orStep_up (n := n) (by simp) hr (by rw [val_ofFn]; exact ht)


lemma side_adj {n : ℕ} (G : SimpleGraph (Fin n)) {C : Circuit} (F : (Fin n → Bool) → Bool)
    (hF : ∀ u v : Fin n, F (pairInput u v) = true → G.Adj u v)
    (a : ℕ) (ha : a < C.gates.length) (hop : (gateAt C a).op = GateOp.and)
    (hbel : ∀ x : Fin n → Bool, val C (List.ofFn x) (n + a) = true → F x = true)
    (p q : ℕ) (hin : (gateAt C a).inputs = [p, q]) (hp : p < n + a) (hq : q < n + a)
    (u v : Fin n) (hu : Relation.ReflTransGen (OrStep n C) p u.val)
    (hv : Relation.ReflTransGen (OrStep n C) q v.val) : G.Adj u v := by
  apply hF
  apply hbel
  rw [val_and (n := n) (by simp) ha hop, hin]
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · exact ⟨hp, reach_var_val _ _ u hu (pairInput_left u v)⟩
  · exact ⟨hq, reach_var_val _ _ v hv (pairInput_right u v)⟩

lemma orSets_len (n : ℕ) (gs : List Gate) (cs : List (List ℕ)) :
    (gs.foldl (orStep n) cs).length = cs.length + gs.length := by
  induction gs generalizing cs with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [orStep]
    omega

lemma orSets_char (n : ℕ) (gs : List Gate) :
    ∀ i j, i ∈ (gs.foldl (orStep n) []).getD j [] ↔
      j < gs.length ∧ (i = j ∨ ((gs.getD j ⟨GateOp.or, []⟩).op = GateOp.or ∧
        ∃ w ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, n ≤ w ∧ w < n + j ∧
          i ∈ (gs.foldl (orStep n) []).getD (w - n) [])) := by
  induction gs using List.reverseRecOn with
  | nil => intro i j; simp
  | append_singleton gs g ih =>
    intro i j
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hlen : (gs.foldl (orStep n) []).length = gs.length := by
      rw [orSets_len]; simp
    have key : ∀ k, k < gs.length →
        (orStep n (gs.foldl (orStep n) []) g).getD k [] =
          (gs.foldl (orStep n) []).getD k [] := by
      intro k hk
      simp only [orStep, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
    rcases Nat.lt_trichotomy j gs.length with h | h | h
    · have e1 : (gs ++ [g]).getD j ⟨GateOp.or, []⟩ = gs.getD j ⟨GateOp.or, []⟩ := by
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left h]
      rw [key j h, ih i j, e1]
      constructor
      · rintro ⟨_, h3⟩
        refine ⟨by simp; omega, ?_⟩
        rcases h3 with h3 | ⟨hop, w, hw, h1, h2, h3⟩
        · exact Or.inl h3
        · refine Or.inr ⟨hop, w, hw, h1, h2, ?_⟩
          rw [key (w - n) (by omega)]
          exact h3
      · rintro ⟨_, h3⟩
        refine ⟨h, ?_⟩
        rcases h3 with h3 | ⟨hop, w, hw, h1, h2, h3⟩
        · exact Or.inl h3
        · rw [key (w - n) (by omega)] at h3
          exact Or.inr ⟨hop, w, hw, h1, h2, h3⟩
    · subst h
      have e1 : (gs ++ [g]).getD gs.length ⟨GateOp.or, []⟩ = g := by
        simp [List.getD_eq_getElem?_getD]
      rw [e1]
      by_cases hop : g.op = GateOp.or
      · have e2 : (orStep n (gs.foldl (orStep n) []) g).getD gs.length [] =
            gs.length :: (g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + gs.length))).flatMap
              (fun w => (gs.foldl (orStep n) []).getD (w - n) []) := by
          simp only [orStep, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by omega)]
          simp [hlen, hop]
        rw [e2]
        simp only [List.mem_cons, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro (h3 | ⟨w, ⟨hw, h1, h2⟩, h3⟩)
          · exact ⟨by simp, Or.inl h3⟩
          · refine ⟨by simp, Or.inr ⟨hop, w, hw, h1, h2, ?_⟩⟩
            rw [key (w - n) (by omega)]
            exact h3
        · rintro ⟨_, h3 | ⟨_, w, hw, h1, h2, h3⟩⟩
          · exact Or.inl h3
          · rw [key (w - n) (by omega)] at h3
            exact Or.inr ⟨w, ⟨hw, h1, h2⟩, h3⟩
      · have e2 : (orStep n (gs.foldl (orStep n) []) g).getD gs.length [] = [gs.length] := by
          simp only [orStep, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by omega)]
          simp [hlen, hop]
        rw [e2]
        simp only [List.mem_singleton]
        constructor
        · intro h3
          exact ⟨by simp, Or.inl h3⟩
        · rintro ⟨_, h3 | ⟨hop2, _⟩⟩
          · exact h3
          · exact (hop hop2).elim
    · have e0 : (orStep n (gs.foldl (orStep n) []) g).getD j [] = [] := by
        simp only [orStep, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_none (by simp; omega)]
        rfl
      rw [e0]
      constructor
      · intro h0; simp at h0
      · rintro ⟨h0, _⟩
        simp at h0
        omega

lemma orReaches_iff (n : ℕ) (C : Circuit) (k g : ℕ) :
    OrReaches n C (n + k) g ↔ k < C.gates.length ∧ (g = k ∨ ((gateAt C k).op = GateOp.or ∧
      ∃ i ∈ (gateAt C k).inputs, i < n + k ∧ OrReaches n C i g)) := by
  have h := orSets_char n C.gates g k
  unfold OrReaches orSets gateAt
  have e : n + k - n = k := by omega
  rw [e, h]
  constructor
  · rintro ⟨_, hk, h3⟩
    refine ⟨hk, ?_⟩
    rcases h3 with h3 | ⟨hop, w, hw, h1, h2, h3⟩
    · exact Or.inl h3
    · exact Or.inr ⟨hop, w, hw, h2, h1, h3⟩
  · rintro ⟨hk, h3⟩
    refine ⟨by omega, hk, ?_⟩
    rcases h3 with h3 | ⟨hop, w, hw, h2, h1, h3⟩
    · exact Or.inl h3
    · exact Or.inr ⟨hop, w, hw, h1, h2, h3⟩

lemma orReaches_reach {n : ℕ} {C : Circuit} (g : ℕ) :
    ∀ w, OrReaches n C w g →
      Relation.ReflTransGen (OrStep n C) w (n + g) ∧ g < C.gates.length := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro h
    have hnw : n ≤ w := h.1
    obtain ⟨k, rfl⟩ : ∃ k, w = n + k := ⟨w - n, by omega⟩
    obtain ⟨hk, h3⟩ := (orReaches_iff n C k g).mp h
    rcases h3 with rfl | ⟨hop, i, hi, hlt, hr⟩
    · exact ⟨Relation.ReflTransGen.refl, hk⟩
    · obtain ⟨hr2, hg⟩ := ih i hlt hr
      exact ⟨Relation.ReflTransGen.head ⟨k, hk, rfl, hop, hi, hlt⟩ hr2, hg⟩

lemma mem_orIn_reach {n : ℕ} {C : Circuit} {p : ℕ} (u : Fin n)
    (hu : u ∈ PEqualNP.TopForm.orIn n C p) :
    Relation.ReflTransGen (OrStep n C) p u.val := by
  simp only [PEqualNP.TopForm.orIn, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  rcases hu with h | ⟨k, hk, hr, hop, hin⟩
  · rw [h]
  · exact (orReaches_reach k p hr).1.tail ⟨k, hk, rfl, hop, hin, by omega⟩


lemma top_facts {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit)
    (h4 : NoFourCycle G) (hL : IsLeastAO G C) (a : ℕ) (ha : a ∈ tops G C) :
    Disjoint (side (n := n) C a 0) (side (n := n) C a 1) ∧
    (∀ u ∈ side (n := n) C a 0, ∀ v ∈ side (n := n) C a 1, G.Adj u v) ∧
    ((side (n := n) C a 0).card ≤ 1 ∨ (side (n := n) C a 1).card ≤ 1) := by
  obtain ⟨⟨hAO, hRB, h2⟩, hfun, _⟩ := hL
  simp only [tops, gatesWhere, Finset.mem_filter, Finset.mem_range] at ha
  obtain ⟨halen, hop, hbel⟩ := ha
  obtain ⟨p, q, hin⟩ := List.length_eq_two.mp (h2 _ (gateAt_mem halen))
  have hp : p < n + a := hRB a halen p (by rw [hin]; simp)
  have hq : q < n + a := hRB a halen q (by rw [hin]; simp)
  have e0 : opnd C a 0 = p := by simp [opnd, hin]
  have e1 : opnd C a 1 = q := by simp [opnd, hin]
  have hadj : ∀ u ∈ side (n := n) C a 0, ∀ v ∈ side (n := n) C a 1, G.Adj u v := by
    intro u hu v hv
    simp only [side, e0] at hu
    simp only [side, e1] at hv
    exact side_adj G (graphFun G ∅) (fun u v h => (graphFun_pair G u v).mp h) a halen hop hbel
      p q hin hp hq u v (mem_orIn_reach u hu) (mem_orIn_reach v hv)
  refine ⟨?_, hadj, ?_⟩
  · rw [Finset.disjoint_left]
    intro u hu hv
    exact G.irrefl (hadj u hu u hv)
  · by_contra hcon
    simp only [not_or, not_le] at hcon
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcon.1
    have hsub : side (n := n) C a 1 ⊆ Finset.univ.filter (fun w => G.Adj x w ∧ G.Adj y w) := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hadj x hx w hw, hadj y hy w hw⟩
    have h5 := Finset.card_le_card hsub
    have h6 := h4 x y hxy
    omega

end S90

open PEqualNP.TopForm PEqualNP.CircuitLowerBounds

theorem centered_cover {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit)
    (h4 : NoFourCycle G) (hL : IsLeastAO G C) :
    ∃ K : Finset (Fin n), (G.deleteEdges (Ustar G C : Set (Sym2 (Fin n)))).IsVertexCover
        (K : Set (Fin n)) ∧ K.card ≤ (tops G C \ centreless G C).card := by
  classical
  let T := tops G C \ centreless G C
  have owner_exists (a : {a // a ∈ T}) : ∃ c : Fin n,
      ∀ u ∈ side C a.1 0, ∀ v ∈ side C a.1 1, c = u ∨ c = v := by
    obtain ⟨ht, hz⟩ := Finset.mem_sdiff.mp a.2
    have hn : ¬ (side (n:=n) C a.1 0 = ∅ ∨ side (n:=n) C a.1 1 = ∅) :=
      fun h => hz (Finset.mem_filter.mpr ⟨ht, h⟩)
    rcases (S90.top_facts G C h4 hL a.1 ht).2.2 with hl | hr
    · obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr (fun h => hn (Or.inl h))
      exact ⟨c, fun u hu _ _ => Or.inl (Finset.card_le_one.mp hl c hc u hu)⟩
    · obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr (fun h => hn (Or.inr h))
      exact ⟨c, fun _ _ v hv => Or.inr (Finset.card_le_one.mp hr c hc v hv)⟩
  choose center hcenter using owner_exists
  refine ⟨T.attach.image center, ?_, (by simpa only [Finset.card_attach] using (Finset.card_image_le (s := T.attach) (f := center)))⟩
  intro u v huv
  obtain ⟨hadj, hkeep⟩ := SimpleGraph.deleteEdges_adj.mp huv
  have hstar : s(u,v) ∈ starEdges G C := by
    by_contra hx
    exact hkeep (Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, hx⟩)
  obtain ⟨a, ha, hp⟩ := Finset.mem_biUnion.mp hstar
  obtain ⟨⟨i,j⟩, hij, he⟩ := Finset.mem_image.mp hp
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
  have haT : a ∈ T := Finset.mem_sdiff.mpr ⟨ha, fun hz => by
    rcases (Finset.mem_filter.mp hz).2 with h | h
    · exact (Finset.nonempty_iff_ne_empty.mp ⟨i, hi⟩) h
    · exact (Finset.nonempty_iff_ne_empty.mp ⟨j, hj⟩) h⟩
  let k : {a // a ∈ T} := ⟨a, haT⟩
  have hc := hcenter k i hi j hj
  have hm : center k ∈ T.attach.image center :=
    Finset.mem_image.mpr ⟨k, T.mem_attach k, rfl⟩
  change u ∈ T.attach.image center ∨ v ∈ T.attach.image center
  change s(i,j) = s(u,v) at he
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases hc with h | h <;>
    rw [h] at hm <;> tauto


abbrev PG23 : SimpleGraph (Fin 26) :=
  SimpleGraph.fromRel fun (x4 x5 : Fin 26) =>
    x4.val < 13 ∧ 13 ≤ x5.val ∧ (x4.val + x5.val) % 13 ∈ [0, 1, 3, 9]

def pgRelB (u v : ℕ) : Bool :=
  decide (u < 13) && decide (13 ≤ v) && ([0, 1, 3, 9].contains ((u + v) % 13))

def pgAdjB (u v : ℕ) : Bool :=
  pgRelB u v || pgRelB v u

lemma pgAdj_iff (u v : Fin 26) : PG23.Adj u v ↔ pgAdjB u.val v.val = true := by
  simp only [PG23, SimpleGraph.fromRel_adj, pgAdjB, pgRelB, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨_, h⟩
    tauto
  · intro h
    refine ⟨?_, by tauto⟩
    intro heq
    subst heq
    rcases h with ⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, _⟩ <;> omega

def noC4B : Bool :=
  (List.range 26).all fun a =>
    (List.range 26).all fun b =>
      decide (a = b) || decide (((List.range 26).countP fun w => pgAdjB a w && pgAdjB b w) ≤ 1)

lemma noC4B_true : noC4B = true := by decide +kernel

lemma countP_fin26 (p : ℕ → Bool) :
    (Finset.univ.filter fun w : Fin 26 => p w.val = true).card = (List.range 26).countP p := by
  rw [List.countP_eq_length_filter]
  have h1 : (Finset.univ.filter fun w : Fin 26 => p w.val = true).card =
      ((List.finRange 26).filter fun w : Fin 26 => p w.val).length := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 26).filter _)]
    congr 1
    ext w
    simp
  rw [h1]
  have hmap : (List.range 26) = (List.finRange 26).map Fin.val := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp
  rw [hmap, List.filter_map, List.length_map]
  rfl

lemma PG23_noFourCycle : NoFourCycle PG23 := by
  intro a b hab
  have h := noC4B_true
  simp only [noC4B, List.all_eq_true, List.mem_range] at h
  have h1 := h a.val a.isLt b.val b.isLt
  have hne : a.val ≠ b.val := fun he => hab (Fin.ext he)
  simp only [Bool.or_eq_true, decide_eq_true_eq, hne, false_or] at h1
  have heq : (Finset.univ.filter fun w : Fin 26 => PG23.Adj a w ∧ PG23.Adj b w) =
      (Finset.univ.filter fun w : Fin 26 => (pgAdjB a.val w.val && pgAdjB b.val w.val) = true) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pgAdj_iff, Bool.and_eq_true]
  rw [heq, countP_fin26 (fun w => pgAdjB a.val w && pgAdjB b.val w)]
  exact h1


end PEqualNP.Outside.L_meta_18963.D18961


namespace PEqualNP.Outside.L_meta_18963

namespace Glue17503

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.EdgeOwnership PEqualNP.CleanedNonEdge PEqualNP.TopForm




abbrev PG23 : SimpleGraph (Fin 26) :=
  SimpleGraph.fromRel fun (x4 x5 : Fin 26) =>
    x4.val < 13 ∧ 13 ≤ x5.val ∧ (x4.val + x5.val) % 13 ∈ [0, 1, 3, 9]

def pgRelB (u v : ℕ) : Bool :=
  decide (u < 13) && decide (13 ≤ v) && ([0, 1, 3, 9].contains ((u + v) % 13))

def pgAdjB (u v : ℕ) : Bool :=
  pgRelB u v || pgRelB v u

lemma pgAdj_iff (u v : Fin 26) : PG23.Adj u v ↔ pgAdjB u.val v.val = true := by
  simp only [PG23, SimpleGraph.fromRel_adj, pgAdjB, pgRelB, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨_, h⟩
    tauto
  · intro h
    refine ⟨?_, by tauto⟩
    intro heq
    subst heq
    rcases h with ⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, _⟩ <;> omega

lemma pgAdj_bipartite {u v : Fin 26} (h : PG23.Adj u v) :
    decide (u.val < 13) ≠ decide (v.val < 13) := by
  rw [pgAdj_iff] at h
  simp only [pgAdjB, pgRelB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, _⟩
  · have hu : decide (u.val < 13) = true := decide_eq_true h1
    have hv : decide (v.val < 13) = false := decide_eq_false (by omega)
    rw [hu, hv]; decide
  · have hu : decide (u.val < 13) = false := decide_eq_false (by omega)
    have hv : decide (v.val < 13) = true := decide_eq_true h1
    rw [hu, hv]; decide

def noC4B : Bool :=
  (List.range 26).all fun a =>
    (List.range 26).all fun b =>
      decide (a = b) || decide (((List.range 26).countP fun w => pgAdjB a w && pgAdjB b w) ≤ 1)

lemma noC4B_true : noC4B = true := by decide +kernel

lemma countP_fin26 (p : ℕ → Bool) :
    (Finset.univ.filter fun w : Fin 26 => p w.val = true).card = (List.range 26).countP p := by
  rw [List.countP_eq_length_filter]
  have h1 : (Finset.univ.filter fun w : Fin 26 => p w.val = true).card =
      ((List.finRange 26).filter fun w : Fin 26 => p w.val).length := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 26).filter _)]
    congr 1
    ext w
    simp [List.mem_finRange]
  rw [h1]
  have hmap : (List.range 26) = (List.finRange 26).map Fin.val := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp
  rw [hmap, List.filter_map, List.length_map]
  rfl

lemma countP_fin13 (p : ℕ → Bool) :
    (Finset.univ.filter fun w : Fin 13 => p w.val = true).card = (List.range 13).countP p := by
  rw [List.countP_eq_length_filter]
  have h1 : (Finset.univ.filter fun w : Fin 13 => p w.val = true).card =
      ((List.finRange 13).filter fun w : Fin 13 => p w.val).length := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 13).filter _)]
    congr 1
    ext w
    simp [List.mem_finRange]
  rw [h1]
  have hmap : (List.range 13) = (List.finRange 13).map Fin.val := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp
  rw [hmap, List.filter_map, List.length_map]
  rfl

lemma PG23_noFourCycle : NoFourCycle PG23 := by
  intro a b hab
  have h := noC4B_true
  simp only [noC4B, List.all_eq_true, List.mem_range] at h
  have h1 := h a.val a.isLt b.val b.isLt
  have hne : a.val ≠ b.val := fun he => hab (Fin.ext he)
  simp only [Bool.or_eq_true, decide_eq_true_eq, hne, false_or] at h1
  have heq : (Finset.univ.filter fun w : Fin 26 => PG23.Adj a w ∧ PG23.Adj b w) =
      (Finset.univ.filter fun w : Fin 26 => (pgAdjB a.val w.val && pgAdjB b.val w.val) = true) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pgAdj_iff, Bool.and_eq_true]
  rw [heq, countP_fin26 (fun w => pgAdjB a.val w && pgAdjB b.val w)]
  exact h1

def deg4B : Bool :=
  (List.range 26).all fun v => decide (((List.range 26).countP fun u => pgAdjB v u) = 4)

lemma deg4B_true : deg4B = true := by decide +kernel

lemma PG23_deg_eq_4 (v : Fin 26) :
    (Finset.univ.filter fun u : Fin 26 => PG23.Adj v u).card = 4 := by
  have h := deg4B_true
  simp only [deg4B, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have hv := h v.val v.isLt
  have heq : (Finset.univ.filter fun u : Fin 26 => PG23.Adj v u) =
      (Finset.univ.filter fun u : Fin 26 => pgAdjB v.val u.val = true) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pgAdj_iff]
  rw [heq, countP_fin26 (fun u => pgAdjB v.val u)]
  exact hv

def degL4B : Bool :=
  (List.range 13).all fun i => decide (((List.range 13).countP fun j => pgAdjB i (13 + j)) = 4)

lemma degL4B_true : degL4B = true := by decide +kernel

lemma PG23_degL_eq_4 (i : Fin 13) :
    (Finset.univ.filter fun j : Fin 13 => pgAdjB i.val (13 + j.val) = true).card = 4 := by
  have h := degL4B_true
  simp only [degL4B, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  rw [countP_fin13 (fun j => pgAdjB i.val (13 + j))]
  exact h i.val i.isLt

def degR4B : Bool :=
  (List.range 13).all fun j => decide (((List.range 13).countP fun i => pgAdjB i (13 + j)) = 4)

lemma degR4B_true : degR4B = true := by decide +kernel

lemma PG23_degR_eq_4 (j : Fin 13) :
    (Finset.univ.filter fun i : Fin 13 => pgAdjB i.val (13 + j.val) = true).card = 4 := by
  have h := degR4B_true
  simp only [degR4B, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  rw [countP_fin13 (fun i => pgAdjB i (13 + j.val))]
  exact h j.val j.isLt

def comm1B : Bool :=
  (List.range 13).all fun a =>
    (List.range 13).all fun b =>
      decide (a = b) || decide (((List.range 13).countP fun j => pgAdjB a (13 + j) && pgAdjB b (13 + j)) = 1)

lemma comm1B_true : comm1B = true := by decide +kernel

lemma PG23_common_right {a b : Fin 13} (hab : a ≠ b) :
    (Finset.univ.filter fun j : Fin 13 =>
      pgAdjB a.val (13 + j.val) = true ∧ pgAdjB b.val (13 + j.val) = true).card = 1 := by
  have h := comm1B_true
  simp only [comm1B, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at h
  have hne : a.val ≠ b.val := fun he => hab (Fin.ext he)
  have h1 := (h a.val a.isLt b.val b.isLt).resolve_left hne
  have heq : (Finset.univ.filter fun j : Fin 13 =>
      pgAdjB a.val (13 + j.val) = true ∧ pgAdjB b.val (13 + j.val) = true) =
      (Finset.univ.filter fun j : Fin 13 =>
        (pgAdjB a.val (13 + j.val) && pgAdjB b.val (13 + j.val)) = true) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true]
  rw [heq, countP_fin13 (fun j => pgAdjB a.val (13 + j) && pgAdjB b.val (13 + j))]
  exact h1

lemma PG23_edgeCard : PG23.edgeFinset.card = 52 := by
  let S : Finset (Fin 13 × Fin 13) :=
    Finset.univ.filter fun p => pgAdjB p.1.val (13 + p.2.val) = true
  let f : Fin 13 × Fin 13 → Sym2 (Fin 26) := fun p => s(Fin.castAdd 13 p.1, Fin.natAdd 13 p.2)
  have hinj : Set.InjOn f S := by
    intro p1 _ p2 _ h
    simp only [f, Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hp1 : p1.1 = p2.1 := Fin.ext (by simpa [Fin.castAdd] using congrArg Fin.val h1)
      have hp2 : p1.2 = p2.2 := Fin.ext (by
        have := congrArg Fin.val h2
        simp [Fin.natAdd] at this
        omega)
      exact Prod.ext hp1 hp2
    · exfalso
      have := congrArg Fin.val h1
      simp [Fin.castAdd, Fin.natAdd] at this
      omega
  have himg : S.image f = PG23.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset, S, Finset.mem_filter,
        Finset.mem_univ, true_and, f]
      constructor
      · rintro ⟨⟨i, j⟩, hij, heq⟩
        rw [← heq]
        change PG23.Adj (Fin.castAdd 13 i) (Fin.natAdd 13 j)
        rw [pgAdj_iff]
        simpa [Fin.castAdd, Fin.natAdd] using hij
      · intro huv
        have huv' : PG23.Adj u v := huv
        rw [pgAdj_iff] at huv'
        simp only [pgAdjB, pgRelB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at huv'
        rcases huv' with ⟨⟨hu, hv⟩, hmem⟩ | ⟨⟨hv, hu⟩, hmem⟩
        · refine ⟨(⟨u.val, hu⟩, ⟨v.val - 13, by omega⟩), ?_, ?_⟩
          · simp only [pgAdjB, pgRelB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
            left
            refine ⟨⟨hu, by omega⟩, ?_⟩
            rwa [show 13 + (v.val - 13) = v.val by omega]
          · exact congrArg₂ (fun a b => s(a, b)) (Fin.ext rfl) (Fin.ext (by simp [Fin.natAdd]; omega))
        · refine ⟨(⟨v.val, hv⟩, ⟨u.val - 13, by omega⟩), ?_, ?_⟩
          · simp only [pgAdjB, pgRelB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
            left
            refine ⟨⟨hv, by omega⟩, ?_⟩
            rwa [show 13 + (u.val - 13) = u.val by omega]
          · rw [Sym2.eq_swap]
            exact congrArg₂ (fun a b => s(a, b)) (Fin.ext (by simp [Fin.natAdd]; omega)) (Fin.ext rfl)
  rw [← himg, Finset.card_image_of_injOn hinj]
  have hScard : S.card = ∑ i : Fin 13,
      (Finset.univ.filter fun j : Fin 13 => pgAdjB i.val (13 + j.val) = true).card := by
    simp only [S, Finset.card_eq_sum_ones, Finset.sum_filter]
    have hprod : (Finset.univ : Finset (Fin 13 × Fin 13)) = Finset.univ ×ˢ Finset.univ := rfl
    rw [hprod, Finset.sum_product]
  rw [hScard]
  simp only [PG23_degL_eq_4]
  decide

lemma PG23_nonempty : PG23.edgeFinset.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  have := PG23_edgeCard
  rw [h, Finset.card_empty] at this
  omega

lemma cauchy_schwarz_nat {α : Type*} [DecidableEq α] (C : Finset α) (f : α → ℕ) :
    (∑ x ∈ C, f x) ^ 2 ≤ C.card * ∑ x ∈ C, f x ^ 2 := by
  have hz : (0 : ℤ) ≤ ∑ x ∈ C, ∑ y ∈ C, ((f x : ℤ) - (f y : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have h1 : ∀ x y : α, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
      (f x : ℤ) ^ 2 + (f y : ℤ) ^ 2 - 2 * ((f x : ℤ) * (f y : ℤ)) := fun x y => by ring
  have hmul : ∑ x ∈ C, ∑ y ∈ C, (f x : ℤ) * (f y : ℤ) = (∑ x ∈ C, (f x : ℤ)) ^ 2 := by
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
  have hfx : ∑ x ∈ C, ∑ _y ∈ C, (f x : ℤ) ^ 2 = (C.card : ℤ) * ∑ x ∈ C, (f x : ℤ) ^ 2 := by
    simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hfy : ∑ _x ∈ C, ∑ y ∈ C, (f y : ℤ) ^ 2 = (C.card : ℤ) * ∑ y ∈ C, (f y : ℤ) ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hexp : ∑ x ∈ C, ∑ y ∈ C, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
      2 * (C.card : ℤ) * (∑ x ∈ C, (f x : ℤ) ^ 2) - 2 * (∑ x ∈ C, (f x : ℤ)) ^ 2 := by
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hfx, hfy, ← Finset.sum_mul]
    ring
  have hle : (∑ x ∈ C, (f x : ℤ)) ^ 2 ≤ (C.card : ℤ) * ∑ x ∈ C, (f x : ℤ) ^ 2 := by
    linarith
  exact_mod_cast hle

lemma fiveCover (U : Finset (Sym2 (Fin 26))) (hU : U.card ≤ 5)
    (pts : ∀ p : Fin 13, ∃ l : Fin 13, (PG23.deleteEdges ↑U).Adj (Fin.castAdd 13 p) (Fin.natAdd 13 l))
    (lines : ∀ l : Fin 13, ∃ p : Fin 13, (PG23.deleteEdges ↑U).Adj (Fin.castAdd 13 p) (Fin.natAdd 13 l))
    (K : Finset (Fin 26)) (hK : (PG23.deleteEdges ↑U).IsVertexCover ↑K) :
    13 ≤ K.card := by
  by_contra hlt
  have hlt' : K.card ≤ 12 := by omega
  let A : Finset (Fin 13) := Finset.univ.filter fun i => Fin.castAdd 13 i ∉ K
  let B : Finset (Fin 13) := Finset.univ.filter fun j => Fin.natAdd 13 j ∉ K
  let C : Finset (Fin 13) := Finset.univ.filter fun j => Fin.natAdd 13 j ∈ K
  let KL : Finset (Fin 13) := Finset.univ.filter fun i => Fin.castAdd 13 i ∈ K
  have hA_KL : A.card + KL.card = 13 := by
    have hd : Disjoint A KL := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hu : A ∪ KL = Finset.univ := by
      ext i
      simp only [A, KL, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (em (Fin.castAdd 13 i ∈ K)).symm
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_fin]
  have hB_C : B.card + C.card = 13 := by
    have hd : Disjoint B C := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hu : B ∪ C = Finset.univ := by
      ext j
      simp only [B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (em (Fin.natAdd 13 j ∈ K)).symm
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_fin]
  have hKcard : KL.card + C.card = K.card := by
    let fL : Fin 13 → Fin 26 := Fin.castAdd 13
    let fR : Fin 13 → Fin 26 := Fin.natAdd 13
    have hdisj : Disjoint (KL.image fL) (C.image fR) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image, fL, fR] at hx1 hx2
      obtain ⟨i, _, rfl⟩ := hx1
      obtain ⟨j, _, hj⟩ := hx2
      have := congrArg Fin.val hj
      simp [Fin.castAdd, Fin.natAdd] at this
      omega
    have hunion : KL.image fL ∪ C.image fR = K := by
      ext x
      simp only [Finset.mem_union, Finset.mem_image, KL, C, Finset.mem_filter,
        Finset.mem_univ, true_and, fL, fR]
      constructor
      · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) <;> assumption
      · intro hx
        by_cases hx13 : x.val < 13
        · left
          refine ⟨⟨x.val, hx13⟩, ?_, Fin.ext rfl⟩
          have hx' : Fin.castAdd 13 (⟨x.val, hx13⟩ : Fin 13) = x := Fin.ext rfl
          rwa [hx']
        · right
          have hx' : Fin.natAdd 13 (⟨x.val - 13, by omega⟩ : Fin 13) = x :=
            Fin.ext (by simp [Fin.natAdd]; omega)
          refine ⟨⟨x.val - 13, by omega⟩, ?_, hx'⟩
          rwa [hx']
    rw [← hunion, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa [fL] using congrArg Fin.val h)),
      Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
        have := congrArg Fin.val h
        simp [fR] at this
        omega))]
  have hAB : 14 ≤ A.card + B.card := by omega
  have hApos : 1 ≤ A.card := by omega
  have hC_le : C.card ≤ A.card - 1 := by omega
  let d : Fin 13 → ℕ := fun j => (A.filter fun i => pgAdjB i.val (13 + j.val) = true).card
  let E_AB : Finset (Fin 13 × Fin 13) :=
    (A ×ˢ B).filter fun p => pgAdjB p.1.val (13 + p.2.val) = true
  have hE_sum : E_AB.card = ∑ j ∈ B, d j := by
    simp only [E_AB, d, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_product_right]
  have hE_le_U : E_AB.card ≤ U.card := by
    let g : Fin 13 × Fin 13 → Sym2 (Fin 26) := fun p => s(Fin.castAdd 13 p.1, Fin.natAdd 13 p.2)
    have hinj : Set.InjOn g E_AB := by
      intro p1 _ p2 _ h
      simp only [g, Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext
          (Fin.ext (by simpa [Fin.castAdd] using congrArg Fin.val h1))
          (Fin.ext (by have := congrArg Fin.val h2; simp [Fin.natAdd] at this; omega))
      · exfalso
        have := congrArg Fin.val h1
        simp [Fin.castAdd, Fin.natAdd] at this
        omega
    have hsub : E_AB.image g ⊆ U := by
      intro e he
      simp only [Finset.mem_image, E_AB, Finset.mem_filter, Finset.mem_product, g] at he
      obtain ⟨⟨i, j⟩, ⟨⟨hi, hj⟩, hadj⟩, rfl⟩ := he
      have hni : Fin.castAdd 13 i ∉ K := (Finset.mem_filter.mp hi).2
      have hnj : Fin.natAdd 13 j ∉ K := (Finset.mem_filter.mp hj).2
      have hG : PG23.Adj (Fin.castAdd 13 i) (Fin.natAdd 13 j) := by
        rw [pgAdj_iff]
        simpa [Fin.castAdd, Fin.natAdd] using hadj
      by_contra hnotU
      have hd : (PG23.deleteEdges ↑U).Adj (Fin.castAdd 13 i) (Fin.natAdd 13 j) := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨hG, by simpa using hnotU⟩
      rcases hK hd with h1 | h2
      · exact hni (Finset.mem_coe.mp h1)
      · exact hnj (Finset.mem_coe.mp h2)
    calc E_AB.card = (E_AB.image g).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ U.card := Finset.card_le_card hsub
  have he_le_5 : ∑ j ∈ B, d j ≤ 5 := by omega
  have hBpos : 0 < B.card := by omega
  have hKLpos : 0 < KL.card := by
    obtain ⟨l,hl⟩ := Finset.card_pos.mp hBpos
    obtain ⟨p,hp⟩ := lines l
    apply Finset.card_pos.mpr
    refine ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    rcases hK hp with h | h
    · exact h
    · exact False.elim ((Finset.mem_filter.mp hl).2 h)
  have hCpos : 0 < C.card := by
    obtain ⟨p,hp⟩ := Finset.card_pos.mp hApos
    obtain ⟨l,hl⟩ := pts p
    apply Finset.card_pos.mpr
    refine ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    rcases hK hl with h | h
    · exact False.elim ((Finset.mem_filter.mp hp).2 h)
    · exact h
  have hAlo : 2 ≤ A.card := by omega
  have hAhi : A.card ≤ 12 := by omega
  by_cases hAtwelve : A.card = 12
  · have hd3 : ∀ j ∈ B, 3 ≤ d j := by
      intro j _
      let N := Finset.univ.filter fun i : Fin 13 => pgAdjB i.val (13 + j.val) = true
      have hN : N.card = 4 := PG23_degR_eq_4 j
      have sub : N ⊆ (A.filter fun i => pgAdjB i.val (13+j.val) = true) ∪ KL := by
        intro i hi
        by_cases hk : Fin.castAdd 13 i ∈ K
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩,(Finset.mem_filter.mp hi).2⟩)
      have hc : N.card ≤ d j + KL.card :=
        (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
      omega
    have hsum3 := Finset.sum_le_sum hd3
    simp only [Finset.sum_const, smul_eq_mul] at hsum3
    omega
  · have hA11 : A.card ≤ 11 := by omega
    have hsum_all : ∑ j : Fin 13, d j = 4 * A.card := by
      have h1 : ∀ j : Fin 13, d j = ∑ i ∈ A, if pgAdjB i.val (13 + j.val) = true then 1 else 0 := by
        intro j
        simp only [d, Finset.card_eq_sum_ones, Finset.sum_filter]
      simp_rw [h1]
      rw [Finset.sum_comm]
      have h2 : ∀ i ∈ A, ∑ j : Fin 13, (if pgAdjB i.val (13 + j.val) = true then 1 else 0) = 4 := by
        intro i _
        rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
        exact PG23_degL_eq_4 i
      rw [Finset.sum_congr rfl h2]
      simp [mul_comm]
    have hsum_sq_all : ∑ j : Fin 13, d j ^ 2 = A.card * (A.card + 3) := by
      have hsq : ∀ j : Fin 13, d j ^ 2 =
          ∑ p ∈ A ×ˢ A, if pgAdjB p.1.val (13 + j.val) = true ∧ pgAdjB p.2.val (13 + j.val) = true
            then 1 else 0 := by
        intro j
        rw [sq, ← Finset.card_product]
        have heq : (A.filter fun i => pgAdjB i.val (13 + j.val) = true) ×ˢ
            (A.filter fun i => pgAdjB i.val (13 + j.val) = true) =
            (A ×ˢ A).filter fun p => pgAdjB p.1.val (13 + j.val) = true ∧
              pgAdjB p.2.val (13 + j.val) = true := by
          ext p
          simp [and_assoc, and_left_comm, and_comm]
        rw [heq, Finset.card_eq_sum_ones, Finset.sum_filter]
      simp_rw [hsq]
      rw [Finset.sum_comm]
      have hpair : ∀ p ∈ A ×ˢ A,
          ∑ j : Fin 13, (if pgAdjB p.1.val (13 + j.val) = true ∧ pgAdjB p.2.val (13 + j.val) = true
            then 1 else 0) = if p.1 = p.2 then 4 else 1 := by
        intro p _
        rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
        by_cases hpe : p.1 = p.2
        · simp only [hpe, and_self, ite_true]
          exact PG23_degL_eq_4 p.2
        · simp only [hpe, ite_false]
          exact PG23_common_right hpe
      rw [Finset.sum_congr rfl hpair, Finset.sum_product]
      have hinner : ∀ a ∈ A, ∑ b ∈ A, (if a = b then 4 else 1) = A.card + 3 := by
        intro a ha
        have hsplit : ∑ b ∈ A, (if a = b then 4 else 1) =
            (if a = a then 4 else 1) + ∑ b ∈ A.erase a, (if a = b then 4 else 1) :=
          (Finset.add_sum_erase A _ ha).symm
        rw [hsplit]
        simp only [ite_true]
        have h1s : ∑ b ∈ A.erase a, (if a = b then 4 else 1) = (A.erase a).card := by
          rw [Finset.card_eq_sum_ones]
          apply Finset.sum_congr rfl
          intro b hb
          have hne : a ≠ b := (Finset.mem_erase.mp hb).1.symm
          simp [hne]
        rw [h1s, Finset.card_erase_of_mem ha]
        omega
      rw [Finset.sum_congr rfl hinner]
      simp
    have hBC_sum : ∑ j ∈ B, d j + ∑ j ∈ C, d j = ∑ j : Fin 13, d j := by
      have hdisj : Disjoint B C := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hun : B ∪ C = Finset.univ := by
        ext j
        simp only [B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact (em (Fin.natAdd 13 j ∈ K)).symm
      rw [← Finset.sum_union hdisj, hun]
    let k := ∑ j ∈ B, d j
    have hk : k ≤ 5 := he_le_5
    have hC_sum : 4 * A.card - k ≤ ∑ j ∈ C, d j := by dsimp only [k]; omega
    have hBCsq : (∑ j ∈ B, d j ^ 2) + ∑ j ∈ C, d j ^ 2 = ∑ j : Fin 13, d j ^ 2 := by
      have hdisj : Disjoint B C := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hun : B ∪ C = Finset.univ := by
        ext j
        simp only [B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact (em (Fin.natAdd 13 j ∈ K)).symm
      rw [← Finset.sum_union hdisj, hun]
    have hk2 : k ≤ ∑ j ∈ B, d j ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      have h : d j = 0 ∨ 1 ≤ d j := by omega
      rcases h with hz | hpos
      · simp [hz]
      · simpa only [sq, Nat.mul_one] using (Nat.mul_le_mul_left (d j) hpos)
    have hC_sq_le : (∑ j ∈ C, d j ^ 2) ≤ A.card * (A.card + 3) - k := by omega
    have hCS := cauchy_schwarz_nat C d
    have hbound : (4*A.card-k)^2 ≤ (A.card-1) * (A.card*(A.card+3)-k) := by
      calc (4*A.card-k)^2 ≤ (∑ j ∈ C, d j)^2 := Nat.pow_le_pow_left hC_sum 2
        _ ≤ C.card * ∑ j ∈ C, d j^2 := hCS
        _ ≤ _ := Nat.mul_le_mul hC_le hC_sq_le
    set p := A.card
    interval_cases p <;> interval_cases k <;> omega
theorem fivePhysical (C : Circuit) (hL : IsLeastAO PG23 C) (hU : (Ustar PG23 C).card ≤ 5)
    (pts : ∀ p : Fin 13, ∃ l : Fin 13, (PG23.deleteEdges ↑(Ustar PG23 C)).Adj (Fin.castAdd 13 p) (Fin.natAdd 13 l))
    (lines : ∀ l : Fin 13, ∃ p : Fin 13, (PG23.deleteEdges ↑(Ustar PG23 C)).Adj (Fin.castAdd 13 p) (Fin.natAdd 13 l))
    (hprice : (Ustar PG23 C).card ≤ 2*(centreless PG23 C).card + (junk PG23 C).card +
        (orN PG23 C \ lam PG23 C).card) :
    13 + (Ustar PG23 C).card ≤ (tops PG23 C \ centreless PG23 C).card +
        (2*(centreless PG23 C).card + (junk PG23 C).card + (orN PG23 C \ lam PG23 C).card) := by
  obtain ⟨K,hcov,hsize⟩ := D18961.centered_cover PG23 C PG23_noFourCycle hL
  exact Nat.add_le_add ((fiveCover _ hU pts lines K hcov).trans hsize) hprice
end Glue17503
end PEqualNP.Outside.L_meta_18963
