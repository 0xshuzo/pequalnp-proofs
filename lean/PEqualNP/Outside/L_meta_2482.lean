import PEqualNP.Defs

/- The wire and OR-closure identities are adapted from Maxime Moisant's
   project proof L-meta-2230, revision 30788958700650cd6c7f7538fe7f8e855555c79a. -/

namespace PEqualNP.Outside.L_meta_2482_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl stepWire x := rfl

lemma foldl_stepWire_length (gs : List Gate) (w : List Bool) :
    (gs.foldl stepWire w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [stepWire]
    omega

lemma foldl_stepWire_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl stepWire w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hlt : i < (stepWire w g).length := by simp [stepWire]; omega
    rw [ih (stepWire w g) hlt]
    simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_ge_length (w : List Bool) (i : ℕ) (hi : w.length ≤ i) :
    w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

lemma split_gates (gs : List Gate) (j : ℕ) (hj : j < gs.length) :
    ∃ (pre post : List Gate) (gj : Gate),
      gs = pre ++ gj :: post ∧ pre.length = j ∧ gs[j]'hj = gj := by
  refine ⟨gs.take j, gs.drop (j + 1), gs[j]'hj, ?_, by simp; omega, rfl⟩
  rw [List.cons_getElem_drop_succ, List.take_append_drop]


def W (n : ℕ) (C : Circuit) (x : Fin n → Bool) (u : ℕ) : Bool :=
  (C.wires (List.ofFn x)).getD u false

lemma gateAt_eq (C : Circuit) (k : ℕ) (hk : k < C.gates.length) : gateAt C k = C.gates[k] := by
  simp [gateAt, List.getD_eq_getElem?_getD, hk]

lemma W_gate (n : ℕ) (C : Circuit) (x : Fin n → Bool) (k : ℕ) (hk : k < C.gates.length) :
    W n C x (n + k) = (gateAt C k).op.eval ((gateAt C k).inputs.map fun i =>
      if i < n + k then W n C x i else false) := by
  obtain ⟨pre, post, gj, hgs, hpre_len, hgj⟩ := split_gates C.gates k hk
  have hga : gateAt C k = gj := by rw [gateAt_eq C k hk]; exact hgj
  rw [hga]
  let w0 := pre.foldl stepWire (List.ofFn x)
  have hw0_len : w0.length = n + k := by
    simp [w0, foldl_stepWire_length, hpre_len]
  have hCj : W n C x (n + k) = gj.op.eval (gj.inputs.map fun i => w0.getD i false) := by
    simp only [W]
    rw [wires_eq_foldl, hgs, List.foldl_append, List.foldl_cons]
    rw [foldl_stepWire_getD_lt post (stepWire w0 gj) (n + k) (by simp [stepWire]; omega)]
    simp [stepWire, List.getD_eq_getElem?_getD, hw0_len]
  rw [hCj]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  by_cases hi : i < n + k
  · simp only [hi, ↓reduceIte]
    simp only [W]
    rw [wires_eq_foldl, hgs, List.foldl_append]
    exact (foldl_stepWire_getD_lt (gj :: post) w0 i (by omega)).symm
  · simp only [hi, ↓reduceIte]
    exact getD_ge_length w0 i (by omega)

open PEqualNP.CleanedNonEdge in
lemma orFold_length (n : ℕ) (gs : List Gate) (cs : List (List ℕ)) :
    (gs.foldl (orStep n) cs).length = cs.length + gs.length := by
  induction gs generalizing cs with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [orStep]
    omega

open PEqualNP.CleanedNonEdge in
lemma orStep_mem_last (n : ℕ) (cs : List (List ℕ)) (g : Gate) (x : ℕ) :
    x ∈ (orStep n cs g).getD cs.length [] ↔ x = cs.length ∨ (g.op = GateOp.or ∧
      ∃ w ∈ g.inputs, n ≤ w ∧ w < n + cs.length ∧ x ∈ cs.getD (w - n) []) := by
  by_cases h : g.op = GateOp.or
  · simp only [orStep, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, h,
      ↓reduceIte, true_and, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
      List.mem_cons, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro (h1 | ⟨w, ⟨hw, hn, hlt⟩, hx⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨w, hw, hn, hlt, hx⟩
    · rintro (h1 | ⟨w, hw, hn, hlt, hx⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨w, ⟨hw, hn, hlt⟩, hx⟩
  · simp [orStep, List.getD_eq_getElem?_getD, h]

open PEqualNP.CleanedNonEdge in
lemma orStep_getD_lt (n : ℕ) (cs : List (List ℕ)) (g : Gate) (m : ℕ) (hm : m < cs.length) :
    (orStep n cs g).getD m [] = cs.getD m [] := by
  simp [orStep, List.getD_eq_getElem?_getD, List.getElem?_append_left hm]

open PEqualNP.CleanedNonEdge in
lemma orFold_getD_lt (n : ℕ) (gs : List Gate) (cs : List (List ℕ)) (k : ℕ)
    (hk : k < cs.length) :
    (gs.foldl (orStep n) cs).getD k [] = cs.getD k [] := by
  induction gs generalizing cs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih (orStep n cs g) (by simp [orStep]; omega)]
    exact orStep_getD_lt n cs g k hk

open PEqualNP.CleanedNonEdge in
lemma orSets_mem_iff (n : ℕ) (C : Circuit) (k x : ℕ) (hk : k < C.gates.length) :
    x ∈ (orSets n C).getD k [] ↔ x = k ∨ ((gateAt C k).op = GateOp.or ∧
      ∃ w ∈ (gateAt C k).inputs, n ≤ w ∧ w < n + k ∧ x ∈ (orSets n C).getD (w - n) []) := by
  obtain ⟨pre, post, gk, hgs, hpre_len, hgk⟩ := split_gates C.gates k hk
  have hga : gateAt C k = gk := by rw [gateAt_eq C k hk]; exact hgk
  rw [hga]
  have hc : orSets n C = post.foldl (orStep n) (orStep n (pre.foldl (orStep n) []) gk) := by
    simp only [orSets]
    rw [hgs, List.foldl_append, List.foldl_cons]
  have hl0 : (pre.foldl (orStep n) []).length = k := by
    rw [orFold_length]; simp [hpre_len]
  have hl1 : (orStep n (pre.foldl (orStep n) []) gk).length = k + 1 := by
    simp [orStep, hl0]
  have h1 : (orSets n C).getD k [] = (orStep n (pre.foldl (orStep n) []) gk).getD k [] := by
    rw [hc, orFold_getD_lt n post _ k (by omega)]
  have h2 : ∀ m, m < k → (orSets n C).getD m [] = (pre.foldl (orStep n) []).getD m [] := by
    intro m hm
    rw [hc, orFold_getD_lt n post _ m (by omega)]
    exact orStep_getD_lt n _ gk m (by omega)
  have h3 := orStep_mem_last n (pre.foldl (orStep n) []) gk x
  rw [hl0] at h3
  rw [h1, h3]
  constructor
  · rintro (h | ⟨hop, w, hw, hn, hlt, hx⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hop, w, hw, hn, hlt, by rw [h2 (w - n) (by omega)]; exact hx⟩
  · rintro (h | ⟨hop, w, hw, hn, hlt, hx⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hop, w, hw, hn, hlt, by rw [← h2 (w - n) (by omega)]; exact hx⟩

open PEqualNP.CleanedNonEdge PEqualNP.ReadK PEqualNP.TopForm

open PEqualNP.CleanedNonEdge PEqualNP.TopForm

private def OrArc (n : ℕ) (C : Circuit) (a b : ℕ) : Prop :=
  ∃ j < C.gates.length, b = n + j ∧ (gateAt C j).op = GateOp.or ∧
    a ∈ (gateAt C j).inputs ∧ a < n + j

private lemma reachTrace (n : ℕ) (C : Circuit) (g : ℕ) :
    ∀ w, OrReaches n C w g → Relation.ReflTransGen (OrArc n C) (n + g) w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    rintro ⟨hn, hmem⟩
    let k := w - n
    change g ∈ (orSets n C).getD k [] at hmem
    have he : w = n + k := by dsimp [k]; omega
    have hk : k < C.gates.length := by
      by_contra! hout
      have hlen : (orSets n C).length = C.gates.length := by
        simpa [orSets] using orFold_length n C.gates []
      rw [List.getD_eq_default _ _ (by omega)] at hmem
      simp at hmem
    rcases (orSets_mem_iff n C k g hk).mp hmem with e | ⟨hop, v, hv, hvn, hvlt, hr⟩
    · rw [he, e]
    · exact (ih v (by omega) ⟨hvn, hr⟩).tail ⟨k, hk, he, hop, hv, hvlt⟩

private lemma inputTrace (n : ℕ) (C : Circuit) (w : ℕ) (i : Fin n)
    (hi : i ∈ orIn n C w) : Relation.ReflTransGen (OrArc n C) i.val w := by
  have hh : i.val = w ∨ ∃ j < C.gates.length,
      OrReaches n C w j ∧ (gateAt C j).op = GateOp.or ∧ i.val ∈ (gateAt C j).inputs := by
    simpa [orIn] using hi
  rcases hh with rfl | ⟨j, hj, hreach, hor, hm⟩
  · exact .refl
  · exact (Relation.ReflTransGen.single ⟨j, hj, rfl, hor, hm, by have := i.isLt; omega⟩).trans
      (reachTrace n C j w hreach)

private def profile {n M : ℕ} (C : Circuit) (line : Fin M → ℕ) (w : ℕ) : Finset (Fin M) :=
  Finset.univ.filter (fun l => wireVal n C w (fun k => decide (k.val = line l)) = true)

private lemma coe_profile {n M : ℕ} (C : Circuit) (line : Fin M → ℕ) (w : ℕ) :
    (profile (n := n) C line w : Set (Fin M)) =
      {l | wireVal n C w (fun k => decide (k.val = line l)) = true} := by
  ext l
  simp [profile]

private lemma arcProfile {n M : ℕ} (C : Circuit) (line : Fin M → ℕ) {a b : ℕ}
    (h : OrArc n C a b) : profile (n := n) C line a ⊆ profile (n := n) C line b := by
  obtain ⟨j, hj, rfl, hop, hm, hlt⟩ := h
  intro l hl
  let x (k : Fin n) := decide (k.val = line l)
  have hval : W n C x a = true := (Finset.mem_filter.mp hl).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  change W n C x (n + j) = true
  rw [W_gate n C x j hj, hop, GateOp.eval, List.any_eq_true]
  refine ⟨true, List.mem_map.mpr ⟨a, hm, ?_⟩, rfl⟩
  simpa only [ite_eq_left hlt] using hval

private lemma traceProfile {n M : ℕ} (C : Circuit) (line : Fin M → ℕ) {a b : ℕ}
    (h : Relation.ReflTransGen (OrArc n C) a b) :
    profile (n := n) C line a ⊆ profile (n := n) C line b := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | tail _ arc ih => exact ih.trans (arcProfile C line arc)

private lemma firstGrowth {n M : ℕ} (C : Circuit) (line : Fin M → ℕ) {a b : ℕ}
    (path : Relation.ReflTransGen (OrArc n C) a b) (l : Fin M)
    (hstart : profile (n := n) C line a = {l}) (hend : 2 ≤ (profile (n := n) C line b).card) :
    ∃ v w : ℕ, OrArc n C v w ∧ profile (n := n) C line v = {l} ∧
      2 ≤ (profile (n := n) C line w).card ∧
      profile (n := n) C line w ⊆ profile (n := n) C line b := by
  induction path with
  | refl => simp [hstart] at hend
  | @tail v w path arc ih =>
    have hArc := arcProfile C line arc
    by_cases hv : 2 ≤ (profile (n := n) C line v).card
    · obtain ⟨v', w', hArc', hprior, hcard, hsub⟩ := ih hv
      exact ⟨v', w', hArc', hprior, hcard, hsub.trans hArc⟩
    · have hsubset := traceProfile C line path
      rw [hstart] at hsubset
      have hcard : (profile (n := n) C line v).card ≤ ({l} : Finset (Fin M)).card := by
        simp only [Finset.card_singleton]
        omega
      exact ⟨v, w, arc, (Finset.eq_of_subset_of_card_le hsubset hcard).symm, hend,
        Finset.Subset.rfl⟩

private lemma inputPosition {n : ℕ} (C : Circuit) (hAO : IsAO2 n C) (j : ℕ)
    (hj : j < C.gates.length) (a : ℕ) (ha : a ∈ (gateAt C j).inputs) :
    ∃ i : Fin 2, opnd C j i = a := by
  have hlen : (gateAt C j).inputs.length = 2 := by
    rw [gateAt_eq C j hj]
    exact hAO.2.2 C.gates[j] (List.getElem_mem hj)
  obtain ⟨x, y, hxy⟩ := List.length_eq_two.mp hlen
  rw [hxy] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact ⟨0, by simp [opnd, hxy]⟩
  · exact ⟨1, by simp [opnd, hxy]⟩

end PEqualNP.Outside.L_meta_2482_aux

open PEqualNP.Outside.L_meta_2482_aux PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm in
theorem PEqualNP.Outside.L_meta_2482 :
  ∀ (n N M : ℕ) (pw : Fin N → ℕ) (lw : Fin M → ℕ) (I : Fin N → Fin M → Prop) (C : PEqualNP.CircuitLowerBounds.Circuit) (A : Finset (Fin N × Fin M)), PEqualNP.TopForm.IsAO2 n C → (Function.Injective pw ∧ Function.Injective lw ∧ (∀ p_1 l_1, pw p_1 ≠ lw l_1) ∧ (∀ p_2, pw p_2 < n) ∧ (∀ l_2, lw l_2 < n)) → (∀ p_3 p_4 l_3 l_4, p_3 ≠ p_4 → l_3 ≠ l_4 → ¬ (I p_3 l_3 ∧ I p_4 l_3 ∧ I p_3 l_4 ∧ I p_4 l_4)) → (∀ pl ∈ A, I pl.1 pl.2 ∧ (∃ a_1 F_1, ((∃ i_1 : Fin n, i_1.val = a_1 ∧ i_1 ∈ PEqualNP.TopForm.orIn n C (F_1)) ∨ (∃ j_1 : ℕ, a_1 = n + j_1 ∧ PEqualNP.CleanedNonEdge.OrReaches n C (F_1) j_1)) ∧ {a_3 | PEqualNP.CleanedNonEdge.wireVal n C (a_1) (fun k_2 : Fin n => decide (k_2.val = lw a_3)) = true} = {pl.2} ∧ {a_2 | PEqualNP.CleanedNonEdge.wireVal n C (F_1) (fun k_1 : Fin n => decide (k_1.val = lw a_2)) = true} ⊆ {m_1 | I pl.1 m_1} ∧ 2 ≤ ({a_4 | PEqualNP.CleanedNonEdge.wireVal n C (F_1) (fun k_3 : Fin n => decide (k_3.val = lw a_4)) = true}).ncard)) → A.card ≤ 2 * {j_2 : ℕ | j_2 < C.gates.length ∧ (PEqualNP.MetaComplexity.NestedCover.gateAt C j_2).op = PEqualNP.CircuitLowerBounds.GateOp.or}.ncard := by
  classical
  intro n N M pw lw I C A hAO hWire hC4 hA
  let G := (Finset.range C.gates.length).filter (fun j => (gateAt C j).op = GateOp.or)
  let lines := profile (n := n) C lw
  let classified (pl : Fin N × Fin M) (tag : ℕ × Fin 2) : Prop :=
    tag.1 ∈ G ∧ lines (opnd C tag.1 tag.2) = {pl.2} ∧ 2 ≤ (lines (n + tag.1)).card ∧
      ∀ l ∈ lines (n + tag.1), I pl.1 l
  have tagExists (pl : Fin N × Fin M) (hp : pl ∈ A) : ∃ tag, classified pl tag := by
    obtain ⟨_, a, F, hpPath, ha, hF, hn⟩ := hA pl hp
    have trace : Relation.ReflTransGen (OrArc n C) a F := by
      rcases hpPath with ⟨i, rfl, hi⟩ | ⟨j, rfl, hj⟩
      · exact inputTrace n C F i hi
      · exact reachTrace n C j F hj
    have start : lines a = {pl.2} := by
      apply Finset.coe_injective
      simpa only [lines, coe_profile, Finset.coe_singleton] using ha
    have finish : 2 ≤ (lines F).card := by
      rw [← coe_profile C lw F, Set.ncard_coe_finset] at hn
      exact hn
    obtain ⟨v, w, arc, hs, hcard, hsub⟩ := firstGrowth C lw trace pl.2 start finish
    obtain ⟨j, hj, rfl, hop, hv, _⟩ := arc
    obtain ⟨i, hi⟩ := inputPosition C hAO j hj v hv
    refine ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hop⟩, ?_, hcard, ?_⟩
    · rw [hi]
      exact hs
    · intro l hl
      apply hF
      have h := hsub hl
      exact (Finset.mem_filter.mp h).2
  let tag (p : {pl // pl ∈ A}) := Classical.choose (tagExists p.val p.property)
  have tagSpec (p : {pl // pl ∈ A}) : classified p.val (tag p) :=
    Classical.choose_spec (tagExists p.val p.property)
  let tags : Finset (ℕ × Fin 2) := G.product Finset.univ
  have tagsIn : Set.MapsTo tag (A.attach : Set {pl // pl ∈ A}) (tags : Set (ℕ × Fin 2)) := by
    intro p _
    exact Finset.mem_product.mpr ⟨(tagSpec p).1, Finset.mem_univ _⟩
  have tagsOne : (A.attach : Set {pl // pl ∈ A}).InjOn tag := by
    intro a _ b _ he
    have ha := tagSpec a
    have hb := tagSpec b
    rw [← he] at hb
    obtain ⟨_, hla, hlarge, hpa⟩ := ha
    obtain ⟨_, hlb, _, hpb⟩ := hb
    have hl : a.val.2 = b.val.2 := by simpa using hla.symm.trans hlb
    have hp : a.val.1 = b.val.1 := by
      by_contra hne
      obtain ⟨l, hl, l', hl', hll⟩ := Finset.one_lt_card.mp
        (show 1 < (lines (n + (tag a).1)).card by omega)
      exact hC4 a.val.1 b.val.1 l l' hne hll ⟨hpa l hl, hpb l hl, hpa l' hl', hpb l' hl'⟩
    exact Subtype.ext (Prod.ext hp hl)
  have hcard := Finset.card_le_card_of_injOn tag tagsIn tagsOne
  have hG : (G : Set ℕ) = {j | j < C.gates.length ∧ (gateAt C j).op = GateOp.or} := by
    ext j
    simp [G]
  rw [← hG, Set.ncard_coe_finset]
  simpa [tags, Finset.card_product, Nat.mul_comm] using hcard
