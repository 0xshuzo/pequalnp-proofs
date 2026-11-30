import PEqualNP.Defs


namespace PEqualNP.Outside.L_meta_17683.Cube

open PEqualNP.CircuitLowerBounds

def wf (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem eval_eq (gs : List Gate) (o : ℕ) (x : List Bool) :
    Circuit.eval ⟨gs, o⟩ x = (wf gs x).getD o false := rfl

theorem wf_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    wf (gs ++ [g]) w = wf gs w ++ [g.op.eval (g.inputs.map fun i => (wf gs w).getD i false)] := by
  simp [wf, List.foldl_append]

theorem wf_len (gs : List Gate) : ∀ w : List Bool, (wf gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [wf]
  | cons g gs ih =>
    intro w
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this]; simp; omega

theorem wf_keep (gs : List Gate) : ∀ (w : List Bool) (i : ℕ), i < w.length →
    (wf gs w).getD i false = w.getD i false := by
  induction gs with
  | nil => intro w i _; rfl
  | cons g gs ih =>
    intro w i hi
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) i (by simp; omega)
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem wf_prefix (pre post : List Gate) (w : List Bool) (i : ℕ)
    (hi : i < w.length + pre.length) :
    (wf (pre ++ post) w).getD i false = (wf pre w).getD i false := by
  have : wf (pre ++ post) w = wf post (wf pre w) := by simp [wf, List.foldl_append]
  rw [this]
  exact wf_keep post _ i (by rw [wf_len]; exact hi)

theorem getD_snoc_lt (L : List Bool) (a : Bool) (w : ℕ) (h : w < L.length) :
    (L ++ [a]).getD w false = L.getD w false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_eq (L : List Bool) (a : Bool) : (L ++ [a]).getD L.length false = a := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_snoc_gt (L : List Bool) (a : Bool) (w : ℕ) (h : L.length < w) :
    (L ++ [a]).getD w false = false := by
  rw [List.getD_eq_default]; simp; omega

theorem eval_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (ins : List ℕ)
    (U V : List Bool) (h : ∀ i, U.getD i false = true → V.getD i false = true) :
    op.eval (ins.map fun i => U.getD i false) = true →
    op.eval (ins.map fun i => V.getD i false) = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp, id]
    exact fun hall i hi => h i (hall i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp, id]
    exact fun ⟨i, hi, hv⟩ => ⟨i, hi, h i hv⟩

theorem ofFn_mono (n : ℕ) (x y : Fin n → Bool) (hxy : ∀ v : Fin n, x v = true → y v = true)
    (w : ℕ) : (List.ofFn x).getD w false = true → (List.ofFn y).getD w false = true := by
  by_cases hw : w < n
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hw, dite_true, Option.getD_some]
    exact hxy ⟨w, hw⟩
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    simp


theorem mono2 (gs : List Gate)
    (hleg : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) :
    ∀ U V : List Bool, U.length = V.length →
      (∀ i, U.getD i false = true → V.getD i false = true) →
      ∀ i, (wf gs U).getD i false = true → (wf gs V).getD i false = true := by
  induction gs with
  | nil => intro U V _ h i; exact h i
  | cons g gs ih =>
    intro U V hlen h i
    have hg := (hleg g (by simp)).1
    have := ih (fun g' hg' => hleg g' (by simp [hg']))
      (U ++ [g.op.eval (g.inputs.map fun i => U.getD i false)])
      (V ++ [g.op.eval (g.inputs.map fun i => V.getD i false)]) (by simp [hlen]) (by
        intro t
        rcases Nat.lt_trichotomy t U.length with ht | ht | ht
        · rw [getD_snoc_lt _ _ _ ht, getD_snoc_lt _ _ _ (by omega)]; exact h t
        · subst ht
          rw [getD_snoc_eq]
          have e2 := getD_snoc_eq V (g.op.eval (g.inputs.map fun i => V.getD i false))
          rw [← hlen] at e2
          rw [e2]
          exact eval_mono g.op hg g.inputs U V h
        · rw [getD_snoc_gt _ _ _ ht]; intro hf; exact absurd hf (by simp)) i
    simpa [wf] using this

theorem cmono (C : Circuit) (hC : PEqualNP.MetaComplexity.Monotone2 C) (n : ℕ)
    (x y : Fin n → Bool) (hxy : x ≤ y) :
    C.eval (List.ofFn x) = true → C.eval (List.ofFn y) = true := by
  intro h
  have h' : (wf C.gates (List.ofFn x)).getD C.output false = true := h
  exact mono2 C.gates (fun g hg => ⟨by
      rcases (hC g hg).1 with h | h
      · exact Or.inl h
      · exact Or.inr h, (hC g hg).2⟩) (List.ofFn x) (List.ofFn y) (by simp)
    (fun i => ofFn_mono n x y (fun v hv => by
      have := hxy v
      rw [Bool.le_iff_imp] at this
      exact this hv) i) C.output h'

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.HeptadCover PEqualNP.GenericRejection

abbrev I := Fin 13
abbrev lines := singerLines3

theorem incidenceUp (C : Circuit) (mc : Monotone2 C)
    {A B A' B' : Finset I} (aa : A ⊆ A') (bb : B ⊆ B') :
    C.eval (incidenceInput A B) = true → C.eval (incidenceInput A' B') = true := by
  unfold incidenceInput
  rw [← List.ofFn_fin_append,← List.ofFn_fin_append]
  apply cmono C mc
  intro j
  induction j using Fin.addCases with
  | left i => simpa only [Fin.append, Fin.addCases_left, Fin.addCases_right] using (show decide (i ∈ A) ≤ decide (i ∈ A') by
                          by_cases h : i ∈ A
                          · simp [h,aa h]
                          · simp [h])
  | right i => simpa only [Fin.append, Fin.addCases_left, Fin.addCases_right] using (show decide (i ∈ B) ≤ decide (i ∈ B') by
                          by_cases h : i ∈ B
                          · simp [h,bb h]
                          · simp [h])


def spoke (p : I) (i : Fin 4) : I := p + (![0, 4, 10, 12] : Fin 4 → I) i
def ray (p : I) (i : Fin 4) (t : Fin 3) : I :=
  p + (![![1, 3, 9], ![4, 5, 7], ![6, 10, 11], ![2, 8, 12]] : Fin 4 → Fin 3 → I) i t
def hits (p : I) (a b c d : Fin 3) : Finset I :=
  {ray p 0 a, ray p 1 b, ray p 2 c, ray p 3 d}
def badLine (p : I) (a b c d : Fin 3) : I :=
  p + ([1, 5, 3, 1, 1, 1, 1, 8, 11, 5, 5, 5, 1, 5, 9, 2, 5, 11, 6, 5, 11, 1, 7, 11, 11, 11, 11, 3, 3, 3, 1, 7, 3, 2, 8, 3, 2, 5, 3, 2, 7, 9, 2, 2, 2, 6, 7, 3, 7, 7, 7, 2, 7, 11, 6, 8, 3, 1, 8, 9, 8, 8, 8, 6, 5, 9, 9, 9, 9, 2, 8, 9, 6, 6, 6, 6, 7, 9, 6, 8, 11] : List I).getD (27*a.val+9*b.val+3*c.val+d.val) 0

theorem spokes : ∀ (p : I) (i : Fin 4),
    lines (spoke p i) = {p, ray p i 0, ray p i 1, ray p i 2} := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem clash0 : ∀ a b c d : Fin 3, 3 ≤ (hits 0 a b c d ∩ lines (badLine 0 a b c d)).card := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem clash1 : ∀ a b c d : Fin 3, 3 ≤ (hits 1 a b c d ∩ lines (badLine 1 a b c d)).card := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem clash2 : ∀ a b c d : Fin 3, 3 ≤ (hits 2 a b c d ∩ lines (badLine 2 a b c d)).card := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem clash3 : ∀ a b c d : Fin 3, 3 ≤ (hits 3 a b c d ∩ lines (badLine 3 a b c d)).card := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem clash4 : ∀ a b c d : Fin 3, 3 ≤ (hits 4 a b c d ∩ lines (badLine 4 a b c d)).card := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem clash5 : ∀ a b c d : Fin 3, 3 ≤ (hits 5 a b c d ∩ lines (badLine 5 a b c d)).card := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem clash6 : ∀ a b c d : Fin 3, 3 ≤ (hits 6 a b c d ∩ lines (badLine 6 a b c d)).card := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem clash7 : ∀ a b c d : Fin 3, 3 ≤ (hits 7 a b c d ∩ lines (badLine 7 a b c d)).card := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem clash8 : ∀ a b c d : Fin 3, 3 ≤ (hits 8 a b c d ∩ lines (badLine 8 a b c d)).card := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem clash9 : ∀ a b c d : Fin 3, 3 ≤ (hits 9 a b c d ∩ lines (badLine 9 a b c d)).card := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem clash10 : ∀ a b c d : Fin 3, 3 ≤ (hits 10 a b c d ∩ lines (badLine 10 a b c d)).card := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem clash11 : ∀ a b c d : Fin 3, 3 ≤ (hits 11 a b c d ∩ lines (badLine 11 a b c d)).card := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem clash12 : ∀ a b c d : Fin 3, 3 ≤ (hits 12 a b c d ∩ lines (badLine 12 a b c d)).card := by decide

theorem clash (p : I) (a b c d : Fin 3) :
    3 ≤ (hits p a b c d ∩ lines (badLine p a b c d)).card := by
  fin_cases p
  · exact clash0 a b c d
  · exact clash1 a b c d
  · exact clash2 a b c d
  · exact clash3 a b c d
  · exact clash4 a b c d
  · exact clash5 a b c d
  · exact clash6 a b c d
  · exact clash7 a b c d
  · exact clash8 a b c d
  · exact clash9 a b c d
  · exact clash10 a b c d
  · exact clash11 a b c d
  · exact clash12 a b c d

theorem outside_hits {Q : Finset I} (arc : ∀ l, (Q ∩ lines l).card ≤ 2)
    {p : I} (out : p ∉ Q) : ∃ l ∈ missLines lines Q, p ∈ lines l := by
  classical
  by_contra! no
  have pick (i : Fin 4) : ∃ t : Fin 3, ray p i t ∈ Q := by
    have on : p ∈ lines (spoke p i) := by rw [spokes]; simp
    have h : spoke p i ∉ missLines lines Q := fun bad => no _ bad on
    have nd : ¬ Disjoint (lines (spoke p i)) Q := by simpa [missLines] using h
    obtain ⟨q, hq, inQ⟩ := Finset.not_disjoint_iff.mp nd
    rw [spokes] at hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with eq | eq | eq | eq
    · exact (out (eq ▸ inQ)).elim
    · exact ⟨0, eq ▸ inQ⟩
    · exact ⟨1, eq ▸ inQ⟩
    · exact ⟨2, eq ▸ inQ⟩
  obtain ⟨a,ha⟩ := pick 0
  obtain ⟨b,hb⟩ := pick 1
  obtain ⟨c,hc⟩ := pick 2
  obtain ⟨d,hd⟩ := pick 3
  have sub : hits p a b c d ⊆ Q := by
    intro x hx
    simp only [hits, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  have hle := Finset.card_le_card (Finset.inter_subset_inter sub (Finset.Subset.refl (lines (badLine p a b c d))))
  have hlo := clash p a b c d
  have hup := arc (badLine p a b c d)
  omega

theorem proper_cube (C : Circuit) (mc : Monotone2 C) (pos : RightOnIncidentPairs lines C)
    {Q A B : Finset I} (arc : ∀ l, (Q ∩ lines l).card ≤ 2)
    (qa : Q ⊆ A) (mb : missLines lines Q ⊆ B)
    (strict : A ≠ Q ∨ B ≠ missLines lines Q) :
    C.eval (incidenceInput A B) = true := by
  classical
  have suff (p l : I) (hp : p ∈ A) (hl : l ∈ B) (flag : p ∈ lines l) :
      C.eval (incidenceInput A B) = true :=
    incidenceUp C mc (Finset.singleton_subset_iff.mpr hp)
      (Finset.singleton_subset_iff.mpr hl) (pos l p flag)
  rcases strict with h | h
  · have ns : ¬ A ⊆ Q := fun rev => h (Finset.Subset.antisymm rev qa)
    obtain ⟨p,hp,out⟩ := Finset.not_subset.mp ns
    obtain ⟨l,hl,flag⟩ := outside_hits arc out
    exact suff p l hp (mb hl) flag
  · have ns : ¬ B ⊆ missLines lines Q := fun rev => h (Finset.Subset.antisymm rev mb)
    obtain ⟨l,hl,out⟩ := Finset.not_subset.mp ns
    have nd : ¬ Disjoint (lines l) Q := by simpa [missLines] using out
    obtain ⟨p,flag,hp⟩ := Finset.not_disjoint_iff.mp nd
    exact suff p l (qa hp) hl flag

theorem sharp_cube (C : Circuit) (mc : Monotone2 C) (pos : RightOnIncidentPairs lines C)
    {Q : Finset I} (hQ : Q ∈ quadrangles lines)
    (rejects : C.eval (incidenceInput Q (missLines lines Q)) = false)
    (A B : Finset I) (qa : Q ⊆ A) (mb : missLines lines Q ⊆ B) :
    C.eval (incidenceInput A B) = true ↔ A ≠ Q ∨ B ≠ missLines lines Q := by
  constructor
  · intro accept
    by_contra! h
    rw [h.1,h.2,rejects] at accept
    contradiction
  · exact proper_cube C mc pos (Finset.mem_filter.mp hQ).2 qa mb

end PEqualNP.Outside.L_meta_17683.Cube


namespace PEqualNP.Outside.L_meta_17683.Shape

open PEqualNP.HeptadCover

lemma sL_card : ∀ l : Fin 13, (singerLines3 l).card = 4 := by decide

lemma sL_inter_eq_one : ∀ l1 l2 : Fin 13, l1 ≠ l2 → (singerLines3 l1 ∩ singerLines3 l2).card = 1 := by
  decide

lemma unique_line_of_ne :
    ∀ a b : Fin 13, a ≠ b → ∃ l : Fin 13, a ∈ singerLines3 l ∧ b ∈ singerLines3 l ∧
      ∀ l' : Fin 13, a ∈ singerLines3 l' → b ∈ singerLines3 l' → l' = l := by
  decide

lemma card_union_three_lines (l1 l2 l3 : Fin 13)
    (h12 : l1 ≠ l2) (h13 : l1 ≠ l3) (h23 : l2 ≠ l3)
    (hnc : ∀ p : Fin 13, ¬(p ∈ singerLines3 l1 ∧ p ∈ singerLines3 l2 ∧ p ∈ singerLines3 l3)) :
    (singerLines3 l1 ∪ singerLines3 l2 ∪ singerLines3 l3).card = 9 := by
  have c1 := sL_card l1
  have c2 := sL_card l2
  have c3 := sL_card l3
  have i12 := sL_inter_eq_one l1 l2 h12
  have i13 := sL_inter_eq_one l1 l3 h13
  have i23 := sL_inter_eq_one l2 l3 h23
  have h12u : (singerLines3 l1 ∪ singerLines3 l2).card = 7 := by
    have := Finset.card_union_add_card_inter (singerLines3 l1) (singerLines3 l2)
    omega
  have hdisj : Disjoint (singerLines3 l1 ∩ singerLines3 l3) (singerLines3 l2 ∩ singerLines3 l3) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_inter] at hp1 hp2
    exact hnc p ⟨hp1.1, hp2.1, hp1.2⟩
  have hi123 : ((singerLines3 l1 ∪ singerLines3 l2) ∩ singerLines3 l3).card = 2 := by
    rw [Finset.union_inter_distrib_right, Finset.card_union_of_disjoint hdisj, i13, i23]
  have := Finset.card_union_add_card_inter (singerLines3 l1 ∪ singerLines3 l2) (singerLines3 l3)
  omega

lemma card_biUnion_lines_le (x2 : Finset (Fin 13))
    (hcard : x2.card ≤ 3)
    (hnc : ∀ p : Fin 13, (x2.filter (fun l => p ∈ singerLines3 l)).card ≤ 2) :
    (x2.biUnion singerLines3).card ≤ 9 := by
  by_cases h0 : x2.card = 0
  · rw [Finset.card_eq_zero.mp h0]; simp
  by_cases h1 : x2.card = 1
  · obtain ⟨l1, rfl⟩ := Finset.card_eq_one.mp h1
    simp [sL_card]
  by_cases h2 : x2.card = 2
  · obtain ⟨l1, l2, hne, rfl⟩ := Finset.card_eq_two.mp h2
    have hbi : ({l1, l2} : Finset (Fin 13)).biUnion singerLines3 = singerLines3 l1 ∪ singerLines3 l2 := by
      ext p; simp
    rw [hbi]
    have := Finset.card_union_add_card_inter (singerLines3 l1) (singerLines3 l2)
    have := sL_card l1; have := sL_card l2; have := sL_inter_eq_one l1 l2 hne
    omega
  · have h3 : x2.card = 3 := by omega
    obtain ⟨l1, l2, l3, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp h3
    have hbi : ({l1, l2, l3} : Finset (Fin 13)).biUnion singerLines3 =
        singerLines3 l1 ∪ singerLines3 l2 ∪ singerLines3 l3 := by
      ext p; simp [or_assoc]
    rw [hbi]
    have hnc3 : ∀ p : Fin 13, ¬(p ∈ singerLines3 l1 ∧ p ∈ singerLines3 l2 ∧ p ∈ singerLines3 l3) := by
      intro p ⟨hp1, hp2, hp3⟩
      have hsub : ({l1, l2, l3} : Finset (Fin 13)) ⊆
          ({l1, l2, l3} : Finset (Fin 13)).filter (fun l => p ∈ singerLines3 l) := by
        intro l hl
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hl ⊢
        rcases hl with rfl | rfl | rfl
        · exact ⟨Or.inl rfl, hp1⟩
        · exact ⟨Or.inr (Or.inl rfl), hp2⟩
        · exact ⟨Or.inr (Or.inr rfl), hp3⟩
      have hc := Finset.card_le_card hsub
      have h3c : ({l1, l2, l3} : Finset (Fin 13)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
      have hle2 := hnc p
      omega
    rw [card_union_three_lines l1 l2 l3 h12 h13 h23 hnc3]

lemma mem_missLines_iff (X : Finset (Fin 13)) (l : Fin 13) :
    l ∈ missLines singerLines3 X ↔ ∀ p ∈ X, p ∉ singerLines3 l := by
  simp only [missLines, Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_left]
  exact ⟨fun h p hp hpl => h hpl hp, fun h p hpl hp => h p hp hpl⟩

lemma extend_one (x1 x2 : Finset (Fin 13))
    (h1 : x1.card ≤ 3) (h2 : x2.card ≤ 3)
    (hcol : ∀ l : Fin 13, (x1 ∩ singerLines3 l).card ≤ 2)
    (hcon : ∀ p : Fin 13, (x2.filter (fun l => p ∈ singerLines3 l)).card ≤ 2)
    (hmiss : x2 ⊆ missLines singerLines3 x1) :
    ∃ p : Fin 13, p ∉ x1 ∧
      (∀ l : Fin 13, (insert p x1 ∩ singerLines3 l).card ≤ 2) ∧
      x2 ⊆ missLines singerLines3 (insert p x1) := by
  let U := x2.biUnion singerLines3
  have hU9 : U.card ≤ 9 := card_biUnion_lines_le x2 h2 hcon
  have hU_miss : ∀ p : Fin 13, p ∉ U → x2 ⊆ missLines singerLines3 (insert p x1) := by
    intro p hpU l hl
    rw [mem_missLines_iff]
    intro q hq
    rw [Finset.mem_insert] at hq
    rcases hq with rfl | hqx1
    · intro hpl
      exact hpU (Finset.mem_biUnion.mpr ⟨l, hl, hpl⟩)
    · exact (mem_missLines_iff x1 l).mp (hmiss hl) q hqx1
  by_cases hc0 : x1.card = 0
  · have hx1 : x1 = ∅ := Finset.card_eq_zero.mp hc0
    subst hx1
    have hlt : U.card < (Finset.univ : Finset (Fin 13)).card := by simp; omega
    obtain ⟨p, _, hpU⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨p, by simp, ?_, hU_miss p hpU⟩
    intro l
    change ({p} ∩ singerLines3 l).card ≤ 2
    have hle : ({p} ∩ singerLines3 l).card ≤ ({p} : Finset (Fin 13)).card := Finset.card_le_card Finset.inter_subset_left
    rw [Finset.card_singleton] at hle
    omega
  by_cases hc1 : x1.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1
    have hlt : (insert a U).card < (Finset.univ : Finset (Fin 13)).card := by
      have := Finset.card_insert_le a U; simp; omega
    obtain ⟨p, _, hp⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, not_or] at hp
    refine ⟨p, by simp [hp.1], ?_, hU_miss p hp.2⟩
    intro l
    have hle : (insert p {a} ∩ singerLines3 l).card ≤ (insert p {a} : Finset (Fin 13)).card :=
      Finset.card_le_card Finset.inter_subset_left
    have hle2 : (insert p {a} : Finset (Fin 13)).card ≤ 2 := by
      have := Finset.card_insert_le p ({a} : Finset (Fin 13)); simp at this; omega
    omega
  by_cases hc2 : x1.card = 2
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc2
    obtain ⟨lab, halab, hblab, hlab_uniq⟩ := unique_line_of_ne a b hab
    let F := singerLines3 lab ∪ U
    have hFlt : F.card < (Finset.univ : Finset (Fin 13)).card := by
      by_cases hx2e : x2 = ∅
      · have hUe : U = ∅ := by simp [U, hx2e]
        simp [F, hUe, sL_card]
      · obtain ⟨l0, hl0⟩ := Finset.nonempty_iff_ne_empty.mpr hx2e
        have hl0_ne : l0 ≠ lab := by
          intro heq; subst heq
          exact (mem_missLines_iff {a, b} l0).mp (hmiss hl0) a (by simp) halab
        have hi : (singerLines3 lab ∩ singerLines3 l0).card = 1 := sL_inter_eq_one lab l0 hl0_ne.symm
        have hsub : singerLines3 lab ∩ singerLines3 l0 ⊆ singerLines3 lab ∩ U := by
          intro q hq
          simp only [Finset.mem_inter] at hq ⊢
          exact ⟨hq.1, Finset.mem_biUnion.mpr ⟨l0, hl0, hq.2⟩⟩
        have hiU : 1 ≤ (singerLines3 lab ∩ U).card := by
          have := Finset.card_le_card hsub; omega
        have huc := Finset.card_union_add_card_inter (singerLines3 lab) U
        have hlc := sL_card lab
        change (singerLines3 lab ∪ U).card < (Finset.univ : Finset (Fin 13)).card
        rw [Finset.card_univ, Fintype.card_fin]
        omega
    obtain ⟨p, _, hpF⟩ := Finset.exists_mem_notMem_of_card_lt_card hFlt
    simp only [F, Finset.mem_union, not_or] at hpF
    have hpa : p ≠ a := fun h => hpF.1 (h ▸ halab)
    have hpb : p ≠ b := fun h => hpF.1 (h ▸ hblab)
    refine ⟨p, by simp [hpa, hpb], ?_, hU_miss p hpF.2⟩
    intro l
    by_cases hpl : p ∈ singerLines3 l
    · have hlne : l ≠ lab := fun h => hpF.1 (h ▸ hpl)
      have hnotboth : ¬(a ∈ singerLines3 l ∧ b ∈ singerLines3 l) := fun ⟨ha, hb⟩ => hlne (hlab_uniq l ha hb)
      have hsub : insert p {a, b} ∩ singerLines3 l ⊆ insert p ({a, b} ∩ singerLines3 l) := by
        intro q hq
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
        rcases hq.1 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr ⟨Or.inl rfl, hq.2⟩
        · exact Or.inr ⟨Or.inr rfl, hq.2⟩
      have hc1' : ({a, b} ∩ singerLines3 l).card ≤ 1 := by
        by_cases ha : a ∈ singerLines3 l
        · have hb : b ∉ singerLines3 l := fun hb => hnotboth ⟨ha, hb⟩
          have heq : ({a, b} : Finset (Fin 13)) ∩ singerLines3 l = {a} := by
            ext q; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hq⟩
              · rfl
              · exact (hb hq).elim
            · rintro rfl; exact ⟨Or.inl rfl, ha⟩
          rw [heq]; simp
        · have hsubb : ({a, b} : Finset (Fin 13)) ∩ singerLines3 l ⊆ {b} := by
            intro q hq
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
            rcases hq.1 with rfl | rfl
            · exact (ha hq.2).elim
            · rfl
          exact Nat.le_trans (Finset.card_le_card hsubb) (by simp)
      have := Finset.card_le_card hsub
      have := Finset.card_insert_le p ({a, b} ∩ singerLines3 l)
      omega
    · have heq : insert p {a, b} ∩ singerLines3 l = {a, b} ∩ singerLines3 l := by
        ext q; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hq, hql⟩
          · exact (hpl hql).elim
          · exact ⟨hq, hql⟩
        · rintro ⟨hq, hql⟩; exact ⟨Or.inr hq, hql⟩
      rw [heq]
      exact hcol l
  · have hc3 : x1.card = 3 := by omega
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hc3
    obtain ⟨l1, ha1, hb1, h1uniq⟩ := unique_line_of_ne a b hab
    obtain ⟨l2, hb2, hc2', h2uniq⟩ := unique_line_of_ne b c hbc
    obtain ⟨l3, ha3, hc3', h3uniq⟩ := unique_line_of_ne a c hac
    have hnotcol : ∀ l : Fin 13, ¬(a ∈ singerLines3 l ∧ b ∈ singerLines3 l ∧ c ∈ singerLines3 l) := by
      intro l ⟨ha, hb, hc⟩
      have hsub : ({a, b, c} : Finset (Fin 13)) ⊆ ({a, b, c} : Finset (Fin 13)) ∩ singerLines3 l := by
        intro q hq
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
        rcases hq with rfl | rfl | rfl
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr (Or.inl rfl), hb⟩
        · exact ⟨Or.inr (Or.inr rfl), hc⟩
      have hle := hcol l
      have h3c : ({a, b, c} : Finset (Fin 13)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
          Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
      have := Finset.card_le_card hsub
      omega
    have hl12 : l1 ≠ l2 := fun h => hnotcol l1 ⟨ha1, hb1, h ▸ hc2'⟩
    have hl13 : l1 ≠ l3 := fun h => hnotcol l1 ⟨ha1, hb1, h ▸ hc3'⟩
    have hl23 : l2 ≠ l3 := fun h => hnotcol l2 ⟨h ▸ ha3, hb2, hc2'⟩
    have hnc_tri : ∀ p : Fin 13, ¬(p ∈ singerLines3 l1 ∧ p ∈ singerLines3 l2 ∧ p ∈ singerLines3 l3) := by
      intro p ⟨hp1, hp2, hp3⟩
      have hpb : p = b := by
        by_contra hne
        exact hl12 ((h1uniq l2 (by
          -- wait: b is in both l1 and l2; unique point of l1 cap l2 is b!
          exfalso
          have hsub : ({p, b} : Finset (Fin 13)) ⊆ singerLines3 l1 ∩ singerLines3 l2 := by
            intro q hq
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hp1, hp2⟩
            · exact Finset.mem_inter.mpr ⟨hb1, hb2⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_pair hne, sL_inter_eq_one l1 l2 hl12] at hc
          omega) hb2).symm)
      subst hpb
      exact hnotcol l3 ⟨ha3, hp3, hc3'⟩
    let T := singerLines3 l1 ∪ singerLines3 l2 ∪ singerLines3 l3
    have hTcard : T.card = 9 := card_union_three_lines l1 l2 l3 hl12 hl13 hl23 hnc_tri
    let R := Finset.univ \ T
    have hRcard : R.card = 4 := by
      dsimp only [R]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hTcard]
    have hline_R : ∀ l ∈ x2, (R ∩ singerLines3 l).card ≤ 1 := by
      intro l hl
      have ha_not : a ∉ singerLines3 l := (mem_missLines_iff _ l).mp (hmiss hl) a (by simp)
      have hb_not : b ∉ singerLines3 l := (mem_missLines_iff _ l).mp (hmiss hl) b (by simp)
      have hc_not : c ∉ singerLines3 l := (mem_missLines_iff _ l).mp (hmiss hl) c (by simp)
      have hll1 : l ≠ l1 := fun h => ha_not (h ▸ ha1)
      have hll2 : l ≠ l2 := fun h => hb_not (h ▸ hb2)
      have hll3 : l ≠ l3 := fun h => hc_not (h ▸ hc3')
      obtain ⟨p1, hp1⟩ := Finset.card_pos.mp (by rw [sL_inter_eq_one l l1 hll1]; omega)
      obtain ⟨p2, hp2⟩ := Finset.card_pos.mp (by rw [sL_inter_eq_one l l2 hll2]; omega)
      obtain ⟨p3, hp3⟩ := Finset.card_pos.mp (by rw [sL_inter_eq_one l l3 hll3]; omega)
      simp only [Finset.mem_inter] at hp1 hp2 hp3
      have hp12 : p1 ≠ p2 := by
        intro heq; subst heq
        have hsub : ({p1, b} : Finset (Fin 13)) ⊆ singerLines3 l1 ∩ singerLines3 l2 := by
          intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hp1.2, hp2.2⟩
          · exact Finset.mem_inter.mpr ⟨hb1, hb2⟩
        have hne : p1 ≠ b := fun h => hb_not (h ▸ hp1.1)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hne, sL_inter_eq_one l1 l2 hl12] at hc; omega
      have hp13 : p1 ≠ p3 := by
        intro heq; subst heq
        have hsub : ({p1, a} : Finset (Fin 13)) ⊆ singerLines3 l1 ∩ singerLines3 l3 := by
          intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hp1.2, hp3.2⟩
          · exact Finset.mem_inter.mpr ⟨ha1, ha3⟩
        have hne : p1 ≠ a := fun h => ha_not (h ▸ hp1.1)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hne, sL_inter_eq_one l1 l3 hl13] at hc; omega
      have hp23 : p2 ≠ p3 := by
        intro heq; subst heq
        have hsub : ({p2, c} : Finset (Fin 13)) ⊆ singerLines3 l2 ∩ singerLines3 l3 := by
          intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hp2.2, hp3.2⟩
          · exact Finset.mem_inter.mpr ⟨hc2', hc3'⟩
        have hne : p2 ≠ c := fun h => hc_not (h ▸ hp2.1)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hne, sL_inter_eq_one l2 l3 hl23] at hc; omega
      have hsubT : ({p1, p2, p3} : Finset (Fin 13)) ⊆ T ∩ singerLines3 l := by
        intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hp1.2), hp1.1⟩
        · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hp2.2), hp2.1⟩
        · exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hp3.2, hp3.1⟩
      have h3in : 3 ≤ (T ∩ singerLines3 l).card := by
        have h3c : ({p1, p2, p3} : Finset (Fin 13)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hp12, hp13]),
            Finset.card_insert_of_notMem (by simp [hp23]), Finset.card_singleton]
        have := Finset.card_le_card hsubT; omega
      have hdisjRT : Disjoint (R ∩ singerLines3 l) (T ∩ singerLines3 l) := by
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        simp only [R, Finset.mem_inter, Finset.mem_sdiff] at hq1 hq2
        exact hq1.1.2 hq2.1
      have hunion_sub : (R ∩ singerLines3 l) ∪ (T ∩ singerLines3 l) ⊆ singerLines3 l :=
        Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
      have hle4 := Finset.card_le_card hunion_sub
      rw [Finset.card_union_of_disjoint hdisjRT, sL_card l] at hle4
      omega
    have hRU_le : (R ∩ U).card ≤ 3 := by
      have hsub : R ∩ U ⊆ x2.biUnion (fun l => R ∩ singerLines3 l) := by
        intro q hq
        simp only [U, Finset.mem_inter, Finset.mem_biUnion] at hq ⊢
        rcases hq.2 with ⟨l, hl, hql⟩
        exact ⟨l, hl, hq.1, hql⟩
      calc (R ∩ U).card
          ≤ (x2.biUnion (fun l => R ∩ singerLines3 l)).card := Finset.card_le_card hsub
        _ ≤ ∑ l ∈ x2, (R ∩ singerLines3 l).card := Finset.card_biUnion_le
        _ ≤ ∑ _l ∈ x2, 1 := Finset.sum_le_sum hline_R
        _ = x2.card := by simp
        _ ≤ 3 := h2
    have hlt : (R ∩ U).card < R.card := by omega
    obtain ⟨p, hpR, hpnotRU⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hpU : p ∉ U := fun h => hpnotRU (Finset.mem_inter.mpr ⟨hpR, h⟩)
    have hpT : p ∉ T := (Finset.mem_sdiff.mp hpR).2
    have hpa : p ≠ a := fun h => hpT (h ▸ Finset.mem_union_left _ (Finset.mem_union_left _ ha1))
    have hpb : p ≠ b := fun h => hpT (h ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hb1))
    have hpc : p ≠ c := fun h => hpT (h ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hc2'))
    refine ⟨p, by simp [hpa, hpb, hpc], ?_, hU_miss p hpU⟩
    intro l
    by_cases hpl : p ∈ singerLines3 l
    · have hlne1 : l ≠ l1 := fun h => hpT (Finset.mem_union_left _ (Finset.mem_union_left _ (h ▸ hpl)))
      have hlne2 : l ≠ l2 := fun h => hpT (Finset.mem_union_left _ (Finset.mem_union_right _ (h ▸ hpl)))
      have hlne3 : l ≠ l3 := fun h => hpT (Finset.mem_union_right _ (h ▸ hpl))
      have h1_le : ({a, b, c} ∩ singerLines3 l).card ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have hge2 : 2 ≤ ({a, b, c} ∩ singerLines3 l).card := by omega
        obtain ⟨u, v, huv, huvsub⟩ : ∃ u v, u ≠ v ∧ u ∈ ({a, b, c} ∩ singerLines3 l) ∧ v ∈ ({a, b, c} ∩ singerLines3 l) := by
          obtain ⟨S2, hS2sub, hS2card⟩ := Finset.exists_subset_card_eq hge2
          obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hS2card
          exact ⟨u, v, huv, hS2sub (by simp), hS2sub (by simp)⟩
        rcases huvsub with ⟨hu, hv⟩
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu.1 with rfl | rfl | rfl <;> rcases hv.1 with rfl | rfl | rfl
        · exact huv rfl
        · exact hlne1 (h1uniq l hu.2 hv.2)
        · exact hlne3 (h3uniq l hu.2 hv.2)
        · exact hlne1 (h1uniq l hv.2 hu.2)
        · exact huv rfl
        · exact hlne2 (h2uniq l hu.2 hv.2)
        · exact hlne3 (h3uniq l hv.2 hu.2)
        · exact hlne2 (h2uniq l hv.2 hu.2)
        · exact huv rfl
      have hsub : insert p {a, b, c} ∩ singerLines3 l ⊆ insert p ({a, b, c} ∩ singerLines3 l) := by
        intro q hq
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
        rcases hq.1 with rfl | hq'
        · exact Or.inl rfl
        · exact Or.inr ⟨hq', hq.2⟩
      have := Finset.card_le_card hsub
      have := Finset.card_insert_le p ({a, b, c} ∩ singerLines3 l)
      omega
    · have heq : insert p {a, b, c} ∩ singerLines3 l = {a, b, c} ∩ singerLines3 l := by
        ext q; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hq, hql⟩
          · exact (hpl hql).elim
          · exact ⟨hq, hql⟩
        · rintro ⟨hq, hql⟩; exact ⟨Or.inr hq, hql⟩
      rw [heq]
      exact hcol l

lemma extend_to_quad :
    ∀ k : ℕ, ∀ x1 x2 : Finset (Fin 13),
      4 - x1.card = k → x1.card ≤ 4 → x2.card ≤ 3 →
      (∀ l : Fin 13, (x1 ∩ singerLines3 l).card ≤ 2) →
      (∀ p : Fin 13, (x2.filter (fun l => p ∈ singerLines3 l)).card ≤ 2) →
      x2 ⊆ missLines singerLines3 x1 →
      ∃ Q ∈ quadrangles singerLines3, x1 ⊆ Q ∧ x2 ⊆ missLines singerLines3 Q := by
  intro k
  induction k with
  | zero =>
    intro x1 x2 hk h1 _ hcol _ hmiss
    have h4 : x1.card = 4 := by omega
    refine ⟨x1, ?_, Finset.Subset.refl x1, hmiss⟩
    simp only [quadrangles, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨h4, hcol⟩
  | succ k ih =>
    intro x1 x2 hk h1 h2 hcol hcon hmiss
    have hle3 : x1.card ≤ 3 := by omega
    obtain ⟨p, hpnot, hcol', hmiss'⟩ := extend_one x1 x2 hle3 h2 hcol hcon hmiss
    have hcard' : (insert p x1).card = x1.card + 1 := Finset.card_insert_of_notMem hpnot
    obtain ⟨Q, hQ, hsubQ, hmissQ⟩ := ih (insert p x1) x2 (by omega) (by omega) h2 hcol' hcon hmiss'
    exact ⟨Q, hQ, Finset.Subset.trans (Finset.subset_insert p x1) hsubQ, hmissQ⟩

open PEqualNP.CircuitLowerBounds

def wf (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem eval_eq (gs : List Gate) (o : ℕ) (x : List Bool) :
    Circuit.eval ⟨gs, o⟩ x = (wf gs x).getD o false := rfl

theorem wf_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    wf (gs ++ [g]) w = wf gs w ++ [g.op.eval (g.inputs.map fun i => (wf gs w).getD i false)] := by
  simp [wf, List.foldl_append]

theorem wf_len (gs : List Gate) : ∀ w : List Bool, (wf gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [wf]
  | cons g gs ih =>
    intro w
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this]; simp; omega

theorem wf_keep (gs : List Gate) : ∀ (w : List Bool) (i : ℕ), i < w.length →
    (wf gs w).getD i false = w.getD i false := by
  induction gs with
  | nil => intro w i _; rfl
  | cons g gs ih =>
    intro w i hi
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) i (by simp; omega)
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem wf_prefix (pre post : List Gate) (w : List Bool) (i : ℕ)
    (hi : i < w.length + pre.length) :
    (wf (pre ++ post) w).getD i false = (wf pre w).getD i false := by
  have : wf (pre ++ post) w = wf post (wf pre w) := by simp [wf, List.foldl_append]
  rw [this]
  exact wf_keep post _ i (by rw [wf_len]; exact hi)

theorem getD_snoc_lt (L : List Bool) (a : Bool) (w : ℕ) (h : w < L.length) :
    (L ++ [a]).getD w false = L.getD w false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_eq (L : List Bool) (a : Bool) : (L ++ [a]).getD L.length false = a := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_snoc_gt (L : List Bool) (a : Bool) (w : ℕ) (h : L.length < w) :
    (L ++ [a]).getD w false = false := by
  rw [List.getD_eq_default]; simp; omega

theorem eval_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (ins : List ℕ)
    (U V : List Bool) (h : ∀ i, U.getD i false = true → V.getD i false = true) :
    op.eval (ins.map fun i => U.getD i false) = true →
    op.eval (ins.map fun i => V.getD i false) = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp, id]
    exact fun hall i hi => h i (hall i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp, id]
    exact fun ⟨i, hi, hv⟩ => ⟨i, hi, h i hv⟩

theorem ofFn_mono (n : ℕ) (x y : Fin n → Bool) (hxy : ∀ v : Fin n, x v = true → y v = true)
    (w : ℕ) : (List.ofFn x).getD w false = true → (List.ofFn y).getD w false = true := by
  by_cases hw : w < n
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hw, dite_true, Option.getD_some]
    exact hxy ⟨w, hw⟩
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    simp


theorem mono2 (gs : List Gate)
    (hleg : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) :
    ∀ U V : List Bool, U.length = V.length →
      (∀ i, U.getD i false = true → V.getD i false = true) →
      ∀ i, (wf gs U).getD i false = true → (wf gs V).getD i false = true := by
  induction gs with
  | nil => intro U V _ h i; exact h i
  | cons g gs ih =>
    intro U V hlen h i
    have hg := (hleg g (by simp)).1
    have := ih (fun g' hg' => hleg g' (by simp [hg']))
      (U ++ [g.op.eval (g.inputs.map fun i => U.getD i false)])
      (V ++ [g.op.eval (g.inputs.map fun i => V.getD i false)]) (by simp [hlen]) (by
        intro t
        rcases Nat.lt_trichotomy t U.length with ht | ht | ht
        · rw [getD_snoc_lt _ _ _ ht, getD_snoc_lt _ _ _ (by omega)]; exact h t
        · subst ht
          rw [getD_snoc_eq]
          have e2 := getD_snoc_eq V (g.op.eval (g.inputs.map fun i => V.getD i false))
          rw [← hlen] at e2
          rw [e2]
          exact eval_mono g.op hg g.inputs U V h
        · rw [getD_snoc_gt _ _ _ ht]; intro hf; exact absurd hf (by simp)) i
    simpa [wf] using this

theorem cmono (C : Circuit) (hC : PEqualNP.MetaComplexity.Monotone2 C) (n : ℕ)
    (x y : Fin n → Bool) (hxy : x ≤ y) :
    C.eval (List.ofFn x) = true → C.eval (List.ofFn y) = true := by
  intro h
  have h' : (wf C.gates (List.ofFn x)).getD C.output false = true := h
  exact mono2 C.gates (fun g hg => ⟨by
      rcases (hC g hg).1 with h | h
      · exact Or.inl h
      · exact Or.inr h, (hC g hg).2⟩) (List.ofFn x) (List.ofFn y) (by simp)
    (fun i => ofFn_mono n x y (fun v hv => by
      have := hxy v
      rw [Bool.le_iff_imp] at this
      exact this hv) i) C.output h'

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.HeptadCover PEqualNP.GenericRejection

abbrev I := Fin 13
abbrev lines := singerLines3

def faults (p l : I) (C : Circuit) :=
  (quadrangles lines).filter fun Q =>
    C.eval (incidenceInput (Q.erase p) ((missLines lines Q).erase l)) = true

theorem incidenceUp (C : Circuit) (mc : Monotone2 C)
    {A B A' B' : Finset I} (aa : A ⊆ A') (bb : B ⊆ B') :
    C.eval (incidenceInput A B) = true → C.eval (incidenceInput A' B') = true := by
  unfold incidenceInput
  rw [← List.ofFn_fin_append,← List.ofFn_fin_append]
  apply cmono C mc
  intro j
  induction j using Fin.addCases with
  | left i => simpa only [Fin.append, Fin.addCases_left, Fin.addCases_right] using (show decide (i ∈ A) ≤ decide (i ∈ A') by
                          by_cases h : i ∈ A
                          · simp [h,aa h]
                          · simp [h])
  | right i => simpa only [Fin.append, Fin.addCases_left, Fin.addCases_right] using (show decide (i ∈ B) ≤ decide (i ∈ B') by
                          by_cases h : i ∈ B
                          · simp [h,bb h]
                          · simp [h])


def Edge (X Y : Finset I) := ∃ p∈X,∃ l∈Y,p∈lines l
def PArc (X : Finset I) := ∀ l : I,(X∩lines l).card≤2
def LArc (Y : Finset I) := ∀ p : I,(Y.filter fun l => p∈lines l).card≤2
def Good (C : Circuit) :=
  (∀ p l : I,p∈lines l → C.eval (incidenceInput {p} {l})=true) ∧
  ∀ Q∈quadrangles lines,C.eval (incidenceInput Q (missLines lines Q))=false

namespace Geometry5254

abbrev D : Finset (Fin 13) := {0,1,3,9}
abbrev Arc (S : Finset (Fin 13)) : Prop := ∀ l : Fin 13, (S.filter (fun p => p-l ∈ D)).card ≤ 2

abbrev Inc (p w : Fin 13) : Prop := ∃ d ∈ ({0, 1, 3, 9} : Finset (Fin 13)), p = w + d

def pt (w d : ℕ) : ℕ := (w + d) % 13

def missB (a w : ℕ) : Bool :=
  !a.testBit (pt w 0) && !a.testBit (pt w 1) && !a.testBit (pt w 3) && !a.testBit (pt w 9)

def no3 (x y z : Bool) : Bool := !(x && y && z)

def arcB (a : ℕ) : Bool :=
  (List.range 13).all fun w =>
    no3 (a.testBit (pt w 0)) (a.testBit (pt w 1)) (a.testBit (pt w 3)) &&
    no3 (a.testBit (pt w 0)) (a.testBit (pt w 1)) (a.testBit (pt w 9)) &&
    no3 (a.testBit (pt w 0)) (a.testBit (pt w 3)) (a.testBit (pt w 9)) &&
    no3 (a.testBit (pt w 1)) (a.testBit (pt w 3)) (a.testBit (pt w 9))

def lm (w : ℕ) : ℕ := 2 ^ pt w 0 + 2 ^ pt w 1 + 2 ^ pt w 3 + 2 ^ pt w 9

def ncB (l m n : ℕ) : Bool := (lm l &&& lm m &&& lm n) == 0

def onB (p w : ℕ) : Bool := p == pt w 0 || p == pt w 1 || p == pt w 3 || p == pt w 9

def goodB (a : ℕ) : Bool :=
  (List.range 13).any (fun l => missB a l) &&
  (List.range 13).all (fun l => !missB a l ||
    (List.range 13).any fun m => missB a m && (List.range 13).any fun n => missB a n && ncB l m n)

def chk (a : ℕ) : Bool := !arcB a || goodB a

theorem chk_all : ∀ k < 64, ∀ j < 128, chk (128 * k + j) = true := by decide +kernel

theorem chk_at (a : ℕ) (h : a < 8192) : chk a = true := by
  have := chk_all (a / 128) (by omega) (a % 128) (by omega)
  rwa [Nat.div_add_mod] at this

def msk (f : Fin 13 → Bool) : ℕ := Nat.ofBits f

theorem msk_bit (f : Fin 13 → Bool) (i : ℕ) (h : i < 13) : (msk f).testBit i = f ⟨i, h⟩ :=
  Nat.testBit_ofBits_lt f i h

theorem msk_lt (f : Fin 13 → Bool) : msk f < 8192 :=
  lt_of_lt_of_eq (Nat.ofBits_lt_two_pow f) (by norm_num)

theorem miss_complete (f : Fin 13 → Bool) (w : Fin 13) (h : ∀ p, Inc p w → f p = false) :
    missB (msk f) w.val = true := by
  have key : ∀ k : Fin 13, k ∈ ({0, 1, 3, 9} : Finset (Fin 13)) →
      (msk f).testBit (pt w.val k.val) = false := by
    intro k hk
    have hlt : pt w.val k.val < 13 := Nat.mod_lt _ (by norm_num)
    rw [msk_bit f _ hlt]
    apply h
    exact ⟨k, hk, Fin.ext (by simp [Fin.val_add, pt])⟩
  have h0 := key 0 (by decide)
  have h1 := key 1 (by decide)
  have h3 := key 3 (by decide)
  have h9 := key 9 (by decide)
  simp only [missB, Bool.and_eq_true, Bool.not_eq_true']
  exact ⟨⟨⟨h0, h1⟩, h3⟩, h9⟩

theorem miss_sound (f : Fin 13 → Bool) (w p : Fin 13) (hm : missB (msk f) w.val = true)
    (hp : Inc p w) : f p = false := by
  obtain ⟨d, hd, rfl⟩ := hp
  simp only [missB, Bool.and_eq_true, Bool.not_eq_true'] at hm
  obtain ⟨⟨⟨h0, h1⟩, h3⟩, h9⟩ := hm
  have key : ∀ k : Fin 13, (msk f).testBit (pt w.val k.val) = false → f (w + k) = false := by
    intro k h
    have hlt : pt w.val k.val < 13 := Nat.mod_lt _ (by norm_num)
    rw [msk_bit f _ hlt] at h
    have e : (w + k : Fin 13) = ⟨pt w.val k.val, hlt⟩ := Fin.ext (by simp [Fin.val_add, pt])
    rw [e]; exact h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact key 0 h0
  · exact key 1 h1
  · exact key 3 h3
  · exact key 9 h9

theorem good_spec (a : ℕ) (h : goodB a = true) :
    (∃ l, l < 13 ∧ missB a l = true) ∧
      ∀ l, l < 13 → missB a l = true →
        ∃ m, m < 13 ∧ missB a m = true ∧ ∃ n, n < 13 ∧ missB a n = true ∧ ncB l m n = true := by
  simp only [goodB, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨l, hl, hm⟩, h2⟩ := h
  refine ⟨⟨l, hl, hm⟩, fun l hl hm => ?_⟩
  rcases h2 l hl with h | ⟨m, hm1, hm2, n, hn1, hn2, hn3⟩
  · rw [hm] at h; exact Bool.noConfusion h
  · exact ⟨m, hm1, hm2, n, hn1, hn2, hn3⟩

theorem arc_bridge (x : Fin 26 → Bool)
    (harc : ∀ wa : Fin 13, (Finset.univ.filter (fun pa : Fin 13 => (∃ da : ℕ, da ∈ ({0, 1, 3, 9} : Finset ℕ) ∧ (wa.val + da) % 13 = pa.val) ∧ x (Fin.castAdd 13 pa) = true)).card ≤ 2) :
    arcB (msk (fun p => x (Fin.castAdd 13 p))) = true := by
  have key : ∀ (w : ℕ) (hw : w < 13) (d1 d2 d3 : ℕ), d1 ∈ ({0, 1, 3, 9} : Finset ℕ) →
      d2 ∈ ({0, 1, 3, 9} : Finset ℕ) → d3 ∈ ({0, 1, 3, 9} : Finset ℕ) → d1 < d2 → d2 < d3 →
      no3 ((msk (fun p => x (Fin.castAdd 13 p))).testBit (pt w d1))
        ((msk (fun p => x (Fin.castAdd 13 p))).testBit (pt w d2))
        ((msk (fun p => x (Fin.castAdd 13 p))).testBit (pt w d3)) = true := by
    intro w hw d1 d2 d3 h1 h2 h3 h12 h23
    have l1 : pt w d1 < 13 := Nat.mod_lt _ (by norm_num)
    have l2 : pt w d2 < 13 := Nat.mod_lt _ (by norm_num)
    have l3 : pt w d3 < 13 := Nat.mod_lt _ (by norm_num)
    rw [msk_bit _ _ l1, msk_bit _ _ l2, msk_bit _ _ l3]
    by_cases hb : x (Fin.castAdd 13 ⟨pt w d1, l1⟩) = true ∧ x (Fin.castAdd 13 ⟨pt w d2, l2⟩) = true ∧
        x (Fin.castAdd 13 ⟨pt w d3, l3⟩) = true
    · exfalso
      obtain ⟨b1, b2, b3⟩ := hb
      have hcard : ({⟨pt w d1, l1⟩, ⟨pt w d2, l2⟩, ⟨pt w d3, l3⟩} : Finset (Fin 13)).card = 3 := by
        have g1 := h1
        have g2 := h2
        have g3 := h3
        simp only [Finset.mem_insert, Finset.mem_singleton] at g1 g2 g3
        apply Finset.card_eq_three.mpr
        refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;>
          (intro h; have hv := congrArg Fin.val h; simp only [pt] at hv; omega)
      have hle : ({⟨pt w d1, l1⟩, ⟨pt w d2, l2⟩, ⟨pt w d3, l3⟩} : Finset (Fin 13)).card ≤ 2 := by
        refine le_trans (Finset.card_le_card ?_) (harc ⟨w, hw⟩)
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases hq with rfl | rfl | rfl
        · exact ⟨⟨d1, h1, rfl⟩, b1⟩
        · exact ⟨⟨d2, h2, rfl⟩, b2⟩
        · exact ⟨⟨d3, h3, rfl⟩, b3⟩
      omega
    · revert hb
      generalize x (Fin.castAdd 13 ⟨pt w d1, l1⟩) = u1
      generalize x (Fin.castAdd 13 ⟨pt w d2, l2⟩) = u2
      generalize x (Fin.castAdd 13 ⟨pt w d3, l3⟩) = u3
      revert u1 u2 u3
      decide
  unfold arcB
  rw [List.all_eq_true]
  intro w hw
  have hwlt : w < 13 := List.mem_range.mp hw
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨key w hwlt 0 1 3 (by decide) (by decide) (by decide) (by norm_num) (by norm_num),
    key w hwlt 0 1 9 (by decide) (by decide) (by decide) (by norm_num) (by norm_num)⟩,
    key w hwlt 0 3 9 (by decide) (by decide) (by decide) (by norm_num) (by norm_num)⟩,
    key w hwlt 1 3 9 (by decide) (by decide) (by decide) (by norm_num) (by norm_num)⟩

theorem inc_iff : ∀ p w : Fin 13, Inc p w ↔ p-w ∈ D := by decide +kernel

theorem incNat_iff : ∀ p w : Fin 13,
    (∃ d : ℕ, d ∈ ({0,1,3,9} : Finset ℕ) ∧ (w.val+d)%13 = p.val) ↔ p-w ∈ D := by
  decide +kernel

def tri (a b c : Fin 13) : Finset (Fin 13) :=
  Finset.univ.filter fun p => p-a ∉ D ∧ p-b ∉ D ∧ p-c ∉ D

set_option maxRecDepth 8000 in
theorem tri_arc : ∀ a b c : Fin 13, ncB a.val b.val c.val = true →
    (tri a b c).card = 4 ∧ Arc (tri a b c) := by decide +kernel

theorem geometry_check (S : Finset (Fin 13)) (h : Arc S) :
    goodB (msk (fun p => decide (p ∈ S))) = true := by
  let x (j : Fin 26) : Bool := Fin.addCases (motive := fun _ : Fin (13+13) => Bool) (fun p : Fin 13 => decide (p ∈ S)) (fun _ : Fin 13 => false) j
  have ar := arc_bridge x (by
    intro w
    have eq : (Finset.univ.filter (fun p : Fin 13 => (∃ d : ℕ, d ∈ ({0,1,3,9} : Finset ℕ) ∧
        (w.val+d)%13=p.val) ∧ x (Fin.castAdd 13 p) = true)) = S.filter (fun p => p-w ∈ D) := by
      ext p
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,x,Fin.addCases_left,decide_eq_true_eq,incNat_iff]
      exact and_comm
    rw [eq]; exact h w)
  have eq : (fun p : Fin 13 => x (Fin.castAdd 13 p)) = (fun p => decide (p ∈ S)) := by
    funext p
    exact Fin.addCases_left ..
  rw [eq] at ar
  have ok := chk_at _ (msk_lt fun p => decide (p ∈ S))
  simpa [chk,ar] using ok

theorem extend_avoiding (S : Finset (Fin 13)) (l : Fin 13) (h : Arc S) (off : ∀ p ∈ S, p-l ∉ D) :
    ∃ Q, S ⊆ Q ∧ Q.card = 4 ∧ Arc Q ∧ ∀ p ∈ Q, p-l ∉ D := by
  let f (p : Fin 13) := decide (p ∈ S)
  have miss : missB (msk f) l.val = true := miss_complete f l (by
    intro p hp
    exact decide_eq_false (fun hm => off p hm ((inc_iff p l).mp hp)))
  obtain ⟨m,hm,sm,n,hn,sn,ok⟩ := (good_spec _ (geometry_check S h)).2 _ l.isLt miss
  let b : Fin 13 := ⟨m,hm⟩
  let c : Fin 13 := ⟨n,hn⟩
  have shape := tri_arc l b c ok
  refine ⟨tri l b c,?_,shape.1,shape.2,fun p hp => (Finset.mem_filter.mp hp).2.1⟩
  intro p hp
  have hit : f p = true := decide_eq_true hp
  have away (w : Fin 13) (hw : missB (msk f) w.val = true) : p-w ∉ D := by
    intro inc
    have ex := miss_sound f w p hw ((inc_iff p w).mpr inc)
    rw [hit] at ex
    cases ex
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,away l miss,away b sm,away c sn⟩

theorem extend (S : Finset (Fin 13)) (h : Arc S) : ∃ Q, S ⊆ Q ∧ Q.card = 4 ∧ Arc Q := by
  obtain ⟨l,hl,sm⟩ := (good_spec _ (geometry_check S h)).1
  let w : Fin 13 := ⟨l,hl⟩
  obtain ⟨Q,ss,sz,aq,_⟩ := extend_avoiding S w h (by
    intro p hp inc
    have ex := miss_sound (fun t => decide (t ∈ S)) w p sm ((inc_iff p w).mpr inc)
    simp [hp] at ex)
  exact ⟨Q,ss,sz,aq⟩

end Geometry5254

open Geometry5254

lemma singer_mem : ∀ p l : I, p∈lines l ↔ p-l∈D := by decide +kernel
lemma arc_normal {S : Finset I} (hs : PArc S) : Arc S := by
  intro l
  have eq : S.filter (fun p => p-l ∈ D) = S∩lines l := by ext p; simp [singer_mem]
  rw [eq]; exact hs l

lemma point_arc_four (X : Finset I) (hx : PArc X) : X.card≤4 := by
  obtain ⟨Q,sub,sz,_⟩ := Geometry5254.extend X (arc_normal hx)
  simpa only [sz] using Finset.card_le_card sub

lemma represent (S : Finset I) (hs : PArc S) (card : S.card=4) :
    ∃ a b c : I, ncB a.val b.val c.val = true ∧ S = tri a b c := by
  let f := fun p : I => decide (p∈S)
  have good := good_spec _ (geometry_check S (arc_normal hs))
  obtain ⟨l,hl,ml⟩ := good.1
  obtain ⟨m,hm,mm,n,hn,mn,ok⟩ := good.2 l hl ml
  let a : I := ⟨l,hl⟩
  let b : I := ⟨m,hm⟩
  let c : I := ⟨n,hn⟩
  refine ⟨a,b,c,ok,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro p hp
    have away (w : I) (hw : missB (msk f) w.val=true) : p-w ∉ D := by
      intro hit
      have bad := miss_sound f w p hw ((inc_iff p w).mpr hit)
      simp [f,hp] at bad
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,away a ml,away b mm,away c mn⟩
  · rw [(tri_arc a b c ok).1,card]

-- Translate the fourth line to zero. Its four points cannot be covered
-- by three different lines: the finite decision ranges over only 13³ triples.
lemma fourth_point : ∀ a b c : I, a≠0 → b≠0 → c≠0 →
    ∃ r : I, r∈D ∧ r-a∉D ∧ r-b∉D ∧ r-c∉D := by decide +kernel

lemma triangle_missed (a b c : I) : missLines lines (tri a b c) = {a,b,c} := by
  classical
  ext k
  rw [mem_missLines_iff]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro h
    by_contra! ne
    have ka : a-k≠0 := sub_ne_zero.mpr ne.1.symm
    have kb : b-k≠0 := sub_ne_zero.mpr ne.2.1.symm
    have kc : c-k≠0 := sub_ne_zero.mpr ne.2.2.symm
    obtain ⟨r,rr,ra,rb,rc⟩ := fourth_point (a-k) (b-k) (c-k) ka kb kc
    have eq (u : I) : (r+k)-u = r-(u-k) := by abel
    have p : r+k∈tri a b c := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [eq] using And.intro ra (And.intro rb rc)⟩
    exact h (r+k) p ((singer_mem _ _).mpr (by simpa using rr))
  · rintro (rfl|rfl|rfl) p hp <;> rcases (Finset.mem_filter.mp hp).2 with ⟨ha,hb,hc⟩ <;>
      first | exact fun e => ha ((singer_mem _ _).mp e) | exact fun e => hb ((singer_mem _ _).mp e) | exact fun e => hc ((singer_mem _ _).mp e)

lemma triangle_shape : ∀ a b c : I, ncB a.val b.val c.val=true →
    a≠b ∧ a≠c ∧ b≠c ∧ ∀ p : I, ¬(p-a∈D ∧ p-b∈D ∧ p-c∈D) := by decide +kernel

theorem quad_shadow (Q : Finset I) (hq : Q∈quadrangles lines) :
    (missLines lines Q).card=3 ∧ LArc (missLines lines Q) := by
  have qq := Finset.mem_filter.mp hq
  obtain ⟨a,b,c,ok,rfl⟩ := represent Q qq.2 (Finset.mem_powersetCard.mp qq.1).2
  rw [triangle_missed]
  obtain ⟨ab,ac,bc,non⟩ := triangle_shape a b c ok
  constructor
  · exact Finset.card_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩
  · intro p
    let T : Finset I := {a,b,c}
    let F := T.filter (fun l => p∈lines l)
    change F.card≤2
    by_contra! large
    have sz : T.card=3 := Finset.card_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩
    have eq : F=T := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hit (l : I) (hl : l∈T) : p-l∈D := by
      have h : l∈F := eq.symm ▸ hl
      exact (singer_mem p l).mp (Finset.mem_filter.mp h).2
    exact non p ⟨hit a (by simp [T]),hit b (by simp [T]),hit c (by simp [T])⟩

end PEqualNP.Outside.L_meta_17683.Shape


namespace PEqualNP.Outside.L_meta_17683

open PEqualNP.CircuitLowerBounds
abbrev Bank := Nat → Bool
def gateValue (g : Gate) (x : Bank) : Bool := g.op.eval (g.inputs.map x)

def step (n : Nat) (g : Gate) (x : Bank) : Bank :=
  fun j => if j = n then gateValue g x else x j

def execute : (n : Nat) → List Gate → Bank → Bank
  | _, [], x => x
  | n, g :: gs, x => execute (n+1) gs (step n g x)

def pullList (l : List Bool) : Bank := fun i => l.getD i false

def listGate (l : List Bool) (g : Gate) : List Bool :=
  l ++ [gateValue g (pullList l)]

theorem pullStep (l : List Bool) (g : Gate) :
    pullList (listGate l g) = step l.length g (pullList l) := by
  funext i
  by_cases eq : i = l.length
  · subst i
    simp [pullList, listGate, step, List.getD_eq_getElem?_getD]
  · by_cases lt : i < l.length
    · simpa only [pullList, listGate, step, if_neg eq] using
        List.getD_append l [gateValue g (pullList l)] false i lt
    · have hlo : l.length ≤ i := by omega
      have hhi : (listGate l g).length ≤ i := by simp [listGate]; omega
      simp only [pullList, step, if_neg eq, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none hlo, List.getElem?_eq_none hhi, Option.getD_none]

theorem pullExecute (gs : List Gate) (l : List Bool) :
    pullList (gs.foldl listGate l) = execute l.length gs (pullList l) := by
  induction gs generalizing l with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih, execute, pullStep]
    simp [listGate]

def charge (g : Gate) : Nat := match g.op with | .or => 1 | _ => 0

def ZeroCert (f : Bank → Bool) (x : Bank) (u : Nat) : Prop :=
  ∃ S : Finset Nat, S.card ≤ u ∧ (∀ i ∈ S, x i = false) ∧
    ∀ y : Bank, (∀ i ∈ S, y i = false) → f y = false

theorem gateZero (g : Gate) (x : Bank)
    (ao : g.op = GateOp.and ∨ g.op = GateOp.or) (deg : g.inputs.length ≤ 2)
    (fail : gateValue g x = false) : ZeroCert (gateValue g) x (1 + charge g) := by
  rcases ao with h | h
  · have andTest (y : Bank) : gateValue g y = false ↔ ∃ i ∈ g.inputs, y i = false := by
      simp [gateValue, h, GateOp.eval, List.all_eq_false]
    obtain ⟨i, hi, zero⟩ := (andTest x).1 fail
    exact ⟨{i}, by simp [charge,h], by simpa using zero, fun y hy =>
      (andTest y).2 ⟨i,hi,hy i (Finset.mem_singleton_self _)⟩⟩
  · have orTest (y : Bank) : gateValue g y = false ↔ ∀ i ∈ g.inputs, y i = false := by
      simp [gateValue, h, GateOp.eval, List.any_eq_false]
    exact ⟨g.inputs.toFinset, by simpa [charge,h] using le_trans (List.toFinset_card_le _) deg,
      fun i hi => (orTest x).1 fail i (List.mem_toFinset.mp hi),
      fun y hy => (orTest y).2 (fun i hi => hy i (List.mem_toFinset.mpr hi))⟩

theorem gatePull (n : Nat) (g : Gate) (f : Bank → Bool) (x : Bank) (u : Nat)
    (ao : g.op = GateOp.and ∨ g.op = GateOp.or) (deg : g.inputs.length ≤ 2)
    (c : ZeroCert f (step n g x) u) : ZeroCert (fun y => f (step n g y)) x (u + charge g) := by
  classical
  obtain ⟨S,sz,z,keep⟩ := c
  by_cases hn : n ∈ S
  · have out0 : gateValue g x = false := by simpa [step] using z n hn
    obtain ⟨T,ts,tz,tk⟩ := gateZero g x ao deg out0
    have erase := Finset.card_erase_add_one hn
    have union := Finset.card_union_le (S.erase n) T
    refine ⟨(S.erase n) ∪ T, by omega, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · obtain ⟨ne,hs⟩ := Finset.mem_erase.mp hi
        simpa [step,ne] using z i hs
      · exact tz i hi
    · intro y hy
      apply keep
      intro i hi
      by_cases ne : i=n
      · subst i
        simpa [step] using tk y (fun j hj => hy j (Finset.mem_union_right _ hj))
      · simpa [step,ne] using hy i (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ne,hi⟩))
  · refine ⟨S,by omega,?_,?_⟩
    · intro i hi
      have ne : i≠n := fun eq => hn (eq ▸ hi)
      simpa [step,ne] using z i hi
    · intro y hy
      apply keep
      intro i hi
      have ne : i≠n := fun eq => hn (eq ▸ hi)
      simpa [step,ne] using hy i hi

theorem fullZero (gs : List Gate) (n o : Nat) (x : Bank)
    (ao : ∀ g∈gs, (g.op=GateOp.and ∨ g.op=GateOp.or) ∧ g.inputs.length≤2)
    (fails : execute n gs x o = false) :
    ZeroCert (fun y => execute n gs y o) x (1 + (gs.map charge).sum) := by
  induction gs generalizing n x with
  | nil =>
    refine ⟨{o}, by simp, ?_, ?_⟩
    · simpa [execute] using fails
    · intro y hy
      exact hy o (Finset.mem_singleton_self _)
  | cons g gs ih =>
    have hg := ao g List.mem_cons_self
    have cert := ih (n+1) (step n g x) (fun t ht => ao t (List.mem_cons_of_mem _ ht)) fails
    have h := gatePull n g (fun y => execute (n+1) gs y o) x _ hg.1 hg.2 cert
    simpa only [execute, List.map_cons, List.sum_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

def zeroCharge : (n : Nat) → List Gate → Bank → Nat
  | _, [], _ => 0
  | n, g :: gs, x =>
    (if gateValue g x then 0 else charge g) + zeroCharge (n+1) gs (step n g x)

theorem gatePullOnRow (n : Nat) (g : Gate) (f : Bank → Bool) (x : Bank) (u : Nat)
    (ao : g.op = GateOp.and ∨ g.op = GateOp.or) (deg : g.inputs.length ≤ 2)
    (c : ZeroCert f (step n g x) u) :
    ZeroCert (fun y => f (step n g y)) x (u + (if gateValue g x then 0 else charge g)) := by
  classical
  cases h : gateValue g x with
  | false => simpa [h] using gatePull n g f x u ao deg c
  | true =>
    change ZeroCert (fun y => f (step n g y)) x u
    obtain ⟨S,sz,z,keep⟩ := c
    have absent : n ∉ S := by
      intro hn
      have hf := z n hn
      simp [step,h] at hf
    refine ⟨S, sz, ?_, ?_⟩
    · intro i hi
      have ne : i≠n := fun eq => absent (eq ▸ hi)
      simpa [step,ne] using z i hi
    · intro y hy
      apply keep
      intro i hi
      have ne : i≠n := fun eq => absent (eq ▸ hi)
      simpa [step,ne] using hy i hi

theorem fullZeroOnRow (gs : List Gate) (n o : Nat) (x : Bank)
    (ao : ∀ g∈gs, (g.op=GateOp.and ∨ g.op=GateOp.or) ∧ g.inputs.length≤2)
    (fails : execute n gs x o = false) :
    ZeroCert (fun y => execute n gs y o) x (1 + zeroCharge n gs x) := by
  induction gs generalizing n x with
  | nil =>
    refine ⟨{o}, by simp [zeroCharge], ?_, ?_⟩
    · simpa [execute] using fails
    · intro y hy
      exact hy o (Finset.mem_singleton_self _)
  | cons g gs ih =>
    have hg := ao g List.mem_cons_self
    have cert := ih (n+1) (step n g x) (fun t ht => ao t (List.mem_cons_of_mem _ ht)) fails
    have h := gatePullOnRow n g (fun y => execute (n+1) gs y o) x _ hg.1 hg.2 cert
    simpa only [execute, zeroCharge, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

def raisePin (x : Bank) (v : Nat) : Bank := fun i => if i = v then true else x i

theorem activeSwitches (gs : List Gate) (n o : Nat) (x : Bank) (S : Finset Nat)
    (ao : ∀ g∈gs, (g.op=GateOp.and ∨ g.op=GateOp.or) ∧ g.inputs.length≤2)
    (baseFalse : execute n gs x o=false)
    (rise : ∀ v ∈ S, execute n gs (raisePin x v) o=true) :
    S.card ≤ 1 + zeroCharge n gs x := by
  classical
  obtain ⟨T,ts,z,keep⟩ := fullZeroOnRow gs n o x ao baseFalse
  apply le_trans (Finset.card_le_card (s:=S) (t:=T) ?_) ts
  intro v hv
  by_contra hn
  have f := keep (raisePin x v) (by
    intro i hi
    have ne : i ≠ v := fun eq => hn (eq ▸ hi)
    simpa [raisePin,ne] using z i hi)
  change execute n gs (raisePin x v) o = false at f
  rw [rise v hv] at f
  contradiction


open PEqualNP.HeptadCover PEqualNP.GenericRejection PEqualNP.MetaComplexity
abbrev I := Fin 13
abbrev PS := Finset I
abbrev lines := singerLines3
def Q : PS := {0,1,2,5}
def base := incidenceInput Q (missLines lines Q)
def crit : Finset Nat := {3,4,6,7,8,9,10,11,12,13,14,15,17,18,19,22,23,24,25}
def kPin : Fin 19 → Nat := ![3,4,6,7,8,9,10,11,12,13,14,15,17,18,19,22,23,24,25]
def kPoint : Fin 19 → I := ![3,4,6,7,8,9,10,11,12,0,1,2,0,1,2,5,0,1,0]
def kLine : Fin 19 → I := ![3,3,3,7,7,8,7,8,3,0,1,2,4,5,6,9,10,11,12]
def row (i : Fin 19) := incidenceInput {kPoint i} {kLine i}
theorem actual : ∀ i : Fin 19, kPoint i ∈ lines (kLine i) := by decide
theorem allPins : crit = Finset.univ.image kPin := by decide
theorem rowCover : ∀ (i : Fin 19) (j : Fin 26), pullList base j.val = false →
    j.val ≠ kPin i → pullList (row i) j.val = false := by decide
theorem qArc : Q ∈ quadrangles lines := by
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by decide⟩,by decide⟩

theorem runEq (C : Circuit) (l : List Bool) (hl : l.length=26) :
    C.eval l = execute 26 C.gates (pullList l) C.output := by
  have h := congrFun (pullExecute C.gates l) C.output
  rw [hl] at h
  exact h

theorem zeroBound (gs : List Gate) (n : Nat) (x : Bank) :
    zeroCharge n gs x ≤ (gs.map charge).sum := by
  induction gs generalizing n x with
  | nil => simp [zeroCharge]
  | cons g gs ih =>
    have h := ih (n+1) (step n g x)
    simp only [zeroCharge, List.map_cons,List.sum_cons]
    split <;> omega

def Tri (a b c y : Bank) := ∀ i, a i=true → b i=true → c i=true → y i=true

theorem allZeroTransport (gs : List Gate) (n : Nat) (a b c y : Bank)
    (ops : ∀ g ∈ gs, g.op=.and ∨ g.op=.or)
    (no : zeroCharge n gs a = (gs.map charge).sum) (h : Tri a b c y) :
    Tri (execute n gs a) (execute n gs b) (execute n gs c) (execute n gs y) := by
  induction gs generalizing n a b c y with
  | nil => exact h
  | cons g gs ih =>
    have tail := zeroBound gs (n+1) (step n g a)
    simp only [zeroCharge,List.map_cons,List.sum_cons] at no
    have next : zeroCharge (n+1) gs (step n g a) = (gs.map charge).sum := by
      split at no <;> omega
    apply ih (n+1) _ _ _ _ (fun f hf => ops f (List.mem_cons_of_mem _ hf)) next
    intro i ha hb hc
    by_cases hi : i=n
    · subst i
      simp only [step,if_pos rfl] at ha hb hc ⊢
      rcases ops g List.mem_cons_self with op | op
      · have A (x : Bank) : gateValue g x = true ↔ ∀ i ∈ g.inputs, x i = true := by
          simp [gateValue,op,GateOp.eval]
        exact (A _).2 (fun i hi => h i ((A _).1 ha i hi) ((A _).1 hb i hi) ((A _).1 hc i hi))
      · have fire : gateValue g a=true := by simpa using ha
        rw [if_pos fire] at no
        simp only [charge,op] at no
        omega
    · simp only [step,if_neg hi] at ha hb hc ⊢
      exact h i ha hb hc

def flag0 := incidenceInput ({0} : PS) ({0} : PS)
def flag1 := incidenceInput ({1} : PS) ({1} : PS)
theorem disjointFlagPins : ∀ i : Fin 26, ¬(pullList flag0 i.val=true ∧ pullList flag1 i.val=true) := by decide

theorem acceptedSurplus (C : Circuit) (hm : Monotone2 C) (good : RightOnIncidentPairs lines C)
    (a y : List Bool) (la : a.length=26) (ly : y.length=26)
    (on : C.eval a=true) (off : C.eval y=false) :
    zeroCharge 26 C.gates (pullList a) < (C.gates.map charge).sum := by
  by_contra! le
  have zz := Nat.le_antisymm (zeroBound _ _ _) le
  have inp : Tri (pullList a) (pullList flag0) (pullList flag1) (pullList y) := by
    intro i _ h0 h1
    by_cases hi : i<26
    · exact (disjointFlagPins ⟨i,hi⟩ ⟨h0,h1⟩).elim
    · have hh : pullList flag0 i=false := List.getD_eq_default _ _ (by change 26 ≤ i; omega)
      rw [hh] at h0
      contradiction
  have pos0 : C.eval flag0=true := good 0 0 (by decide)
  have pos1 : C.eval flag1=true := good 1 1 (by decide)
  rw [runEq C a la] at on
  rw [runEq C y ly] at off
  rw [runEq C flag0 (by decide)] at pos0
  rw [runEq C flag1 (by decide)] at pos1
  have yes := allZeroTransport C.gates 26 _ _ _ _ (fun g hg => by
    rcases (hm g hg).1 with andOp | orOp
    · exact Or.inl andOp
    · exact Or.inr orOp) zz inp C.output on pos0 pos1
  rw [off] at yes
  contradiction

def pidx (p : I) := p.val
def lidx (l : I) := 13+l.val

theorem rawP (A B : PS) (p : I) :
    pullList (incidenceInput A B) p.val = decide (p∈A) := by
  unfold pullList incidenceInput
  rw [List.getD_append _ _ _ _ (by simpa using p.isLt)]
  rw [List.getD_eq_getElem _ _ (by simpa using p.isLt),List.getElem_ofFn]

theorem rawL (A B : PS) (l : I) :
    pullList (incidenceInput A B) (13+l.val) = decide (l∈B) := by
  unfold pullList incidenceInput
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_ofFn,Nat.add_sub_cancel_left]
  rw [List.getD_eq_getElem _ _ (by simpa using l.isLt),List.getElem_ofFn]

theorem pinCases (j : Nat) : (∃ p : I, j=p.val) ∨ (∃ l : I, j=13+l.val) ∨ 26≤j := by
  by_cases h : j<13
  · exact Or.inl ⟨⟨j,h⟩,rfl⟩
  · by_cases k : j<26
    · exact Or.inr (Or.inl ⟨⟨j-13,by omega⟩,by change j=13+(j-13); omega⟩)
    · exact Or.inr (Or.inr (by omega))

theorem raiseP (A B : PS) (p : I) : pullList (incidenceInput (insert p A) B) =
    raisePin (pullList (incidenceInput A B)) p.val := by
  funext j
  rcases pinCases j with ⟨t,rfl⟩ | ⟨l,rfl⟩ | large
  · rw [rawP]; unfold raisePin; rw [rawP]
    by_cases same : t=p
    · simp [same]
    · simp [Finset.mem_insert,same,show t.val≠p.val from fun h => same (Fin.ext h)]
  · unfold raisePin
    rw [if_neg (by have := p.isLt; omega),rawL,rawL]
  · have one : j≠p.val := by have := p.isLt; omega
    unfold raisePin pullList
    rw [if_neg one,List.getD_eq_default _ _ (by simp [incidenceInput];omega),
      List.getD_eq_default _ _ (by simp [incidenceInput];omega)]

theorem raiseL (A B : PS) (l : I) : pullList (incidenceInput A (insert l B)) =
    raisePin (pullList (incidenceInput A B)) (13+l.val) := by
  funext j
  rcases pinCases j with ⟨p,rfl⟩ | ⟨t,rfl⟩ | large
  · unfold raisePin
    rw [if_neg (by have := p.isLt; omega),rawP,rawP]
  · rw [rawL]; unfold raisePin; rw [rawL]
    by_cases same : t=l
    · simp [same]
    · simp [Finset.mem_insert,same,show t.val≠l.val from fun h => same (Fin.ext h)]
  · have one : j≠13+l.val := by have := l.isLt; omega
    unfold raisePin pullList
    rw [if_neg one,List.getD_eq_default _ _ (by simp [incidenceInput];omega),
      List.getD_eq_default _ _ (by simp [incidenceInput];omega)]

def switches (A B : PS) : Finset Nat := ((Aᶜ).image pidx) ∪ ((Bᶜ).image lidx)

theorem switchCard (A B : PS) : (switches A B).card+A.card+B.card=26 := by
  classical
  have dis : Disjoint ((Aᶜ).image pidx) ((Bᶜ).image lidx) := by
    refine Finset.disjoint_left.mpr ?_
    intro j h1 h2
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨l,_,eq⟩ := Finset.mem_image.mp h2
    have := p.isLt
    unfold lidx pidx at eq
    omega
  have h1 : Function.Injective pidx := fun _ _ h => Fin.ext h
  have h2 : Function.Injective lidx := by
    intro x y h; apply Fin.ext; unfold lidx at h; omega
  unfold switches
  rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ h1,
    Finset.card_image_of_injective _ h2]
  have a := Finset.card_compl_add_card A
  have b := Finset.card_compl_add_card B
  simp only [Fintype.card_fin] at a b
  omega

theorem rowFloor (C : Circuit) (hm : Monotone2 C) (pos : RightOnIncidentPairs lines C)
    (q : PS) (hq : q∈quadrangles lines)
    (no : C.eval (incidenceInput q (missLines lines q)) = false) :
    18 ≤ zeroCharge 26 C.gates (pullList (incidenceInput q (missLines lines q))) := by
  let b := missLines lines q
  have sc := switchCard q b
  have cq := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hq).1).2
  have cb := (Shape.quad_shadow q hq).1
  change b.card=3 at cb
  have len (A B : PS) : (incidenceInput A B).length=26 := by simp [incidenceInput]
  have hn := no
  rw [runEq C _ (len _ _)] at hn
  have lower := activeSwitches C.gates 26 C.output (pullList (incidenceInput q b)) (switches q b)
    (fun g hg => ⟨by
      rcases (hm g hg).1 with a | o
      · exact Or.inl a
      · exact Or.inr o,(hm g hg).2⟩) hn (by
      intro j hj
      rcases Finset.mem_union.mp hj with h | h
      · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
        have np := Finset.mem_compl.mp hp
        rw [show pidx p=p.val from rfl,←raiseP,←runEq C _ (len _ _)]
        exact Cube.proper_cube C hm pos (Finset.mem_filter.mp hq).2 (Finset.subset_insert _ _) (Finset.Subset.refl b)
          (Or.inl (fun eq => np (eq ▸ Finset.mem_insert_self p q)))
      · obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp h
        have nl := Finset.mem_compl.mp hl
        rw [show lidx l=13+l.val from rfl,←raiseL,←runEq C _ (len _ _)]
        exact Cube.proper_cube C hm pos (Finset.mem_filter.mp hq).2 (Finset.Subset.refl q) (Finset.subset_insert _ _)
          (Or.inr (fun eq => nl (by change l ∈ missLines lines q; rw [← eq]; exact Finset.mem_insert_self _ _))))
  change 18 ≤ zeroCharge 26 C.gates (pullList (incidenceInput q b))
  omega

def acceptedQuads (C : Circuit) := (quadrangles lines).filter
  (fun q => C.eval (incidenceInput q (missLines lines q))=true)

theorem privateAsymmetry (C D : Circuit) (same : C.gates=D.gates)
    (hm : Monotone2 C) (pos : RightOnIncidentPairs lines C)
    (posD : RightOnIncidentPairs lines D) (cp : (acceptedQuads C).Nonempty)
    (dp : (acceptedQuads D).Nonempty) (apart : Disjoint (acceptedQuads C) (acceptedQuads D)) :
    19 ≤ (C.gates.map charge).sum := by
  obtain ⟨q,cq⟩ := cp
  obtain ⟨r,dr⟩ := dp
  obtain ⟨ok,on⟩ := Finset.mem_filter.mp cq
  have noD : D.eval (incidenceInput q (missLines lines q))=false := by
    cases h : D.eval (incidenceInput q (missLines lines q)) with
    | false => rfl
    | true => exact (Finset.disjoint_left.mp apart cq (Finset.mem_filter.mpr ⟨ok,h⟩)).elim
  have noC : C.eval (incidenceInput r (missLines lines r))=false := by
    cases h : C.eval (incidenceInput r (missLines lines r)) with
    | false => rfl
    | true => exact (Finset.disjoint_left.mp apart
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp dr).1,h⟩) dr).elim
  have dmono : Monotone2 D := fun g hg => hm g (same.symm ▸ hg)
  have f := rowFloor D dmono posD q ok noD
  rw [←same] at f
  have t := acceptedSurplus C hm pos _ _ (by simp [incidenceInput]) (by simp [incidenceInput]) on noC
  omega

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
namespace Cut
def joins (gs : List Gate) : Nat :=
  (gs.map (fun g => match g.op with | .and => 1 | _ => 0)).sum

end Cut
namespace Choices
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.HeptadCover PEqualNP.GenericRejection
def code (n : Nat) (gs : List Gate) (x : Bank) : List Bool :=
  match gs with
  | [] => []
  | g::tail =>
    let b := code (n+1) tail (step n g x)
    match g.op with
    | .and => x (g.inputs.headD 0) :: b
    | _ => b
def meet0 (x y z : Bank) := ∀ j, x j=false → y j=false → z j=false

theorem intersectAnd (ins : List Nat) (fan : ins.length≤2) (x y z : Bank)
    (same : x (ins.headD 0)=y (ins.headD 0)) (link : meet0 x y z)
    (a : GateOp.and.eval (ins.map x)=false) (b : GateOp.and.eval (ins.map y)=false) :
    GateOp.and.eval (ins.map z)=false := by
  cases ins with
  | nil => simp [GateOp.eval] at a
  | cons i rest =>
    change x i=y i at same
    cases e : x i with
    | false =>
      have fail := link i e (same.symm.trans e)
      simp [GateOp.eval,fail]
    | true =>
      have ey := same.symm.trans e
      cases rest with
      | nil => simp [GateOp.eval,e] at a
      | cons j tail =>
        have len : tail.length = 0 := by simp only [List.length_cons] at fan; omega
        have nilTail := List.length_eq_zero_iff.mp len
        subst tail
        have a' : x j=false := by simpa [GateOp.eval,e] using a
        have b' : y j=false := by simpa [GateOp.eval,ey] using b
        have fail := link j a' b'
        simp [GateOp.eval,fail]

theorem retain (gs : List Gate) (n : Nat) (x y z : Bank)
    (hm : ∀ g∈gs, (g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2)
    (codes : code n gs x = code n gs y) (init : meet0 x y z) :
    meet0 (execute n gs x) (execute n gs y) (execute n gs z) := by
  induction gs generalizing n x y z with
  | nil => exact init
  | cons g rest ih =>
    have h := hm g List.mem_cons_self
    have next : code (n+1) rest (step n g x)=code (n+1) rest (step n g y) := by
      rcases h.1 with op | op
      · exact (List.cons.inj (by simpa only [code,op] using codes)).2
      · simpa only [code,op] using codes
    apply ih (n+1) _ _ _ (fun g hg => hm g (List.mem_cons_of_mem _ hg)) next
    intro u au bu
    by_cases eq : u=n
    · subst u
      simp only [step,if_pos rfl] at au bu ⊢
      rcases h.1 with op|op
      · have first : x (g.inputs.headD 0)=y (g.inputs.headD 0) := by
          have both := codes
          simp only [code,op,List.cons.injEq] at both
          exact both.1
        change g.op.eval (g.inputs.map z)=false
        change g.op.eval (g.inputs.map x)=false at au
        change g.op.eval (g.inputs.map y)=false at bu
        rw [op] at au bu ⊢
        exact intersectAnd _ h.2 _ _ _ first init au bu
      · have criterion (w : Bank) : gateValue g w=false ↔ ∀ i∈g.inputs,w i=false := by simp [gateValue,op,GateOp.eval]
        exact (criterion z).mpr fun i hi => init i ((criterion x).mp au i hi) ((criterion y).mp bu i hi)
    · simp only [step,if_neg eq] at au bu ⊢
      exact init u au bu

theorem length_code (n : Nat) (gs : List Gate) (x : Bank) :
    (code n gs x).length = Cut.joins gs := by
  induction gs generalizing n x with
  | nil => rfl
  | cons g rest ih =>
    cases op : g.op <;> simp [code,op,Cut.joins,ih,Nat.add_comm]
end Choices
namespace Choices
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.HeptadCover PEqualNP.GenericRejection
def rowInput (q : PS) := incidenceInput q (missLines lines q)
def rejected (C : Circuit) := (quadrangles lines).filter fun q => C.eval (rowInput q)=false

theorem unionZero (a b c d : PS) : meet0 (pullList (incidenceInput a b)) (pullList (incidenceInput c d))
    (pullList (incidenceInput (a∪c) (b∪d))) := by
  intro i x y
  rcases pinCases i with ⟨p,rfl⟩|⟨l,rfl⟩|large
  · simpa only [rawP,decide_eq_false_iff_not,Finset.mem_union,not_or] using (show p∉a ∧ p∉c by
      simpa only [rawP,decide_eq_false_iff_not] using And.intro x y)
  · simpa only [rawL,decide_eq_false_iff_not,Finset.mem_union,not_or] using (show l∉b ∧ l∉d by
      simpa only [rawL,decide_eq_false_iff_not] using And.intro x y)
  · exact List.getD_eq_default _ _ (by simpa [incidenceInput] using large)

end Choices

namespace Puncture
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.HeptadCover PEqualNP.GenericRejection
abbrev I := Fin 13
abbrev lines := singerLines3
abbrev PS := Finset I

def bank (A B : PS) (v : Bool) : Bank := pullList (incidenceInput A B ++ [v])
def rowB (A : PS) (v : Bool) := bank A (missLines lines A) v
def joint (A B : PS) (v : Bool) := bank (A∪B) (missLines lines A ∪ missLines lines B) v

theorem location (A B : PS) (v : Bool) (i : Nat) :
    bank A B v i = if i<26 then pullList (incidenceInput A B) i else [v].getD (i-26) false := by
  by_cases hi : i<26
  · rw [if_pos hi]
    exact List.getD_append _ _ _ _ (by simpa [incidenceInput] using hi)
  · rw [if_neg hi]
    unfold bank pullList
    rw [List.getD_append_right _ _ _ _ (by simpa [incidenceInput] using Nat.le_of_not_gt hi)]
    simp [incidenceInput]

theorem joint0 (A B : PS) (v : Bool) :
    Choices.meet0 (rowB A v) (rowB B v) (joint A B v) := by
  intro i hA hB
  simp only [rowB,joint,location] at hA hB ⊢
  split_ifs at hA hB ⊢ with h
  · exact Choices.unionZero _ _ _ _ i hA hB
  · exact hA

theorem bankUp {A B U V : PS} (a : A⊆U) (b : B⊆V) (v : Bool) (i : Nat) :
    bank A B v i=true → bank U V v i=true := by
  simp only [location]
  split_ifs with h
  · rcases pinCases i with ⟨p,rfl⟩|⟨l,rfl⟩|hbad
    · simpa only [rawP,decide_eq_true_eq] using (fun hp : p∈A => a hp)
    · simpa only [rawL,decide_eq_true_eq] using (fun hl : l∈B => b hl)
    · omega
  · exact id

theorem unionFlag {q r : PS} (hq : q∈quadrangles lines) (hr : r∈quadrangles lines) (hne : q≠r) :
    ∃ p∈q∪r, ∃ l∈missLines lines q ∪ missLines lines r, p∈lines l ∧ p≠0 := by
  classical
  have cq := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hq).1).2
  have cr := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hr).1).2
  have x : ¬ q⊆r := fun h => hne (Finset.eq_of_subset_of_card_le h (by omega))
  have y : ¬ r⊆q := fun h => hne (Finset.eq_of_subset_of_card_le h (by omega)).symm
  obtain ⟨a,ha,ar⟩ := Finset.not_subset.mp x
  obtain ⟨b,hb,bq⟩ := Finset.not_subset.mp y
  by_cases a0 : a=0
  · have b0 : b≠0 := fun h => bq ((h.trans a0.symm) ▸ ha)
    obtain ⟨l,hl,e⟩ := Cube.outside_hits (Finset.mem_filter.mp hq).2 bq
    exact ⟨b,Finset.mem_union_right _ hb,l,Finset.mem_union_left _ hl,e,b0⟩
  · obtain ⟨l,hl,e⟩ := Cube.outside_hits (Finset.mem_filter.mp hr).2 ar
    exact ⟨a,Finset.mem_union_left _ ha,l,Finset.mem_union_right _ hl,e,a0⟩

theorem runBank (C : Circuit) (A B : PS) (v : Bool) :
    C.eval (incidenceInput A B ++ [v]) = execute 27 C.gates (bank A B v) C.output := by
  have h := congrFun (pullExecute C.gates (incidenceInput A B ++ [v])) C.output
  have hl : (incidenceInput A B ++ [v]).length = 27 := by simp [incidenceInput]
  rw [hl] at h
  exact h

theorem allAccept (C : Circuit) (hm : Monotone2 C) (ex : I) (v : Bool)
    (pos : ∀ p l : I, p∈lines l → p≠0 ∨ l≠ex → C.eval (incidenceInput {p} {l} ++ [v])=true)
    {q r : PS} (hq : q∈quadrangles lines) (hr : r∈quadrangles lines) (ne : q≠r) :
    execute 27 C.gates (joint q r v) C.output=true := by
  obtain ⟨p,hp,l,hl,e,p0⟩ := unionFlag hq hr ne
  rw [show joint q r v=bank (q∪r) (missLines lines q∪missLines lines r) v by rfl, ←runBank]
  exact Cube.mono2 C.gates (fun g hg => ⟨by simpa using (hm g hg).1,(hm g hg).2⟩)
    _ _ (by simp [incidenceInput]) (bankUp (Finset.singleton_subset_iff.mpr hp) (Finset.singleton_subset_iff.mpr hl) v)
    C.output (pos p l e (Or.inl p0))

end Puncture

namespace Branch
open Choices

theorem suffixCapacity {R : Type*} [DecidableEq R] (S : Finset R)
    (gs : List Gate) (n o : Nat) (x : R → Bank) (z : R → R → Bank)
    (hm : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2)
    (off : ∀ i ∈ S, execute n gs (x i) o = false)
    (on : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → execute n gs (z i j) o = true)
    (common : ∀ i ∈ S, ∀ j ∈ S, Choices.meet0 (x i) (x j) (z i j)) :
    S.card ≤ 2^(Cut.joins gs) := by
  classical
  let d := Cut.joins gs
  let book (r : ↥S) := code n gs (x r)
  have len (r : ↥S) : (book r).length = d := length_code _ _ _
  let encode (r : ↥S) (i : Fin d) := (book r)[i.val]'(by rw [len]; exact i.isLt)
  have inj : Function.Injective encode := by
    intro a b h
    apply Subtype.ext
    by_contra ne
    have eq : book a = book b := by
      apply List.ext_getElem
      · rw [len,len]
      · intro j hj _
        exact congrFun h (⟨j,by simpa only [len] using hj⟩ : Fin d)
    have v := retain gs n (x a) (x b) (z a b) hm eq
      (common a a.property b b.property) o (off a a.property) (off b b.property)
    exact Bool.noConfusion (v.symm.trans (on a a.property b b.property ne))
  have h := Fintype.card_le_of_injective encode inj
  simpa [d] using h

-- On these rows the first input suffices to certify every false output of the gate.
theorem branchMeet (n i j : Nat) (a b z : Bank) (h : meet0 a b z)
    (aa : a i = false ∨ a j = true) (bb : b i = false ∨ b j = true) :
    meet0 (step n ⟨.and,[i,j]⟩ a) (step n ⟨.and,[i,j]⟩ b) (step n ⟨.and,[i,j]⟩ z) := by
  intro w wa wb
  by_cases e : w=n
  · subst w
    have f (x : Bank) : step n ⟨.and,[i,j]⟩ x n = (x i && x j) := by
      simp [step,gateValue,GateOp.eval]
    rw [f] at wa wb ⊢
    have ai : a i=false := by rcases aa with v|v; exact v; simpa [v] using wa
    have bi : b i=false := by rcases bb with v|v; exact v; simpa [v] using wb
    simp [h i ai bi]
  · simpa [step,e] using h w (by simpa [step,e] using wa) (by simpa [step,e] using wb)

theorem firstCost {R : Type*} [DecidableEq R] (S : Finset R)
    (n o i j : Nat) (gs : List Gate) (x : R → Bank) (z : R → R → Bank)
    (hm : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2)
    (off : ∀ a ∈ S, execute n (⟨.and,[i,j]⟩::gs) (x a) o=false)
    (on : ∀ a ∈ S, ∀ b ∈ S, a≠b → execute n (⟨.and,[i,j]⟩::gs) (z a b) o=true)
    (raw : ∀ a ∈ S, ∀ b ∈ S, meet0 (x a) (x b) (z a b)) :
    (S.filter (fun a => x a i=false ∨ x a j=true)).card ≤ 2^(Cut.joins gs) := by
  classical
  set F := S.filter (fun a => x a i=false ∨ x a j=true)
  have mem (a : R) (ha:a∈F) := Finset.mem_filter.mp ha
  exact suffixCapacity F gs (n+1) o
    (fun a => step n ⟨.and,[i,j]⟩ (x a)) (fun a b => step n ⟨.and,[i,j]⟩ (z a b))
    hm (fun a ha => off a (mem a ha).1) (fun a ha b hb => on a (mem a ha).1 b (mem b hb).1)
    (fun a ha b hb => branchMeet _ _ _ _ _ _ (raw a (mem a ha).1 b (mem b hb).1) (mem a ha).2 (mem b hb).2)

end Branch
namespace Puncture
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.HeptadCover PEqualNP.GenericRejection
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem total : (quadrangles lines).card = 234 := by decide +kernel

theorem eight (C : Circuit) (hm : Monotone2 C) (ex : I) (v : Bool)
    (pos : ∀ p l : I, p∈lines l → p≠0 ∨ l≠ex → C.eval (incidenceInput {p} {l} ++ [v])=true)
    (neg : ∀ q∈quadrangles lines, C.eval (incidenceInput q (missLines lines q) ++ [v])=false) :
    8 ≤ Cut.joins C.gates := by
  classical
  have k := Branch.suffixCapacity (quadrangles lines) C.gates 27 C.output
    (fun q => rowB q v) (fun q r => joint q r v)
    (fun g hg => ⟨by simpa using (hm g hg).1,(hm g hg).2⟩)
    (fun q hq => (runBank C q (missLines lines q) v).symm.trans (neg q hq))
    (fun q hq r hr ne => allAccept C hm ex v pos hq hr ne)
    (fun q _ r _ => joint0 q r v)
  rw [total] at k
  by_contra! h
  have pow : 2^(Cut.joins C.gates) ≤ 2^7 := Nat.pow_le_pow_right (by decide) (by omega)
  omega
end Puncture
end PEqualNP.Outside.L_meta_17683
