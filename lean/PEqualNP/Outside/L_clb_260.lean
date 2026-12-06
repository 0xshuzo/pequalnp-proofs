import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_260_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

private def isNot : GateOp → Bool
  | GateOp.not => true
  | _ => false

private def evalG (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) w

private lemma evalG_nil (w : List Bool) : evalG [] w = w := rfl

private lemma evalG_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    evalG (g :: gs) w =
      evalG gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl

private lemma evalG_append (gs1 gs2 : List Gate) (w : List Bool) :
    evalG (gs1 ++ gs2) w = evalG gs2 (evalG gs1 w) := by
  simp [evalG, List.foldl_append]

private lemma evalG_length (gs : List Gate) (w : List Bool) :
    (evalG gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [evalG]
  | cons g gs ih =>
    rw [evalG_cons, ih]
    simp
    omega

private lemma getD_append_left {α : Type*} (l1 l2 : List α) (i : ℕ) (d : α) (h : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private lemma getD_append_right {α : Type*} (l1 l2 : List α) (i : ℕ) (d : α) (h : l1.length ≤ i) :
    (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

private lemma getD_ge_len {α : Type*} (l : List α) (i : ℕ) (d : α) (h : l.length ≤ i) :
    l.getD i d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

private lemma evalG_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (evalG gs w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [evalG_cons, ih _ (by simp; omega), getD_append_left _ _ _ _ h]

private def effInputs (g : Gate) : List ℕ :=
  match g.op with
  | GateOp.not => g.inputs.take 1
  | _ => g.inputs

private lemma eval_effInputs (g : Gate) (w : List Bool) :
    g.op.eval ((effInputs g).map fun i => w.getD i false) =
    g.op.eval (g.inputs.map fun i => w.getD i false) := by
  cases hop : g.op <;> simp [effInputs, hop]
  cases h : g.inputs with
  | nil => simp [GateOp.eval]
  | cons a tl => simp [GateOp.eval]

private def normGates (bound dead : ℕ) : List Gate → List Gate
  | [] => []
  | g :: gs =>
      { op := g.op, inputs := (effInputs g).map (fun i => if i < bound then i else dead) } ::
        normGates (bound + 1) dead gs

private lemma normGates_length (bound dead : ℕ) (gs : List Gate) :
    (normGates bound dead gs).length = gs.length := by
  induction gs generalizing bound with
  | nil => rfl
  | cons g gs ih => simp [normGates, ih]

private lemma normGates_fanInTwo (bound dead : ℕ) (gs : List Gate)
    (h : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ g ∈ normGates bound dead gs,
      g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      g.inputs.length ≤ (if isNot g.op then 1 else 2) := by
  induction gs generalizing bound with
  | nil => intro g hg; simp [normGates] at hg
  | cons g gs ih =>
    intro g' hg'
    simp only [normGates, List.mem_cons] at hg'
    rcases hg' with rfl | hmem
    · have hg := h g (by simp)
      refine ⟨hg.1, ?_⟩
      cases hop : g.op <;> simp [effInputs, isNot, hop]
      · exact hg.2
      · exact hg.2
      · exact hg.2
      · exact hg.2
    · exact ih (bound + 1) (fun x hx => h x (by simp [hx])) g' hmem

private lemma evalG_normGates (dead : ℕ) (gs : List Gate) (w : List Bool)
    (hdead : w.length + gs.length ≤ dead) :
    evalG (normGates w.length dead gs) w = evalG gs w := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [normGates, evalG_cons]
    have hbit :
        g.op.eval (((effInputs g).map (fun i => if i < w.length then i else dead)).map
          fun i => w.getD i false) =
        g.op.eval (g.inputs.map fun i => w.getD i false) := by
      rw [← eval_effInputs g w, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      dsimp only [Function.comp]
      split_ifs with hlt
      · rfl
      · rw [getD_ge_len w dead false (by simp at hdead; omega),
            getD_ge_len w i false (by omega)]
    rw [hbit]
    set w1 := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
    have hw1 : w1.length = w.length + 1 := by simp [w1]
    rw [← hw1]
    exact ih w1 (by simp at hdead; omega)

private def reads (gs : List Gate) (w : ℕ) : ℕ :=
  (gs.map (fun g => g.inputs.count w)).sum

private lemma reads_cons (g : Gate) (gs : List Gate) (w : ℕ) :
    reads (g :: gs) w = g.inputs.count w + reads gs w := rfl

private lemma normGates_reads_ge (bound dead : ℕ) (gs : List Gate) (w : ℕ)
    (hw1 : bound + gs.length - 1 ≤ w) (hw2 : w < dead) (hne : gs ≠ []) :
    reads (normGates bound dead gs) w = 0 := by
  induction gs generalizing bound with
  | nil => exact absurd rfl hne
  | cons g gs ih =>
    simp only [normGates, reads, List.map_cons, List.sum_cons]
    have h0 : ((effInputs g).map (fun i => if i < bound then i else dead)).count w = 0 := by
      rw [List.count_eq_zero]
      intro hmem
      simp only [List.mem_map] at hmem
      rcases hmem with ⟨a, _, ha⟩
      split_ifs at ha with hlt <;> simp at hw1 <;> omega
    cases gs with
    | nil => simp [normGates, h0]
    | cons g2 gs2 =>
      have h1 := ih (bound + 1) (by simp at hw1 ⊢; omega) (by simp)
      simp only [reads] at h1
      omega

private def shiftIdx (cut : ℕ) (i : ℕ) : ℕ :=
  if i < cut then i else i - 1

private def shiftGates (cut : ℕ) (gs : List Gate) : List Gate :=
  gs.map (fun g => { op := g.op, inputs := g.inputs.map (shiftIdx cut) })

private lemma shiftGates_length (cut : ℕ) (gs : List Gate) :
    (shiftGates cut gs).length = gs.length := by
  simp [shiftGates]

private lemma shiftGates_fanInTwo (cut : ℕ) (gs : List Gate)
    (h : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ g ∈ shiftGates cut gs,
      g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [shiftGates, List.mem_map] at hg
  rcases hg with ⟨g0, hg0, rfl⟩
  have := h g0 hg0
  exact ⟨this.1, by simpa using this.2⟩

private lemma getD_eraseIdx_shift (w : List Bool) (cut i : ℕ) (hne : i ≠ cut) :
    (w.eraseIdx cut).getD (shiftIdx cut i) false = w.getD i false := by
  unfold shiftIdx
  split_ifs with hlt
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eraseIdx_of_lt hlt]
  · have hge : cut ≤ i - 1 := by omega
    have h1 : i - 1 + 1 = i := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eraseIdx_of_ge hge, h1]

private lemma evalG_shiftGates (cut : ℕ) (gs : List Gate) (w : List Bool)
    (hcut : cut < w.length) (hno : reads gs cut = 0) :
    evalG (shiftGates cut gs) (w.eraseIdx cut) = (evalG gs w).eraseIdx cut := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [reads, List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at hno
    have hcnt0 : g.inputs.count cut = 0 := hno.1
    have hbit :
        g.op.eval ((g.inputs.map (shiftIdx cut)).map fun i => (w.eraseIdx cut).getD i false) =
        g.op.eval (g.inputs.map fun i => w.getD i false) := by
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro i hi
      have hne : i ≠ cut := by
        intro heq
        subst heq
        have hpos : 0 < g.inputs.count i := List.count_pos_iff.mpr hi
        omega
      exact getD_eraseIdx_shift w cut i hne
    simp only [shiftGates, List.map_cons, evalG_cons]
    rw [hbit]
    set b := g.op.eval (g.inputs.map fun i => w.getD i false)
    have her : (w ++ [b]).eraseIdx cut = w.eraseIdx cut ++ [b] :=
      List.eraseIdx_append_of_lt_length hcut [b]
    rw [← her]
    exact ih (w ++ [b]) (by simp; omega) hno.2

private lemma delete_unread_gate (C : Circuit) (n j : ℕ)
    (hfan : FanInTwo C)
    (hj : j < C.gates.length)
    (hout : n + j < C.output)
    (hno : reads C.gates (n + j) = 0) :
    ∃ C' : Circuit, FanInTwo C' ∧ C'.size = C.size - 1 ∧
      ∀ x : List Bool, x.length = n → C'.eval x = C.eval x := by
  set gs1 := C.gates.take j
  set gs2 := C.gates.drop (j + 1)
  have hsplit : C.gates = gs1 ++ C.gates[j] :: gs2 := by
    have h1 := List.take_append_drop j C.gates
    have h2 : C.gates.drop j = C.gates[j] :: C.gates.drop (j + 1) :=
      List.drop_eq_getElem_cons hj
    rw [h2] at h1
    exact h1.symm
  have hno2 : reads gs2 (n + j) = 0 := by
    have : reads C.gates (n + j) =
        reads gs1 (n + j) + (C.gates[j].inputs.count (n + j) + reads gs2 (n + j)) := by
      conv_lhs => rw [hsplit]
      simp [reads, List.map_append, List.sum_append]
    omega
  let C' : Circuit := { gates := gs1 ++ shiftGates (n + j) gs2, output := C.output - 1 }
  refine ⟨C', ?_, ?_, ?_⟩
  · intro g hg
    simp only [C', List.mem_append] at hg
    rcases hg with h1 | h2
    · exact hfan g (List.mem_of_mem_take h1)
    · exact shiftGates_fanInTwo (n + j) gs2 (fun x hx => hfan x (List.mem_of_mem_drop hx)) g h2
  · simp only [C', Circuit.size, List.length_append, shiftGates_length, gs1, gs2,
      List.length_take, List.length_drop]
    omega
  · intro x hx
    change (evalG (gs1 ++ shiftGates (n + j) gs2) x).getD (C.output - 1) false =
      (evalG C.gates x).getD C.output false
    rw [evalG_append]
    conv_rhs => rw [hsplit, evalG_append, evalG_cons]
    set w1 := evalG gs1 x
    have hw1 : w1.length = n + j := by
      simp [w1, evalG_length, hx, gs1, List.length_take]
      omega
    set b := C.gates[j].op.eval (C.gates[j].inputs.map fun i => w1.getD i false)
    have her : (w1 ++ [b]).eraseIdx (n + j) = w1 := by
      rw [← hw1]
      rw [List.eraseIdx_append_of_length_le (le_refl w1.length)]
      simp
    have hsim := evalG_shiftGates (n + j) gs2 (w1 ++ [b]) (by simp [hw1]) hno2
    rw [her] at hsim
    rw [hsim]
    have hne : C.output ≠ n + j := by omega
    have hsh : shiftIdx (n + j) C.output = C.output - 1 := by
      unfold shiftIdx; split_ifs <;> omega
    rw [← hsh]
    exact getD_eraseIdx_shift (evalG gs2 (w1 ++ [b])) (n + j) C.output hne

private lemma sum_count_le_length (l : List ℕ) (S : Finset ℕ) :
    S.sum (fun w => l.count w) ≤ l.length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.count_cons, Finset.sum_add_distrib, List.length_cons]
    have h1 : S.sum (fun w => if a == w then 1 else 0) ≤ 1 := by
      by_cases ha : a ∈ S
      · have heq : S.sum (fun w => if a == w then 1 else 0) = 1 := by
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hba; simp [beq_iff_eq, Ne.symm hba]
          · intro hna; exact absurd ha hna
        omega
      · have heq : S.sum (fun w => if a == w then 1 else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro b hb
          have : a ≠ b := fun h => ha (h ▸ hb)
          simp [beq_iff_eq, this]
        omega
    omega

private lemma sum_reads_le (gs : List Gate) (S : Finset ℕ) :
    S.sum (fun w => reads gs w) ≤ (gs.map (fun g => g.inputs.length)).sum := by
  induction gs with
  | nil => simp [reads]
  | cons g gs ih =>
    have hstep : S.sum (fun w => reads (g :: gs) w) =
        S.sum (fun w => g.inputs.count w) + S.sum (fun w => reads gs w) := by
      simp [reads, Finset.sum_add_distrib]
    rw [hstep, List.map_cons, List.sum_cons]
    have h1 := sum_count_le_length g.inputs S
    omega

private lemma sum_inputs_le_two_sub_not (gs : List Gate)
    (h : ∀ g ∈ gs, g.inputs.length ≤ (if isNot g.op then 1 else 2)) :
    (gs.map (fun g => g.inputs.length)).sum +
      (gs.filter (fun g => isNot g.op)).length ≤ 2 * gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have hg := h g (by simp)
    have htl := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons]
    cases hnot : isNot g.op
    · simp only [hnot, Bool.false_eq_true, ↓reduceIte] at hg ⊢; omega
    · simp only [hnot, ↓reduceIte, List.length_cons] at hg ⊢; omega

private lemma unread_evalG_eq (gs : List Gate) (w1 w2 : List Bool) (w0 : ℕ)
    (hlen : w1.length = w2.length)
    (hagree : ∀ i, i ≠ w0 → w1.getD i false = w2.getD i false)
    (hno : reads gs w0 = 0) :
    ∀ i, i ≠ w0 → (evalG gs w1).getD i false = (evalG gs w2).getD i false := by
  induction gs generalizing w1 w2 with
  | nil => exact hagree
  | cons g gs ih =>
    simp only [reads, List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at hno
    have hbit :
        g.op.eval (g.inputs.map fun i => w1.getD i false) =
        g.op.eval (g.inputs.map fun i => w2.getD i false) := by
      congr 1
      apply List.map_congr_left
      intro i hi
      have hne : i ≠ w0 := by
        intro heq; subst heq
        have := List.count_pos_iff.mpr hi
        omega
      exact hagree i hne
    rw [evalG_cons, evalG_cons, hbit]
    set b := g.op.eval (g.inputs.map fun i => w2.getD i false)
    apply ih (w1 ++ [b]) (w2 ++ [b]) (by simp [hlen]) _ hno.2
    intro i hi
    by_cases hlt : i < w1.length
    · rw [getD_append_left w1 [b] i false hlt,
          getD_append_left w2 [b] i false (by omega)]
      exact hagree i hi
    · rw [getD_append_right w1 [b] i false (by omega),
          getD_append_right w2 [b] i false (by omega), hlen]

private lemma gateOp_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (l1 l2 : List Bool) (hl : l1.length = l2.length)
    (hle : ∀ k, l1.getD k false ≤ l2.getD k false) :
    op.eval l1 ≤ op.eval l2 := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, Bool.le_iff_imp, List.all_eq_true, id_eq]
    intro h1 b hb
    rcases List.mem_iff_getElem.mp hb with ⟨k, hk, rfl⟩
    have hle_k := hle k
    have h1k : l1.getD k false = true := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact h1 l1[k] (List.getElem_mem _)
    have h2k : l2.getD k false = l2[k] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
    rw [h1k, h2k] at hle_k
    cases h2 : l2[k]
    · rw [h2] at hle_k; exact absurd hle_k (by decide)
    · rfl
  · simp only [GateOp.eval, Bool.le_iff_imp, List.any_eq_true, id_eq]
    rintro ⟨b, hb, rfl⟩
    rcases List.mem_iff_getElem.mp hb with ⟨k, hk, hget⟩
    refine ⟨l2[k]'(by omega), List.getElem_mem _, ?_⟩
    have hle_k := hle k
    have h1k : l1.getD k false = true := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      simpa using hget
    have h2k : l2.getD k false = l2[k]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [h1k, h2k] at hle_k
    cases h2 : l2[k]'(by omega)
    · rw [h2] at hle_k; exact absurd hle_k (by decide)
    · rfl

private lemma evalG_mono (gs : List Gate)
    (hno : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length)
    (hle : ∀ i, w1.getD i false ≤ w2.getD i false) :
    ∀ i, (evalG gs w1).getD i false ≤ (evalG gs w2).getD i false := by
  induction gs generalizing w1 w2 with
  | nil => exact hle
  | cons g gs ih =>
    have hg := hno g (by simp)
    have hbit :
        g.op.eval (g.inputs.map fun i => w1.getD i false) ≤
        g.op.eval (g.inputs.map fun i => w2.getD i false) := by
      apply gateOp_mono g.op hg _ _ (by simp)
      intro k
      by_cases hk : k < g.inputs.length
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]
        exact hle g.inputs[k]
      · rw [getD_ge_len _ k false (by simp; omega), getD_ge_len _ k false (by simp; omega)]
    rw [evalG_cons, evalG_cons]
    apply ih (fun x hx => hno x (by simp [hx])) _ _ (by simp [hlen])
    intro i
    by_cases hlt : i < w1.length
    · rw [getD_append_left _ _ i false hlt, getD_append_left _ _ i false (by omega)]
      exact hle i
    · rw [getD_append_right _ _ i false (by omega),
          getD_append_right _ _ i false (by omega), hlen]
      by_cases heq : i - w2.length = 0
      · rw [heq]; exact hbit
      · rw [getD_ge_len _ (i - w2.length) false (by simp; omega),
            getD_ge_len _ (i - w2.length) false (by simp; omega)]

private def polRel (p : Bool) (a b : Bool) : Prop :=
  if p then a ≤ b else b ≤ a

private lemma polRel_refl (p : Bool) (a : Bool) : polRel p a a := by
  cases p <;> simp [polRel]

private lemma polRel_not (p : Bool) (a b : Bool) (h : polRel p a b) :
    polRel (!p) (!a) (!b) := by
  cases p <;> cases a <;> cases b <;> simp [polRel] at h ⊢
  · exact absurd h (by decide)
  · exact absurd h (by decide)

private lemma polRel_gateOp (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (p : Bool) (l1 l2 : List Bool) (hl : l1.length = l2.length)
    (h : ∀ k, polRel p (l1.getD k false) (l2.getD k false)) :
    polRel p (op.eval l1) (op.eval l2) := by
  cases p
  · simp only [polRel, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact gateOp_mono op hop l2 l1 hl.symm h
  · simp only [polRel, ↓reduceIte] at h ⊢
    exact gateOp_mono op hop l1 l2 hl h

private lemma evalG_readOnce_step :
    ∀ (gs : List Gate) (N out u : ℕ) (p : Bool),
      (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
        g.inputs.length ≤ (if isNot g.op then 1 else 2)) →
      (∀ w, w < N + gs.length → reads gs w ≤ 1) →
      (gs ≠ [] → u < out ∧ N + gs.length - 1 = out) →
      ∃ pFin : Bool,
        ∀ (wf wt : List Bool), wf.length = N → wt.length = N →
          (∀ i, i ≠ u → (1 ≤ reads gs i ∨ i = out) → wf.getD i false = wt.getD i false) →
          polRel p (wf.getD u false) (wt.getD u false) →
          polRel pFin ((evalG gs wf).getD out false) ((evalG gs wt).getD out false) := by
  intro gs
  induction gs with
  | nil =>
    intro N out u p _ _ _
    refine ⟨p, fun wf wt _ _ hagree hpol => ?_⟩
    by_cases heq : out = u
    · rw [heq]; exact hpol
    · rw [evalG_nil, evalG_nil, hagree out heq (Or.inr rfl)]
      exact polRel_refl p _
  | cons g gs ih =>
    intro N out u p hfan hro hout
    have ⟨hu_lt_out, hout_eq⟩ := hout (by simp)
    have hg := hfan g (by simp)
    have hfan_tl : ∀ g' ∈ gs, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
        g'.inputs.length ≤ (if isNot g'.op then 1 else 2) :=
      fun g' hg' => hfan g' (by simp [hg'])
    have hro_tl : ∀ w, w < (N + 1) + gs.length → reads gs w ≤ 1 := by
      intro w hw
      have h1 := hro w (by simp; omega)
      rw [reads_cons] at h1
      omega
    by_cases hmem : u ∈ g.inputs ∧ u < N
    · rcases hmem with ⟨hu_in, hu_lt⟩
      have hcnt_pos : 1 ≤ g.inputs.count u := List.count_pos_iff.mpr hu_in
      have hro_u := hro u (by simp; omega)
      rw [reads_cons] at hro_u
      have hreads_tl_u : reads gs u = 0 := by omega
      let p' : Bool := if isNot g.op then !p else p
      have hout_tl : gs ≠ [] → N < out ∧ (N + 1) + gs.length - 1 = out := by
        intro hne
        have hpos : 0 < gs.length := List.length_pos_of_ne_nil hne
        simp only [List.length_cons] at hout_eq
        omega
      rcases ih (N + 1) out N p' hfan_tl hro_tl hout_tl with ⟨pFin, hpFin⟩
      refine ⟨pFin, fun wf wt hwf hwt hagree hpol => ?_⟩
      rw [evalG_cons, evalG_cons]
      set bf := g.op.eval (g.inputs.map fun i => wf.getD i false)
      set bt := g.op.eval (g.inputs.map fun i => wt.getD i false)
      have hpol_b : polRel p' bf bt := by
        have hop_mem := hg.1
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop_mem
        rcases hop_mem with hop | hop | hop
        · have hp' : p' = p := by simp [p', isNot, hop]
          rw [hp']
          apply polRel_gateOp g.op (Or.inl hop) p _ _ (by simp)
          intro k
          by_cases hk : k < g.inputs.length
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]
            by_cases hiu : g.inputs[k] = u
            · rw [hiu]; exact hpol
            · have hr : 1 ≤ reads (g :: gs) g.inputs[k] := by
                simp only [reads, List.map_cons, List.sum_cons]
                have := List.count_pos_iff.mpr (List.getElem_mem hk)
                omega
              have heq := hagree g.inputs[k] hiu (Or.inl hr)
              simp only [List.getD_eq_getElem?_getD] at heq
              rw [heq]
              exact polRel_refl p _
          · rw [getD_ge_len _ k false (by simp; omega), getD_ge_len _ k false (by simp; omega)]
            exact polRel_refl p _
        · have hp' : p' = p := by simp [p', isNot, hop]
          rw [hp']
          apply polRel_gateOp g.op (Or.inr hop) p _ _ (by simp)
          intro k
          by_cases hk : k < g.inputs.length
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]
            by_cases hiu : g.inputs[k] = u
            · rw [hiu]; exact hpol
            · have hr : 1 ≤ reads (g :: gs) g.inputs[k] := by
                simp only [reads, List.map_cons, List.sum_cons]
                have := List.count_pos_iff.mpr (List.getElem_mem hk)
                omega
              have heq := hagree g.inputs[k] hiu (Or.inl hr)
              simp only [List.getD_eq_getElem?_getD] at heq
              rw [heq]
              exact polRel_refl p _
          · rw [getD_ge_len _ k false (by simp; omega), getD_ge_len _ k false (by simp; omega)]
            exact polRel_refl p _
        · have hp' : p' = !p := by simp [p', isNot, hop]
          have hlen1 : g.inputs.length ≤ 1 := by simpa [isNot, hop] using hg.2
          have hgin : g.inputs = [u] := by
            cases hgl : g.inputs with
            | nil => simp [hgl] at hu_in
            | cons a tl =>
              cases tl with
              | nil =>
                simp [hgl] at hu_in
                subst hu_in; rfl
              | cons b tl2 => simp [hgl] at hlen1
          rw [hp']
          simp only [bf, bt, hop, hgin, List.map_cons, List.map_nil, GateOp.eval, List.headD_cons]
          exact polRel_not p _ _ hpol
      apply hpFin (wf ++ [bf]) (wt ++ [bt]) (by simp [hwf]) (by simp [hwt])
      · intro i hi hneed
        have hiu : i ≠ u := by
          intro heq; subst heq
          rcases hneed with h1 | h2
          · omega
          · omega
        by_cases hlt : i < N
        · rw [getD_append_left wf [bf] i false (by omega),
              getD_append_left wt [bt] i false (by omega)]
          apply hagree i hiu
          rcases hneed with h1 | h2
          · left; rw [reads_cons]; omega
          · exact Or.inr h2
        · rw [getD_ge_len (wf ++ [bf]) i false (by simp [hwf]; omega),
              getD_ge_len (wt ++ [bt]) i false (by simp [hwt]; omega)]
      · rw [getD_append_right wf [bf] N false (by omega),
            getD_append_right wt [bt] N false (by omega)]
        simpa [hwf, hwt] using hpol_b
    · have hout_tl : gs ≠ [] → u < out ∧ (N + 1) + gs.length - 1 = out := by
        intro hne
        simp only [List.length_cons] at hout_eq
        exact ⟨hu_lt_out, by omega⟩
      rcases ih (N + 1) out u p hfan_tl hro_tl hout_tl with ⟨pFin, hpFin⟩
      refine ⟨pFin, fun wf wt hwf hwt hagree hpol => ?_⟩
      rw [evalG_cons, evalG_cons]
      have hbit :
          g.op.eval (g.inputs.map fun i => wf.getD i false) =
          g.op.eval (g.inputs.map fun i => wt.getD i false) := by
        congr 1
        apply List.map_congr_left
        intro i hi
        by_cases hiu : i = u
        · subst hiu
          have hge : N ≤ i := by
            by_contra hlt
            push Not at hlt
            exact hmem ⟨hi, hlt⟩
          rw [getD_ge_len wf i false (by omega), getD_ge_len wt i false (by omega)]
        · have hr : 1 ≤ reads (g :: gs) i := by
            simp only [reads, List.map_cons, List.sum_cons]
            have := List.count_pos_iff.mpr hi
            omega
          exact hagree i hiu (Or.inl hr)
      rw [hbit]
      set b := g.op.eval (g.inputs.map fun i => wt.getD i false)
      apply hpFin (wf ++ [b]) (wt ++ [b]) (by simp [hwf]) (by simp [hwt])
      · intro i hi hneed
        by_cases hlt : i < N
        · rw [getD_append_left wf [b] i false (by omega),
              getD_append_left wt [b] i false (by omega)]
          apply hagree i hi
          rcases hneed with h1 | h2
          · left; rw [reads_cons]; omega
          · exact Or.inr h2
        · rw [getD_append_right wf [b] i false (by omega),
              getD_append_right wt [b] i false (by omega), hwf, hwt]
      · by_cases hlt : u < N
        · rw [getD_append_left wf [b] u false (by omega),
              getD_append_left wt [b] u false (by omega)]
          exact hpol
        · rw [getD_append_right wf [b] u false (by omega),
              getD_append_right wt [b] u false (by omega), hwf, hwt]
          exact polRel_refl p _

private lemma oneEach_length (u v : Fin 5) : (oneEach u v).length = 10 := by
  simp [oneEach]

private lemma oneEach_getD (u v : Fin 5) (i : ℕ) :
    (oneEach u v).getD i false =
      if i < 5 then decide (i = u.val)
      else if i < 10 then decide (i = 5 + v.val)
      else false := by
  unfold oneEach
  by_cases h1 : i < 5
  · rw [getD_append_left _ _ i false (by simp; omega)]
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [h1, Fin.ext_iff]
  · by_cases h2 : i < 10
    · rw [getD_append_right _ _ i false (by simp; omega)]
      simp only [List.length_ofFn]
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      have hsub : i - 5 < 5 := by omega
      simp only [hsub, ↓reduceDIte, Option.getD_some, h1, h2, ↓reduceIte]
      by_cases heq : i = 5 + v.val
      · simp [heq]
      · have hne : (⟨i - 5, hsub⟩ : Fin 5) ≠ v := by
          intro h; apply heq; have := congrArg Fin.val h; dsimp at this; omega
        simp [hne, heq]
    · rw [getD_ge_len _ i false (by simp; omega)]
      simp [h1, h2]

private lemma list_set_getD (l : List Bool) (w0 : ℕ) (b : Bool) (i : ℕ) (hw : w0 < l.length) :
    (l.set w0 b).getD i false = if i = w0 then b else l.getD i false := by
  by_cases hi : i = w0
  · subst hi
    simp only [↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_set_self hw, Option.getD_some]
  · simp only [hi, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hi)]

private lemma unread_rows_equal (C : Circuit) (u1 u2 v : Fin 5)
    (hout : 10 ≤ C.output)
    (h1 : reads C.gates u1.val = 0) (h2 : reads C.gates u2.val = 0) :
    C.eval (oneEach u1 v) = C.eval (oneEach u2 v) := by
  set x1 := oneEach u1 v
  set x2 := oneEach u2 v
  set xm := x1.set u1.val false
  have hx1 : x1.length = 10 := oneEach_length u1 v
  have hx2 : x2.length = 10 := oneEach_length u2 v
  have hxm : xm.length = 10 := by simp [xm, hx1]
  have e1 : C.eval x1 = C.eval xm := by
    apply unread_evalG_eq C.gates x1 xm u1.val (by omega) _ h1 C.output (by omega)
    intro i hi
    rw [list_set_getD x1 u1.val false i (by omega)]
    simp [hi]
  have e2 : C.eval xm = C.eval x2 := by
    apply unread_evalG_eq C.gates xm x2 u2.val (by omega) _ h2 C.output (by omega)
    intro i hi
    rw [list_set_getD x1 u1.val false i (by omega)]
    by_cases hiu1 : i = u1.val
    · subst hiu1
      simp only [↓reduceIte]
      rw [oneEach_getD]
      simp only [u1.isLt, ↓reduceIte]
      exact (decide_eq_false hi).symm
    · simp only [hiu1, ↓reduceIte, x1, x2, oneEach_getD]
      split_ifs with c1 c2
      · simp [hi]
      · rfl
      · rfl
  exact e1.trans e2

private lemma unread_cols_equal (C : Circuit) (u v1 v2 : Fin 5)
    (hout : 10 ≤ C.output)
    (h1 : reads C.gates (5 + v1.val) = 0) (h2 : reads C.gates (5 + v2.val) = 0) :
    C.eval (oneEach u v1) = C.eval (oneEach u v2) := by
  set x1 := oneEach u v1
  set x2 := oneEach u v2
  set xm := x1.set (5 + v1.val) false
  have hx1 : x1.length = 10 := oneEach_length u v1
  have hx2 : x2.length = 10 := oneEach_length u v2
  have hxm : xm.length = 10 := by simp [xm, hx1]
  have e1 : C.eval x1 = C.eval xm := by
    apply unread_evalG_eq C.gates x1 xm (5 + v1.val) (by omega) _ h1 C.output (by omega)
    intro i hi
    rw [list_set_getD x1 (5 + v1.val) false i (by omega)]
    simp [hi]
  have e2 : C.eval xm = C.eval x2 := by
    apply unread_evalG_eq C.gates xm x2 (5 + v2.val) (by omega) _ h2 C.output (by omega)
    intro i hi
    rw [list_set_getD x1 (5 + v1.val) false i (by omega)]
    by_cases hiv1 : i = 5 + v1.val
    · subst hiv1
      simp only [↓reduceIte]
      rw [oneEach_getD]
      have hnot5 : ¬ (5 + v1.val < 5) := by omega
      have hlt10 : 5 + v1.val < 10 := by omega
      simp only [hnot5, hlt10, ↓reduceIte]
      exact (decide_eq_false hi).symm
    · simp only [hiv1, ↓reduceIte, x1, x2, oneEach_getD]
      split_ifs with c1 c2
      · rfl
      · simp [hi]
      · rfl
  exact e1.trans e2

private lemma mono_col_read (C : Circuit) (u v1 v2 : Fin 5)
    (hout : 10 ≤ C.output)
    (hno : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or)
    (htrue : C.eval (oneEach u v1) = true)
    (hfalse : C.eval (oneEach u v2) = false) :
    1 ≤ reads C.gates (5 + v1.val) := by
  by_contra hlt
  have h0 : reads C.gates (5 + v1.val) = 0 := by omega
  set x1 := oneEach u v1
  set x2 := oneEach u v2
  set xm := x1.set (5 + v1.val) false
  have hx1 : x1.length = 10 := oneEach_length u v1
  have hx2 : x2.length = 10 := oneEach_length u v2
  have hxm : xm.length = 10 := by simp [xm, hx1]
  have heq : C.eval x1 = C.eval xm := by
    apply unread_evalG_eq C.gates x1 xm (5 + v1.val) (by omega) _ h0 C.output (by omega)
    intro i hi
    rw [list_set_getD x1 (5 + v1.val) false i (by omega)]
    simp [hi]
  have hle : C.eval xm ≤ C.eval x2 := by
    apply evalG_mono C.gates hno xm x2 (by omega)
    intro i
    rw [list_set_getD x1 (5 + v1.val) false i (by omega)]
    by_cases hi : i = 5 + v1.val
    · simp [hi]
    · simp only [hi, ↓reduceIte, x1, x2, oneEach_getD]
      split_ifs with c1 c2
      · exact le_refl _
      · simp
      · exact le_refl _
  rw [← heq, htrue, hfalse] at hle
  exact absurd hle (by decide)

private lemma eq_of_sum_eq_card {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ)
    (hge : ∀ a ∈ S, 1 ≤ f a) (hsum : S.sum f = S.card) :
    ∀ a ∈ S, f a = 1 := by
  intro a ha
  by_contra hne
  have h2 : 2 ≤ f a := by have := hge a ha; omega
  have hsplit : f a + (S.erase a).sum f = S.sum f := Finset.add_sum_erase S f ha
  have hrest : (S.erase a).card ≤ (S.erase a).sum f := by
    calc (S.erase a).card = (S.erase a).sum (fun _ => 1) := by simp
      _ ≤ (S.erase a).sum f := Finset.sum_le_sum (fun x hx => hge x (Finset.mem_of_mem_erase hx))
  have hcard : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one ha
  omega

theorem rep_size_ge_of_block (A : Fin 5 → Fin 5 → Bool) (k : ℕ) (hk1 : k = 1 ∨ k = 2)
    (u_pos u_neg : Fin 5)
    (hpos : ∀ v : Fin 5, A u_pos v = decide (v.val < k))
    (hneg : ∀ v : Fin 5, A u_neg v = decide (k ≤ v.val))
    (hrows : ∀ S : Finset (Fin 5), 3 ≤ S.card →
      ∃ u1 ∈ S, ∃ u2 ∈ S, ∃ v : Fin 5, A u1 v ≠ A u2 v) :
    ∀ C : Circuit, FanInTwo C → Represents A C → 4 + k ≤ C.size := by
  classical
  by_contra hnot
  push Not at hnot
  have hex : ∃ m : ℕ, ∃ C : Circuit, FanInTwo C ∧ Represents A C ∧ C.size = m := by
    rcases hnot with ⟨C, hfan, hrep, _⟩
    exact ⟨C.size, C, hfan, hrep, rfl⟩
  set m := Nat.find hex
  have hm_lt : m < 4 + k := by
    rcases hnot with ⟨C, hfan, hrep, hsz⟩
    exact lt_of_le_of_lt (Nat.find_min' hex ⟨C, hfan, hrep, rfl⟩) hsz
  have hm_min : ∀ C : Circuit, FanInTwo C → Represents A C → m ≤ C.size :=
    fun C hfan hrep => Nat.find_min' hex ⟨C, hfan, hrep, rfl⟩
  rcases Nat.find_spec hex with ⟨C0, hfan0, hrep0, hsz0⟩
  have hC0_len : C0.gates.length = m := hsz0
  have hkv : k < 5 := by omega
  let v0 : Fin 5 := ⟨0, by omega⟩
  let vk : Fin 5 := ⟨k, hkv⟩
  let dead := 10 + m
  let C : Circuit := { gates := normGates 10 dead C0.gates, output := C0.output }
  have hC_sz : C.size = m := by simp [C, Circuit.size, normGates_length, hC0_len]
  have hC_len : C.gates.length = m := hC_sz
  have hC_fan_str : ∀ g ∈ C.gates,
      g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      g.inputs.length ≤ (if isNot g.op then 1 else 2) :=
    normGates_fanInTwo 10 dead C0.gates hfan0
  have hC_fan : FanInTwo C := by
    intro g hg
    have h1 := hC_fan_str g hg
    refine ⟨h1.1, ?_⟩
    cases hnot : isNot g.op <;> simp [hnot] at h1 <;> omega
  have hC_rep : Represents A C := by
    intro u v
    change (evalG (normGates 10 dead C0.gates) (oneEach u v)).getD C0.output false = A u v
    have hlen : (oneEach u v).length = 10 := oneEach_length u v
    rw [← hlen, evalG_normGates dead C0.gates (oneEach u v) (by omega)]
    exact hrep0 u v
  have hno0 : ∀ o : ℕ, ¬ Represents A { gates := [], output := o } := by
    intro o ho
    have hp0 := ho u_pos v0
    have hpk := ho u_pos vk
    have hn0 := ho u_neg v0
    have hnk := ho u_neg vk
    rw [hpos v0] at hp0; rw [hpos vk] at hpk; rw [hneg v0] at hn0; rw [hneg vk] at hnk
    have h0k : 0 < k := by omega
    have hp0' : (oneEach u_pos v0).getD o false = true := by
      simpa [Circuit.eval, Circuit.wires, v0, h0k] using hp0
    have hpk' : (oneEach u_pos vk).getD o false = false := by
      have : ¬ (k < k) := Nat.lt_irrefl k
      simpa [Circuit.eval, Circuit.wires, vk, this] using hpk
    have hn0' : (oneEach u_neg v0).getD o false = false := by
      have : ¬ (k ≤ 0) := by omega
      simpa [Circuit.eval, Circuit.wires, v0, this] using hn0
    have hnk' : (oneEach u_neg vk).getD o false = true := by
      have : k ≤ k := le_refl k
      simpa [Circuit.eval, Circuit.wires, vk, this] using hnk
    rw [oneEach_getD] at hp0' hpk' hn0' hnk'
    split_ifs at hp0' hpk' hn0' hnk' with c1 c2
    · simp at hp0' hpk'; exact hpk' hp0'
    · simp at hp0' hn0'; exact hn0' hp0'
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    have hnil : C.gates = [] := List.eq_nil_of_length_eq_zero (by omega)
    apply hno0 C.output
    intro u v
    have h1 := hC_rep u v
    simpa [Circuit.eval, Circuit.wires, hnil] using h1
  have hout_ge : 10 ≤ C.output := by
    by_contra hlt
    push Not at hlt
    apply hno0 C.output
    intro u v
    have h1 := hC_rep u v
    change (evalG C.gates (oneEach u v)).getD C.output false = A u v at h1
    rw [evalG_getD_lt C.gates (oneEach u v) C.output (by rw [oneEach_length]; exact hlt)] at h1
    simpa [Circuit.eval, Circuit.wires] using h1
  have hout_lt : C.output < 10 + m := by
    by_contra hge
    push Not at hge
    apply hno0 10
    intro u v
    have h1 := hC_rep u v
    change (evalG C.gates (oneEach u v)).getD C.output false = A u v at h1
    rw [getD_ge_len _ C.output false (by rw [evalG_length, oneEach_length, hC_len]; omega)] at h1
    change (oneEach u v).getD 10 false = A u v
    rw [getD_ge_len (oneEach u v) 10 false (by rw [oneEach_length])]
    exact h1
  have hout_eq : C.output = 10 + m - 1 := by
    by_contra hne
    have hlt : C.output < 10 + m - 1 := by omega
    let t := C.output - 10 + 1
    let C' : Circuit := { gates := C.gates.take t, output := C.output }
    have hsz' : C'.size = t := by simp [C', Circuit.size, List.length_take, hC_len]; omega
    have hfan' : FanInTwo C' := fun g hg => hC_fan g (List.mem_of_mem_take hg)
    have hrep' : Represents A C' := by
      intro u v
      have h1 := hC_rep u v
      change (evalG C.gates (oneEach u v)).getD C.output false = A u v at h1
      have hsp : C.gates = C.gates.take t ++ C.gates.drop t := (List.take_append_drop t C.gates).symm
      rw [hsp, evalG_append] at h1
      rw [evalG_getD_lt _ _ C.output (by rw [evalG_length, oneEach_length, List.length_take, hC_len]; omega)] at h1
      exact h1
    have hmin := hm_min C' hfan' hrep'
    omega
  have hgate_read : ∀ j, j < m - 1 → 1 ≤ reads C.gates (10 + j) := by
    intro j hj
    by_contra hlt
    have h0 : reads C.gates (10 + j) = 0 := by omega
    rcases delete_unread_gate C 10 j hC_fan (by omega) (by omega) h0 with ⟨C', hfan', hsz', hev'⟩
    have hrep' : Represents A C' := fun u v => (hev' (oneEach u v) (oneEach_length u v)).trans (hC_rep u v)
    have hmin := hm_min C' hfan' hrep'
    omega
  have hlast_read : reads C.gates (10 + m - 1) = 0 := by
    have hne0 : C0.gates ≠ [] := by
      intro hnil
      rw [hnil] at hC0_len
      simp at hC0_len
      omega
    exact normGates_reads_ge 10 dead C0.gates (10 + m - 1) (by omega) (by omega) hne0
  let numNot := (C.gates.filter (fun g => isNot g.op)).length
  let R := (Finset.range 5).filter (fun w => 1 ≤ reads C.gates w)
  let K := (Finset.range 5).filter (fun v => 1 ≤ reads C.gates (5 + v))
  have hsum_all : (Finset.range (10 + m - 1)).sum (fun w => reads C.gates w) + numNot ≤ 2 * m := by
    have h1 := sum_reads_le C.gates (Finset.range (10 + m - 1))
    have h2 := sum_inputs_le_two_sub_not C.gates (fun g hg => (hC_fan_str g hg).2)
    omega
  have hsplit_range :
      (Finset.range (10 + m - 1)).sum (fun w => reads C.gates w) =
      (Finset.range 5).sum (fun w => reads C.gates w) +
      (Finset.range 5).sum (fun v => reads C.gates (5 + v)) +
      (Finset.range (m - 1)).sum (fun j => reads C.gates (10 + j)) := by
    have h1 : 10 + m - 1 = 5 + 5 + (m - 1) := by omega
    rw [h1, Finset.sum_range_add, Finset.sum_range_add]
  have hR_le : R.card ≤ (Finset.range 5).sum (fun w => reads C.gates w) := by
    calc R.card = R.sum (fun _ => 1) := by simp
      _ ≤ R.sum (fun w => reads C.gates w) := Finset.sum_le_sum (fun w hw => (Finset.mem_filter.mp hw).2)
      _ ≤ (Finset.range 5).sum (fun w => reads C.gates w) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hK_le : K.card ≤ (Finset.range 5).sum (fun v => reads C.gates (5 + v)) := by
    calc K.card = K.sum (fun _ => 1) := by simp
      _ ≤ K.sum (fun v => reads C.gates (5 + v)) := Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2)
      _ ≤ (Finset.range 5).sum (fun v => reads C.gates (5 + v)) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hG_le : m - 1 ≤ (Finset.range (m - 1)).sum (fun j => reads C.gates (10 + j)) := by
    calc m - 1 = (Finset.range (m - 1)).sum (fun _ => 1) := by simp
      _ ≤ (Finset.range (m - 1)).sum (fun j => reads C.gates (10 + j)) :=
          Finset.sum_le_sum (fun j hj => hgate_read j (Finset.mem_range.mp hj))
  have hR_ge3 : 3 ≤ R.card := by
    by_contra hlt3
    let U : Finset (Fin 5) := Finset.univ.filter (fun u : Fin 5 => reads C.gates u.val = 0)
    have hU_card : 3 ≤ U.card := by
      have hbij : (Finset.univ.filter (fun u : Fin 5 => 1 ≤ reads C.gates u.val)).card = R.card := by
        apply Finset.card_bij (fun (u : Fin 5) _ => u.val)
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr u.isLt, hu⟩
        · intro a _ b _ hab; exact Fin.ext hab
        · intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hw5, hwr⟩
          exact ⟨⟨w, Finset.mem_range.mp hw5⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwr⟩, rfl⟩
      have hpart :
          U.card + (Finset.univ.filter (fun u : Fin 5 => ¬ reads C.gates u.val = 0)).card = 5 := by
        simpa [U] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5)))
          (p := fun u : Fin 5 => reads C.gates u.val = 0)
      have heqf : Finset.univ.filter (fun u : Fin 5 => ¬ reads C.gates u.val = 0) =
          Finset.univ.filter (fun u : Fin 5 => 1 ≤ reads C.gates u.val) := by
        ext u; simp; omega
      rw [heqf, hbij] at hpart
      omega
    rcases hrows U hU_card with ⟨u1, hu1, u2, hu2, v, hne⟩
    have hr1 : reads C.gates u1.val = 0 := (Finset.mem_filter.mp hu1).2
    have hr2 : reads C.gates u2.val = 0 := (Finset.mem_filter.mp hu2).2
    have heq := unread_rows_equal C u1 u2 v hout_ge hr1 hr2
    rw [hC_rep u1 v, hC_rep u2 v] at heq
    exact hne heq
  by_cases hnot0 : numNot = 0
  · have hno_not : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or := by
      intro g hg
      have hmem := (hC_fan g hg).1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr h2
      · exfalso
        have hlen_pos : 0 < (C.gates.filter (fun g => isNot g.op)).length := by
          apply List.length_pos_of_mem
          exact List.mem_filter.mpr ⟨hg, by simp [isNot, h3]⟩
        omega
    have hK5 : K.card = 5 := by
      have hsub : Finset.range 5 ⊆ K := by
        intro v hv
        have hv5 : v < 5 := Finset.mem_range.mp hv
        apply Finset.mem_filter.mpr
        refine ⟨hv, ?_⟩
        by_cases hvk : v < k
        · exact mono_col_read C u_pos ⟨v, hv5⟩ vk hout_ge hno_not
            (by rw [hC_rep, hpos]; simpa using hvk)
            (by rw [hC_rep, hpos]; simp [vk])
        · exact mono_col_read C u_neg ⟨v, hv5⟩ v0 hout_ge hno_not
            (by rw [hC_rep, hneg]; simp; omega)
            (by rw [hC_rep, hneg]; simp [v0]; omega)
      have hle5 : K.card ≤ 5 := by
        calc K.card ≤ (Finset.range 5).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = 5 := by simp
      have hge5 : 5 ≤ K.card := by
        calc 5 = (Finset.range 5).card := by simp
          _ ≤ K.card := Finset.card_le_card hsub
      omega
    omega
  · have hnot1 : 1 ≤ numNot := by omega
    have hv_in_K : ∀ v, v < k → v ∈ K := by
      intro v hvk
      by_contra hnv
      have hrv : reads C.gates (5 + v) = 0 := by
        by_contra hpos_r
        exact hnv (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩)
      have hbig : ∀ w, k ≤ w → w < 5 → w ∈ K := by
        intro w hwk hw5
        by_contra hnw
        have hrw : reads C.gates (5 + w) = 0 := by
          by_contra hpos_r
          exact hnw (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw5, by omega⟩)
        have heq := unread_cols_equal C u_pos ⟨v, by omega⟩ ⟨w, hw5⟩ hout_ge hrv hrw
        rw [hC_rep, hC_rep, hpos, hpos] at heq
        have h1 : decide (v < k) = true := by simp [hvk]
        have h2 : decide (w < k) = false := by simp; omega
        simp [h1, h2] at heq
      have hsub : (Finset.Ico k 5) ⊆ K := by
        intro w hw
        rcases Finset.mem_Ico.mp hw with ⟨hw1, hw2⟩
        exact hbig w hw1 hw2
      have hK_ge : 5 - k ≤ K.card := by
        calc 5 - k = (Finset.Ico k 5).card := by simp
          _ ≤ K.card := Finset.card_le_card hsub
      omega
    have hK_ge_k : k ≤ K.card := by
      calc k = (Finset.range k).card := by simp
        _ ≤ K.card := Finset.card_le_card (fun v hv => hv_in_K v (Finset.mem_range.mp hv))
    have hK_eq_k : K.card = k := by omega
    have hR_sum_eq : (Finset.range 5).sum (fun w => reads C.gates w) = R.card := by omega
    have hK_sum_eq : (Finset.range 5).sum (fun v => reads C.gates (5 + v)) = K.card := by omega
    have hG_sum_eq : (Finset.range (m - 1)).sum (fun j => reads C.gates (10 + j)) = m - 1 := by omega
    have hK_eq_range : K = Finset.range k := by
      apply Finset.eq_of_subset_of_card_le
      · intro v hv
        by_contra hnot
        have hsub : Finset.range k ⊆ K := fun w hw => hv_in_K w (Finset.mem_range.mp hw)
        have hssub : Finset.range k ⊂ K := Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun heq => hnot (heq ▸ hv)⟩
        have hlt := Finset.card_lt_card hssub
        simp at hlt
        omega
      · simp [hK_eq_k]
    have h5k_unread : reads C.gates (5 + k) = 0 := by
      by_contra hpos_r
      have hmem : k ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkv, by omega⟩
      rw [hK_eq_range] at hmem
      simp at hmem
    have hR_le1 : ∀ w, w < 5 → reads C.gates w ≤ 1 := by
      intro w hw5
      by_cases hmem : w ∈ R
      · have hsumR : R.sum (fun x => reads C.gates x) = R.card := by
          have h1 : R.card ≤ R.sum (fun x => reads C.gates x) := by
            calc R.card = R.sum (fun _ => 1) := by simp
              _ ≤ R.sum (fun x => reads C.gates x) :=
                  Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2)
          have h2 : R.sum (fun x => reads C.gates x) ≤ (Finset.range 5).sum (fun x => reads C.gates x) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          omega
        have := eq_of_sum_eq_card R (fun x => reads C.gates x)
          (fun x hx => (Finset.mem_filter.mp hx).2) hsumR w hmem
        omega
      · by_contra hgt
        exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw5, by omega⟩)
    have hK_le1 : ∀ v, v < 5 → reads C.gates (5 + v) ≤ 1 := by
      intro v hv5
      by_cases hmem : v ∈ K
      · have hsumK : K.sum (fun x => reads C.gates (5 + x)) = K.card := by
          have h1 : K.card ≤ K.sum (fun x => reads C.gates (5 + x)) := by
            calc K.card = K.sum (fun _ => 1) := by simp
              _ ≤ K.sum (fun x => reads C.gates (5 + x)) :=
                  Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2)
          have h2 : K.sum (fun x => reads C.gates (5 + x)) ≤
              (Finset.range 5).sum (fun x => reads C.gates (5 + x)) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          omega
        have := eq_of_sum_eq_card K (fun x => reads C.gates (5 + x))
          (fun x hx => (Finset.mem_filter.mp hx).2) hsumK v hmem
        omega
      · by_contra hgt
        exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv5, by omega⟩)
    have hG_le1 : ∀ j, j < m - 1 → reads C.gates (10 + j) ≤ 1 := by
      intro j hj
      have := eq_of_sum_eq_card (Finset.range (m - 1)) (fun x => reads C.gates (10 + x))
        (fun x hx => hgate_read x (Finset.mem_range.mp hx)) (by simpa using hG_sum_eq) j
        (Finset.mem_range.mpr hj)
      omega
    have hro : ∀ w, w < 10 + C.gates.length → reads C.gates w ≤ 1 := by
      intro w hw
      by_cases c1 : w < 5
      · exact hR_le1 w c1
      · by_cases c2 : w < 10
        · have hEq : 5 + (w - 5) = w := by omega
          rw [← hEq]
          exact hK_le1 (w - 5) (by omega)
        · by_cases c3 : w < 10 + m - 1
          · have hEq : 10 + (w - 10) = w := by omega
            rw [← hEq]
            exact hG_le1 (w - 10) (by omega)
          · have hEq : w = 10 + m - 1 := by omega
            rw [hEq, hlast_read]
            omega
    rcases evalG_readOnce_step C.gates 10 C.output 5 true hC_fan_str hro
      (fun _ => ⟨by omega, by omega⟩) with ⟨pFin, hpFin⟩
    have hpol_u : ∀ u : Fin 5, polRel pFin (A u vk) (A u v0) := by
      intro u
      set wt := oneEach u v0
      set wf := wt.set 5 false
      have hwt : wt.length = 10 := oneEach_length u v0
      have hwf : wf.length = 10 := by simp [wf, hwt]
      have h1 : polRel pFin (C.eval wf) (C.eval wt) := by
        apply hpFin wf wt hwf hwt
        · intro i hi _
          rw [list_set_getD wt 5 false i (by omega)]
          simp [hi]
        · rw [list_set_getD wt 5 false 5 (by omega)]
          simp [polRel]
      have hwt_val : C.eval wt = A u v0 := hC_rep u v0
      have hwf_val : C.eval wf = A u vk := by
        have hstep : C.eval wf = C.eval (oneEach u vk) := by
          apply unread_evalG_eq C.gates wf (oneEach u vk) (5 + k)
            (by rw [hwf, oneEach_length]) _ h5k_unread C.output (by omega)
          intro i hi
          rw [list_set_getD wt 5 false i (by omega)]
          by_cases hi5 : i = 5
          · subst hi5
            simp only [↓reduceIte, oneEach_getD]
            have hlt5 : ¬ (5 < 5) := by omega
            have hlt10 : 5 < 10 := by omega
            simp only [hlt5, hlt10, ↓reduceIte]
            exact (decide_eq_false (by simp [vk]; omega)).symm
          · simp only [hi5, ↓reduceIte, wt, oneEach_getD]
            split_ifs with c1 c2
            · rfl
            · have hne0 : ¬ (i = 5 + v0.val) := by simp [v0]; exact hi5
              have hnek : ¬ (i = 5 + vk.val) := by simp [vk]; exact hi
              simp [hne0, hnek]
            · rfl
        exact hstep.trans (hC_rep u vk)
      rw [hwf_val, hwt_val] at h1
      exact h1
    have hp1 := hpol_u u_pos
    have hp2 := hpol_u u_neg
    rw [hpos vk, hpos v0] at hp1
    rw [hneg vk, hneg v0] at hp2
    have h0k : 0 < k := by omega
    have hnk0 : ¬ (k ≤ 0) := by omega
    simp only [v0, vk, lt_self_iff_false, decide_false, h0k, decide_true, le_refl, hnk0] at hp1 hp2
    cases pFin <;> simp [polRel] at hp1 hp2
    · exact absurd hp1 (by decide)
    · exact absurd hp2 (by decide)

theorem rep_exact_size_block (A : Fin 5 → Fin 5 → Bool) (k : ℕ) (hk1 : k = 1 ∨ k = 2)
    (u_pos u_neg : Fin 5) (Cwit : Circuit)
    (hwit_fan : FanInTwo Cwit) (hwit_sz : Cwit.size = 4 + k) (hwit_rep : Represents A Cwit)
    (hpos : ∀ v : Fin 5, A u_pos v = decide (v.val < k))
    (hneg : ∀ v : Fin 5, A u_neg v = decide (k ≤ v.val))
    (htriples : ∀ u1 u2 u3 : Fin 5, u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 →
      (∃ v, A u1 v ≠ A u2 v) ∨ (∃ v, A u1 v ≠ A u3 v) ∨ (∃ v, A u2 v ≠ A u3 v)) :
    (∃ C : Circuit, FanInTwo C ∧ C.size = 4 + k ∧ Represents A C) ∧
      ∀ C : Circuit, FanInTwo C → Represents A C → 4 + k ≤ C.size := by
  refine ⟨⟨Cwit, hwit_fan, hwit_sz, hwit_rep⟩, ?_⟩
  apply rep_size_ge_of_block A k hk1 u_pos u_neg hpos hneg
  intro S hS
  rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨u1, h1⟩
  have hS1 : 2 ≤ (S.erase u1).card := by have := Finset.card_erase_add_one h1; omega
  rcases Finset.card_pos.mp (by omega : 0 < (S.erase u1).card) with ⟨u2, h2e⟩
  have h2 : u2 ∈ S := Finset.mem_of_mem_erase h2e
  have h12 : u1 ≠ u2 := (Finset.ne_of_mem_erase h2e).symm
  have hS2 : 1 ≤ ((S.erase u1).erase u2).card := by have := Finset.card_erase_add_one h2e; omega
  rcases Finset.card_pos.mp (by omega : 0 < ((S.erase u1).erase u2).card) with ⟨u3, h3e⟩
  have h3e1 : u3 ∈ S.erase u1 := Finset.mem_of_mem_erase h3e
  have h3 : u3 ∈ S := Finset.mem_of_mem_erase h3e1
  have h23 : u2 ≠ u3 := (Finset.ne_of_mem_erase h3e).symm
  have h13 : u1 ≠ u3 := (Finset.ne_of_mem_erase h3e1).symm
  rcases htriples u1 u2 u3 h12 h13 h23 with ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩
  · exact ⟨u1, h1, u2, h2, v, hv⟩
  · exact ⟨u1, h1, u3, h3, v, hv⟩
  · exact ⟨u2, h2, u3, h3, v, hv⟩

private def wit_260 : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [{ op := GateOp.or, inputs := [5, 6] }, { op := GateOp.and, inputs := [2, 10] }, { op := GateOp.or, inputs := [3, 4] }, { op := GateOp.not, inputs := [10] }, { op := GateOp.and, inputs := [12, 13] }, { op := GateOp.or, inputs := [11, 14] }], output := 15 }

private lemma wit_260_fan : PEqualNP.MetaComplexity.FanInTwo wit_260 := by
  intro g hg
  simp only [wit_260, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem prove_260 :
    let A : Fin 5 → Fin 5 → Bool := fun u v => (30280704 : ℕ).testBit (5 * u.val + v.val)
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size = 6 ∧ PEqualNP.Represents.Represents A C) ∧
      ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.Represents.Represents A C → 6 ≤ C.size := by
  exact rep_exact_size_block (fun u v => (30280704 : ℕ).testBit (5 * u.val + v.val)) 2 (Or.inr rfl)
    ⟨2, by omega⟩ ⟨3, by omega⟩ wit_260 wit_260_fan rfl (by decide)
    (by decide) (by decide) (by decide)

end PEqualNP.Outside.L_clb_260_aux

theorem PEqualNP.Outside.L_clb_260 :
let A : Fin 5 → Fin 5 → Bool := fun u v => (30280704 : ℕ).testBit (5 * u.val + v.val)
(∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size = 6 ∧ PEqualNP.Represents.Represents A C) ∧
  ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.Represents.Represents A C → 6 ≤ C.size := by
  exact PEqualNP.Outside.L_clb_260_aux.prove_260
