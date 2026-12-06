import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_694_aux

open PEqualNP.CircuitLowerBounds

/- The basic wire identities below are adapted from Philip Sosnin's project
   proof L-meta-1377 (revision 98648e41435898c7dc1fe68d052bc233217cbe7a). -/

private def run (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

private lemma run_cons (g : Gate) (gs : List Gate) (x : List Bool) :
    run (g :: gs) x = run gs (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)]) :=
  rfl

private lemma run_length (gs : List Gate) (x : List Bool) :
    (run gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [run]
  | cons g gs ih => rw [run_cons, ih]; simp; omega

private lemma run_getD (gs : List Gate) (x : List Bool) (w : ℕ) (hw : w < x.length) :
    (run gs x).getD w false = x.getD w false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [run_cons, ih _ (by simp; omega), List.getD_append _ _ _ _ hw]

private lemma run_split (gs : List Gate) (x : List Bool) (j : ℕ) :
    run gs x = run (gs.drop j) (run (gs.take j) x) := by
  simpa only [run, List.foldl_append] using
    congrArg (fun l : List Gate => run l x) (List.take_append_drop j gs).symm

private def value {n : ℕ} (C : Circuit) (x : Fin n → Bool) (w : ℕ) : Bool :=
  (C.wires (List.ofFn x)).getD w false

private lemma input_value {n : ℕ} (C : Circuit) (x : Fin n → Bool) (p : Fin n) :
    value C x p = x p := by
  change (run C.gates (List.ofFn x)).getD p false = x p
  have hp : (p : ℕ) < (List.ofFn x).length := by simp
  rw [run_getD _ _ _ hp, List.getD_eq_getElem _ _ hp]
  simp

private lemma gate_value {n : ℕ} (C : Circuit) (x : Fin n → Bool) (j : ℕ)
    (hj : j < C.gates.length) :
    value C x (n + j) = C.gates[j].op.eval
      (C.gates[j].inputs.map fun r => if r < n + j then value C x r else false) := by
  let g := C.gates[j]
  let earlier := run (C.gates.take j) (List.ofFn x)
  have plen : earlier.length = n + j := by
    simp [earlier, run_length, Nat.min_eq_left hj.le]
  have split : run C.gates (List.ofFn x) = run (g :: C.gates.drop (j + 1)) earlier := by
    rw [run_split C.gates (List.ofFn x) j, List.drop_eq_getElem_cons hj]
  have read (r : ℕ) : earlier.getD r false = if r < n + j then value C x r else false := by
    by_cases hr : r < n + j
    · rw [ite_eq_left hr]
      change earlier.getD r false = (run C.gates (List.ofFn x)).getD r false
      rw [split]
      exact (run_getD _ earlier r (by simpa only [plen] using hr)).symm
    · rw [ite_eq_right hr]
      exact List.getD_eq_default _ _ (by omega)
  change (run C.gates (List.ofFn x)).getD (n + j) false =
    g.op.eval (g.inputs.map fun r => if r < n + j then value C x r else false)
  rw (occs := [1]) [split]
  rw (occs := [1]) [run_cons]
  rw [run_getD _ _ _ (by simp [plen]), List.getD_append_right _ _ _ _ (by omega)]
  simp only [plen, Nat.sub_self, List.getD_cons_zero, read]

private def support {n : ℕ} (C : Circuit) (w : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun p => value C (fun q => decide (q = p)) w = true)

private lemma mem_support {n : ℕ} (C : Circuit) (w : ℕ) (p : Fin n) :
    p ∈ support C w ↔ value C (fun q => decide (q = p)) w = true := by
  simp [support]

private lemma input_support_card {n : ℕ} (C : Circuit) {w : ℕ} (hw : w < n) :
    (support (n := n) C w).card ≤ 1 := by
  let p : Fin n := ⟨w, hw⟩
  have hsub : support C w ⊆ {p} := by
    intro q hq
    have hv := (mem_support C w q).mp hq
    change value C (fun r => decide (r = q)) p = true at hv
    simpa [input_value, eq_comm] using hv
  simpa using Finset.card_le_card hsub

private lemma chargeFrontier {α : Type*} [DecidableEq α]
    (active : Finset ℕ) (foot : ℕ → Finset α) (admissible : ℕ → Prop)
    (leaf : ∀ w, admissible w → w ∉ active → (foot w).card ≤ 1)
    (expand : ∀ w ∈ active, admissible w → ∃ children : Finset ℕ,
      children.card ≤ 2 ∧ (∀ v ∈ children, v < w ∧ admissible v) ∧
      foot w ⊆ children.biUnion foot) :
    ∀ k (front : Finset ℕ), (∀ w ∈ front, admissible w) →
      (∀ w ∈ front, w ∈ active → w < k) →
      (front.biUnion foot).card ≤ front.card + (active.filter (· < k)).card := by
  intro k
  induction k with
  | zero =>
    intro front ha hk
    have hleaf (w) (hw : w ∈ front) : (foot w).card ≤ 1 :=
      leaf w (ha w hw) (fun h => Nat.not_lt_zero _ (hk w hw h))
    calc
      (front.biUnion foot).card ≤ ∑ w ∈ front, (foot w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ front, 1 := Finset.sum_le_sum hleaf
      _ ≤ front.card + (active.filter (· < 0)).card := by simp
  | succ k ih =>
    intro front ha hk
    have incl : active.filter (· < k) ⊆ active.filter (· < k + 1) := by
      intro w hw
      obtain ⟨hm, hlt⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨hm, Nat.lt_succ_of_lt hlt⟩
    by_cases hit : k ∈ front ∧ k ∈ active
    · obtain ⟨hin, hactive⟩ := hit
      obtain ⟨children, hc, hchild, cover⟩ := expand k hactive (ha k hin)
      let next := front.erase k ∪ children
      have hnext (w) (hw : w ∈ next) : admissible w := by
        rcases Finset.mem_union.mp hw with h | h
        · exact ha w (Finset.mem_erase.mp h).2
        · exact (hchild w h).2
      have hlt (w) (hw : w ∈ next) (hwActive : w ∈ active) : w < k := by
        rcases Finset.mem_union.mp hw with h | h
        · obtain ⟨hne, hw⟩ := Finset.mem_erase.mp h
          have := hk w hw hwActive
          omega
        · exact (hchild w h).1
      have hcov : front.biUnion foot ⊆ next.biUnion foot := by
        intro p hp
        obtain ⟨w, hw, hpw⟩ := Finset.mem_biUnion.mp hp
        by_cases e : w = k
        · subst w
          obtain ⟨v, hv, hpv⟩ := Finset.mem_biUnion.mp (cover hpw)
          exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_union_right _ hv, hpv⟩
        · exact Finset.mem_biUnion.mpr
            ⟨w, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e, hw⟩), hpw⟩
      have hcard := Finset.card_union_le (front.erase k) children
      change next.card ≤ _ at hcard
      have herase := Finset.card_erase_add_one hin
      have hinc : insert k (active.filter (· < k)) ⊆ active.filter (· < k + 1) := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact Finset.mem_filter.mpr ⟨hactive, by omega⟩
        · exact incl hw
      have hbudget := Finset.card_le_card hinc
      rw [Finset.card_insert_of_notMem (by simp)] at hbudget
      have hlarge := ih next hnext hlt
      have hsmall := Finset.card_le_card hcov
      omega
    · have hlo (w) (hw : w ∈ front) (hwActive : w ∈ active) : w < k := by
        have hne : w ≠ k := fun e => hit ⟨e ▸ hw, e ▸ hwActive⟩
        have := hk w hw hwActive
        omega
      exact (ih front ha hlo).trans (Nat.add_le_add_left (Finset.card_le_card incl) _)

private lemma falseChildren {n : ℕ} (C : Circuit) (ψ : ℕ → Bool) (j : ℕ)
    (hj : j < C.gates.length) (hop : C.gates[j].op = GateOp.and ∨ C.gates[j].op = GateOp.or)
    (hlen : C.gates[j].inputs.length = 2)
    (hlabel : ψ (n + j) = C.gates[j].op.eval
      (C.gates[j].inputs.map fun r => if r < n + j then ψ r else false))
    (hz : ψ (n + j) = false) :
    let children := C.gates[j].inputs.toFinset.filter (fun w => w < n + j ∧ ψ w = false)
    children.card ≤ 2 ∧ support (n := n) C (n + j) ⊆ children.biUnion (support C) := by
  intro children
  refine ⟨(Finset.card_filter_le _ _).trans ((List.toFinset_card_le _).trans hlen.le), ?_⟩
  intro p hp
  have hpv := (mem_support C (n + j) p).mp hp
  rw [gate_value C _ j hj] at hpv
  rw [hlabel] at hz
  let present (w : ℕ) := if w < n + j then value C (fun q => decide (q = p)) w else false
  let labelled (w : ℕ) := if w < n + j then ψ w else false
  change C.gates[j].op.eval (C.gates[j].inputs.map present) = true at hpv
  change C.gates[j].op.eval (C.gates[j].inputs.map labelled) = false at hz
  have pay (w) (hw : w ∈ C.gates[j].inputs)
      (hpres : present w = true) (hlab : labelled w = false) :
      p ∈ children.biUnion (support C) := by
    have hearly : w < n + j := by
      by_contra! hlate
      simp [present, not_lt_of_ge hlate] at hpres
    have hψ : ψ w = false := by simpa [labelled, hearly] using hlab
    have hv : p ∈ support C w := (mem_support C w p).mpr (by simpa [present, hearly] using hpres)
    exact Finset.mem_biUnion.mpr
      ⟨w, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hw, hearly, hψ⟩, hv⟩
  rcases hop with hand | hor
  · simp only [hand, GateOp.eval, List.all_eq_true, List.mem_map, id_eq] at hpv
    have witness : ∃ w ∈ C.gates[j].inputs, labelled w = false := by
      by_contra! hbad
      have allTrue : C.gates[j].op.eval (C.gates[j].inputs.map labelled) = true := by
        simp only [hand, GateOp.eval, List.all_eq_true, List.mem_map, id_eq]
        rintro _ ⟨w, hw, rfl⟩
        simpa using hbad w hw
      rw [allTrue] at hz
      contradiction
    obtain ⟨w, hw, hfalse⟩ := witness
    exact pay w hw (hpv _ ⟨w, hw, rfl⟩) hfalse
  · simp only [hor, GateOp.eval, List.any_eq_true, List.mem_map, id_eq] at hpv
    obtain ⟨_, ⟨w, hw, rfl⟩, htrue⟩ := hpv
    apply pay w hw htrue
    by_contra! hbad
    have hasTrue : C.gates[j].op.eval (C.gates[j].inputs.map labelled) = true := by
      simp only [hor, GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
      exact ⟨_, ⟨w, hw, rfl⟩, by simpa using hbad⟩
    rw [hasTrue] at hz
    contradiction

end PEqualNP.Outside.L_meta_694_aux

open PEqualNP.Outside.L_meta_694_aux in
theorem PEqualNP.Outside.L_meta_694 :
  ∀ (n r : ℕ) (S : Finset (Fin n)) (C : PEqualNP.CircuitLowerBounds.Circuit) (Q : Finset ℕ) (ψ : ℕ → Bool), (∀ g ∈ C.gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length = 2) → (∀ p : Fin n, (C.wires (List.ofFn (fun q : Fin n => decide (q = p)))).getD (n + r) false = true ↔ p ∈ S) → r ∈ Q → (∀ j ∈ Q, j < C.size ∧ (Finset.univ.filter (fun p : Fin n => (C.wires (List.ofFn (fun q : Fin n => decide (q = p)))).getD (n + j) false = true)) ⊆ S ∧ 2 ≤ (Finset.univ.filter (fun p : Fin n => (C.wires (List.ofFn (fun q : Fin n => decide (q = p)))).getD (n + j) false = true)).card) → (∀ j ∈ Q, ∀ j' : ℕ, j' < j → (∃ g : PEqualNP.CircuitLowerBounds.Gate, C.gates[j]? = some g ∧ n + j' ∈ g.inputs) → (Finset.univ.filter (fun p : Fin n => (C.wires (List.ofFn (fun q : Fin n => decide (q = p)))).getD (n + j') false = true)) ⊆ S → 2 ≤ (Finset.univ.filter (fun p : Fin n => (C.wires (List.ofFn (fun q : Fin n => decide (q = p)))).getD (n + j') false = true)).card → j' ∈ Q) → (∀ j ∈ Q, ∀ g : PEqualNP.CircuitLowerBounds.Gate, C.gates[j]? = some g → ψ (n + j) = g.op.eval (g.inputs.map (fun w => if w < n + j then ψ w else false))) → (∀ w : ℕ, (∀ j ∈ Q, w ≠ n + j) → ψ w = false → (Finset.univ.filter (fun p : Fin n => (C.wires (List.ofFn (fun q : Fin n => decide (q = p)))).getD (w) false = true)) ⊆ S) → ψ (n + r) = false → S.card ≤ Q.card + 1 := by
  classical
  intro n r S C Q ψ hgate hroots hr hQ hclosed hlabels houtside hfalse
  let foot : ℕ → Finset (Fin n) := support C
  let embedding : ℕ ↪ ℕ := ⟨fun j => n + j, fun _ _ eq => Nat.add_left_cancel eq⟩
  let active := Q.map embedding
  have member (w) : w ∈ active ↔ ∃ j ∈ Q, w = n + j := by
    constructor
    · intro hw
      obtain ⟨j, hj, he⟩ := Finset.mem_map.mp hw
      exact ⟨j, hj, he.symm⟩
    · rintro ⟨j, hj, rfl⟩
      exact Finset.mem_map.mpr ⟨j, hj, rfl⟩
  let admissible (w : ℕ) := ψ w = false ∧ (w ∈ active ∨ (foot w).card ≤ 1)
  have leaf (w) (hw : admissible w) (hn : w ∉ active) : (foot w).card ≤ 1 :=
    hw.2.resolve_left hn
  have expand (start) (hstart : start ∈ active) (hf : admissible start) :
      ∃ children : Finset ℕ, children.card ≤ 2 ∧
        (∀ w ∈ children, w < start ∧ admissible w) ∧ foot start ⊆ children.biUnion foot := by
    obtain ⟨j, hjQ, rfl⟩ := (member start).mp hstart
    have hj : j < C.gates.length := (hQ j hjQ).1
    let g := C.gates[j]
    have hg : C.gates[j]? = some g := List.getElem?_eq_getElem hj
    obtain ⟨hop, hlen⟩ := hgate g (List.getElem_mem hj)
    let children := g.inputs.toFinset.filter (fun w => w < n + j ∧ ψ w = false)
    obtain ⟨hc, hv⟩ := falseChildren C ψ j hj hop hlen (hlabels j hjQ g hg) hf.1
    refine ⟨children, hc, ?_, hv⟩
    intro w hw
    obtain ⟨hinput, hlt, hz⟩ := Finset.mem_filter.mp hw
    refine ⟨hlt, hz, ?_⟩
    by_cases ha : w ∈ active
    · exact Or.inl ha
    right
    by_cases hn : w < n
    · exact input_support_card C hn
    by_contra! hlarge
    let i := w - n
    have he : w = n + i := by dsimp [i]; omega
    have hi : i < j := by omega
    have hsub : foot w ⊆ S := houtside w
      (fun k hk e => ha ((member w).mpr ⟨k, hk, e⟩)) hz
    rw [he] at hsub hlarge hinput
    have hiQ : i ∈ Q := hclosed j hjQ i hi ⟨g, hg, List.mem_toFinset.mp hinput⟩ hsub (by
      change 2 ≤ (foot (n + i)).card
      omega)
    exact ha ((member w).mpr ⟨i, hiQ, he⟩)
  have hroot : foot (n + r) = S := by
    ext p
    exact (mem_support C (n + r) p).trans (hroots p)
  have hrootActive : n + r ∈ active := (member _).mpr ⟨r, hr, rfl⟩
  have count := chargeFrontier active foot admissible leaf expand (n + r + 1) {n + r}
    (fun w hw => by
      have e : w = n + r := Finset.mem_singleton.mp hw
      subst w
      exact ⟨hfalse, Or.inl hrootActive⟩)
    (fun w hw _ => by
      have e : w = n + r := Finset.mem_singleton.mp hw
      omega)
  have hbudget : (active.filter (· < n + r + 1)).card ≤ Q.card := by
    simpa [active] using Finset.card_filter_le active (· < n + r + 1)
  simp only [Finset.singleton_biUnion, hroot, Finset.card_singleton] at count
  omega
