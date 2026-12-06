import PEqualNP.Defs

namespace PEqualNP.Outside.Chart171441
open CircuitLowerBounds Equiv
open scoped Pointwise

private def num (N : ℕ) := N*(N-1)/2
private def idx {N : ℕ} (i j : Fin N) := UniformTemplate.pairIdx i.val j.val
private theorem num_step (j : ℕ) : num (j+1) = num j + j := by
  simp only [num, ← Nat.choose_two_right, Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
private theorem num_mono {i j : ℕ} (h : i ≤ j) : num i ≤ num j := by
  simpa only [num, ← Nat.choose_two_right] using Nat.choose_le_choose 2 h
private theorem idx_sort {N} {i j : Fin N} (h : i < j) : idx i j = num j + i := by
  simp [idx, UniformTemplate.pairIdx, num, min_eq_left (Fin.le_iff_val_le_val.mp h.le),
    max_eq_right (Fin.le_iff_val_le_val.mp h.le)]
private theorem idx_comm {N} (i j : Fin N) : idx i j = idx j i := by
  simp only [idx, UniformTemplate.pairIdx, min_comm i.val j.val, max_comm i.val j.val]
private theorem idx_bound {N} {i j : Fin N} (h : i < j) : idx i j < num N := by
  have := num_mono j.isLt
  rw [num_step] at this
  rw [idx_sort h]
  have := (show i.val < j.val from h)
  omega
private theorem idx_inj {N} {i j a b : Fin N} (h : i < j) (k : a < b)
    (he : idx i j = idx a b) : i = a ∧ j = b := by
  rw [idx_sort h, idx_sort k] at he
  have hi := (show i.val < j.val from h)
  have ha := (show a.val < b.val from k)
  have lb {u v : ℕ} (hl : u < v) : num u + u ≤ num v := num_step u ▸ num_mono hl
  have hb : j.val = b.val := by
    rcases lt_trichotomy j.val b.val with l | l | l
    · have := lb l; omega
    · exact l
    · have := lb l; omega
  rw [hb] at he
  exact ⟨Fin.ext (by omega), Fin.ext hb⟩
private theorem idx_total {N w : ℕ} (h : w < num N) :
    ∃ i j : Fin N, i < j ∧ idx i j = w := by
  induction N with
  | zero => simp [num] at h
  | succ N ih =>
    by_cases lt : w < num N
    · obtain ⟨i,j,hij,he⟩ := ih lt
      exact ⟨i.castSucc,j.castSucc, hij, he⟩
    · rw [num_step] at h
      let i : Fin (N+1) := ⟨w-num N, by omega⟩
      have hij : i < Fin.last N := by change w-num N < N; omega
      refine ⟨i, Fin.last N, hij, ?_⟩
      rw [idx_sort hij]
      change num N + (w-num N) = w
      omega

private def step (ws : List Bool) (g : Gate) :=
  ws ++ [g.op.eval (g.inputs.map (fun i => ws.getD i false))]
private theorem fold_len (gs : List Gate) (ws : List Bool) :
    (gs.foldl step ws).length = ws.length + gs.length := by
  induction gs generalizing ws with
  | nil => simp
  | cons g gs ih => simp [ih, step]; omega
private theorem fold_old (gs : List Gate) (ws : List Bool) (w : ℕ) (h : w < ws.length) :
    (gs.foldl step ws).getD w false = ws.getD w false := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih =>
    change (gs.foldl step (step ws g)).getD w false = _
    rw [ih _ (by simp [step]; omega)]
    exact List.getD_append _ _ _ _ h

private def opAt (n : ℕ) (C : Circuit) (w : ℕ) :=
  (C.gates.map Gate.op).getD (w-n) GateOp.and
private def reads (n : ℕ) (C : Circuit) (w : ℕ) :=
  (C.gates.map Gate.inputs).getD (w-n) []
private def early (n : ℕ) (C : Circuit) := ∀ w, n ≤ w → w < n+C.gates.length →
  ∀ c ∈ reads n C w, c < w
private def plainOp (o : GateOp) := o ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)
private def plainC (n : ℕ) (C : Circuit) := ∀ w, n ≤ w → w < n+C.gates.length →
  plainOp (opAt n C w) ∧ (opAt n C w = GateOp.not → (reads n C w).length = 1)

open CircuitLowerBounds Equiv

private def norm (w : ℕ) (g : Gate) : Gate :=
  match g.op with
  | .and => if ∀ r ∈ g.inputs, r < w then g else ⟨.or, []⟩
  | .or => ⟨.or, g.inputs.filter (· < w)⟩
  | .not => match g.inputs with
    | [] => ⟨.and, []⟩
    | r :: _ => if r < w then ⟨.not, [r]⟩ else ⟨.and, []⟩
  | _ => ⟨.or, []⟩

private theorem norm_spec (w : ℕ) (g : Gate) (h : plainOp g.op) :
    let t := norm w g
    (∀ r ∈ t.inputs, r < w) ∧ plainOp t.op ∧
    (t.op = .not → t.inputs.length = 1) ∧
    ∀ f : ℕ → Bool, t.op.eval (t.inputs.map f) =
      g.op.eval (g.inputs.map fun r => if r < w then f r else false) := by
  obtain ⟨o,l⟩ := g
  change o = .and ∨ o = .or ∨ o = .not at h
  rcases h with rfl | rfl | rfl
  · by_cases h : ∀ r ∈ l, r < w
    · simp only [norm, ite_eq_left h]
      refine ⟨h, Or.inl rfl, by simp, ?_⟩
      intro f
      congr 1
      apply List.map_congr_left
      intro r hr
      simp [h r hr]
    · simp only [norm, ite_eq_right h]
      refine ⟨by simp, Or.inr (Or.inl rfl), by simp, ?_⟩
      push Not at h
      obtain ⟨r,hr,hn⟩ := h
      intro f
      symm
      simp [GateOp.eval, List.all_eq_false]
      exact ⟨r, hr, by simp [show ¬ r < w by omega]⟩
  · simp [norm, plainOp, GateOp.eval]
  · cases l with
    | nil => simp [norm, plainOp, GateOp.eval]
    | cons r l => by_cases hr : r < w <;> simp [norm, hr, plainOp, GateOp.eval]

private def wire (n m : ℕ) (a : Fin n → Fin n) (p r : ℕ) :=
  if h : r < n then (a ⟨r,h⟩).val else n + (r-n)*m + p

private theorem wire_old {n m p r j : ℕ} (a : Fin n → Fin n)
    (hp : p < m) (hr : r < n+j) : wire n m a p r < n+j*m + p := by
  unfold wire
  split
  · next h => have := (a ⟨r,h⟩).isLt; omega
  · next h =>
      have h₁ : r-n < j := by omega
      have := Nat.mul_lt_mul_of_pos_right h₁ (by omega : 0 < m)
      omega

private def atWire (C : Circuit) {n : ℕ} (y : Fin n → Bool) (r : ℕ) :=
  (C.wires (List.ofFn y)).getD r false

private theorem at_input (C : Circuit) {n : ℕ} (y : Fin n → Bool) (r : Fin n) :
    atWire C y r = y r := by
  change (C.gates.foldl step _).getD _ false = _
  rw [fold_old _ _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD, r.isLt]

private theorem at_gate (C : Circuit) {n : ℕ} (y : Fin n → Bool) (j : Fin C.gates.length) :
    let g := C.gates[j.val]
    atWire C y (n+j.val) = g.op.eval
      (g.inputs.map fun r => if r < n+j.val then atWire C y r else false) := by
  let ws := (C.gates.take j.val).foldl step (List.ofFn y)
  have hl : ws.length = n+j.val := by simp [ws, fold_len]
  have hw : C.wires (List.ofFn y) =
      (C.gates.drop (j.val+1)).foldl step (step ws C.gates[j.val]) := by
    change C.gates.foldl step _ = _
    conv_lhs => rw [← List.take_append_drop j.val C.gates, List.foldl_append,
      List.drop_eq_getElem_cons j.isLt]
    rfl
  have hk (r : ℕ) : (if r < n+j.val then atWire C y r else false) = ws.getD r false := by
    split
    · next h =>
        unfold atWire
        rw [hw, fold_old _ _ _ (by simp [step, hl]; omega)]
        exact List.getD_append _ _ _ _ (hl ▸ h)
    · next h => simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : ws.length ≤ r)]
  simp only [hk]
  unfold atWire
  rw [hw, fold_old _ _ _ (by simp [step, hl])]
  simp [step, List.getD_eq_getElem?_getD, hl]

open CircuitLowerBounds Equiv

private def slots {n m} (act : Fin m → Perm (Fin n)) (p : Fin m) :=
  wire n m (act p) p.val

private def row {n m} (act : Fin m → Perm (Fin n)) (C : Circuit)
    (j : Fin C.gates.length) (p : Fin m) : Gate :=
  let t := norm (n+j.val) C.gates[j.val]
  ⟨t.op, t.inputs.map (slots act p)⟩

private def code {m : ℕ} (j : ℕ) (p : Fin m) : ℕ := j*m + p.val

private theorem code_lt {m j l} (p : Fin m) (h : j < l) : code j p < l*m := by
  have := Nat.mul_le_mul_right m (show j+1 ≤ l from h)
  rw [Nat.add_mul] at this
  unfold code
  omega

private def rows {n m} (act : Fin m → Perm (Fin n)) (C : Circuit) (hm : 0 < m) :=
  List.ofFn fun i : Fin (C.gates.length*m) =>
    row act C ⟨i.val / m, (Nat.div_lt_iff_lt_mul hm).mpr i.isLt⟩
      ⟨i.val % m, Nat.mod_lt _ hm⟩

private def top {n m} (act : Fin m → Perm (Fin n)) (C : Circuit) : Gate :=
  if C.output < n+C.gates.length then ⟨.and, List.ofFn fun p => slots act p C.output⟩
  else ⟨.or, []⟩

private def make {n m} (act : Fin m → Perm (Fin n)) (C : Circuit) (hm : 0 < m) : Circuit :=
  ⟨rows act C hm ++ [top act C], n+C.gates.length*m⟩

private theorem rows_len {n m} (act : Fin m → Perm (Fin n)) (C : Circuit) (hm : 0 < m) :
    (rows act C hm).length = C.gates.length*m := by simp [rows]

private theorem make_len {n m} (act : Fin m → Perm (Fin n)) (C : Circuit) (hm : 0 < m) :
    (make act C hm).gates.length = C.gates.length*m+1 := by simp [make,rows_len]

private theorem row_at {n m} (act : Fin m → Perm (Fin n)) (C : Circuit) (hm : 0 < m)
    (j : Fin C.gates.length) (p : Fin m) :
    (make act C hm).gates[code j p]'(by rw [make_len]; have := code_lt p j.isLt; omega) =
      row act C j p := by
  have hi : code j.val p < (rows act C hm).length := by rw [rows_len]; exact code_lt p j.isLt
  change (rows act C hm ++ [top act C])[code j p]'(by simp; omega) = _
  rw [List.getElem_append_left hi]
  simp only [rows, List.getElem_ofFn]
  congr 1
  · apply Fin.ext
    simp [code, Nat.mul_comm j.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt p.isLt]
  · apply Fin.ext
    simp [code, Nat.mod_eq_of_lt p.isLt]

private theorem top_at {n m} (act : Fin m → Perm (Fin n)) (C : Circuit) (hm : 0 < m) :
    (make act C hm).gates[C.gates.length*m]'(by rw [make_len]; omega) = top act C := by
  simp [make, List.getElem_append_right, rows_len]

private theorem gate_cases {n m} {act : Fin m → Perm (Fin n)} {C : Circuit} {hm : 0 < m}
    {w : ℕ} (lo : n ≤ w) (hi : w < n+(make act C hm).gates.length) :
    (∃ (j : Fin C.gates.length) (p : Fin m), w = n+code j p) ∨ w = n+C.gates.length*m := by
  rw [make_len] at hi
  by_cases h : w-n < C.gates.length*m
  · left
    refine ⟨⟨(w-n)/m, (Nat.div_lt_iff_lt_mul hm).mpr h⟩, ⟨(w-n)%m,Nat.mod_lt _ hm⟩, ?_⟩
    simp only [code]
    have := Nat.mod_add_div (w-n) m
    rw [Nat.mul_comm m] at this
    omega
  · right; omega

private theorem gate_fields (n : ℕ) (C : Circuit) (i : ℕ) (hi : i < C.gates.length) :
    opAt n C (n+i) = C.gates[i].op ∧ reads n C (n+i) = C.gates[i].inputs := by
  simp [opAt, reads, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem row_fields {n m} (act : Fin m → Perm (Fin n)) (C : Circuit) (hm : 0 < m)
    (j : Fin C.gates.length) (p : Fin m) :
    let D := make act C hm
    opAt n D (n+code j p) = (row act C j p).op ∧
      reads n D (n+code j p) = (row act C j p).inputs := by
  have h := gate_fields n (make act C hm) (code j p) (by rw [make_len]; have := code_lt p j.isLt; omega)
  rwa [row_at] at h

private theorem top_fields {n m} (act : Fin m → Perm (Fin n)) (C : Circuit) (hm : 0 < m) :
    let D := make act C hm
    opAt n D (n+C.gates.length*m) = (top act C).op ∧
      reads n D (n+C.gates.length*m) = (top act C).inputs := by
  have h := gate_fields n (make act C hm) (C.gates.length*m) (by rw [make_len]; omega)
  rwa [top_at] at h

private theorem slot_bound {n m} (act : Fin m → Perm (Fin n)) (p : Fin m) {r l : ℕ}
    (hr : r < n+l) : slots act p r < n+l*m := by
  unfold slots wire
  split
  · next h => have := (act p ⟨r,h⟩).isLt; omega
  · next h => have := code_lt p (show r-n < l by omega); unfold code at this; omega

private theorem valid_copies {n m} (act : Fin m → Perm (Fin n)) (C : Circuit) (hm : 0 < m)
    (basis : ∀ g ∈ C.gates, plainOp g.op) :
    early n (make act C hm) ∧ plainC n (make act C hm) := by
  have allw (w : ℕ) (hl : n ≤ w) (hr : w < n+(make act C hm).gates.length) :
      (∀ r ∈ reads n (make act C hm) w, r < w) ∧
      plainOp (opAt n (make act C hm) w) ∧
      (opAt n (make act C hm) w = .not → (reads n (make act C hm) w).length = 1) := by
    rcases gate_cases hl hr with ⟨j,p,rfl⟩ | rfl
    · obtain ⟨ho,hd⟩ := row_fields act C hm j p
      rw [ho,hd]
      obtain ⟨he,hb,hs,_⟩ := norm_spec (n+j.val) C.gates[j.val]
        (basis _ (List.getElem_mem _))
      refine ⟨?_, hb, ?_⟩
      · intro r hr
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
        simpa [slots, code, Nat.add_assoc] using wire_old (act p) p.isLt (he a ha)
      · simpa [row] using hs
    · obtain ⟨ho,hd⟩ := top_fields act C hm
      rw [ho,hd]
      unfold top
      split
      · next h =>
          refine ⟨?_, Or.inl rfl, by simp⟩
          intro r hr
          obtain ⟨p,rfl⟩ := List.mem_ofFn.mp hr
          exact slot_bound act p h
      · exact ⟨by simp, Or.inr (Or.inl rfl), by simp⟩
  exact ⟨fun w hl hr => (allw w hl hr).1, fun w hl hr => (allw w hl hr).2⟩

private theorem eval_earlier (C : Circuit) {n} (y : Fin n → Bool) (he : early n C)
    (j : Fin C.gates.length) : atWire C y (n+j.val) =
      C.gates[j.val].op.eval (C.gates[j.val].inputs.map (atWire C y)) := by
  rw [at_gate]
  congr 1
  apply List.map_congr_left
  intro r hr
  have hrd := (gate_fields n C j.val j.isLt).2
  have h := he (n+j.val) (by omega) (by have := j.isLt; omega) r (hrd ▸ hr)
  simp [h]

private theorem copy_eval {n m} (act : Fin m → Perm (Fin n)) (C : Circuit) (hm : 0 < m)
    (basis : ∀ g ∈ C.gates, plainOp g.op) (p : Fin m) (y : Fin n → Bool)
    (r : ℕ) (hr : r < n + C.gates.length) :
    atWire (make act C hm) y (slots act p r) = atWire C (y ∘ act p) r := by
  let D := make act C hm
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases hi : r < n
    · change atWire D y (wire n m _ _ r) = _
      rw [wire, dite_eq_left hi, at_input]
      exact (at_input C (y ∘ act p) ⟨r,hi⟩).symm
    let j : Fin C.gates.length := ⟨r-n, by omega⟩
    have eqr : r = n+j.val := by dsimp [j]; omega
    have hwire : slots act p r = n+code j p := by
      simp [slots, wire, hi, code, j, Nat.add_assoc]
    let i : Fin D.gates.length := ⟨code j p, by
      dsimp [D]; rw [make_len]; have := code_lt p j.isLt; omega⟩
    have he := eval_earlier D y (valid_copies act C hm basis).1 i
    change atWire D y (n+code j p) = _ at he
    have hiG : D.gates[i.val] = row act C j p := row_at act C hm j p
    rw [hiG] at he
    rw [hwire, he, eqr, at_gate]
    have hs := norm_spec (n+j.val) C.gates[j.val] (basis _ (List.getElem_mem _))
    rw [← hs.2.2.2 (atWire C (y ∘ act p))]
    simp only [row, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a ha
    exact ih a (eqr ▸ hs.1 a ha) (by have := hs.1 a ha; omega)

private theorem make_eval {n m} (act : Fin m → Perm (Fin n)) (C : Circuit) (hm : 0 < m)
    (basis : ∀ g ∈ C.gates, plainOp g.op) (f : (Fin n → Bool) → Bool)
    (hc : ∀ y, C.eval (List.ofFn y) = f y) (hinv : ∀ p y, f (y ∘ act p) = f y) :
    ∀ y, (make act C hm).eval (List.ofFn y) = f y := by
  intro y
  let D := make act C hm
  let i : Fin D.gates.length := ⟨C.gates.length*m, by dsimp [D]; rw [make_len]; omega⟩
  change atWire D y (n+i.val) = _
  rw [eval_earlier D y (valid_copies act C hm basis).1 i]
  have hiG : D.gates[i.val] = top act C := top_at act C hm
  rw [hiG]
  unfold top
  split
  · next ho =>
      have e (p : Fin m) : atWire D y (slots act p C.output) = f y :=
        (copy_eval act C hm basis p y _ ho).trans ((hc _).trans (hinv p y))
      apply Bool.eq_iff_iff.mpr
      simp [GateOp.eval, List.all_eq_true, e, Fin.pos_iff_nonempty.mp hm]
  · next ho =>
      have hl : (C.wires (List.ofFn y)).length = n+C.gates.length := by
        change (C.gates.foldl step _).length = _
        simp [fold_len]
      rw [← hc y]
      simp [GateOp.eval, Circuit.eval, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega :
        (C.wires (List.ofFn y)).length ≤ C.output)]

open CircuitLowerBounds Equiv

private def symmetry {N} (C : Circuit) (π : Perm (Fin N)) :=
  ∃ σ : ℕ → ℕ,
  (∀ i j : Fin N, i < j → σ (idx i j) = idx (π i) (π j)) ∧
  (∀ w : ℕ, num N ≤ w → w < num N + C.gates.length →
    num N ≤ σ w ∧ σ w < num N + C.gates.length ∧
    opAt (num N) C (σ w) = opAt (num N) C w ∧
    List.Perm (reads (num N) C (σ w)) ((reads (num N) C w).map σ)) ∧
  (∀ w w', w < num N + C.gates.length → w' < num N + C.gates.length → σ w = σ w' → w = w') ∧
  σ C.output = C.output

private theorem pair_bound {N} {i j : Fin N} (h : i ≠ j) : idx i j < num N := by
  rcases lt_or_gt_of_ne h with h|h
  · exact idx_bound h
  · rw [idx_comm]; exact idx_bound h

private def pairWire {N} (i j : Fin N) (h : i ≠ j) : Fin (num N) :=
  ⟨idx i j,pair_bound h⟩

private noncomputable def move {N} (π : Perm (Fin N)) (r : Fin (num N)) : Fin (num N) :=
  let i := (idx_total r.isLt).choose
  let j := (idx_total r.isLt).choose_spec.choose
  pairWire (π i) (π j) (π.injective.ne (idx_total r.isLt).choose_spec.choose_spec.1.ne)

private theorem move_sort {N} (π : Perm (Fin N)) {i j : Fin N} (h : i < j) :
    move π (pairWire i j h.ne) = pairWire (π i) (π j) (π.injective.ne h.ne) := by
  let r := pairWire i j h.ne
  have hs := (idx_total r.isLt).choose_spec.choose_spec
  have he := idx_inj hs.1 h hs.2
  apply Fin.ext
  change idx (π (idx_total r.isLt).choose) (π (idx_total r.isLt).choose_spec.choose) = _
  exact congrArg₂ (fun x y => idx (π x) (π y)) he.1 he.2

private theorem move_pair {N} (π : Perm (Fin N)) {i j : Fin N} (h : i ≠ j) :
    move π (pairWire i j h) = pairWire (π i) (π j) (π.injective.ne h) := by
  rcases lt_or_gt_of_ne h with h|h
  · exact move_sort π h
  · have eqw {a b : Fin N} (hh : a ≠ b) : pairWire a b hh = pairWire b a hh.symm :=
      Fin.ext (idx_comm a b)
    rw [eqw h.ne.symm, move_sort π h, eqw (π.injective.ne h.ne)]

private theorem all_pairs {N} (r : Fin (num N)) :
    ∃ i j : Fin N, ∃ h : i ≠ j, r = pairWire i j h := by
  obtain ⟨i,j,h,he⟩ := idx_total r.isLt
  exact ⟨i,j,h.ne,Fin.ext he.symm⟩

private noncomputable def edgePerm {N} (π : Perm (Fin N)) : Perm (Fin (num N)) where
  toFun := move π
  invFun := move π.symm
  left_inv r := by obtain ⟨i,j,h,rfl⟩ := all_pairs r; simp only [move_pair, symm_apply_apply]
  right_inv r := by obtain ⟨i,j,h,rfl⟩ := all_pairs r; simp only [move_pair, apply_symm_apply]

private theorem perm_pair {N} (π : Perm (Fin N)) {i j : Fin N} (h : i ≠ j) :
    edgePerm π (pairWire i j h) = pairWire (π i) (π j) (π.injective.ne h) := move_pair π h

private theorem perm_mul {N} (a b : Perm (Fin N)) (r : Fin (num N)) :
    edgePerm (a*b) r = edgePerm a (edgePerm b r) := by
  obtain ⟨i,j,h,rfl⟩ := all_pairs r
  simp only [perm_pair, Perm.mul_apply]

private def relabel {n m} (a : Perm (Fin n)) (b : Perm (Fin m)) (hm : 0 < m) (l w : ℕ) :=
  if h : w < n then (a ⟨w,h⟩).val else
  if w < n+l*m then n+code ((w-n)/m) (b ⟨(w-n)%m,Nat.mod_lt _ hm⟩) else w

private theorem rel_in {n m} (a : Perm (Fin n)) (b : Perm (Fin m)) (hm : 0 < m) (l : ℕ)
    (r : Fin n) : relabel a b hm l r = a r := by simp [relabel]

private theorem rel_gate {n m} (a : Perm (Fin n)) (b : Perm (Fin m)) (hm : 0 < m)
    {l j : ℕ} (hj : j < l) (p : Fin m) :
    relabel a b hm l (n+code j p) = n+code j (b p) := by
  have hb := code_lt p hj
  have he : (code j p)/m = j := by
    simp [code, Nat.mul_comm j m, Nat.mul_add_div hm, Nat.div_eq_of_lt p.isLt]
  have hf : (code j p)%m = p.val := by simp [code, Nat.mod_eq_of_lt p.isLt]
  simp [relabel, hb, he, hf]

private theorem rel_top {n m} (a : Perm (Fin n)) (b : Perm (Fin m)) (hm : 0 < m) (l : ℕ) :
    relabel a b hm l (n+l*m) = n+l*m := by simp [relabel]

private theorem list_image (f : ℕ → ℕ) (l : List ℕ) :
    (l.map f).toFinset = l.toFinset.image f := by ext; simp

private theorem listEqPerm {a b : List ℕ} (e : a=b) : a.Perm b := by
  cases e
  exact List.Perm.refl _

private theorem sym_copy {N m} (act : Fin m → Perm (Fin (num N))) (C : Circuit)
    (hm : 0 < m) (basis : ∀ g ∈ C.gates, plainOp g.op) (π : Perm (Fin N))
    (b : Perm (Fin m)) (hb : ∀ p i, act (b p) i = edgePerm π (act p i)) :
    symmetry (make act C hm) π := by
  classical
  let n := num N
  let l := C.gates.length
  let a := edgePerm π
  let σ := relabel a b hm l
  let τ := relabel a.symm b.symm hm l
  have moveSlot (p : Fin m) (r : ℕ) (hr : r < n+l) :
      σ (slots act p r) = slots act (b p) r := by
    by_cases hi : r < num N
    · simp only [σ, slots, wire, dite_eq_left hi, rel_in, hb, a]
    · simp only [slots, wire, dite_eq_right hi, Nat.add_assoc]
      change relabel a b hm l (n+code (r-n) p) = n+code (r-n) (b p)
      exact rel_gate _ _ _ (by omega) _
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact (rel_in a b hm l (pairWire i j hij.ne)).trans
      (congrArg Fin.val (perm_pair π hij.ne))
  · intro w hl hh
    rcases gate_cases hl hh with ⟨j,p,rfl⟩ | rfl
    · have hs : σ (n+code j p) = n+code j (b p) := rel_gate _ _ _ j.isLt _
      change n ≤ σ (n+code j p) ∧ _
      rw [hs]
      obtain ⟨h₁,h₂⟩ := row_fields act C hm j p
      obtain ⟨h₃,h₄⟩ := row_fields act C hm j (b p)
      rw [h₁,h₂,h₃,h₄,make_len]
      refine ⟨by omega, by have := code_lt (b p) j.isLt; dsimp [n]; omega, rfl, ?_⟩
      apply listEqPerm
      simp only [row, List.map_map]
      apply List.map_congr_left
      intro r hr
      apply Eq.symm
      apply moveSlot
      have he := (norm_spec (n+j.val) C.gates[j.val] (basis _ (List.getElem_mem _))).1 r hr
      dsimp [l]; have := j.isLt; omega
    · have hs : σ (n+l*m) = n+l*m := rel_top _ _ _ _
      change n ≤ σ (n+l*m) ∧ _
      rw [hs,make_len]
      refine ⟨by omega, by dsimp [n,l]; omega, rfl, ?_⟩
      rw [(top_fields act C hm).2]
      unfold top
      split
      · next ho =>
          let f := fun p : Fin m => slots act p C.output
          have rep : (List.finRange m).Perm ((List.finRange m).map b) := by
            apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_finRange m) ((List.nodup_finRange m).map b.injective)
            ext i
            simp only [List.mem_toFinset,List.mem_map,List.mem_finRange,true_and,true_iff]
            exact b.surjective i
          have eq : (fun p => σ (f p)) = (fun p => f (b p)) := by funext p; exact moveSlot p _ ho
          change (List.ofFn f).Perm ((List.ofFn f).map σ)
          simpa only [List.ofFn_eq_map,List.map_map, Function.comp_def,eq] using rep.map f
      · simp
  · have inv (w : ℕ) (hw : w < n+(make act C hm).gates.length) : τ (σ w) = w := by
      by_cases h : w < n
      · let r : Fin n := ⟨w,h⟩
        change relabel a.symm b.symm hm l (relabel a b hm l r) = r.val
        rw [rel_in, rel_in, symm_apply_apply]
      rcases gate_cases (by omega) hw with ⟨j,p,rfl⟩ | rfl
      · change relabel a.symm b.symm hm l (relabel a b hm l (n+code j p)) = _
        rw [rel_gate _ _ _ j.isLt, rel_gate _ _ _ j.isLt, symm_apply_apply]
      · change relabel a.symm b.symm hm l (relabel a b hm l (n+l*m)) = _
        rw [rel_top, rel_top]
    intro w w' hw hw' he
    exact (inv w hw).symm.trans ((congrArg τ he).trans (inv w' hw'))
  · exact rel_top _ _ _ _

open CircuitLowerBounds Equiv

private def edgeVal {N} (y : Fin (num N) → Bool) (i j : Fin N) :=
  (List.ofFn y).getD (idx i j) false

private theorem edgeVal_eq {N} (y : Fin (num N) → Bool) {i j : Fin N} (h : i ≠ j) :
    edgeVal y i j = y (pairWire i j h) := by
  simp [edgeVal, List.getD_eq_getElem?_getD, pair_bound h, pairWire]

private theorem restrict_perm {N} (B : Finset (Fin N)) (π : Perm (Fin N))
    (h : ∀ v ∉ B, π v = v) : ∃ g : Perm (↥B), Perm.ofSubtype g = π := by
  have hmem (x : Fin N) : π x ∈ B ↔ x ∈ B := by
    by_cases hx : x ∈ B
    · constructor
      · exact fun _ => hx
      · intro _
        by_contra hn
        have e := π.injective (h (π x) hn)
        exact hn (e.symm ▸ hx)
    · simp [h x hx]
  exact ⟨π.subtypePerm hmem, Perm.ofSubtype_subtypePerm hmem (fun x hx => by
    by_contra hn
    exact hx (h x hn))⟩

theorem upper {N} (B : Finset (Fin N)) (S : ℕ) (f : (Fin (num N) → Bool) → Bool)
    (C : Circuit) (invar : ∀ π : Perm (Fin N), ∀ y z : Fin (num N) → Bool,
      (∀ i j : Fin N, i ≠ j → edgeVal z (π i) (π j) = edgeVal y i j) → f z = f y)
    (basis : ∀ g ∈ C.gates, plainOp g.op) (bound : C.size ≤ S)
    (hc : ∀ y, C.eval (List.ofFn y) = f y) :
    ∃ D : Circuit, early (num N) D ∧ plainC (num N) D ∧
    (∀ π : Perm (Fin N), (∀ v ∉ B, π v = v) → symmetry D π) ∧
    D.size ≤ B.card.factorial*S+1 ∧ ∀ y, D.eval (List.ofFn y) = f y := by
  classical
  let m := B.card.factorial
  have hm : 0 < m := Nat.factorial_pos _
  let e : Perm (↥B) ≃ Fin m := Fintype.equivFinOfCardEq (by simp [m, Fintype.card_perm])
  let act (p : Fin m) := edgePerm (Perm.ofSubtype (e.symm p))
  have he := valid_copies act C hm basis
  refine ⟨make act C hm, he.1, he.2, ?_, ?_, ?_⟩
  · intro π hπ
    obtain ⟨g,rfl⟩ := restrict_perm B π hπ
    refine sym_copy act C hm basis _ (e.permCongr (Equiv.mulLeft g)) ?_
    intro p i
    simp only [act, permCongr_apply, symm_apply_apply]
    change edgePerm (Perm.ofSubtype (g*e.symm p)) i = _
    rw [map_mul, perm_mul]
  · change (make act C hm).gates.length ≤ _
    rw [make_len, Nat.mul_comm]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ bound) _
  · apply make_eval act C hm basis f hc
    intro p y
    apply Eq.symm
    apply invar (Perm.ofSubtype (e.symm p))
    intro i j hij
    rw [edgeVal_eq _ ((Perm.ofSubtype (e.symm p)).injective.ne hij), edgeVal_eq _ hij]
    simp only [Function.comp_apply, act, perm_pair]

open CircuitLowerBounds Equiv


private def basisM (n : Nat) (D : Circuit) := ∀ w, n≤w → w<n+D.gates.length →
  opAt n D w ∈ ({GateOp.and,GateOp.or,GateOp.not,GateOp.maj} : Set GateOp) ∧
  (opAt n D w = GateOp.not → (reads n D w).length=1)
private def invariant {N : Nat} (f : (Fin (num N) → Bool) → Bool) :=
  ∀ π : Perm (Fin N), ∀ y z : Fin (num N) → Bool,
      (∀ i j : Fin N, i ≠ j → edgeVal z (π i) (π j) = edgeVal y i j) → f z = f y
private def fits {N : Nat} (B : Finset (Fin N)) (f : (Fin (num N) → Bool) → Bool) (budget : Nat) :=
  ∃ D : Circuit, early (num N) D ∧ basisM (num N) D ∧
    (∀ π : Perm (Fin N), (∀ v ∉ B, π v = v) → symmetry D π) ∧ D.size ≤ budget ∧
    ∀ y, D.eval (List.ofFn y) = f y
private theorem fitsMono {N} {B : Finset (Fin N)} {f p q} (hk : p ≤ q) (h : fits B f p) : fits B f q := by
  obtain ⟨D,he,hb,hs,hc,hf⟩ := h; exact ⟨D,he,hb,hs,hc.trans hk,hf⟩
theorem factorialFits {N S} (B : Finset (Fin N)) {f} (inv : invariant f) (small : MetaComplexity.HasCircuitSize (num N) f S) : fits B f (B.card.factorial*S+1) := by
  obtain ⟨C,hb,hs,hf⟩ := small
  obtain ⟨D,he,hd,hg,sz,good⟩ := upper B S f C inv (fun g hg => (hb g hg).1) hs hf
  refine ⟨D,he,?_,hg,sz,good⟩
  intro w lo hi
  obtain ⟨old,hn⟩ := hd w lo hi
  refine ⟨?_,hn⟩
  simp only [plainOp, Set.mem_insert_iff, Set.mem_singleton_iff] at old ⊢
  tauto
private theorem factBound {m M : Nat} (h : m ≤ M) : m.factorial ≤ M^m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.factorial_succ,pow_succ]; simpa [Nat.mul_comm] using Nat.mul_le_mul h (ih (by omega))
theorem smallBlock {N S k} (B : Finset (Fin N)) {f} (inv : invariant f) (small : MetaComplexity.HasCircuitSize (num N) f S) (tiny : B.card ≤ 2^k) : fits B f (2^(k*B.card)*(N+S+2)) := by
  apply fitsMono _ (factorialFits B inv small)
  have fac := factBound tiny
  rw [← pow_mul] at fac
  have h₁ := Nat.mul_le_mul_right S fac
  have h₂ : 0 < 2^(k*B.card) := by positivity
  nlinarith

private def budget (c d m N S : Nat) := 2^(c*m)*(N+S+2)^d
private def simulates : Prop := ∃ c d : Nat, ∀ (N : Nat) (B : Finset (Fin N)) (S : Nat)
    (f : (Fin (num N) → Bool) → Bool), invariant f →
      MetaComplexity.HasCircuitSize (num N) f S → fits B f (budget c d B.card N S)
private def hard (k N : Nat) (B : Finset (Fin N)) (S : Nat) (f : (Fin (num N) → Bool) → Bool) :=
  invariant f ∧ MetaComplexity.HasCircuitSize (num N) f S ∧ ¬fits B f (budget k k B.card N S)
private theorem budgetMonotone {c d e g : Nat} (h : c≤e) (j : d≤g) (m N S : Nat) :
    budget c d m N S ≤ budget e g m N S :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_right m h))
    (Nat.pow_le_pow_right (by omega : 0<N+S+2) j)
private theorem diagonal : ¬simulates ↔ ∀ k, ∃ N B S f, hard k N B S f := by
  classical
  constructor
  · intro denied k
    by_contra none
    apply denied
    refine ⟨k,k,?_⟩
    intro N B S f i s
    by_contra miss
    exact none ⟨N,B,S,f,i,s,miss⟩
  · rintro h ⟨c,d,small⟩
    obtain ⟨N,B,S,f,i,s,miss⟩ := h (max c d)
    exact miss (fitsMono (budgetMonotone (Nat.le_max_left _ _) (Nat.le_max_right _ _) _ _ _) (small N B S f i s))
private theorem hardWindow (k : Nat) {N B S f} (h : hard (k+2) N B S f) :
    2^k < B.card ∧ (N+S+2)^(k+1)<B.card.factorial ∧ hard k N B S f := by
  obtain ⟨i,s,miss⟩ := h
  have fail : B.card.factorial*S+1 > budget (k+2) (k+2) B.card N S := by
    by_contra! e
    exact miss (fitsMono e (factorialFits B i s))
  have positive : 0<2^((k+2)*B.card) := by positivity
  have bound : (N+S+2)^(k+2) ≤ B.card.factorial*S := calc
    _ ≤ budget (k+2) (k+2) B.card N S := by
      unfold budget
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right ((N+S+2)^(k+2)) (show 1 ≤ 2^((k+2)*B.card) by omega)
    _ ≤ _ := by omega
  constructor
  · by_contra! e
    have tiny : B.card ≤ 2^(k+2) := e.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have sim := smallBlock (k:=k+2) B i s tiny
    apply miss
    apply fitsMono _ sim
    apply Nat.mul_le_mul_left
    calc
      N+S+2 = (N+S+2)^1 := by simp
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  constructor
  · rw [pow_succ] at bound
    by_contra! e
    have le := bound.trans (Nat.mul_le_mul_right S e)
    have pos : 0<(N+S+2)^(k+1) := by positivity
    have strict := Nat.mul_lt_mul_of_pos_left (show S<N+S+2 by omega) pos
    omega
  · exact ⟨i,s,fun low => miss (fitsMono (budgetMonotone (by omega : k≤k+2) (by omega : k≤k+2) _ _ _) low)⟩

theorem necessaryAndSufficient : (¬ (∃ c d : ℕ, ∀ (N : ℕ) (B : Finset (Fin N)) (S : ℕ) (f : (Fin (N * (N - 1) / 2) → Bool) → Bool),
    let n := N * (N - 1) / 2
    let op := fun (D : PEqualNP.CircuitLowerBounds.Circuit) (w : ℕ) =>
      (D.gates.map PEqualNP.CircuitLowerBounds.Gate.op).getD (w - n) PEqualNP.CircuitLowerBounds.GateOp.and
    let rd := fun (D : PEqualNP.CircuitLowerBounds.Circuit) (w : ℕ) =>
      (D.gates.map PEqualNP.CircuitLowerBounds.Gate.inputs).getD (w - n) []
    let Earlier := fun (D : PEqualNP.CircuitLowerBounds.Circuit) =>
      ∀ w : ℕ, n ≤ w → w < n + D.gates.length → ∀ r ∈ rd D w, r < w
    let Basis := fun (D : PEqualNP.CircuitLowerBounds.Circuit) =>
      ∀ w : ℕ, n ≤ w → w < n + D.gates.length →
        op D w ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or, PEqualNP.CircuitLowerBounds.GateOp.not, PEqualNP.CircuitLowerBounds.GateOp.maj} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
        (op D w = PEqualNP.CircuitLowerBounds.GateOp.not → (rd D w).length = 1)
    let Sym := fun (D : PEqualNP.CircuitLowerBounds.Circuit) (π : Equiv.Perm (Fin N)) => ∃ σ : ℕ → ℕ,
      (∀ i j : Fin N, i < j →
        σ (PEqualNP.UniformTemplate.pairIdx (i : ℕ) (j : ℕ)) = PEqualNP.UniformTemplate.pairIdx ((π i : Fin N) : ℕ) ((π j : Fin N) : ℕ)) ∧
      (∀ w : ℕ, n ≤ w → w < n + D.gates.length → n ≤ σ w ∧ σ w < n + D.gates.length ∧
        op D (σ w) = op D w ∧ List.Perm (rd D (σ w)) ((rd D w).map σ)) ∧
      (∀ w w' : ℕ, w < n + D.gates.length → w' < n + D.gates.length → σ w = σ w' → w = w') ∧
      σ D.output = D.output
    let edge := fun (y : Fin n → Bool) (i j : Fin N) =>
      (List.ofFn y).getD (PEqualNP.UniformTemplate.pairIdx (i : ℕ) (j : ℕ)) false;
    (∀ (π : Equiv.Perm (Fin N)) (y z : Fin n → Bool),
      (∀ i j : Fin N, i ≠ j → edge z (π i) (π j) = edge y i j) → f z = f y) →
    PEqualNP.MetaComplexity.HasCircuitSize n f S →
    ∃ D : PEqualNP.CircuitLowerBounds.Circuit, Earlier D ∧ Basis D ∧
      (∀ π : Equiv.Perm (Fin N), (∀ v : Fin N, v ∉ B → π v = v) → Sym D π) ∧
      D.size ≤ 2 ^ (c * B.card) * (N + S + 2) ^ d ∧
      ∀ y : Fin n → Bool, D.eval (List.ofFn y) = f y)) ↔ ∀ k : Nat, ∃ N : Nat, ∃ B : Finset (Fin N), ∃ S : Nat, ∃ f : (Fin (num N) → Bool) → Bool, 2^k < B.card ∧ (N+S+2)^(k+1)<B.card.factorial ∧ hard k N B S f := by
  change (¬ simulates) ↔ _
  constructor
  · intro denied k
    obtain ⟨N,B,S,f,h⟩ := diagonal.mp denied (k+2)
    exact ⟨N,B,S,f,hardWindow k h⟩
  · intro allk
    apply diagonal.mpr
    intro k
    obtain ⟨N,B,S,f,_,_,h⟩ := allk k
    exact ⟨N,B,S,f,h⟩
end PEqualNP.Outside.Chart171441
