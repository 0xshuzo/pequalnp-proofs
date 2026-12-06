import PEqualNP.Defs

namespace PEqualNP.Outside.Threshold171441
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


private def ports (n k : Nat) : List Nat :=
  List.ofFn (fun i : Fin n => i.val) ++ List.replicate n n ++ List.replicate (2*k) (n+1)
private def counter (n k : Nat) : Circuit :=
  ⟨[⟨.and, []⟩, ⟨.or, []⟩, ⟨.maj, ports n k⟩], n+2⟩
private def basisM (n : Nat) (D : Circuit) := ∀ w, n≤w → w<n+D.gates.length →
  opAt n D w ∈ ({GateOp.and,GateOp.or,GateOp.not,GateOp.maj} : Set GateOp) ∧
  (opAt n D w = GateOp.not → (reads n D w).length=1)
private theorem counterCases {n k w : Nat} (h₁ : n≤w) (h₂ : w<n+(counter n k).gates.length) : w=n ∨ w=n+1 ∨ w=n+2 := by
  change w < n+3 at h₂
  omega
private theorem ports_lt {n k r : Nat} (m : r∈ports n k) : r<n+2 := by
  simp only [ports,List.mem_append,List.mem_ofFn,List.mem_replicate] at m
  rcases m with ((⟨i,rfl⟩|m)|m)
  · have := i.isLt; omega
  · obtain ⟨_,e⟩ := m; omega
  · obtain ⟨_,e⟩ := m; omega
private theorem counterBasis (n k : Nat) : early n (counter n k) ∧ basisM n (counter n k) := by
  constructor
  · intro w h₁ h₂ r m
    rcases counterCases h₁ h₂ with rfl|rfl|rfl <;> simp [reads,counter] at m
    exact ports_lt m
  · intro w h₁ h₂
    rcases counterCases h₁ h₂ with rfl|rfl|rfl <;> simp [opAt,counter]
private theorem ofFn_reorder {m : Nat} (p : Perm (Fin m)) (f : Fin m → Nat) :
    (List.ofFn f).Perm (List.ofFn (fun i => f (p i))) := by
  have rep : (List.finRange m).Perm ((List.finRange m).map p) := by
    apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_finRange _) ((List.nodup_finRange _).map p.injective)
    ext i
    simp only [List.mem_toFinset,List.mem_map,List.mem_finRange,true_and,true_iff]
    exact p.surjective i
  simpa only [List.ofFn_eq_map,List.map_map,Function.comp_def] using rep.map f
private theorem counterSym {N} (k : Nat) (π : Perm (Fin N)) : symmetry (counter (num N) k) π := by
  let n := num N
  let p := edgePerm π
  let σ (w : Nat) := if h : w<n then (p ⟨w,h⟩).val else w
  have fixed (w : Nat) (h : n≤w) : σ w=w := by simp [σ, Nat.not_lt_of_ge h]
  have input (i : Fin n) : σ i.val=(p i).val := by simp [σ,i.isLt]
  have pp : (ports n k).Perm ((ports n k).map σ) := by
    let a := List.ofFn (fun i : Fin n => i.val)
    have e : a.map σ = List.ofFn (fun i : Fin n => (p i).val) := by
      simp only [a,List.map_ofFn,Function.comp_def,input]
    have h : a.Perm (a.map σ) := e ▸ ofFn_reorder p (fun i => i.val)
    have ha := (h.append_right (List.replicate n n)).append_right (List.replicate (2*k) (n+1))
    simpa only [ports,List.map_append,List.map_replicate, fixed n (by omega),fixed (n+1) (by omega),a] using ha
  refine ⟨σ,?_,?_,?_,fixed _ (by change n≤n+2; omega)⟩
  · intro i j hij
    exact (input (pairWire i j hij.ne)).trans (congrArg Fin.val (perm_pair π hij.ne))
  · intro w h₁ h₂
    have eq := fixed w h₁
    rw [eq]
    refine ⟨h₁,h₂,rfl,?_⟩
    rcases counterCases h₁ h₂ with rfl|rfl|rfl <;> simp [reads,counter]
    exact pp
  · intro u v _ _ e
    by_cases hu : u<n
    · have hpu := (p ⟨u,hu⟩).isLt
      by_cases hv : v<n
      · exact congrArg Fin.val (p.injective (Fin.ext (by simpa [σ,hu,hv] using e)))
      · rw [fixed v (by omega)] at e
        simp [σ,hu] at e
        omega
    · rw [fixed u (by omega)] at e
      by_cases hv : v<n
      · have hpv := (p ⟨v,hv⟩).isLt; simp [σ,hv] at e; omega
      · rwa [fixed v (by omega)] at e
private theorem counterEval {n} (k : Nat) (y : Fin n → Bool) :
    (counter n k).eval (List.ofFn y) = decide (k ≤ (List.ofFn y).count true) := by
  let C := counter n k
  have ht : atWire C y n = true := by simpa [C,counter,GateOp.eval] using at_gate C y ⟨0,by change 0<3; decide⟩
  have hf : atWire C y (n+1) = false := by simpa [C,counter,GateOp.eval] using at_gate C y ⟨1,by change 1<3; decide⟩
  let read (r : Nat) := if r<n+2 then atWire C y r else false
  have ir (i : Fin n) : read i.val = y i := by
    have hi := i.isLt
    simp [read,show i.val<n+2 by omega,at_input]
  have rr : (ports n k).map read = List.ofFn y ++ List.replicate n true ++ List.replicate (2*k) false := by
    simp only [ports,List.map_append,List.map_replicate,List.map_ofFn,Function.comp_def,ir]
    simp [read,ht,hf]
  have e := at_gate C y ⟨2,by change 2<3; decide⟩
  change atWire C y (n+2) = GateOp.maj.eval ((ports n k).map read) at e
  change atWire C y (n+2) = _
  rw [e,rr]
  simp only [GateOp.eval,List.length_append,List.length_ofFn,List.length_replicate,List.count_append]
  have absent (m : Nat) : (List.replicate m false).count true = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ]; exact ih
  rw [absent]
  congr 1
  simp <;> omega

-- This strengthens the plain-basis promise to the posted majority basis, where it has an explicit counterexample.
theorem threshold (N k : Nat) :
    ∃ D : Circuit, early (num N) D ∧ basisM (num N) D ∧ (∀ π : Perm (Fin N), symmetry D π) ∧ D.size=3 ∧
      ∀ y : Fin (num N) → Bool, D.eval (List.ofFn y) = decide (k ≤ (List.ofFn y).count true) :=
  ⟨counter (num N) k,(counterBasis _ _).1,(counterBasis _ _).2,counterSym k,rfl,counterEval k⟩

theorem promiseCounterexample : ∃ D : Circuit, ∃ y z : Fin (num 16) → Bool,
    early (num 16) D ∧ basisM (num 16) D ∧ (∀ π : Perm (Fin 16), symmetry D π) ∧
    (∀ i j : Fin 16, i<j → (List.ofFn y).getD (idx i j) false = decide (j.val+1<8)) ∧
    (∀ i j : Fin 16, i<j → (List.ofFn z).getD (idx i j) false = decide (j.val<8)) ∧
    D.eval (List.ofFn y) ≠ D.eval (List.ofFn z) ∧ D.size < 2^(min (8-1) (16-8)/4+1) := by
  let y : Fin (num 16) → Bool := fun i => decide (i.val<21)
  let z : Fin (num 16) → Bool := fun i => decide (i.val<28)
  obtain ⟨D,he,hb,hs,sz,ev⟩ := threshold 16 28
  refine ⟨D,y,z,he,hb,hs,by decide +kernel,by decide +kernel,?_,?_⟩
  · rw [ev y, ev z]; decide +kernel
  · rw [sz]; decide
end PEqualNP.Outside.Threshold171441
