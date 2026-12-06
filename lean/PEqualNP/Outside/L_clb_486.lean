import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_486_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev width (n : ℕ) := n + n*n

private def value (g : Gate) (x : List Bool) : Bool :=
  g.op.eval (g.inputs.map fun i => x.getD i false)

private def step (x : List Bool) (g : Gate) : List Bool := x ++ [value g x]

private theorem run_length (gs : List Gate) (x : List Bool) :
    (gs.foldl step x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons a gs ih => simp [ih, step, Nat.add_comm, Nat.add_left_comm]

private theorem run_get (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (gs.foldl step x).getD i false = x.getD i false := by
  induction gs generalizing x with
  | nil => rfl
  | cons a gs ih =>
    rw [List.foldl_cons, ih _ (by simp [step]; omega)]
    exact List.getD_append _ _ _ _ hi

abbrev flat {m n : ℕ} (f : Fin m → Fin n → Bool) : List Bool :=
  (List.ofFn (fun i => List.ofFn (f i))).flatten

theorem flat_length {m n : ℕ} (f : Fin m → Fin n → Bool) :
    (flat f).length = m*n := by
  induction m with
  | zero => simp
  | succ m ih =>
    unfold flat
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, List.length_ofFn]
    change n+(flat (fun a => f a.succ)).length = (m+1)*n
    rw [ih]
    simp [Nat.succ_mul, Nat.add_comm]

theorem ofFn_get {m : ℕ} (x : Fin m → Bool) (i : Fin m) :
    (List.ofFn x).getD i.val false = x i := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

theorem flat_get {m n : ℕ} (f : Fin m → Fin n → Bool) (i : Fin m) (p : Fin n) :
    (flat f).getD (i.val*n+p.val) false = f i p := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    unfold flat
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add]
      rw [List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact p.isLt)]
      exact ofFn_get (f 0) p
    · have hi : (List.ofFn (f 0)).length ≤ (Fin.succ k).val*n+p.val := by
        simp [Nat.succ_mul]
        omega
      rw [List.getD_append_right _ _ _ _ hi, List.length_ofFn]
      rw [show (Fin.succ k).val*n+p.val-n = k.val*n+p.val by
        rw [Fin.val_succ, Nat.succ_mul]; omega]
      exact ih (fun a => f a.succ) k

abbrev data {n : ℕ} (x : Fin n → Bool) : List Bool :=
  List.ofFn x ++ flat (fun (i p : Fin n) => xor (x i) (x p))

theorem data_length {n : ℕ} (x : Fin n → Bool) : (data x).length = width n := by
  unfold data
  rw [List.length_append, List.length_ofFn, flat_length]

theorem data_pos {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    (data x).getD i.val false = x i := by
  rw [List.getD_append _ _ _ _ (by simp)]
  exact ofFn_get x i

theorem data_xor {n : ℕ} (x : Fin n → Bool) (i a : Fin n) :
    (data x).getD (n+i.val*n+a.val) false = xor (x i) (x a) := by
  rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_ofFn,
    show n+i.val*n+a.val-n = i.val*n+a.val by omega]
  exact flat_get (fun i p => xor (x i) (x p)) i a

private theorem xor_lt {n i a : ℕ} (hi : i < n) (ha : a < n) :
    n+i*n+a < width n := by
  have h := Nat.mul_le_mul_right n (show i+1 ≤ n by omega)
  rw [Nat.add_mul, Nat.one_mul] at h
  change n+i*n+a < n+n*n
  omega

private theorem n_le_width (n : ℕ) : n ≤ width n := Nat.le_add_right _ _

def wire (n base a j i : ℕ) (neg : Bool) : ℕ :=
  if i < n then
    if neg then n+i*n+a else i
  else if i < n+j then
    base+2*(i-n)+(if neg then 1 else 0)
  else
    if neg then a else n+a*n+a

theorem wire_lt {n base a j i : ℕ} (ha : a < n) (hbase : width n ≤ base) (neg : Bool) :
    wire n base a j i neg < base+2*j := by
  have hwidth := n_le_width n
  by_cases hi : i < n
  · have hw := xor_lt hi ha
    cases neg <;> simp [wire, hi] <;> omega
  · by_cases hj : i < n+j
    · cases neg <;> simp [wire, hi, hj] <;> omega
    · have hq := xor_lt ha ha
      cases neg <;> simp [wire, hi, hj] <;> omega

def pair (n base a j : ℕ) (g : Gate) : Gate × Gate :=
  let p := fun i => wire n base a j i false
  let q := fun i => wire n base a j i true
  match g.op with
  | .and => (⟨.and, g.inputs.map p⟩, ⟨.or, g.inputs.map q⟩)
  | .or => (⟨.or, g.inputs.map p⟩, ⟨.and, g.inputs.map q⟩)
  | .not => (⟨.or, [g.inputs.headD (n+j)].map q⟩, ⟨.or, [g.inputs.headD (n+j)].map p⟩)
  | .mod _ => (⟨.or, []⟩, ⟨.or, []⟩)
  | .maj => (⟨.or, []⟩, ⟨.or, []⟩)

abbrev Good (g : Gate) :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

abbrev Mono (g : Gate) :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem pair_mono (n base a j : ℕ) (g : Gate) (h : g.inputs.length ≤ 2) :
    Mono (pair n base a j g).1 ∧ Mono (pair n base a j g).2 := by
  cases g with
  | mk op xs => cases op <;> simp [Mono, pair, h]

theorem pair_read2 {n base a j : ℕ} (ha : a < n) (hbase : width n ≤ base) (g : Gate) :
    ∀ i ∈ (pair n base a j g).2.inputs, i < base+2*j := by
  have mapLt (l : List ℕ) (b : Bool) :
      ∀ i ∈ l.map (fun k => wire n base a j k b), i < base+2*j := by
    intro i hi
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hi
    exact wire_lt ha hbase b
  cases g with
  | mk op xs =>
    cases op <;> first
    | exact mapLt _ _
    | simp [pair]

def agree (n base a j : ℕ) (x y : List Bool) : Prop :=
  ∀ i, y.getD (wire n base a j i false) false = x.getD i false ∧
    y.getD (wire n base a j i true) false = !(x.getD i false)

theorem agree_start {n base : ℕ} (x : Fin n → Bool) (a : Fin n)
    (ha : x a = true) (y : List Bool)
    (hpre : ∀ i < width n, y.getD i false = (data x).getD i false) :
    agree n base a.val 0 (List.ofFn x) y := by
  intro i
  have hwidth := n_le_width n
  by_cases hi : i < n
  · let z : Fin n := ⟨i,hi⟩
    have hxp := ofFn_get x z
    have hp : y.getD i false = x z := (hpre _ (by omega)).trans (data_pos x z)
    have hn : y.getD (n+i*n+a.val) false = !(x z) := by
      rw [hpre _ (xor_lt hi a.isLt), data_xor x z a, ha]
      cases x z <;> rfl
    simp only [wire, if_pos hi, Bool.false_eq_true, if_false, if_true]
    exact ⟨hp.trans hxp.symm, hn.trans (congrArg Bool.not hxp.symm)⟩
  · have hd : (List.ofFn x).getD i false = false :=
      List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt hi)
    have h0 : y.getD (n+a.val*n+a.val) false = false := by
      rw [hpre _ (xor_lt a.isLt a.isLt), data_xor x a a, ha]
      rfl
    have h1 : y.getD a.val false = true :=
      (hpre _ (by have := a.isLt; omega)).trans ((data_pos x a).trans ha)
    simp only [wire, Nat.add_zero, hi, if_false, Bool.false_eq_true, if_true]
    rw [hd, h0, h1]
    decide

private theorem demorgan (l : List Bool) :
    (l.map Bool.not).any id = !(l.all id) ∧
    (l.map Bool.not).all id = !(l.any id) := by
  induction l with
  | nil => decide
  | cons b l ih => cases b <;> simp [ih.1, ih.2]

private theorem pair_values {n base a j : ℕ} (x y : List Bool) (hl : x.length = n+j)
    (h : agree n base a j x y) (g : Gate) (hg : Good g) :
    value (pair n base a j g).1 y = value g x ∧
    value (pair n base a j g).2 y = !(value g x) := by
  have mp (l : List ℕ) :
      (l.map (fun i => wire n base a j i false)).map (fun i => y.getD i false) =
        l.map (fun i => x.getD i false) := by
    rw [List.map_map]
    exact List.map_congr_left fun i _ => (h i).1
  have mq (l : List ℕ) :
      (l.map (fun i => wire n base a j i true)).map (fun i => y.getD i false) =
        (l.map (fun i => x.getD i false)).map Bool.not := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun i _ => (h i).2
  cases g with
  | mk op xs =>
    have hop := hg.1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · constructor
      · simp only [pair, value, GateOp.eval, mp]
      · simp only [pair, value, GateOp.eval, mq]
        exact (demorgan _).1
    · constructor
      · simp only [pair, value, GateOp.eval, mp]
      · simp only [pair, value, GateOp.eval, mq]
        exact (demorgan _).2
    · cases xs with
      | nil =>
        have hz : x.getD (n+j) false = false := List.getD_eq_default _ _ hl.le
        have hp := (h (n+j)).1
        have hq := (h (n+j)).2
        rw [hz] at hp hq
        simpa [pair, value, GateOp.eval] using And.intro hq hp
      | cons i l =>
        simpa [pair, value, GateOp.eval] using And.intro (h i).2 (h i).1

theorem run_pair {n base a j : ℕ} (ha : a < n) (hbase : width n ≤ base)
    (x y : List Bool) (hl : x.length = n+j) (hy : y.length = base+2*j)
    (h : agree n base a j x y) (g : Gate) (hg : Good g) :
    ([ (pair n base a j g).1, (pair n base a j g).2 ].foldl step y) =
      y ++ [value g x, !(value g x)] := by
  let p := pair n base a j g
  have hpp := pair_values x y hl h g hg
  have same : value p.2 (y ++ [value p.1 y]) = value p.2 y := by
    unfold value
    congr 1
    apply List.map_congr_left
    intro i hi
    exact List.getD_append _ _ _ _ (hy.symm ▸ pair_read2 ha hbase g i hi)
  change (y ++ [value p.1 y]) ++ [value p.2 (y ++ [value p.1 y])] = _
  rw [same, hpp.1, hpp.2, List.append_assoc]
  rfl

theorem agree_next {n base a j : ℕ} (ha : a < n) (hbase : width n ≤ base)
    (x y : List Bool) (hl : x.length = n+j) (hy : y.length = base+2*j)
    (h : agree n base a j x y) (b : Bool) :
    agree n base a (j+1) (x ++ [b]) (y ++ [b,!b]) := by
  intro i
  rcases lt_trichotomy i (n+j) with hi | hi | hi
  · have he (v : Bool) : wire n base a (j+1) i v = wire n base a j i v := by
      simp [wire, hi, show i < n+(j+1) by omega]
    rw [he, he]
    rw [List.getD_append y _ _ _ (hy.symm ▸ wire_lt ha hbase false),
      List.getD_append y _ _ _ (hy.symm ▸ wire_lt ha hbase true),
      List.getD_append x _ _ _ (hl.symm ▸ hi)]
    exact h i
  · have h0 : wire n base a (j+1) i false = y.length := by
      simp [wire, show ¬ i<n by omega, show i<n+(j+1) by omega]
      omega
    have h1 : wire n base a (j+1) i true = y.length+1 := by
      simp [wire, show ¬ i<n by omega, show i<n+(j+1) by omega]
      omega
    rw [h0, h1, List.getD_append_right _ _ _ _ (by omega),
      List.getD_append_right _ _ _ _ (by omega),
      List.getD_append_right _ _ _ _ (by omega)]
    simp [show i-x.length=0 by omega, show y.length+1-y.length = 1 by omega]
  · have he (v : Bool) : wire n base a (j+1) i v = wire n base a j i v := by
      simp [wire, show ¬ i<n by omega, show ¬ i<n+j by omega,
        show ¬ i<n+(j+1) by omega]
    rw [he, he]
    rw [List.getD_append y _ _ _ (hy.symm ▸ wire_lt ha hbase false),
      List.getD_append y _ _ _ (hy.symm ▸ wire_lt ha hbase true),
      List.getD_eq_default (x++[b]) false (show (x++[b]).length ≤ i by simp; omega)]
    have hpair := h i
    rw [List.getD_eq_default x false (show x.length ≤ i by omega)] at hpair
    exact hpair

def rails (n base a : ℕ) (j : ℕ) : List Gate → List Gate
  | [] => []
  | g::gs => [(pair n base a j g).1, (pair n base a j g).2] ++ rails n base a (j+1) gs

theorem railsLen (n base a j : ℕ) (gs : List Gate) :
    (rails n base a j gs).length = 2*gs.length := by
  induction gs generalizing j with
  | nil => rfl
  | cons g gs ih =>
    simp [rails, ih]
    omega

theorem railsMono (n base a j : ℕ) (gs : List Gate) (h : ∀ g ∈ gs, Good g) :
    ∀ g ∈ rails n base a j gs, Mono g := by
  induction gs generalizing j with
  | nil => simp [rails]
  | cons g gs ih =>
    intro t ht
    simp only [rails, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with (rfl | rfl) | ht
    · exact (pair_mono n base a j g (h g (by simp)).2).1
    · exact (pair_mono n base a j g (h g (by simp)).2).2
    · exact ih _ (fun t ht => h t (by simp [ht])) t ht

theorem railsRun {n base a : ℕ} (ha : a < n) (hbase : width n ≤ base)
    (gs : List Gate) (hgs : ∀ g ∈ gs, Good g) (j : ℕ) (x y : List Bool)
    (hl : x.length = n+j) (hy : y.length = base+2*j) (h : agree n base a j x y) :
    agree n base a (j+gs.length) (gs.foldl step x) ((rails n base a j gs).foldl step y) := by
  induction gs generalizing j x y with
  | nil => simpa [rails] using h
  | cons g gs ih =>
    rw [rails, List.foldl_append, List.foldl_cons,
      run_pair ha hbase x y hl hy h g (hgs g (by simp))]
    have hnew := agree_next ha hbase x y hl hy h (value g x)
    have hc := ih (fun t ht => hgs t (by simp [ht])) (j+1)
      (step x g) (y ++ [value g x, !(value g x)])
      (by simp [step, hl]; omega) (by simp [hy]; omega) hnew
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc

private theorem n_lt_width {n : ℕ} (hn : 0 < n) : n < width n := by
  change n < n+n*n
  have := Nat.mul_pos hn hn
  omega

private theorem data_zero {n : ℕ} (hn : 0 < n) (x : Fin n → Bool) :
    (data x).getD n false = false := by
  let z : Fin n := ⟨0,hn⟩
  have hz : xor (x z) (x z) = false := by cases x z <;> rfl
  simpa [z, hz] using data_xor x z z

def outWire (n k : ℕ) : ℕ := if k=0 then n else width n+k-1

private theorem outWire_lt {n k : ℕ} (hn : 0 < n) : outWire n k < width n+k := by
  have h := n_lt_width hn
  unfold outWire
  split <;> omega

private def useAnchor (n base a : ℕ) (C : Circuit) : Gate :=
  ⟨.and, [a, wire n base a C.gates.length C.output false]⟩

private def combine (p q : ℕ) : Gate := ⟨.or,[p,q]⟩

def weave (C : Circuit) (n : ℕ) : List (Fin n) → List Gate
  | [] => []
  | a::as =>
    let old := weave C n as
    let base := width n+old.length
    old ++ rails n base a.val 0 C.gates ++
      [useAnchor n base a.val C, combine (outWire n old.length) (base+2*C.gates.length)]

theorem weaveLen (C : Circuit) (n : ℕ) (as : List (Fin n)) :
    (weave C n as).length = as.length*(2*C.gates.length+2) := by
  induction as with
  | nil => simp [weave]
  | cons a as ih =>
    simp only [weave, List.length_append, railsLen, List.length_cons, List.length_nil,
      Nat.zero_add, ih, Nat.add_mul, Nat.one_mul]
    omega

theorem weaveMono (C : Circuit) (n : ℕ) (as : List (Fin n)) (h : FanInTwo C) :
    ∀ g ∈ weave C n as, Mono g := by
  induction as with
  | nil => simp [weave]
  | cons a as ih =>
    intro g hg
    simp only [weave, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with (hg | hg) | rfl | rfl
    · exact ih _ hg
    · exact railsMono _ _ _ _ _ h g hg
    · simp [useAnchor, Mono]
    · simp [combine, Mono]

theorem branchValue {n base : ℕ} (C : Circuit) (hC : FanInTwo C)
    (x : Fin n → Bool) (a : Fin n) (y : List Bool)
    (hbase : width n ≤ base) (hy : y.length = base)
    (hpre : ∀ i < width n, y.getD i false = (data x).getD i false) :
    value (useAnchor n base a.val C) ((rails n base a.val 0 C.gates).foldl step y) =
      (x a && C.eval (List.ofFn x)) := by
  let r := (rails n base a.val 0 C.gates).foldl step y
  have ha' : a.val < width n := a.isLt.trans_le (n_le_width n)
  have ha : r.getD a.val false = x a :=
    (run_get _ _ _ (hy.symm ▸ ha'.trans_le hbase)).trans
      ((hpre _ ha').trans (data_pos x a))
  change (r.getD a.val false && (r.getD (wire n base a.val C.gates.length C.output false) false && true)) = _
  rw [ha, Bool.and_true]
  cases hv : x a with
  | false => rfl
  | true =>
    have h := railsRun a.isLt hbase C.gates hC 0 (List.ofFn x) y
      (by simp) (by simpa using hy) (agree_start x a hv y hpre)
    have ht := (h C.output).1
    change r.getD (wire n base a.val (0+C.gates.length) C.output false) false =
      C.eval (List.ofFn x) at ht
    rwa [Nat.zero_add] at ht

theorem weaveRun {n : ℕ} (hn : 0 < n) (C : Circuit) (hC : FanInTwo C)
    (x : Fin n → Bool) (as : List (Fin n)) :
    ((weave C n as).foldl step (data x)).getD (outWire n (weave C n as).length) false =
        (as.any x && C.eval (List.ofFn x)) := by
  induction as with
  | nil => simpa [weave, outWire] using data_zero hn x
  | cons a as ih =>
    let old := weave C n as
    let base := width n+old.length
    let y := old.foldl step (data x)
    let r := (rails n base a.val 0 C.gates).foldl step y
    let g₁ := useAnchor n base a.val C
    let g₂ := combine (outWire n old.length) (base+2*C.gates.length)
    let z := step r g₁
    have hy : y.length = base := by
      change (old.foldl step (data x)).length = width n+old.length
      rw [run_length, data_length]
    have hr : r.length = base+2*C.gates.length := by
      simp [r, railsLen, run_length, hy]
    have hz : z.length = r.length+1 := by simp [z, step]
    have hpre (i : ℕ) (hi : i < width n) :
        y.getD i false = (data x).getD i false :=
      run_get _ _ _ (by rw [data_length]; exact hi)
    have hab := branchValue C hC x a y (by dsimp [base]; omega) hy hpre
    have prevLt : outWire n old.length < y.length := hy.symm ▸ outWire_lt hn
    have hp : z.getD (outWire n old.length) false = (as.any x && C.eval (List.ofFn x)) := by
      change (r ++ [value g₁ r]).getD (outWire n old.length) false = _
      rw [List.getD_append _ _ _ _ (by rw [hr, ← hy]; omega), run_get _ _ _ prevLt]
      exact ih
    have hq : z.getD (base+2*C.gates.length) false = (x a && C.eval (List.ofFn x)) := by
      change (r ++ [value g₁ r]).getD (base+2*C.gates.length) false = _
      rw [← hr, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
      exact hab
    have hopen :
        (weave C n (a::as)).foldl step (data x) = z ++ [value g₂ z] := by
      simp only [weave, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rfl
    have hout : outWire n (weave C n (a::as)).length = z.length := by
      have hlen : (weave C n (a::as)).length = old.length+2*C.gates.length+2 := by
        simp [weave, old, railsLen, Nat.add_assoc]
      have hpos : (weave C n (a::as)).length ≠ 0 := by omega
      rw [outWire, if_neg hpos, hlen, hz, hr]
      dsimp [base]
      omega
    rw [hopen, hout, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
    change (z.getD (outWire n old.length) false ||
      (z.getD (base+2*C.gates.length) false || false)) = _
    rw [hp, hq, Bool.or_false, List.any_cons]
    cases as.any x <;> cases x a <;> cases C.eval (List.ofFn x) <;> decide

end PEqualNP.Outside.L_clb_486_aux

open PEqualNP.Outside.L_clb_486_aux in
theorem PEqualNP.Outside.L_clb_486 :
    ∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit),
  1 ≤ n → PEqualNP.MetaComplexity.FanInTwo C →
  C.eval (List.replicate n false) = false →
  ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 M ∧ M.size ≤ 2 * n * C.size + 2 * n ∧
    ∀ x : Fin n → Bool,
      M.eval (List.ofFn x ++
        (List.ofFn (fun i : Fin n => List.ofFn (fun p : Fin n => xor (x i) (x p)))).flatten)
        = C.eval (List.ofFn x) := by
  intro n C hn hC hzero
  let all : List (Fin n) := List.ofFn id
  let gs := weave C n all
  refine ⟨⟨gs,outWire n gs.length⟩, weaveMono C n all hC, ?_, ?_⟩
  · change gs.length ≤ 2*n*C.gates.length+2*n
    unfold gs
    rw [weaveLen]
    simp only [all, List.length_ofFn]
    exact le_of_eq (by ring)
  · intro x
    have h := weaveRun hn C hC x all
    change ((weave C n all).foldl step (data x)).getD
      (outWire n (weave C n all).length) false = _
    rw [h]
    by_cases hx : ∃ i, x i = true
    · obtain ⟨i,hi⟩ := hx
      have ha : all.any x = true := List.any_eq_true.mpr ⟨i, by simp [all], hi⟩
      simp [ha]
    · have hx' : x = fun _ => false := by
        funext i
        exact Bool.eq_false_of_not_eq_true (fun h => hx ⟨i,h⟩)
      rw [hx', List.ofFn_const, hzero]
      simp
