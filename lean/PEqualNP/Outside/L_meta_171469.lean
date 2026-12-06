import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171469

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def run (gs : List Gate) (x : List Bool) : List Bool :=
  (⟨gs, 0⟩ : Circuit).wires x

theorem run_append (gs hs : List Gate) (x : List Bool) :
    run (gs ++ hs) x = run hs (run gs x) := by
  simp only [run, Circuit.wires, List.foldl_append]

theorem run_length (gs : List Gate) (x : List Bool) :
    (run gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    change (run gs (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)])).length = _
    rw [ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem run_read (gs : List Gate) (x : List Bool) {i : ℕ} (hi : i < x.length) :
    (run gs x).getD i false = x.getD i false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    change (run gs (x ++ [g.op.eval (g.inputs.map fun j => x.getD j false)])).getD i false = _
    rw [ih _ (by simp only [List.length_append]; omega), List.getD_append _ _ _ _ hi]

theorem read_tail (a t : List Bool) (i : ℕ) :
    (a ++ t).getD (a.length + i) false = t.getD i false := by
  rw [List.getD_append_right _ _ _ _ (by omega)]
  simp

theorem read_ofFn {n : ℕ} (f : Fin n → Bool) (i : Fin n) :
    (List.ofFn f).getD i.val false = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]
  simp

theorem run_parallel (hs : List Gate) (z : List Bool)
    (hr : ∀ g ∈ hs, ∀ i ∈ g.inputs, i < z.length) (j : ℕ) (hj : j < hs.length) :
    (run hs z).getD (z.length + j) false =
      (hs[j]).op.eval ((hs[j]).inputs.map fun i => z.getD i false) := by
  induction hs generalizing z j with
  | nil => simp at hj
  | cons h hs ih =>
    have hv : h.op.eval (h.inputs.map fun i => z.getD i false) =
        h.op.eval (h.inputs.map fun i => z.getD i false) := rfl
    change (run hs (z ++ [h.op.eval (h.inputs.map fun i => z.getD i false)])).getD _ false = _
    cases j with
    | zero =>
      rw [run_read _ _ (by simp)]
      simp
    | succ j =>
      have hr' : ∀ g ∈ hs, ∀ i ∈ g.inputs,
          i < (z ++ [h.op.eval (h.inputs.map fun i => z.getD i false)]).length := by
        intro g hg i hi
        have := hr g (List.mem_cons_of_mem _ hg) i hi
        simp; omega
      have := ih (z ++ [h.op.eval (h.inputs.map fun i => z.getD i false)]) hr' j
        (by simpa using hj)
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      rw [show z.length + (j + 1) = z.length + 1 + j by omega, this]
      simp only [List.getElem_cons_succ]
      congr 1
      apply List.map_congr_left
      intro i hi
      exact List.getD_append _ _ _ _ (hr _ (List.mem_cons_of_mem _ (List.getElem_mem _)) i hi)

theorem tableIndex_succ {k : ℕ} (f : Fin (k + 1) → Bool) :
    tableIndex f = tableIndex (fun i : Fin k => f i.castSucc) + (if f (Fin.last k) = true then 2 ^ k else 0) := by
  unfold tableIndex
  rw [Fin.sum_univ_castSucc]
  simp

theorem tableIndex_lt {k : ℕ} (f : Fin k → Bool) : tableIndex f < 2 ^ k := by
  induction k with
  | zero => simp [tableIndex]
  | succ k ih =>
    rw [tableIndex_succ]
    have := ih (fun i : Fin k => f i.castSucc)
    rw [pow_succ]
    split <;> omega

def andGate (a b : ℕ) : Gate := ⟨.and, [a, b]⟩

def notGate (a : ℕ) : Gate := ⟨.not, [a]⟩

def Ok2 (gs : List Gate) : Prop :=
  ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem decoder (k : ℕ) : ∀ (base : ℕ) (b : Fin k → ℕ), (∀ i, b i < base) →
    ∃ (gs : List Gate) (w : Fin (2 ^ k) → ℕ), Ok2 gs ∧ gs.length + 1 ≤ 2 * 2 ^ k + k ∧
      (∀ u, w u < base + gs.length) ∧
      ∀ y : List Bool, y.length = base → ∀ u : Fin (2 ^ k),
        (run gs y).getD (w u) false = decide (tableIndex (fun i => y.getD (b i) false) = u.val) := by
  induction k with
  | zero =>
    intro base b _
    refine ⟨[⟨.and, []⟩], fun _ => base, ?_, by simp, fun _ => by simp, ?_⟩
    · intro g hg
      simp at hg
      subst hg
      simp
    · intro y hy u
      have hu : u.val = 0 := by have := u.isLt; simp at this; omega
      rw [hu]
      simp [run, Circuit.wires, tableIndex, GateOp.eval, ← hy]
  | succ k ih =>
    intro base b hb
    obtain ⟨gs, w, hok, hlen, hw, hval⟩ := ih base (fun i => b i.castSucc) (fun i => hb _)
    let P := base + gs.length
    let hs : List Gate := List.ofFn (fun u : Fin (2 ^ (k + 1)) =>
      andGate (w ⟨u.val % 2 ^ k, Nat.mod_lt _ (by positivity)⟩)
        (if u.val < 2 ^ k then P else b (Fin.last k)))
    refine ⟨gs ++ [notGate (b (Fin.last k))] ++ hs, fun u => P + 1 + u.val, ?_, ?_, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_append, List.mem_singleton] at hg
      rcases hg with (hg | hg) | hg
      · exact hok g hg
      · subst hg; simp [notGate]
      · simp only [hs, List.mem_ofFn] at hg
        obtain ⟨u, rfl⟩ := hg
        simp [andGate]
    · simp only [List.length_append, List.length_cons, List.length_nil, hs, List.length_ofFn]
      rw [pow_succ]
      omega
    · intro u
      simp only [List.length_append, List.length_cons, List.length_nil, hs, List.length_ofFn, P]
      have := u.isLt
      omega
    · intro y hy u
      have hgsl : (run gs y).length = P := by rw [run_length, hy]
      let c := y.getD (b (Fin.last k)) false
      let z1 := run gs y ++ [!c]
      have hz1 : run (gs ++ [notGate (b (Fin.last k))]) y = z1 := by
        rw [run_append]
        simp only [run, Circuit.wires, List.foldl_cons, List.foldl_nil, notGate, List.map_cons,
          List.map_nil, GateOp.eval, List.headD_cons, z1, c]
        congr 3
        exact run_read gs y (by rw [hy]; exact hb _)
      have hz1l : z1.length = P + 1 := by simp [z1, hgsl]
      have hread : ∀ i, i < P → z1.getD i false = (run gs y).getD i false := by
        intro i hi
        exact List.getD_append _ _ _ _ (by rw [hgsl]; exact hi)
      have hP : z1.getD P false = !c := by
        rw [← hgsl]; simp [z1]
      have hc : z1.getD (b (Fin.last k)) false = c := by
        rw [hread _ (by have := hb (Fin.last k); omega)]
        exact run_read gs y (by rw [hy]; exact hb _)
      have hT : ∀ m : Fin (2 ^ k), z1.getD (w m) false =
          decide (tableIndex (fun i : Fin k => y.getD (b i.castSucc) false) = m.val) := by
        intro m
        rw [hread _ (hw m)]
        exact hval y hy m
      rw [run_append, hz1]
      have hpar := run_parallel hs z1 (by
        intro g hg i hi
        simp only [hs, List.mem_ofFn] at hg
        obtain ⟨v, rfl⟩ := hg
        simp only [andGate, List.mem_cons, List.mem_nil_iff, or_false] at hi
        rw [hz1l]
        rcases hi with rfl | rfl
        · have := hw ⟨v.val % 2 ^ k, Nat.mod_lt _ (by positivity)⟩
          omega
        · split
          · omega
          · have := hb (Fin.last k); omega) u.val (by simp [hs])
      rw [hz1l] at hpar
      change (run hs z1).getD (P + 1 + u.val) false = _
      rw [hpar]
      simp only [hs, List.getElem_ofFn, andGate, List.map_cons, List.map_nil, GateOp.eval,
        List.all_cons, List.all_nil, id, Bool.and_true]
      rw [hT, tableIndex_succ]
      have hTl := tableIndex_lt (fun i : Fin k => y.getD (b i.castSucc) false)
      have hu : u.val < 2 ^ k * 2 := by have h1 := u.isLt; have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k; omega
      change (decide (tableIndex (fun i : Fin k => y.getD (b i.castSucc) false) = u.val % 2 ^ k) &&
        z1.getD (if u.val < 2 ^ k then P else b (Fin.last k)) false) =
        decide (tableIndex (fun i : Fin k => y.getD (b i.castSucc) false) +
          (if c = true then 2 ^ k else 0) = u.val)
      generalize tableIndex (fun i : Fin k => y.getD (b i.castSucc) false) = T at hTl ⊢
      split
      · rename_i h1
        rw [hP, Nat.mod_eq_of_lt h1]
        cases c
        · simp
        · simp; omega
      · rename_i h1
        rw [hc]
        have hm : u.val % 2 ^ k = u.val - 2 ^ k := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hm]
        cases c <;> simp <;> omega

def liftWire (n base limit : ℕ) (w : Fin n → ℕ) (i : ℕ) : ℕ :=
  if h : i < n then w ⟨i, h⟩ else base + min (i - n) limit

def liftGate (n base limit : ℕ) (w : Fin n → ℕ) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (liftWire n base limit w)⟩

theorem run_lift {n base limit : ℕ} {w : Fin n → ℕ} {x y : List Bool}
    (hx : x.length = n) (hy : y.length = base) (hw : ∀ i, w i < base)
    (hread : ∀ i, y.getD (w i) false = x.getD i.val false)
    (gs : List Gate) (t : List Bool) (ht : t.length + gs.length ≤ limit) (i : ℕ) :
    (run (gs.map (liftGate n base limit w)) (y ++ t)).getD (liftWire n base limit w i) false =
      (run gs (x ++ t)).getD i false := by
  have reads (t : List Bool) (hlen : t.length ≤ limit) (j : ℕ) :
      (y ++ t).getD (liftWire n base limit w j) false = (x ++ t).getD j false := by
    unfold liftWire
    split
    · rename_i hj
      rw [List.getD_append _ _ _ _ (hy ▸ hw ⟨j, hj⟩),
        List.getD_append _ _ _ _ (hx ▸ hj)]
      exact hread ⟨j, hj⟩
    · rename_i hj
      rw [← hy, read_tail, List.getD_append_right _ _ _ _ (by omega), hx]
      by_cases h : j - n ≤ limit
      · rw [Nat.min_eq_left h]
      · rw [Nat.min_eq_right (by omega), List.getD_eq_default _ _ (by omega),
          List.getD_eq_default _ _ (by omega)]
  induction gs generalizing t with
  | nil => exact reads t (by simpa using ht) i
  | cons g gs ih =>
    let z := g.op.eval (g.inputs.map fun j => (x ++ t).getD j false)
    have ht' : t.length ≤ limit := by omega
    have hz : g.op.eval (g.inputs.map ((fun j => (y ++ t).getD j false) ∘
        liftWire n base limit w)) = z := by
      apply congrArg g.op.eval
      apply List.map_congr_left
      intro j _
      exact reads t ht' j
    change (run (gs.map (liftGate n base limit w))
      ((y ++ t) ++ [g.op.eval (((g.inputs.map (liftWire n base limit w)).map
        fun j => (y ++ t).getD j false))])).getD _ false =
        (run gs ((x ++ t) ++ [z])).getD i false
    simp only [List.map_map, hz, List.append_assoc]
    apply ih (t ++ [z])
    simp only [List.length_append, List.length_cons, List.length_nil] at *
    omega

theorem convert (k s : ℕ) (A : Fin (2 ^ k) → Fin (2 ^ k) → Bool) (h : RepSizeAtMost A s) :
    HasCircuitSize (k + k) (adjFun A) (s + 4 * 2 ^ k + 2 * k) := by
  obtain ⟨C, hm, hs, hrep⟩ := h
  obtain ⟨gsL, wL, okL, lenL, hwL, valL⟩ :=
    decoder k (k + k) (fun i => i.val) (fun i => by have := i.isLt; omega)
  obtain ⟨gsR, wR, okR, lenR, hwR, valR⟩ :=
    decoder k (k + k + gsL.length) (fun j => k + j.val) (fun j => by have := j.isLt; omega)
  let n := 2 ^ k + 2 ^ k
  let base := k + k + gsL.length + gsR.length
  let w : Fin n → ℕ := fun i =>
    if h : i.val < 2 ^ k then wL ⟨i.val, h⟩ else wR ⟨i.val - 2 ^ k, by have := i.isLt; omega⟩
  let limit := C.gates.length
  refine ⟨⟨gsL ++ gsR ++ C.gates.map (liftGate n base limit w), liftWire n base limit w C.output⟩,
    ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append, List.mem_map] at hg
    rcases hg with (hg | hg) | ⟨g', hg', rfl⟩
    · exact okL g hg
    · exact okR g hg
    · have := hm g' hg'
      refine ⟨?_, by simpa [liftGate] using this.2⟩
      have h1 := this.1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 ⊢
      simp only [liftGate]
      tauto
  · simp only [Circuit.size, List.length_append, List.length_map] at hs ⊢
    omega
  · intro x
    let y0 := List.ofFn x
    have hy0 : y0.length = k + k := by simp [y0]
    let TL := tableIndex fun i : Fin k => x (Fin.castAdd k i)
    let TR := tableIndex fun j : Fin k => x (Fin.natAdd k j)
    have hTL : TL < 2 ^ k := tableIndex_lt _
    have hTR : TR < 2 ^ k := tableIndex_lt _
    let u : Fin (2 ^ k) := Fin.ofNat (2 ^ k) TL
    let v : Fin (2 ^ k) := Fin.ofNat (2 ^ k) TR
    have hadj : adjFun A x = A u v := rfl
    rw [hadj, ← hrep u v]
    change (run (gsL ++ gsR ++ C.gates.map (liftGate n base limit w)) y0).getD _ false =
      (run C.gates (oneEach u v)).getD C.output false
    rw [run_append, run_append]
    have hz0 : (run gsL y0).length = k + k + gsL.length := by rw [run_length, hy0]
    have hy : (run gsR (run gsL y0)).length = base := by
      rw [run_length, hz0]
    have hx : (oneEach u v).length = n := by simp [oneEach, n]
    have hw : ∀ i, w i < base := by
      intro i
      simp only [w]
      split
      · have := hwL ⟨i.val, by assumption⟩; omega
      · have := hwR ⟨i.val - 2 ^ k, by have := i.isLt; omega⟩; omega
    have hread : ∀ i : Fin n, (run gsR (run gsL y0)).getD (w i) false =
        (oneEach u v).getD i.val false := by
      intro i
      simp only [w]
      split
      · rename_i hi
        rw [run_read _ _ (by rw [hz0]; exact hwL _), valL y0 hy0]
        have hL : (fun j : Fin k => y0.getD j.val false) = fun j => x (Fin.castAdd k j) := by
          funext j
          exact read_ofFn x (Fin.castAdd k j)
        rw [hL]
        simp only [oneEach]
        rw [List.getD_append _ _ _ _ (by simpa using hi),
          read_ofFn (fun j : Fin (2 ^ k) => decide (j = u)) ⟨i.val, hi⟩]
        simp only [u, Fin.ext_iff, Fin.val_ofNat, Nat.mod_eq_of_lt hTL]
        simp only [decide_eq_decide]; exact eq_comm
      · rename_i hi
        rw [valR (run gsL y0) hz0]
        have hR : (fun j : Fin k => (run gsL y0).getD (k + j.val) false) =
            fun j => x (Fin.natAdd k j) := by
          funext j
          rw [run_read _ _ (by rw [hy0]; omega)]
          exact read_ofFn x (Fin.natAdd k j)
        rw [hR]
        simp only [oneEach]
        rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_ofFn,
          read_ofFn (fun j : Fin (2 ^ k) => decide (j = v)) ⟨i.val - 2 ^ k, by have := i.isLt; omega⟩]
        simp only [v, Fin.ext_iff, Fin.val_ofNat, Nat.mod_eq_of_lt hTR]
        simp only [decide_eq_decide]; exact eq_comm
    have := run_lift (limit := limit) hx hy hw hread C.gates [] (by simp [limit]) C.output
    simpa using this

end PEqualNP.Outside.L_meta_171469

theorem PEqualNP.Outside.L_meta_171469 : (∀ (k d : ℕ) (A : Fin (2 ^ k) → Fin (2 ^ k) → Bool),
  ¬ PEqualNP.MetaComplexity.HasCircuitSize (k + k) (PEqualNP.Represents.adjFun A) (8 * 2 ^ k + 2 ^ k / d + 2 * k) →
  ¬ PEqualNP.Represents.RepSizeAtMost A (4 * 2 ^ k + 2 ^ k / d)) := by
  intro k d A hn hr
  apply hn
  obtain ⟨C, h1, h2, h3⟩ := PEqualNP.Outside.L_meta_171469.convert k _ A hr
  exact ⟨C, h1, by omega, h3⟩
