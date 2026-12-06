import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_25865_aux

namespace CircuitLists
open PEqualNP.CircuitLowerBounds

def run (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = run C.gates x := rfl

theorem run_append (a b : List Gate) (w : List Bool) : run (a ++ b) w = run b (run a w) := by
  unfold run; rw [List.foldl_append]

theorem run_nil (w : List Bool) : run [] w = w := rfl

theorem run_singleton (g : Gate) (w : List Bool) :
    run [g] w = w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)] := rfl

theorem run_prefix (gs : List Gate) :
    ∀ w : List Bool, ∃ t, run gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [run]⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, ?_⟩
    · rw [show g :: gs = [g] ++ gs from rfl, run_append, run_singleton, ht]; simp
    · simp [hl]

theorem run_length (gs : List Gate) (w : List Bool) : (run gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := run_prefix gs w
  rw [ht, List.length_append, hl]

theorem getD_run (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (run gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := run_prefix gs w
  rw [ht]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem getD_snoc_length (l : List Bool) (a : Bool) : (l ++ [a]).getD l.length false = a := by
  simp

theorem getD_ofFn {n : ℕ} (x : Fin n → Bool) (v : ℕ) (h : v < n) :
    (List.ofFn x).getD v false = x ⟨v, h⟩ := by
  simp [List.getD_eq_getElem?_getD, h]

end CircuitLists

namespace GraySelector130990
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open CircuitLists (run run_append run_length getD_run)

structure Stage where
  row : Nat
  delta : Nat
  flip : Bool

def read (w : List Bool) (i : Nat) : Bool := w.getD i false

def model (w : List Bool) (stages : List Stage) (seed : Bool) : Bool :=
  stages.foldr (fun st acc => if read w st.row then st.flip else
    Bool.xor (read w st.delta) acc) seed

def deltas (w : List Bool) (stages : List Stage) : Bool :=
  stages.foldr (fun st acc => Bool.xor (read w st.delta) acc) false

theorem model_absent (w : List Bool) (gs : List Stage) (x : Bool)
    (ha : ∀ st ∈ gs, read w st.row = false) :
    model w gs x = Bool.xor (deltas w gs) x := by
  induction gs with
  | nil => cases x <;> rfl
  | cons st gs ih =>
    have hs := ha st (by simp)
    have ht := ih (fun a h => ha a (by simp [h]))
    simp only [model, List.foldr_cons, hs, Bool.false_eq_true, ↓reduceIte]
    change Bool.xor (read w st.delta) (model w gs x) =
      Bool.xor (Bool.xor (read w st.delta) (deltas w gs)) x
    rw [ht, Bool.xor_assoc]

theorem model_selected (w : List Bool) (pre : List Stage) (st : Stage)
    (rest : List Stage) (x : Bool)
    (ha : ∀ a ∈ pre, read w a.row = false) (hs : read w st.row = true) :
    model w (pre ++ st :: rest) x = Bool.xor (deltas w pre) st.flip := by
  induction pre with
  | nil => simp [model, deltas, hs]
  | cons a pre ih =>
    have h := ha a (by simp)
    simp only [List.cons_append, model, List.foldr_cons, h, Bool.false_eq_true, ↓reduceIte]
    change Bool.xor (read w a.delta) (model w (pre ++ st :: rest) x) =
      Bool.xor (Bool.xor (read w a.delta) (deltas w pre)) st.flip
    rw [ih (fun b hb => ha b (by simp [hb])), Bool.xor_assoc]

def stageGates (start acc : Nat) (st : Stage) : List Gate :=
  [⟨.mod 2, [st.delta, acc]⟩,
   ⟨.not, [start]⟩,
   ⟨.not, [st.row]⟩,
   if st.flip then ⟨.or, [st.row, start + 1]⟩ else ⟨.and, [start + 2, start + 1]⟩]

def build (n seed : Nat) : List Stage → List Gate × Nat
  | [] => ([], seed)
  | st :: rest =>
    let prev := build n seed rest
    let next := n + prev.1.length
    (prev.1 ++ stageGates next prev.2 st, next + 3)

theorem run_step (w : List Bool) (g : Gate) :
    run [g] w = w ++ [g.op.eval (g.inputs.map fun i => read w i)] := by rfl

theorem stage_eval (w : List Bool) (acc : Nat) (st : Stage)
    (_ha : acc < w.length) (hr : st.row < w.length) (_hd : st.delta < w.length) :
    read (run (stageGates w.length acc st) w) (w.length+3) =
       if read w st.row then st.flip else Bool.xor (read w st.delta) (read w acc) := by
  let n := w.length
  let x := read w st.row
  let a := read w st.delta
  let b := read w acc
  let z := GateOp.eval (.mod 2) [a, b]
  let p := w ++ [z, !z, !x]
  have hrow (xs : List Bool) : read (w ++ xs) st.row = x :=
    List.getD_append _ _ _ _ hr
  have atNext (xs : List Bool) (v : Bool) :
      read (xs ++ [v]) xs.length = v :=
    CircuitLists.getD_snoc_length _ _
  have h1 : run [⟨.mod 2, [st.delta, acc]⟩] w = w ++ [z] := rfl
  have h2 : run [⟨.not, [n]⟩] (w ++ [z]) = w ++ [z, !z] := by
    rw [run_step]
    change (w ++ [z]) ++ [!read (w ++ [z]) w.length] = w ++ [z, !z]
    rw [atNext w z, List.append_assoc]
    rfl
  have h3 : run [⟨.not, [st.row]⟩] (w ++ [z, !z]) = p := by
    rw [run_step]
    change (w ++ [z, !z]) ++ [!read (w ++ [z, !z]) st.row] = p
    rw [hrow, List.append_assoc]
    rfl
  have hp : p.length = n + 3 := by simp [p, n]
  have hq1 : read p (n + 1) = !z := by
    change (w ++ [z, !z, !x]).getD (n + 1) false = !z
    rw [List.getD_append_right _ _ _ _ (by dsimp [n]; omega)]
    have e : n + 1 - w.length = 1 := by dsimp [n]; omega
    rw [e]
    rfl
  have hq2 : read p (n + 2) = !x := by
    change (w ++ [z, !z, !x]).getD (n + 2) false = !x
    rw [List.getD_append_right _ _ _ _ (by dsimp [n]; omega)]
    have e : n + 2 - w.length = 2 := by dsimp [n]; omega
    rw [e]
    rfl
  let last : Gate := if st.flip then ⟨.or, [st.row, n + 1]⟩ else
    ⟨.and, [n + 2, n + 1]⟩
  change read (run ([⟨.mod 2, [st.delta, acc]⟩] ++ [⟨.not, [n]⟩] ++
    [⟨.not, [st.row]⟩] ++ [last]) w) (n + 3) = _
  rw [run_append, run_append, run_append, h1, h2, h3, run_step, ← hp, atNext]
  have hx : read p st.row = x := hrow _
  have hxor : ∀ y z : Bool, (!(GateOp.eval (.mod 2) [y, z])) = Bool.xor y z := by decide
  have hz : (!z) = Bool.xor a b := hxor a b
  change _ = if x then st.flip else Bool.xor a b
  cases hf : st.flip <;> simp only [hf, Bool.false_eq_true, ↓reduceIte, List.map_cons,
    List.map_nil, hq1, hq2, hx, hz, GateOp.eval, last]
  all_goals cases x <;> cases Bool.xor a b <;> rfl

theorem build_output (n seed : Nat) (hseed : seed < n) (rows : List Stage) :
    (build n seed rows).2 < n + (build n seed rows).1.length := by
  cases rows with
  | nil => simpa [build] using hseed
  | cons st rest =>
    have hlength (s a : Nat) : (stageGates s a st).length = 4 := by
      simp [stageGates]
    simp only [build, List.length_append, hlength]
    omega

theorem build_eval (w : List Bool) (seed : Nat) (rows : List Stage) (hseed : seed < w.length)
    (bounds : ∀ st ∈ rows, st.row < w.length ∧ st.delta < w.length) :
    read (run (build w.length seed rows).1 w) (build w.length seed rows).2 =
      model w rows (read w seed) := by
  induction rows with
  | nil => rfl
  | cons st rest ih =>
    have hb := bounds st (by simp)
    let prev := build w.length seed rest
    have prevOut := build_output w.length seed hseed rest
    have len : (run prev.1 w).length = w.length + prev.1.length := run_length _ _
    rw [build, run_append, ← len, stage_eval _ _ _ (by simpa [len, prev] using prevOut)
      (by rw [len]; omega) (by rw [len]; omega)]
    have original (a : Nat) (ha : a < w.length) :
        read (run prev.1 w) a = read w a := getD_run _ _ _ ha
    rw [original st.row hb.1, original st.delta hb.2]
    change (if read w st.row then st.flip else Bool.xor (read w st.delta)
      (read (run prev.1 w) prev.2)) = _
    rw [ih (fun st hm => bounds st (by simp [hm]))]
    rfl

theorem count_binary (n seed : Nat) (rows : List Stage) :
    (build n seed rows).1.countP (fun g => g.inputs.length == 2) = 2 * rows.length := by
  induction rows with
  | nil => rfl
  | cons st rest ih =>
    have stage_count (s a : Nat) :
        (stageGates s a st).countP (fun g => g.inputs.length == 2) = 2 := by
      cases hf : st.flip <;> simp [stageGates, hf]
    simp only [build, List.countP_append, ih, stage_count, List.length_cons]
    omega

def Reads (n : Nat) (gs : List Gate) : Prop :=
  NestedCover.ReadsBack n ⟨gs, 0⟩

theorem reads_append {n : Nat} {gs tail : List Gate}
    (hg : Reads n gs) (ht : Reads (n + gs.length) tail) :
    Reads n (gs ++ tail) := by
  intro j hj a ha
  change a ∈ ((gs ++ tail).getD j ⟨.or, []⟩).inputs at ha
  by_cases h : j < gs.length
  · rw [List.getD_append _ _ _ _ h] at ha
    exact hg j h a ha
  · rw [List.getD_append_right _ _ _ _ (by omega)] at ha
    have hj' : j < gs.length + tail.length := by simpa using hj
    have hjt : j - gs.length < tail.length := by omega
    have ha' := ht (j - gs.length) hjt a ha
    omega

theorem stage_reads (n acc : Nat) (st : Stage)
    (ha : acc < n) (hr : st.row < n) (hd : st.delta < n) :
    Reads n (stageGates n acc st) := by
  intro j hj a hit
  have hj' : j < 4 := by simpa [stageGates] using hj
  clear hj
  change a ∈ ((stageGates n acc st).getD j ⟨.or, []⟩).inputs at hit
  interval_cases j <;> cases hf : st.flip <;>
    simp [stageGates, hf] at hit <;> rcases hit with h | h <;> omega

theorem build_reads (n seed : Nat) (hseed : seed < n) (rows : List Stage)
    (hb : ∀ st ∈ rows, st.row < n ∧ st.delta < n) :
    Reads n (build n seed rows).1 := by
  induction rows with
  | nil =>
    intro j hj
    simp [build] at hj
  | cons st rest ih =>
    have hs := hb st (by simp)
    apply reads_append (ih (fun a hm => hb a (by simp [hm])))
    exact stage_reads _ _ st (build_output n seed hseed rest) (by omega) (by omega)

theorem build_arity (n seed : Nat) (rows : List Stage) :
    ∀ g ∈ (build n seed rows).1, g.inputs.length ≤ 2 := by
  induction rows with
  | nil => simp [build]
  | cons st rest ih =>
    intro g hg
    simp only [build, List.mem_append] at hg
    rcases hg with hg | hg
    · exact ih g hg
    · cases hf : st.flip <;> simp [stageGates, hf] at hg <;>
        rcases hg with rfl | rfl | rfl | rfl <;> simp

end GraySelector130990

namespace GrayParity130990

open scoped BigOperators

def dot {k : Nat} (a q : Fin k → Bool) : Bool :=
  ((Finset.univ.filter fun i => a i && q i).card % 2 == 1)

theorem card_split {k : Nat} (z : Fin k) (a q : Fin k → Bool) :
    (Finset.univ.filter fun i => a i && q i).card =
      ((Finset.univ.erase z).filter fun i => a i && q i).card +
        (if a z && q z then 1 else 0) := by
  classical
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ z), Finset.filter_insert]
  have hz : z ∉ ((Finset.univ.erase z).filter fun i => a i && q i) := by simp
  cases hv : a z && q z <;> simp [hv, Finset.card_insert_of_notMem hz]

theorem parity_toggle (n : Nat) :
    Bool.xor (n % 2 == 1) ((n + 1) % 2 == 1) = true := by
  by_cases hi : n % 2 = 1
  · have hj : (n+1) % 2 = 0 := by omega
    simp [hi, hj]
  · have hi0 : n % 2 = 0 := by omega
    have hj : (n+1) % 2 = 1 := by omega
    simp [hi0, hj]

theorem dot_flip {k : Nat} (a b q : Fin k → Bool) (z : Fin k)
    (different : a z ≠ b z) (same : ∀ i, i ≠ z → a i = b i) :
    Bool.xor (dot a q) (dot b q) = q z := by
  have hin :
      ((Finset.univ.erase z).filter fun i => a i && q i) =
        ((Finset.univ.erase z).filter fun i => b i && q i) := by
    ext i
    by_cases hi : i = z
    · simp [hi]
    · simp [same i hi]
  unfold dot
  rw [card_split z a q, card_split z b q, hin]
  cases ha : a z <;> cases hb : b z <;> cases hq : q z <;>
    simp_all [parity_toggle, Bool.xor_comm]

theorem unique_flip {k : Nat} (a b : Fin k → Bool)
    (h : (Finset.univ.filter fun i => a i ≠ b i).card = 1) :
    ∃ z : Fin k, ∀ q : Fin k → Bool, Bool.xor (dot a q) (dot b q) = q z := by
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp h
  refine ⟨z, fun q => dot_flip a b q z ?_ ?_⟩
  · have mem : z ∈ Finset.univ.filter (fun i => a i ≠ b i) := by rw [hz]; simp
    exact (Finset.mem_filter.mp mem).2
  · intro i hi
    by_contra hdiff
    have mem : i ∈ Finset.univ.filter (fun i => a i ≠ b i) := by simp [hdiff]
    rw [hz, Finset.mem_singleton] at mem
    exact hi mem

theorem xor_seed {A : Type} (f : A → Bool) (xs : List A) (q : Bool) :
    xs.foldr (fun x y => Bool.xor (f x) y) q =
      Bool.xor (xs.foldr (fun x y => Bool.xor (f x) y) false) q := by
  induction xs with
  | nil => cases q <;> rfl
  | cons a xs ih => simp only [List.foldr_cons, ih, Bool.xor_assoc]

theorem telescope (f : Nat → Bool) (n : Nat) :
    (List.range n).foldr (fun i q => Bool.xor (Bool.xor (f i) (f (i+1))) q) false =
      Bool.xor (f 0) (f n) := by
  induction n with
  | zero => cases f 0 <;> rfl
  | succ n ih =>
    rw [List.range_succ, List.foldr_append]
    simp only [List.foldr_cons, List.foldr_nil, Bool.xor_false]
    rw [xor_seed, ih, Bool.xor_assoc, ← Bool.xor_assoc (f n), Bool.xor_self, Bool.false_xor]

end GrayParity130990

namespace TailError130990

variable {I J : Type} [Fintype I] [Fintype J]
variable [DecidableEq I]

def majority (tail : Finset I) (T : I → J → Bool) (j : J) : Bool :=
  decide ((tail.filter (fun u => T u j = false)).card ≤
    (tail.filter (fun u => T u j = true)).card)

theorem tail_column (tail : Finset I) (T : I → J → Bool) (j : J) :
    (tail.filter (fun u => majority tail T j ≠ T u j)).card =
      min (tail.filter (fun u => T u j = true)).card
        (tail.filter (fun u => T u j = false)).card := by
  by_cases h : (tail.filter (fun u => T u j = false)).card ≤
      (tail.filter (fun u => T u j = true)).card
  · have he : majority tail T j = true := by simp [majority, h]
    rw [min_eq_right h, he]
    congr 1
    ext u
    cases hv : T u j <;> simp [hv]
  · have he : majority tail T j = false := by simp [majority, h]
    rw [min_eq_left (by omega), he]
    congr 1
    ext u
    cases hv : T u j <;> simp [hv]

theorem total_error (tail : Finset I) (T value : I → J → Bool)
    (ht : ∀ u ∈ tail, ∀ j, value u j = majority tail T j)
    (ho : ∀ u ∉ tail, ∀ j, value u j = T u j) :
    ((Finset.univ : Finset (I × J)).filter fun z => value z.1 z.2 ≠ T z.1 z.2).card =
      ∑ j : J, min (tail.filter (fun u => T u j = true)).card
        (tail.filter (fun u => T u j = false)).card := by
  rw [Finset.card_filter]
  rw [← Finset.univ_product_univ, Finset.sum_product_right]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.card_filter, ← tail_column tail T j]
  congr 1
  ext u
  by_cases hu : u ∈ tail
  · simp [hu, ht u hu j]
  · simp [hu, ho u hu j]

end TailError130990

namespace XorExtend130990
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open CircuitLists (run run_append run_length getD_run getD_snoc_length)
open GraySelector130990 (Reads read reads_append run_step)

def xorGates (start a b : Nat) : List Gate :=
  [⟨.mod 2, [a, b]⟩, ⟨.not, [start]⟩]

theorem xor_eval (w : List Bool) (a b : Nat) :
    read (run (xorGates w.length a b) w) (w.length + 1) =
      Bool.xor (read w a) (read w b) := by
  let q := GateOp.eval (.mod 2) [read w a, read w b]
  have h1 : run [⟨.mod 2, [a,b]⟩] w = w ++ [q] := rfl
  change read (run ([⟨.mod 2, [a,b]⟩] ++ [⟨.not, [w.length]⟩]) w) (w.length + 1) = _
  rw [run_append, h1, run_step]
  change read ((w ++ [q]) ++ [!read (w ++ [q]) w.length]) (w.length + 1) = _
  have hlen : (w ++ [q]).length = w.length + 1 := by simp
  rw [← hlen, show read ((w ++ [q]) ++ [!read (w ++ [q]) w.length]) (w ++ [q]).length =
    !read (w ++ [q]) w.length from getD_snoc_length _ _]
  have hRead : read (w ++ [q]) w.length = q := getD_snoc_length _ _
  rw [hRead]
  have h : ∀ x y : Bool, (!(GateOp.eval (.mod 2) [x,y])) = Bool.xor x y := by decide
  exact h _ _

theorem xor_reads (n a b : Nat) (ha : a < n) (hb : b < n) : Reads n (xorGates n a b) := by
  intro j hj i hi
  have hj' : j < 2 := by simpa [xorGates] using hj
  clear hj
  change i ∈ ((xorGates n a b).getD j ⟨.or, []⟩).inputs at hi
  interval_cases j <;> simp [xorGates] at hi
  · rcases hi with rfl | rfl <;> omega
  · omega

def extend (n seed : Nat) : List Nat → List Gate × Nat
  | [] => ([], seed)
  | a :: rest =>
    let prev := extend n seed rest
    let s := n + prev.1.length
    (prev.1 ++ xorGates s a prev.2, s + 1)

theorem extend_out (n seed : Nat) (hseed : seed < n) (qs : List Nat) :
    (extend n seed qs).2 < n + (extend n seed qs).1.length := by
  cases qs with
  | nil => simpa [extend] using hseed
  | cons a rest => simp [extend, xorGates] <;> omega

theorem extend_reads (n seed : Nat) (hseed : seed < n) (qs : List Nat)
    (hq : ∀ a ∈ qs, a < n) : Reads n (extend n seed qs).1 := by
  induction qs with
  | nil => intro j hj; simp [extend] at hj
  | cons a rest ih =>
    apply reads_append (ih (fun b hb => hq b (by simp [hb])))
    exact xor_reads _ _ _ (by have := hq a (by simp); omega) (extend_out n seed hseed rest)

theorem extend_eval (w : List Bool) (seed : Nat) (qs : List Nat)
    (hq : ∀ a ∈ qs, a < w.length) :
    read (run (extend w.length seed qs).1 w) (extend w.length seed qs).2 =
      qs.foldr (fun a acc => Bool.xor (read w a) acc) (read w seed) := by
  induction qs with
  | nil => rfl
  | cons a rest ih =>
    let prev := extend w.length seed rest
    have hlen : (run prev.1 w).length = w.length + prev.1.length := run_length _ _
    rw [extend, run_append, ← hlen, xor_eval]
    have ha : read (run prev.1 w) a = read w a := getD_run _ _ _ (hq a (by simp))
    rw [ha, ih (fun b hb => hq b (by simp [hb]))]
    rfl

theorem extend_arity (n seed : Nat) (qs : List Nat) :
    ∀ g ∈ (extend n seed qs).1, g.inputs.length ≤ 2 := by
  induction qs with
  | nil => simp [extend]
  | cons a rest ih =>
    intro g hg
    simp only [extend, List.mem_append, xorGates, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with hm | rfl | rfl
    · exact ih _ hm
    · simp
    · simp

theorem extend_count (n seed : Nat) (qs : List Nat) :
    (extend n seed qs).1.countP (fun g => g.inputs.length == 2) = qs.length := by
  induction qs with
  | nil => rfl
  | cons a rest ih =>
    simp [extend, xorGates, ih]

def fullCircuit (n seed : Nat) (rows : List GraySelector130990.Stage) (qs : List Nat) : Circuit :=
  let pref := GraySelector130990.build n seed rows
  let tail := extend (n + pref.1.length) pref.2 qs
  ⟨pref.1 ++ tail.1, tail.2⟩

theorem full_budget (n seed : Nat) (rows : List GraySelector130990.Stage) (qs : List Nat) :
    (fullCircuit n seed rows qs).gates.countP (fun g => g.inputs.length == 2) =
      2 * rows.length + qs.length := by
  simp [fullCircuit, extend_count, GraySelector130990.count_binary]

theorem full_arity (n seed : Nat) (rows : List GraySelector130990.Stage) (qs : List Nat) :
    ∀ g ∈ (fullCircuit n seed rows qs).gates, g.inputs.length ≤ 2 := by
  intro g hg
  simp only [fullCircuit, List.mem_append] at hg
  exact hg.elim (GraySelector130990.build_arity _ _ _ g) (extend_arity _ _ _ g)

theorem full_reads (n seed : Nat) (rows : List GraySelector130990.Stage) (qs : List Nat)
    (hs : seed < n) (hr : ∀ st ∈ rows, st.row < n ∧ st.delta < n) (hq : ∀ a ∈ qs, a < n) :
    NestedCover.ReadsBack n (fullCircuit n seed rows qs) := by
  have he := extend_reads _ _ (GraySelector130990.build_output n seed hs rows) qs
    (fun a ha => by have := hq a ha; omega)
  exact reads_append (GraySelector130990.build_reads n seed hs rows hr) he

theorem full_eval (w : List Bool) (seed : Nat) (rows : List GraySelector130990.Stage)
    (qs : List Nat) (hs : seed < w.length)
    (hr : ∀ st ∈ rows, st.row < w.length ∧ st.delta < w.length) (hq : ∀ a ∈ qs, a < w.length) :
    (fullCircuit w.length seed rows qs).eval w =
      qs.foldr (fun a acc => Bool.xor (read w a) acc)
        (GraySelector130990.model w rows (read w seed)) := by
  let pref := GraySelector130990.build w.length seed rows
  let x := run pref.1 w
  have len : x.length = w.length + pref.1.length := run_length _ _
  change read (run (pref.1 ++ (extend (w.length + pref.1.length) pref.2 qs).1) w)
    (extend (w.length + pref.1.length) pref.2 qs).2 = _
  rw [run_append]
  change read (run (extend (w.length + pref.1.length) pref.2 qs).1 x)
    (extend (w.length + pref.1.length) pref.2 qs).2 = _
  rw [← len, extend_eval _ _ _ (by intro a ha; rw [len]; have hb := hq a ha; omega)]
  have hx : read x pref.2 = GraySelector130990.model w rows (read w seed) :=
    GraySelector130990.build_eval w seed rows hs hr
  rw [hx]
  have agree (a : Nat) (ha : a ∈ qs) : read x a = read w a :=
    getD_run _ _ _ (hq a ha)
  clear hq hx hr
  generalize GraySelector130990.model w rows (read w seed) = initial
  induction qs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldr_cons]
    rw [agree a (by simp), ih (fun b hb => agree b (by simp [hb]))]


end XorExtend130990

namespace Connect130990
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open GraySelector130990 XorExtend130990 GrayParity130990 TailError130990

theorem fold_steps {S V : Type} {n : Nat} (stage : Fin n → S) (step : S → V → V)
    (goal : Nat → V) (hs : ∀ i : Fin n, step (stage i) (goal (i.val+1)) = goal i.val) :
    (List.ofFn stage).foldr step (goal n) = goal 0 := by
  induction n generalizing goal with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ_last, List.foldr_append, List.foldr_cons, List.foldr_nil]
    rw [show step (stage (Fin.last n)) (goal (n+1)) = goal n from hs (Fin.last n)]
    exact ih (stage ∘ Fin.castSucc) goal (fun i => hs i.castSucc)

theorem independence (w : List Bool) (rows : List Stage) (x y : Bool)
    (active : ∃ st ∈ rows, read w st.row = true) : model w rows x = model w rows y := by
  induction rows with
  | nil => simp at active
  | cons st rest ih =>
    have hv : read w st.row = true ∨ ∃ a ∈ rest, read w a.row = true := by
      obtain ⟨a, ha, hp⟩ := active
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inl hp
      · exact Or.inr ⟨a, ha, hp⟩
    change (if read w st.row then st.flip else Bool.xor (read w st.delta) (model w rest x)) =
      (if read w st.row then st.flip else Bool.xor (read w st.delta) (model w rest y))
    rcases hv with hh | hh
    · simp [hh]
    · rw [ih hh]

theorem leftInput {n m : Nat} (x : Fin n → Bool) (y : Fin m → Bool) (a : Fin n) :
    read (List.ofFn x ++ List.ofFn y) a.val = x a := by
  change (List.ofFn x ++ List.ofFn y).getD a.val false = _
  rw [List.getD_append _ _ _ _ (by simp)]
  exact CircuitLists.getD_ofFn x a.val a.isLt

theorem rightInput {n m : Nat} (x : Fin n → Bool) (y : Fin m → Bool) (b : Fin m) :
    read (List.ofFn x ++ List.ofFn y) (n + b.val) = y b := by
  change (List.ofFn x ++ List.ofFn y).getD (n + b.val) false = _
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_ofFn, Nat.add_sub_cancel_left]
  exact CircuitLists.getD_ofFn y b.val b.isLt

theorem xor_count {A : Type} (x : A → Bool) (l : List A) (seed : Bool) :
    l.foldr (fun i b => Bool.xor (x i) b) seed =
      Bool.xor ((l.filter x).length % 2 == 1) seed := by
  rw [xor_seed]
  congr 1
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : x a with
    | false => simpa [h] using ih
    | true =>
      have ht := parity_toggle (l.filter x).length
      have he : (!( (l.filter x).length % 2 == 1)) =
          (((l.filter x).length + 1) % 2 == 1) := by
        cases ha : (l.filter x).length % 2 == 1 <;>
          cases hb : ((l.filter x).length + 1) % 2 == 1 <;> simp_all
      simpa [h, ih] using he

theorem count_cols {k : Nat} (s : Finset (Fin k)) (q : Fin k → Bool) :
    (s.toList.filter q).length = (s.filter fun i => q i).card := by
  have hn := s.nodup_toList.filter q
  rw [← List.toFinset_card_of_nodup hn]
  congr 1
  ext i
  simp

theorem fold_query {k : Nat} (a q : Fin k → Bool) (seed : Bool) :
    (Finset.univ.filter (fun i => a i)).toList.foldr (fun i b => Bool.xor (q i) b) seed =
      Bool.xor (dot a q) seed := by
  rw [xor_count, count_cols]
  congr 1
  unfold dot
  rw [Finset.filter_filter]
  simp only [Bool.and_eq_true]

end Connect130990

namespace GrayPositive130990
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open GraySelector130990 XorExtend130990 GrayParity130990 TailError130990 Connect130990

theorem positive : (∀ (k m h : ℕ), 0 < h →
  let N := 2^k
  let I := Fin N
  let J := Fin m
  ∀ (path : Fin h ↪ I),
    (∀ i : Fin h, ∀ i' : Fin h, i.val+1 = i'.val →
      ((Finset.univ : Finset (Fin k)).filter (fun z =>
        (path i).val.testBit z.val ≠ (path i').val.testBit z.val)).card = 1) →
    ∀ (q : J → Fin k → Bool) (r : I → Bool) (c : J → Bool),
      let T := fun (u : I) (j : J) => Bool.xor
        (((Finset.univ : Finset (Fin k)).filter (fun z => u.val.testBit z.val && q j z)).card % 2 == 1)
        (Bool.xor (r u) (c j))
      let tail := (Finset.univ : Finset I) \ (Finset.univ.image (fun i : Fin h => path i))
      ∃ (code : J → Fin (k+2) → Bool) (D : PEqualNP.CircuitLowerBounds.Circuit),
        let value := fun (u : I) (j : J) => D.eval
          (List.ofFn (fun i : I => decide (i = u)) ++ List.ofFn (code j))
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (N+(k+2)) D ∧
        (∀ g ∈ D.gates, g.inputs.length ≤ 2) ∧
        D.gates.countP (fun g => g.inputs.length == 2) ≤ 2*h+2*k+1 ∧
        (∀ (i : Fin h) (j : J), value (path i) j = T (path i) j) ∧
        (∀ (u v : I) (j : J), u ∈ tail → v ∈ tail → value u j = value v j) ∧
        ((Finset.univ : Finset (I × J)).filter (fun z => value z.1 z.2 ≠ T z.1 z.2)).card =
          ∑ j : J, min ((tail.filter (fun u => T u j = true)).card)
            ((tail.filter (fun u => T u j = false)).card)) := by
  classical
  intro k m h hp
  dsimp only
  intro path gray q r c
  let N := 2 ^ k
  let bits (u : Fin N) (z : Fin k) := u.val.testBit z.val
  let T (u : Fin N) (j : Fin m) := Bool.xor (dot (bits u) (q j)) (Bool.xor (r u) (c j))
  let tail : Finset (Fin N) := Finset.univ \ (Finset.univ.image fun i : Fin h => path i)
  have tail_spec (u : Fin N) : u ∈ tail ↔ ∀ i : Fin h, path i ≠ u := by
    simp [tail, Finset.mem_image]
  let cut (i : Nat) : Fin h := ⟨min i (h-1), by omega⟩
  let par (j : Fin m) (i : Nat) := dot (bits (path (cut i))) (q j)
  have par_at (j : Fin m) (i : Fin h) : par j i.val = dot (bits (path i)) (q j) := by
    have he : cut i.val = i := Fin.ext (by dsimp [cut]; have := i.isLt; omega)
    simp [par, he]
  have gray_flip (i : Fin h) (hi : i.val+1 < h) :
      ∃ z : Fin k, ∀ col : Fin m, Bool.xor (par col i.val) (par col (i.val+1)) = q col z := by
    let nxt : Fin h := ⟨i.val+1, hi⟩
    obtain ⟨z, hz⟩ := unique_flip (bits (path i)) (bits (path nxt)) (gray i nxt rfl)
    refine ⟨z, fun col => ?_⟩
    rw [par_at col i, show par col (i.val+1) = dot (bits (path nxt)) (q col) from par_at col nxt]
    exact hz (q col)
  let stages (i : Fin h) : Stage :=
    ⟨(path i).val, if hi : i.val+1 < h then N + (Classical.choose (gray_flip i hi)).val
      else (path i).val, r (path i)⟩
  let rows := List.ofFn stages
  let first := bits (path (cut 0))
  let included : Finset (Fin k) := Finset.univ.filter (fun i => first i)
  let queries := (N+k) :: included.toList.map (fun i => N+i.val)
  let seed := N+k+1
  let code (j : Fin m) (b : Fin (k+2)) : Bool :=
    if hib : b.val < k then q j ⟨b.val, hib⟩
    else if b.val = k then c j
    else Bool.xor (par j h) (Bool.xor (majority tail T j) (c j))
  let words (u : Fin N) (j : Fin m) :=
    List.ofFn (fun i : Fin N => decide (i = u)) ++ List.ofFn (code j)
  have words_len (u : Fin N) (j : Fin m) : (words u j).length = N+(k+2) := by
    simp [words]
  have read_row (u : Fin N) (j : Fin m) (i : Fin h) :
      read (words u j) (stages i).row = decide (path i = u) := by
    exact leftInput (fun x : Fin N => decide (x=u)) (code j) (path i)
  have read_query (u : Fin N) (j : Fin m) (z : Fin k) :
      read (words u j) (N+z.val) = q j z := by
    let b : Fin (k+2) := ⟨z.val, by have := z.isLt; omega⟩
    have er := rightInput (fun x : Fin N => decide (x=u)) (code j) b
    simpa [words, code, b, z.isLt] using er
  have read_switch (u : Fin N) (j : Fin m) : read (words u j) (N+k) = c j := by
    let b : Fin (k+2) := ⟨k, by omega⟩
    have er := rightInput (fun x : Fin N => decide (x=u)) (code j) b
    simpa [words, code, b] using er
  have read_seed (u : Fin N) (j : Fin m) :
      read (words u j) seed = Bool.xor (par j h) (Bool.xor (majority tail T j) (c j)) := by
    let b : Fin (k+2) := ⟨k+1, by omega⟩
    have er := rightInput (fun x : Fin N => decide (x=u)) (code j) b
    simpa [words, code, b, seed, Nat.add_assoc] using er
  have seed_bound : seed < N+(k+2) := by dsimp [seed]; omega
  have stage_bounds : ∀ st ∈ rows, st.row < N+(k+2) ∧ st.delta < N+(k+2) := by
    intro st hst
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hst
    have hr := (path i).isLt
    change (path i).val < N+(k+2) ∧ _ 
    constructor
    · omega
    by_cases hi : i.val+1 < h
    · have hd := (Classical.choose (gray_flip i hi)).isLt
      simp only [stages, dite_eq_left hi]
      omega
    · simp only [stages, dite_eq_right hi]
      omega
  have query_bounds : ∀ a ∈ queries, a < N+(k+2) := by
    intro a ha
    simp only [queries, List.mem_cons, List.mem_map] at ha
    rcases ha with rfl | ⟨z, _, rfl⟩
    · omega
    · have := z.isLt; omega
  let D := fullCircuit (N+(k+2)) seed rows queries
  let value (u : Fin N) (j : Fin m) := D.eval (words u j)
  have delta_value (u : Fin N) (j : Fin m) (i : Fin h) (off : path i ≠ u) :
      read (words u j) (stages i).delta =
        Bool.xor (par j i.val) (par j (i.val+1)) := by
    by_cases hi : i.val+1 < h
    · let z := Classical.choose (gray_flip i hi)
      have hz := Classical.choose_spec (gray_flip i hi) j
      simp only [stages, dite_eq_left hi]
      exact (read_query u j z).trans hz.symm
    · have he : cut (i.val+1) = cut i.val := Fin.ext (by dsimp [cut]; have := i.isLt; omega)
      have hpar : par j (i.val+1) = par j i.val := by simp [par, he]
      rw [hpar, Bool.xor_self]
      simp only [stages, dite_eq_right hi]
      have er := read_row u j i
      simpa [stages, off] using er
  let want (u : Fin N) (j : Fin m) : Bool :=
    if u ∈ tail then Bool.xor (majority tail T j) (c j)
    else Bool.xor (dot (bits u) (q j)) (r u)
  have selector_value (u : Fin N) (j : Fin m) :
      model (words u j) rows (read (words u j) seed) =
        Bool.xor (par j 0) (want u j) := by
    let goal (i : Nat) := Bool.xor (par j i) (want u j)
    let step (st : Stage) (acc : Bool) :=
      if read (words u j) st.row then st.flip else
        Bool.xor (read (words u j) st.delta) acc
    have hstep (i : Fin h) : step (stages i) (goal (i.val+1)) = goal i.val := by
      dsimp only [step, goal]
      rw [read_row]
      by_cases hit : path i = u
      · have hn : u ∉ tail := fun hm => (tail_spec u).mp hm i hit
        rw [show decide (path i = u) = true from decide_eq_true hit]
        change r (path i) = Bool.xor (par j i.val) (want u j)
        rw [par_at]
        simp [want, hn, hit]
      · simp only [hit, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [delta_value u j i hit]
        generalize par j i.val = a
        generalize par j (i.val+1) = b
        generalize want u j = z
        cases a <;> cases b <;> cases z <;> rfl
    have runGoal : model (words u j) rows (goal h) = goal 0 :=
      fold_steps stages step goal hstep
    suffices he : model (words u j) rows (read (words u j) seed) =
        model (words u j) rows (goal h) from he.trans runGoal
    by_cases hu : u ∈ tail
    · rw [read_seed]
      simp [goal, want, hu]
    · obtain ⟨i, hi⟩ : ∃ i : Fin h, path i = u := by
        by_contra hh
        apply hu
        exact (tail_spec u).mpr (fun i hi => hh ⟨i, hi⟩)
      apply independence
      exact ⟨stages i, List.mem_ofFn.mpr ⟨i, rfl⟩, by simp [read_row, hi]⟩
  have calculated (u : Fin N) (j : Fin m) :
      value u j = Bool.xor (c j) (want u j) := by
    let w := words u j
    have hw := words_len u j
    have ev := full_eval w seed rows queries
      (by rwa [hw]) (by rwa [hw]) (by rwa [hw])
    rw [hw] at ev
    change value u j = _ at ev
    rw [ev, selector_value]
    simp only [queries, List.foldr_cons, List.foldr_map]
    have hc : read w (N+k) = c j := read_switch u j
    have eqread : (fun z : Fin k => fun acc : Bool =>
        Bool.xor (read w (N+z.val)) acc) = fun z acc => Bool.xor (q j z) acc := by
      funext z acc
      rw [read_query u j z]
    rw [hc, eqread, fold_query]
    change Bool.xor (c j) (Bool.xor (par j 0) (Bool.xor (par j 0) (want u j))) = _
    rw [← Bool.xor_assoc (par j 0), Bool.xor_self, Bool.false_xor]
  have on_tail (u : Fin N) (ht : u ∈ tail) (j : Fin m) : value u j = majority tail T j := by
    rw [calculated]
    simp only [want, ite_eq_left ht]
    cases c j <;> cases majority tail T j <;> rfl
  have off_tail (u : Fin N) (ht : u ∉ tail) (j : Fin m) : value u j = T u j := by
    rw [calculated]
    simp only [want, ite_eq_right ht, T]
    cases c j <;> cases dot (bits u) (q j) <;> cases r u <;> rfl
  refine ⟨code, D, full_reads _ _ _ _ seed_bound stage_bounds query_bounds,
    full_arity _ _ _ _, ?_, ?_, ?_, total_error tail T value on_tail off_tail⟩
  · rw [full_budget]
    have lenRow : rows.length = h := by simp [rows]
    have lenQuery : queries.length ≤ k+1 := by
      have bound := Finset.card_filter_le (Finset.univ : Finset (Fin k)) (fun i => first i = true)
      simpa [queries, included] using Nat.succ_le_succ bound
    omega
  · exact fun i j => off_tail (path i) (fun hmem => (tail_spec _).mp hmem i rfl) j
  · exact fun u v j hu hv => (on_tail u hu j).trans (on_tail v hv j).symm

end GrayPositive130990

end PEqualNP.Outside.L_meta_25865_aux

theorem PEqualNP.Outside.L_meta_25865 : (∀ (k m h : ℕ), 0 < h →
  let N := 2^k
  let I := Fin N
  let J := Fin m
  ∀ (path : Fin h ↪ I),
    (∀ i : Fin h, ∀ i' : Fin h, i.val+1 = i'.val →
      ((Finset.univ : Finset (Fin k)).filter (fun z =>
        (path i).val.testBit z.val ≠ (path i').val.testBit z.val)).card = 1) →
    ∀ (q : J → Fin k → Bool) (r : I → Bool) (c : J → Bool),
      let T := fun (u : I) (j : J) => Bool.xor
        (((Finset.univ : Finset (Fin k)).filter (fun z => u.val.testBit z.val && q j z)).card % 2 == 1)
        (Bool.xor (r u) (c j))
      let tail := (Finset.univ : Finset I) \ (Finset.univ.image (fun i : Fin h => path i))
      ∃ (code : J → Fin (k+2) → Bool) (D : PEqualNP.CircuitLowerBounds.Circuit),
        let value := fun (u : I) (j : J) => D.eval
          (List.ofFn (fun i : I => decide (i = u)) ++ List.ofFn (code j))
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (N+(k+2)) D ∧
        (∀ g ∈ D.gates, g.inputs.length ≤ 2) ∧
        D.gates.countP (fun g => g.inputs.length == 2) ≤ 2*h+2*k+1 ∧
        (∀ (i : Fin h) (j : J), value (path i) j = T (path i) j) ∧
        (∀ (u v : I) (j : J), u ∈ tail → v ∈ tail → value u j = value v j) ∧
        ((Finset.univ : Finset (I × J)).filter (fun z => value z.1 z.2 ≠ T z.1 z.2)).card =
          ∑ j : J, min ((tail.filter (fun u => T u j = true)).card)
            ((tail.filter (fun u => T u j = false)).card)) := by
  exact PEqualNP.Outside.L_meta_25865_aux.GrayPositive130990.positive
