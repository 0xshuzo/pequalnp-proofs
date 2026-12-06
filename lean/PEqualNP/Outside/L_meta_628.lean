import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_628_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private abbrev Sig := BitVec 4

private def top : Sig := BitVec.allOnes 4

private def goal : Sig := 6

private def basis (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

private def operation (op : GateOp) (xs : List Sig) : Sig :=
  match op with
  | .and => xs.foldr (· &&& ·) top
  | .or => xs.foldr (· ||| ·) 0
  | .not => ~~~(xs.headD 0)
  | _ => 0

private def evaluate (g : Gate) (wires : List Sig) : Sig :=
  operation g.op (g.inputs.map fun i => wires.getD i 0)

private def run : List Gate → List Sig → List Sig
  | [], wires => wires
  | g :: gs, wires => run gs (wires ++ [evaluate g wires])

private def nextValues (pool : List Sig) : List Sig :=
  ([0, top] ++ pool ++ pool.map (~~~ ·) ++
    pool.flatMap (fun x => pool.flatMap (fun y => [x &&& y, x ||| y]))).eraseDups

private def safe : ℕ → List Sig → Bool
  | 0, pool => !pool.contains goal
  | k + 1, pool => safe k pool && (nextValues pool).all (fun value => safe k (value :: pool))

private lemma readBits (wires : List Sig) (r i : ℕ) :
    (wires.map fun x => x.getLsbD r).getD i false = (wires.getD i 0).getLsbD r := by
  by_cases hi : i < wires.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hi),
      List.getD_eq_getElem _ _ hi, List.getElem_map]
  · have hd := Nat.le_of_not_lt hi
    rw [List.getD_eq_default _ _ (by simpa using hd), List.getD_eq_default _ _ hd]
    simp

private lemma andBits (xs : List Sig) (r : ℕ) (hr : r < 4) :
    (xs.foldr (· &&& ·) top).getLsbD r = (xs.map fun x => x.getLsbD r).all id := by
  induction xs with
  | nil =>
    simp only [List.foldr_nil, List.map_nil, List.all_nil, top, BitVec.getLsbD_allOnes,
      decide_eq_true_eq]
    exact hr
  | cons x xs ih => simp [BitVec.getLsbD_and, ih]

private lemma orBits (xs : List Sig) (r : ℕ) :
    (xs.foldr (· ||| ·) 0).getLsbD r = (xs.map fun x => x.getLsbD r).any id := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, BitVec.getLsbD_or, ih, List.map_cons, List.any_cons, id_eq]

private lemma operation_bits (op : GateOp) (xs : List Sig) (r : ℕ) (hr : r < 4)
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (operation op xs).getLsbD r = op.eval (xs.map fun x => x.getLsbD r) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · exact andBits xs r hr
  · exact orBits xs r
  · change (~~~(xs.headD 0)).getLsbD r = !((xs.map fun x => x.getLsbD r).headD false)
    rw [BitVec.getLsbD_not, decide_eq_true hr, Bool.true_and]
    cases xs <;> simp

private lemma run_bits (gs : List Gate) (wires : List Sig) (r : ℕ) (hr : r < 4)
    (hg : ∀ g ∈ gs, basis g) :
    (run gs wires).map (fun x => x.getLsbD r) =
      (Circuit.mk gs 0).wires (wires.map fun x => x.getLsbD r) := by
  induction gs generalizing wires with
  | nil => rfl
  | cons g gs ih =>
    have gValid := hg g (by simp)
    have gsValid : ∀ a ∈ gs, basis a := fun a ha => hg a (List.mem_cons_of_mem _ ha)
    have bitEq : (evaluate g wires).getLsbD r =
        g.op.eval (g.inputs.map fun i => (wires.map fun x => x.getLsbD r).getD i false) := by
      simp only [evaluate, operation_bits _ _ _ hr gValid.1, List.map_map, Function.comp_def,
        readBits]
    rw [run, ih _ gsValid]
    simp [Circuit.wires, List.map_append, bitEq]

private lemma next_contains (g : Gate) (wires pool : List Sig) (hg : basis g)
    (h0 : (0 : Sig) ∈ pool) (hsub : ∀ v ∈ wires, v ∈ pool) :
    evaluate g wires ∈ nextValues pool := by
  have read (i : ℕ) : wires.getD i 0 ∈ pool := by
    by_cases hi : i < wires.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact hsub _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
      exact h0
  have single (a) (ha : a ∈ pool) : a ∈ nextValues pool := by
    simp [nextValues, ha]
  have inverted (a) (ha : a ∈ pool) : ~~~a ∈ nextValues pool := by
    simp only [nextValues, List.mem_eraseDups, List.mem_append]
    exact Or.inl (Or.inr (List.mem_map.mpr ⟨a, ha, rfl⟩))
  have binary (a b) (ha : a ∈ pool) (hb : b ∈ pool) :
      a &&& b ∈ nextValues pool ∧ a ||| b ∈ nextValues pool := by
    simp only [nextValues, List.mem_eraseDups, List.mem_append]
    constructor
    · exact Or.inr (List.mem_flatMap.mpr ⟨a, ha, List.mem_flatMap.mpr ⟨b, hb, by simp⟩⟩)
    · exact Or.inr (List.mem_flatMap.mpr ⟨a, ha, List.mem_flatMap.mpr ⟨b, hb, by simp⟩⟩)
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases g with ⟨op, inputs⟩
  change inputs.length ≤ 2 at hlen
  change (op = .and ∨ op = .or ∨ op = .not) at hop
  cases inputs with
  | nil =>
    rcases hop with rfl | rfl | rfl <;> simp [evaluate, operation, nextValues, top]
  | cons a tail =>
    cases tail with
    | nil =>
      rcases hop with rfl | rfl | rfl
      · simpa only [evaluate, operation, List.map_cons, List.map_nil, List.foldr_cons,
          List.foldr_nil, top, BitVec.and_allOnes] using single _ (read a)
      · simpa [evaluate, operation] using single _ (read a)
      · simpa [evaluate, operation] using inverted _ (read a)
    | cons b tail =>
      cases tail with
      | nil =>
        rcases hop with rfl | rfl | rfl
        · simpa only [evaluate, operation, List.map_cons, List.map_nil, List.foldr_cons,
            List.foldr_nil, top, BitVec.and_allOnes] using (binary _ _ (read a) (read b)).1
        · simpa [evaluate, operation] using (binary _ _ (read a) (read b)).2
        · simpa [evaluate, operation] using inverted _ (read a)
      | cons c tail => simp at hlen

private lemma safe_run (k : ℕ) (pool : List Sig) (checked : safe k pool = true)
    (gs : List Gate) (wires : List Sig) (h0 : (0 : Sig) ∈ pool)
    (hw : ∀ v ∈ wires, v ∈ pool) (hg : ∀ g ∈ gs, basis g) (hk : gs.length ≤ k) :
    ∀ o, (run gs wires).getD o 0 ≠ goal := by
  induction k generalizing pool gs wires with
  | zero =>
    have hnil : gs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hk)
    subst gs
    intro o he
    have hp : goal ∈ pool := by
      rw [← he]
      change wires.getD o 0 ∈ pool
      by_cases ho : o < wires.length
      · rw [List.getD_eq_getElem _ _ ho]
        exact hw _ (List.getElem_mem ho)
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt ho)]
        exact h0
    simp [safe, hp] at checked
  | succ k ih =>
    have hcheck : safe k pool = true ∧
        (nextValues pool).all (fun v => safe k (v :: pool)) = true := by
      simpa only [safe, Bool.and_eq_true] using checked
    cases gs with
    | nil => exact ih pool hcheck.1 [] wires h0 hw hg (by simp)
    | cons g gs =>
      let value := evaluate g wires
      have hvalue : value ∈ nextValues pool := next_contains g wires pool (hg g (by simp)) h0 hw
      have hnext := List.all_eq_true.mp hcheck.2 value hvalue
      have hsub (v) (hv : v ∈ wires ++ [value]) : v ∈ value :: pool := by
        rcases List.mem_append.mp hv with h | h
        · exact List.mem_cons_of_mem _ (hw v h)
        · exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h))
      exact ih (value :: pool) hnext gs (wires ++ [value]) (List.mem_cons_of_mem _ h0)
        hsub (fun a ha => hg a (List.mem_cons_of_mem _ ha)) (by simp at hk; omega)

private def initialPool : List Sig := [0, top, 10, 12]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma initialSafe : safe 3 initialPool = true := by decide +kernel

private def row (ws : List Sig) (r : ℕ) (i : Fin 4) : Bool :=
  (ws.getD i 0).getLsbD r

private lemma lower (f : (Fin 4 → Bool) → Bool) (sample : List Sig)
    (hpool : ∀ v ∈ sample, v ∈ initialPool)
    (hrows : ∀ r : Fin 4, List.ofFn (row sample r) = sample.map (fun v => v.getLsbD r) ∧
      f (row sample r) = goal.getLsbD r) : ¬ HasCircuitSize 4 f 3 := by
  rintro ⟨C, hb, hs, heval⟩
  apply safe_run 3 initialPool initialSafe C.gates sample (by simp [initialPool]) hpool hb hs C.output
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let r : Fin 4 := ⟨i, hi⟩
  obtain ⟨hrow, hout⟩ := hrows r
  have hr := run_bits C.gates sample i hi hb
  have hread := congrArg (fun bits : List Bool => bits.getD C.output false) hr
  rw [readBits] at hread
  change ((run C.gates sample).getD C.output 0).getLsbD i =
    C.eval (sample.map (fun v => v.getLsbD r)) at hread
  rw [← hrow, heval, hout] at hread
  exact hread

private def firstFun (x : Fin 4 → Bool) := (x 0 || x 2) && !(x 2 && x 3)

private def secondFun (x : Fin 4 → Bool) := (x 3 || x 2) && !(x 2 && x 3)

private lemma lowerFirst : ¬ HasCircuitSize 4 firstFun 3 := by
  apply lower firstFun [12, 0, 10, 12]
  · simp [initialPool]
  · decide +kernel

private lemma lowerSecond : ¬ HasCircuitSize 4 secondFun 3 := by
  apply lower secondFun [0, 0, 10, 12]
  · simp [initialPool]
  · decide +kernel

private def witness (a : ℕ) : Circuit :=
  ⟨[⟨.or, [a, 2]⟩, ⟨.and, [2, 3]⟩, ⟨.not, [5]⟩, ⟨.and, [4, 6]⟩], 7⟩

private lemma upperFirst : HasCircuitSize 4 firstFun 4 := by
  refine ⟨witness 0, ?_, by decide +kernel, by decide +kernel⟩
  simp [FanInTwo, witness]

private lemma upperSecond : HasCircuitSize 4 secondFun 4 := by
  refine ⟨witness 3, ?_, by decide +kernel, by decide +kernel⟩
  simp [FanInTwo, witness]

end PEqualNP.Outside.L_meta_628_aux

open PEqualNP.Outside.L_meta_628_aux in
theorem PEqualNP.Outside.L_meta_628 :
  (PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => (x 0 || x 2) && !(x 2 && x 3)) 4 ∧ ¬ PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => (x 0 || x 2) && !(x 2 && x 3)) 3) ∧ (PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => (x 3 || x 2) && !(x 2 && x 3)) 4 ∧ ¬ PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => (x 3 || x 2) && !(x 2 && x 3)) 3) :=
  ⟨⟨upperFirst, lowerFirst⟩, ⟨upperSecond, lowerSecond⟩⟩
