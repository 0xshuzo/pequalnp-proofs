import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

namespace PEqualNP.Outside.L_meta_18182

def observe (r : ℕ) (w : ℕ) : Bool := w.testBit r

def allBits (top : ℕ) (xs : List ℕ) : ℕ := xs.foldr (· &&& ·) top
def anyBits (xs : List ℕ) : ℕ := xs.foldr (· ||| ·) 0

theorem allBitsCorrect (r top : ℕ) (ht : observe r top = true) (xs : List ℕ) :
    observe r (allBits top xs) = (xs.map (observe r)).all id := by
  induction xs with
  | nil => simpa [allBits] using ht
  | cons x xs ih =>
    change (x &&& allBits top xs).testBit r = (observe r x && (xs.map (observe r)).all id)
    rw [Nat.testBit_and, ← ih]
    rfl

theorem anyBitsCorrect (r : ℕ) (xs : List ℕ) :
    observe r (anyBits xs) = (xs.map (observe r)).any id := by
  induction xs with
  | nil => simp [anyBits, observe]
  | cons x xs ih =>
    change (x ||| anyBits xs).testBit r = (observe r x || (xs.map (observe r)).any id)
    rw [Nat.testBit_or, ← ih]
    rfl

theorem observedRead (r : ℕ) (xs : List ℕ) (i : ℕ) :
    observe r (xs.getD i 0) = (xs.map (observe r)).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : xs[i]? <;> simp [observe]

def packedGate (top : ℕ) (op : GateOp) (xs : List ℕ) : ℕ :=
  match op with
  | .and => allBits top xs
  | .or => anyBits xs
  | _ => 0

theorem gateMatches (r top : ℕ) (ht : observe r top = true) (g : Gate) (ws : List ℕ)
    (ops : g.op = .and ∨ g.op = .or) :
    observe r (packedGate top g.op (g.inputs.map (fun i => ws.getD i 0))) =
      g.op.eval (g.inputs.map (fun i => (ws.map (observe r)).getD i false)) := by
  have reads : (g.inputs.map (fun i => ws.getD i 0)).map (observe r) =
      g.inputs.map (fun i => (ws.map (observe r)).getD i false) := by
    rw [List.map_map]
    congr 1
    funext i
    exact observedRead r ws i
  rcases ops with h | h
  · rw [h]
    change observe r (allBits top _) = _
    rw [allBitsCorrect r top ht, reads]
    rfl
  · rw [h]
    change observe r (anyBits _) = _
    rw [anyBitsCorrect, reads]
    rfl

def packedRun (top : ℕ) : List Gate → List ℕ → List ℕ
  | [], ws => ws
  | g :: gs, ws => packedRun top gs (ws ++ [packedGate top g.op (g.inputs.map (fun i => ws.getD i 0))])

theorem runMatches (r top : ℕ) (ht : observe r top = true) (gs : List Gate) (ws : List ℕ)
    (ops : ∀ g ∈ gs, g.op = .and ∨ g.op = .or) :
    (packedRun top gs ws).map (observe r) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))])
        (ws.map (observe r)) := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih =>
    simp only [packedRun, List.foldl_cons]
    rw [ih _ (fun g' hg' => ops g' (List.mem_cons_of_mem _ hg'))]
    simp only [List.map_append, List.map_singleton]
    rw [gateMatches r top ht g ws (ops g (by simp))]

def isMono (g : Gate) : Bool :=
  (match g.op with
    | .and => true
    | .or => true
    | _ => false) && decide (g.inputs.length ≤ 2)

theorem opOfMono (g : Gate) (h : isMono g = true) : g.op = .and ∨ g.op = .or := by
  unfold isMono at h
  cases hop : g.op <;> simp_all

theorem monoOfAll (C : Circuit) (h : C.gates.all isMono = true) : Monotone2 C := by
  intro g hg
  have h1 := List.all_eq_true.mp h g hg
  refine ⟨?_, ?_⟩
  · rcases opOfMono g h1 with h2 | h2 <;> simp [h2]
  · unfold isMono at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1.2

def witness : Circuit :=
  ⟨[⟨.or, [0, 9]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [6, 15]⟩, ⟨.or, [7, 16]⟩, ⟨.or, [8, 17]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [27, 20]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [29, 23]⟩, ⟨.or, [24, 25]⟩, ⟨.or, [31, 26]⟩, ⟨.or, [18, 21]⟩, ⟨.or, [33, 24]⟩, ⟨.or, [19, 22]⟩, ⟨.or, [35, 25]⟩, ⟨.or, [20, 23]⟩, ⟨.or, [37, 26]⟩, ⟨.and, [28, 30]⟩, ⟨.or, [28, 30]⟩, ⟨.or, [32, 39]⟩, ⟨.and, [40, 41]⟩, ⟨.and, [34, 36]⟩, ⟨.or, [34, 36]⟩, ⟨.or, [38, 43]⟩, ⟨.and, [44, 45]⟩, ⟨.or, [42, 46]⟩], 47⟩

def colMask : ℕ := 4731607904558235517441

def xw (i : ℕ) : ℕ := (2 ^ 9 - 1) <<< (i * 9)

def yw (j : ℕ) : ℕ := colMask <<< j

def inputs : List ℕ := (List.range 9).map xw ++ (List.range 9).map yw

def top : ℕ := 2 ^ 81 - 1

def expected : ℕ := 1207744073945406663293950

theorem monoOK : witness.gates.all isMono = true := by decide +kernel

theorem colBits : ∀ k, k < 81 → colMask.testBit k = decide (k % 9 = 0) := by
  decide +kernel

theorem xBit (i u v : ℕ) (hv : v < 9) :
    observe (u * 9 + v) (xw i) = decide (i = u) := by
  unfold observe xw
  rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
  constructor
  · intro h
    omega
  · intro h
    subst h
    omega

theorem yBit (j u v : ℕ) (hu : u < 9) (hv : v < 9) (hj : j < 9) :
    observe (u * 9 + v) (yw j) = decide (j = v) := by
  unfold observe yw
  rw [Nat.testBit_shiftLeft]
  by_cases hle : j ≤ u * 9 + v
  · rw [colBits _ (by omega), Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    constructor
    · intro h
      omega
    · intro h
      omega
  · have hne : j ≠ v := by omega
    simp [hle, hne]

theorem inputsOK (u v : Fin 9) :
    inputs.map (observe (u.val * 9 + v.val)) = oneEach u v := by
  unfold inputs oneEach
  rw [List.map_append, List.map_map, List.map_map]
  congr 1
  · apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Function.comp_apply]
    rw [xBit i u.val v.val v.isLt]
    simp [Fin.ext_iff]
  · apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Function.comp_apply]
    rw [yBit i u.val v.val u.isLt v.isLt (by simpa using h1)]
    simp [Fin.ext_iff]

theorem topOK (u v : Fin 9) : observe (u.val * 9 + v.val) top = true := by
  unfold observe top
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  have := u.isLt
  have := v.isLt
  omega

theorem runOK : (packedRun top witness.gates inputs).getD witness.output 0 = expected := by
  decide +kernel

theorem expectedOK : ∀ u v : Fin 9,
    observe (u.val * 9 + v.val) expected = decide (u ≠ v) := by decide +kernel

theorem rep : Represents (fun u v : Fin 9 => decide (u ≠ v)) witness := by
  intro u v
  have ops : ∀ g ∈ witness.gates, g.op = .and ∨ g.op = .or :=
    fun g hg => opOfMono g (List.all_eq_true.mp monoOK g hg)
  have run := runMatches (u.val * 9 + v.val) top (topOK u v) witness.gates inputs ops
  rw [inputsOK u v] at run
  change (witness.gates.foldl _ (oneEach u v)).getD witness.output false = _
  rw [← run, ← observedRead, runOK, expectedOK]

end PEqualNP.Outside.L_meta_18182

theorem PEqualNP.Outside.L_meta_18182 :
    PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 9 => decide (u ≠ v)) 30 := by
  exact ⟨PEqualNP.Outside.L_meta_18182.witness,
    PEqualNP.Outside.L_meta_18182.monoOfAll _ PEqualNP.Outside.L_meta_18182.monoOK, by decide +kernel,
    PEqualNP.Outside.L_meta_18182.rep⟩
