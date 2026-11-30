import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_48430.Separator
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def positiveGate (g : Gate) := g.op = .and ∨ g.op = .or
def val (w : List Bool) (g : Gate) := g.op.eval (g.inputs.map (fun i => w.getD i false))
def step (w : List Bool) (g : Gate) := w ++ [val w g]
def below (u v : List Bool) := u.length = v.length ∧ ∀ i, u.getD i false ≤ v.getD i false

theorem snoc {u v : List Bool} (ord : below u v) {a b : Bool} (h : a ≤ b) :
    below (u ++ [a]) (v ++ [b]) := by
  obtain ⟨len, le⟩ := ord
  constructor
  · simp [len]
  · intro i
    by_cases hi : i < u.length
    · rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ (len ▸ hi)]
      exact le i
    · have hv : v.length ≤ i := by omega
      rw [List.getD_append_right _ _ _ _ (by omega : u.length ≤ i),
          List.getD_append_right _ _ _ _ hv, len]
      cases (i - v.length) <;> simp_all

private theorem band {a b c d : Bool} (h : a ≤ b) (k : c ≤ d) : (a && c) ≤ (b && d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all
private theorem bor {a b c d : Bool} (h : a ≤ b) (k : c ≤ d) : (a || c) ≤ (b || d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem gate_mono {u v : List Bool} (ord : below u v) {g : Gate} (hg : positiveGate g) :
    val u g ≤ val v g := by
  rcases g with ⟨o, ins⟩
  rcases hg with h | h
  · change o = .and at h
    subst o
    change (ins.map _).all id ≤ (ins.map _).all id
    induction ins with
    | nil => simp
    | cons i is ih => exact band (ord.2 i) ih
  · change o = .or at h
    subst o
    change (ins.map _).any id ≤ (ins.map _).any id
    induction ins with
    | nil => simp
    | cons i is ih => exact bor (ord.2 i) ih

theorem suffix_mono (gs : List Gate) (hp : ∀ g ∈ gs, positiveGate g) {u v : List Bool} (ord : below u v) :
    below (gs.foldl step u) (gs.foldl step v) := by
  induction gs generalizing u v with
  | nil => exact ord
  | cons g gs ih =>
    exact ih (fun t ht => hp t (by simp [ht]))
      (snoc ord (gate_mono ord (hp g (by simp))))

theorem clamp (K : Bool → Bool) (inc : Monotone K) (a b : Bool)
    (keep : K a = a → b = a) : K b = K a := by
  have mono := inc (show false ≤ true by decide)
  cases a <;> cases b <;> cases h : K false <;> cases k : K true <;> simp_all
  all_goals exact (show ¬(true ≤ false) by decide) mono

theorem replace {α : Type*} (input : α → List Bool) (F : α → Bool)
    (pre tail : List Gate) (o : ℕ) (a b : Gate)
    (hp : ∀ g ∈ tail, positiveGate g)
    (fit : ∀ x, (Circuit.mk (pre ++ a :: tail) o).eval (input x) = F x)
    (separates : ∀ x, let w := pre.foldl step (input x)
      F x = val w a → val w b = val w a) :
    ∀ x, (Circuit.mk (pre ++ b :: tail) o).eval (input x) = F x := by
  intro x
  let w := pre.foldl step (input x)
  let K (z : Bool) := (tail.foldl step (w ++ [z])).getD o false
  have inc : Monotone K := by
    intro v v' hv
    exact (suffix_mono tail hp (snoc (u := w) (v := w) ⟨rfl, fun _ => le_rfl⟩ hv)).2 o
  have eqn (g : Gate) : (Circuit.mk (pre ++ g :: tail) o).eval (input x) = K (val w g) := by
    change ((pre ++ g :: tail).foldl step (input x)).getD o false = _
    rw [List.foldl_append]
    rfl
  rw [eqn b]
  have ha := (eqn a).symm.trans (fit x)
  exact (clamp K inc _ _ (fun h => separates x (ha.symm.trans h))).trans ha

def target (x : Fin 6 → Bool) := Nat.testBit (4276808392 * 2 ^ 32 + 4005619712)
  (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def header (o : Bool) (i j : ℕ) : Gate := ⟨if o then .or else .and, [i,j]⟩
def invert : Gate := ⟨.not,[6]⟩
abbrev Rule := Bool × ℕ × ℕ × Bool × ℕ × ℕ
def rules : List Rule := [(false,0,3,true,1,4),
  (false,0,5,true,1,3),
  (false,1,2,true,3,5),
  (false,1,3,true,0,2),
  (false,2,3,true,0,1),
  (false,3,4,true,0,1),
  (true,0,1,false,2,3),
  (true,0,2,false,1,3),
  (true,1,3,false,0,5),
  (true,1,4,false,0,3),
  (true,1,5,false,0,3),
  (true,3,5,false,1,2)]

def firstGate (r : Rule) := header r.1 r.2.1 r.2.2.1
def substituteGate (r : Rule) := header r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem geometry : ∀ a : Fin rules.length, ∀ x : Fin 6 → Bool,
    let w := step (List.ofFn x) (firstGate rules[a])
    target x = val w invert → val w (substituteGate rules[a]) = val w invert := by decide +kernel

theorem headerReplacement (a : Fin rules.length) (tail : List Gate) (o : ℕ)
    (pos : ∀ g ∈ tail, positiveGate g)
    (fits : ∀ x, (Circuit.mk (firstGate rules[a] :: invert :: tail) o).eval (List.ofFn x) = target x) :
    ∀ x, (Circuit.mk (firstGate rules[a] :: substituteGate rules[a] :: tail) o).eval (List.ofFn x) = target x :=
  replace List.ofFn target [firstGate rules[a]] tail o invert (substituteGate rules[a]) pos fits (geometry a)

end PEqualNP.Outside.L_meta_48430.Separator
