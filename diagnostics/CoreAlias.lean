import PEqualNP.Outside.L_meta_9732
import PEqualNP.Defs

/-!
# Shannon expansion as a straight-line program

Helper for `L-meta-001`. The construction is made at an arbitrary wire offset: the function
reads the first `k` wires of a wire list of length `m`, and the new gates are appended after
wire `m - 1`. So two subcircuits are put one after the other without renumbering any gate.
-/

namespace PEqualNP.MetaComplexity.Helpers

open PEqualNP.CircuitLowerBounds

/-- Run gates on a wire list: the fold inside `Circuit.wires`. -/
def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

/-- The four gates that close one Shannon expansion step, appended to the wires `v`: with
`a = v[k]`, `p = v[o0]`, `q = v[o1]` they produce `(¬a ∧ p) ∨ (a ∧ q)` on the last wire. -/
theorem final_gates (v : List Bool) (k o0 o1 : ℕ) (hk : k < v.length) (h0 : o0 < v.length)
    (h1 : o1 < v.length) :
    (wiresFrom [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [v.length, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [v.length + 1, v.length + 2]⟩] v).getD (v.length + 3) false
      = ((!(v.getD k false) && v.getD o0 false) || (v.getD k false && v.getD o1 false)) := by
  have A : ∀ (t : List Bool) (i : ℕ), i < v.length → (v ++ t)[i]?.getD false = v[i]?.getD false := by
    intro t i h; rw [List.getElem?_append_left h]
  simp [wiresFrom, GateOp.eval, A _ _ hk, A _ _ h0, A _ _ h1]

/-- The allowed gates: AND, OR, NOT reading at most two wires. -/
def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem shannon (k : ℕ) : ∀ (f : (Fin k → Bool) → Bool) (m : ℕ), k ≤ m →
    ∃ (gs : List Gate) (out : ℕ), (∀ g ∈ gs, Ok g) ∧ gs.length + 4 ≤ 5 * 2 ^ k ∧
      out < m + gs.length ∧
      ∀ w : List Bool, w.length = m →
        (wiresFrom gs w).getD out false = f (fun i : Fin k => w.getD i false) := by
  induction k with
  | zero =>
    intro f m _
    refine ⟨[⟨if f (fun i => i.elim0) = true then GateOp.and else GateOp.or, []⟩], m, ?_, by simp,
      by simp, ?_⟩
    · intro g hg
      simp only [List.mem_singleton] at hg
      subst hg
      refine ⟨?_, by simp⟩
      by_cases h : f (fun i => i.elim0) = true <;> simp [h]
    · intro w hw
      have hf : (fun i : Fin 0 => w.getD i false) = (fun i => i.elim0) := Subsingleton.elim _ _
      rw [hf]
      by_cases h : f (fun i => i.elim0) = true <;>
        simp [wiresFrom, h, ← hw, GateOp.eval]
  | succ k ih =>
    intro f m hm
    obtain ⟨gs0, o0, ok0, len0, ho0, ev0⟩ :=
      ih (fun y => f (Fin.snoc y false)) m (by omega)
    obtain ⟨gs1, o1, ok1, len1, ho1, ev1⟩ :=
      ih (fun y => f (Fin.snoc y true)) (m + gs0.length) (by omega)
    let M := m + gs0.length + gs1.length
    refine ⟨gs0 ++ gs1 ++ [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [M, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [M + 1, M + 2]⟩], M + 3, ?_, ?_, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with (hg | hg) | hg | hg | hg | hg
      · exact ok0 g hg
      · exact ok1 g hg
      all_goals (subst hg; simp [Ok])
    · simp only [List.length_append, List.length_cons, List.length_nil]
      rw [pow_succ]; omega
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · intro w hw
      rw [wiresFrom_append, wiresFrom_append]
      set w1 := wiresFrom gs0 w with hw1
      set w2 := wiresFrom gs1 w1 with hw2
      have l1 : w1.length = m + gs0.length := by rw [hw1, length_wiresFrom, hw]
      have l2 : w2.length = M := by rw [hw2, length_wiresFrom, l1]
      have e0 : w2.getD o0 false = f (Fin.snoc (fun i : Fin k => w.getD i false) false) := by
        rw [hw2, getD_wiresFrom _ _ _ (by omega)]; exact ev0 w hw
      have e1 : w2.getD o1 false = f (Fin.snoc (fun i : Fin k => w.getD i false) true) := by
        rw [ev1 w1 l1]
        congr 2; funext i
        exact getD_wiresFrom _ _ _ (by have := i.isLt; omega)
      have ek : w2.getD k false = w.getD k false := by
        rw [hw2, getD_wiresFrom _ _ _ (by omega), hw1, getD_wiresFrom _ _ _ (by omega)]
      have hx : (fun i : Fin (k + 1) => w.getD i false)
          = Fin.snoc (fun i : Fin k => w.getD i false) (w.getD k false) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [hx]
      have hk2 : k < w2.length := by omega
      have h02 : o0 < w2.length := by omega
      have h12 : o1 < w2.length := by omega
      rw [show M = w2.length from l2.symm, final_gates w2 k o0 o1 hk2 h02 h12, ek, e0, e1]
      cases w.getD k false <;> simp

end PEqualNP.MetaComplexity.Helpers


/-!
# Supports of wires

Helper for `L-meta-011`. Every wire gets a support: the set of inputs it can depend on, read
off the gates. Two facts: the value of a wire depends only on the inputs in its support, and
any set `W` of wires has a joint support of size at most (number of gates) + `|W|`, because a
gate of fan-in two replaces itself by at most two earlier wires.
-/

namespace PEqualNP.MetaComplexity.Helpers

open PEqualNP.CircuitLowerBounds

variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

/-- The support of a gate: the union of the supports of the wires it reads. -/
def gateSupp (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

/-- The supports of all wires, starting from the supports `L` of the wires present. -/
def suppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

/-- The supports of the input wires: input `i` has support `{i}`. -/
def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

/-- Wire lists `w`, `w'` (for the inputs `x`, `y`) agree on every wire whose support `x` and
`y` agree on. -/
def Agree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

/-- Any set `W` of wires has a joint support of size at most `t + |W|`. -/
def Cnt (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

/-- A function that depends on each of its `n` inputs has no circuit with fewer than `n - 1`
gates. -/
theorem dep_lower (n : ℕ) (f : (Fin n → Bool) → Bool)
    (hdep : ∀ i : Fin n, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : n ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : ∀ i : Fin n, i ∈ S := by
    intro i
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hcard : S.card = n := by
    rw [Finset.eq_univ_of_forall hall]; simp
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS, hcard] at hc
  omega

end PEqualNP.MetaComplexity.Helpers


/-!
# Gate elimination

Helper for `L-meta-014`. The last input of a circuit on `n + 1` inputs is fixed to `b`. One
pass over the gates gives every old wire a status: a constant, or an alias of a wire of the
new circuit on `n` inputs. A gate that reads a constant becomes a constant or an alias and is
not emitted, so if some gate reads the fixed input the new circuit is smaller. If no gate
reads it, the supports of `Support.lean` show the function does not depend on it.
-/

namespace PEqualNP.MetaComplexity.Helpers

open PEqualNP.CircuitLowerBounds

/-- A NOT gate reads only its first wire: drop the others. -/
def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

/-- An allowed gate whose NOT gates read at most one wire. -/
def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

/-- The status of an old wire: a constant, or the wire `j` of the new circuit. -/
inductive Stat : Type
  | const (c : Bool)
  | wire (j : ℕ)

def Stat.val (w : List Bool) : Stat → Bool
  | Stat.const c => c
  | Stat.wire j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Stat.const _ => True
  | Stat.wire j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | Stat.const c :: _ => (none, Stat.const (!c))
  | Stat.wire j :: _ => (some ⟨GateOp.not, [j]⟩, Stat.wire m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c && d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.and, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const false)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c || d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.or, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

/-- What a gate becomes, given the statuses of the wires it reads; `m` is the number of the
next new wire. The result is the gate to emit, if any, and the status of the gate's wire. -/
def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Stat.const false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Stat.const c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (wiresFrom (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]

/-- One step of the pass: `acc.1` holds the statuses of the old wires, `acc.2` the new gates. -/
def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
      omega
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]; omega

/-- If the status of old wire `k` is a constant and some gate reads wire `k`, one gate is
saved. -/
theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Stat.const false) = Stat.const c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
        omega
      omega

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Stat.const _, _ => trivial
  | Stat.wire _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Stat.const _, _ => rfl
  | Stat.wire _, hj => List.getD_append _ _ _ _ hj

/-- The invariant of the pass, for one input `y` of the new circuit: `w` are the old wires,
and every old wire has a valid status whose value on the new wires is the old value. -/
def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Stat.const false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Stat.const false)).val (wiresFrom acc.2 y) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Stat.const false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Stat.const false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Stat.const false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

/-- The statuses at the start: the first `n` old wires are the new input wires, and the last
input is the constant `b`. -/
def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Stat.wire i) ++ [Stat.const b]

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => Stat.wire i)).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, Stat.Valid, Stat.val, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

/-- If no gate reads wire `n`, no other wire has the last input in its support. -/
theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

/-- Gate elimination: fix the last input of `f` to `b`. If `f` depends on that input and the
restriction is not constant, a circuit of size `s + 1` for `f` gives one of size `s` for the
restriction. -/
theorem gate_elim (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s + 1 := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      (acc.1.getD C.output (Stat.const false)).val (wiresFrom acc.2 (List.ofFn y))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  have hvalid : (acc.1.getD C.output (Stat.const false)).Valid (n + acc.2.length) := by
    obtain ⟨y, _, _⟩ := hnc
    exact ((hinv y).2 C.output).1
  cases hst : acc.1.getD C.output (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | wire j =>
    have hlen : acc.2.length ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Stat.const false) = Stat.const b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨⟨acc.2, j⟩, elim_ok n gs _ (by simp), hlen, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

end PEqualNP.MetaComplexity.Helpers


/-!
# Parity needs `2 (n - 1)` gates

Helper for `L-meta-020`. The pass of `Elim.lean` fixes the last input of a circuit to a
constant `b`. Here it is shown to save two gates for a suitable `b`, when the function depends
on the last input and both restrictions are non-constant. Either two gates read the fixed
input, or the only gate reading it becomes a constant for a suitable `b` and a later gate
reads that constant, or the output does not depend on the last input. Parity and its
complement satisfy the hypotheses, and their restrictions are again parity or its complement.
-/

namespace PEqualNP.MetaComplexity.Helpers

open PEqualNP.CircuitLowerBounds

/-! ## The pass, cut at one gate -/

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Stat.const false) = Stat.const b :=
  getD_snoc_len _ _ _ _ (by simp)

/-- A normalized allowed gate that reads a constant `b`, where `b` is `false` for an AND gate
and `true` for an OR gate, becomes a constant. -/
theorem simplify_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (b : Bool)
    (hand : op = GateOp.and → b = false) (hor : op = GateOp.or → b = true)
    (hc : Stat.const b ∈ ins) : ∃ c, (simplify op m ins).2 = Stat.const c := by
  rcases hop with rfl | rfl | rfl
  · have := hand rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpAnd]
  · have := hor rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨d, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

/-- A normalized allowed gate that reads a wire of constant status emits no gate. -/
theorem elimStep_none (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (c : Bool) (hc : acc.1.getD k (Stat.const false) = Stat.const c) :
    (elimStep n acc g).2.length = acc.2.length := by
  have hnone : (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
    apply simplify_count
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h; simpa using hg.2 h
    · exact ⟨c, List.mem_map.2 ⟨k, hk, hc⟩⟩
  show (acc.2 ++ (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
  rw [hnone]; simp

/-- The value to give the fixed input so that a gate reading it becomes a constant. -/
def fixBit (g : Gate) : Bool :=
  match g.op with
  | GateOp.or => true
  | _ => false

theorem elimStep_const (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (hc : acc.1.getD k (Stat.const false) = Stat.const (fixBit g)) :
    ∃ c, (elimStep n acc g).1.getD acc.1.length (Stat.const false) = Stat.const c := by
  have e : (elimStep n acc g).1.getD acc.1.length (Stat.const false)
      = (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2 := getD_snoc_eq _ _ _
  rw [e]
  apply simplify_const _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
    (fixBit g)
  · intro h; simp [fixBit, h]
  · intro h; simp [fixBit, h]
  · exact List.mem_map.2 ⟨k, hk, hc⟩


end PEqualNP.MetaComplexity.Helpers

namespace PEqualNP.Outside.L_meta_9806.BinarySpine

inductive Kind where
  | neg | conj | disj
  deriving DecidableEq
def Kind.eval (op : Kind) (a b : Bool) : Bool :=
  match op with
  | .neg => !a
  | .conj => a && b
  | .disj => a || b
def Kind.after (op : Kind) : Option Bool → Option Bool
  | none => none
  | some a => match op with
    | .neg => some (!a)
    | .conj => if a then none else some false
    | .disj => if a then some true else none
def Kind.fee (op : Kind) (s : Option Bool) : Nat :=
  match op,s with
  | .neg,_ => 0
  | _,none => 0
  | _,some _ => 1
def lastValue : List Kind → Option Bool → Option Bool
  | [], s => s
  | op::tail, s => lastValue tail (op.after s)
def lost : List Kind → Option Bool → Nat
  | [], _ => 0
  | op::tail, s => op.fee s + lost tail (op.after s)
def favorable : List Kind → Bool
  | [] => false
  | .neg::tail => !(favorable tail)
  | .conj::_ => false
  | .disj::_ => true
theorem oneOrFixed (ops : List Kind) (a : Bool) :
    1 ≤ lost ops (some a) ∨ ∃ c, lastValue ops (some a) = some c := by
  induction ops generalizing a with
  | nil => exact Or.inr ⟨a,rfl⟩
  | cons op tail ih =>
    cases op with
    | neg => simpa [lost,Kind.fee,lastValue,Kind.after] using ih (!a)
    | conj => left; simp [lost,Kind.fee]
    | disj => left; simp [lost,Kind.fee]

theorem twoOrFixed (ops : List Kind) :
    2 ≤ lost ops (some (favorable ops)) ∨
      ∃ c, lastValue ops (some (favorable ops)) = some c := by
  induction ops with
  | nil => exact Or.inr ⟨false,rfl⟩
  | cons op tail ih =>
    cases op with
    | neg => simpa [favorable,lost,Kind.fee,lastValue,Kind.after] using ih
    | conj =>
      rcases oneOrFixed tail false with h|h
      · left; simp only [favorable,lost,Kind.fee,Kind.after,Bool.false_eq_true,↓reduceIte]; omega
      · exact Or.inr h
    | disj =>
      rcases oneOrFixed tail true with h|h
      · left; simp only [favorable,lost,Kind.fee,Kind.after,↓reduceIte]; omega
      · exact Or.inr h

def evalPath : List Kind → Bool → List Bool → Bool
  | [], a, _ => a
  | op::tail, a, tape => evalPath tail (op.eval a (tape.headD false)) (tape.drop 1)
def respects (s : Option Bool) (a : Bool) := ∀ c, s = some c → a = c
theorem respects_next (op : Kind) (s : Option Bool) (a b : Bool) (h : respects s a) :
    respects (op.after s) (op.eval a b) := by
  cases s with
  | none => cases op <;> simp [respects,Kind.after]
  | some v => have e := h v rfl; subst a; cases op <;> cases v <;> simp [respects,Kind.after,Kind.eval]
theorem sound (ops : List Kind) (s : Option Bool) (a : Bool) (tape : List Bool)
    (h : respects s a) : respects (lastValue ops s) (evalPath ops a tape) := by
  induction ops generalizing s a tape with
  | nil => exact h
  | cons op tail ih => exact ih _ _ _ (respects_next _ _ _ _ h)
theorem notFixed (ops : List Kind) (b : Bool)
    (nc : ∃ u v, evalPath ops b u ≠ evalPath ops b v) :
    ¬ ∃ c, lastValue ops (some b) = some c := by
  rintro ⟨c,h⟩
  obtain ⟨u,v,ne⟩ := nc
  have init : respects (some b) b := by simp [respects]
  exact ne ((sound ops _ b u init c h).trans (sound ops _ b v init c h).symm)
theorem favorableFold (ops : List Kind)
    (nc : ∀ b, ∃ u v, evalPath ops b u ≠ evalPath ops b v) :
    2 ≤ lost ops (some (favorable ops)) := (twoOrFixed ops).resolve_right
      (notFixed ops _ (nc _))
theorem fixedFold (ops : List Kind) (b : Bool)
    (nc : ∃ u v, evalPath ops b u ≠ evalPath ops b v) :
    1 ≤ lost ops (some b) := (oneOrFixed ops b).resolve_right (notFixed ops b nc)

end PEqualNP.Outside.L_meta_9806.BinarySpine
namespace PEqualNP.Outside.L_meta_9806.SpineFold
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.Helpers
open PEqualNP.Outside.L_meta_9806.BinarySpine
def kind (g : Gate) : Kind := match g.op with | .not => .neg | .and => .conj | _ => .disj
def bin (g : Gate) := match g.op with | GateOp.not => false | _ => true
def B (gs : List Gate) := gs.countP bin
def compatible (s : Option Bool) (a : Stat) := ∀ c, s = some c → a = Stat.const c

theorem emitted (op : GateOp) (m : Nat) (S : List Stat) :
    ∀ h ∈ (simplify op m S).1, h.op = op := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases S with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> subst g <;> rfl
  · rcases S with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> subst g <;> rfl
  · rcases S with _ | ⟨a,l⟩ <;> (try cases a) <;> simp [simpNot] at hg <;> subst g <;> rfl
  all_goals simp at hg

theorem stepBound (n : Nat) (acc : List Stat × List Gate) (g : Gate) :
    B (elimStep n acc g).2 ≤ B acc.2 + B [g] := by
  let z := simplify g.op (n+acc.2.length) (g.inputs.map fun i => acc.1.getD i (Stat.const false))
  change B (acc.2 ++ z.1.toList) ≤ _
  rw [show B (acc.2 ++ z.1.toList) = B acc.2 + B z.1.toList by simp [B]]
  cases h : z.1 with
  | none => simp [B]
  | some k =>
    have eq := emitted g.op (n+acc.2.length) (g.inputs.map fun i => acc.1.getD i (Stat.const false)) k
      (show k ∈ z.1 by simp [h])
    simp [B,bin,eq] <;> exact Nat.le_refl _

theorem forcedStat (op : GateOp) (m : Nat) (S : List Stat) (b : Bool)
    (hs : Stat.const b ∈ S) (le : S.length ≤ 2)
    (one : op = GateOp.not → S.length ≤ 1)
    (good : op = .not ∨ op = .and ∨ op = .or) :
    compatible ((kind ⟨op,[]⟩).after (some b)) (simplify op m S).2 := by
  rcases good with rfl|rfl|rfl
  · have lo := one rfl
    rcases S with _ | ⟨a,_ | ⟨c,l⟩⟩
    · simp at hs
    · have h : Stat.const b = a := by simpa using hs
      subst a
      cases b <;> simp [compatible,kind,Kind.after,simplify,simpNot]
    · simp at lo
  · rcases S with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩
    · simp at hs
    · have h : Stat.const b = a := by simpa using hs
      subst a
      cases b <;> simp [compatible,kind,Kind.after,simplify,simpAnd]
    · have h : Stat.const b = a ∨ Stat.const b = d := by simpa using hs
      rcases h with h|h
      · subst a
        cases d with
        | const c => cases b <;> cases c <;> simp [compatible,kind,Kind.after,simplify,simpAnd]
        | wire j => cases b <;> simp [compatible,kind,Kind.after,simplify,simpAnd]
      · subst d
        cases a with
        | const c => cases b <;> cases c <;> simp [compatible,kind,Kind.after,simplify,simpAnd]
        | wire j => cases b <;> simp [compatible,kind,Kind.after,simplify,simpAnd]
    · simp at le
  · rcases S with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩
    · simp at hs
    · have h : Stat.const b = a := by simpa using hs
      subst a
      cases b <;> simp [compatible,kind,Kind.after,simplify,simpOr]
    · have h : Stat.const b = a ∨ Stat.const b = d := by simpa using hs
      rcases h with h|h
      · subst a
        cases d with
        | const c => cases b <;> cases c <;> simp [compatible,kind,Kind.after,simplify,simpOr]
        | wire j => cases b <;> simp [compatible,kind,Kind.after,simplify,simpOr]
      · subst d
        cases a with
        | const c => cases b <;> cases c <;> simp [compatible,kind,Kind.after,simplify,simpOr]
        | wire j => cases b <;> simp [compatible,kind,Kind.after,simplify,simpOr]
    · simp at le

theorem followStep (n : Nat) (acc : List Stat × List Gate) (g : Gate) (ok : NOk g)
    (i : Nat) (hi : i ∈ g.inputs) (s : Option Bool)
    (hs : compatible s (acc.1.getD i (Stat.const false))) :
    compatible ((kind g).after s) ((elimStep n acc g).1.getD acc.1.length (Stat.const false)) ∧
    B (elimStep n acc g).2 + (kind g).fee s ≤ B acc.2 + B [g] := by
  let op := simplify g.op (n+acc.2.length) (g.inputs.map fun j => acc.1.getD j (Stat.const false))
  have last : (elimStep n acc g).1.getD acc.1.length (Stat.const false) = op.2 := getD_snoc_eq _ _ _
  rw [last]
  cases s with
  | none =>
    have free : (kind g).fee none = 0 := by cases kind g <;> rfl
    constructor
    · cases kind g <;> simp [compatible,Kind.after]
    · simpa only [free,Nat.add_zero] using stepBound n acc g
  | some b =>
    have hc := hs b rfl
    have mem : Stat.const b ∈ (g.inputs.map fun j => acc.1.getD j (Stat.const false)) :=
      List.mem_map.mpr ⟨i,hi,hc⟩
    have nilGate : op.1 = none := simplify_count _ _ _ ok.1.1
      (by simpa using ok.1.2) (fun q => by simpa using ok.2 q) ⟨b,mem⟩
    have size : B (elimStep n acc g).2 = B acc.2 := by
      change B (acc.2 ++ op.1.toList) = _; simp [nilGate]
    constructor
    · apply forcedStat g.op _ _ b mem (by simpa using ok.1.2) (fun q => by simpa using ok.2 q)
      exact ok.1.1.elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim (fun h => Or.inr (Or.inr h)) Or.inl)
    · rw [size]
      have allowed : g.op = .and ∨ g.op = .or ∨ g.op = .not := ok.1.1
      rcases allowed with h|h|h <;> simp [B,bin,kind,h,Kind.fee]
end PEqualNP.Outside.L_meta_9806.SpineFold
namespace PEqualNP.Outside.L_meta_9806.SpineFold
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.Helpers
open PEqualNP.Outside.L_meta_9806.BinarySpine

theorem last_snoc (L : List Kind) (k : Kind) (s : Option Bool) :
    lastValue (L ++ [k]) s = k.after (lastValue L s) := by
  induction L generalizing s with
  | nil => rfl
  | cons a l ih => exact ih (a.after s)

theorem lost_snoc (L : List Kind) (k : Kind) (s : Option Bool) :
    lost (L ++ [k]) s = lost L s + k.fee (lastValue L s) := by
  induction L generalizing s with
  | nil => simp [lost,lastValue]
  | cons a l ih => simp only [List.cons_append,lost,lastValue,ih,Nat.add_assoc]

def pass (n : Nat) (gs : List Gate) (b : Bool) := elim n gs (initStats n b,[])
def sup (n : Nat) (gs : List Gate) := suppsFrom gs (inputSupps (n+1))
theorem step_pass (n : Nat) (gs : List Gate) (g : Gate) (b : Bool) :
    pass n (gs ++ [g]) b = elimStep n (pass n gs b) g := by
  unfold pass; rw [elim_append]; rfl
theorem length_pass (n : Nat) (gs : List Gate) (b : Bool) :
    (pass n gs b).1.length = n+1+gs.length := by
  unfold pass; rw [elim_fst_len]; simp [initStats]
theorem step_sup (n : Nat) (gs : List Gate) (g : Gate) :
    sup n (gs ++ [g]) = sup n gs ++ [gateSupp (sup n gs) g] := by
  simp [sup,suppsFrom,List.foldl_append]
theorem length_sup (n : Nat) (gs : List Gate) : (sup n gs).length = n+1+gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [sup,suppsFrom,inputSupps]
  | append_singleton gs g ih => simp [step_sup,ih,Nat.add_assoc]

theorem actualPath (n : Nat) (gs : List Gate) :
    (∀ g ∈ gs, NOk g) → ∀ i, Fin.last n ∈ (sup n gs).getD i ∅ →
    ∃ ops : List Kind, ∀ b : Bool,
      compatible (lastValue ops (some b)) ((pass n gs b).1.getD i (Stat.const false)) ∧
        B (pass n gs b).2 + lost ops (some b) ≤ B gs := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ i h
    have ei : i = n := by
      by_contra ne
      exact inputSupps_noread n i ne h
    subst i
    refine ⟨[], fun b => ⟨?_,Nat.le_refl _⟩⟩
    change compatible (some b) ((initStats n b).getD n (Stat.const false))
    rw [initStats_last]
    intro c hc
    exact congrArg Stat.const (Option.some.inj hc)
  | append_singleton gs g ih =>
    intro ok i hi
    have pre : ∀ q ∈ gs, NOk q := fun q h => ok q (List.mem_append_left _ h)
    have each : NOk g := ok g (by simp)
    have count : B (gs ++ [g]) = B gs + B [g] := by simp [B]
    rw [step_sup] at hi
    by_cases eq : i = (sup n gs).length
    · rw [eq,getD_snoc_eq] at hi
      obtain ⟨j,hj,hh⟩ := (mem_gateSupp _ _ _).mp hi
      obtain ⟨ops,all⟩ := ih pre j hh
      refine ⟨ops ++ [kind g],?_⟩
      intro b
      obtain ⟨st,num⟩ := all b
      have a := followStep n (pass n gs b) g each j hj _ st
      have ei : i = (pass n gs b).1.length := by rw [eq,length_sup,length_pass]
      rw [last_snoc,lost_snoc,step_pass,ei,count]
      exact ⟨a.1,by have := a.2; omega⟩
    · rw [getD_snoc_ne _ _ _ _ eq] at hi
      obtain ⟨ops,all⟩ := ih pre i hi
      refine ⟨ops,?_⟩
      intro b
      obtain ⟨st,num⟩ := all b
      have ne : i ≠ (pass n gs b).1.length := by rwa [length_pass,← length_sup n gs]
      rw [step_pass,count]
      constructor
      · change compatible _ (((pass n gs b).1 ++ [_]).getD i _)
        rw [getD_snoc_ne _ _ _ _ ne]; exact st
      · have := stepBound n (pass n gs b) g
        omega

theorem actualSavings (n : Nat) (gs : List Gate) (ok : ∀ g ∈ gs, NOk g) (i : Nat)
    (h : Fin.last n ∈ (sup n gs).getD i ∅)
    (nc : ∀ b c, (pass n gs b).1.getD i (Stat.const false) ≠ Stat.const c) :
    ∃ b, B (pass n gs b).2 + 2 ≤ B gs := by
  obtain ⟨ops,all⟩ := actualPath n gs ok i h
  let b := favorable ops
  obtain ⟨hs,hn⟩ := all b
  refine ⟨b,?_⟩
  rcases twoOrFixed ops with h|⟨c,h⟩
  · change 2 ≤ lost ops (some b) at h
    omega
  · exact False.elim (nc b c (hs c h))
theorem fixedSavings (n : Nat) (gs : List Gate) (ok : ∀ g ∈ gs, NOk g) (i : Nat) (b : Bool)
    (h : Fin.last n ∈ (sup n gs).getD i ∅)
    (nc : ∀ c, (pass n gs b).1.getD i (Stat.const false) ≠ Stat.const c) :
    B (pass n gs b).2 + 1 ≤ B gs := by
  obtain ⟨ops,all⟩ := actualPath n gs ok i h
  obtain ⟨hs,hn⟩ := all b
  rcases oneOrFixed ops b with h|⟨c,h⟩
  · omega
  · exact False.elim (nc c (hs c h))
end PEqualNP.Outside.L_meta_9806.SpineFold
namespace PEqualNP.Outside.L_meta_9806.SpineFold
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers
open PEqualNP.Outside.L_meta_9806.BinarySpine

def N (gs : List Gate) := gs.countP fun g => !bin g
theorem n_step (n : Nat) (acc : List Stat × List Gate) (g : Gate) :
    N (elimStep n acc g).2 ≤ N acc.2 + N [g] := by
  let z := simplify g.op (n+acc.2.length) (g.inputs.map fun i => acc.1.getD i (Stat.const false))
  change N (acc.2 ++ z.1.toList) ≤ _
  rw [show N (acc.2 ++ z.1.toList) = N acc.2 + N z.1.toList by simp [N]]
  cases h : z.1 with
  | none => simp [N]
  | some k =>
    have eq := emitted g.op (n+acc.2.length) (g.inputs.map fun i => acc.1.getD i (Stat.const false)) k
      (show k ∈ z.1 by simp [h])
    simp [N,bin,eq] <;> exact Nat.le_refl _
theorem n_pass (n : Nat) (gs : List Gate) (b : Bool) : N (pass n gs b).2 ≤ N gs := by
  induction gs using List.reverseRecOn with
  | nil => exact Nat.le_refl _
  | append_singleton gs g ih =>
    rw [step_pass,show N (gs ++ [g]) = N gs + N [g] by simp [N]]
    have := n_step n (pass n gs b) g; omega
theorem op_norm (g : Gate) : (normGate g).op = g.op := by
  obtain ⟨op,ins⟩ := g
  cases op <;> rfl
theorem normB (gs : List Gate) : B (gs.map normGate) = B gs := by
  simp [B,List.countP_map,Function.comp_def,bin,op_norm] <;> rfl
theorem normN (gs : List Gate) : N (gs.map normGate) = N gs := by
  simp [N,bin,List.countP_map,Function.comp_def,op_norm]

theorem pricedRestriction (n : Nat) (f : (Fin (n+1) → Bool) → Bool) (C : Circuit)
    (ok : FanInTwo C) (hev : ∀ x, C.eval (List.ofFn x) = f x)
    (hdep : ∃ x, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x) :
    ∃ favorableBit : Bool, ∀ b : Bool,
      (∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b)) →
      ∃ D : Circuit, FanInTwo D ∧ (∀ y : Fin n → Bool, D.eval (List.ofFn y) = f (Fin.snoc y b)) ∧
        B D.gates + (if b = favorableBit then 2 else 1) ≤ B C.gates ∧ N D.gates ≤ N C.gates := by
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  have hinv : ∀ (b : Bool) (y : Fin n → Bool),
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool)))
        (elim n gs (initStats n b, [])) := by
    intro b y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ (b : Bool) (y : Fin n → Bool),
      ((pass n gs b).1.getD C.output (Stat.const false)).val
        (wiresFrom (pass n gs b).2 (List.ofFn y)) = f (Fin.snoc y b) := by
    intro b y
    unfold pass
    rw [((hinv b y).2 C.output).2, hevg]
  have hsupp : Fin.last n ∈ (sup n gs).getD C.output ∅ := by
    by_contra hns
    obtain ⟨x, hx⟩ := hdep
    apply hx
    have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hevg, ← hevg]
    exact hag
  obtain ⟨ops,all⟩ := actualPath n gs hnok C.output hsupp
  refine ⟨favorable ops,?_⟩
  intro b hnc
  have hout : ∀ c, (pass n gs b).1.getD C.output (Stat.const false) ≠ Stat.const c := by
    intro c hst
    obtain ⟨y,y',hne⟩ := hnc
    apply hne
    rw [← hval b y, ← hval b y', hst]; rfl
  obtain ⟨st,num⟩ := all b
  have nofix : ¬ ∃ c, lastValue ops (some b) = some c := by
    rintro ⟨c,h⟩; exact hout c (st c h)
  have fee : (if b = favorable ops then 2 else 1) ≤ lost ops (some b) := by
    split
    · rename_i e; subst b; exact (twoOrFixed ops).resolve_right nofix
    · exact (oneOrFixed ops b).resolve_right nofix
  cases hst : (pass n gs b).1.getD C.output (Stat.const false) with
  | const c => exact absurd hst (hout c)
  | wire j =>
    refine ⟨⟨(pass n gs b).2,j⟩,elim_ok n gs _ (by simp),?_,?_,?_⟩
    · intro y
      have hh := hval b y
      rw [hst] at hh
      exact hh
    · change B (pass n gs b).2 + _ ≤ B C.gates
      have hcount : B gs = B C.gates := normB _
      omega
    · exact (n_pass n gs b).trans_eq (normN _)
end PEqualNP.Outside.L_meta_9806.SpineFold
namespace PEqualNP.MetaComplexity.Helpers.PermInputs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- The renaming of wires: input wire `w < n` goes to `π w`, gate wire `w ≥ n` to
`w - n + m`. -/
def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

/-- A gate with its wires renamed. -/
def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

/-- A circuit with its wires renamed. -/
def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

/-- One gate evaluated on a wire list. -/
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

/-- The invariant: the wire lists match along the renaming. -/
def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

/-- Renaming inputs along any map keeps the circuit size. -/
theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

end PEqualNP.MetaComplexity.Helpers.PermInputs

namespace Leaf9806
open PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers
def graph (x : Fin 14 → Bool) := (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11)
def perm : Fin 14 → Fin 14 := ![13,1,3,5,0,2,4,6,8,10,12,7,9,11]
def aligned (x : Fin 14 → Bool) := graph (x ∘ perm)
def one (b : Bool) (z : Fin 13 → Bool) := aligned (Fin.snoc z b)
def core (x : Fin 12 → Bool) := (x 0 && x 7) || (x 0 && x 11) || (x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9)

set_option maxRecDepth 200000 in
theorem coreFace (b : Bool) (y : Fin 12 → Bool) : one b (Fin.snoc y false) = core y := by
  change ((b && false) || (y 1 && y 6) || (y 1 && y 10) || (y 1 && y 11) || (y 3 && y 8) || (y 3 && y 9) || (y 3 && y 11) || (y 5 && y 6) || (y 5 && y 7) || (y 5 && y 9) || (y 0 && false) || (y 0 && y 7) || (y 0 && y 11) || (y 2 && y 10) || (y 2 && false) || (y 2 && y 9) || (y 4 && y 8) || (y 4 && y 10) || (y 4 && y 7)) = _
  simp only [Bool.and_false, Bool.false_and, Bool.false_or, Bool.or_false,core]
  ac_rfl

def toggleBase (i : Fin 14) : Bool := decide (i = 12)
def edge13 (i : Fin 13) : Bool := decide (i = 0 ∨ i = 7)
def base13 (i : Fin 13) : Bool := decide (i = 0)
def edge12 (i : Fin 12) : Bool := decide (i = 0 ∨ i = 7)

theorem first : ∃ x : Fin 14 → Bool,
    aligned (Function.update x (Fin.last 13) (!x (Fin.last 13))) ≠ aligned x :=
  ⟨toggleBase,by decide +kernel⟩
theorem survivor (b : Bool) : ∃ x y : Fin 13 → Bool, one b x ≠ one b y := by
  refine ⟨edge13,fun _ => false,?_⟩
  cases b <;> decide +kernel
theorem second (b : Bool) : ∃ x : Fin 13 → Bool,
    one b (Function.update x (Fin.last 12) (!x (Fin.last 12))) ≠ one b x := by
  refine ⟨base13,?_⟩
  cases b <;> decide +kernel
theorem lastNonconstant (b : Bool) : ∃ x y : Fin 12 → Bool,
    one b (Fin.snoc x false) ≠ one b (Fin.snoc y false) := by
  refine ⟨edge12,fun _ => false,?_⟩
  rw [coreFace,coreFace]
  decide +kernel

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_9806.SpineFold

theorem reduceBinary (C : Circuit) (fan : FanInTwo C)
    (ev : ∀ x, C.eval (List.ofFn x) = graph x) :
    ∃ D : Circuit, FanInTwo D ∧ (∀ x, D.eval (List.ofFn x) = core x) ∧
      B D.gates + 3 ≤ B C.gates ∧ N D.gates ≤ N C.gates := by
  let A := PermInputs.relabel 14 14 perm C
  have ha : FanInTwo A := by
    intro g hg
    obtain ⟨g0,hg0,rfl⟩ := List.mem_map.1 hg
    exact ⟨(fan g0 hg0).1,by simpa [PermInputs.relGate] using (fan g0 hg0).2⟩
  have evalA : ∀ x, A.eval (List.ofFn x) = aligned x := by
    intro x
    change A.eval (List.ofFn x) = graph (x ∘ perm)
    rw [←ev (x ∘ perm)]
    exact (PermInputs.rel_fold 14 14 perm C.gates _ _ (PermInputs.rel_init 14 14 perm x)).2.2 C.output
  have bA : B A.gates = B C.gates := by
    simp [A,PermInputs.relabel,PermInputs.relGate,B,bin,List.countP_map,Function.comp_def] <;> rfl
  have nA : N A.gates = N C.gates := by
    simp [A,PermInputs.relabel,PermInputs.relGate,N,bin,List.countP_map,Function.comp_def]
  obtain ⟨b,hb⟩ := pricedRestriction 13 aligned A ha evalA first
  obtain ⟨T,ft,et,p,q⟩ := hb b (survivor b)
  have p' : B T.gates + 2 ≤ B C.gates := by simpa [bA] using p
  obtain ⟨b2,hh⟩ := pricedRestriction 12 (one b) T ft et (second b)
  obtain ⟨D,fd,ed,r,s⟩ := hh false (lastNonconstant b)
  refine ⟨D,fd,?_,?_,?_⟩
  · intro x; simpa only [coreFace] using ed x
  · split at r <;> omega
  · exact (s.trans q).trans_eq nA

theorem coreAtBudget (C : Circuit) (fan : FanInTwo C)
    (ev : ∀ x, C.eval (List.ofFn x) = graph x)
    (budget : B C.gates ≤ 23) (oneNot : N C.gates ≤ 1) :
    ∃ D : Circuit, FanInTwo D ∧ (∀ x, D.eval (List.ofFn x) = core x) ∧
      B D.gates ≤ 20 ∧ N D.gates ≤ 1 := by
  obtain ⟨D,fd,ed,b,n⟩ := reduceBinary C fan ev
  exact ⟨D,fd,ed,by omega,n.trans oneNot⟩
end Leaf9806
namespace Leaf9806
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_9806.SpineFold
open PEqualNP.Outside.L_meta_9732_aux (edgeList G12Edge g12_lb_21)
def edges12 : List (Fin 12 × Fin 12) :=
  [(0,7),(0,11),(1,6),(1,10),(1,11),(2,9),(2,10),(3,8),(3,9),(3,11),
   (4,7),(4,8),(4,10),(5,6),(5,7),(5,9)]
private theorem edge_values :
    edges12.map (fun e => (e.1.val,e.2.val)) = edgeList := by decide +kernel
theorem coreEdge (x : Fin 12 → Bool) : core x = true ↔ G12Edge x := by
  have eq : core x = edges12.any (fun e => x e.1 && x e.2) := by
    simp only [core,edges12,List.any_cons,List.any_nil,Bool.or_false]
    ac_rfl
  rw [eq,List.any_eq_true]
  constructor
  · rintro ⟨⟨u,v⟩,hp,ev⟩
    have h : x u = true ∧ x v = true := by simpa using ev
    refine ⟨u,v,?_,h⟩
    rw [←edge_values]; exact List.mem_map.mpr ⟨(u,v),hp,rfl⟩
  · rintro ⟨u,v,mem,hu,hv⟩
    rw [← edge_values] at mem
    obtain ⟨⟨p,q⟩,hp,e⟩ := List.mem_map.mp mem
    have eu : p = u := Fin.ext (congrArg Prod.fst e)
    have ev : q = v := Fin.ext (congrArg Prod.snd e)
    subst p; subst q
    exact ⟨(u,v),hp,by simp [hu,hv]⟩

theorem exactCount (gs : List Gate) : B gs + N gs = gs.length := by
  induction gs with
  | nil => rfl
  | cons g l ih =>
    cases hg : g.op <;> simp only [List.length_cons,B,N,List.countP_cons,bin,hg] at ih ⊢ <;> simp at * <;> omega

private theorem mono_if_zero (C : Circuit) (fan : FanInTwo C)
    (nzero : N C.gates = 0) : Monotone2 C := by
  intro g hg
  have hNo : g.op ≠ GateOp.not := by
    intro eq
    have pos : 0 < N C.gates := List.countP_pos_iff.mpr ⟨g,hg,by simp [bin,eq]⟩
    omega
  obtain ⟨h,l⟩ := fan g hg
  rcases h with h|h|h
  · exact ⟨Or.inl h,l⟩
  · exact ⟨Or.inr h,l⟩
  · exact (hNo h).elim

theorem liveCore (C : Circuit) (fan : FanInTwo C)
    (ev : ∀ x, C.eval (List.ofFn x) = graph x)
    (budget : B C.gates ≤ 23) (oneNot : N C.gates ≤ 1) :
    ∃ D : Circuit, FanInTwo D ∧ (∀ x, D.eval (List.ofFn x) = core x) ∧
      B D.gates ≤ 20 ∧ N D.gates = 1 := by
  obtain ⟨D,fd,ed,b,k⟩ := coreAtBudget C fan ev budget oneNot
  refine ⟨D,fd,ed,b,?_⟩
  by_contra ne
  have zero : N D.gates = 0 := by omega
  have all := exactCount D.gates
  have bound : D.size ≤ 20 := by change D.gates.length ≤ 20; omega
  exact g12_lb_21 D (mono_if_zero D fd zero) bound (by intro x; rw [ed x]; exact coreEdge x)
end Leaf9806
namespace Leaf9806.Alias
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers
open PEqualNP.Outside.L_meta_9806.SpineFold
def inputs (n : Nat) (pre : List Gate) (z : Stat) : List Stat × List Gate :=
  (List.ofFn (fun i : Fin (n+pre.length) => Stat.wire i) ++ [z],pre)
def profile (n : Nat) (pre post : List Gate) (o : Nat) (z : Stat) (x : Fin n → Bool) :=
  let w := wiresFrom pre (List.ofFn x)
  (wiresFrom post (w ++ [z.val w])).getD o false

theorem start (n : Nat) (pre : List Gate) (z : Stat) (hz : z.Valid (n+pre.length))
    (x : Fin n → Bool) : let w := wiresFrom pre (List.ofFn x)
    Inv n (List.ofFn x) (w ++ [z.val w]) (inputs n pre z) := by
  let w := wiresFrom pre (List.ofFn x)
  change Inv n (List.ofFn x) (w ++ [z.val w]) (inputs n pre z)
  have len : w.length = n+pre.length := by simp [w,length_wiresFrom]
  let I := List.ofFn (fun i : Fin (n+pre.length) => Stat.wire i)
  have li : I.length = n+pre.length := by simp [I]
  refine ⟨by simp [inputs,len],?_⟩
  intro j
  change ((I ++ [z]).getD j (Stat.const false)).Valid (n+pre.length) ∧
    ((I ++ [z]).getD j (Stat.const false)).val w = (w ++ [z.val w]).getD j false
  by_cases eq : j=n+pre.length
  · subst j; rw [getD_snoc_len _ _ _ _ li,getD_snoc_len _ _ _ _ len]; exact ⟨hz,rfl⟩
  · rw [getD_snoc_ne _ _ _ _ (by omega),getD_snoc_ne _ _ _ _ (by omega)]
    by_cases lt : j<n+pre.length
    · simp [I,lt,Stat.Valid,Stat.val]
    · rw [List.getD_eq_default _ _ (by omega),List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial,rfl⟩

def Mono (g : Gate) := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2
theorem ok_of_mono {g : Gate} (h : Mono g) : Ok g :=
  ⟨h.1.elim Or.inl (fun e => Or.inr (Or.inl e)),h.2⟩
theorem remains (n : Nat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Mono g) → (∀ g ∈ acc.2, Mono g) → ∀ g ∈ (elim n gs acc).2, Mono g := by
  induction gs with
  | nil => intro acc _ h; exact h
  | cons g gs ih =>
    intro acc h old
    apply ih (elimStep n acc g) (fun t ht => h t (List.mem_cons_of_mem _ ht))
    intro k hk
    rcases List.mem_append.mp hk with hk|hk
    · exact old _ hk
    · have hk' : k ∈ (simplify g.op (n+acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 := by simpa using hk
      have op := emitted _ _ _ k hk'
      exact ⟨op.symm ▸ (h _ List.mem_cons_self).1,(simplify_ok _ _ _ _ hk').2⟩

theorem compile {n : Nat} (pre post : List Gate) (o : Nat) (z : Stat)
    (ok : z.Valid (n+pre.length)) (hpre : ∀ g∈pre,Mono g) (hpost : ∀ g∈post,Mono g)
    (nc : ∃ x y : Fin n → Bool, profile n pre post o z x ≠ profile n pre post o z y) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ pre.length + post.length ∧
      ∀ x, C.eval (List.ofFn x) = profile n pre post o z x := by
  let acc := elim n post (inputs n pre z)
  have cert (x : Fin n → Bool) := inv_elim n (List.ofFn x) (by simp) post _ _
      (fun g hg => ok_of_mono (hpost _ hg)) (start n pre z ok x)
  have val (x : Fin n → Bool) :
      (acc.1.getD o (Stat.const false)).val (wiresFrom acc.2 (List.ofFn x)) =
        profile n pre post o z x := ((cert x).2 o).2
  cases he : acc.1.getD o (Stat.const false) with
  | const c =>
    obtain ⟨u,v,ne⟩ := nc
    exfalso; apply ne; rw [←val u,←val v,he]; rfl
  | wire j =>
    refine ⟨⟨acc.2,j⟩,remains n post (inputs n pre z) hpost hpre,
      elim_len n post (inputs n pre z),?_⟩
    intro x
    have e := val x
    rw [he] at e
    exact e

theorem coreCannot (pre post : List Gate) (o : Nat) (z : Stat)
    (hz : z.Valid (12+pre.length)) (hp : ∀ g∈pre,Mono g) (hs : ∀ g∈post,Mono g)
    (small : pre.length+post.length ≤ 20) :
    ∃ x : Fin 12 → Bool, profile 12 pre post o z x ≠ core x := by
  by_contra! eq
  have nc : ∃ x y : Fin 12 → Bool, profile 12 pre post o z x ≠ profile 12 pre post o z y := by
    refine ⟨edge12,fun _ => false,?_⟩
    rw [eq,eq]
    decide +kernel
  obtain ⟨C,hc,size,ev⟩ := compile pre post o z hz hp hs nc
  apply PEqualNP.Outside.L_meta_9732_aux.g12_lb_21 C hc (size.trans small)
  intro x; rw [ev x,eq x]; exact coreEdge x
end Leaf9806.Alias
