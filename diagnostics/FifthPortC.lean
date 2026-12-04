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

namespace P2631

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def W (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

theorem W_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    W (gs ++ [g]) x = W gs x ++ [g.op.eval (g.inputs.map fun i => (W gs x).getD i false)] := by
  simp [W, List.foldl_append]

theorem W_len (gs : List Gate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W]
  | append_singleton gs g ih => rw [W_snoc]; simp [ih]; omega

theorem W_inp (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (W gs x).getD i false = x.getD i false := by
  induction gs using List.reverseRecOn with
  | nil => simp [W]
  | append_singleton gs g ih =>
    rw [W_snoc, List.getD_append _ _ _ _ (by rw [W_len]; omega)]; exact ih

theorem W_oob (gs : List Gate) (x : List Bool) (i : ℕ) (hi : x.length + gs.length ≤ i) :
    (W gs x).getD i false = false := by
  apply List.getD_eq_default; rw [W_len]; exact hi

theorem W_spec (gs : List Gate) (x : List Bool) : ∀ (k : ℕ) (g : Gate), gs[k]? = some g →
    (W gs x).getD (x.length + k) false =
      g.op.eval (g.inputs.map fun i =>
        if i < x.length + k then (W gs x).getD i false else false) := by
  induction gs using List.reverseRecOn with
  | nil => intro k g h; simp at h
  | append_singleton gs a ih =>
    intro k g h
    rw [W_snoc]
    rcases Nat.lt_or_ge k gs.length with hk | hk
    · rw [List.getElem?_append_left hk] at h
      rw [List.getD_append _ _ _ _ (by rw [W_len]; omega), ih k g h]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases hi : i < x.length + k
      · simp only [hi, if_true]
        rw [List.getD_append _ _ _ _ (by rw [W_len]; omega)]
      · simp only [hi, if_false]
    · rcases Nat.lt_or_ge k (gs.length + 1) with hk1 | hk1
      · have hk2 : k = gs.length := by omega
        subst hk2
        have hag : a = g := by simpa using h
        subst hag
        rw [List.getD_append_right _ _ _ _ (by rw [W_len]), W_len]
        simp only [Nat.sub_self, List.getD_cons_zero]
        congr 1
        apply List.map_congr_left
        intro i _
        by_cases hi : i < x.length + gs.length
        · simp only [hi, if_true]
          rw [List.getD_append _ _ _ _ (by rw [W_len]; omega)]
        · simp only [hi, if_false]
          exact W_oob gs x i (by omega)
      · rw [List.getElem?_eq_none (by simp; omega)] at h
        cases h

def sh (p : ℕ) (i : ℕ) : ℕ := if p < i then i - 1 else i

def up (p : ℕ) (m : ℕ) : ℕ := if m < p then m else m + 1

def del (G : List Gate) (j : ℕ) (T : Gate → Gate) : List Gate :=
  G.take j ++ (G.drop (j + 1)).map T

theorem del_len (G : List Gate) (j : ℕ) (T : Gate → Gate) (hj : j < G.length) :
    (del G j T).length + 1 = G.length := by
  simp [del]; omega

theorem del_lt (G : List Gate) (j : ℕ) (T : Gate → Gate) (k : ℕ) (g : Gate) (hj : j < G.length)
    (hk : k < j) (h : (del G j T)[k]? = some g) : G[k]? = some g := by
  unfold del at h
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_take] at h
  simpa [hk] using h

theorem del_ge (G : List Gate) (j : ℕ) (T : Gate → Gate) (k : ℕ) (g : Gate) (hj : j < G.length)
    (hk : j ≤ k) (h : (del G j T)[k]? = some g) : ∃ g0, G[k + 1]? = some g0 ∧ g = T g0 := by
  unfold del at h
  rw [List.getElem?_append_right (by simp; omega)] at h
  simp only [List.length_take, List.getElem?_map, List.getElem?_drop] at h
  have e : j + 1 + (k - min j G.length) = k + 1 := by
    rw [Nat.min_eq_left (by omega)]; omega
  rw [e] at h
  cases hg : G[k + 1]? with
  | none => rw [hg] at h; simp at h
  | some g0 => rw [hg] at h; exact ⟨g0, rfl, by simpa using h.symm⟩

theorem sim (G : List Gate) (j : ℕ) (T : Gate → Gate) (x : List Bool) (n : ℕ) (hx : x.length = n)
    (hj : j < G.length)
    (hT : ∀ (k : ℕ) (g : Gate), j ≤ k → G[k + 1]? = some g → ∀ ρ ρ' : ℕ → Bool,
      (∀ i, i ≠ n + j → ρ' (sh (n + j) i) = ρ i) →
      ρ (n + j) = (W G x).getD (n + j) false →
      (∀ i, i < n + j → ρ i = (W G x).getD i false) →
      (∀ i, i < n → ρ' i = x.getD i false) →
      (∀ i, n + G.length ≤ i + 1 → ρ' i = false) →
      (T g).op.eval ((T g).inputs.map ρ') = g.op.eval (g.inputs.map ρ)) :
    ∀ m, (W (del G j T) x).getD m false = (W G x).getD (up (n + j) m) false := by
  subst hx
  have hlen := del_len G j T hj
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rcases Nat.lt_or_ge m x.length with hm | hm
  · rw [W_inp _ _ _ hm, show up (x.length + j) m = m by simp only [up]; split_ifs <;> omega,
      W_inp _ _ _ hm]
  · obtain ⟨k, rfl⟩ : ∃ k, m = x.length + k := ⟨m - x.length, by omega⟩
    rcases Nat.lt_or_ge k (del G j T).length with hk | hk
    · have hg : (del G j T)[k]? = some (del G j T)[k] := List.getElem?_eq_getElem hk
      rw [W_spec _ _ k _ hg]
      rcases Nat.lt_or_ge k j with hkj | hkj
      · have hg0 := del_lt G j T k _ hj hkj hg
        rw [show up (x.length + j) (x.length + k) = x.length + k by
          simp only [up]; split_ifs <;> omega, W_spec _ _ k _ hg0]
        congr 1
        apply List.map_congr_left
        intro i _
        by_cases hi : i < x.length + k
        · simp only [hi, if_true]
          rw [ih i hi, show up (x.length + j) i = i by simp only [up]; split_ifs <;> omega]
        · simp only [hi, if_false]
      · obtain ⟨g0, hg0, hgT⟩ := del_ge G j T k _ hj hkj hg
        rw [show up (x.length + j) (x.length + k) = x.length + (k + 1) by
          simp only [up]; split_ifs <;> omega, W_spec _ _ (k + 1) _ hg0, hgT]
        apply hT k g0 hkj hg0
        · intro i hi
          by_cases h1 : x.length + j < i
          · have e1 : sh (x.length + j) i = i - 1 := by simp only [sh]; split_ifs; rfl
            rw [e1]
            by_cases h2 : i < x.length + (k + 1)
            · have h3 : i - 1 < x.length + k := by omega
              simp only [h2, h3, if_true]
              rw [ih (i - 1) h3]
              congr 1
              simp only [up]; split_ifs <;> omega
            · have h3 : ¬ i - 1 < x.length + k := by omega
              simp only [h2, h3, if_false]
          · have e1 : sh (x.length + j) i = i := by simp only [sh]; split_ifs; rfl
            rw [e1]
            have h2 : i < x.length + (k + 1) := by omega
            have h3 : i < x.length + k := by omega
            simp only [h2, h3, if_true]
            rw [ih i h3]
            congr 1
            simp only [up]; split_ifs <;> omega
        · have h2 : x.length + j < x.length + (k + 1) := by omega
          simp only [h2, if_true]
        · intro i hi
          have h2 : i < x.length + (k + 1) := by omega
          simp only [h2, if_true]
        · intro i hi
          have h3 : i < x.length + k := by omega
          simp only [h3, if_true]
          exact W_inp _ _ _ hi
        · intro i hi
          have h3 : ¬ i < x.length + k := by omega
          simp only [h3, if_false]
    · rw [W_oob _ _ _ (by omega), W_oob _ _ _ (by simp only [up]; split_ifs <;> omega)]

def Ts (p t : ℕ) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map fun i => if i = p then t else sh p i⟩

theorem Ts_eval (p t : ℕ) (g : Gate) (ρ ρ' : ℕ → Bool)
    (h1 : ∀ i, i ≠ p → ρ' (sh p i) = ρ i) (hp : ρ' t = ρ p) :
    (Ts p t g).op.eval ((Ts p t g).inputs.map ρ') = g.op.eval (g.inputs.map ρ) := by
  simp only [Ts, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  by_cases hi : i = p
  · subst hi; simp only [Function.comp, if_true]; exact hp
  · simp only [Function.comp, hi, if_false]; exact h1 i hi

theorem ofFn_getD {n : ℕ} (x : Fin n → Bool) (i : ℕ) (hi : i < n) :
    (List.ofFn x).getD i false = x ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

def Rn (v B : ℕ) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map fun i => if i = v then B else i⟩

theorem subst (G : List Gate) (n v : ℕ) (hv : v < n) (x y : List Bool) (hx : x.length = n)
    (hy : y.length = n)
    (hxy : ∀ i, i < n → i ≠ v → x.getD i false = y.getD i false)
    (hyv : y.getD v false = false) :
    ∀ m, m ≠ v →
      (W (G.map (Rn v (n + G.length))) x).getD m false = (W G y).getD m false := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hmv
  rcases Nat.lt_or_ge m n with hm | hm
  · rw [W_inp (G.map (Rn v (n + G.length))) x m (by omega), W_inp G y m (by omega)]
    exact hxy m hm hmv
  · obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
    rcases Nat.lt_or_ge k G.length with hk | hk
    · have hg : G[k]? = some G[k] := List.getElem?_eq_getElem hk
      have hg1 : (G.map (Rn v (n + G.length)))[k]? = some (Rn v (n + G.length) G[k]) := by
        rw [List.getElem?_map, hg]; rfl
      have e1 := W_spec (G.map (Rn v (n + G.length))) x k _ hg1
      have e2 := W_spec G y k _ hg
      rw [hx] at e1
      rw [hy] at e2
      rw [e1, e2]
      simp only [Rn, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply]
      by_cases hi : i = v
      · have h1 : ¬ (n + G.length < n + k) := by omega
        have h2 : i < n + k := by omega
        rw [if_pos hi, if_neg h1, if_pos h2, hi, W_inp G y v (by omega)]
        exact hyv.symm
      · rw [if_neg hi]
        by_cases h2 : i < n + k
        · rw [if_pos h2, if_pos h2]; exact ih i h2 hi
        · rw [if_neg h2, if_neg h2]
    · rw [W_oob (G.map (Rn v (n + G.length))) x (n + k) (by rw [List.length_map]; omega),
        W_oob G y (n + k) (by omega)]

def Tt (p : ℕ) : Gate → Gate
  | ⟨GateOp.and, l⟩ => ⟨GateOp.and, (l.filter fun i => decide (i ≠ p)).map (sh p)⟩
  | ⟨GateOp.or, l⟩ => if p ∈ l then ⟨GateOp.and, []⟩ else ⟨GateOp.or, l.map (sh p)⟩
  | ⟨GateOp.not, l⟩ => if l.head? = some p then ⟨GateOp.or, []⟩ else ⟨GateOp.not, l.map (sh p)⟩
  | g => g

theorem all_filter (p : ℕ) (ρ ρ' : ℕ → Bool) (h1 : ∀ i, i ≠ p → ρ' (sh p i) = ρ i)
    (hp : ρ p = true) (l : List ℕ) :
    ((((l.filter fun i => decide (i ≠ p)).map (sh p)).map ρ').all id) = ((l.map ρ).all id) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a = p
    · have e : ((a :: l).filter fun i => decide (i ≠ p)) = (l.filter fun i => decide (i ≠ p)) := by
        simp [List.filter_cons, ha]
      rw [e, ih]
      simp [ha, hp]
    · have e : ((a :: l).filter fun i => decide (i ≠ p))
          = a :: (l.filter fun i => decide (i ≠ p)) := by
        simp [List.filter_cons, ha]
      rw [e]
      simp only [List.map_cons, List.all_cons]
      rw [ih, h1 a ha]

theorem Tt_eval (p : ℕ) (g : Gate)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (ρ ρ' : ℕ → Bool)
    (h1 : ∀ i, i ≠ p → ρ' (sh p i) = ρ i) (hp : ρ p = true) :
    (Tt p g).op.eval ((Tt p g).inputs.map ρ') = g.op.eval (g.inputs.map ρ) := by
  obtain ⟨op, inputs⟩ := g
  cases op with
  | and =>
    simp only [Tt, GateOp.eval]
    exact all_filter p ρ ρ' h1 hp inputs
  | or =>
    by_cases hm : p ∈ inputs
    · simp only [Tt, hm, if_true, GateOp.eval]
      simp only [List.map_nil, List.all_nil]
      symm
      rw [List.any_eq_true]
      exact ⟨true, List.mem_map.mpr ⟨p, hm, hp⟩, rfl⟩
    · simp only [Tt, hm, if_false, GateOp.eval, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i hi
      exact h1 i (fun h => hm (h ▸ hi))
  | not =>
    cases inputs with
    | nil => simp [Tt, GateOp.eval]
    | cons a l =>
      by_cases ha : a = p
      · subst ha; simp [Tt, GateOp.eval, hp]
      · simp [Tt, GateOp.eval, ha, h1 a ha]
  | mod m => simp at hop
  | maj => simp at hop

theorem Tt_fan (p : ℕ) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (Tt p g).op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      (Tt p g).inputs.length ≤ 2 := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hl⟩ := h
  cases op with
  | and =>
    refine ⟨by simp [Tt], ?_⟩
    simp only [Tt, List.length_map]
    exact le_trans (List.length_filter_le _ _) hl
  | or =>
    by_cases hm : p ∈ inputs
    · simp [Tt, hm]
    · refine ⟨by simp [Tt, hm], ?_⟩
      simp only [Tt, hm, if_false, List.length_map]
      exact hl
  | not =>
    by_cases hm : inputs.head? = some p
    · simp [Tt, hm]
    · refine ⟨by simp [Tt, hm], ?_⟩
      simp only [Tt, hm, if_false, List.length_map]
      exact hl
  | mod m => simp at hop
  | maj => simp at hop

theorem Ts_fan (p t : ℕ) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (Ts p t g).op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      (Ts p t g).inputs.length ≤ 2 := by
  refine ⟨h.1, ?_⟩
  simp only [Ts, List.length_map]
  exact h.2

def FT (G : List Gate) : Prop :=
  ∀ g ∈ G, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def eff (g : Gate) : List ℕ :=
  g.inputs.take (bif g.op.eval [false] then 1 else 2)

def Red (n : ℕ) (G : List Gate) (j : ℕ) : Prop :=
  (∃ b : Bool, ∀ x : Fin n → Bool, (W G (List.ofFn x)).getD (n + j) false = b) ∨
  (∃ o, o < n + j ∧ ∀ x : Fin n → Bool,
    (W G (List.ofFn x)).getD (n + j) false = (W G (List.ofFn x)).getD o false)

theorem fin2 (n : ℕ) (h : (Fin n → Bool) → Bool) (G : List Gate) (out : ℕ) (hF : FT G)
    (hf : ∀ x : Fin n → Bool, (W G (List.ofFn x)).getD out false = h x)
    (j : ℕ) (hj : j < G.length) (T : Gate → Gate)
    (hTF : ∀ g ∈ G, (T g).op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      (T g).inputs.length ≤ 2)
    (hT : ∀ (x : Fin n → Bool) (k : ℕ) (g : Gate), j ≤ k → G[k + 1]? = some g →
      ∀ ρ ρ' : ℕ → Bool,
      (∀ i, i ≠ n + j → ρ' (sh (n + j) i) = ρ i) →
      ρ (n + j) = (W G (List.ofFn x)).getD (n + j) false →
      (∀ i, i < n + j → ρ i = (W G (List.ofFn x)).getD i false) →
      (∀ i, i < n → ρ' i = (List.ofFn x).getD i false) →
      (∀ i, n + G.length ≤ i + 1 → ρ' i = false) →
      (T g).op.eval ((T g).inputs.map ρ') = g.op.eval (g.inputs.map ρ))
    (ho : out = n + j → ∃ o, o < n + j ∧
      ∀ x : Fin n → Bool, (W G (List.ofFn x)).getD o false = h x) :
    ∃ (G' : List Gate) (out' : ℕ), FT G' ∧ G'.length + 1 = G.length ∧
      (∀ x : Fin n → Bool, (W G' (List.ofFn x)).getD out' false = h x) ∧
      ∀ (x : Fin n → Bool) (m : ℕ), m < n + j →
        (W G' (List.ofFn x)).getD m false = (W G (List.ofFn x)).getD m false := by
  have key : ∀ (x : Fin n → Bool) (m : ℕ),
      (W (del G j T) (List.ofFn x)).getD m false
        = (W G (List.ofFn x)).getD (up (n + j) m) false := by
    intro x
    exact sim G j T (List.ofFn x) n (by simp) hj (fun k g hk hg => hT x k g hk hg)
  have hlen := del_len G j T hj
  have hFT : FT (del G j T) := by
    intro g hg
    unfold del at hg
    rcases List.mem_append.mp hg with h1 | h1
    · exact hF g (List.mem_of_mem_take h1)
    · obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp h1
      exact hTF g0 (List.mem_of_mem_drop hg0)
  have hlow : ∀ (x : Fin n → Bool) (m : ℕ), m < n + j →
      (W (del G j T) (List.ofFn x)).getD m false = (W G (List.ofFn x)).getD m false := by
    intro x m hm
    rw [key x m, show up (n + j) m = m by simp only [up]; split_ifs <;> omega]
  by_cases hout : out = n + j
  · obtain ⟨o, hon, hox⟩ := ho hout
    exact ⟨del G j T, o, hFT, hlen, fun x => by rw [hlow x o hon]; exact hox x, hlow⟩
  · refine ⟨del G j T, sh (n + j) out, hFT, hlen, ?_, hlow⟩
    intro x
    rw [key x, ← hf x]
    congr 1
    simp only [up, sh]
    split_ifs <;> omega

theorem sdl (n : ℕ) (h : (Fin n → Bool) → Bool) (hnc : ∃ x y : Fin n → Bool, h x ≠ h y)
    (G : List Gate) (out : ℕ) (hF : FT G)
    (hf : ∀ x : Fin n → Bool, (W G (List.ofFn x)).getD out false = h x)
    (j : ℕ) (hj : j < G.length) (hR : Red n G j) :
    ∃ (G' : List Gate) (out' : ℕ), FT G' ∧ G'.length + 1 = G.length ∧
      (∀ x : Fin n → Bool, (W G' (List.ofFn x)).getD out' false = h x) ∧
      ∀ (x : Fin n → Bool) (m : ℕ), m < n + j →
        (W G' (List.ofFn x)).getD m false = (W G (List.ofFn x)).getD m false := by
  rcases hR with ⟨b, hb⟩ | ⟨o, hoj, hoe⟩
  · have ho : out = n + j → ∃ o, o < n + j ∧
        ∀ x : Fin n → Bool, (W G (List.ofFn x)).getD o false = h x := by
      intro hout
      exfalso
      obtain ⟨x, y, hxy⟩ := hnc
      apply hxy
      rw [← hf x, ← hf y, hout, hb x, hb y]
    cases b with
    | false =>
      refine fin2 n h G out hF hf j hj (Ts (n + j) (n + G.length))
        (fun g hg => Ts_fan _ _ g (hF g hg)) ?_ ho
      intro x k g _ _ ρ ρ' h1 h2 h5 h3 h4
      apply Ts_eval _ _ g ρ ρ' h1
      rw [h2, hb x]
      exact h4 _ (by omega)
    | true =>
      refine fin2 n h G out hF hf j hj (Tt (n + j))
        (fun g hg => Tt_fan _ g (hF g hg)) ?_ ho
      intro x k g _ hg ρ ρ' h1 h2 h5 h3 h4
      exact Tt_eval _ g (hF g (List.mem_of_getElem? hg)).1 ρ ρ' h1 (h2.trans (hb x))
  · refine fin2 n h G out hF hf j hj (Ts (n + j) o)
      (fun g hg => Ts_fan _ _ g (hF g hg)) ?_ ?_
    · intro x k g _ _ ρ ρ' h1 h2 h5 h3 h4
      apply Ts_eval _ _ g ρ ρ' h1
      have e : sh (n + j) o = o := by
        simp only [sh]; split_ifs <;> omega
      have a1 := h1 o (by omega)
      rw [e] at a1
      rw [a1, h5 o hoj, h2]
      exact (hoe x).symm
    · intro hout
      exact ⟨o, hoj, fun x => by rw [← hoe x, ← hout]; exact hf x⟩

theorem iter (n : ℕ) (h : (Fin n → Bool) → Bool) (hnc : ∃ x y : Fin n → Bool, h x ≠ h y) :
    ∀ (k : ℕ) (S : Finset ℕ), S.card = k → ∀ (G : List Gate) (out : ℕ), FT G →
      (∀ x : Fin n → Bool, (W G (List.ofFn x)).getD out false = h x) →
      (∀ j ∈ S, j < G.length ∧ Red n G j) →
      ∃ (G' : List Gate) (out' : ℕ), FT G' ∧ G'.length + k = G.length ∧
        ∀ x : Fin n → Bool, (W G' (List.ofFn x)).getD out' false = h x := by
  intro k
  induction k with
  | zero =>
    intro S _ G out hF hf _
    exact ⟨G, out, hF, rfl, hf⟩
  | succ k ih =>
    intro S hS G out hF hf hR
    have hne : S.Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨hj, hRj⟩ := hR (S.max' hne) (S.max'_mem hne)
    obtain ⟨G1, out1, hF1, hl1, hf1, hlow⟩ := sdl n h hnc G out hF hf (S.max' hne) hj hRj
    have hR1 : ∀ i ∈ S.erase (S.max' hne), i < G1.length ∧ Red n G1 i := by
      intro i hi
      have hlt : i < S.max' hne := Finset.lt_max'_of_mem_erase_max' S hne hi
      obtain ⟨_, hRi⟩ := hR i (Finset.mem_of_mem_erase hi)
      refine ⟨by omega, ?_⟩
      rcases hRi with ⟨b, hb⟩ | ⟨o, ho, hoe⟩
      · exact Or.inl ⟨b, fun x => by rw [hlow x _ (by omega)]; exact hb x⟩
      · exact Or.inr ⟨o, ho, fun x => by
          rw [hlow x _ (by omega), hlow x _ (by omega)]; exact hoe x⟩
    obtain ⟨G2, out2, hF2, hl2, hf2⟩ := ih (S.erase (S.max' hne))
      (by rw [Finset.card_erase_of_mem (S.max'_mem hne)]; omega) G1 out1 hF1 hf1 hR1
    exact ⟨G2, out2, hF2, by omega, hf2⟩

theorem gl0 (g : Gate) (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : g.inputs.length ≤ 2) (q : ℕ) (c : Bool) (hq : q ∈ eff g) :
    (∃ b : Bool, ∀ ρ : ℕ → Bool, ρ q = c → g.op.eval (g.inputs.map ρ) = b) ∨
    (∃ w : ℕ, ∀ ρ : ℕ → Bool, ρ q = c → g.op.eval (g.inputs.map ρ) = ρ w) := by
  obtain ⟨op, inputs⟩ := g
  cases op with
  | and =>
    rcases inputs with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [eff, GateOp.eval] at hq
    · simp [eff, GateOp.eval] at hq
      subst hq
      exact Or.inl ⟨c, fun ρ hρ => by simp [GateOp.eval, hρ]⟩
    · simp [eff, GateOp.eval] at hq
      cases c with
      | false =>
        exact Or.inl ⟨false, fun ρ hρ => by
          rcases hq with rfl | rfl <;> simp [GateOp.eval, hρ]⟩
      | true =>
        rcases hq with rfl | rfl
        · exact Or.inr ⟨b, fun ρ hρ => by simp [GateOp.eval, hρ]⟩
        · exact Or.inr ⟨a, fun ρ hρ => by simp [GateOp.eval, hρ]⟩
    · simp at hlen
  | or =>
    rcases inputs with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [eff, GateOp.eval] at hq
    · simp [eff, GateOp.eval] at hq
      subst hq
      exact Or.inl ⟨c, fun ρ hρ => by simp [GateOp.eval, hρ]⟩
    · simp [eff, GateOp.eval] at hq
      cases c with
      | true =>
        exact Or.inl ⟨true, fun ρ hρ => by
          rcases hq with rfl | rfl <;> simp [GateOp.eval, hρ]⟩
      | false =>
        rcases hq with rfl | rfl
        · exact Or.inr ⟨b, fun ρ hρ => by simp [GateOp.eval, hρ]⟩
        · exact Or.inr ⟨a, fun ρ hρ => by simp [GateOp.eval, hρ]⟩
    · simp at hlen
  | not =>
    rcases inputs with _ | ⟨a, l⟩
    · simp [eff, GateOp.eval] at hq
    · simp [eff, GateOp.eval] at hq
      subst hq
      exact Or.inl ⟨!c, fun ρ hρ => by simp [GateOp.eval, hρ]⟩
  | mod m => simp at hop
  | maj => simp at hop

theorem gl (n : ℕ) (G : List Gate) (k : ℕ) (g : Gate) (hg : G[k]? = some g)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : g.inputs.length ≤ 2) (q : ℕ) (c : Bool) (hq : q ∈ eff g)
    (hc : ∀ x : Fin n → Bool,
      (if q < n + k then (W G (List.ofFn x)).getD q false else false) = c) :
    Red n G k := by
  have key : ∀ x : Fin n → Bool, (W G (List.ofFn x)).getD (n + k) false =
      g.op.eval (g.inputs.map fun i =>
        if i < n + k then (W G (List.ofFn x)).getD i false else false) := by
    intro x
    have e := W_spec G (List.ofFn x) k g hg
    rw [List.length_ofFn] at e
    exact e
  rcases gl0 g hop hlen q c hq with ⟨b, hb⟩ | ⟨w, hw⟩
  · exact Or.inl ⟨b, fun x => by
      rw [key x]
      exact hb (fun i => if i < n + k then (W G (List.ofFn x)).getD i false else false) (hc x)⟩
  · by_cases hwk : w < n + k
    · exact Or.inr ⟨w, hwk, fun x => by
        rw [key x,
          hw (fun i => if i < n + k then (W G (List.ofFn x)).getD i false else false) (hc x)]
        exact if_pos hwk⟩
    · exact Or.inl ⟨false, fun x => by
        rw [key x,
          hw (fun i => if i < n + k then (W G (List.ofFn x)).getD i false else false) (hc x)]
        exact if_neg hwk⟩

theorem gv0 (g : Gate) (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnor : g.op ≠ GateOp.or) (q : ℕ) (hq : q ∈ eff g) :
    (g.op = GateOp.and ∧ ∀ ρ : ℕ → Bool, g.op.eval (g.inputs.map ρ) = true → ρ q = true) ∨
    (g.op = GateOp.not ∧ ∀ ρ : ℕ → Bool, g.op.eval (g.inputs.map ρ) = !ρ q) := by
  obtain ⟨op, inputs⟩ := g
  cases op with
  | and =>
    refine Or.inl ⟨rfl, ?_⟩
    intro ρ he
    have hq' : q ∈ inputs := List.mem_of_mem_take hq
    simp only [GateOp.eval] at he
    exact List.all_eq_true.mp he (ρ q) (List.mem_map.mpr ⟨q, hq', rfl⟩)
  | or => exact absurd rfl hnor
  | not =>
    rcases inputs with _ | ⟨a, l⟩
    · simp [eff, GateOp.eval] at hq
    · simp [eff, GateOp.eval] at hq
      subst hq
      exact Or.inr ⟨rfl, fun ρ => by simp [GateOp.eval]⟩
  | mod m => simp at hop
  | maj => simp at hop

theorem gl2 (g : Gate) (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : g.inputs.length ≤ 2) (v p : ℕ) (hvp : v ≠ p) (hv : v ∈ eff g) (hp : p ∈ eff g) :
    (∀ ρ : ℕ → Bool, g.op.eval (g.inputs.map ρ) = (ρ v && ρ p)) ∨
    (∀ ρ : ℕ → Bool, g.op.eval (g.inputs.map ρ) = (ρ v || ρ p)) := by
  obtain ⟨op, inputs⟩ := g
  cases op with
  | and =>
    rcases inputs with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [eff, GateOp.eval] at hv
    · simp [eff, GateOp.eval] at hv hp
      omega
    · simp [eff, GateOp.eval] at hv hp
      left
      intro ρ
      rcases hv with rfl | rfl <;> rcases hp with rfl | rfl
      · exact absurd rfl hvp
      · simp [GateOp.eval]
      · simp [GateOp.eval, Bool.and_comm]
      · exact absurd rfl hvp
    · simp at hlen
  | or =>
    rcases inputs with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [eff, GateOp.eval] at hv
    · simp [eff, GateOp.eval] at hv hp
      omega
    · simp [eff, GateOp.eval] at hv hp
      right
      intro ρ
      rcases hv with rfl | rfl <;> rcases hp with rfl | rfl
      · exact absurd rfl hvp
      · simp [GateOp.eval]
      · simp [GateOp.eval, Bool.or_comm]
      · exact absurd rfl hvp
    · simp at hlen
  | not =>
    rcases inputs with _ | ⟨a, l⟩
    · simp [eff, GateOp.eval] at hv
    · simp [eff, GateOp.eval] at hv hp
      omega
  | mod m => simp at hop
  | maj => simp at hop

theorem Ts_dead (p t : ℕ) (g : Gate)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : g.inputs.length ≤ 2) (hne : p ∉ eff g) (ρ ρ' : ℕ → Bool)
    (h1 : ∀ i, i ≠ p → ρ' (sh p i) = ρ i) :
    (Ts p t g).op.eval ((Ts p t g).inputs.map ρ') = g.op.eval (g.inputs.map ρ) := by
  obtain ⟨op, inputs⟩ := g
  cases op with
  | and =>
    have e : eff ⟨GateOp.and, inputs⟩ = inputs := List.take_of_length_le hlen
    rw [e] at hne
    simp only [Ts, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i hi
    have hip : i ≠ p := fun h => hne (h ▸ hi)
    simp only [Function.comp, hip, if_false]
    exact h1 i hip
  | or =>
    have e : eff ⟨GateOp.or, inputs⟩ = inputs := List.take_of_length_le hlen
    rw [e] at hne
    simp only [Ts, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i hi
    have hip : i ≠ p := fun h => hne (h ▸ hi)
    simp only [Function.comp, hip, if_false]
    exact h1 i hip
  | not =>
    rcases inputs with _ | ⟨a, l⟩
    · simp [Ts, GateOp.eval]
    · have ha : a ≠ p := by
        intro h
        apply hne
        simp [eff, GateOp.eval, h]
      simp [Ts, GateOp.eval, ha, h1 a ha]
  | mod m => simp at hop
  | maj => simp at hop

theorem pos_set (l : List Gate) (p : Gate → Bool) :
    ∃ S : Finset ℕ, S.card = (l.filter p).length ∧
      ∀ i ∈ S, ∃ g, l[i]? = some g ∧ p g = true := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨∅, by simp, by simp⟩
  | append_singleton l a ih =>
    obtain ⟨S, hS, hSp⟩ := ih
    have hlt : ∀ i ∈ S, i < l.length := by
      intro i hi
      obtain ⟨g, hg, _⟩ := hSp i hi
      by_contra hcon
      rw [List.getElem?_eq_none (by omega)] at hg
      cases hg
    by_cases hpa : p a = true
    · refine ⟨insert l.length S, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem (fun hm => by have := hlt _ hm; omega), hS]
        simp [List.filter_append, hpa]
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact ⟨a, by simp, hpa⟩
        · obtain ⟨g, hg, hpg⟩ := hSp i hi
          exact ⟨g, by rw [List.getElem?_append_left (hlt i hi)]; exact hg, hpg⟩
    · refine ⟨S, ?_, ?_⟩
      · rw [hS]; simp [List.filter_append, hpa]
      · intro i hi
        obtain ⟨g, hg, hpg⟩ := hSp i hi
        exact ⟨g, by rw [List.getElem?_append_left (hlt i hi)]; exact hg, hpg⟩

theorem eff_Rn (v B : ℕ) (g : Gate) :
    eff (Rn v B g) = (eff g).map fun i => if i = v then B else i := by
  simp [eff, Rn, List.map_take]

theorem cone (n : ℕ) (f : (Fin n → Bool) → Bool) (C : Circuit) (v : Fin n)
    (hF : FT C.gates)
    (hf : ∀ x : Fin n → Bool, (W C.gates (List.ofFn x)).getD C.output false = f x)
    (hnc : ∃ x y : Fin n → Bool,
      f (Function.update x v false) ≠ f (Function.update y v false))
    (S : Finset ℕ) (cover : ∀ k∈S, ∃ h, C.gates[k]? = some h ∧
      (h.inputs=[] ∨ v.val∈eff h ∨ ∃ j g, C.gates[j]? = some g ∧ v.val∈eff g ∧ g.op≠.or ∧ n+j∈eff h)) :
    ∃ (G' : List Gate) (out' : ℕ), FT G' ∧ G'.length + S.card ≤ C.gates.length ∧
      ∀ x : Fin n → Bool,
        (W G' (List.ofFn x)).getD out' false = f (Function.update x v false) := by
  obtain ⟨B, hB⟩ : ∃ B, B = n + C.gates.length := ⟨_, rfl⟩
  obtain ⟨G1, hG1⟩ : ∃ G1, G1 = C.gates.map (Rn v.val B) := ⟨_, rfl⟩
  obtain ⟨o1, ho1⟩ : ∃ o1, o1 = if C.output = v.val then B else C.output := ⟨_, rfl⟩
  have hlen1 : G1.length = C.gates.length := by rw [hG1, List.length_map]
  have hS : ∀ x : Fin n → Bool, ∀ m, m ≠ v.val →
      (W G1 (List.ofFn x)).getD m false
        = (W C.gates (List.ofFn (Function.update x v false))).getD m false := by
    intro x
    rw [hG1, hB]
    apply subst C.gates n v.val v.isLt (List.ofFn x) (List.ofFn (Function.update x v false))
      (by simp) (by simp)
    · intro i hi hiv
      rw [ofFn_getD x i hi, ofFn_getD (Function.update x v false) i hi,
        Function.update_apply, if_neg (fun h => hiv (congrArg Fin.val h))]
    · rw [ofFn_getD (Function.update x v false) v.val v.isLt, Function.update_apply, if_pos rfl]
  have hC1 : ∀ x : Fin n → Bool,
      (W G1 (List.ofFn x)).getD o1 false = f (Function.update x v false) := by
    intro x
    rw [← hf (Function.update x v false)]
    by_cases ho : C.output = v.val
    · rw [ho1, if_pos ho, ho, W_oob G1 (List.ofFn x) B (by rw [List.length_ofFn]; omega),
        W_inp C.gates (List.ofFn (Function.update x v false)) v.val
          (by rw [List.length_ofFn]; exact v.isLt),
        ofFn_getD (Function.update x v false) v.val v.isLt, Function.update_apply, if_pos rfl]
    · rw [ho1, if_neg ho]
      exact hS x C.output ho
  have hF1 : FT G1 := by
    intro g hg
    rw [hG1] at hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
    have h0 := hF g0 hg0
    exact ⟨h0.1, by simp only [Rn, List.length_map]; exact h0.2⟩
  have hncf : ∃ x y : Fin n → Bool, f x ≠ f y := by
    obtain ⟨x, y, hxy⟩ := hnc
    exact ⟨_, _, hxy⟩
  have hget1 : ∀ (k : ℕ) (g : Gate), C.gates[k]? = some g → G1[k]? = some (Rn v.val B g) := by
    intro k g hg
    rw [hG1, List.getElem?_map, hg]; rfl
  have hklt : ∀ (k : ℕ) (g : Gate), C.gates[k]? = some g → k < C.gates.length := by
    intro k g hg
    by_contra hcon
    rw [List.getElem?_eq_none (by omega)] at hg
    cases hg
  have hRn1 : ∀ g ∈ C.gates, (Rn v.val B g).op ∈
      ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ (Rn v.val B g).inputs.length ≤ 2 := by
    intro g hg
    have h0 := hF g hg
    exact ⟨h0.1, by simp only [Rn, List.length_map]; exact h0.2⟩
  have hA : ∀ (k : ℕ) (g : Gate), C.gates[k]? = some g → v.val ∈ eff g → Red n G1 k := by
    intro k g hg hv
    have hm := hRn1 g (List.mem_of_getElem? hg)
    have hk := hklt k g hg
    refine gl n G1 k (Rn v.val B g) (hget1 k g hg) hm.1 hm.2 B false ?_ ?_
    · rw [eff_Rn]
      exact List.mem_map.mpr ⟨v.val, hv, if_pos rfl⟩
    · intro x
      exact if_neg (by omega)
  have hSR : ∀ i∈S, i<G1.length ∧ Red n G1 i := by
    intro k hk
    obtain ⟨h,hh,why⟩ := cover k hk
    refine ⟨by have := hklt k h hh;omega,?_⟩
    rcases why with empty|direct|⟨j,g,hgj,hgv,hgor,hph⟩
    · refine Or.inl ⟨h.op.eval [], fun x => ?_⟩
      have eq := W_spec G1 (List.ofFn x) k _ (hget1 k h hh)
      simpa [Rn, empty] using eq
    · exact hA k h hh direct
    · have hgC := List.mem_of_getElem? hgj
      have hj := hklt j g hgj
      have hkey1 : ∀ x : Fin n → Bool, (W G1 (List.ofFn x)).getD (n + j) false =
          (Rn v.val B g).op.eval ((Rn v.val B g).inputs.map fun i =>
            if i < n + j then (W G1 (List.ofFn x)).getD i false else false) := by
        intro x
        have e := W_spec G1 (List.ofFn x) j _ (hget1 j g hgj)
        rw [List.length_ofFn] at e
        exact e
      have hBeff : B ∈ eff (Rn v.val B g) := by
        rw [eff_Rn]
        exact List.mem_map.mpr ⟨v.val, hgv, if_pos rfl⟩
      have hBj : ¬ B < n + j := by omega
      obtain ⟨c, hc⟩ : ∃ c : Bool, ∀ x : Fin n → Bool,
          (W G1 (List.ofFn x)).getD (n + j) false = c := by
        rcases gv0 (Rn v.val B g) (hRn1 g hgC).1 hgor B hBeff with ⟨_, hand⟩ | ⟨_, hnot⟩
        · refine ⟨false, fun x => ?_⟩
          rw [hkey1 x]
          apply Bool.eq_false_iff.mpr
          intro he
          have h2 := hand _ he
          rw [if_neg hBj] at h2
          cases h2
        · refine ⟨true, fun x => ?_⟩
          rw [hkey1 x, hnot, if_neg hBj]
          rfl
      have hm := hRn1 h (List.mem_of_getElem? hh)
      refine gl n G1 k (Rn v.val B h) (hget1 k h hh) hm.1 hm.2 (n+j)
        (if n+j < n+k then c else false) ?_ ?_
      · rw [eff_Rn]
        exact List.mem_map.mpr ⟨n+j,hph,if_neg (by have := v.isLt;omega)⟩
      · intro x
        rw [hc x]
  obtain ⟨G',out',hF',hl',hf'⟩ := iter n (fun x => f (Function.update x v false)) hnc S.card S rfl G1 o1 hF1 hC1 hSR
  exact ⟨G',out',hF',by omega,hf'⟩

end P2631

namespace P2631
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem congr_eff (g : Gate) (fan : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (arity : g.inputs.length≤2) (s t : ℕ → Bool) (h : ∀ i ∈ eff g, s i=t i) :
    g.op.eval (g.inputs.map s)=g.op.eval (g.inputs.map t) := by
  rcases fan with op|op|op
  · apply congrArg g.op.eval
    apply List.map_congr_left
    intro k hk
    apply h k
    simpa [eff,op,GateOp.eval,List.take_of_length_le arity] using hk
  · apply congrArg g.op.eval
    apply List.map_congr_left
    intro k hk
    apply h k
    simpa [eff,op,GateOp.eval,List.take_of_length_le arity] using hk
  · change g.op=.not at op
    cases gs : g.inputs with
    | nil => simp
    | cons a as =>
      have aa := h a (by simp [eff,op,GateOp.eval,gs])
      simp [op,gs,GateOp.eval,aa]

/-- An internal wire used only by AND gates controlled by the deleted raw
variable can itself be set to zero on the restricted function. -/
def mute (C : Circuit) (j : ℕ) : Circuit := ⟨C.gates.set j ⟨.or, []⟩, C.output⟩

theorem muted {n : ℕ} (C : Circuit) (v : Fin n) (j : ℕ) (fan : FanInTwo C)
    (out : C.output ≠ n+j)
    (mask : ∀ i g, C.gates[i]? = some g → j < i → n+j ∈ eff g →
       g.op=.and ∧ v.val ∈ eff g) (x : Fin n → Bool) (xv : x v=false) :
    circuitFun n (mute C j) x = circuitFun n C x := by
  let D := mute C j
  have len : D.gates.length=C.gates.length := by simp [D,mute]
  have earlier (k : ℕ) (ne : k≠j) : D.gates[k]?=C.gates[k]? := by
    simp [D,mute,List.getElem?_set,ne,Ne.symm ne]
  have stable (w : ℕ) : w ≠ n+j → (W D.gates (List.ofFn x)).getD w false =
       (W C.gates (List.ofFn x)).getD w false := by
    induction w using Nat.strong_induction_on with
    | _ w ih =>
      intro ne
      by_cases raw : w<n
      · rw [W_inp _ _ _ (by simpa using raw),W_inp _ _ _ (by simpa using raw)]
      by_cases last : n+C.gates.length ≤ w
      · rw [W_oob _ _ _ (by simpa [len] using last),W_oob _ _ _ (by simpa using last)]
      let i := w-n
      have wi : n+i=w := by dsimp [i];omega
      have il : i<C.gates.length := by omega
      have ij : i≠j := by omega
      let g := C.gates[i]
      have pos : C.gates[i]?=some g := List.getElem?_eq_getElem il
      have q := W_spec C.gates (List.ofFn x) i g pos
      have t := W_spec D.gates (List.ofFn x) i g ((earlier i ij).trans pos)
      simp only [List.length_ofFn,wi] at q t
      rw [q,t]
      by_cases hit : j < i ∧ n+j∈eff g
      · obtain ⟨op,pin⟩ := mask i g pos hit.1 hit.2
        have gateZero (gs : List Gate) : g.op.eval (g.inputs.map fun k => if k<w then
            (W gs (List.ofFn x)).getD k false else false)=false := by
          rw [op,GateOp.eval]
          apply Bool.eq_false_iff.mpr
          intro h
          have pin' : v.val ∈ g.inputs := List.mem_of_mem_take pin
          have b := List.all_eq_true.mp h _ (List.mem_map.mpr ⟨v.val,pin',rfl⟩)
          have vw : v.val < w := by have := v.isLt; omega
          change (if v.val < w then (W gs (List.ofFn x)).getD v.val false else false)=true at b
          rw [if_pos vw,W_inp gs (List.ofFn x) v.val (by simpa using v.isLt),ofFn_getD x v.val v.isLt,xv] at b
          contradiction
        exact (gateZero D.gates).trans (gateZero C.gates).symm
      · apply congr_eff g (fan g (List.mem_of_getElem? pos)).1 (fan g (List.mem_of_getElem? pos)).2
        intro k hk
        by_cases small : k<w
        · simp only [if_pos small]
          apply ih k small
          rintro rfl
          exact hit ⟨by omega,hk⟩
        · simp [small]
  exact stable C.output out

/-- P pays for gates upstream of the pinned AND readers, in addition to
readers and their downstream constant consumers. -/
theorem backward {n : ℕ} (C : Circuit) (v : Fin n) (j : ℕ) (fan : FanInTwo C)
    (out : C.output≠n+j) (bound : j<C.gates.length)
    (mask : ∀ i g, C.gates[i]?=some g → j < i → n+j∈eff g → g.op=.and ∧ v.val∈eff g)
    (nc : ∃ x y, circuitFun n C (Function.update x v false)≠circuitFun n C (Function.update y v false))
    (S : Finset ℕ) (fresh : j∉S)
    (pay : ∀ i∈S, ∃ h, C.gates[i]?=some h ∧ (v.val∈eff h ∨
      ∃ k g, k≠j ∧ C.gates[k]?=some g ∧ v.val∈eff g ∧ g.op≠.or ∧ n+k∈eff h)) :
    ∃ t, t+(S.card+1)≤C.size ∧ HasCircuitSize n (fun x => circuitFun n C (Function.update x v false)) t := by
  classical
  let D := mute C j
  have pass (x : Fin n → Bool) : circuitFun n D (Function.update x v false) =
      circuitFun n C (Function.update x v false) := muted C v j fan out mask _ (by simp)
  have same (i : ℕ) (ij : i≠j) : D.gates[i]?=C.gates[i]? := by
    simp [D,mute,List.getElem?_set,ij,Ne.symm ij]
  have df : FT D.gates := by
    intro g hg
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hg
    by_cases ij : i=j
    · subst i
      simp [D,mute,List.getElem?_set,bound] at hi
      subst g
      simp
    · rw [same i ij] at hi
      exact fan g (List.mem_of_getElem? hi)
  have key := cone n (circuitFun n D) D v df (fun _ => rfl)
    (by obtain ⟨x,y,h⟩ := nc; exact ⟨x,y,by simpa only [pass] using h⟩) (insert j S) (by
       intro i hi
       rcases Finset.mem_insert.mp hi with rfl|hs
       · exact ⟨⟨.or,[]⟩,by simp [D,mute,List.getElem?_set,bound],Or.inl rfl⟩
       · obtain ⟨h,hpos,raw|⟨k,g,kj,pg,vg,go,gh⟩⟩ := pay i hs
         · exact ⟨h,(same i (fun e => fresh (e ▸ hs))).trans hpos,Or.inr (Or.inl raw)⟩
         · exact ⟨h,(same i (fun e => fresh (e ▸ hs))).trans hpos,Or.inr (Or.inr
             ⟨k,g,(same k kj).trans pg,vg,go,gh⟩)⟩)
  obtain ⟨gs,o,fit,size,ev⟩ := key
  refine ⟨gs.length,?_,⟨⟨gs,o⟩,fit,le_rfl,fun x => (ev x).trans (pass x)⟩⟩
  simpa [D,mute,Circuit.size,Finset.card_insert_of_notMem fresh] using size

end P2631
namespace C4095
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity P2631

/-- A non-output gate of a smallest circuit has a later effective reader. -/
theorem live {n : ℕ} (C : Circuit) (hmin : IsMinimalCircuit n C) (j : ℕ)
    (hj : j<C.gates.length) (out : C.output≠n+j) :
    ∃ k h, j<k ∧ C.gates[k]?=some h ∧ n+j∈eff h := by
  by_contra! no
  let f := circuitFun n C
  have eval (x : Fin n → Bool) : (W C.gates (List.ofFn x)).getD C.output false=f x := rfl
  obtain ⟨gs,o,fan,cut,ev,_⟩ := fin2 n f C.gates C.output hmin.1 eval j hj
    (Ts (n+j) 0) (fun g hg => Ts_fan _ _ g (hmin.1 g hg)) (by
      intro x k h jk hk ρ ρ' same _ _ _ _
      have ok := hmin.1 h (List.mem_of_getElem? hk)
      exact Ts_dead _ _ h ok.1 ok.2 (no (k+1) h (by omega) hk) ρ ρ' same)
    (fun ex => False.elim (out ex))
  let D : Circuit := ⟨gs,o⟩
  have lower := hmin.2 D fan (funext ev)
  change C.gates.length≤gs.length at lower
  omega

end C4095
namespace P2631
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem no_recombine {n : ℕ} (f : (Fin n → Bool) → Bool) (C : Circuit) (v : Fin n)
    (hF : FT C.gates)
    (hf : ∀ x : Fin n → Bool, (W C.gates (List.ofFn x)).getD C.output false = f x)
    (hmin : ∀ t, HasCircuitSize n f t → C.size≤t) (hncf : ∃ x y, f x≠f y)
    (j k : ℕ) (g h : Gate) (hgj : C.gates[j]? = some g) (hk : C.gates[k]? = some h)
    (hgor : g.op≠.or) (hgv : v.val∈eff g) (hph : n+j∈eff h) (hvh : v.val∈eff h) : False := by
  have hgF := hF g (List.mem_of_getElem? hgj)
  have hhF := hF h (List.mem_of_getElem? hk)
  have hkl : k<C.gates.length := by
    by_contra no
    rw [List.getElem?_eq_none (by omega)] at hk
    contradiction
  have hkeyj : ∀ x : Fin n → Bool, (W C.gates (List.ofFn x)).getD (n + j) false =
      g.op.eval (g.inputs.map fun i =>
        if i < n + j then (W C.gates (List.ofFn x)).getD i false else false) := by
    intro x
    have e := W_spec C.gates (List.ofFn x) j g hgj
    rw [List.length_ofFn] at e
    exact e
  have hkR : Red n C.gates k := by
    rcases Nat.lt_or_ge j k with hjk | hjk
    · have hkeyk : ∀ x : Fin n → Bool, (W C.gates (List.ofFn x)).getD (n + k) false =
          h.op.eval (h.inputs.map fun i =>
            if i < n + k then (W C.gates (List.ofFn x)).getD i false else false) := by
        intro x
        have e := W_spec C.gates (List.ofFn x) k h hk
        rw [List.length_ofFn] at e
        exact e
      have hvk : v.val < n + k := by have := v.isLt; omega
      have hvj : v.val < n + j := by have := v.isLt; omega
      have hpk : n + j < n + k := by omega
      have hgval := gv0 g hgF.1 hgor v.val hgv
      rcases gl2 h hhF.1 hhF.2 v.val (n + j) (by have := v.isLt; omega) hvh hph with
        hand | hor
      · have e1 : ∀ x : Fin n → Bool, (W C.gates (List.ofFn x)).getD (n + k) false =
            ((W C.gates (List.ofFn x)).getD v.val false &&
              (W C.gates (List.ofFn x)).getD (n + j) false) := by
          intro x
          rw [hkeyk x, hand, if_pos hvk, if_pos hpk]
        rcases hgval with ⟨_, hg1⟩ | ⟨_, hg2⟩
        · refine Or.inr ⟨n + j, hpk, fun x => ?_⟩
          rw [e1 x]
          cases hw : (W C.gates (List.ofFn x)).getD (n + j) false with
          | false => simp
          | true =>
            have h2 := hg1 _ ((hkeyj x).symm.trans hw)
            rw [if_pos hvj] at h2
            rw [h2]; rfl
        · refine Or.inl ⟨false, fun x => ?_⟩
          rw [e1 x, hkeyj x, hg2, if_pos hvj]
          cases (W C.gates (List.ofFn x)).getD v.val false <;> rfl
      · have e1 : ∀ x : Fin n → Bool, (W C.gates (List.ofFn x)).getD (n + k) false =
            ((W C.gates (List.ofFn x)).getD v.val false ||
              (W C.gates (List.ofFn x)).getD (n + j) false) := by
          intro x
          rw [hkeyk x, hor, if_pos hvk, if_pos hpk]
        rcases hgval with ⟨_, hg1⟩ | ⟨_, hg2⟩
        · refine Or.inr ⟨v.val, hvk, fun x => ?_⟩
          rw [e1 x]
          cases hw : (W C.gates (List.ofFn x)).getD (n + j) false with
          | false => simp
          | true =>
            have h2 := hg1 _ ((hkeyj x).symm.trans hw)
            rw [if_pos hvj] at h2
            rw [h2]; rfl
        · refine Or.inl ⟨true, fun x => ?_⟩
          rw [e1 x, hkeyj x, hg2, if_pos hvj]
          cases (W C.gates (List.ofFn x)).getD v.val false <;> rfl
    · exact gl n C.gates k h hk hhF.1 hhF.2 (n + j) false hph
        (fun x => if_neg (by omega))
  obtain ⟨G', out', hF', hl', hf', _⟩ := sdl n f hncf C.gates C.output hF hf k hkl hkR
  have low := hmin G'.length ⟨⟨G',out'⟩,hF',le_rfl,hf'⟩
  change C.gates.length≤G'.length at low
  omega
end P2631
namespace New7919
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity P2631 C4095
abbrev val {n : ℕ} (C : Circuit) (x : Fin n → Bool) (w : ℕ) := (W C.gates (List.ofFn x)).getD w false
def Fixed {n : ℕ} (C : Circuit) (v : Fin n) (w : ℕ) := ∃ b : Bool, ∀ x : Fin n → Bool, val C (Function.update x v false) w=b
def Paid {n : ℕ} (C : Circuit) (v : Fin n) (k : ℕ) := ∃ g, C.gates[k]?=some g ∧
  (Fixed C v (n+k) ∨ ∃ w∈eff g, Fixed C v w)

theorem semanticPrice {n : ℕ} (C : Circuit) (v : Fin n) (hF : FanInTwo C)
    (hnc : ∃ x y, circuitFun n C (Function.update x v false)≠circuitFun n C (Function.update y v false))
    (S : Finset ℕ) (cover : ∀ k∈S, Paid C v k) :
    ∃ t, t+S.card≤C.size ∧ HasCircuitSize n (fun x => circuitFun n C (Function.update x v false)) t := by
  let f := circuitFun n C
  have hf (x : Fin n → Bool) : (W C.gates (List.ofFn x)).getD C.output false=f x := rfl
  obtain ⟨B, hB⟩ : ∃ B, B = n + C.gates.length := ⟨_, rfl⟩
  obtain ⟨G1, hG1⟩ : ∃ G1, G1 = C.gates.map (Rn v.val B) := ⟨_, rfl⟩
  obtain ⟨o1, ho1⟩ : ∃ o1, o1 = if C.output = v.val then B else C.output := ⟨_, rfl⟩
  have hlen1 : G1.length = C.gates.length := by rw [hG1, List.length_map]
  have hS : ∀ x : Fin n → Bool, ∀ m, m ≠ v.val →
      (W G1 (List.ofFn x)).getD m false
        = (W C.gates (List.ofFn (Function.update x v false))).getD m false := by
    intro x
    rw [hG1, hB]
    apply subst C.gates n v.val v.isLt (List.ofFn x) (List.ofFn (Function.update x v false))
      (by simp) (by simp)
    · intro i hi hiv
      rw [ofFn_getD x i hi, ofFn_getD (Function.update x v false) i hi,
        Function.update_apply, if_neg (fun h => hiv (congrArg Fin.val h))]
    · rw [ofFn_getD (Function.update x v false) v.val v.isLt, Function.update_apply, if_pos rfl]
  have hC1 : ∀ x : Fin n → Bool,
      (W G1 (List.ofFn x)).getD o1 false = f (Function.update x v false) := by
    intro x
    rw [← hf (Function.update x v false)]
    by_cases ho : C.output = v.val
    · rw [ho1, if_pos ho, ho, W_oob G1 (List.ofFn x) B (by rw [List.length_ofFn]; omega),
        W_inp C.gates (List.ofFn (Function.update x v false)) v.val
          (by rw [List.length_ofFn]; exact v.isLt),
        ofFn_getD (Function.update x v false) v.val v.isLt, Function.update_apply, if_pos rfl]
    · rw [ho1, if_neg ho]
      exact hS x C.output ho
  have hF1 : FT G1 := by
    intro g hg
    rw [hG1] at hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
    have h0 := hF g0 hg0
    exact ⟨h0.1, by simp only [Rn, List.length_map]; exact h0.2⟩
  have hncf : ∃ x y : Fin n → Bool, f x ≠ f y := by
    obtain ⟨x, y, hxy⟩ := hnc
    exact ⟨_, _, hxy⟩
  have hget1 : ∀ (k : ℕ) (g : Gate), C.gates[k]? = some g → G1[k]? = some (Rn v.val B g) := by
    intro k g hg
    rw [hG1, List.getElem?_map, hg]; rfl
  have hklt : ∀ (k : ℕ) (g : Gate), C.gates[k]? = some g → k < C.gates.length := by
    intro k g hg
    by_contra hcon
    rw [List.getElem?_eq_none (by omega)] at hg
    cases hg
  have hRn1 : ∀ g ∈ C.gates, (Rn v.val B g).op ∈
      ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ (Rn v.val B g).inputs.length ≤ 2 := by
    intro g hg
    have h0 := hF g hg
    exact ⟨h0.1, by simp only [Rn, List.length_map]; exact h0.2⟩

  have hSR : ∀ i∈S, i<G1.length ∧ Red n G1 i := by
    intro k hk
    obtain ⟨g,pg,fix|⟨w,hw,b,fix⟩⟩ := cover k hk
    · obtain ⟨b,hb⟩ := fix
      refine ⟨by have := hklt k g pg;omega,Or.inl ⟨b,?_⟩⟩
      intro x
      exact (hS x (n+k) (by have := v.isLt;omega)).trans (hb x)
    · have kk := hklt k g pg
      refine ⟨by omega,?_⟩
      have gm := hRn1 g (List.mem_of_getElem? pg)
      by_cases eq : w=v.val
      · subst w
        apply gl n G1 k (Rn v.val B g) (hget1 k g pg) gm.1 gm.2 B false
        · rw [eff_Rn]
          exact List.mem_map.mpr ⟨v.val,hw,if_pos rfl⟩
        · intro x
          exact if_neg (by omega)
      · apply gl n G1 k (Rn v.val B g) (hget1 k g pg) gm.1 gm.2 w (if w<n+k then b else false)
        · rw [eff_Rn]
          exact List.mem_map.mpr ⟨w,hw,if_neg eq⟩
        · intro x
          rw [hS x w eq,show (W C.gates (List.ofFn (Function.update x v false))).getD w false=b from fix x]
  obtain ⟨gs,o,fan,cost,ev⟩ := iter n (fun x => f (Function.update x v false)) hnc S.card S rfl G1 o1 hF1 hC1 hSR
  exact ⟨gs.length,by change _≤C.gates.length;omega,⟨⟨gs,o⟩,fan,le_rfl,ev⟩⟩

theorem rawFixed {n : ℕ} (C : Circuit) (v : Fin n) :
    ∀ x : Fin n → Bool, val C (Function.update x v false) v.val=false := by
  intro x
  rw [show val C (Function.update x v false) v.val = _ from
        W_inp C.gates (List.ofFn (Function.update x v false)) v.val (by simpa using v.isLt),
      ofFn_getD (Function.update x v false) v.val v.isLt]
  simp

private theorem eqGate {n : ℕ} (C : Circuit) {k : ℕ} {g : Gate} (atG : C.gates[k]?=some g)
    (x : Fin n → Bool) : val C x (n+k) =
      g.op.eval (g.inputs.map fun i => if i<n+k then val C x i else false) := by
  have h := W_spec C.gates (List.ofFn x) k g atG
  simpa only [List.length_ofFn] using h

theorem readerFixed {n : ℕ} (C : Circuit) (v : Fin n) (fan : FanInTwo C) {k g}
    (atG : C.gates[k]?=some g) (direct : v.val∈eff g) (op : g.op≠.or) : Fixed C v (n+k) := by
  have small : v.val<n+k := by have := v.isLt;omega
  rcases gv0 g (fan g (List.mem_of_getElem? atG)).1 op v.val direct with ⟨_,rule⟩|⟨_,rule⟩
  · refine ⟨false,fun x => Bool.eq_false_iff.mpr ?_⟩
    intro pos
    rw [eqGate C atG] at pos
    have := rule _ pos
    change (if v.val<n+k then val C (Function.update x v false) v.val else false)=true at this
    rw [if_pos small,rawFixed C v x] at this
    contradiction
  · exact ⟨true,fun x => by rw [eqGate C atG,rule,if_pos small,rawFixed];rfl⟩

theorem bothFixed {n : ℕ} (C : Circuit) (v : Fin n) (fan : FanInTwo C) {k g}
    (atG : C.gates[k]?=some g) {a b : ℕ} (ab : a≠b) (ha : a∈eff g) (hb : b∈eff g)
    (fa : Fixed C v a) (fb : Fixed C v b) : Fixed C v (n+k) := by
  obtain ⟨xv,fx⟩ := fa
  obtain ⟨yv,fy⟩ := fb
  have ok := fan g (List.mem_of_getElem? atG)
  rcases gl2 g ok.1 ok.2 a b ab ha hb with rule|rule
  · refine ⟨((if a<n+k then xv else false) && (if b<n+k then yv else false)),fun x => ?_⟩
    rw [eqGate C atG,rule,fx,fy]
  · refine ⟨((if a<n+k then xv else false) || (if b<n+k then yv else false)),fun x => ?_⟩
    rw [eqGate C atG,rule,fx,fy]

theorem fixedConsumer {n : ℕ} (C : Circuit) (v : Fin n) (lm : IsMinimalCircuit n C)
    (nc : ∃ x y,circuitFun n C (Function.update x v false)≠circuitFun n C (Function.update y v false))
    {i g} (atG : C.gates[i]?=some g) (f : Fixed C v (n+i)) :
    ∃ k h, i<k ∧ C.gates[k]?=some h ∧ n+i∈eff h := by
  apply live C lm i
  · by_contra! no
    rw [List.getElem?_eq_none no] at atG
    contradiction
  · intro eq
    obtain ⟨b,hb⟩ := f
    obtain ⟨x,y,diff⟩ := nc
    apply diff
    change val C _ C.output=val C _ C.output
    rw [eq,hb,hb]

/-- At one input, any two distinct non-OR readers suffice, even when both are unary
inverters or one is an inverter and the other is an AND. -/
theorem twoNonOr {n : ℕ} (C : Circuit) (v : Fin n) (lm : IsMinimalCircuit n C)
    (nc : ∃ x y,circuitFun n C (Function.update x v false)≠circuitFun n C (Function.update y v false))
    {i j : ℕ} {g h : Gate} (ij : i≠j) (gi : C.gates[i]?=some g) (hj : C.gates[j]?=some h)
    (gv : v.val∈eff g) (hv : v.val∈eff h) (gop : g.op≠.or) (hop : h.op≠.or) :
    ∃ t, t+4≤C.size ∧ HasCircuitSize n (fun x => circuitFun n C (Function.update x v false)) t := by
  classical
  have hmin (t : ℕ) : HasCircuitSize n (circuitFun n C) t → C.size≤t := by
    rintro ⟨D,fan,cost,eq⟩
    exact (lm.2 D fan (funext eq)).trans cost
  have nonconst : ∃ x y,circuitFun n C x≠circuitFun n C y := by obtain ⟨x,y,d⟩ := nc;exact ⟨_,_,d⟩
  have fi := readerFixed C v lm.1 gi gv gop
  have fj := readerFixed C v lm.1 hj hv hop
  have pi : Paid C v i := ⟨g,gi,Or.inl fi⟩
  have pj : Paid C v j := ⟨h,hj,Or.inl fj⟩
  obtain ⟨k,s,ik,ks,ksg⟩ := fixedConsumer C v lm nc gi fi
  obtain ⟨l,t,jl,lt,lth⟩ := fixedConsumer C v lm nc hj fj
  have pk : Paid C v k := ⟨s,ks,Or.inr ⟨n+i,ksg,fi⟩⟩
  have pl : Paid C v l := ⟨t,lt,Or.inr ⟨n+j,lth,fj⟩⟩
  have kj : k≠j := by
    rintro rfl
    have eq := ks.symm.trans hj
    have sv : v.val∈eff s := by rw [Option.some.inj eq];exact hv
    exact no_recombine (circuitFun n C) C v lm.1 (fun _ => rfl) hmin nonconst i k g s gi ks gop gv ksg sv
  have li : l≠i := by
    rintro rfl
    have eq := lt.symm.trans gi
    have tv : v.val∈eff t := by rw [Option.some.inj eq];exact gv
    exact no_recombine (circuitFun n C) C v lm.1 (fun _ => rfl) hmin nonconst j l h t hj lt hop hv lth tv
  have final (a b c d : ℕ) (pa : Paid C v a) (pb : Paid C v b) (pc : Paid C v c) (pd : Paid C v d)
      (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d) :
      ∃ s, s+4≤C.size ∧ HasCircuitSize n (fun x => circuitFun n C (Function.update x v false)) s := by
    have four : ({a,b,c,d} : Finset ℕ).card=4 := by simp [ab,ac,ad,bc,bd,cd]
    obtain ⟨s,sz,hh⟩ := semanticPrice C v lm.1 nc {a,b,c,d} (by
      intro w hw
      simp only [Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with rfl|rfl|rfl|rfl <;> assumption)
    exact ⟨s,by simpa [four] using sz,hh⟩
  by_cases kl : k=l
  · subst l
    have eq := ks.symm.trans lt
    cases eq
    have fk := bothFixed C v lm.1 ks (show n+i≠n+j by omega) ksg lth fi fj
    obtain ⟨w,z,kw,wz,wsk⟩ := fixedConsumer C v lm nc ks fk
    have pw : Paid C v w := ⟨z,wz,Or.inr ⟨n+k,wsk,fk⟩⟩
    exact final i j k w pi pj pk pw ij (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact final i j k l pi pj pk pl ij (by omega) li.symm kj.symm (by omega) kl

end New7919

namespace PEqualNP.Outside.FifthCore136586

-- Designated-input elimination from 6496e9ec3ec918a1a1af125121957f23d8defc73:lean/PEqualNP/Outside/L_meta_574.lean, under local namespaces.
-- The generic circuit restriction results below are adapted from the cited project modules.
open PEqualNP.MetaComplexity

-- Shared results from PEqualNP.MetaComplexity.Helpers.Shannon.

namespace PendantHelpers

open PEqualNP.CircuitLowerBounds

def zz0 (gs:List Gate) (w:List Bool):List Bool:=
  gs.foldl (fun w g=> w ++ [g.op.eval (g.inputs.map fun i=> w.getD i false)]) w

theorem zz7 (gs gs':List Gate) (w:List Bool):
    zz0 (gs ++ gs') w=zz0 gs' (zz0 gs w):=by
  simp [zz0,List.foldl_append]

theorem wiresFrom_prefix (gs:List Gate): ∀ w:List Bool,
    ∃ t:List Bool,zz0 gs w=w ++ t ∧ t.length=gs.length:=by
  induction gs with
  | nil=> intro w; exact ⟨[],by simp [zz0],rfl⟩
  | cons g gs ih=>
    intro w
    obtain ⟨t,ht,hl⟩ :=ih (w ++ [g.op.eval (g.inputs.map fun i=> w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i=> w.getD i false) ::t, ?_,by simp [hl]⟩
    have:zz0 (g ::gs) w
        =zz0 gs (w ++ [g.op.eval (g.inputs.map fun i=> w.getD i false)]):=rfl
    rw [this,ht]; simp

theorem zz5 (gs:List Gate) (w:List Bool):
    (zz0 gs w).length=w.length + gs.length:=by
  obtain ⟨t,ht,hl⟩ :=wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem zzd (gs:List Gate) (w:List Bool) (i:ℕ) (h:i < w.length):
    (zz0 gs w).getD i false=w.getD i false:=by
  obtain ⟨t,ht,_⟩ :=wiresFrom_prefix gs w
  rw [ht,List.getD_append _ _ _ _ h]

def Ok (g:Gate):Prop:=
  g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2

end PendantHelpers

-- Shared results from PEqualNP.MetaComplexity.Helpers.Support.

namespace PendantHelpers

open PEqualNP.CircuitLowerBounds

variable {n:ℕ}

theorem zz9 {α:Type} (L:List α) (S d:α) (j:ℕ) (h:j ≠ L.length):
    (L ++ [S]).getD j d=L.getD j d:=by
  by_cases hj:j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega),List.getD_eq_default _ _ (by omega)]

theorem zzb {α:Type} (L:List α) (S d:α):(L ++ [S]).getD L.length d=S:=by
  simp

def gateSupp (L:List (Finset (Fin n))) (g:Gate):Finset (Fin n):=
  (g.inputs.map fun a=> L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union (l:List ℕ) (F:ℕ → Finset (Fin n)) (i:Fin n):
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l,i ∈ F a:=by
  induction l with
  | nil=> simp
  | cons b l ih=> simp [ih]

theorem mem_gateSupp (L:List (Finset (Fin n))) (g:Gate) (i:Fin n):
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs,i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def zz2 (gs:List Gate) (L:List (Finset (Fin n))):List (Finset (Fin n)):=
  gs.foldl (fun L g=> L ++ [gateSupp L g]) L

def zz1 (n:ℕ):List (Finset (Fin n)):=List.ofFn fun i:Fin n=> {i}

def Agree (x y:Fin n → Bool) (L:List (Finset (Fin n))) (w w':List Bool):Prop:=
  L.length=w.length ∧ w.length=w'.length ∧
    ∀ j:ℕ,(∀ i ∈ L.getD j ∅,x i=y i) → w.getD j false=w'.getD j false

theorem zz18 (x y:Fin n → Bool) (gs:List Gate):
    ∀ (L:List (Finset (Fin n))) (w w':List Bool),Agree x y L w w' →
      Agree x y (zz2 gs L) (zz0 gs w) (zz0 gs w'):=by
  induction gs with
  | nil=> intro L w w' h; exact h
  | cons g gs ih=>
    intro L w w' h
    obtain ⟨h1,h2,h3⟩ :=h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i=> w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i=> w'.getD i false)])
    refine ⟨by simp [h1],by simp [h2], ?_⟩
    intro j hj
    by_cases hjl:j=L.length
    · subst hjl
      rw [zzb] at hj
      rw [h1,zzb,h2,zzb]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi=> hj i ((mem_gateSupp L g i).2 ⟨a,ha,hi⟩))
    · rw [zz9 _ _ _ _ hjl] at hj
      rw [zz9 _ _ _ _ (by omega),zz9 _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs (x y:Fin n → Bool):
    Agree x y (zz1 n) (List.ofFn x) (List.ofFn y):=by
  refine ⟨by simp [zz1],by simp, ?_⟩
  intro j hj
  by_cases hjn:j < n
  · have hx:x ⟨j,hjn⟩ =y ⟨j,hjn⟩ :=hj _ (by simp [zz1,hjn])
    simp [hjn,hx]
  · rw [List.getD_eq_default _ _ (by simp; omega),List.getD_eq_default _ _ (by simp; omega)]

end PendantHelpers

-- Shared results from PEqualNP.MetaComplexity.Helpers.Elim.

namespace PendantHelpers

open PEqualNP.CircuitLowerBounds

def NOk (g:Gate):Prop:=Ok g ∧ (g.op=GateOp.not → g.inputs.length ≤ 1)

abbrev Stat:=Bool ⊕ ℕ

def Stat.val (w:List Bool):Stat → Bool
  | Sum.inl c=> c
  | Sum.inr j=> w.getD j false

def Stat.Valid (m:ℕ):Stat → Prop
  | Sum.inl _=> True
  | Sum.inr j=> j < m

def simpNot (m:ℕ):List Stat → Option Gate × Stat
  | []=> (none,Sum.inl true)
  | Sum.inl c ::_=> (none,Sum.inl (!c))
  | Sum.inr j ::_=> (some ⟨GateOp.not,[j]⟩,Sum.inr m)

def simpAnd (m:ℕ):List Stat → Option Gate × Stat
  | []=> (none,Sum.inl true)
  | [Sum.inl c]=> (none,Sum.inl c)
  | [Sum.inr j]=> (none,Sum.inr j)
  | [Sum.inl c,Sum.inl d]=> (none,Sum.inl (c && d))
  | [Sum.inl c,Sum.inr j]=> (none,bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j,Sum.inl c]=> (none,bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j,Sum.inr k]=> (some ⟨GateOp.and,[j,k]⟩,Sum.inr m)
  | _=> (none,Sum.inl false)

def simpOr (m:ℕ):List Stat → Option Gate × Stat
  | []=> (none,Sum.inl false)
  | [Sum.inl c]=> (none,Sum.inl c)
  | [Sum.inr j]=> (none,Sum.inr j)
  | [Sum.inl c,Sum.inl d]=> (none,Sum.inl (c || d))
  | [Sum.inl c,Sum.inr j]=> (none,bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j,Sum.inl c]=> (none,bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j,Sum.inr k]=> (some ⟨GateOp.or,[j,k]⟩,Sum.inr m)
  | _=> (none,Sum.inl false)

def simplify (op:GateOp) (m:ℕ) (ins:List Stat):Option Gate × Stat:=
  match op with
  | GateOp.and=> simpAnd m ins
  | GateOp.or=> simpOr m ins
  | GateOp.not=> simpNot m ins
  | _=> (none,Sum.inl false)

theorem simplify_count (op:GateOp) (m:ℕ) (ins:List Stat)
    (hop:op=GateOp.and ∨ op=GateOp.or ∨ op=GateOp.not) (hlen:ins.length ≤ 2)
    (hnot:op=GateOp.not → ins.length ≤ 1) (hc: ∃ c,Sum.inl c ∈ ins):
    (simplify op m ins).1=none:=by
  obtain ⟨c,hc⟩ :=hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify,simpAnd]
  · rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify,simpOr]
  · have:=hnot rfl
    rcases ins with _ | ⟨a,_ | ⟨b,l⟩⟩ <;> (try cases a) <;> simp_all [simplify,simpNot]

theorem simplify_sound (op:GateOp) (hop:op=GateOp.and ∨ op=GateOp.or ∨ op=GateOp.not)
    (w:List Bool) (ins:List Stat) (hlen:ins.length ≤ 2)
    (hv: ∀ s ∈ ins,s.Valid w.length):
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (zz0 (simplify op w.length ins).1.toList w)
      =op.eval (ins.map (Stat.val w)):=by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
    · simp [simplify,simpAnd,Stat.Valid,Stat.val,GateOp.eval]
    · cases a <;> simp_all [simplify,simpAnd,Stat.Valid,Stat.val,GateOp.eval,zz0]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify,simpAnd,Stat.Valid,Stat.val,GateOp.eval,zz0]
    · simp at hlen
  · rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
    · simp [simplify,simpOr,Stat.Valid,Stat.val,GateOp.eval]
    · cases a <;> simp_all [simplify,simpOr,Stat.Valid,Stat.val,GateOp.eval,zz0]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify,simpOr,Stat.Valid,Stat.val,GateOp.eval,zz0]
    · simp at hlen
  · rcases ins with _ | ⟨a,l⟩
    · simp [simplify,simpNot,Stat.Valid,Stat.val,GateOp.eval]
    · cases a <;> simp_all [simplify,simpNot,Stat.Valid,Stat.val,GateOp.eval,zz0]

def zz4 (n:ℕ) (acc:List Stat × List Gate) (g:Gate):List Stat × List Gate:=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i=> acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i=> acc.1.getD i (Sum.inl false))).1.toList)

def elim (n:ℕ) (gs:List Gate) (acc:List Stat × List Gate):List Stat × List Gate:=
  gs.foldl (zz4 n) acc

theorem zz13 {α:Type} (L:List α) (S d:α) (k:ℕ) (h:L.length=k):
    (L ++ [S]).getD k d=S:=by
  subst h; simp

theorem elim_getD (n k:ℕ) (d:Stat) (gs:List Gate): ∀ acc:List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d=acc.1.getD k d:=by
  induction gs with
  | nil=> intro acc _; rfl
  | cons g gs ih=>
    intro acc hk
    have h3:elim n (g ::gs) acc=elim n gs (zz4 n acc g):=rfl
    rw [h3,ih (zz4 n acc g) (by simp [zz4]; omega)]
    exact zz9 _ _ _ _ (by omega)

theorem toList_length_le {α:Type} (o:Option α):o.toList.length ≤ 1:=by
  cases o <;> simp

theorem elim_len (n:ℕ) (gs:List Gate): ∀ acc:List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length:=by
  induction gs with
  | nil=> intro acc; simp [elim]
  | cons g gs ih=>
    intro acc
    have h1:=ih (zz4 n acc g)
    have h2:(zz4 n acc g).2.length ≤ acc.2.length + 1:=by
      simp only [zz4,List.length_append]
      have:=toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i=> acc.1.getD i (Sum.inl false))).1
      omega
    have h3:elim n (g ::gs) acc=elim n gs (zz4 n acc g):=rfl
    rw [h3,List.length_cons]; omega

theorem Stat.valid_mono {m m':ℕ} (h:m ≤ m'): ∀ s:Stat,s.Valid m → s.Valid m'
  | Sum.inl _,_=> trivial
  | Sum.inr _,hj=> lt_of_lt_of_le hj h

theorem Stat.val_append (w t:List Bool): ∀ s:Stat,s.Valid w.length →
    s.val (w ++ t)=s.val w
  | Sum.inl _,_=> rfl
  | Sum.inr _,hj=> List.getD_append _ _ _ _ hj

def Inv (n:ℕ) (y:List Bool) (w:List Bool) (acc:List Stat × List Gate):Prop:=
  acc.1.length=w.length ∧ ∀ i:ℕ,
    (acc.1.getD i (Sum.inl false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Sum.inl false)).val (zz0 acc.2 y)=w.getD i false

theorem inv_elim (n:ℕ) (y:List Bool) (hy:y.length=n) (gs:List Gate):
    ∀ (w:List Bool) (acc:List Stat × List Gate),(∀ g ∈ gs,Ok g) → Inv n y w acc →
      Inv n y (zz0 gs w) (elim n gs acc):=by
  induction gs with
  | nil=> intro w acc _ h; exact h
  | cons g gs ih=>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i=> w.getD i false)]) (zz4 n acc g)
      (fun g' hg'=> hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl,hi⟩ :=h
    set w':=zz0 acc.2 y with hw'
    have lw':w'.length=n + acc.2.length:=by rw [hw',zz5,hy]
    set ins:=g.inputs.map fun i=> acc.1.getD i (Sum.inl false) with hins
    have hgok:=hok g List.mem_cons_self
    have hs:=simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a,_,rfl⟩ :=List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r:=simplify g.op (n + acc.2.length) ins with hr
    have hvals:ins.map (Stat.val w')=g.inputs.map fun i=> w.getD i false:=by
      rw [hins,List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew:zz0 (acc.2 ++ r.1.toList) y=zz0 r.1.toList w':=by
      rw [zz7]
    obtain ⟨t,ht,htl⟩ :=wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [zz4,hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Sum.inl false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Sum.inl false)).val (zz0 (acc.2 ++ r.1.toList) y)=_
    rw [hnew,List.length_append, ← Nat.add_assoc]
    by_cases hil:i=acc.1.length
    · subst hil
      rw [zzb,hl,zzb]
      exact ⟨hs.1,by rw [hs.2,hvals]⟩
    · rw [zz9 _ _ _ _ hil,zz9 _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht,Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

end PendantHelpers

-- Shared results from PEqualNP.MetaComplexity.Helpers.Parity.

namespace PendantHelpers

open PEqualNP.CircuitLowerBounds

theorem elim_cons (n:ℕ) (g:Gate) (gs:List Gate) (acc:List Stat × List Gate):
    elim n (g ::gs) acc=elim n gs (zz4 n acc g):=rfl

theorem elim_append (n:ℕ) (pre post:List Gate) (acc:List Stat × List Gate):
    elim n (pre ++ post) acc=elim n post (elim n pre acc):=by
  simp [elim,List.foldl_append]

theorem elim_fst_len (n:ℕ) (gs:List Gate): ∀ acc:List Stat × List Gate,
    (elim n gs acc).1.length=acc.1.length + gs.length:=by
  induction gs with
  | nil=> intro acc; rfl
  | cons g gs ih=>
    intro acc
    rw [elim_cons,ih]
    simp only [zz4,List.length_append,List.length_cons,List.length_nil]
    omega

theorem simplify_const (op:GateOp) (m:ℕ) (ins:List Stat)
    (hop:op=GateOp.and ∨ op=GateOp.or ∨ op=GateOp.not) (hlen:ins.length ≤ 2)
    (hnot:op=GateOp.not → ins.length ≤ 1) (b:Bool)
    (hand:op=GateOp.and → b=false) (hor:op=GateOp.or → b=true)
    (hc:Sum.inl b ∈ ins): ∃ c,(simplify op m ins).2=Sum.inl c:=by
  rcases hop with rfl | rfl | rfl
  · have:=hand rfl
    subst this
    rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify,simpAnd]
  · have:=hor rfl
    subst this
    rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify,simpOr]
  · have:=hnot rfl
    rcases ins with _ | ⟨a,_ | ⟨d,l⟩⟩ <;> (try cases a) <;> simp_all [simplify,simpNot]

theorem elimStep_none (n:ℕ) (acc:List Stat × List Gate) (g:Gate) (hg:NOk g) (k:ℕ)
    (hk:k ∈ g.inputs) (c:Bool) (hc:acc.1.getD k (Sum.inl false)=Sum.inl c):
    (zz4 n acc g).2.length=acc.2.length:=by
  have hnone:(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i=> acc.1.getD i (Sum.inl false))).1=none:=by
    apply simplify_count
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h; simpa using hg.2 h
    · exact ⟨c,List.mem_map.2 ⟨k,hk,hc⟩⟩
  show (acc.2 ++ (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i=> acc.1.getD i (Sum.inl false))).1.toList).length=_
  rw [hnone]; simp

def zzf (g:Gate):Bool:=
  match g.op with
  | GateOp.or=> true
  | _=> false

theorem elimStep_const (n:ℕ) (acc:List Stat × List Gate) (g:Gate) (hg:NOk g) (k:ℕ)
    (hk:k ∈ g.inputs) (hc:acc.1.getD k (Sum.inl false)=Sum.inl (zzf g)):
    ∃ c,(zz4 n acc g).1.getD acc.1.length (Sum.inl false)=Sum.inl c:=by
  have e:(zz4 n acc g).1.getD acc.1.length (Sum.inl false)
      =(simplify g.op (n + acc.2.length)
        (g.inputs.map fun i=> acc.1.getD i (Sum.inl false))).2:=zzb _ _ _
  rw [e]
  apply simplify_const _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h=> by simpa using hg.2 h)
    (zzf g)
  · intro h; simp [zzf,h]
  · intro h; simp [zzf,h]
  · exact List.mem_map.2 ⟨k,hk,hc⟩

theorem suppsFrom_append {n:ℕ} (pre post:List Gate) (L:List (Finset (Fin n))):
    zz2 (pre ++ post) L=zz2 post (zz2 pre L):=by
  simp [zz2,List.foldl_append]

theorem length_suppsFrom {n:ℕ} (gs:List Gate): ∀ L:List (Finset (Fin n)),
    (zz2 gs L).length=L.length + gs.length:=by
  induction gs with
  | nil=> intro L; rfl
  | cons g gs ih=>
    intro L
    have h:zz2 (g ::gs) L=zz2 gs (L ++ [gateSupp L g]):=rfl
    rw [h,ih]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

end PendantHelpers

-- Shared results from PEqualNP.MetaComplexity.Helpers.Parity3.

namespace PendantHelpers

open PEqualNP.CircuitLowerBounds

def CleanGate (m:ℕ) (g:Gate):Prop:=
  (g.op=GateOp.not ∧ ∃ j,j < m ∧ g.inputs=[j]) ∨
  ((g.op=GateOp.and ∨ g.op=GateOp.or) ∧ ∃ j k,j < m ∧ k < m ∧ g.inputs=[j,k])

def zz3 (m:ℕ) (gs:List Gate):Prop:=
  ∀ (p:ℕ) (g:Gate),gs[p]? =some g → CleanGate (m + p) g

theorem CleanGate.nok {m:ℕ} {g:Gate} (h:CleanGate m g):NOk g:=by
  rcases h with ⟨h1,j,_,h2⟩ | ⟨h1 | h1,j,k,_,_,h2⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inr (Or.inr rfl)
    · rw [h2]; simp
    · intro _; rw [h2]; simp
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inl rfl
    · rw [h2]; simp
    · intro h; rw [h1] at h; cases h
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inr (Or.inl rfl)
    · rw [h2]; simp
    · intro h; rw [h1] at h; cases h

theorem CleanGate.lt {m:ℕ} {g:Gate} (h:CleanGate m g): ∀ a ∈ g.inputs,a < m:=by
  intro a ha
  rcases h with ⟨_,j,hj,h2⟩ | ⟨_,j,k,hj,hk,h2⟩
  · rw [h2] at ha
    simp at ha
    subst ha; exact hj
  · rw [h2] at ha
    simp at ha
    rcases ha with rfl | rfl
    · exact hj
    · exact hk

theorem clean_nok (m:ℕ) (gs:List Gate) (h:zz3 m gs): ∀ g ∈ gs,NOk g:=by
  intro g hg
  obtain ⟨p,hp⟩ :=List.mem_iff_getElem?.1 hg
  exact (h p g hp).nok

theorem simplify_clean (op:GateOp) (m:ℕ) (ins:List Stat) (hv: ∀ s ∈ ins,s.Valid m):
    ∀ g ∈ (simplify op m ins).1,CleanGate m g:=by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    refine Or.inr ⟨Or.inl rfl,_,_, ?_, ?_,rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    refine Or.inr ⟨Or.inr rfl,_,_, ?_, ?_,rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a,l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    refine Or.inl ⟨rfl,_, ?_,rfl⟩
    exact hv _ List.mem_cons_self
  · simp at hg
  · simp at hg

theorem toList_getElem? {α : Type} (o : Option α) (k : ℕ) (a : α)
    (h : o.toList[k]? = some a) : k = 0 ∧ a ∈ o := by
  cases o with
  | none => simp at h
  | some b =>
    cases k with
    | zero => simp at h; simp [h]
    | succ k => simp at h

theorem clean_elim (n:ℕ) (y:List Bool) (hy:y.length=n) (gs:List Gate):
    ∀ (w:List Bool) (acc:List Stat × List Gate),(∀ g ∈ gs,Ok g) → Inv n y w acc →
      zz3 n acc.2 → zz3 n (elim n gs acc).2:=by
  induction gs with
  | nil=> intro w acc _ _ h; exact h
  | cons g gs ih=>
    intro w acc hok hinv hcl
    have hinv':Inv n y (zz0 [g] w) (zz4 n acc g):=
      inv_elim n y hy [g] w acc (fun g' hg'=> hok g' (by simp at hg'; simp [hg'])) hinv
    refine ih _ (zz4 n acc g) (fun g' hg'=> hok g' (List.mem_cons_of_mem _ hg')) hinv' ?_
    intro p g' hp
    have hp':(acc.2 ++ (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i=> acc.1.getD i (Sum.inl false))).1.toList)[p]? =some g':=hp
    by_cases hlt:p < acc.2.length
    · rw [List.getElem?_append_left hlt] at hp'
      exact hcl p g' hp'
    · rw [List.getElem?_append_right (by omega)] at hp'
      obtain ⟨h0,hmem⟩ :=toList_getElem? _ _ _ hp'
      have hpl:p=acc.2.length:=by omega
      rw [hpl]
      exact simplify_clean _ _ _ (fun s hs=> by
        obtain ⟨a,_,rfl⟩ :=List.mem_map.1 hs
        exact (hinv.2 a).1) g' hmem

def HasClean (n:ℕ) (f:(Fin n → Bool) → Bool) (s:ℕ):Prop:=
  ∃ (gs:List Gate) (o:ℕ),zz3 n gs ∧ gs.length ≤ s ∧
    ∀ x:Fin n → Bool,(zz0 gs (List.ofFn x)).getD o false=f x

def zz6 (n:ℕ):List Stat:=List.ofFn (fun i:Fin n=> Sum.inr i)

theorem inv_id (n:ℕ) (y:Fin n → Bool):
    Inv n (List.ofFn y) (List.ofFn y) (zz6 n,[]):=by
  refine ⟨by simp [zz6], ?_⟩
  intro i
  by_cases hlt:i < n
  · simp [zz6,hlt,Stat.Valid,Stat.val,zz0]
  · rw [List.getD_eq_default _ _ (by simp [zz6]; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial,rfl⟩

theorem clean_of (n:ℕ) (f:(Fin n → Bool) → Bool) (s:ℕ)
    (hnc: ∃ y y':Fin n → Bool,f y ≠ f y') (h:HasCircuitSize n f s):HasClean n f s:=by
  obtain ⟨C,ok,hsz,hev⟩ :=h
  have hsz':C.gates.length ≤ s:=hsz
  have hok: ∀ g ∈ C.gates,Ok g:=ok
  set acc:=elim n C.gates (zz6 n,[]) with hacc
  have hinv: ∀ y:Fin n → Bool,
      Inv n (List.ofFn y) (zz0 C.gates (List.ofFn y)) acc:=
    fun y=> inv_elim n _ (by simp) C.gates _ _ hok (inv_id n y)
  have hval: ∀ y:Fin n → Bool,
      (acc.1.getD C.output (Sum.inl false)).val (zz0 acc.2 (List.ofFn y))=f y:=by
    intro y
    rw [((hinv y).2 C.output).2, ← hev y]; rfl
  cases hst:acc.1.getD C.output (Sum.inl false) with
  | inl c=>
    exfalso
    obtain ⟨y,y',hne⟩ :=hnc
    apply hne
    rw [← hval y, ← hval y',hst]; rfl
  | inr j=>
    refine ⟨acc.2,j, ?_, ?_, ?_⟩
    · exact clean_elim n (List.ofFn fun _:Fin n=> false) (by simp) C.gates _ _ hok
        (inv_id n _) (by intro p g hp; simp at hp)
    · have:=elim_len n C.gates (zz6 n,[])
      rw [← hacc] at this
      simp only [List.length_nil,zero_add] at this
      omega
    · intro y
      have:=hval y
      rw [hst] at this
      exact this

theorem getD_ofFn {α:Type} (m:ℕ) (F:Fin m → α) (d:α) (j:Fin m):
    (List.ofFn F).getD j d=F j:=by
  simp

def zz10 (n:ℕ) (i:Fin (n + 1)) (b:Bool):List Stat:=
  List.ofFn (Fin.insertNth i (Sum.inl b) (fun k:Fin n=> Sum.inr k):Fin (n + 1) → Stat)

theorem zz15 (n:ℕ) (i:Fin (n + 1)) (b:Bool):(zz10 n i b).length=n + 1:=by
  simp [zz10]

theorem statAt_at (n:ℕ) (i:Fin (n + 1)) (b:Bool):
    (zz10 n i b).getD i (Sum.inl false)=Sum.inl b:=by
  rw [zz10,getD_ofFn,Fin.insertNth_apply_same]

theorem statAt_above (n:ℕ) (i:Fin (n + 1)) (b:Bool) (k:Fin n):
    (zz10 n i b).getD (i.succAbove k) (Sum.inl false)=Sum.inr (k:ℕ):=by
  rw [zz10,getD_ofFn,Fin.insertNth_apply_succAbove]

theorem inv_at (n:ℕ) (i:Fin (n + 1)) (b:Bool) (y:Fin n → Bool):
    Inv n (List.ofFn y) (List.ofFn (Fin.insertNth i b y:Fin (n + 1) → Bool))
      (zz10 n i b,[]):=by
  refine ⟨by simp [zz10], ?_⟩
  have key: ∀ j:Fin (n + 1),
      ((zz10 n i b).getD j (Sum.inl false)).Valid (n + 0) ∧
      ((zz10 n i b).getD j (Sum.inl false)).val (List.ofFn y)
        =(List.ofFn (Fin.insertNth i b y:Fin (n + 1) → Bool)).getD j false:=by
    intro j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k,rfl⟩
    · rw [statAt_at,getD_ofFn,Fin.insertNth_apply_same]
      exact ⟨trivial,rfl⟩
    · rw [statAt_above,getD_ofFn,Fin.insertNth_apply_succAbove]
      refine ⟨?_, ?_⟩
      · show (k:ℕ) < n + 0
        have:=k.isLt
        omega
      · show (List.ofFn y).getD k false=y k
        exact getD_ofFn n y false k
  intro j
  by_cases hlt:j < n + 1
  · exact key ⟨j,hlt⟩
  · show ((zz10 n i b).getD j (Sum.inl false)).Valid (n + 0) ∧
      ((zz10 n i b).getD j (Sum.inl false)).val (List.ofFn y)
        =(List.ofFn (Fin.insertNth i b y:Fin (n + 1) → Bool)).getD j false
    rw [List.getD_eq_default _ _ (by rw [zz15]; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial,rfl⟩

def stF (n:ℕ) (gs:List Gate) (i:Fin (n + 1)) (b:Bool) (a:ℕ):Stat:=
  (elim n gs (zz10 n i b,[])).1.getD a (Sum.inl false)

theorem stF_self (n:ℕ) (gs:List Gate) (i:Fin (n + 1)) (b:Bool):
    stF n gs i b i=Sum.inl b:=by
  show (elim n gs (zz10 n i b,[])).1.getD i (Sum.inl false)=_
  rw [elim_getD n i _ gs _ (by
    show (i:ℕ) < (zz10 n i b).length
    rw [zz15]; exact i.isLt)]
  exact statAt_at n i b

theorem split_at {α:Type}: ∀ (l:List α) (p:ℕ) (g:α),l[p]? =some g →
    ∃ pre post,l=pre ++ g ::post ∧ pre.length=p:=by
  intro l
  induction l with
  | nil=> intro p g h; simp at h
  | cons x l ih=>
    intro p g h
    cases p with
    | zero=>
      simp at h
      subst h
      exact ⟨[],l,rfl,rfl⟩
    | succ p=>
      simp at h
      obtain ⟨pre,post,rfl,rfl⟩ :=ih p g h
      exact ⟨x ::pre,post,rfl,rfl⟩

theorem zz17 (n:ℕ) (pre:List Gate) (g:Gate) (post:List Gate)
    (acc:List Stat × List Gate) (a:ℕ) (d:Stat) (h:a ≤ acc.1.length + pre.length):
    (elim n (pre ++ g ::post) acc).1.getD a d=(zz4 n (elim n pre acc) g).1.getD a d:=by
  rw [elim_append,elim_cons,elim_getD n a d post _ (by
    show a < ((elim n pre acc).1 ++ [_]).length
    rw [List.length_append,elim_fst_len,List.length_singleton]; omega)]

theorem zz16 (n:ℕ) (pre:List Gate) (g:Gate) (post:List Gate)
    (acc:List Stat × List Gate) (a:ℕ) (d:Stat) (h:a < acc.1.length + pre.length):
    (elim n (pre ++ g ::post) acc).1.getD a d=(elim n pre acc).1.getD a d:=by
  rw [zz17 n pre g post acc a d (le_of_lt h)]
  show ((elim n pre acc).1 ++ [_]).getD a d=_
  exact zz9 _ _ _ _ (by rw [elim_fst_len]; omega)

theorem const_of_read (n:ℕ) (gs:List Gate) (acc:List Stat × List Gate) (p:ℕ) (g:Gate)
    (hp:gs[p]? =some g) (hg:NOk g) (a:ℕ) (ha:a ∈ g.inputs)
    (hlt:a < acc.1.length + p)
    (hc:(elim n gs acc).1.getD a (Sum.inl false)=Sum.inl (zzf g)):
    ∃ c,(elim n gs acc).1.getD (acc.1.length + p) (Sum.inl false)=Sum.inl c:=by
  obtain ⟨pre,post,rfl,rfl⟩ :=split_at gs p g hp
  rw [zz16 n pre g post acc a _ hlt] at hc
  obtain ⟨c,hc'⟩ :=elimStep_const n (elim n pre acc) g hg a ha hc
  refine ⟨c, ?_⟩
  rw [zz17 n pre g post acc _ _ (le_refl _)]
  rw [elim_fst_len] at hc'
  exact hc'

theorem elim_count (n:ℕ) (acc:List Stat × List Gate): ∀ gs:List Gate,
    (∀ g ∈ gs,NOk g) → ∀ S:Finset ℕ,
    (∀ p ∈ S, ∃ g,gs[p]? =some g ∧ ∃ a ∈ g.inputs,a < acc.1.length + p ∧
        ∃ c,(elim n gs acc).1.getD a (Sum.inl false)=Sum.inl c) →
      (elim n gs acc).2.length + S.card ≤ acc.2.length + gs.length:=by
  intro gs
  induction gs using List.reverseRecOn with
  | nil=>
    intro _ S hS
    have hE:S= ∅ :=by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨g,hg,_⟩ :=hS p hp
      simp at hg
    subst hE
    simp [elim]
  | append_singleton gs g ih=>
    intro hok S hS
    have hstep:elim n (gs ++ [g]) acc=zz4 n (elim n gs acc) g:=by
      rw [elim_append]; rfl
    have hpre: ∀ (a:ℕ) (d:Stat),a < acc.1.length + gs.length →
        (elim n (gs ++ [g]) acc).1.getD a d=(elim n gs acc).1.getD a d:=
      fun a d h=> zz16 n gs g [] acc a d h
    have hok': ∀ g' ∈ gs,NOk g':=fun g' h=> hok g' (List.mem_append_left _ h)
    have ih':=ih hok' (S.erase gs.length) (by
      intro p hp
      obtain ⟨hne,hpS⟩ :=Finset.mem_erase.1 hp
      obtain ⟨g',hg',a,ha,hlt,c,hc⟩ :=hS p hpS
      have hpl:p < gs.length:=by
        obtain ⟨h1,_⟩ :=List.getElem?_eq_some_iff.1 hg'
        rw [List.length_append,List.length_singleton] at h1
        omega
      rw [List.getElem?_append_left hpl] at hg'
      rw [hpre a _ (by omega)] at hc
      exact ⟨g',hg',a,ha,hlt,c,hc⟩)
    rw [hstep,List.length_append,List.length_singleton]
    by_cases hin:gs.length ∈ S
    · obtain ⟨g',hg',a,ha,hlt,c,hc⟩ :=hS _ hin
      have hgg:g'=g:=by
        rw [List.getElem?_concat_length] at hg'
        exact (Option.some.inj hg').symm
      subst hgg
      rw [hpre a _ hlt] at hc
      have h2:=elimStep_none n (elim n gs acc) g' (hok g' (by simp)) a ha c hc
      have hcard:=Finset.card_erase_of_mem hin
      have hpos:1 ≤ S.card:=Finset.card_pos.2 ⟨_,hin⟩
      omega
    · have h2:(zz4 n (elim n gs acc) g).2.length ≤ (elim n gs acc).2.length + 1:=by
        simp only [zz4,List.length_append]
        have:=toList_length_le (simplify g.op (n + (elim n gs acc).2.length)
          (g.inputs.map fun i=> (elim n gs acc).1.getD i (Sum.inl false))).1
        omega
      rw [Finset.erase_eq_of_notMem hin] at ih'
      omega

def RC (n:ℕ) (gs:List Gate) (i:Fin (n + 1)) (b:Bool) (p:ℕ):Prop:=
  ∃ g,gs[p]? =some g ∧ ∃ a ∈ g.inputs, ∃ c,stF n gs i b a=Sum.inl c

end PendantHelpers

-- Shared results from PEqualNP.MetaComplexity.Helpers.Parity4.

namespace PendantHelpers

open PEqualNP.CircuitLowerBounds

def vl {k:ℕ} (gs:List Gate) (u:Fin k → Bool) (j:ℕ):Bool:=
  (zz0 gs (List.ofFn u)).getD j false

theorem zz8 {k:ℕ} (gs:List Gate) (u:Fin k → Bool) (j:ℕ) (h:j < k):
    vl gs u j=u ⟨j,h⟩ :=by
  unfold vl
  rw [zzd gs _ j (by simpa using h)]
  exact getD_ofFn k u false ⟨j,h⟩

theorem zza {k:ℕ} (gs:List Gate) (hcl:zz3 k gs) (u:Fin k → Bool) (p:ℕ)
    (g:Gate) (hp:gs[p]? =some g):
    vl gs u (k + p)=g.op.eval (g.inputs.map (vl gs u)):=by
  have hlt:=(hcl p g hp).lt
  obtain ⟨pre,post,rfl,rfl⟩ :=split_at gs p g hp
  have hwl:(zz0 pre (List.ofFn u)).length=k + pre.length:=by
    rw [zz5]; simp
  have e:zz0 (pre ++ g ::post) (List.ofFn u)
      =zz0 post (zz0 pre (List.ofFn u) ++
        [g.op.eval (g.inputs.map fun i=> (zz0 pre (List.ofFn u)).getD i false)]):=by
    rw [zz7]; rfl
  have full: ∀ j,j < k + pre.length →
      (zz0 (pre ++ g ::post) (List.ofFn u)).getD j false
        =(zz0 pre (List.ofFn u)).getD j false:=by
    intro j hj
    rw [e,zzd _ _ j (by simp [hwl]; omega),zz9 _ _ _ _ (by omega)]
  have top:(zz0 (pre ++ g ::post) (List.ofFn u)).getD (k + pre.length) false
      =g.op.eval (g.inputs.map fun i=> (zz0 pre (List.ofFn u)).getD i false):=by
    rw [e,zzd _ _ _ (by simp [hwl]),zz13 _ _ _ _ hwl]
  show (zz0 (pre ++ g ::post) (List.ofFn u)).getD (k + pre.length) false
    =g.op.eval (g.inputs.map fun j=> (zz0 (pre ++ g ::post) (List.ofFn u)).getD j false)
  rw [top]
  congr 1
  apply List.map_congr_left
  intro a ha
  exact (full a (hlt a ha)).symm

theorem vl_congr {k:ℕ} (gs:List Gate) (hcl:zz3 k gs) (u u':Fin k → Bool) (p:ℕ)
    (g:Gate) (hp:gs[p]? =some g) (h: ∀ a ∈ g.inputs,vl gs u a=vl gs u' a):
    vl gs u (k + p)=vl gs u' (k + p):=by
  rw [zza gs hcl u p g hp,zza gs hcl u' p g hp]
  congr 1
  exact List.map_congr_left h

theorem vl_abs {k:ℕ} (gs:List Gate) (hcl:zz3 k gs) (u:Fin k → Bool) (p:ℕ) (g:Gate)
    (hp:gs[p]? =some g) (hop:g.op=GateOp.and ∨ g.op=GateOp.or) (w:ℕ)
    (hw:w ∈ g.inputs) (hv:vl gs u w=zzf g):vl gs u (k + p)=zzf g:=by
  rw [zza gs hcl u p g hp]
  rcases hop with h | h
  · have hf:zzf g=false:=by simp [zzf,h]
    rw [hf] at hv ⊢
    rw [h]
    show (g.inputs.map (vl gs u)).all id=false
    rw [List.all_eq_false]
    exact ⟨vl gs u w,List.mem_map.2 ⟨w,hw,rfl⟩,by simp [hv]⟩
  · have hf:zzf g=true:=by simp [zzf,h]
    rw [hf] at hv ⊢
    rw [h]
    show (g.inputs.map (vl gs u)).any id=true
    rw [List.any_eq_true]
    exact ⟨vl gs u w,List.mem_map.2 ⟨w,hw,rfl⟩,by simp [hv]⟩

theorem agree_B {k:ℕ} (gs:List Gate) (hcl:zz3 k gs) (u u':Fin k → Bool)
    (B:ℕ → Prop) (L:ℕ) (hin: ∀ j,j < k → ¬ B j → vl gs u j=vl gs u' j)
    (hstep: ∀ p g,gs[p]? =some g → k + p < L → ¬ B (k + p) → (∃ a ∈ g.inputs,B a) →
      (∀ j,j < k + p → ¬ B j → vl gs u j=vl gs u' j) → vl gs u (k + p)=vl gs u' (k + p)):
    ∀ j,j < L → ¬ B j → vl gs u j=vl gs u' j:=by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih=>
    intro hjL hB
    by_cases hjk:j < k
    · exact hin j hjk hB
    · obtain ⟨p,rfl⟩ : ∃ p,j=k + p:= ⟨j - k,by omega⟩
      cases hp:gs[p]? with
      | none=>
        have hlen:gs.length ≤ p:=List.getElem?_eq_none_iff.1 hp
        have h1: ∀ v:Fin k → Bool,vl gs v (k + p)=false:=by
          intro v
          unfold vl
          exact List.getD_eq_default _ _ (by rw [zz5]; simp; omega)
        rw [h1,h1]
      | some g=>
        by_cases hr: ∃ a ∈ g.inputs,B a
        · exact hstep p g hp hjL hB hr (fun j' hj' hB'=> ih j' hj' (by omega) hB')
        · exact vl_congr gs hcl u u' p g hp (fun a ha=>
            ih a ((hcl p g hp).lt a ha) (by have:=(hcl p g hp).lt a ha; omega)
              (fun hBa=> hr ⟨a,ha,hBa⟩))

theorem gate_eq {gs:List Gate} {p q:ℕ} {g g':Gate} (h:gs[p]? =some g)
    (h':gs[q]? =some g') (e:p=q):g=g':=by
  subst e
  rw [h] at h'
  exact Option.some.inj h'

theorem two_inputs {m:ℕ} {g:Gate} (hg:CleanGate m g) (a b w:ℕ) (ha:a ∈ g.inputs)
    (hb:b ∈ g.inputs) (hab:a ≠ b) (hw:w ∈ g.inputs):w=a ∨ w=b:=by
  rcases hg with ⟨_,j,_,hin⟩ | ⟨_,j,k,_,_,hin⟩ <;> rw [hin] at ha hb hw <;>
    simp at ha hb hw <;> omega

theorem drop_core (k:ℕ) (pre:List Gate) (g:Gate) (post:List Gate)
    (hcl:zz3 k (pre ++ g ::post)) (o:ℕ) (S:Stat)
    (hS: ∀ y:Fin k → Bool,S.Valid (k + (elim k pre (zz6 k,[])).2.length) ∧
      S.val (zz0 (elim k pre (zz6 k,[])).2 (List.ofFn y))
        =vl (pre ++ g ::post) y (k + pre.length))
    (hnc: ∃ y y':Fin k → Bool,vl (pre ++ g ::post) y o ≠ vl (pre ++ g ::post) y' o):
    ∃ gs' o',zz3 k gs' ∧ gs'.length + 1 ≤ (pre ++ g ::post).length ∧
      ∀ y:Fin k → Bool,vl gs' y o'=vl (pre ++ g ::post) y o:=by
  have hok: ∀ g' ∈ pre ++ g ::post,Ok g':=fun g' hg'=> (clean_nok _ _ hcl g' hg').1
  have hokpre: ∀ g' ∈ pre,Ok g':=fun g' h=> hok g' (List.mem_append_left _ h)
  have hokpost: ∀ g' ∈ post,Ok g':=
    fun g' h=> hok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have inv1: ∀ y:Fin k → Bool,Inv k (List.ofFn y) (zz0 pre (List.ofFn y))
      (elim k pre (zz6 k,[])):=
    fun y=> inv_elim k _ (by simp) pre _ _ hokpre (inv_id k y)
  have hwl: ∀ y:Fin k → Bool,(zz0 pre (List.ofFn y)).length=k + pre.length:=by
    intro y; rw [zz5]; simp
  have hfull: ∀ y:Fin k → Bool,zz0 (pre ++ g ::post) (List.ofFn y)
      =zz0 post (zz0 pre (List.ofFn y) ++
        [g.op.eval (g.inputs.map fun a=> (zz0 pre (List.ofFn y)).getD a false)]):=by
    intro y; rw [zz7]; rfl
  have hgv: ∀ y:Fin k → Bool,vl (pre ++ g ::post) y (k + pre.length)
      =g.op.eval (g.inputs.map fun a=> (zz0 pre (List.ofFn y)).getD a false):=by
    intro y
    show (zz0 (pre ++ g ::post) (List.ofFn y)).getD (k + pre.length) false=_
    rw [hfull,zzd _ _ _ (by simp [hwl y]),zz13 _ _ _ _ (hwl y)]
  have inv2: ∀ y:Fin k → Bool,Inv k (List.ofFn y)
      (zz0 pre (List.ofFn y) ++
        [g.op.eval (g.inputs.map fun a=> (zz0 pre (List.ofFn y)).getD a false)])
      ((elim k pre (zz6 k,[])).1 ++ [S],(elim k pre (zz6 k,[])).2):=by
    intro y
    obtain ⟨hl,hi⟩ :=inv1 y
    refine ⟨by simp [hl], ?_⟩
    intro a
    show (((elim k pre (zz6 k,[])).1 ++ [S]).getD a (Sum.inl false)).Valid
        (k + (elim k pre (zz6 k,[])).2.length) ∧
      (((elim k pre (zz6 k,[])).1 ++ [S]).getD a (Sum.inl false)).val
        (zz0 (elim k pre (zz6 k,[])).2 (List.ofFn y))=_
    by_cases hal:a=(elim k pre (zz6 k,[])).1.length
    · rw [hal,zzb,hl,zzb]
      exact ⟨(hS y).1,by rw [(hS y).2,hgv]⟩
    · rw [zz9 _ _ _ _ hal,zz9 _ _ _ _ (by omega)]
      exact hi a
  have inv3: ∀ y:Fin k → Bool,Inv k (List.ofFn y)
      (zz0 (pre ++ g ::post) (List.ofFn y))
      (elim k post ((elim k pre (zz6 k,[])).1 ++ [S],(elim k pre (zz6 k,[])).2)):=by
    intro y
    rw [hfull]
    exact inv_elim k _ (by simp) post _ _ hokpost (inv2 y)
  have hc1:zz3 k (elim k pre (zz6 k,[])).2:=
    clean_elim k (List.ofFn fun _:Fin k=> false) (by simp) pre _ _ hokpre (inv_id k _)
      (by intro p g' hp; simp at hp)
  have hc3:zz3 k
      (elim k post ((elim k pre (zz6 k,[])).1 ++ [S],(elim k pre (zz6 k,[])).2)).2:=
    clean_elim k (List.ofFn fun _:Fin k=> false) (by simp) post _ _ hokpost (inv2 _) hc1
  have hlen:(elim k post ((elim k pre (zz6 k,[])).1 ++ [S],
      (elim k pre (zz6 k,[])).2)).2.length + 1 ≤ (pre ++ g ::post).length:=by
    have h1:(elim k post ((elim k pre (zz6 k,[])).1 ++ [S],
        (elim k pre (zz6 k,[])).2)).2.length
        ≤ (elim k pre (zz6 k,[])).2.length + post.length:=elim_len k post _
    have h2:(elim k pre (zz6 k,[])).2.length ≤ 0 + pre.length:=
      elim_len k pre (zz6 k,[])
    simp only [List.length_append,List.length_cons]
    omega
  have hval: ∀ y:Fin k → Bool,
      ((elim k post ((elim k pre (zz6 k,[])).1 ++ [S],
        (elim k pre (zz6 k,[])).2)).1.getD o (Sum.inl false)).val
        (zz0 (elim k post ((elim k pre (zz6 k,[])).1 ++ [S],
          (elim k pre (zz6 k,[])).2)).2 (List.ofFn y))
      =vl (pre ++ g ::post) y o:=fun y=> ((inv3 y).2 o).2
  cases hst:(elim k post ((elim k pre (zz6 k,[])).1 ++ [S],
      (elim k pre (zz6 k,[])).2)).1.getD o (Sum.inl false) with
  | inl c=>
    exfalso
    obtain ⟨y,y',hne⟩ :=hnc
    apply hne
    rw [← hval y, ← hval y',hst]
    rfl
  | inr j=>
    refine ⟨_,j,hc3,hlen, ?_⟩
    intro y
    have h:=hval y
    rw [hst] at h
    exact h

theorem drop_alias (k:ℕ) (gs:List Gate) (hcl:zz3 k gs) (o p j:ℕ) (hp:p < gs.length)
    (hj:j < k + p) (heq: ∀ y:Fin k → Bool,vl gs y (k + p)=vl gs y j)
    (hnc: ∃ y y':Fin k → Bool,vl gs y o ≠ vl gs y' o):
    ∃ gs' o',zz3 k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y:Fin k → Bool,vl gs' y o'=vl gs y o:=by
  obtain ⟨g,hg⟩ : ∃ g,gs[p]? =some g:= ⟨gs[p],List.getElem?_eq_getElem hp⟩
  obtain ⟨pre,post,rfl,rfl⟩ :=split_at gs p g hg
  apply drop_core k pre g post hcl o ((elim k pre (zz6 k,[])).1.getD j (Sum.inl false))
    ?_ hnc
  intro y
  have hokpre: ∀ g' ∈ pre,Ok g':=
    fun g' h=> (clean_nok _ _ hcl g' (List.mem_append_left _ h)).1
  have inv1:=inv_elim k (List.ofFn y) (by simp) pre _ _ hokpre (inv_id k y)
  refine ⟨(inv1.2 j).1, ?_⟩
  rw [(inv1.2 j).2,heq y]
  show (zz0 pre (List.ofFn y)).getD j false
    =(zz0 (pre ++ g ::post) (List.ofFn y)).getD j false
  rw [zz7,zzd (g ::post) (zz0 pre (List.ofFn y)) j
    (by rw [zz5]; simp; omega)]

theorem drop_const (k:ℕ) (gs:List Gate) (hcl:zz3 k gs) (o p:ℕ) (c:Bool)
    (hp:p < gs.length) (heq: ∀ y:Fin k → Bool,vl gs y (k + p)=c)
    (hnc: ∃ y y':Fin k → Bool,vl gs y o ≠ vl gs y' o):
    ∃ gs' o',zz3 k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y:Fin k → Bool,vl gs' y o'=vl gs y o:=by
  obtain ⟨g,hg⟩ : ∃ g,gs[p]? =some g:= ⟨gs[p],List.getElem?_eq_getElem hp⟩
  obtain ⟨pre,post,rfl,rfl⟩ :=split_at gs p g hg
  exact drop_core k pre g post hcl o (Sum.inl c) (fun y=> ⟨trivial,(heq y).symm⟩) hnc

abbrev ins {n:ℕ} (i:Fin (n + 1)) (b:Bool) (y:Fin n → Bool):Fin (n + 1) → Bool:=
  Fin.insertNth i b y

def passG (n:ℕ) (gs:List Gate) (i:Fin (n + 1)) (b:Bool):List Gate:=
  (elim n gs (zz10 n i b,[])).2

def IsC (n:ℕ) (gs:List Gate) (i:Fin (n + 1)) (b:Bool) (a:ℕ):Prop:=
  ∃ c,stF n gs i b a=Sum.inl c

theorem inv_stF (n:ℕ) (gs:List Gate) (hcl:zz3 (n + 1) gs) (i:Fin (n + 1)) (b:Bool)
    (y:Fin n → Bool):
    Inv n (List.ofFn y) (zz0 gs (List.ofFn (ins i b y))) (elim n gs (zz10 n i b,[])):=
  inv_elim n _ (by simp) gs _ _ (fun g hg=> (clean_nok _ gs hcl g hg).1) (inv_at n i b y)

theorem st_val_const (n:ℕ) (gs:List Gate) (hcl:zz3 (n + 1) gs) (i:Fin (n + 1))
    (b:Bool) (j:ℕ) (c:Bool) (h:stF n gs i b j=Sum.inl c) (y:Fin n → Bool):
    vl gs (ins i b y) j=c:=by
  have h1:=((inv_stF n gs hcl i b y).2 j).2
  rw [show (elim n gs (zz10 n i b,[])).1.getD j (Sum.inl false)=Sum.inl c from h] at h1
  exact h1.symm

theorem st_val_wire (n:ℕ) (gs:List Gate) (hcl:zz3 (n + 1) gs) (i:Fin (n + 1))
    (b:Bool) (j q:ℕ) (h:stF n gs i b j=Sum.inr q) (y:Fin n → Bool):
    vl gs (ins i b y) j=vl (passG n gs i b) y q:=by
  have h1:=((inv_stF n gs hcl i b y).2 j).2
  rw [show (elim n gs (zz10 n i b,[])).1.getD j (Sum.inl false)=Sum.inr q from h] at h1
  exact h1.symm

theorem st_gate (n:ℕ) (gs:List Gate) (hcl:zz3 (n + 1) gs) (i:Fin (n + 1)) (b:Bool)
    (p:ℕ) (g:Gate) (hp:gs[p]? =some g):
    ∃ t,stF n gs i b (n + 1 + p)
      =(simplify g.op (n + t) (g.inputs.map (stF n gs i b))).2:=by
  have hlt:=(hcl p g hp).lt
  obtain ⟨pre,post,rfl,rfl⟩ :=split_at gs p g hp
  have hL:(zz10 n i b,([]:List Gate)).1.length=n + 1:=zz15 n i b
  refine ⟨(elim n pre (zz10 n i b,[])).2.length, ?_⟩
  have e1:stF n (pre ++ g ::post) i b (n + 1 + pre.length)
      =(zz4 n (elim n pre (zz10 n i b,[])) g).1.getD (n + 1 + pre.length)
        (Sum.inl false):=
    zz17 n pre g post _ _ _ (by rw [hL])
  have e2:(zz4 n (elim n pre (zz10 n i b,[])) g).1.getD (n + 1 + pre.length)
        (Sum.inl false)
      =(simplify g.op (n + (elim n pre (zz10 n i b,[])).2.length)
          (g.inputs.map fun a=> (elim n pre (zz10 n i b,[])).1.getD a (Sum.inl false))).2:=
    zz13 _ _ _ _ (by rw [elim_fst_len,hL])
  have e3:(g.inputs.map fun a=> (elim n pre (zz10 n i b,[])).1.getD a (Sum.inl false))
      =g.inputs.map (stF n (pre ++ g ::post) i b):=
    List.map_congr_left (fun a ha=>
      (zz16 n pre g post _ a _ (by rw [hL]; exact hlt a ha)).symm)
  rw [e1,e2,e3]

theorem simp_allconst (op:GateOp) (t:ℕ) (ins:List Stat)
    (hop:op=GateOp.and ∨ op=GateOp.or ∨ op=GateOp.not) (hlen:ins.length ≤ 2)
    (h: ∀ s ∈ ins, ∃ c,s=Sum.inl c): ∃ c,(simplify op t ins).2=Sum.inl c:=by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩
    · exact ⟨_,rfl⟩
    · obtain ⟨c,rfl⟩ :=h a (by simp)
      exact ⟨_,rfl⟩
    · obtain ⟨c,rfl⟩ :=h a (by simp)
      obtain ⟨c',rfl⟩ :=h d (by simp)
      exact ⟨_,rfl⟩
    · simp at hlen
  · rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩
    · exact ⟨_,rfl⟩
    · obtain ⟨c,rfl⟩ :=h a (by simp)
      exact ⟨_,rfl⟩
    · obtain ⟨c,rfl⟩ :=h a (by simp)
      obtain ⟨c',rfl⟩ :=h d (by simp)
      exact ⟨_,rfl⟩
    · simp at hlen
  · rcases ins with _ | ⟨a,l⟩
    · exact ⟨_,rfl⟩
    · obtain ⟨c,rfl⟩ :=h a (by simp)
      exact ⟨_,rfl⟩

theorem st_allconst (n:ℕ) (gs:List Gate) (hcl:zz3 (n + 1) gs) (i:Fin (n + 1))
    (b:Bool) (p:ℕ) (g:Gate) (hp:gs[p]? =some g)
    (h: ∀ a ∈ g.inputs,IsC n gs i b a):IsC n gs i b (n + 1 + p):=by
  obtain ⟨t,ht⟩ :=st_gate n gs hcl i b p g hp
  have hn:=(hcl p g hp).nok
  obtain ⟨c,hc⟩ :=simp_allconst g.op (n + t) (g.inputs.map (stF n gs i b)) hn.1.1
    (by simpa using hn.1.2) (by
      intro s hs
      obtain ⟨a,ha,rfl⟩ :=List.mem_map.1 hs
      exact h a ha)
  exact ⟨c,by rw [ht]; exact hc⟩

theorem const_read (n:ℕ) (gs:List Gate) (hcl:zz3 (n + 1) gs) (i:Fin (n + 1))
    (b:Bool) (p:ℕ) (g:Gate) (hp:gs[p]? =some g) (a:ℕ) (ha:a ∈ g.inputs)
    (hc:stF n gs i b a=Sum.inl (zzf g)):IsC n gs i b (n + 1 + p):=by
  have hL:(zz10 n i b,([]:List Gate)).1.length=n + 1:=zz15 n i b
  have h:=const_of_read n gs (zz10 n i b,[]) p g hp ((hcl p g hp).nok) a ha
    (by rw [hL]; exact (hcl p g hp).lt a ha) hc
  rw [hL] at h
  exact h

section

variable {n:ℕ} {gs:List Gate} {o:ℕ}

end

end PendantHelpers

-- Shared results from PEqualNP.MetaComplexity.Helpers.PermInputs.

namespace PendantHelpers.PermInputs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wmap (n m:ℕ) (π:Fin n → Fin m) (w:ℕ):ℕ:=
  if h:w < n then (π ⟨w,h⟩ :ℕ) else w - n + m

def relGate (n m:ℕ) (π:Fin n → Fin m) (g:Gate):Gate:=
  ⟨g.op,g.inputs.map (wmap n m π)⟩

def relabel (n m:ℕ) (π:Fin n → Fin m) (C:Circuit):Circuit:=
  ⟨C.gates.map (relGate n m π),wmap n m π C.output⟩

def step (w:List Bool) (g:Gate):List Bool:=
  w ++ [g.op.eval (g.inputs.map fun i=> w.getD i false)]

def Rel (n m:ℕ) (π:Fin n → Fin m) (W W':List Bool):Prop:=
  n ≤ W.length ∧ W'.length + n=W.length + m ∧
    ∀ w:ℕ,W'.getD (wmap n m π w) false=W.getD w false

theorem rel_step (n m:ℕ) (π:Fin n → Fin m) (W W':List Bool) (g:Gate)
    (h:Rel n m π W W'):Rel n m π (step W g) (step W' (relGate n m π g)):=by
  obtain ⟨h1,h2,h3⟩ :=h
  have hv:(relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i=> W'.getD i false)
      =g.op.eval (g.inputs.map fun i=> W.getD i false):=by
    simp only [relGate,List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega,by simp [step]; omega, ?_⟩
  intro w
  simp only [step,hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt:wmap n m π w < W'.length:=by
      unfold wmap
      split
      · have:=(π ⟨w,by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt,List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he:wmap n m π w=W'.length:=by
      unfold wmap
      split
      · omega
      · omega
    rw [he,hw,zzb,zzb]
  · have hge:W'.length + 1 ≤ wmap n m π w:=by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega),List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m:ℕ) (π:Fin n → Fin m) (gs:List Gate):
    ∀ W W':List Bool,Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W'):=by
  induction gs with
  | nil=> intro W W' h; exact h
  | cons g gs ih=>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m:ℕ) (π:Fin n → Fin m) (x:Fin m → Bool):
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x):=by
  refine ⟨by simp,by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp),List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp),List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m:ℕ} (π:Fin n → Fin m) (h:(Fin n → Bool) → Bool) (s:ℕ)
    (hc:HasCircuitSize n h s):HasCircuitSize m (fun x=> h (x ∘ π)) s:=by
  obtain ⟨C,ok,hsz,hev⟩ :=hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0,hg0,rfl⟩ :=List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1,by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel,Circuit.size] using hsz
  · intro x
    show _=h (x ∘ π)
    rw [← hev (x ∘ π)]
    have:=(rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

end PendantHelpers.PermInputs

-- Shared results from PEqualNP.MetaComplexity.Helpers.Readers.

namespace PendantHelpers.Readers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PendantHelpers

open PendantHelpers.PermInputs

def Dep {m:ℕ} (f:(Fin m → Bool) → Bool) (p:Fin m):Prop:=
  ∃ x:Fin m → Bool,f (Function.update x p (!x p)) ≠ f x

abbrev set2 {m:ℕ} (x:Fin m → Bool) (p:Fin m) (a:Bool) (q:Fin m) (b:Bool):
    Fin m → Bool:=
  Function.update (Function.update x p a) q b

def PairFunnel {m:ℕ} (f:(Fin m → Bool) → Bool) (p q:Fin m):Prop:=
  ∃ a b:Bool, ∀ x:Fin m → Bool,
    f (set2 x p (!a) q b)=f (set2 x p a q (!b)) ∧
    f (set2 x p a q (!b))=f (set2 x p (!a) q (!b))

def Drop {m:ℕ} (f:(Fin m → Bool) → Bool) (y:Fin m) (b:Bool) (k s:ℕ):Prop:=
  ∃ s':ℕ,s' + k ≤ s ∧ HasCircuitSize m (fun x=> f (Function.update x y b)) s'

def Pays {m:ℕ} (f:(Fin m → Bool) → Bool) (y:Fin m) (s:ℕ):Prop:=
  (Drop f y false 3 s ∧ Drop f y true 3 s) ∨ (Drop f y false 4 s ∧ Drop f y true 2 s) ∨
    (Drop f y false 2 s ∧ Drop f y true 4 s)

def Least (m:ℕ) (f:(Fin m → Bool) → Bool) (gs:List Gate) (o:ℕ):Prop:=
  (zz3 m gs) ∧
  (∀ x:Fin m → Bool,vl gs x o=f x) ∧
  (∀ (gs':List Gate) (o':ℕ),zz3 m gs' → (∀ x:Fin m → Bool,vl gs' x o'=f x) →
    gs.length ≤ gs'.length)

private theorem Least.hcl {m:ℕ} {f:(Fin m → Bool) → Bool} {gs:List Gate} {o:ℕ} (h:Least m f gs o):
    zz3 m gs:=h.1

private theorem Least.hev {m:ℕ} {f:(Fin m → Bool) → Bool} {gs:List Gate} {o:ℕ} (h:Least m f gs o):
    ∀ x:Fin m → Bool,vl gs x o=f x:=h.2.1

private theorem Least.hmin {m:ℕ} {f:(Fin m → Bool) → Bool} {gs:List Gate} {o:ℕ} (h:Least m f gs o):
    ∀ (gs':List Gate) (o':ℕ),zz3 m gs' → (∀ x:Fin m → Bool,vl gs' x o'=f x) →
    gs.length ≤ gs'.length:=h.2.2

def Reads (gs:List Gate) (p w:ℕ):Prop:= ∃ g,gs[p]? =some g ∧ w ∈ g.inputs

theorem Drop.mono {m:ℕ} {f:(Fin m → Bool) → Bool} {y:Fin m} {b:Bool} {k s k' s':ℕ}
    (h:Drop f y b k s) (hk:k' ≤ k) (hs:s ≤ s'):Drop f y b k' s':=by
  obtain ⟨t,ht,hc⟩ :=h
  exact ⟨t,by omega,hc⟩

theorem has_of_clean (k:ℕ) (gs:List Gate) (o:ℕ) (hcl:zz3 k gs):
    HasCircuitSize k (fun y=> vl gs y o) gs.length:=by
  refine ⟨⟨gs,o⟩, ?_,le_refl _,fun y=> rfl⟩
  intro g hg
  exact (clean_nok k gs hcl g hg).1

theorem reads_lt {k:ℕ} {gs:List Gate} (hcl:zz3 k gs) {q w:ℕ} (h:Reads gs q w):
    w < k + q:=by
  obtain ⟨g,hg,hw⟩ :=h
  exact (hcl q g hg).lt w hw

theorem reads_len {gs:List Gate} {q w:ℕ} (h:Reads gs q w):q < gs.length:=by
  obtain ⟨g,hg,_⟩ :=h
  exact (List.getElem?_eq_some_iff.1 hg).1

theorem zz11 {k:ℕ} (gs:List Gate) (u:Fin k → Bool) (w:ℕ) (h:k + gs.length ≤ w):
    vl gs u w=false:=by
  unfold vl
  exact List.getD_eq_default _ _ (by rw [zz5]; simp; omega)

theorem vl_not {k:ℕ} (gs:List Gate) (hcl:zz3 k gs) (u:Fin k → Bool) (q:ℕ) (g:Gate)
    (hq:gs[q]? =some g) (j:ℕ) (hop:g.op=GateOp.not) (hin:g.inputs=[j]):
    vl gs u (k + q)= !vl gs u j:=by
  rw [zza gs hcl u q g hq,hop,hin]
  rfl

theorem exists_least (m:ℕ) (f:(Fin m → Bool) → Bool) (s:ℕ)
    (hnc: ∃ x y:Fin m → Bool,f x ≠ f y) (h:HasCircuitSize m f s):
    ∃ (gs:List Gate) (o:ℕ),Least m f gs o ∧ gs.length ≤ s:=by
  classical
  have hc:=clean_of m f s hnc h
  have hex: ∃ t,HasClean m f t:= ⟨s,hc⟩
  obtain ⟨gs,o,hcl,hsz,hev⟩ :=Nat.find_spec hex
  have hfs:Nat.find hex ≤ s:=Nat.find_min' hex hc
  refine ⟨gs,o, ⟨hcl,hev, ?_⟩,by omega⟩
  intro gs' o' hc' he'
  have:=Nat.find_min' hex ⟨gs',o',hc',le_refl _,he'⟩
  omega

theorem drop_dead (k:ℕ) (gs:List Gate) (hcl:zz3 k gs) (o p:ℕ) (hp:p < gs.length)
    (ho:o ≠ k + p) (hno: ∀ q, ¬ Reads gs q (k + p))
    (hnc: ∃ y y':Fin k → Bool,vl gs y o ≠ vl gs y' o):
    ∃ gs' o',zz3 k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y:Fin k → Bool,vl gs' y o'=vl gs y o:=by
  obtain ⟨g,hg⟩ : ∃ g,gs[p]? =some g:= ⟨gs[p],List.getElem?_eq_getElem hp⟩
  have hpos:0 < k + p:=by
    rcases hcl p g hg with ⟨_,j,hj,_⟩ | ⟨_,j,_,hj,_,_⟩ <;> omega
  let g0:Gate:= ⟨GateOp.and,[0,0]⟩
  let gs':=gs.set p g0
  have hlen:gs'.length=gs.length:=by simp [gs']
  have hget_p:gs'[p]? =some g0:=by simp [gs',hp]
  have hget_ne: ∀ r,r ≠ p → gs'[r]? =gs[r]? :=by
    intro r hr
    simp [gs',Ne.symm hr]
  have hcl':zz3 k gs':=by
    intro r g' hr'
    by_cases hrp:r=p
    · subst hrp
      rw [hget_p] at hr'
      cases hr'
      exact Or.inr ⟨Or.inl rfl,0,0,hpos,hpos,rfl⟩
    · rw [hget_ne r hrp] at hr'
      exact hcl r g' hr'
  have hagree: ∀ y:Fin k → Bool, ∀ w,w ≠ k + p → vl gs' y w=vl gs y w:=by
    intro y w
    induction w using Nat.strong_induction_on with
    | _ w ih=>
      intro hw
      by_cases hwk:w < k
      · rw [zz8 gs' y w hwk,zz8 gs y w hwk]
      · obtain ⟨r,rfl⟩ : ∃ r,w=k + r:= ⟨w - k,by omega⟩
        have hrp:r ≠ p:=fun e=> hw (by rw [e])
        cases hr:gs[r]? with
        | none=>
          have hl:gs.length ≤ r:=List.getElem?_eq_none_iff.1 hr
          rw [zz11 gs' y _ (by omega),zz11 gs y _ (by omega)]
        | some g'=>
          have hr':gs'[r]? =some g':=by rw [hget_ne r hrp]; exact hr
          rw [zza gs' hcl' y r g' hr',zza gs hcl y r g' hr]
          congr 1
          apply List.map_congr_left
          intro a ha
          have hlt:=(hcl r g' hr).lt a ha
          exact ih a hlt (fun e=> hno r ⟨g',hr,e ▸ ha⟩)
  have halias: ∀ y:Fin k → Bool,vl gs' y (k + p)=vl gs' y 0:=by
    intro y
    rw [zza gs' hcl' y p g0 hget_p]
    simp [g0,GateOp.eval]
  have hnc': ∃ y y':Fin k → Bool,vl gs' y o ≠ vl gs' y' o:=by
    obtain ⟨y,y',h⟩ :=hnc
    exact ⟨y,y',by rw [hagree y o ho,hagree y' o ho]; exact h⟩
  obtain ⟨gs'',o'',hc'',hl'',he''⟩ :=
    drop_alias k gs' hcl' o p 0 (by omega) hpos halias hnc'
  exact ⟨gs'',o'',hc'',by omega,fun y=> by rw [he'' y,hagree y o ho]⟩

section

variable {m:ℕ} {f:(Fin m → Bool) → Bool} {gs:List Gate} {o:ℕ}

theorem Least.ncv (L:Least m f gs o) (hnc: ∃ x y:Fin m → Bool,f x ≠ f y):
    ∃ y y':Fin m → Bool,vl gs y o ≠ vl gs y' o:=by
  obtain ⟨x,y,h⟩ :=hnc
  exact ⟨x,y,by rw [L.hev,L.hev]; exact h⟩

theorem Least.no_const (L:Least m f gs o) (hnc: ∃ x y:Fin m → Bool,f x ≠ f y) (p:ℕ)
    (hp:p < gs.length) (c:Bool): ¬ ∀ u:Fin m → Bool,vl gs u (m + p)=c:=by
  intro hall
  obtain ⟨gs',o',hc',hl',he'⟩ :=drop_const m gs L.hcl o p c hp hall (L.ncv hnc)
  have:=L.hmin gs' o' hc' (fun x=> by rw [he' x]; exact L.hev x)
  omega

theorem Least.no_alias (L:Least m f gs o) (hnc: ∃ x y:Fin m → Bool,f x ≠ f y) (p:ℕ)
    (hp:p < gs.length) (j:ℕ) (hj:j < m + p):
    ¬ ∀ u:Fin m → Bool,vl gs u (m + p)=vl gs u j:=by
  intro hall
  obtain ⟨gs',o',hc',hl',he'⟩ :=drop_alias m gs L.hcl o p j hp hj hall (L.ncv hnc)
  have:=L.hmin gs' o' hc' (fun x=> by rw [he' x]; exact L.hev x)
  omega

theorem Least.live (L:Least m f gs o) (hnc: ∃ x y:Fin m → Bool,f x ≠ f y) (p:ℕ)
    (hp:p < gs.length) (ho:o ≠ m + p): ∃ q,p < q ∧ Reads gs q (m + p):=by
  by_contra hno
  have hno': ∀ q, ¬ Reads gs q (m + p):=by
    intro q hq
    by_cases hpq:p < q
    · exact hno ⟨q,hpq,hq⟩
    · have:=reads_lt L.hcl hq
      omega
  obtain ⟨gs',o',hc',hl',he'⟩ :=drop_dead m gs L.hcl o p hp ho hno' (L.ncv hnc)
  have:=L.hmin gs' o' hc' (fun x=> by rw [he' x]; exact L.hev x)
  omega

end

theorem upd_ins {n:ℕ} (i:Fin (n + 1)) (b:Bool) (x:Fin (n + 1) → Bool):
    Function.update x i b=ins i b (Fin.removeNth i x):=
  (Fin.insertNth_removeNth i b x).symm

theorem restr_const {n:ℕ} {f:(Fin (n + 1) → Bool) → Bool} {gs:List Gate} {o:ℕ}
    (hcl:zz3 (n + 1) gs) (hev: ∀ x:Fin (n + 1) → Bool,vl gs x o=f x)
    (i:Fin (n + 1)) (b c:Bool) (h:stF n gs i b o=Sum.inl c) (x:Fin (n + 1) → Bool):
    f (Function.update x i b)=c:=by
  rw [upd_ins, ← hev]
  exact st_val_const n gs hcl i b o c h _

theorem save (n:ℕ) (f:(Fin (n + 1) → Bool) → Bool) (gs:List Gate) (o:ℕ)
    (hcl:zz3 (n + 1) gs) (hev: ∀ x:Fin (n + 1) → Bool,vl gs x o=f x)
    (i:Fin (n + 1)) (b:Bool)
    (hnc: ∃ x y:Fin (n + 1) → Bool,f (Function.update x i b) ≠ f (Function.update y i b))
    (S:Finset ℕ) (hS: ∀ p ∈ S,RC n gs i b p):Drop f i b S.card gs.length:=by
  have hL:(zz10 n i b,([]:List Gate)).1.length=n + 1:=zz15 n i b
  have hcount:=elim_count n (zz10 n i b,[]) gs (clean_nok _ gs hcl) S (by
    intro p hp
    obtain ⟨g,hg,a,ha,c,hc⟩ :=hS p hp
    refine ⟨g,hg,a,ha, ?_,c,hc⟩
    rw [hL]
    exact (hcl p g hg).lt a ha)
  simp only [List.length_nil,zero_add] at hcount
  cases hst:stF n gs i b o with
  | inl c=>
    exfalso
    obtain ⟨x,y,hxy⟩ :=hnc
    exact hxy ((restr_const hcl hev i b c hst x).trans (restr_const hcl hev i b c hst y).symm)
  | inr j=>
    have hc:zz3 n (passG n gs i b):=
      clean_elim n (List.ofFn fun _:Fin n=> false) (by simp) gs _ _
        (fun g hg=> (clean_nok _ gs hcl g hg).1) (inv_at n i b _) (by intro p g hp; simp at hp)
    have h2:=relabel_size (Fin.succAbove i) _ _ (has_of_clean n (passG n gs i b) j hc)
    have e:(fun x:Fin (n + 1) → Bool=> f (Function.update x i b))
        =fun x=> vl (passG n gs i b) (x ∘ Fin.succAbove i) j:=by
      funext x
      rw [upd_ins, ← hev,st_val_wire n gs hcl i b o j hst]
      rfl
    refine ⟨(passG n gs i b).length,hcount, ?_⟩
    rw [e]
    exact h2

section

variable {n:ℕ} {f:(Fin (n + 1) → Bool) → Bool} {gs:List Gate} {o:ℕ}

theorem Least.save (L:Least (n + 1) f gs o) (i:Fin (n + 1)) (b:Bool)
    (hnc: ∃ x y:Fin (n + 1) → Bool,f (Function.update x i b) ≠ f (Function.update y i b))
    (S:Finset ℕ) (hS: ∀ p ∈ S,RC n gs i b p):Drop f i b S.card gs.length:=
  PendantHelpers.Readers.save n f gs o L.hcl L.hev i b hnc S hS

theorem Least.save2 (L:Least (n + 1) f gs o) (i:Fin (n + 1)) (b:Bool)
    (hnc: ∃ x y:Fin (n + 1) → Bool,f (Function.update x i b) ≠ f (Function.update y i b))
    (p1 p2:ℕ) (h12:p1 ≠ p2) (h1:RC n gs i b p1) (h2:RC n gs i b p2):
    Drop f i b 2 gs.length:=by
  have:=L.save i b hnc {p1,p2} (by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption)
  rwa [Finset.card_pair h12] at this

theorem Least.save3 (L:Least (n + 1) f gs o) (i:Fin (n + 1)) (b:Bool)
    (hnc: ∃ x y:Fin (n + 1) → Bool,f (Function.update x i b) ≠ f (Function.update y i b))
    (p1 p2 p3:ℕ) (h12:p1 ≠ p2) (h13:p1 ≠ p3) (h23:p2 ≠ p3)
    (h1:RC n gs i b p1) (h2:RC n gs i b p2) (h3:RC n gs i b p3):
    Drop f i b 3 gs.length:=by
  have:=L.save i b hnc {p1,p2,p3} (by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption)
  rwa [Finset.card_eq_three.2 ⟨p1,p2,p3,h12,h13,h23,rfl⟩] at this

theorem Least.save4 (L:Least (n + 1) f gs o) (i:Fin (n + 1)) (b:Bool)
    (hnc: ∃ x y:Fin (n + 1) → Bool,f (Function.update x i b) ≠ f (Function.update y i b))
    (p1 p2 p3 p4:ℕ) (h12:p1 ≠ p2) (h13:p1 ≠ p3) (h14:p1 ≠ p4)
    (h23:p2 ≠ p3) (h24:p2 ≠ p4) (h34:p3 ≠ p4)
    (h1:RC n gs i b p1) (h2:RC n gs i b p2) (h3:RC n gs i b p3) (h4:RC n gs i b p4):
    Drop f i b 4 gs.length:=by
  have:=L.save i b hnc {p1,p2,p3,p4} (by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption)
  have hcard:({p1,p2,p3,p4}:Finset ℕ).card=4:=by
    rw [Finset.card_insert_of_notMem (by simp [h12,h13,h14]),
      Finset.card_eq_three.2 ⟨p2,p3,p4,h23,h24,h34,rfl⟩]
  rwa [hcard] at this

theorem zz12 {gs:List Gate} {q:ℕ} {i:Fin (n + 1)} (b:Bool) (h:Reads gs q i):
    RC n gs i b q:=by
  obtain ⟨g,hg,hin⟩ :=h
  exact ⟨g,hg,i,hin,b,stF_self n gs i b⟩

theorem rc_of_reads {gs:List Gate} {q w:ℕ} {i:Fin (n + 1)} {b:Bool} (h:Reads gs q w)
    (hc:IsC n gs i b w):RC n gs i b q:=by
  obtain ⟨g,hg,hin⟩ :=h
  obtain ⟨c,hc⟩ :=hc
  exact ⟨g,hg,w,hin,c,hc⟩

theorem Least.next (L:Least (n + 1) f gs o) (i:Fin (n + 1)) (b:Bool)
    (hnc: ∃ x y:Fin (n + 1) → Bool,f (Function.update x i b) ≠ f (Function.update y i b))
    (p:ℕ) (hp:p < gs.length) (hc:IsC n gs i b (n + 1 + p)):
    ∃ q,p < q ∧ Reads gs q (n + 1 + p) ∧ RC n gs i b q:=by
  have hfnc: ∃ x y:Fin (n + 1) → Bool,f x ≠ f y:=by
    obtain ⟨x,y,h⟩ :=hnc
    exact ⟨_,_,h⟩
  have ho:o ≠ n + 1 + p:=by
    intro e
    obtain ⟨c,hc'⟩ :=hc
    obtain ⟨x,y,hxy⟩ :=hnc
    rw [← e] at hc'
    exact hxy ((restr_const L.hcl L.hev i b c hc' x).trans (restr_const L.hcl L.hev i b c hc' y).symm)
  obtain ⟨q,hpq,hr⟩ :=L.live hfnc p hp ho
  exact ⟨q,hpq,hr,rc_of_reads hr hc⟩

end

end PendantHelpers.Readers

-- Shared results from PEqualNP.MetaComplexity.Helpers.ReadersPat.

namespace PendantHelpers.Readers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PendantHelpers

theorem gate_cases {k:ℕ} (gs:List Gate) (hcl:zz3 k gs) (q:ℕ) (g:Gate)
    (hq:gs[q]? =some g) (a:ℕ) (ha:a ∈ g.inputs):
    (g.op=GateOp.not ∧ g.inputs=[a] ∧ ∀ u:Fin k → Bool,vl gs u (k + q)= !vl gs u a) ∨
    ∃ w,(g.inputs=[a,w] ∨ g.inputs=[w,a]) ∧
      ((g.op=GateOp.and ∧ ∀ u:Fin k → Bool,vl gs u (k + q)=(vl gs u a && vl gs u w)) ∨
       (g.op=GateOp.or ∧ ∀ u:Fin k → Bool,vl gs u (k + q)=(vl gs u a || vl gs u w))):=by
  rcases hcl q g hq with ⟨hop,j,_,hin⟩ | ⟨hop,j,j',_,_,hin⟩
  · left
    have e:a=j:=by rw [hin] at ha; simpa using ha
    subst e
    exact ⟨hop,hin,fun u=> vl_not gs hcl u q g hq a hop hin⟩
  · right
    have e:a=j ∨ a=j':=by rw [hin] at ha; simpa using ha
    rcases e with e | e
    · subst e
      refine ⟨j',Or.inl hin, ?_⟩
      rcases hop with hop | hop
      · exact Or.inl ⟨hop,fun u=> by rw [zza gs hcl u q g hq,hop,hin]; simp [GateOp.eval]⟩
      · exact Or.inr ⟨hop,fun u=> by rw [zza gs hcl u q g hq,hop,hin]; simp [GateOp.eval]⟩
    · subst e
      refine ⟨j,Or.inr hin, ?_⟩
      rcases hop with hop | hop
      · refine Or.inl ⟨hop,fun u=> ?_⟩
        rw [zza gs hcl u q g hq,hop,hin]
        simp only [GateOp.eval,List.map_cons,List.map_nil,List.all_cons,List.all_nil,id,
          Bool.and_true]
        exact Bool.and_comm _ _
      · refine Or.inr ⟨hop,fun u=> ?_⟩
        rw [zza gs hcl u q g hq,hop,hin]
        simp only [GateOp.eval,List.map_cons,List.map_nil,List.any_cons,List.any_nil,id,
          Bool.or_false]
        exact Bool.or_comm _ _

section

variable {m:ℕ} {f:(Fin m → Bool) → Bool} {gs:List Gate} {o:ℕ}

theorem Least.no_tri (L:Least m f gs o) (hnc: ∃ x y:Fin m → Bool,f x ≠ f y) (p q a:ℕ)
    (hpa:Reads gs p a) (hqa:Reads gs q a) (hqp:Reads gs q (m + p)):False:=by
  obtain ⟨gp,hgp,hap⟩ :=hpa
  obtain ⟨gq,hgq,haq⟩ :=hqa
  obtain ⟨gq',hgq',hpq⟩ :=hqp
  have e:gq'=gq:=by rw [hgq] at hgq'; exact (Option.some.inj hgq').symm
  subst e
  have hlt_a:a < m + p:=(L.hcl p gp hgp).lt a hap
  have hlt_p:m + p < m + q:=(L.hcl q gq' hgq).lt _ hpq
  have hqlen:q < gs.length:=(List.getElem?_eq_some_iff.1 hgq).1
  rcases gate_cases gs L.hcl q gq' hgq a haq with ⟨_,hin,_⟩ | ⟨w,hin,hq⟩
  · rw [hin] at hpq
    simp at hpq
    omega
  · have hw:w=m + p:=by
      rcases hin with hin | hin <;> rw [hin] at hpq <;> simp at hpq <;> omega
    subst hw
    rcases gate_cases gs L.hcl p gp hgp a hap with ⟨_,_,hp⟩ | ⟨w',_,hp⟩
    · rcases hq with ⟨_,hq⟩ | ⟨_,hq⟩
      · exact L.no_const hnc q hqlen false (fun u=> by
          rw [hq u,hp u]; cases vl gs u a <;> rfl)
      · exact L.no_const hnc q hqlen true (fun u=> by
          rw [hq u,hp u]; cases vl gs u a <;> rfl)
    · rcases hq with ⟨_,hq⟩ | ⟨_,hq⟩ <;> rcases hp with ⟨_,hp⟩ | ⟨_,hp⟩
      · exact L.no_alias hnc q hqlen (m + p) hlt_p (fun u=> by
          rw [hq u,hp u]; cases vl gs u a <;> cases vl gs u w' <;> rfl)
      · exact L.no_alias hnc q hqlen a (by omega) (fun u=> by
          rw [hq u,hp u]; cases vl gs u a <;> cases vl gs u w' <;> rfl)
      · exact L.no_alias hnc q hqlen a (by omega) (fun u=> by
          rw [hq u,hp u]; cases vl gs u a <;> cases vl gs u w' <;> rfl)
      · exact L.no_alias hnc q hqlen (m + p) hlt_p (fun u=> by
          rw [hq u,hp u]; cases vl gs u a <;> cases vl gs u w' <;> rfl)

end

section

variable {n:ℕ} {f:(Fin (n + 1) → Bool) → Bool} {gs:List Gate} {o:ℕ}

theorem isC_reader (hcl:zz3 (n + 1) gs) (i:Fin (n + 1)) (p:ℕ) (gp:Gate)
    (hgp:gs[p]? =some gp) (hip:(i:ℕ) ∈ gp.inputs) (b:Bool)
    (h:gp.op=GateOp.not ∨ b=zzf gp):IsC n gs i b (n + 1 + p):=by
  rcases h with h | rfl
  · apply st_allconst n gs hcl i b p gp hgp
    intro a ha
    rcases hcl p gp hgp with ⟨_,j,_,hin⟩ | ⟨hop,_⟩
    · rw [hin] at ha hip
      simp at ha hip
      rw [ha, ← hip]
      exact ⟨b,stF_self n gs i b⟩
    · rcases hop with hop | hop <;> rw [hop] at h <;> cases h
  · exact const_read n gs hcl i _ p gp hgp i hip (stF_self n gs i _)

theorem Least.third (L:Least (n + 1) f gs o) (i:Fin (n + 1)) (b:Bool)
    (hnc: ∃ x y:Fin (n + 1) → Bool,f (Function.update x i b) ≠ f (Function.update y i b))
    (p q:ℕ) (hpq:p ≠ q) (hp:Reads gs p i) (hq:Reads gs q i)
    (hc:IsC n gs i b (n + 1 + p)):Drop f i b 3 gs.length:=by
  have hfnc: ∃ x y:Fin (n + 1) → Bool,f x ≠ f y:=by
    obtain ⟨x,y,h⟩ :=hnc
    exact ⟨_,_,h⟩
  obtain ⟨J,hJp,hJr,hJrc⟩ :=L.next i b hnc p (reads_len hp) hc
  have hJq:J ≠ q:=by
    rintro rfl
    exact L.no_tri hfnc p J i hp hq hJr
  exact L.save3 i b hnc p q J hpq (by omega) (Ne.symm hJq) (zz12 b hp) (zz12 b hq) hJrc

theorem Least.fourth (L:Least (n + 1) f gs o) (i:Fin (n + 1)) (b:Bool)
    (hnc: ∃ x y:Fin (n + 1) → Bool,f (Function.update x i b) ≠ f (Function.update y i b))
    (p q:ℕ) (hpq:p ≠ q) (hp:Reads gs p i) (hq:Reads gs q i)
    (hcp:IsC n gs i b (n + 1 + p)) (hcq:IsC n gs i b (n + 1 + q)):
    Drop f i b 4 gs.length:=by
  have hfnc: ∃ x y:Fin (n + 1) → Bool,f x ≠ f y:=by
    obtain ⟨x,y,h⟩ :=hnc
    exact ⟨_,_,h⟩
  obtain ⟨J1,h1p,h1r,h1rc⟩ :=L.next i b hnc p (reads_len hp) hcp
  obtain ⟨J2,h2q,h2r,h2rc⟩ :=L.next i b hnc q (reads_len hq) hcq
  have h1q:J1 ≠ q:=by
    rintro rfl
    exact L.no_tri hfnc p J1 i hp hq h1r
  have h2p:J2 ≠ p:=by
    rintro rfl
    exact L.no_tri hfnc q J2 i hq hp h2r
  by_cases h12:J1=J2
  · have h2r':Reads gs J1 (n + 1 + q):=by rw [h12]; exact h2r
    have h2q':q < J1:=by rw [h12]; exact h2q
    obtain ⟨gJ,hgJ,hinp⟩ :=h1r
    obtain ⟨gJ',hgJ',hinq⟩ :=h2r'
    have e:gJ'=gJ:=gate_eq hgJ' hgJ rfl
    subst e
    have hcJ:IsC n gs i b (n + 1 + J1):=st_allconst n gs L.hcl i b J1 gJ' hgJ (fun a ha=> by
      rcases two_inputs (L.hcl J1 gJ' hgJ) (n + 1 + p) (n + 1 + q) a hinp hinq (by omega) ha
        with e | e
      · rw [e]; exact hcp
      · rw [e]; exact hcq)
    obtain ⟨K,hKJ,_,hKrc⟩ :=L.next i b hnc J1 (List.getElem?_eq_some_iff.1 hgJ).1 hcJ
    exact L.save4 i b hnc p q J1 K hpq (by omega) (by omega) (Ne.symm h1q) (by omega) (by omega)
      (zz12 b hp) (zz12 b hq) h1rc hKrc
  · exact L.save4 i b hnc p q J1 J2 hpq (by omega) (Ne.symm h2p) (Ne.symm h1q) (by omega) h12
      (zz12 b hp) (zz12 b hq) h1rc h2rc

theorem Least.two_readers (L:Least (n + 1) f gs o) (i:Fin (n + 1))
    (hnc: ∀ b:Bool, ∃ x y:Fin (n + 1) → Bool,
      f (Function.update x i b) ≠ f (Function.update y i b))
    (p q:ℕ) (hpq:p ≠ q) (hp:Reads gs p i) (hq:Reads gs q i):Pays f i gs.length:=by
  obtain ⟨gp,hgp,hip⟩ :=hp
  obtain ⟨gq,hgq,hiq⟩ :=hq
  have hp:Reads gs p i:= ⟨gp,hgp,hip⟩
  have hq:Reads gs q i:= ⟨gq,hgq,hiq⟩
  have cp:=isC_reader L.hcl i p gp hgp hip
  have cq:=isC_reader L.hcl i q gq hgq hiq
  by_cases hnp:gp.op=GateOp.not
  · exact Or.inl ⟨L.third i false (hnc false) p q hpq hp hq (cp false (Or.inl hnp)),
      L.third i true (hnc true) p q hpq hp hq (cp true (Or.inl hnp))⟩
  by_cases hnq:gq.op=GateOp.not
  · exact Or.inl ⟨L.third i false (hnc false) q p (Ne.symm hpq) hq hp (cq false (Or.inl hnq)),
      L.third i true (hnc true) q p (Ne.symm hpq) hq hp (cq true (Or.inl hnq))⟩
  by_cases hfb:zzf gp=zzf gq
  · cases hc:zzf gp
    · exact Or.inr (Or.inl ⟨L.fourth i false (hnc false) p q hpq hp hq
        (cp false (Or.inr hc.symm)) (cq false (Or.inr (by rw [← hfb,hc]))),
        L.save2 i true (hnc true) p q hpq (zz12 true hp) (zz12 true hq)⟩)
    · exact Or.inr (Or.inr ⟨L.save2 i false (hnc false) p q hpq (zz12 false hp)
        (zz12 false hq),L.fourth i true (hnc true) p q hpq hp hq
        (cp true (Or.inr hc.symm)) (cq true (Or.inr (by rw [← hfb,hc])))⟩)
  · have key: ∀ b,Drop f i b 3 gs.length:=by
      intro b
      by_cases hb:b=zzf gp
      · exact L.third i b (hnc b) p q hpq hp hq (cp b (Or.inr hb))
      · have hb':b=zzf gq:=by
          revert hb hfb
          cases b <;> cases zzf gp <;> cases zzf gq <;> simp
        exact L.third i b (hnc b) q p (Ne.symm hpq) hq hp (cq b (Or.inr hb'))
    exact Or.inl ⟨key false,key true⟩

theorem Least.not_two_readers (L:Least (n + 1) f gs o) (i:Fin (n + 1))
    (hnc: ∀ b:Bool, ∃ x y:Fin (n + 1) → Bool,
      f (Function.update x i b) ≠ f (Function.update y i b))
    (r:ℕ) (g:Gate) (hr:gs[r]? =some g) (hop:g.op=GateOp.not)
    (hin:(i:ℕ) ∈ g.inputs) (p q:ℕ) (hpq:p ≠ q) (hp:Reads gs p (n + 1 + r))
    (hq:Reads gs q (n + 1 + r)):Drop f i false 3 gs.length ∧ Drop f i true 3 gs.length:=by
  have key: ∀ b,Drop f i b 3 gs.length:=by
    intro b
    have hc:=isC_reader L.hcl i r g hr hin b (Or.inl hop)
    have hpr:=reads_lt L.hcl hp
    have hqr:=reads_lt L.hcl hq
    exact L.save3 i b (hnc b) r p q (by omega) (by omega) hpq (zz12 b ⟨g,hr,hin⟩)
      (rc_of_reads hp hc) (rc_of_reads hq hc)
  exact ⟨key false,key true⟩

end

end PendantHelpers.Readers

-- Shared results from PEqualNP.MetaComplexity.Helpers.ReadersFunnel.

namespace PendantHelpers.Readers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PendantHelpers

theorem set2_p {m:ℕ} (x:Fin m → Bool) {p q:Fin m} (h:p ≠ q) (a b:Bool):
    set2 x p a q b p=a:=by
  simp [set2,Function.update_of_ne h]

theorem set2_q {m:ℕ} (x:Fin m → Bool) (p q:Fin m) (a b:Bool):
    set2 x p a q b q=b:=by
  simp [set2]

theorem set2_o {m:ℕ} (x:Fin m → Bool) (p q:Fin m) (a b:Bool) (i:Fin m) (hp:i ≠ p)
    (hq:i ≠ q):set2 x p a q b i=x i:=by
  simp [set2,Function.update_of_ne hp,Function.update_of_ne hq]

section

variable {n:ℕ} {f:(Fin (n + 1) → Bool) → Bool} {gs:List Gate} {o:ℕ}

end

end PendantHelpers.Readers

-- Shared results from PEqualNP.MetaComplexity.Helpers.EdgeFnPlan.

namespace EdgeFn

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PendantHelpers

open PendantHelpers.Readers

def rd (N p a w:ℕ):ℕ:=if w < N + p then w else if w=N + p then a else w - 1

def rdel (N p a:ℕ) (gs:List Gate):List Gate:=
  gs.take p ++ (gs.drop (p + 1)).map fun g=> ⟨g.op,g.inputs.map (rd N p a)⟩

def TailOK (N:ℕ) (F:(Fin N → Bool) → Bool) (gs:List Gate) (j:ℕ):Prop:=
  ∃ g,gs[j]? =some g ∧ (g.op=GateOp.not ∨
    (g.op=GateOp.or ∧ ∀ x:Fin N → Bool,vl gs x (N + j)=true → F x=true))

def TailGE (N:ℕ) (F:(Fin N → Bool) → Bool) (gs:List Gate) (t:ℕ):Prop:=
  t ≤ gs.length ∧ ∀ j,gs.length ≤ j + t → j < gs.length → TailOK N F gs j

def StmtLift:Prop:=
  ∀ (N:ℕ) (F:(Fin N → Bool) → Bool) (gs:List Gate) (o p l h:ℕ) (g:Gate),
    Least N F gs o → (∃ x y:Fin N → Bool,F x ≠ F y) →
    gs[p]? =some g → g.op=GateOp.or → (g.inputs=[l,h] ∨ g.inputs=[h,l]) →
    (∀ x:Fin N → Bool,vl gs x h=true → F x=true) →
    Least N F (rdel N p l gs ++ [⟨GateOp.or,[rd N p l o,h]⟩]) (N + (gs.length - 1)) ∧
    (¬ TailOK N F gs p → ∀ t,TailGE N F gs t →
      TailGE N F (rdel N p l gs ++ [⟨GateOp.or,[rd N p l o,h]⟩]) (t + 1))

def StmtXMove:Prop:=
  ∀ (N:ℕ) (F:(Fin N → Bool) → Bool) (gs:List Gate) (o p p' l q h:ℕ) (g g':Gate),
    Least N F gs o → (∃ x y:Fin N → Bool,F x ≠ F y) → p < p' →
    gs[p]? =some g → g.op=GateOp.and → (g.inputs=[l,h] ∨ g.inputs=[h,l]) →
    gs[p']? =some g' → g'.op=GateOp.and → (g'.inputs=[q,h] ∨ g'.inputs=[h,q]) →
    (∀ x:Fin N → Bool,vl gs x h=false → F x=true) →
    ∃ (gs':List Gate) (o':ℕ),Least N F gs' o' ∧
      ∀ t,TailGE N F gs t → TailGE N F gs' (t + 2)

def StmtExch:Prop:=
  ∀ (N:ℕ) (F:(Fin N → Bool) → Bool) (gs:List Gate) (o h:ℕ) (T:Finset ℕ),
    zz3 N gs → (∀ x:Fin N → Bool,vl gs x o=F x) → (∃ x y:Fin N → Bool,F x ≠ F y) →
    (∀ x:Fin N → Bool,vl gs x h=false → F x=true) →
    (∀ t ∈ T,Reads gs t h ∨ ∃ (r:ℕ) (g:Gate),gs[r]? =some g ∧
      (g.op=GateOp.or ∨ g.op=GateOp.not) ∧ Reads gs r h ∧ Reads gs t (N + r)) →
    ∃ (gs':List Gate) (o':ℕ),zz3 N gs' ∧ (∀ x:Fin N → Bool,vl gs' x o'=F x) ∧
      gs'.length + T.card ≤ gs.length + 2

def zeroOn {N:ℕ} (D:Finset (Fin N)) (x:Fin N → Bool):Fin N → Bool:=
  fun i=> if i ∈ D then false else x i

def DeepHyp {N:ℕ} (F:(Fin N → Bool) → Bool) (D:Finset (Fin N)):Prop:=
  (∀ y ∈ D, ∀ b:Bool, ∃ x x':Fin N → Bool,
    F (Function.update x y b) ≠ F (Function.update x' y b)) ∧
  (∀ y ∈ D, ∀ y' ∈ D,y ≠ y' → ¬ PairFunnel F y y') ∧
  (∀ y ∈ D, ∀ x:Fin N → Bool,F (zeroOn D x)=false →
    ∃ x':Fin N → Bool,(∀ i,i ∉ D → x' i=x i) ∧ x' y=false ∧ F x'=false ∧
      F (Function.update x' y true)=true) ∧
  (∀ x:Fin N → Bool,F (zeroOn D x)=true → F x=true) ∧
  (F (fun _=> false)=false)

private theorem DeepHyp.nc {N:ℕ} {F:(Fin N → Bool) → Bool} {D:Finset (Fin N)} (h:DeepHyp F D):
    ∀ y ∈ D, ∀ b:Bool, ∃ x x':Fin N → Bool,
    F (Function.update x y b) ≠ F (Function.update x' y b):=h.1

private theorem DeepHyp.nf {N:ℕ} {F:(Fin N → Bool) → Bool} {D:Finset (Fin N)} (h:DeepHyp F D):
    ∀ y ∈ D, ∀ y' ∈ D,y ≠ y' → ¬ PairFunnel F y y':=h.2.1

private theorem DeepHyp.win {N:ℕ} {F:(Fin N → Bool) → Bool} {D:Finset (Fin N)} (h:DeepHyp F D):
    ∀ y ∈ D, ∀ x:Fin N → Bool,F (zeroOn D x)=false →
    ∃ x':Fin N → Bool,(∀ i,i ∉ D → x' i=x i) ∧ x' y=false ∧ F x'=false ∧
      F (Function.update x' y true)=true:=h.2.2.1

private theorem DeepHyp.mono {N:ℕ} {F:(Fin N → Bool) → Bool} {D:Finset (Fin N)} (h:DeepHyp F D):
    ∀ x:Fin N → Bool,F (zeroOn D x)=true → F x=true:=h.2.2.2.1

private theorem DeepHyp.zero {N:ℕ} {F:(Fin N → Bool) → Bool} {D:Finset (Fin N)} (h:DeepHyp F D):
    F (fun _=> false)=false:=h.2.2.2.2

def IsLit (N:ℕ) (gs:List Gate) (y:Fin N) (l:ℕ):Prop:=
  l=(y:ℕ) ∨ ∃ pn,l=N + pn ∧ gs[pn]? =some ⟨GateOp.not,[(y:ℕ)]⟩

def DFree {N:ℕ} (D:Finset (Fin N)) (gs:List Gate) (h:ℕ):Prop:=
  ∀ y ∈ D,y ∉ (zz2 gs (zz1 N)).getD h ∅

def OneReader {N:ℕ} (D:Finset (Fin N)) (gs:List Gate):Prop:=
  (∀ y ∈ D, ∀ p q:ℕ,Reads gs p (y:ℕ) → Reads gs q (y:ℕ) → p=q) ∧
  (∀ y ∈ D, ∀ pn:ℕ,gs[pn]? =some ⟨GateOp.not,[(y:ℕ)]⟩ →
    ∀ p q:ℕ,Reads gs p (N + pn) → Reads gs q (N + pn) → p=q)

def Front {N:ℕ} (D:Finset (Fin N)) (gs:List Gate) (p:ℕ) (g:Gate) (y:Fin N)
    (l h:ℕ):Prop:=
  gs[p]? =some g ∧ (g.op=GateOp.and ∨ g.op=GateOp.or) ∧
    (g.inputs=[l,h] ∨ g.inputs=[h,l]) ∧ y ∈ D ∧ IsLit N gs y l ∧ DFree D gs h

def StmtFront:Prop:=
  ∀ (n:ℕ) (F:(Fin (n + 1) → Bool) → Bool) (D:Finset (Fin (n + 1))) (gs:List Gate)
    (o:ℕ),DeepHyp F D → D.Nonempty → Least (n + 1) F gs o → OneReader D gs →
    ∃ (p:ℕ) (g:Gate) (y:Fin (n + 1)) (l h:ℕ),Front D gs p g y l h ∧ o ≠ n + 1 + p

def StmtWin:Prop:=
  ∀ (n:ℕ) (F:(Fin (n + 1) → Bool) → Bool) (D:Finset (Fin (n + 1))) (gs:List Gate)
    (o p:ℕ) (g:Gate) (y:Fin (n + 1)) (l h:ℕ),
    DeepHyp F D → Least (n + 1) F gs o → OneReader D gs → Front D gs p g y l h →
    (g.op=GateOp.or → ∀ x:Fin (n + 1) → Bool,vl gs x h=true → F x=true) ∧
    (g.op=GateOp.and →
      (∀ x:Fin (n + 1) → Bool,vl gs x h=false → F x=true) ∧ n + 1 ≤ h)

def StmtTwo:Prop:=
  ∀ (n:ℕ) (F:(Fin (n + 1) → Bool) → Bool) (D:Finset (Fin (n + 1))) (gs:List Gate)
    (o p:ℕ) (g:Gate) (y:Fin (n + 1)) (l h:ℕ),
    DeepHyp F D → Least (n + 1) F gs o → OneReader D gs → Front D gs p g y l h →
    g.op=GateOp.and → (∃ r,r ≠ p ∧ Reads gs r h) →
    ∃ (r:ℕ) (g':Gate) (q:ℕ),r ≠ p ∧ gs[r]? =some g' ∧ g'.op=GateOp.and ∧
      (g'.inputs=[q,h] ∨ g'.inputs=[h,q]) ∧
      ∀ t,Reads gs t h → t=p ∨ t=r

def StmtAnd:Prop:=
  ∀ (n:ℕ) (F:(Fin (n + 1) → Bool) → Bool) (gs:List Gate) (o p ph l:ℕ) (g:Gate)
    (y:Fin (n + 1)),
    Least (n + 1) F gs o →
    (∀ b:Bool, ∃ x x':Fin (n + 1) → Bool,
      F (Function.update x y b) ≠ F (Function.update x' y b)) →
    Dep F y → gs[p]? =some g → g.op=GateOp.and →
    (g.inputs=[l,n + 1 + ph] ∨ g.inputs=[n + 1 + ph,l]) → IsLit (n + 1) gs y l →
    ph < gs.length → (∀ t,Reads gs t (n + 1 + ph) → t=p) →
    o ≠ n + 1 + p → o ≠ n + 1 + ph →
    (l=(y:ℕ) → Drop F y false 3 gs.length) ∧
    (l ≠ (y:ℕ) → Drop F y true 4 gs.length)

def StmtExt:Prop:=
  ∀ (n:ℕ) (F:(Fin (n + 1) → Bool) → Bool) (D:Finset (Fin (n + 1))) (s:ℕ),
    DeepHyp F D → D.Nonempty → HasCircuitSize (n + 1) F s →
    ∃ (gs:List Gate) (o:ℕ),Least (n + 1) F gs o ∧ gs.length ≤ s ∧
      (¬ OneReader D gs ∨
        ∃ (p:ℕ) (g:Gate) (y:Fin (n + 1)) (l h:ℕ),Front D gs p g y l h ∧
          g.op=GateOp.and ∧ n + 1 ≤ h ∧ o ≠ n + 1 + p ∧ ∀ t,Reads gs t h → t=p)

def StmtML:Prop:=
  ∀ (n:ℕ) (F:(Fin (n + 1) → Bool) → Bool) (D:Finset (Fin (n + 1))) (s:ℕ),
    DeepHyp F D → D.Nonempty → HasCircuitSize (n + 1) F s →
    ∃ y ∈ D,
      (∃ s':ℕ,s' + 3 ≤ s ∧
        HasCircuitSize (n + 1) (fun x=> F (Function.update x y false)) s') ∨
      (∃ s':ℕ,s' + 4 ≤ s ∧
        HasCircuitSize (n + 1) (fun x=> F (Function.update x y true)) s')

end EdgeFn

-- Shared results from PEqualNP.MetaComplexity.Helpers.EdgeFnModel.

namespace EdgeFn

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PendantHelpers

open PendantHelpers.Readers

theorem rdel_length (N p a:ℕ) (gs:List Gate) (hp:p < gs.length):
    (rdel N p a gs).length + 1=gs.length:=by
  simp [rdel]; omega

theorem rdel_get_lt (N p a:ℕ) (gs:List Gate) (hp:p < gs.length) (j:ℕ) (hj:j < p):
    (rdel N p a gs)[j]? =gs[j]? :=by
  unfold rdel
  rw [List.getElem?_append_left (by simp; omega),List.getElem?_take_of_lt hj]

theorem rdel_get_ge (N p a:ℕ) (gs:List Gate) (hp:p < gs.length) (j:ℕ) (hj:p ≤ j):
    (rdel N p a gs)[j]? =
      (gs[j + 1]?).map fun g=> (⟨g.op,g.inputs.map (rd N p a)⟩ :Gate):=by
  unfold rdel
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_take,List.getElem?_map,List.getElem?_drop]
  congr 2
  omega

theorem vl_append_lt {N:ℕ} (gs gs':List Gate) (x:Fin N → Bool) (w:ℕ)
    (hw:w < N + gs.length):vl (gs ++ gs') x w=vl gs x w:=by
  unfold vl
  rw [zz7,zzd _ _ w (by rw [zz5]; simp; omega)]

theorem rd_lt (N p a w:ℕ) (hw:w < N + p):rd N p a w=w:=by
  simp [rd,hw]

theorem rd_eq (N p a:ℕ):rd N p a (N + p)=a:=by
  simp [rd]

theorem rd_gt (N p a w:ℕ) (hw:N + p < w):rd N p a w=w - 1:=by
  unfold rd
  split_ifs <;> omega

theorem rdel_clean (N p a:ℕ) (gs:List Gate) (hcl:zz3 N gs) (hp:p < gs.length)
    (ha:a < N + p):zz3 N (rdel N p a gs):=by
  intro j g hj
  by_cases hjp:j < p
  · rw [rdel_get_lt N p a gs hp j hjp] at hj
    exact hcl j g hj
  · rw [rdel_get_ge N p a gs hp j (by omega)] at hj
    obtain ⟨g0,hg0,rfl⟩ :=Option.map_eq_some_iff.1 hj
    have hc:=hcl (j + 1) g0 hg0
    have hmap: ∀ i,i < N + (j + 1) → rd N p a i < N + j:=by
      intro i hi
      unfold rd
      split_ifs <;> omega
    rcases hc with ⟨h1,i,hi,h2⟩ | ⟨h1,i,k,hi,hk,h2⟩
    · exact Or.inl ⟨h1,rd N p a i,hmap i hi,by simp [h2]⟩
    · exact Or.inr ⟨h1,rd N p a i,rd N p a k,hmap i hi,hmap k hk,by simp [h2]⟩

theorem zze (N p a:ℕ) (gs:List Gate) (hcl:zz3 N gs) (hp:p < gs.length)
    (ha:a < N + p) (x:Fin N → Bool):
    ∀ w:ℕ,w < N + p → vl (rdel N p a gs) x w=vl gs x w:=by
  have hcl':=rdel_clean N p a gs hcl hp ha
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih=>
    intro hw
    by_cases hwN:w < N
    · rw [zz8 _ x w hwN,zz8 _ x w hwN]
    · obtain ⟨j,rfl⟩ : ∃ j,w=N + j:= ⟨w - N,by omega⟩
      have hj:j < p:=by omega
      obtain ⟨g,hg⟩ : ∃ g,gs[j]? =some g:= ⟨gs[j],List.getElem?_eq_getElem (by omega)⟩
      have hg':(rdel N p a gs)[j]? =some g:=by rw [rdel_get_lt N p a gs hp j hj,hg]
      rw [zza _ hcl' x j g hg',zza _ hcl x j g hg]
      congr 1
      apply List.map_congr_left
      intro i hi
      exact ih i ((hcl j g hg).lt i hi) (by have:=(hcl j g hg).lt i hi; omega)

theorem rdel_all (N p a:ℕ) (gs:List Gate) (hcl:zz3 N gs) (hp:p < gs.length)
    (ha:a < N + p) (x:Fin N → Bool) (hx:vl gs x (N + p)=vl gs x a):
    ∀ w:ℕ,vl (rdel N p a gs) x (rd N p a w)=vl gs x w:=by
  have hcl':=rdel_clean N p a gs hcl hp ha
  have hlen:=rdel_length N p a gs hp
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih=>
    rcases lt_trichotomy w (N + p) with hw | rfl | hw
    · rw [rd_lt N p a w hw]
      exact zze N p a gs hcl hp ha x w hw
    · rw [rd_eq,hx]
      exact zze N p a gs hcl hp ha x a ha
    · rw [rd_gt N p a w hw]
      obtain ⟨j,rfl⟩ : ∃ j,w=N + (j + 1):= ⟨w - N - 1,by omega⟩
      have e:N + (j + 1) - 1=N + j:=by omega
      rw [e]
      by_cases hjl:j + 1 < gs.length
      · obtain ⟨g,hg⟩ : ∃ g,gs[j + 1]? =some g:= ⟨gs[j + 1],List.getElem?_eq_getElem hjl⟩
        have hg':(rdel N p a gs)[j]? =some ⟨g.op,g.inputs.map (rd N p a)⟩ :=by
          rw [rdel_get_ge N p a gs hp j (by omega),hg]; rfl
        rw [zza _ hcl' x j _ hg',zza _ hcl x (j + 1) g hg]
        simp only [List.map_map]
        congr 1
        apply List.map_congr_left
        intro i hi
        exact ih i ((hcl (j + 1) g hg).lt i hi)
      · rw [zz11 _ x _ (by omega),zz11 _ x _ (by omega)]

theorem TailGE.zero (N:ℕ) (F:(Fin N → Bool) → Bool) (gs:List Gate):TailGE N F gs 0:=
  ⟨Nat.zero_le _,fun j h1 h2=> absurd h2 (by omega)⟩

theorem TailGE.mono {N:ℕ} {F:(Fin N → Bool) → Bool} {gs:List Gate} {t t':ℕ}
    (h:TailGE N F gs t) (ht:t' ≤ t):TailGE N F gs t':=
  ⟨le_trans ht h.1,fun j h1 h2=> h.2 j (by omega) h2⟩

theorem TailGE.le {N:ℕ} {F:(Fin N → Bool) → Bool} {gs:List Gate} {t:ℕ}
    (h:TailGE N F gs t):t ≤ gs.length:=h.1

theorem TailGE.lt_of_not {N:ℕ} {F:(Fin N → Bool) → Bool} {gs:List Gate} {t p:ℕ}
    (h:TailGE N F gs t) (hp:p < gs.length) (hn: ¬ TailOK N F gs p):p + t < gs.length:=by
  by_contra hc
  exact hn (h.2 p (by omega) hp)

theorem tailGE_rdel_app (N:ℕ) (F:(Fin N → Bool) → Bool) (gs new:List Gate) (p a t:ℕ)
    (S:(Fin N → Bool) → Prop) (hcl:zz3 N gs) (hp:p < gs.length) (ha:a < N + p)
    (ht:TailGE N F gs t) (hpt:p + t < gs.length)
    (hS: ∀ x,S x → vl gs x (N + p)=vl gs x a) (hF: ∀ x, ¬ S x → F x=true)
    (hnew: ∀ i,i < new.length → TailOK N F (rdel N p a gs ++ new) (gs.length - 1 + i)):
    TailGE N F (rdel N p a gs ++ new) (t + new.length):=by
  have hlen:=rdel_length N p a gs hp
  have hl':(rdel N p a gs ++ new).length=gs.length - 1 + new.length:=by
    simp; omega
  refine ⟨by rw [hl']; omega, ?_⟩
  intro j h1 h2
  rw [hl'] at h1 h2
  by_cases hj:gs.length - 1 ≤ j
  · have:=hnew (j - (gs.length - 1)) (by omega)
    rwa [show gs.length - 1 + (j - (gs.length - 1))=j by omega] at this
  · have hok:=ht.2 (j + 1) (by omega) (by omega)
    obtain ⟨g,hg,hop⟩ :=hok
    have hj':(rdel N p a gs ++ new)[j]? =some ⟨g.op,g.inputs.map (rd N p a)⟩ :=by
      rw [List.getElem?_append_left (by omega),rdel_get_ge N p a gs hp j (by omega),hg]; rfl
    refine ⟨_,hj', ?_⟩
    rcases hop with hop | ⟨hop,hbel⟩
    · exact Or.inl hop
    · refine Or.inr ⟨hop,fun x hx=> ?_⟩
      by_cases hSx:S x
      · apply hbel x
        rw [← rdel_all N p a gs hcl hp ha x (hS x hSx) (N + (j + 1)),
          rd_gt N p a _ (by omega),show N + (j + 1) - 1=N + j by omega,
          ← vl_append_lt (rdel N p a gs) new x (N + j) (by omega)]
        exact hx
      · exact hF x hSx

theorem least_of {N:ℕ} {F:(Fin N → Bool) → Bool} {gs gs0:List Gate} {o o0:ℕ}
    (h0:Least N F gs0 o0) (hcl:zz3 N gs) (hev: ∀ x,vl gs x o=F x)
    (hle:gs.length ≤ gs0.length):Least N F gs o:=
  ⟨hcl,hev,fun gs' o' hc he=> le_trans hle (h0.hmin gs' o' hc he)⟩

end EdgeFn

-- Shared results from PEqualNP.MetaComplexity.Helpers.EdgeFnExt.

namespace EdgeFn

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PendantHelpers

open PendantHelpers.Readers

theorem deepHyp_nc {N:ℕ} {F:(Fin N → Bool) → Bool} {D:Finset (Fin N)}
    (hD:DeepHyp F D) (hne:D.Nonempty): ∃ x y:Fin N → Bool,F x ≠ F y:=by
  obtain ⟨y,hy⟩ :=hne
  obtain ⟨x,x',h⟩ :=hD.nc y hy false
  exact ⟨_,_,h⟩

theorem deepHyp_dep {N:ℕ} {F:(Fin N → Bool) → Bool} {D:Finset (Fin N)}
    (hD:DeepHyp F D) {y:Fin N} (hy:y ∈ D):Dep F y:=by
  have h0:F (zeroOn D (fun _=> false))=false:=by
    have:zeroOn D (fun _:Fin N=> false)=fun _=> false:=by
      funext i; simp [zeroOn]
    rw [this]; exact hD.zero
  obtain ⟨x', -,hx'y,hF,hF'⟩ :=hD.win y hy _ h0
  refine ⟨x', ?_⟩
  rw [hx'y,hF,show (!false)=true from rfl,hF']
  simp

theorem least_len {N:ℕ} {F:(Fin N → Bool) → Bool} {gs gs':List Gate} {o o':ℕ}
    (L:Least N F gs o) (L':Least N F gs' o'):gs.length=gs'.length:=
  le_antisymm (L.hmin gs' o' L'.hcl L'.hev) (L'.hmin gs o L.hcl L.hev)

theorem vl_bin {N:ℕ} (gs:List Gate) (hcl:zz3 N gs) (x:Fin N → Bool) (p l h:ℕ)
    (g:Gate) (hg:gs[p]? =some g) (hin:g.inputs=[l,h] ∨ g.inputs=[h,l]):
    (g.op=GateOp.or → vl gs x (N + p)=(vl gs x l || vl gs x h)) ∧
    (g.op=GateOp.and → vl gs x (N + p)=(vl gs x l && vl gs x h)):=by
  rw [zza gs hcl x p g hg]
  constructor <;> intro hop <;> rw [hop] <;>
    rcases hin with e | e <;> rw [e] <;> simp [GateOp.eval,Bool.or_comm,Bool.and_comm]

theorem not_tailOK_or {n:ℕ} {F:(Fin (n + 1) → Bool) → Bool} {D:Finset (Fin (n + 1))}
    {gs:List Gate} {o p:ℕ} {g:Gate} {y:Fin (n + 1)} {l h:ℕ}
    (hD:DeepHyp F D) (L:Least (n + 1) F gs o) (hf:Front D gs p g y l h)
    (hop:g.op=GateOp.or): ¬ TailOK (n + 1) F gs p:=by
  obtain ⟨hg, -,hin,hy,hlit, -⟩ :=hf
  rintro ⟨g',hg',hop' | ⟨-,hbel⟩⟩
  · rw [hg] at hg'; cases hg'; rw [hop] at hop'; cases hop'
  · rw [hg] at hg'; cases hg'

    have key: ∀ b:Bool,(∀ x:Fin (n + 1) → Bool,x y=b → vl gs x l=true) → False:=by
      intro b hb
      obtain ⟨x,x',hne⟩ :=hD.nc y hy b
      have: ∀ z:Fin (n + 1) → Bool,F (Function.update z y b)=true:=by
        intro z
        apply hbel
        rw [(vl_bin gs L.hcl _ p l h g hg hin).1 hop,hb _ (by simp)]
        rfl
      exact hne (by rw [this,this])
    rcases hlit with rfl | ⟨pn,rfl,hpn⟩
    · apply key true
      intro x hx
      rw [zz8 gs x y y.isLt]
      simpa using hx
    · apply key false
      intro x hx
      rw [vl_not gs L.hcl x pn _ hpn y rfl rfl,zz8 gs x y y.isLt]
      simpa using hx

theorem stmtExt (hLift:StmtLift) (hX:StmtXMove) (hFront:StmtFront) (hWin:StmtWin)
    (hTwo:StmtTwo):StmtExt:=by
  classical
  intro n F D s hD hne hs
  have hnc:=deepHyp_nc hD hne
  obtain ⟨gs0,o0,L0,hl0⟩ :=exists_least (n + 1) F s hnc hs
  let P:ℕ → Prop:=fun t=> ∃ (gs:List Gate) (o:ℕ),Least (n + 1) F gs o ∧
    TailGE (n + 1) F gs t
  have hP0:P 0:= ⟨gs0,o0,L0,TailGE.zero _ _ _⟩

  have hbound: ∀ t,P t → t ≤ gs0.length:=by
    rintro t ⟨gs,o,L,ht⟩
    exact (least_len L L0) ▸ ht.le
  set M:=Nat.findGreatest P gs0.length with hM
  obtain ⟨gs,o,L,ht⟩ :P M:=Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hmax: ∀ t,P t → t ≤ M:=fun t h=> Nat.le_findGreatest (hbound t h) h
  refine ⟨gs,o,L,by rw [least_len L L0]; exact hl0, ?_⟩
  by_contra hstop
  push Not at hstop
  obtain ⟨hone,hnoand⟩ :=hstop
  obtain ⟨p,g,y,l,h,hf,hop⟩ :=hFront n F D gs o hD hne L hone
  have hw:=hWin n F D gs o p g y l h hD L hone hf
  obtain ⟨hg,hor,hin, -, -, -⟩ :=id hf
  rcases hor with hand | hor
  ·
    obtain ⟨hbel,hhN⟩ :=hw.2 hand
    obtain ⟨t,htr,htp⟩ :=hnoand p g y l h hf hand hhN hop
    obtain ⟨r,g',q,hrp,hg',hand',hin', -⟩ :=
      hTwo n F D gs o p g y l h hD L hone hf hand ⟨t,htp,htr⟩
    obtain ⟨gs',o',L',ht'⟩ :P (M + 2):=by
      rcases lt_or_gt_of_ne hrp with hlt | hlt
      · obtain ⟨gs',o',L',ht'⟩ :=
          hX (n + 1) F gs o r p q l h g' g L hnc hlt hg' hand' hin' hg hand hin hbel
        exact ⟨gs',o',L',ht' M ht⟩
      · obtain ⟨gs',o',L',ht'⟩ :=
          hX (n + 1) F gs o p r l q h g g' L hnc hlt hg hand hin hg' hand' hin' hbel
        exact ⟨gs',o',L',ht' M ht⟩
    have:=hmax _ ⟨gs',o',L',ht'⟩
    omega
  ·
    have hbel:=hw.1 hor
    obtain ⟨L',ht'⟩ :=hLift (n + 1) F gs o p l h g L hnc hg hor hin hbel
    have:=hmax _ ⟨_,_,L',ht' (not_tailOK_or hD L hf hor) M ht⟩
    omega

theorem stmtML (hAnd:StmtAnd) (hExt:StmtExt):StmtML:=by
  intro n F D s hD hne hs
  have hnc:=deepHyp_nc hD hne
  obtain ⟨gs,o,L,hls,halt⟩ :=hExt n F D s hD hne hs
  rcases halt with hone | ⟨p,g,y,l,h,hf,hand,hhN,hop,honly⟩
  · simp only [OneReader,not_and_or] at hone
    push Not at hone
    rcases hone with ⟨y,hy,p,q,hp,hq,hpq⟩ | ⟨y,hy,pn,hpn,p,q,hp,hq,hpq⟩
    · refine ⟨y,hy, ?_⟩
      rcases L.two_readers y (hD.nc y hy) p q hpq hp hq with
        ⟨h3, -⟩ | ⟨h4, -⟩ | ⟨-,h4⟩
      · exact Or.inl (h3.mono le_rfl hls)
      · exact Or.inl (h4.mono (by omega) hls)
      · exact Or.inr (h4.mono le_rfl hls)
    · refine ⟨y,hy,Or.inl ?_⟩
      exact (L.not_two_readers y (hD.nc y hy) pn _ hpn rfl (by simp) p q hpq hp hq).1.mono
        le_rfl hls
  · obtain ⟨hg, -,hin,hy,hlit,hfree⟩ :=hf
    refine ⟨y,hy, ?_⟩
    have hrd:Reads gs p h:= ⟨g,hg,by rcases hin with e | e <;> rw [e] <;> simp⟩
    have hhlt:=reads_lt L.hcl hrd
    have hplt:=reads_len hrd
    have hdep:=deepHyp_dep hD hy

    have hoh:o ≠ h:=by
      rintro rfl
      obtain ⟨x,hx⟩ :=hdep
      apply hx
      rw [← L.hev, ← L.hev]
      exact (zz18 (Function.update x y (!x y)) x gs _ _ _
        (agree_inputs _ _)).2.2 o (by
          intro k hk
          have:k ≠ y:=fun e=> hfree y hy (e ▸ hk)
          simp [Function.update_of_ne this])
    obtain ⟨ph,rfl⟩ : ∃ ph,h=n + 1 + ph:= ⟨h - (n + 1),by omega⟩
    have hA:=hAnd n F gs o p ph l g y L (hD.nc y hy) hdep hg hand hin hlit (by omega)
      honly hop hoh
    by_cases hl:l=(y:ℕ)
    · exact Or.inl ((hA.1 hl).mono le_rfl hls)
    · exact Or.inr ((hA.2 hl).mono le_rfl hls)

end EdgeFn

-- Shared results from PEqualNP.MetaComplexity.Helpers.ExchangeElim.

namespace Exchange

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PendantHelpers

theorem elim_prefix (n:ℕ) (gs:List Gate): ∀ acc:List Stat × List Gate,
    ∃ t:List Gate,(elim n gs acc).2=acc.2 ++ t:=by
  induction gs with
  | nil=> intro acc; exact ⟨[],by simp [elim]⟩
  | cons g gs ih=>
    intro acc
    obtain ⟨t,ht⟩ :=ih (zz4 n acc g)
    refine ⟨(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i=> acc.1.getD i (Sum.inl false))).1.toList ++ t, ?_⟩
    have h3:elim n (g ::gs) acc=elim n gs (zz4 n acc g):=rfl
    rw [h3,ht]
    simp [zz4]

theorem elim_count (n k:ℕ) (gs:List Gate): ∀ acc:List Stat × List Gate,
    (∀ g ∈ gs,NOk g) → k < acc.1.length →
    (∃ c,acc.1.getD k (Sum.inl false)=Sum.inl c) →
    (elim n gs acc).2.length + gs.countP (fun g=> g.inputs.contains k)
      ≤ acc.2.length + gs.length:=by
  induction gs with
  | nil=> intro acc _ _ _; simp [elim]
  | cons g gs ih=>
    intro acc hok hk hc
    have h3:elim n (g ::gs) acc=elim n gs (zz4 n acc g):=rfl
    rw [h3,List.length_cons,List.countP_cons]
    have h1:=ih (zz4 n acc g) (fun g' hg'=> hok g' (List.mem_cons_of_mem _ hg'))
      (by simp [zz4]; omega)
      (by
        obtain ⟨c,hc⟩ :=hc
        refine ⟨c, ?_⟩
        simp only [zz4]
        rw [zz9 _ _ _ _ (by omega)]; exact hc)
    by_cases hkg:k ∈ g.inputs
    · obtain ⟨c,hc⟩ :=hc
      have hnok:=hok g List.mem_cons_self
      have hnone:(simplify g.op (n + acc.2.length)
          (g.inputs.map fun i=> acc.1.getD i (Sum.inl false))).1=none:=by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c,List.mem_map.2 ⟨k,hkg,hc⟩⟩
      have h2:(zz4 n acc g).2.length=acc.2.length:=by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i=> acc.1.getD i (Sum.inl false))).1.toList).length=_
        rw [hnone]; simp
      have hct:g.inputs.contains k=true:=by simpa using hkg
      simp only [hct, ↓reduceIte]
      omega
    · have h2:(zz4 n acc g).2.length ≤ acc.2.length + 1:=by
        simp only [zz4,List.length_append]
        have:=toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i=> acc.1.getD i (Sum.inl false))).1
        omega
      have hct:g.inputs.contains k=false:=by simpa using hkg
      simp only [hct,Bool.false_eq_true, ↓reduceIte]
      omega

def startStats (m h:ℕ):List Stat:=
  (List.range m).map fun i=> if i=h then Sum.inl true else Sum.inr i

theorem startStats_getD (m h i:ℕ):
    (startStats m h).getD i (Sum.inl false)=
      if i < m then (if i=h then Sum.inl true else Sum.inr i) else Sum.inl false:=by
  unfold startStats
  by_cases hi:i < m
  · simp [hi]
  · rw [List.getD_eq_default _ _ (by simp; omega)]; simp [hi]

theorem inv_start (n h:ℕ) (pre:List Gate) (y:List Bool) (hy:y.length=n)
    (hh:(zz0 pre y).getD h false=true):
    Inv n y (zz0 pre y) (startStats (n + pre.length) h,pre):=by
  have lw:(zz0 pre y).length=n + pre.length:=by rw [zz5,hy]
  refine ⟨by simp [startStats,lw], ?_⟩
  intro i
  rw [startStats_getD]
  by_cases hi:i < n + pre.length
  · by_cases hih:i=h
    · subst hih; simp only [hi,ite_true]; exact ⟨trivial,hh.symm⟩
    · simp only [hi,hih,ite_true,ite_false]; exact ⟨hi,rfl⟩
  · simp only [hi,ite_false]
    exact ⟨trivial,by rw [List.getD_eq_default _ _ (by omega)]; rfl⟩

end Exchange

-- Shared results from PEqualNP.MetaComplexity.Helpers.EdgeFnExch.

namespace EdgeFn

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PendantHelpers

open PendantHelpers.Readers

theorem exch_startStats_length (m h:ℕ):(Exchange.startStats m h).length=m:=by
  simp [Exchange.startStats]

theorem exch_clean_take (N k:ℕ) (gs:List Gate) (hcl:zz3 N gs):
    zz3 N (gs.take k):=by
  intro p g hp
  rw [List.getElem?_take] at hp
  by_cases hpk:p < k
  · rw [if_pos hpk] at hp; exact hcl p g hp
  · rw [if_neg hpk] at hp; cases hp

theorem exch_const_reader (N:ℕ) (post:List Gate) (acc:List Stat × List Gate)
    (hok: ∀ g ∈ post,NOk g) (h q:ℕ) (g:Gate) (hq:post[q]? =some g)
    (hop:g.op=GateOp.or ∨ g.op=GateOp.not) (hh:h ∈ g.inputs) (hlt:h < acc.1.length)
    (hst:acc.1.getD h (Sum.inl false)=Sum.inl true):
    ∃ c,(elim N post acc).1.getD (acc.1.length + q) (Sum.inl false)=Sum.inl c:=by
  obtain ⟨pre,post',rfl,rfl⟩ :=split_at post q g hq
  rw [zz17 N pre g post' acc _ _ (le_refl _)]
  have hgok:NOk g:=hok g (by simp)
  have hl:(elim N pre acc).1.length=acc.1.length + pre.length:=elim_fst_len N pre acc
  simp only [zz4]
  rw [zz13 _ _ _ _ hl]
  apply simplify_const _ _ _ hgok.1.1 (by simpa using hgok.1.2)
    (fun h'=> by simpa using hgok.2 h') true
  · intro h'; rcases hop with h2 | h2 <;> rw [h2] at h' <;> cases h'
  · intro _; rfl
  · refine List.mem_map.2 ⟨h,hh, ?_⟩
    rw [elim_getD N h _ pre acc hlt]; exact hst

theorem stmtExch:StmtExch:=by
  intro N F gs o h T hcl hev hnc hcov hT
  have hyl: ∀ x:Fin N → Bool,(List.ofFn x).length=N:=by simp

  have hnotT: ¬ ∀ x:Fin N → Bool,F x=true:=by
    intro hT'
    obtain ⟨x,y,hxy⟩ :=hnc
    exact hxy (by rw [hT' x,hT' y])
  have hex: ∃ x0:Fin N → Bool,vl gs x0 h=true:=by
    by_contra hne
    push Not at hne
    exact hnotT fun x=> hcov x (by simpa using hne x)
  obtain ⟨x0,hx0⟩ :=hex
  have hhs:h < N + gs.length:=by
    by_contra hlt
    rw [zz11 gs x0 h (by omega)] at hx0
    cases hx0
  set k:=h + 1 - N with hk
  have hks:k ≤ gs.length:=by omega
  have hhk:h < N + k:=by omega
  set pre:=gs.take k with hpre
  set post:=gs.drop k with hpost
  have hlpre:pre.length=k:=by simp [hpre]; omega
  have hlpost:post.length=gs.length - k:=by simp [hpost]
  have hnok: ∀ g ∈ gs,NOk g:=clean_nok N gs hcl
  have hnokpost: ∀ g ∈ post,NOk g:=fun g hg=> hnok g (List.mem_of_mem_drop hg)
  have hclpre:zz3 N pre:=exch_clean_take N k gs hcl
  have hwg: ∀ y:List Bool,zz0 gs y=zz0 post (zz0 pre y):=by
    intro y
    rw [← zz7,hpre,hpost,List.take_append_drop]
  have hwh: ∀ x:Fin N → Bool,vl gs x h=(zz0 pre (List.ofFn x)).getD h false:=by
    intro x
    show (zz0 gs (List.ofFn x)).getD h false=_
    rw [hwg,zzd _ _ _ (by rw [zz5,hyl,hlpre]; exact hhk)]

  set acc0:List Stat × List Gate:=(Exchange.startStats (N + pre.length) h,pre) with hacc0
  have hl0:acc0.1.length=N + k:=by
    rw [hacc0,exch_startStats_length,hlpre]
  set acc:=elim N post acc0 with hacc
  have hinv: ∀ x:Fin N → Bool,vl gs x h=true →
      Inv N (List.ofFn x) (zz0 gs (List.ofFn x)) acc:=by
    intro x hx
    rw [hwg,hacc]
    exact inv_elim N _ (hyl x) post _ _ (fun g hg=> (hnokpost g hg).1)
      (Exchange.inv_start N h pre _ (hyl x) (by rw [← hwh]; exact hx))
  obtain ⟨tl,htl⟩ :=Exchange.elim_prefix N post acc0
  rw [← hacc] at htl
  have hLk:acc.2.length=k + tl.length:=by rw [htl]; simp [hacc0,hlpre]
  have hclacc:zz3 N acc.2:=
    clean_elim N (List.ofFn x0) (hyl x0) post _ _ (fun g hg=> (hnokpost g hg).1)
      (Exchange.inv_start N h pre _ (hyl x0) (by rw [← hwh]; exact hx0)) hclpre

  have hsth0:acc0.1.getD h (Sum.inl false)=Sum.inl true:=by
    rw [hacc0,Exchange.startStats_getD]; simp [hlpre,hhk]
  have hsth:acc.1.getD h (Sum.inl false)=Sum.inl true:=by
    rw [hacc,elim_getD N h _ post acc0 (by omega)]; exact hsth0

  have hTk: ∀ t ∈ T,k ≤ t:=by
    intro t ht
    rcases hT t ht with hr | ⟨r,g,_,_,hrh,htr⟩
    · have:=reads_lt hcl hr; omega
    · have:=reads_lt hcl hrh; have:=reads_lt hcl htr; omega

  have hcount:=PendantHelpers.elim_count N acc0 post hnokpost (T.image fun t=> t - k) (by
    intro p hp
    obtain ⟨t,ht,rfl⟩ :=Finset.mem_image.1 hp
    have htk:=hTk t ht
    have hpt:post[t - k]? =gs[t]? :=by
      rw [hpost,List.getElem?_drop]; congr 1; omega
    rcases hT t ht with ⟨g,hg,hhg⟩ | ⟨r,g',hg',hop,hrh, ⟨g,hg,hrg⟩⟩
    · refine ⟨g,by rw [hpt]; exact hg,h,hhg, ?_,true, ?_⟩
      · have:=(hcl t g hg).lt h hhg; omega
      · rw [← hacc]; exact hsth
    · refine ⟨g,by rw [hpt]; exact hg,N + r,hrg, ?_, ?_⟩
      · have:=(hcl t g hg).lt _ hrg; omega
      · have hrk:k ≤ r:=by have:=reads_lt hcl hrh; omega
        obtain ⟨g'',hg'',hhg''⟩ :=hrh
        rw [hg'] at hg''
        cases hg''
        have hpr:post[r - k]? =some g':=by
          rw [hpost,List.getElem?_drop]
          have e:k + (r - k)=r:=by omega
          rw [e]; exact hg'
        obtain ⟨c,hc⟩ :=exch_const_reader N post acc0 hnokpost h (r - k) g' hpr hop hhg''
          (by omega) hsth0
        refine ⟨c, ?_⟩
        have e:acc0.1.length + (r - k)=N + r:=by omega
        rw [e] at hc; exact hc)
  have hcard:(T.image fun t=> t - k).card=T.card:=by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    have:=hTk a ha; have:=hTk b hb
    simp only at hab; omega
  rw [hcard, ← hacc] at hcount
  have hsize:acc.2.length + T.card ≤ gs.length:=by
    have:acc0.2.length=k:=by simp [hacc0,hlpre]
    omega

  have hwhA: ∀ x:Fin N → Bool,(zz0 acc.2 (List.ofFn x)).getD h false=vl gs x h:=by
    intro x
    rw [htl,zz7,hwh,zzd _ _ _ (by
      rw [zz5,hyl]; simp [hacc0,hlpre]; exact hhk)]
  have hval: ∀ x:Fin N → Bool,vl gs x h=true →
      (acc.1.getD o (Sum.inl false)).val (zz0 acc.2 (List.ofFn x))=F x:=by
    intro x hx
    rw [((hinv x hx).2 o).2, ← hev x]; rfl
  have hvalid:(acc.1.getD o (Sum.inl false)).Valid (N + acc.2.length):=
    ((hinv x0 hx0).2 o).1
  cases hst:acc.1.getD o (Sum.inl false) with
  | inl c=>
    cases c with
    | true=>
      exfalso
      apply hnotT
      intro x
      by_cases hx:vl gs x h=true
      · rw [← hval x hx,hst]; rfl
      · exact hcov x (by simpa using hx)
    | false=>

      refine ⟨pre ++ [⟨GateOp.not,[h]⟩],N + k, ?_, ?_, ?_⟩
      · intro p g hp
        by_cases hlt:p < pre.length
        · rw [List.getElem?_append_left hlt] at hp; exact hclpre p g hp
        · rw [List.getElem?_append_right (by omega)] at hp
          have hp0:p - pre.length=0:=by
            by_contra hne
            rw [List.getElem?_singleton,if_neg hne] at hp; cases hp
          rw [hp0,List.getElem?_singleton,if_pos rfl] at hp
          cases hp
          have hpl:p=k:=by omega
          rw [hpl]
          exact Or.inl ⟨rfl,h,by omega,rfl⟩
      · intro x
        show (zz0 (pre ++ [⟨GateOp.not,[h]⟩]) (List.ofFn x)).getD (N + k) false=_
        rw [zz7]
        have hl:(zz0 pre (List.ofFn x)).length=N + k:=by
          rw [zz5,hyl,hlpre]
        show ((zz0 pre (List.ofFn x)) ++ [GateOp.not.eval
          ([h].map fun i=> (zz0 pre (List.ofFn x)).getD i false)]).getD (N + k) false=_
        rw [zz13 _ _ _ _ hl]
        simp only [List.map_cons,List.map_nil,GateOp.eval,List.headD_cons]
        rw [← hwh]
        by_cases hx:vl gs x h=true
        · rw [hx, ← hval x hx,hst]; rfl
        · rw [hcov x (by simpa using hx)]; simpa using hx
      · simp only [List.length_append,List.length_cons,List.length_nil,hlpre]
        omega
  | inr j=>
    rw [hst] at hvalid
    have hj:j < N + acc.2.length:=hvalid
    set L:=acc.2.length with hL
    refine ⟨acc.2 ++ [⟨GateOp.not,[h]⟩, ⟨GateOp.or,[j,N + L]⟩],N + L + 1, ?_, ?_, ?_⟩
    · intro p g hp
      by_cases hlt:p < L
      · rw [List.getElem?_append_left hlt] at hp; exact hclacc p g hp
      · rw [List.getElem?_append_right (by omega)] at hp
        by_cases h0:p - L=0
        · rw [h0] at hp
          simp only [List.getElem?_cons_zero,Option.some.injEq] at hp
          subst hp
          have hpl:p=L:=by omega
          rw [hpl]
          exact Or.inl ⟨rfl,h,by omega,rfl⟩
        · by_cases h1:p - L=1
          · rw [h1] at hp
            simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,
              Option.some.injEq] at hp
            subst hp
            have hpl:p=L + 1:=by omega
            rw [hpl]
            exact Or.inr ⟨Or.inr rfl,j,N + L,by omega,by omega,rfl⟩
          · obtain ⟨d,hd⟩ : ∃ d,p - L=d + 2:= ⟨p - L - 2,by omega⟩
            rw [hd] at hp
            simp at hp
    · intro x
      show (zz0 (acc.2 ++ [⟨GateOp.not,[h]⟩, ⟨GateOp.or,[j,N + L]⟩])
        (List.ofFn x)).getD (N + L + 1) false=_
      rw [zz7]
      set W:=zz0 acc.2 (List.ofFn x) with hW
      have hl:W.length=N + L:=by rw [hW,zz5,hyl]
      set W':=W ++ [GateOp.not.eval ([h].map fun i=> W.getD i false)] with hW'
      have hl':W'.length=N + L + 1:=by simp [hW',hl]
      show (W' ++ [GateOp.or.eval ([j,N + L].map fun i=> W'.getD i false)]).getD
        (N + L + 1) false=_
      rw [zz13 _ _ _ _ hl']
      have e1:W'.getD j false=W.getD j false:=List.getD_append _ _ _ _ (by omega)
      have e2:W'.getD (N + L) false= !(W.getD h false):=by
        rw [hW',zz13 _ _ _ _ hl]; simp [GateOp.eval]
      simp only [List.map_cons,List.map_nil,GateOp.eval,List.any_cons,List.any_nil,
        id,Bool.or_false,e1,e2]
      rw [hW,hwhA]
      by_cases hx:vl gs x h=true
      · rw [hx, ← hval x hx,hst]; simp [Stat.val]
      · have hx':vl gs x h=false:=by simpa using hx
        rw [hcov x hx',hx']; simp
    · simp only [List.length_append,List.length_cons,List.length_nil]
      omega

end EdgeFn

-- Shared results from PEqualNP.MetaComplexity.Helpers.EdgeFnLift.

namespace EdgeFn

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PendantHelpers

open PendantHelpers.Readers

theorem out_lt_of_nc {N:ℕ} {F:(Fin N → Bool) → Bool} {gs:List Gate} {o:ℕ}
    (hev: ∀ x,vl gs x o=F x) (hnc: ∃ x y:Fin N → Bool,F x ≠ F y):
    o < N + gs.length:=by
  by_contra hc
  obtain ⟨x,y,hxy⟩ :=hnc
  apply hxy
  rw [← hev x, ← hev y,zz11 _ x o (by omega),zz11 _ y o (by omega)]

theorem stmtLift:StmtLift:=by
  intro N F gs o p l h g hle hnc hg hop hin hbel
  have hcl:=hle.hcl
  have hp:p < gs.length:=(List.getElem?_eq_some_iff.1 hg).1
  have hlen:=rdel_length N p l gs hp
  have ho:=out_lt_of_nc hle.hev hnc

  have hlh:l < N + p ∧ h < N + p:=by
    rcases hcl p g hg with ⟨h1,_⟩ | ⟨_,j,k,hj,hk,h2⟩
    · rw [hop] at h1; cases h1
    · rcases hin with e | e <;> rw [e] at h2 <;> simp at h2 <;> omega
  obtain ⟨hl,hh⟩ :=hlh

  have hS: ∀ x:Fin N → Bool,vl gs x h=false → vl gs x (N + p)=vl gs x l:=by
    intro x hx
    rw [zza _ hcl x p g hg,hop]
    rcases hin with e | e <;> rw [e] <;> simp [hx,GateOp.eval]
  have hro:rd N p l o < N + (gs.length - 1):=by
    unfold rd; split_ifs <;> omega
  set gs2:=rdel N p l gs ++ [⟨GateOp.or,[rd N p l o,h]⟩] with hgs2
  have hcl':=rdel_clean N p l gs hcl hp hl
  have hcl2:zz3 N gs2:=by
    intro j g' hj
    by_cases hj':j < (rdel N p l gs).length
    · rw [hgs2,List.getElem?_append_left hj'] at hj
      exact hcl' j g' hj
    · rw [hgs2,List.getElem?_append_right (by omega)] at hj
      obtain ⟨e1,e2⟩ :=List.getElem?_eq_some_iff.1 hj
      simp at e1
      have ej:j=(rdel N p l gs).length:=by omega
      subst ej
      simp at e2
      subst e2
      exact Or.inr ⟨Or.inr rfl,rd N p l o,h,by omega,by omega,rfl⟩
  have hlast:(gs2)[gs.length - 1]? =some ⟨GateOp.or,[rd N p l o,h]⟩ :=by
    rw [hgs2,List.getElem?_append_right (by omega)]
    rw [show gs.length - 1 - (rdel N p l gs).length=0 by omega]; rfl
  have hval: ∀ x:Fin N → Bool,vl gs2 x (N + (gs.length - 1))=F x:=by
    intro x
    rw [zza _ hcl2 x _ _ hlast]
    have e1:vl gs2 x (rd N p l o)=vl (rdel N p l gs) x (rd N p l o):=
      vl_append_lt _ _ x _ (by omega)
    have e2:vl gs2 x h=vl gs x h:=by
      rw [vl_append_lt _ _ x _ (by omega),zze N p l gs hcl hp hl x h hh]
    simp only [List.map,GateOp.eval,e1,e2]
    cases hx:vl gs x h
    · rw [rdel_all N p l gs hcl hp hl x (hS x hx) o,hle.hev x]; simp
    · rw [hbel x hx]; simp
  refine ⟨least_of hle hcl2 hval (by simp [hgs2]; omega), ?_⟩
  intro hnt t ht
  have hpt:=ht.lt_of_not hp hnt
  have:=tailGE_rdel_app N F gs [⟨GateOp.or,[rd N p l o,h]⟩] p l t
    (fun x:Fin N → Bool=> vl gs x h=false) hcl hp hl ht hpt hS
    (fun x hx=> hbel x (by simpa using hx)) ?_
  · simpa using this
  · intro i hi
    simp at hi
    subst hi
    refine ⟨_,by simpa using hlast,Or.inr ⟨rfl,fun x hx=> ?_⟩⟩
    rw [← hval x]; simpa using hx

end EdgeFn

-- Shared results from PEqualNP.MetaComplexity.Helpers.EdgeFnXMove.

namespace EdgeFn

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PendantHelpers

open PendantHelpers.Readers

theorem not_tailOK_and {N:ℕ} {F:(Fin N → Bool) → Bool} {gs:List Gate} {j:ℕ} {g:Gate}
    (hg:gs[j]? =some g) (hop:g.op=GateOp.and): ¬ TailOK N F gs j:=by
  rintro ⟨g0,hg0,h | ⟨h,_⟩⟩ <;>
  · rw [hg] at hg0
    cases hg0
    rw [hop] at h
    cases h

theorem vl_and_true {N:ℕ} (gs:List Gate) (hcl:zz3 N gs) (x:Fin N → Bool) (p l h:ℕ)
    (g:Gate) (hg:gs[p]? =some g) (hop:g.op=GateOp.and)
    (hin:g.inputs=[l,h] ∨ g.inputs=[h,l]) (hx:vl gs x h=true):
    vl gs x (N + p)=vl gs x l:=by
  rw [zza gs hcl x p g hg,hop]
  rcases hin with hi | hi <;> rw [hi] <;> simp [GateOp.eval,hx]

theorem stmtXMove:StmtXMove:=by
  intro N F gs o p p' l q h g g' hL hnc hpp hg hop hin hg' hop' hin' hbel
  have hcl:=hL.hcl
  have hp's:p' < gs.length:=(List.getElem?_eq_some_iff.1 hg').1
  have hl:l < N + p:=(hcl p g hg).lt l (by rcases hin with hi | hi <;> simp [hi])
  have hh:h < N + p:=(hcl p g hg).lt h (by rcases hin with hi | hi <;> simp [hi])
  have hq:q < N + p':=(hcl p' g' hg').lt q (by rcases hin' with hi | hi <;> simp [hi])
  have ho:o < N + gs.length:=by
    by_contra hc
    obtain ⟨x,y,hxy⟩ :=hnc
    apply hxy
    rw [← hL.hev x, ← hL.hev y,zz11 _ x o (by omega),zz11 _ y o (by omega)]

  have hcl1:=rdel_clean N p' q gs hcl hp's hq
  have hlen1:=rdel_length N p' q gs hp's
  have hp1:p < (rdel N p' q gs).length:=by omega
  have hg1:(rdel N p' q gs)[p]? =some g:=by rw [rdel_get_lt N p' q gs hp's p hpp,hg]

  have hcl2:=rdel_clean N p l (rdel N p' q gs) hcl1 hp1 hl
  have hlen2:=rdel_length N p l (rdel N p' q gs) hp1
  have ho2:rd N p l (rd N p' q o) < N + (rdel N p l (rdel N p' q gs)).length:=by
    unfold rd
    split_ifs <;> omega
  have hh2:h < N + (rdel N p l (rdel N p' q gs)).length:=by omega

  have hgood: ∀ x:Fin N → Bool,vl gs x h=true →
      vl (rdel N p l (rdel N p' q gs)) x (rd N p l (rd N p' q o))=F x ∧
      vl (rdel N p l (rdel N p' q gs)) x h=true:=by
    intro x hx
    have hx1:=vl_and_true gs hcl x p' q h g' hg' hop' hin' hx
    have hx2:vl (rdel N p' q gs) x (N + p)=vl (rdel N p' q gs) x l:=by
      rw [zze N p' q gs hcl hp's hq x (N + p) (by omega),
        zze N p' q gs hcl hp's hq x l (by omega)]
      exact vl_and_true gs hcl x p l h g hg hop hin hx
    refine ⟨?_, ?_⟩
    · rw [rdel_all N p l _ hcl1 hp1 hl x hx2,rdel_all N p' q gs hcl hp's hq x hx1,hL.hev x]
    · rw [zze N p l _ hcl1 hp1 hl x h hh,
        zze N p' q gs hcl hp's hq x h (by omega),hx]

  set gs2:=rdel N p l (rdel N p' q gs) with hgs2
  set o2:=rd N p l (rd N p' q o) with ho2def
  set new:List Gate:=[⟨GateOp.not,[h]⟩, ⟨GateOp.or,[o2,N + gs2.length]⟩] with hnew
  have hget0:(gs2 ++ new)[gs2.length]? =some ⟨GateOp.not,[h]⟩ :=by simp [hnew]
  have hget1:(gs2 ++ new)[gs2.length + 1]? =some ⟨GateOp.or,[o2,N + gs2.length]⟩ :=by
    simp [hnew]
  have hclA:zz3 N (gs2 ++ new):=by
    intro j g0 hj
    by_cases hj2:j < gs2.length
    · rw [List.getElem?_append_left hj2] at hj
      exact hcl2 j g0 hj
    · rw [List.getElem?_append_right (by omega)] at hj
      have hjl:j - gs2.length < 2:=by
        have:=(List.getElem?_eq_some_iff.1 hj).1
        simpa [hnew] using this
      rcases (by omega:j - gs2.length=0 ∨ j - gs2.length=1) with e | e
      · rw [e] at hj
        simp [hnew] at hj
        subst hj
        exact Or.inl ⟨rfl,h,by omega,rfl⟩
      · rw [e] at hj
        simp [hnew] at hj
        subst hj
        exact Or.inr ⟨Or.inr rfl,o2,N + gs2.length,by omega,by omega,rfl⟩
  have hvtop: ∀ x:Fin N → Bool,vl (gs2 ++ new) x (N + (gs2.length + 1))=F x:=by
    intro x
    have h0:vl (gs2 ++ new) x (N + gs2.length)= !vl gs2 x h:=by
      rw [zza _ hclA x _ _ hget0]
      simp [GateOp.eval,vl_append_lt gs2 new x h hh2]
    rw [zza _ hclA x _ _ hget1]
    simp only [GateOp.eval,List.map_cons,List.map_nil,List.any_cons,List.any_nil,id,
      Bool.or_false]
    rw [h0,vl_append_lt gs2 new x o2 ho2]
    by_cases hx:vl gs x h=true
    · obtain ⟨e1,e2⟩ :=hgood x hx
      rw [e1,e2]
      simp
    · have hF:=hbel x (by simpa using hx)
      have e2:vl gs2 x h=vl gs x h:=by
        rw [hgs2,zze N p l _ hcl1 hp1 hl x h hh,
          zze N p' q gs hcl hp's hq x h (by omega)]
      rw [hF,e2]
      simp [hx]
  have hlenA:(gs2 ++ new).length=gs.length:=by simp [hnew]; omega
  refine ⟨gs2 ++ new,N + (gs2.length + 1),
    least_of hL hclA hvtop (le_of_eq hlenA), ?_⟩
  intro t ht
  have hpt':p' + t < gs.length:=ht.lt_of_not hp's (not_tailOK_and hg' hop')
  have hF: ∀ x:Fin N → Bool, ¬ (vl gs x h=true) → F x=true:=
    fun x hx=> hbel x (by simpa using hx)
  have ht1:TailGE N F (rdel N p' q gs) t:=by
    have:=tailGE_rdel_app N F gs [] p' q t (fun x=> vl gs x h=true) hcl hp's hq ht hpt'
      (fun x hx=> vl_and_true gs hcl x p' q h g' hg' hop' hin' hx) hF
      (fun i hi=> absurd hi (by simp))
    simpa using this
  have hS2: ∀ x:Fin N → Bool,vl gs x h=true →
      vl (rdel N p' q gs) x (N + p)=vl (rdel N p' q gs) x l:=by
    intro x hx
    rw [zze N p' q gs hcl hp's hq x (N + p) (by omega),
      zze N p' q gs hcl hp's hq x l (by omega)]
    exact vl_and_true gs hcl x p l h g hg hop hin hx
  have hlen2':gs2.length=(rdel N p' q gs).length - 1:=by omega
  have:=tailGE_rdel_app N F (rdel N p' q gs) new p l t (fun x=> vl gs x h=true) hcl1 hp1 hl
    ht1 (by omega) hS2 hF (by
      intro i hi
      have hi2:i < 2:=by simpa [hnew] using hi
      rw [← hlen2']
      rcases (by omega:i=0 ∨ i=1) with rfl | rfl
      · exact ⟨_,by simpa using hget0,Or.inl rfl⟩
      · refine ⟨_,hget1,Or.inr ⟨rfl,fun x hx=> ?_⟩⟩
        rw [show N + (gs2.length + 1)=N + (gs2.length + 1) from rfl,hvtop x] at hx
        exact hx)
  simpa [hnew] using this

end EdgeFn

-- Shared results from PEqualNP.MetaComplexity.Helpers.EdgeFnAnd.

namespace EdgeFn

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PendantHelpers

open PendantHelpers.Readers

def zzc (gs:List Gate) (ph:ℕ) {N:ℕ} (y:Fin N):List Gate:=
  gs.set ph ⟨GateOp.not,[(y:ℕ)]⟩

theorem andSwap_length (gs:List Gate) (ph:ℕ) {N:ℕ} (y:Fin N):
    (zzc gs ph y).length=gs.length:=by
  simp [zzc]

theorem zz14 (gs:List Gate) (ph:ℕ) {N:ℕ} (y:Fin N) (r:ℕ) (hr:r ≠ ph):
    (zzc gs ph y)[r]? =gs[r]? :=by
  simp [zzc,Ne.symm hr]

theorem andSwap_get_eq (gs:List Gate) (ph:ℕ) {N:ℕ} (y:Fin N) (hph:ph < gs.length):
    (zzc gs ph y)[ph]? =some ⟨GateOp.not,[(y:ℕ)]⟩ :=by
  simp [zzc,hph]

theorem andSwap_clean {N:ℕ} (gs:List Gate) (ph:ℕ) (y:Fin N) (hcl:zz3 N gs)
    (hph:ph < gs.length):zz3 N (zzc gs ph y):=by
  intro r g' hr'
  by_cases hrp:r=ph
  · subst hrp
    rw [andSwap_get_eq gs r y hph] at hr'
    cases hr'
    exact Or.inl ⟨rfl,y,by omega,rfl⟩
  · rw [zz14 gs ph y r hrp] at hr'
    exact hcl r g' hr'

theorem andSwap_agree {N:ℕ} (gs:List Gate) (hcl:zz3 N gs) (p ph l:ℕ) (g:Gate)
    (y:Fin N) (hph:ph < gs.length) (hgp:gs[p]? =some g) (hop:g.op=GateOp.and)
    (hin:g.inputs=[l,N + ph] ∨ g.inputs=[N + ph,l]) (hlne:l ≠ N + ph)
    (hone: ∀ t,Reads gs t (N + ph) → t=p) (x:Fin N → Bool) (hlx:vl gs x l=false):
    ∀ w,w ≠ N + ph → vl (zzc gs ph y) x w=vl gs x w:=by
  have hcl':=andSwap_clean gs ph y hcl hph
  have hlen:=andSwap_length gs ph y
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih=>
    intro hw
    by_cases hwk:w < N
    · rw [zz8 _ x w hwk,zz8 gs x w hwk]
    · obtain ⟨r,rfl⟩ : ∃ r,w=N + r:= ⟨w - N,by omega⟩
      have hrp:r ≠ ph:=fun e=> hw (by rw [e])
      cases hr:gs[r]? with
      | none=>
        have hl:gs.length ≤ r:=List.getElem?_eq_none_iff.1 hr
        rw [zz11 _ x _ (by omega),zz11 gs x _ (by omega)]
      | some g'=>
        have hr':(zzc gs ph y)[r]? =some g':=by
          rw [zz14 gs ph y r hrp]; exact hr
        rw [zza _ hcl' x r g' hr',zza gs hcl x r g' hr]
        by_cases hrp':r=p
        · subst hrp'
          rw [hgp] at hr
          cases hr
          have hllt:l < N + r:=(hcl r g hgp).lt l (by rcases hin with h | h <;> simp [h])
          have hl':vl (zzc gs ph y) x l=false:=by rw [ih l hllt hlne]; exact hlx
          rw [hop]
          rcases hin with h | h <;> rw [h] <;> simp [GateOp.eval,hl',hlx]
        · congr 1
          apply List.map_congr_left
          intro a ha
          have hlt:=(hcl r g' hr).lt a ha
          exact ih a hlt (fun e=> hrp' (hone r ⟨g',hr,e ▸ ha⟩))

theorem andUpd_self {N:ℕ} (x:Fin N → Bool) (y:Fin N) (b:Bool):
    Function.update x y b y=b:=Function.update_self y b x

theorem and_core (n:ℕ) (F:(Fin (n + 1) → Bool) → Bool) (gs:List Gate) (o p ph l:ℕ)
    (g:Gate) (y:Fin (n + 1)) (L:Least (n + 1) F gs o) (b:Bool)
    (hnc: ∃ x x':Fin (n + 1) → Bool,
      F (Function.update x y b) ≠ F (Function.update x' y b))
    (hgp:gs[p]? =some g) (hop:g.op=GateOp.and)
    (hin:g.inputs=[l,n + 1 + ph] ∨ g.inputs=[n + 1 + ph,l]) (hlne:l ≠ n + 1 + ph)
    (hph:ph < gs.length) (hone: ∀ t,Reads gs t (n + 1 + ph) → t=p)
    (ho2:o ≠ n + 1 + ph)
    (hlx: ∀ x:Fin (n + 1) → Bool,x y=b → vl gs x l=false)
    (S:Finset ℕ) (hS: ∀ q ∈ S,RC n (zzc gs ph y) y b q):
    Drop F y b S.card gs.length:=by
  have hcl':=andSwap_clean gs ph y L.hcl hph
  have hag: ∀ x:Fin (n + 1) → Bool,
      vl (zzc gs ph y) (Function.update x y b) o=F (Function.update x y b):=by
    intro x
    rw [andSwap_agree gs L.hcl p ph l g y hph hgp hop hin hlne hone _
      (hlx _ (andUpd_self x y b)) o ho2,L.hev]
  have hnc': ∃ x x':Fin (n + 1) → Bool,
      vl (zzc gs ph y) (Function.update x y b) o
        ≠ vl (zzc gs ph y) (Function.update x' y b) o:=by
    obtain ⟨x,x',h⟩ :=hnc
    exact ⟨x,x',by rw [hag,hag]; exact h⟩
  obtain ⟨s',hs',hc⟩ :=save n (fun x=> vl (zzc gs ph y) x o) (zzc gs ph y) o hcl'
    (fun _=> rfl) y b hnc' S hS
  refine ⟨s',by rw [andSwap_length] at hs'; exact hs', ?_⟩
  have e:(fun x:Fin (n + 1) → Bool=> F (Function.update x y b))
      =fun x=> (fun x=> vl (zzc gs ph y) x o) (Function.update x y b):=by
    funext x
    exact (hag x).symm
  rw [e]
  exact hc

theorem stmtAnd:StmtAnd:=by
  intro n F gs o p ph l g y L hnc _hdep hgp hop hin hlit hph hone ho1 ho2
  have hfnc: ∃ x x':Fin (n + 1) → Bool,F x ≠ F x':=by
    obtain ⟨x,x',h⟩ :=hnc false
    exact ⟨_,_,h⟩
  have hlmem:l ∈ g.inputs:=by rcases hin with h | h <;> simp [h]
  have hhmem:n + 1 + ph ∈ g.inputs:=by rcases hin with h | h <;> simp [h]
  have hp:p < gs.length:=(List.getElem?_eq_some_iff.1 hgp).1
  have hphp:n + 1 + ph < n + 1 + p:=(L.hcl p g hgp).lt _ hhmem
  have hllt:l < n + 1 + p:=(L.hcl p g hgp).lt _ hlmem
  have hlne:l ≠ n + 1 + ph:=by
    intro e
    apply L.no_alias hfnc p hp (n + 1 + ph) hphp
    intro u
    rw [zza gs L.hcl u p g hgp,hop]
    rcases hin with h | h <;> rw [h, ← e] <;> simp [GateOp.eval]
  have hcl':=andSwap_clean gs ph y L.hcl hph
  have hgp':(zzc gs ph y)[p]? =some g:=by
    rw [zz14 gs ph y p (by omega)]; exact hgp
  obtain ⟨S,hpS,hSr⟩ :=L.live hfnc p hp ho1
  have hSr':Reads (zzc gs ph y) S (n + 1 + p):=by
    obtain ⟨g',hg',hm⟩ :=hSr
    exact ⟨g',by rw [zz14 gs ph y S (by omega)]; exact hg',hm⟩
  have hphR:Reads (zzc gs ph y) ph y:= ⟨_,andSwap_get_eq gs ph y hph,by simp⟩
  have hpR:Reads (zzc gs ph y) p l:= ⟨g,hgp',hlmem⟩
  refine ⟨fun hly=> ?_,fun hly=> ?_⟩
  ·
    subst hly
    have hlx: ∀ x:Fin (n + 1) → Bool,x y=false → vl gs x y=false:=by
      intro x hx
      rw [zz8 gs x y y.isLt]
      exact hx
    have hcp:IsC n (zzc gs ph y) y false (n + 1 + p):=
      isC_reader hcl' y p g hgp' hlmem false (Or.inr (by simp [zzf,hop]))
    have h3:=and_core n F gs o p ph y g y L false (hnc false) hgp hop hin hlne hph hone ho2 hlx
      {ph,p,S} (by
        intro q hq
        simp only [Finset.mem_insert,Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · exact zz12 false hphR
        · exact zz12 false hpR
        · exact rc_of_reads hSr' hcp)
    rwa [Finset.card_eq_three.2 ⟨ph,p,S,by omega,by omega,by omega,rfl⟩] at h3
  ·
    rcases hlit with e | ⟨pn,rfl,hpn⟩
    · exact absurd e hly
    have hpnp:pn < p:=by omega
    have hpnph:pn ≠ ph:=fun e=> hlne (by rw [e])
    have hpn':(zzc gs ph y)[pn]? =some ⟨GateOp.not,[(y:ℕ)]⟩ :=by
      rw [zz14 gs ph y pn hpnph]; exact hpn
    have hlx: ∀ x:Fin (n + 1) → Bool,x y=true → vl gs x (n + 1 + pn)=false:=by
      intro x hx
      rw [vl_not gs L.hcl x pn _ hpn (y:ℕ) rfl rfl,zz8 gs x y y.isLt]
      simp [hx]
    have hpnR:Reads (zzc gs ph y) pn y:= ⟨_,hpn',by simp⟩
    obtain ⟨c,hc⟩ :=isC_reader hcl' y pn _ hpn' (by simp) true (Or.inl rfl)
    have hc0:c=false:=by
      have h1:=st_val_const n _ hcl' y true _ c hc (fun _=> false)
      rw [vl_not _ hcl' _ pn _ hpn' (y:ℕ) rfl rfl,zz8 _ _ y y.isLt] at h1
      simp [ins] at h1
      exact h1
    subst hc0
    have hcp:IsC n (zzc gs ph y) y true (n + 1 + p):=
      const_read n _ hcl' y true p g hgp' (n + 1 + pn) hlmem (by simp [hc,zzf,hop])
    have h4:=and_core n F gs o p ph (n + 1 + pn) g y L true (hnc true) hgp hop hin hlne hph
      hone ho2 hlx {ph,pn,p,S} (by
        intro q hq
        simp only [Finset.mem_insert,Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact zz12 true hphR
        · exact zz12 true hpnR
        · exact rc_of_reads hpR ⟨false,hc⟩
        · exact rc_of_reads hSr' hcp)
    have hcard:({ph,pn,p,S}:Finset ℕ).card=4:=by
      rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_eq_three.2 ⟨pn,p,S,by omega,by omega,by omega,rfl⟩]
    rwa [hcard] at h4

end EdgeFn

-- Shared results from PEqualNP.MetaComplexity.Helpers.EdgeFnWin.

namespace EdgeFn

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PendantHelpers

open PendantHelpers.Readers

theorem vl_dfree {N:ℕ} {D:Finset (Fin N)} {gs:List Gate} {h:ℕ} (hD:DFree D gs h)
    (u u':Fin N → Bool) (hu: ∀ i,i ∉ D → u i=u' i):vl gs u h=vl gs u' h:=by
  unfold vl
  exact (zz18 u u' gs _ _ _ (agree_inputs _ _)).2.2 h (fun i hi=>
    hu i (fun hiD=> hD i hiD hi))

theorem out_ne_lit {N:ℕ} {F:(Fin N → Bool) → Bool} {gs:List Gate} {o:ℕ}
    (hcl:zz3 N gs) (hev: ∀ x:Fin N → Bool,vl gs x o=F x) (y:Fin N)
    (hnc: ∀ b:Bool, ∃ x x':Fin N → Bool,
      F (Function.update x y b) ≠ F (Function.update x' y b))
    (l:ℕ) (hl:IsLit N gs y l):o ≠ l:=by
  intro e
  subst e
  obtain ⟨x,x',hne⟩ :=hnc false
  apply hne
  rw [← hev, ← hev]
  rcases hl with e | ⟨pn,e,hpn⟩
  · rw [e,zz8 _ _ _ y.isLt,zz8 _ _ _ y.isLt]
    simp
  · rw [e,vl_not gs hcl _ pn _ hpn (y:ℕ) rfl rfl,vl_not gs hcl _ pn _ hpn (y:ℕ) rfl rfl,
      zz8 _ _ _ y.isLt,zz8 _ _ _ y.isLt]
    simp

theorem win_core {N:ℕ} {F:(Fin N → Bool) → Bool} {D:Finset (Fin N)} {gs:List Gate}
    {o p:ℕ} {g:Gate} {y:Fin N} {l h:ℕ} (H:DeepHyp F D) (hcl:zz3 N gs)
    (hev: ∀ x:Fin N → Bool,vl gs x o=F x) (hO:OneReader D gs)
    (hF:Front D gs p g y l h): ∀ x:Fin N → Bool,vl gs x h=zzf g → F x=true:=by
  obtain ⟨hp,hop,hin,hy,hl,hD⟩ :=hF
  intro x hx
  cases hFx:F x with
  | true=> rfl
  | false=>
  exfalso
  have hz:F (zeroOn D x)=false:=by
    cases e:F (zeroOn D x) with
    | false=> rfl
    | true=> rw [H.mono x e] at hFx; cases hFx
  obtain ⟨x',hx'D,_,hF0,hF1⟩ :=H.win y hy x hz
  have hagr: ∀ i,i ∉ D → x i=Function.update x' y true i:=by
    intro i hi
    have hiy:i ≠ y:=fun e=> hi (e ▸ hy)
    rw [Function.update_of_ne hiy,hx'D i hi]
  have hagr': ∀ i,i ∉ D → x i=x' i:=fun i hi=> (hx'D i hi).symm
  have hlmem:l ∈ g.inputs:=by rcases hin with e | e <;> simp [e]
  have hhmem:h ∈ g.inputs:=by rcases hin with e | e <;> simp [e]
  have hc1:vl gs x' (N + p)=zzf g:=
    vl_abs gs hcl x' p g hp hop h hhmem (by rw [← vl_dfree hD x x' hagr']; exact hx)
  have hc2:vl gs (Function.update x' y true) (N + p)=zzf g:=
    vl_abs gs hcl _ p g hp hop h hhmem (by rw [← vl_dfree hD x _ hagr]; exact hx)
  have hol:o ≠ l:=out_ne_lit hcl hev y (H.nc y hy) l hl
  have hoy:o ≠ (y:ℕ):=out_ne_lit hcl hev y (H.nc y hy) y (Or.inl rfl)
  have key:=agree_B gs hcl x' (Function.update x' y true) (fun j=> j=(y:ℕ) ∨ j=l)
    (o + 1)
    (by
      intro j hj hB
      rw [zz8 _ _ _ hj,zz8 _ _ _ hj]
      have hne:(⟨j,hj⟩ :Fin N) ≠ y:=fun e=> hB (Or.inl (by rw [← e]))
      rw [Function.update_of_ne hne])
    (by
      intro q g' hq _ hBq hBa _
      obtain ⟨a,ha,hBa⟩ :=hBa
      have hreads:Reads gs q a:= ⟨g',hq,ha⟩
      have hqp:q=p:=by
        rcases hl with el | ⟨pn,el,hpn⟩
        · have hay:a=(y:ℕ):=by
            rcases hBa with e | e
            · exact e
            · rw [e,el]
          exact hO.1 y hy q p (hay ▸ hreads) ⟨g,hp,el ▸ hlmem⟩
        · rcases hBa with e | e
          · exfalso
            have hq':=hO.1 y hy q pn (e ▸ hreads) ⟨_,hpn,by simp⟩
            apply hBq
            right
            rw [el,hq']
          · exact hO.2 y hy pn hpn q p (by rw [← el, ← e]; exact hreads)
              ⟨g,hp,el ▸ hlmem⟩
      rw [hqp,hc1,hc2])
    o (by omega) (by rintro (e | e) <;> contradiction)
  rw [hev,hev,hF0,hF1] at key
  cases key

theorem stmtWin:StmtWin:=by
  intro n F D gs o p g y l h H L hO hF
  have core:=win_core H L.hcl L.hev hO hF
  refine ⟨fun e x hx=> core x (by simp [zzf,e,hx]),
    fun e=> ⟨fun x hx=> core x (by simp [zzf,e,hx]), ?_⟩⟩
  by_contra hge
  have hlt:h < n + 1:=by omega
  have h0:=core (fun _=> false) (by rw [zz8 _ _ _ hlt]; simp [zzf,e])
  rw [H.zero] at h0
  cases h0

end EdgeFn

-- Shared results from PEqualNP.MetaComplexity.Helpers.EdgeFnTwo.

namespace EdgeFn

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PendantHelpers

open PendantHelpers.Readers

theorem vl_update_of_not_supp {N:ℕ} (gs:List Gate) (h:ℕ) (y:Fin N)
    (hy:y ∉ (zz2 gs (zz1 N)).getD h ∅) (x:Fin N → Bool) (b:Bool):
    vl gs (Function.update x y b) h=vl gs x h:=by
  have A:=zz18 (Function.update x y b) x gs _ _ _
    (agree_inputs (Function.update x y b) x)
  refine A.2.2 h ?_
  intro i hi
  have hiy:i ≠ y:=fun e=> hy (e ▸ hi)
  exact Function.update_of_ne hiy b x

theorem stmtTwo:StmtExch → StmtWin → StmtTwo:=by
  intro hEx hWin n F D gs o p g y l h hD L hOne hF hand hsec
  obtain ⟨hgp,_,hin,hyD,hlit,hfree⟩ :=hF
  have hcl:=L.hcl

  have hnc: ∃ x x':Fin (n + 1) → Bool,F x ≠ F x':=by
    obtain ⟨x,x',hx⟩ :=hD.nc y hyD false
    exact ⟨_,_,hx⟩
  obtain ⟨-,hW⟩ :=hWin n F D gs o p g y l h hD L hOne ⟨hgp,Or.inl hand,hin,hyD,hlit,hfree⟩
  obtain ⟨hcov,hhN⟩ :=hW hand

  have hT: ∀ T:Finset ℕ,(∀ t ∈ T,Reads gs t h ∨ ∃ (r:ℕ) (g:Gate),gs[r]? =some g ∧
      (g.op=GateOp.or ∨ g.op=GateOp.not) ∧ Reads gs r h ∧ Reads gs t (n + 1 + r)) →
      T.card ≤ 2:=by
    intro T hTm
    obtain ⟨gs',o',hc',he',hlen⟩ :=hEx (n + 1) F gs o h T hcl L.hev hnc hcov hTm
    have:=L.hmin gs' o' hc' he'
    omega
  have hpread:Reads gs p h:= ⟨g,hgp,by rcases hin with e | e <;> rw [e] <;> simp⟩
  obtain ⟨r,hrp,hrr⟩ :=hsec

  have hall: ∀ t,Reads gs t h → t=p ∨ t=r:=by
    intro t ht
    by_contra hne
    push_neg at hne
    have:=hT {p,r,t} (by
      intro u hu
      simp only [Finset.mem_insert,Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact Or.inl hpread
      · exact Or.inl hrr
      · exact Or.inl ht)
    rw [Finset.card_insert_of_notMem (by simp [hrp.symm,hne.1.symm]),
      Finset.card_insert_of_notMem (by simp [hne.2.symm]),Finset.card_singleton] at this
    omega
  obtain ⟨gr,hgr,hhr⟩ :=hrr
  have hrlen:r < gs.length:=(List.getElem?_eq_some_iff.1 hgr).1
  have hhlt:h < n + 1 + r:=reads_lt hcl ⟨gr,hgr,hhr⟩
  rcases hcl r gr hgr with ⟨hnot,j,_,hjin⟩ | ⟨hop,j,k,_,_,hjk⟩
  ·
    exfalso
    have hj:j=h:=by rw [hjin] at hhr; simp at hhr; exact hhr.symm
    rw [hj] at hjin
    by_cases ho:o=n + 1 + r
    ·
      have h0:F (zeroOn D (fun _=> false))=false:=by
        have:zeroOn D (fun _:Fin (n + 1)=> false)=fun _=> false:=by
          funext i; simp [zeroOn]
        rw [this]; exact hD.zero
      obtain ⟨x',_,hx'y,hFx',hFx''⟩ :=hD.win y hyD _ h0
      have e1:=L.hev x'
      have e2:=L.hev (Function.update x' y true)
      rw [ho,vl_not gs hcl _ r gr hgr h hnot hjin] at e1 e2
      rw [vl_update_of_not_supp gs h y (hfree y hyD) x' true] at e2
      have:F x'=F (Function.update x' y true):=by rw [← e1, ← e2]
      rw [this,hFx''] at hFx'
      exact Bool.noConfusion hFx'
    · obtain ⟨t,hrt,htr⟩ :=L.live hnc r hrlen ho
      have htp:t ≠ p:=by
        rintro rfl
        obtain ⟨g2,hg2,hmem⟩ :=htr
        have:=gate_eq hgp hg2 rfl
        subst this
        have hm:n + 1 + r=l ∨ n + 1 + r=h:=by
          rcases hin with e | e <;> rw [e] at hmem <;> simp at hmem <;> omega
        rcases hm with e | e
        · rcases hlit with e' | ⟨pn,e',hpn⟩
          · have:=y.isLt; omega
          · have hrpn:r=pn:=by omega
            subst hrpn
            have:=gate_eq hgr hpn rfl
            rw [this] at hjin
            simp at hjin
            have:=y.isLt; omega
        · omega
      have:=hT {p,r,t} (by
        intro u hu
        simp only [Finset.mem_insert,Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact Or.inl hpread
        · exact Or.inl ⟨gr,hgr,hhr⟩
        · exact Or.inr ⟨r,gr,hgr,Or.inr hnot, ⟨gr,hgr,hhr⟩,htr⟩)
      rw [Finset.card_insert_of_notMem (by simp [hrp.symm,htp.symm]),
        Finset.card_insert_of_notMem (by simp; omega),Finset.card_singleton] at this
      omega
  · rcases hop with hop | hop
    ·
      refine ⟨r,gr,(if j=h then k else j),hrp,hgr,hop, ?_,hall⟩
      rw [hjk] at hhr ⊢
      by_cases hjh:j=h
      · subst hjh; right; simp
      · left
        simp at hhr ⊢
        omega
    ·
      exfalso
      by_cases ho:o=n + 1 + r
      ·
        apply hnc.elim
        intro x hx
        obtain ⟨x',hxx'⟩ :=hx
        have key: ∀ z:Fin (n + 1) → Bool,F z=true:=by
          intro z
          cases hz:vl gs z h
          · exact hcov z hz
          · rw [← L.hev z,ho,zza gs hcl z r gr hgr,hop,hjk]
            rw [hjk] at hhr
            simp at hhr
            rcases hhr with e | e <;> subst e <;> simp [GateOp.eval,hz]
        exact hxx' (by rw [key x,key x'])
      · obtain ⟨t,hrt,htr⟩ :=L.live hnc r hrlen ho
        have htp:t ≠ p:=by
          rintro rfl
          obtain ⟨g2,hg2,hmem⟩ :=htr
          have:=gate_eq hgp hg2 rfl
          subst this
          have hm:n + 1 + r=l ∨ n + 1 + r=h:=by
            rcases hin with e | e <;> rw [e] at hmem <;> simp at hmem <;> omega
          rcases hm with e | e
          · rcases hlit with e' | ⟨pn,e',hpn⟩
            · have:=y.isLt; omega
            · have hrpn:r=pn:=by omega
              subst hrpn
              have:=gate_eq hgr hpn rfl
              rw [this] at hop
              exact GateOp.noConfusion hop
          · omega
        have:=hT {p,r,t} (by
          intro u hu
          simp only [Finset.mem_insert,Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact Or.inl hpread
          · exact Or.inl ⟨gr,hgr,hhr⟩
          · exact Or.inr ⟨r,gr,hgr,Or.inl hop, ⟨gr,hgr,hhr⟩,htr⟩)
        rw [Finset.card_insert_of_notMem (by simp [hrp.symm,htp.symm]),
          Finset.card_insert_of_notMem (by simp; omega),Finset.card_singleton] at this
        omega

end EdgeFn

-- Shared results from PEqualNP.MetaComplexity.Helpers.EdgeFnOfFront.

namespace EdgeFn

theorem ml_of_front (hFront:StmtFront):StmtML:=
  stmtML stmtAnd (stmtExt stmtLift stmtXMove hFront stmtWin (stmtTwo stmtExch stmtWin))

end EdgeFn

-- Shared results from PEqualNP.MetaComplexity.Helpers.EdgeFnFront.

namespace EdgeFn

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PendantHelpers

open PendantHelpers.Readers

theorem front_suppsFrom_prefix {m:ℕ} (gs:List Gate):
    ∀ L:List (Finset (Fin m)), ∃ T,zz2 gs L=L ++ T:=by
  induction gs with
  | nil=> intro L; exact ⟨[],by simp [zz2]⟩
  | cons g gs ih=>
    intro L
    obtain ⟨T,hT⟩ :=ih (L ++ [gateSupp L g])
    exact ⟨[gateSupp L g] ++ T,by
      show zz2 gs (L ++ [gateSupp L g])=_
      rw [hT,List.append_assoc]⟩

theorem front_supp_input {m:ℕ} (gs:List Gate) (i:ℕ) (hi:i < m):
    (zz2 gs (zz1 m)).getD i ∅ ={(⟨i,hi⟩ :Fin m)}:=by
  obtain ⟨T,hT⟩ :=front_suppsFrom_prefix gs (zz1 m)
  rw [hT,List.getD_append _ _ _ _ (by simp [zz1]; exact hi)]
  simp [zz1,hi]

theorem front_supp_beyond {m:ℕ} (gs:List Gate) (w:ℕ) (hw:m + gs.length ≤ w):
    (zz2 gs (zz1 m)).getD w ∅ = ∅ :=
  List.getD_eq_default _ _ (by rw [length_suppsFrom]; simp [zz1]; omega)

theorem front_supp_gate {m:ℕ} (gs:List Gate) (hcl:zz3 m gs) (p:ℕ) (g:Gate)
    (hp:gs[p]? =some g) (i:Fin m):
    i ∈ (zz2 gs (zz1 m)).getD (m + p) ∅ ↔
      ∃ a ∈ g.inputs,i ∈ (zz2 gs (zz1 m)).getD a ∅ :=by
  have hlt:=(hcl p g hp).lt
  obtain ⟨pre,post,rfl,rfl⟩ :=split_at gs p g hp
  set L0:=zz2 pre (zz1 m) with hL0
  have hl0:L0.length=m + pre.length:=by rw [hL0,length_suppsFrom]; simp [zz1]
  have e:zz2 (pre ++ g ::post) (zz1 m)
      =zz2 post (L0 ++ [gateSupp L0 g]):=by
    rw [suppsFrom_append]; rfl
  obtain ⟨T,hT⟩ :=front_suppsFrom_prefix post (L0 ++ [gateSupp L0 g])
  have full: ∀ j,j < m + pre.length →
      (zz2 (pre ++ g ::post) (zz1 m)).getD j ∅ =L0.getD j ∅ :=by
    intro j hj
    rw [e,hT,List.getD_append _ _ _ _ (by simp [hl0]; omega),zz9 _ _ _ _ (by omega)]
  have top:(zz2 (pre ++ g ::post) (zz1 m)).getD (m + pre.length) ∅
      =gateSupp L0 g:=by
    rw [e,hT,List.getD_append _ _ _ _ (by simp [hl0]), ← hl0,zzb]
  rw [top,mem_gateSupp]
  constructor
  · rintro ⟨a,ha,hia⟩
    exact ⟨a,ha,by rw [full a (hlt a ha)]; exact hia⟩
  · rintro ⟨a,ha,hia⟩
    exact ⟨a,ha,by rw [← full a (hlt a ha)]; exact hia⟩

section

variable {n:ℕ} {F:(Fin (n + 1) → Bool) → Bool} {D:Finset (Fin (n + 1))} {gs:List Gate}
  {o:ℕ}

theorem front_nlit (DH:DeepHyp F D) {y:Fin (n + 1)} (hy:y ∈ D) (c:Bool):
    ¬ ∀ u,F u=xor (u y) c:=by
  intro h
  obtain ⟨x,x',hx⟩ :=DH.nc y hy false
  apply hx
  rw [h,h]
  simp

theorem front_fnc (DH:DeepHyp F D) {y:Fin (n + 1)} (hy:y ∈ D):
    ∃ x x':Fin (n + 1) → Bool,F x ≠ F x':=by
  obtain ⟨x,x',hx⟩ :=DH.nc y hy false
  exact ⟨_,_,hx⟩

theorem front_dep (DH:DeepHyp F D) (L:Least (n + 1) F gs o) {y:Fin (n + 1)} (hy:y ∈ D):
    y ∈ (zz2 gs (zz1 (n + 1))).getD o ∅ :=by
  have hz:zeroOn D (fun _:Fin (n + 1)=> false)=fun _=> false:=by
    funext i; simp [zeroOn]
  obtain ⟨x', -, -,hF0,hF1⟩ :=DH.win y hy (fun _=> false) (by rw [hz]; exact DH.zero)
  by_contra hno
  have hag:=(zz18 (Function.update x' y true) x' gs _ _ _
    (agree_inputs _ _)).2.2 o (by
      intro k hk
      have:k ≠ y:=fun e=> hno (e ▸ hk)
      simp [Function.update_of_ne this])
  have e:F (Function.update x' y true)=F x':=by
    rw [← L.hev, ← L.hev]
    exact hag
  rw [hF0,hF1] at e
  cases e

theorem front_dlit (L:Least (n + 1) F gs o) (hfnc: ∃ x x':Fin (n + 1) → Bool,F x ≠ F x')
    (p0:ℕ) (hmin: ∀ r < p0, ∀ g,gs[r]? =some g → (g.op=GateOp.and ∨ g.op=GateOp.or) →
      ∀ i ∈ D,i ∉ (zz2 gs (zz1 (n + 1))).getD (n + 1 + r) ∅):
    ∀ w,w < n + 1 + p0 → (∃ i ∈ D,i ∈ (zz2 gs (zz1 (n + 1))).getD w ∅) →
      ∃ y ∈ D, ∃ c:Bool,(∀ u,vl gs u w=xor (u y) c) ∧
        (w=y ∨ ∃ pn,pn < p0 ∧ w=n + 1 + pn ∧ gs[pn]? =some ⟨GateOp.not,[(y:ℕ)]⟩):=by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih=>
    rintro hw ⟨i,hi,his⟩
    by_cases hwn:w < n + 1
    · rw [front_supp_input gs w hwn,Finset.mem_singleton] at his
      subst his
      exact ⟨⟨w,hwn⟩,hi,false,fun u=> by rw [zz8 gs u w hwn]; simp,Or.inl rfl⟩
    · obtain ⟨r,rfl⟩ : ∃ r,w=n + 1 + r:= ⟨w - (n + 1),by omega⟩
      cases hg:gs[r]? with
      | none=>
        have hlen:gs.length ≤ r:=List.getElem?_eq_none_iff.1 hg
        rw [front_supp_beyond gs _ (by omega)] at his
        simp at his
      | some g=>
        have hrl:r < gs.length:=(List.getElem?_eq_some_iff.1 hg).1
        rcases L.hcl r g hg with ⟨hop,j,hj,hin⟩ | ⟨hop,_⟩
        · obtain ⟨a,ha,hia⟩ :=(front_supp_gate gs L.hcl r g hg i).1 his
          rw [hin,List.mem_singleton] at ha
          subst ha
          obtain ⟨y,hy,c,hv,hs⟩ :=ih a (by omega) (by omega) ⟨i,hi,hia⟩
          rcases hs with e | ⟨pn,hpn,e,hgpn⟩
          · have hge:g= ⟨GateOp.not,[(y:ℕ)]⟩ :=by
              cases g
              simp only at hop hin
              rw [hop,hin,e]
            refine ⟨y,hy, !c,fun u=> ?_,Or.inr ⟨r,by omega,rfl,by rw [← hge]; exact hg⟩⟩
            rw [vl_not gs L.hcl u r g hg a hop hin,hv]
            cases u y <;> cases c <;> rfl
          · exfalso
            have hpl:pn < gs.length:=(List.getElem?_eq_some_iff.1 hgpn).1
            refine L.no_alias hfnc r hrl y (by have:=y.isLt; omega) (fun u=> ?_)
            rw [vl_not gs L.hcl u r g hg a hop hin,e,
              vl_not gs L.hcl u pn _ hgpn (y:ℕ) rfl rfl,zz8 gs u y y.isLt]
            simp
        · exact absurd his (hmin r (by omega) g hg hop i hi)

theorem front_out (DH:DeepHyp F D) (L:Least (n + 1) F gs o) (p:ℕ) (g:Gate)
    (hg:gs[p]? =some g) (hop:g.op=GateOp.and ∨ g.op=GateOp.or) (l:ℕ)
    (hl:l ∈ g.inputs) {y:Fin (n + 1)} (hy:y ∈ D) (c:Bool)
    (hv: ∀ u,vl gs u l=xor (u y) c):o ≠ n + 1 + p:=by
  intro e
  obtain ⟨x,x',hx⟩ :=DH.nc y hy (xor (zzf g) c)
  have hc: ∀ z:Fin (n + 1) → Bool,F (Function.update z y (xor (zzf g) c))=zzf g:=by
    intro z
    rw [← L.hev,e]
    refine vl_abs gs L.hcl _ p g hg hop l hl ?_
    rw [hv]
    simp
  exact hx (by rw [hc,hc])

theorem front_two (DH:DeepHyp F D) (L:Least (n + 1) F gs o) (OR:OneReader D gs) (p:ℕ)
    (g:Gate) (hg:gs[p]? =some g) (hop:g.op=GateOp.and ∨ g.op=GateOp.or) (j k:ℕ)
    (hin:g.inputs=[j,k]) (hj:j < n + 1 + p) (hk:k < n + 1 + p)
    (yj:Fin (n + 1)) (hyj:yj ∈ D) (cj:Bool) (hvj: ∀ u,vl gs u j=xor (u yj) cj)
    (hsj:j=yj ∨ ∃ pn,pn < p ∧ j=n + 1 + pn ∧ gs[pn]? =some ⟨GateOp.not,[(yj:ℕ)]⟩)
    (yk:Fin (n + 1)) (hyk:yk ∈ D) (ck:Bool) (hvk: ∀ u,vl gs u k=xor (u yk) ck)
    (hsk:k=yk ∨ ∃ pn,pn < p ∧ k=n + 1 + pn ∧ gs[pn]? =some ⟨GateOp.not,[(yk:ℕ)]⟩):
    False:=by
  have hfnc:=front_fnc DH hyj
  have htl:p < gs.length:=(List.getElem?_eq_some_iff.1 hg).1
  have hRj:Reads gs p j:= ⟨g,hg,by rw [hin]; simp⟩
  have hRk:Reads gs p k:= ⟨g,hg,by rw [hin]; simp⟩

  have hopnd: ∀ (w:ℕ) (v:Fin (n + 1)),v ∈ D → Reads gs p w →
      (w=v ∨ ∃ pn,pn < p ∧ w=n + 1 + pn ∧ gs[pn]? =some ⟨GateOp.not,[(v:ℕ)]⟩) →
      ∀ p' a,(a=(v:ℕ) ∨ a=w) → Reads gs p' a → n + 1 + p' ≠ w → p'=p:=by
    intro w v hv hw hs p' a ha hr hne
    rcases hs with e | ⟨r,_,er,hg'⟩
    · have ha':a=v:=by
        rcases ha with ha | ha
        · exact ha
        · rw [ha,e]
      rw [ha'] at hr
      exact OR.1 v hv p' p hr (by rw [← e]; exact hw)
    · have hrv:Reads gs r v:= ⟨_,hg',by simp⟩
      rcases ha with ha | ha
      · rw [ha] at hr
        have:=OR.1 v hv p' r hr hrv
        exact (hne (by rw [this,er])).elim
      · rw [ha,er] at hr
        rw [er] at hw
        exact OR.2 v hv r hg' p' p hr hw

  have hvjk:yj ≠ yk:=by
    intro e
    have hjk:j ≠ k:=by
      intro e'
      subst e'
      exact L.no_alias hfnc p htl j hj (fun u=> by
        rw [zza gs L.hcl u p g hg,hin]
        rcases hop with h | h <;> rw [h] <;> simp [GateOp.eval])
    rcases hsj with ej | ⟨r1,hr1,ej,hg1⟩ <;> rcases hsk with ek | ⟨r2,hr2,ek,hg2⟩
    · exact hjk (by rw [ej,ek,e])
    · have:=OR.1 yj hyj p r2 (by rw [← ej]; exact hRj) ⟨_,hg2,by rw [← e]; simp⟩
      omega
    · have:=OR.1 yk hyk p r1 (by rw [← ek]; exact hRk) ⟨_,hg1,by rw [e]; simp⟩
      omega
    · have:=OR.1 yj hyj r1 r2 ⟨_,hg1,by simp⟩ ⟨_,hg2,by rw [← e]; simp⟩
      exact hjk (by rw [ej,ek,this])

  have KC: ∀ u u':Fin (n + 1) → Bool,(∀ i,i ≠ yj → i ≠ yk → u i=u' i) →
      vl gs u (n + 1 + p)=vl gs u' (n + 1 + p) → F u=F u':=by
    intro u u' hagr hgv
    rw [← L.hev, ← L.hev]
    refine agree_B gs L.hcl u u' (fun a=> a=(yj:ℕ) ∨ a=(yk:ℕ) ∨ a=j ∨ a=k) (o + 1)
      ?_ ?_ o (by omega) ?_
    · intro a ha hBa
      have hBa': ¬ (a=(yj:ℕ) ∨ a=(yk:ℕ) ∨ a=j ∨ a=k):=hBa
      rw [zz8 gs u a ha,zz8 gs u' a ha]
      apply hagr
      · intro e
        exact hBa' (Or.inl (congrArg Fin.val e))
      · intro e
        exact hBa' (Or.inr (Or.inl (congrArg Fin.val e)))
    · intro p' g' hp' _ hB' hr _
      have hB'': ¬ (n + 1 + p'=(yj:ℕ) ∨ n + 1 + p'=(yk:ℕ) ∨ n + 1 + p'=j ∨
          n + 1 + p'=k):=hB'
      obtain ⟨a,ha,hBa⟩ :=hr
      have hBa':a=(yj:ℕ) ∨ a=(yk:ℕ) ∨ a=j ∨ a=k:=hBa
      have hR:Reads gs p' a:= ⟨g',hp',ha⟩
      have hpt:p'=p:=by
        rcases hBa' with e | e | e | e
        · exact hopnd j yj hyj hRj hsj p' a (Or.inl e) hR
            (fun e'=> hB'' (Or.inr (Or.inr (Or.inl e'))))
        · exact hopnd k yk hyk hRk hsk p' a (Or.inl e) hR
            (fun e'=> hB'' (Or.inr (Or.inr (Or.inr e'))))
        · exact hopnd j yj hyj hRj hsj p' a (Or.inr e) hR
            (fun e'=> hB'' (Or.inr (Or.inr (Or.inl e'))))
        · exact hopnd k yk hyk hRk hsk p' a (Or.inr e) hR
            (fun e'=> hB'' (Or.inr (Or.inr (Or.inr e'))))
      rw [hpt]
      exact hgv
    · intro hB
      have hB':o=(yj:ℕ) ∨ o=(yk:ℕ) ∨ o=j ∨ o=k:=hB
      rcases hB' with e | e | e | e
      · exact front_nlit DH hyj false (fun x=> by
          rw [← L.hev,e,zz8 gs x yj yj.isLt]; simp)
      · exact front_nlit DH hyk false (fun x=> by
          rw [← L.hev,e,zz8 gs x yk yk.isLt]; simp)
      · exact front_nlit DH hyj cj (fun x=> by rw [← L.hev,e,hvj])
      · exact front_nlit DH hyk ck (fun x=> by rw [← L.hev,e,hvk])
  have hag: ∀ (x:Fin (n + 1) → Bool) (a b a' b':Bool), ∀ i,i ≠ yj → i ≠ yk →
      set2 x yj a yk b i=set2 x yj a' yk b' i:=by
    intro x a b a' b' i e1 e2
    rw [set2_o x yj yk a b i e1 e2,set2_o x yj yk a' b' i e1 e2]
  have hval: ∀ (x:Fin (n + 1) → Bool) (a b:Bool),
      vl gs (set2 x yj a yk b) (n + 1 + p)=g.op.eval [xor a cj,xor b ck]:=by
    intro x a b
    rw [zza gs L.hcl _ p g hg,hin]
    simp only [List.map_cons,List.map_nil]
    rw [hvj,hvk,set2_p x hvjk,set2_q x]
  apply DH.nf yj hyj yk hyk hvjk
  rcases hop with hop | hop
  · refine ⟨!cj, !ck,fun x=> ⟨KC _ _ (hag x _ _ _ _) ?_,KC _ _ (hag x _ _ _ _) ?_⟩⟩ <;>
      rw [hval,hval,hop] <;> cases cj <;> cases ck <;> rfl
  · refine ⟨cj,ck,fun x=> ⟨KC _ _ (hag x _ _ _ _) ?_,KC _ _ (hag x _ _ _ _) ?_⟩⟩ <;>
      rw [hval,hval,hop] <;> cases cj <;> cases ck <;> rfl

end

theorem stmtFront:StmtFront:=by
  intro n F D gs o DH hD L OR
  classical
  obtain ⟨y0,hy0⟩ :=hD
  have hfnc:=front_fnc DH hy0
  by_cases hex: ∃ p g,gs[p]? =some g ∧ (g.op=GateOp.and ∨ g.op=GateOp.or) ∧
      ∃ i ∈ D,i ∈ (zz2 gs (zz1 (n + 1))).getD (n + 1 + p) ∅
  · obtain ⟨g,hg,hop,i,hi,his⟩ :=Nat.find_spec hex
    set p:=Nat.find hex with hpdef
    have hmin: ∀ r < p, ∀ g',gs[r]? =some g' → (g'.op=GateOp.and ∨ g'.op=GateOp.or) →
        ∀ i ∈ D,i ∉ (zz2 gs (zz1 (n + 1))).getD (n + 1 + r) ∅ :=
      fun r hr g' hg' hop' i hi his=> Nat.find_min hex hr ⟨g',hg',hop',i,hi,his⟩
    rcases L.hcl p g hg with ⟨hop2,_⟩ | ⟨_,j,k,hj,hk,hin⟩
    · rcases hop with h | h <;> rw [h] at hop2 <;> cases hop2
    obtain ⟨a,ha,hia⟩ :=(front_supp_gate gs L.hcl p g hg i).1 his
    rw [hin] at ha
    have hlitof: ∀ (w:ℕ) (y:Fin (n + 1)),
        (w=y ∨ ∃ pn,pn < p ∧ w=n + 1 + pn ∧ gs[pn]? =some ⟨GateOp.not,[(y:ℕ)]⟩) →
        IsLit (n + 1) gs y w:=by
      rintro w y (e | ⟨pn,_,e,hpn⟩)
      · exact Or.inl e
      · exact Or.inr ⟨pn,e,hpn⟩
    by_cases mj: ∃ i ∈ D,i ∈ (zz2 gs (zz1 (n + 1))).getD j ∅ <;>
      by_cases mk: ∃ i ∈ D,i ∈ (zz2 gs (zz1 (n + 1))).getD k ∅
    · exfalso
      obtain ⟨yj,hyj,cj,hvj,hsj⟩ :=front_dlit L hfnc p hmin j hj mj
      obtain ⟨yk,hyk,ck,hvk,hsk⟩ :=front_dlit L hfnc p hmin k hk mk
      exact front_two DH L OR p g hg hop j k hin hj hk yj hyj cj hvj hsj yk hyk ck hvk hsk
    · obtain ⟨y,hy,c,hv,hs⟩ :=front_dlit L hfnc p hmin j hj mj
      refine ⟨p,g,y,j,k, ⟨hg,hop,Or.inl hin,hy,hlitof j y hs,
        fun y' hy' hm=> mk ⟨y',hy',hm⟩⟩,
        front_out DH L p g hg hop j (by rw [hin]; simp) hy c hv⟩
    · obtain ⟨y,hy,c,hv,hs⟩ :=front_dlit L hfnc p hmin k hk mk
      refine ⟨p,g,y,k,j, ⟨hg,hop,Or.inr hin,hy,hlitof k y hs,
        fun y' hy' hm=> mj ⟨y',hy',hm⟩⟩,
        front_out DH L p g hg hop k (by rw [hin]; simp) hy c hv⟩
    · exfalso
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl
      · exact mj ⟨i,hi,hia⟩
      · exact mk ⟨i,hi,hia⟩
  · exfalso
    have hmin: ∀ r < gs.length, ∀ g',gs[r]? =some g' →
        (g'.op=GateOp.and ∨ g'.op=GateOp.or) →
        ∀ i ∈ D,i ∉ (zz2 gs (zz1 (n + 1))).getD (n + 1 + r) ∅ :=
      fun r _ g' hg' hop' i hi his=> hex ⟨r,g',hg',hop',i,hi,his⟩
    by_cases hol:o < n + 1 + gs.length
    · obtain ⟨y,hy,c,hv,_⟩ :=front_dlit L hfnc gs.length hmin o hol
        ⟨y0,hy0,front_dep DH L hy0⟩
      exact front_nlit DH hy c (fun u=> by rw [← L.hev,hv])
    · obtain ⟨x,x',hxx⟩ :=hfnc
      apply hxx
      rw [← L.hev, ← L.hev,zz11 gs x o (by omega),zz11 gs x' o (by omega)]

end EdgeFn

-- Shared results from PEqualNP.MetaComplexity.Helpers.EdgeFnFinal.

namespace EdgeFn

theorem stmtML_final:StmtML:=ml_of_front stmtFront

end EdgeFn

open PEqualNP.MetaComplexity
open EdgeFn (DeepHyp zeroOn)
open PendantHelpers.Readers (PairFunnel set2)

def baseG (x:Fin 10 → Bool):Bool:=
  (x 2 && x 3) || (x 2 && x 9) || (x 3 && x 9) || (x 4 && x 6) || (x 4 && x 7) || (x 6 && x 7) || (x 7 && x 9) || (x 8 && x 9)
def targetG (x:Fin 10 → Bool):Bool:=baseG x || (x 8 && (x 0 || x 1)) || (x 0 && x 1)
def marked:Finset (Fin 10):={0,1}
lemma baseG_zero (x:Fin 10 → Bool):baseG (zeroOn marked x)=baseG x:=by
  simp [baseG,zeroOn,marked]
lemma baseG_update0 (x:Fin 10 → Bool) (b:Bool):baseG (Function.update x 0 b)=baseG x:=by
  simp [baseG,Function.update_apply]
lemma baseG_update1 (x:Fin 10 → Bool) (b:Bool):baseG (Function.update x 1 b)=baseG x:=by
  simp [baseG,Function.update_apply]
lemma targetDeep:DeepHyp targetG marked:=by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y hy b
    simp [marked] at hy
    rcases hy with rfl | rfl <;> cases b
    all_goals refine ⟨fun _=> false,fun i=> decide (i=2 ∨ i=3), ?_⟩
    all_goals simp [targetG,baseG,Function.update_apply]
  · intro y hy z hz hne
    simp [marked] at hy hz
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
    · exact (hne rfl).elim
    · rintro ⟨a,b,h⟩
      have h0:=h (fun _=> false)
      have h1:=h (fun i=> decide (i=8))
      cases a <;> cases b <;> simp [targetG,baseG,set2,Function.update_apply] at h0 h1
    · rintro ⟨a,b,h⟩
      have h0:=h (fun _=> false)
      have h1:=h (fun i=> decide (i=8))
      cases a <;> cases b <;> simp [targetG,baseG,set2,Function.update_apply] at h0 h1
    · exact (hne rfl).elim
  · intro y hy x hx
    have hg:baseG x=false:=by
      have hz:baseG (zeroOn marked x)=false:=by simpa [targetG,zeroOn,marked] using hx
      exact (baseG_zero x).symm.trans hz
    simp [marked] at hy
    rcases hy with rfl | rfl
    · let x':=Function.update (Function.update x 0 false) 1 (Bool.not (x 8))
      refine ⟨x', ?_, ?_, ?_, ?_⟩
      · intro i hi
        simp [marked] at hi
        simp [x',Function.update_of_ne hi.1,Function.update_of_ne hi.2]
      · simp [x']
      · simp [targetG,baseG_update0,baseG_update1,x',hg]
      · cases h4:x 8 <;> simp [targetG,baseG_update0,baseG_update1,x',hg,h4]
    · let x':=Function.update (Function.update x 1 false) 0 (Bool.not (x 8))
      refine ⟨x', ?_, ?_, ?_, ?_⟩
      · intro i hi
        simp [marked] at hi
        simp [x',Function.update_of_ne hi.1,Function.update_of_ne hi.2]
      · simp [x']
      · simp [targetG,baseG_update0,baseG_update1,x',hg]
      · cases h4:x 8 <;> simp [targetG,baseG_update0,baseG_update1,x',hg,h4]
  · intro x hx
    have hg:baseG x=true:=by
      have hz:baseG (zeroOn marked x)=true:=by simpa [targetG,zeroOn,marked] using hx
      exact (baseG_zero x).symm.trans hz
    simp [targetG,hg]
  · decide


def eight (x:Fin 8 → Bool) : Bool := (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 1 && x 2) || (x 3 && x 5) || (x 3 && x 6) || (x 4 && x 7) || (x 5 && x 6)
def six (x:Fin 6 → Bool) : Bool := (x 0 && x 1) || (x 1 && x 2) || (x 0 && x 2) || (x 2 && x 3) || (x 3 && x 4) || (x 4 && x 5) || (x 3 && x 5)
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
def seven (x:Fin 7 → Bool):Bool:=six (fun i=>x i.castSucc) || x 6
def plusTwo (x:Fin 8 → Bool):Bool:=seven (fun i=>x i.castSucc) || x 7
theorem false_price (bound : ∀ t,HasCircuitSize 8 eight t → 13 ≤ t) (y:Fin 10) (hy:y=0 ∨ y=1) (s:ℕ)
    (h:HasCircuitSize 10 (fun x=>targetG (Function.update x y false)) s):13 ≤ s:= by
  let pi:Fin 10 → Fin 8:= ![7,7,1,2,5,0,6,3,4,0]
  have hr:=PendantHelpers.PermInputs.relabel_size pi _ s h
  have e:(fun x:Fin 8 → Bool=>targetG (Function.update (x ∘ pi) y false))=eight := by
    rcases hy with rfl|rfl <;> funext x <;> revert x <;> decide +kernel
  rw [e] at hr
  exact bound s hr
theorem true_price (bound : ¬ HasCircuitSize 6 six 9) (y:Fin 10) (hy:y=0 ∨ y=1) (s:ℕ)
    (h:HasCircuitSize 10 (fun x=>targetG (Function.update x y true)) s):12 ≤ s:= by
  by_contra hn
  obtain ⟨C,hf,hs,he⟩:=h
  have hh:HasCircuitSize 10 (fun x=>targetG (Function.update x y true)) 11:=⟨C,hf,by omega,he⟩
  let pi:Fin 10 → Fin 8:= ![7,7,4,5,0,0,1,2,6,3]
  have hr:=PendantHelpers.PermInputs.relabel_size pi _ 11 hh
  have e:(fun x:Fin 8 → Bool=>targetG (Function.update (x ∘ pi) y true))=plusTwo := by
    rcases hy with rfl|rfl <;> funext x <;> revert x <;> decide +kernel
  rw [e] at hr
  have u := PEqualNP.MetaComplexity.Helpers.gate_elim 7 plusTwo false 10
    ⟨fun _=>false,by decide +kernel⟩ ⟨fun _=>false,fun i=> decide (i=0 ∨ i=1),by decide +kernel⟩ hr
  have ueq:(fun x:Fin 7→Bool=>plusTwo (Fin.snoc x false))=seven := by funext x; revert x; decide +kernel
  rw [ueq] at u
  have v := PEqualNP.MetaComplexity.Helpers.gate_elim 6 seven false 9
    ⟨fun _=>false,by decide +kernel⟩ ⟨fun _=>false,fun i=> decide (i=0 ∨ i=1),by decide +kernel⟩ u
  have veq:(fun x:Fin 6→Bool=>seven (Fin.snoc x false))=six := by funext x; revert x; decide +kernel
  rw [veq] at v
  exact bound v
theorem core16 (a:∀ t,HasCircuitSize 8 eight t → 13 ≤ t) (b:¬HasCircuitSize 6 six 9) (t:ℕ)
    (h:HasCircuitSize 10 targetG t):16 ≤ t := by
  obtain ⟨y,hy,hc⟩ :=EdgeFn.stmtML_final 9 targetG marked t targetDeep (by simp [marked]) h
  have hy':y=0 ∨ y=1:=by simpa [marked] using hy
  rcases hc with ⟨s,hs,hfalse⟩ | ⟨s,hs,htrue⟩
  · have:= false_price a y hy' s hfalse; omega
  · have:= true_price b y hy' s htrue; omega
end PEqualNP.Outside.FifthCore136586
namespace PEqualNP.Outside.FifthWire136586
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers New7919 P2631
def graph (x:Fin 10→Bool):Bool:=(x 0 && x 1) || (x 0 && x 8) || (x 1 && x 8) || (x 2 && x 3) || (x 2 && x 9) || (x 3 && x 9) || (x 4 && x 6) || (x 4 && x 7) || (x 5 && x 6) || (x 5 && x 8) || (x 6 && x 7) || (x 7 && x 9) || (x 8 && x 9)
def marked (_:Bool):Fin 10:=5
def face (d:Bool) (x:Fin 10→Bool):=graph (Function.update x (marked d) false)
abbrev eight := PEqualNP.Outside.FifthCore136586.eight
abbrev six := PEqualNP.Outside.FifthCore136586.six
theorem faceFloor (a:∀ t,HasCircuitSize 8 eight t → 13 ≤ t) (b:¬HasCircuitSize 6 six 9) (d:Bool) (t:ℕ)
    (h:HasCircuitSize 10 (face d) t):16 ≤ t := by
  have eq: face d = PEqualNP.Outside.FifthCore136586.targetG :=by
    cases d <;> funext x <;> revert x <;> decide +kernel
  rw [eq] at h
  exact PEqualNP.Outside.FifthCore136586.core16 a b t h
theorem faceNonconstant (d : Bool) : ∃ x y, face d x ≠ face d y :=
 ⟨fun i => decide (i=2 ∨ i=3),fun _ => false,by cases d <;> decide +kernel⟩

theorem budget (a:∀ t,HasCircuitSize 8 eight t → 13 ≤ t) (b:¬HasCircuitSize 6 six 9)
 (C : Circuit) (F : FanInTwo C) (eval : circuitFun 10 C=graph) (d : Bool)
 (Q : Finset ℕ) (paid : ∀ k∈Q, Paid C (marked d) k) : 16+Q.card ≤ C.size := by
 have nc : ∃ x y,circuitFun 10 C (Function.update x (marked d) false)≠circuitFun 10 C (Function.update y (marked d) false) := by
  rw [eval]
  exact faceNonconstant d
 obtain ⟨t,cost,h⟩ := semanticPrice C (marked d) F nc Q paid
 rw [eval] at h
 have lo := faceFloor a b d t h
 omega

theorem twoReaders (a:∀ t,HasCircuitSize 8 eight t → 13 ≤ t) (b:¬HasCircuitSize 6 six 9)
 (C : Circuit) (F : FanInTwo C) (eval : circuitFun 10 C=graph) (d : Bool)
 (i j : ℕ) (g h : Gate) (ij : i≠j) (gi : C.gates[i]?=some g) (hj : C.gates[j]?=some h)
 (gv : (marked d).val∈eff g) (hv : (marked d).val∈eff h) : 18≤C.size := by
 have raw : Fixed C (marked d) (marked d).val := ⟨false,rawFixed C (marked d)⟩
 have pi : Paid C (marked d) i := ⟨g,gi,Or.inr ⟨_,gv,raw⟩⟩
 have pj : Paid C (marked d) j := ⟨h,hj,Or.inr ⟨_,hv,raw⟩⟩
 have lo := budget a b C F eval d {i,j} (by intro k hk; simp only [Finset.mem_insert,Finset.mem_singleton] at hk; rcases hk with rfl|rfl <;> assumption)
 simpa [ij] using lo

theorem nonOrPrice (a:∀ t,HasCircuitSize 8 eight t → 13 ≤ t) (b:¬HasCircuitSize 6 six 9)
 (C : Circuit) (lm : IsMinimalCircuit 10 C) (eval : circuitFun 10 C=graph) (d : Bool)
 (i : ℕ) (g : Gate) (gi : C.gates[i]?=some g) (gv : (marked d).val∈eff g) (op : g.op≠.or) :
 18≤C.size := by
 have nc : ∃ x y,circuitFun 10 C (Function.update x (marked d) false)≠circuitFun 10 C (Function.update y (marked d) false) := by
  rw [eval]
  exact faceNonconstant d
 have fi := readerFixed C (marked d) lm.1 gi gv op
 obtain ⟨k,s,ik,ks,ksg⟩ := fixedConsumer C (marked d) lm nc gi fi
 have pi : Paid C (marked d) i := ⟨g,gi,Or.inl fi⟩
 have pk : Paid C (marked d) k := ⟨s,ks,Or.inr ⟨_,ksg,fi⟩⟩
 have lo := budget a b C lm.1 eval d {i,k} (by intro j hj; simp only [Finset.mem_insert,Finset.mem_singleton] at hj; rcases hj with rfl|rfl <;> assumption)
 simpa [Nat.ne_of_lt ik] using lo

def board (m : ℕ) (i : Fin 10) : Bool := m.testBit i
def witness (_ b : Bool) : Fin 10 → ℕ := if b then ![65,66,68,72,272,0,64,384,256,576] else ![64,64,64,64,64,0,256,64,64,64]

theorem cert : ∀ (side b : Bool) (j : Fin 10), j≠marked side →
 let x := board (witness side b j)
 x j=b ∧ graph x≠graph (Function.update x (marked side) true) := by
 decide +kernel

theorem signal {n : ℕ} (C : Circuit) (F : FanInTwo C) (v : Fin n) (x y : Fin n → Bool)
 (eq : ∀ j, j≠v → x j=y j)
 (mask : ∀ i g, C.gates[i]?=some g → v.val∈eff g → val C x (n+i)=val C y (n+i)) :
 ∀ w, w≠v.val → val C x w=val C y w := by
 intro w
 induction w using Nat.strong_induction_on with
 | _ w ih =>
  intro ne
  by_cases raw : w<n
  · have H : (⟨w,raw⟩ : Fin n)≠v := fun e => ne (congrArg Fin.val e)
    change (W C.gates (List.ofFn x)).getD w false=(W C.gates (List.ofFn y)).getD w false
    rw [W_inp _ _ _ (by simpa using raw),W_inp _ _ _ (by simpa using raw),ofFn_getD x w raw,ofFn_getD y w raw]
    exact eq ⟨w,raw⟩ H
  by_cases last : n+C.gates.length≤w
  · change (W C.gates (List.ofFn x)).getD w false=(W C.gates (List.ofFn y)).getD w false
    rw [W_oob _ _ _ (by simpa using last),W_oob _ _ _ (by simpa using last)]
  let i := w-n
  have wi : n+i=w := by dsimp [i];omega
  have il : i<C.gates.length := by omega
  let g := C.gates[i]
  have pos : C.gates[i]?=some g := List.getElem?_eq_getElem il
  by_cases hit : v.val∈eff g
  · simpa only [wi] using mask i g pos hit
  have q := W_spec C.gates (List.ofFn x) i g pos
  have t := W_spec C.gates (List.ofFn y) i g pos
  simp only [List.length_ofFn,wi] at q t
  change (W C.gates (List.ofFn x)).getD w false=(W C.gates (List.ofFn y)).getD w false
  rw [q,t]
  apply congr_eff g (F g (List.mem_of_getElem? pos)).1 (F g (List.mem_of_getElem? pos)).2
  intro k hk
  by_cases hw : k<w
  · simp only [if_pos hw]
    apply ih k hw
    rintro rfl
    exact hit hk
  · simp [hw]

theorem another (C : Circuit) (F : FanInTwo C) (eval : circuitFun 10 C=graph)
 (side : Bool) (j : Fin 10) (diff : j≠marked side)
 (i : ℕ) (g : Gate) (gi : C.gates[i]?=some g) (gv : (marked side).val∈eff g) (gj : j.val∈eff g) :
 ∃ k h, k≠i ∧ C.gates[k]?=some h ∧ (marked side).val∈eff h := by
 classical
 by_contra! no
 let v := marked side
 have dj : v.val≠j.val := fun e => diff (Fin.ext e.symm)
 obtain r|r := gl2 g (F g (List.mem_of_getElem? gi)).1 (F g (List.mem_of_getElem? gi)).2 v.val j.val dj gv gj
 · let b : Bool := false
   let x := board (witness side b j)
   let y := Function.update x v true
   obtain ⟨xb,dis⟩ := cert side b j diff
   have yb : y j=b := by simpa [y,v,Function.update_of_ne diff] using xb
   have vx (z : Fin 10 → Bool) : val C z j.val=z j := by
    change (W C.gates (List.ofFn z)).getD j.val false=z j
    rw [W_inp _ _ _ (by simpa using j.isLt),ofFn_getD _ _ j.isLt]
   have vi : j.val < 10+i := by have := j.isLt;omega
   have atGate (z : Fin 10 → Bool) (hz : z j=b) : val C z (10+i)=b := by
    have q := W_spec C.gates (List.ofFn z) i g gi
    simp only [List.length_ofFn] at q
    change (W C.gates (List.ofFn z)).getD (10+i) false=_
    rw [q,r]
    change ((if v.val < 10+i then val C z v.val else false) && (if j.val < 10+i then val C z j.val else false))=b
    rw [if_pos vi,vx,hz]
    simp [b]
   have eq : ∀ k, k≠v → x k=y k := by intro k hk; simp [y,Function.update_of_ne hk]
   have ok : ∀ q h, C.gates[q]?=some h → v.val∈eff h → val C x (10+q)=val C y (10+q) := by
    intro q h gq hv
    by_cases qi : q=i
    · subst q;exact (atGate x xb).trans (atGate y yb).symm
    exact False.elim (no q h qi gq hv)
   have out : C.output≠v.val := by
    intro o
    let z : Fin 10 → Bool := fun u => decide (u=v)
    have h := congrFun eval z
    change (W C.gates (List.ofFn z)).getD C.output false=graph z at h
    rw [o,W_inp _ _ _ (by simpa using v.isLt),ofFn_getD z v.val v.isLt] at h
    have vz : graph z=false := by cases side <;> decide +kernel
    simp [z,vz] at h
   have h := signal C F v x y eq ok C.output out
   change circuitFun 10 C x=circuitFun 10 C y at h
   rw [eval] at h
   exact dis h
 · let b : Bool := true
   let x := board (witness side b j)
   let y := Function.update x v true
   obtain ⟨xb,dis⟩ := cert side b j diff
   have yb : y j=b := by simpa [y,v,Function.update_of_ne diff] using xb
   have vx (z : Fin 10 → Bool) : val C z j.val=z j := by
    change (W C.gates (List.ofFn z)).getD j.val false=z j
    rw [W_inp _ _ _ (by simpa using j.isLt),ofFn_getD _ _ j.isLt]
   have vi : j.val < 10+i := by have := j.isLt;omega
   have atGate (z : Fin 10 → Bool) (hz : z j=b) : val C z (10+i)=b := by
    have q := W_spec C.gates (List.ofFn z) i g gi
    simp only [List.length_ofFn] at q
    change (W C.gates (List.ofFn z)).getD (10+i) false=_
    rw [q,r]
    change ((if v.val < 10+i then val C z v.val else false) || (if j.val < 10+i then val C z j.val else false))=b
    rw [if_pos vi,vx,hz]
    simp [b]
   have eq : ∀ k, k≠v → x k=y k := by intro k hk; simp [y,Function.update_of_ne hk]
   have ok : ∀ q h, C.gates[q]?=some h → v.val∈eff h → val C x (10+q)=val C y (10+q) := by
    intro q h gq hv
    by_cases qi : q=i
    · subst q;exact (atGate x xb).trans (atGate y yb).symm
    exact False.elim (no q h qi gq hv)
   have out : C.output≠v.val := by
    intro o
    let z : Fin 10 → Bool := fun u => decide (u=v)
    have h := congrFun eval z
    change (W C.gates (List.ofFn z)).getD C.output false=graph z at h
    rw [o,W_inp _ _ _ (by simpa using v.isLt),ofFn_getD z v.val v.isLt] at h
    have vz : graph z=false := by cases side <;> decide +kernel
    simp [z,vz] at h
   have h := signal C F v x y eq ok C.output out
   change circuitFun 10 C x=circuitFun 10 C y at h
   rw [eval] at h
   exact dis h
theorem uniquePort (a:∀ t,HasCircuitSize 8 eight t → 13 ≤ t) (b:¬HasCircuitSize 6 six 9)
    (C:Circuit) (lm:IsMinimalCircuit 10 C) (ok:circuitFun 10 C=graph) (cap:C.size≤17) :
    ∃ (i:ℕ) (g:Gate), C.gates[i]?=some g ∧ 5∈eff g ∧ g.op=.or ∧
        (∀ (k:ℕ) (h:Gate),C.gates[k]?=some h → 5∈eff h → k=i) ∧
        (∀ j:Fin 10,j ≠ 5 → j.val ∉ eff g) := by
  have present:∃ (i:ℕ) (g:Gate), C.gates[i]?=some g ∧ 5∈eff g := by
    by_contra! no
    let x:Fin 10→Bool := fun j=>decide (j=6)
    let y:Fin 10→Bool := Function.update x 5 true
    have agree:∀ j,j≠(5:Fin 10) → x j=y j := by intro j h; simp [y,Function.update_of_ne h]
    have out:C.output≠5 := by
      intro e
      let z:Fin 10→Bool:=fun j=>decide (j=5)
      have h:=congrFun ok z
      change (W C.gates (List.ofFn z)).getD C.output false=graph z at h
      rw [e,W_inp _ _ _ (by simp),ofFn_getD z 5 (by decide)] at h
      exact (by decide +kernel : z 5≠graph z) h
    have bad:=signal C lm.1 (5:Fin 10) x y agree (fun i g pg hv=>(no i g pg hv).elim) C.output out
    change circuitFun 10 C x=circuitFun 10 C y at bad
    rw [ok] at bad
    exact (by decide +kernel : graph x≠graph y) bad
  obtain ⟨i,g,pg,gv⟩:=present
  have sole (k:ℕ) (h:Gate) (pr:C.gates[k]?=some h) (v:5∈eff h): k=i := by
    by_contra ne
    have:=twoReaders a b C lm.1 ok false k i h g ne pr pg v gv
    omega
  have op:g.op=.or := by by_contra ne; have:=nonOrPrice a b C lm ok false i g pg gv ne; omega
  refine ⟨i,g,pg,gv,op,sole,?_⟩
  intro j ne hj
  obtain ⟨k,h,ki,pk,kh⟩:= another C lm.1 ok false j ne i g pg gv hj
  exact ki (sole k h pk kh)
end PEqualNP.Outside.FifthWire136586
