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

namespace PEqualNP.Outside.Leaf136904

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

end
end PendantHelpers.Readers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PendantHelpers PendantHelpers.Readers
def face (x : Fin 9 → Bool) := (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)
def wire (C : Circuit) (x : Fin 9 → Bool) : Bool := (C.wires (List.ofFn x)).getD 9 false
def First (C : Circuit) (i : Fin 9) : Prop :=
 (∀ y, wire C y = !(y i)) ∨
 (∃ j : Fin 9, i < j ∧ ∀ y, wire C y = (y i && y j)) ∨
 (∃ j : Fin 9, i < j ∧ ∀ y, wire C y = (y i || y j))
def Leaf (i : Fin 9) := ∀ C : Circuit, FanInTwo C → First C i → circuitFun 9 C = face → 16 ≤ C.size
theorem no_raw (i : Fin 9) : ∃ x : Fin 9 → Bool, face x ≠ x i :=
 ⟨fun j => decide (j=i), by fin_cases i <;> decide⟩
theorem nc : ∃ x y : Fin 9 → Bool, face x ≠ face y := ⟨fun _ => false,fun _ => true,by decide⟩
theorem combine (rows : ∀ i, Leaf i) {s : ℕ} (h : HasCircuitSize 9 face s) : 16 ≤ s := by
 obtain ⟨gs,o,L,size⟩ := exists_least 9 face s nc h
 let C : Circuit := ⟨gs,o⟩
 have fan : FanInTwo C := fun g hg => (clean_nok 9 gs L.1 g hg).1
 have eq : circuitFun 9 C = face := funext L.2.1
 have pos : 0 < gs.length := by
  by_contra! hn
  have empty : gs=[] := List.length_eq_zero_iff.mp (by omega)
  subst gs
  by_cases ho : o<9
  · obtain ⟨x,ne⟩ := no_raw ⟨o,ho⟩
    exact ne ((L.2.1 x).symm.trans (zz8 [] x o ho))
  · obtain ⟨x,y,ne⟩ := nc
    exact ne (by rw [←L.2.1 x,←L.2.1 y,zz11 [] x o (by simpa using Nat.le_of_not_gt ho),zz11 [] y o (by simpa using Nat.le_of_not_gt ho)])
 let g := gs[0]'pos
 have elem : gs[0]? = some g := List.getElem?_eq_getElem pos
 have current (y : Fin 9 → Bool) : wire C y = g.op.eval (g.inputs.map (vl gs y)) :=
  zza gs L.1 y 0 g elem
 have fin (i : Fin 9) (hi : First C i) : 16 ≤ s := by
  have a := rows i C fan hi eq
  exact a.trans size
 rcases L.1 0 g elem with ⟨op,j,hj,ins⟩ | ⟨op,j,k,hj,hk,ins⟩
 · apply fin ⟨j,hj⟩
   left; intro y
   simp [current y,op,ins,GateOp.eval,zz8 gs y j hj]
 · let a : Fin 9 := ⟨j,hj⟩
   let b : Fin 9 := ⟨k,hk⟩
   have ops : (∀ y, wire C y = (y a && y b)) ∨ (∀ y, wire C y = (y a || y b)) := by
    rcases op with u | u
    · left; intro y; simp [current y,u,ins,GateOp.eval,zz8 gs y j hj,zz8 gs y k hk,a,b]
    · right; intro y; simp [current y,u,ins,GateOp.eval,zz8 gs y j hj,zz8 gs y k hk,a,b]
   rcases lt_trichotomy a b with lt | same | gt
   · rcases ops with ands | ors
     · exact fin a (Or.inr (Or.inl ⟨b,lt,ands⟩))
     · exact fin a (Or.inr (Or.inr ⟨b,lt,ors⟩))
   · exfalso
     apply L.no_alias nc 0 pos j hj
     intro y
     change wire C y = vl gs y j
     rw [zz8 gs y j hj]
     rcases ops with u | u <;> simpa [←same,a] using u y
   · rcases ops with ands | ors
     · exact fin b (Or.inr (Or.inl ⟨a,gt,fun y => (ands y).trans (Bool.and_comm _ _)⟩))
     · exact fin b (Or.inr (Or.inr ⟨a,gt,fun y => (ors y).trans (Bool.or_comm _ _)⟩))
theorem nine (h0 : Leaf 0)
    (p1 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → ((∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y 1)) ∨ (∃ j : Fin 9, (1 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 1 && y j)) ∨ (∃ j : Fin 9, (1 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 1 || y j))) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size))
    (p2 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → ((∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y 2)) ∨ (∃ j : Fin 9, (2 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 2 && y j)) ∨ (∃ j : Fin 9, (2 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 2 || y j))) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
    (p3 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → ((∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y 3)) ∨ (∃ j : Fin 9, (3 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 3 && y j)) ∨ (∃ j : Fin 9, (3 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 3 || y j))) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
    (p4 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → ((∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y 4)) ∨ (∃ j : Fin 9, (4 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 4 && y j)) ∨ (∃ j : Fin 9, (4 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 4 || y j))) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size))
    (p5 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → ((∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y 5)) ∨ (∃ j : Fin 9, (5 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 5 && y j)) ∨ (∃ j : Fin 9, (5 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 5 || y j))) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
    (p6 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → ((∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y 6)) ∨ (∃ j : Fin 9, (6 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 6 && y j)) ∨ (∃ j : Fin 9, (6 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 6 || y j))) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size))
    (p7 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → ((∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y 7)) ∨ (∃ j : Fin 9, (7 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 7 && y j)) ∨ (∃ j : Fin 9, (7 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 7 || y j))) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
    (p8 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → ((∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y 8)) ∨ (∃ j : Fin 9, (8 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 8 && y j)) ∨ (∃ j : Fin 9, (8 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 8 || y j))) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
    {s : ℕ} (h : HasCircuitSize 9 face s) : 16 ≤ s := by
 apply combine _ h
 intro i
 fin_cases i
 · exact h0
 · exact p1
 · exact p2
 · exact p3
 · exact p4
 · exact p5
 · exact p6
 · exact p7
 · exact p8
theorem allLeaves (merge : ((∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y 0)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size) → (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 && y 1)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size) → (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 && y 2)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size) → (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 && y 3)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size) → (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 && y 4)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size) → (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 && y 5)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size) → (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 && y 6)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size) → (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 && y 7)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size) → (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 && y 8)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size) → (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 || y 1)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size) → (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 || y 2)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size) → (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 || y 3)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size) → (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 || y 4)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size) → (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 || y 5)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size) → (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 || y 6)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size) → (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 || y 7)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size) → (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 || y 8)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size) → (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → ((∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y 0)) ∨ (∃ j : Fin 9, (0 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 && y j)) ∨ (∃ j : Fin 9, (0 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 || y j))) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)))
(z18290 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y 0)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
(z18298 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 && y 1)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
(z18300 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 && y 2)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
(z18302 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 && y 3)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
(z18304 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 && y 4)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
(z18306 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 && y 5)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
(z18308 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 && y 6)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
(z18310 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 && y 7)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
(z18312 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 && y 8)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
(z18314 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 || y 1)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
(z18316 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 || y 2)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
(z18318 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 || y 3)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
(z18320 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 || y 4)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
(z18322 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 || y 5)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
(z18324 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 || y 6)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
(z18326 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 || y 7)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
(z18328 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 || y 8)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
(z17327 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → ((∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y 1)) ∨ (∃ j : Fin 9, (1 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 1 && y j)) ∨ (∃ j : Fin 9, (1 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 1 || y j))) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size))
(z17329 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → ((∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y 2)) ∨ (∃ j : Fin 9, (2 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 2 && y j)) ∨ (∃ j : Fin 9, (2 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 2 || y j))) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
(z17331 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → ((∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y 3)) ∨ (∃ j : Fin 9, (3 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 3 && y j)) ∨ (∃ j : Fin 9, (3 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 3 || y j))) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
(z17333 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → ((∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y 4)) ∨ (∃ j : Fin 9, (4 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 4 && y j)) ∨ (∃ j : Fin 9, (4 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 4 || y j))) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size))
(z17335 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → ((∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y 5)) ∨ (∃ j : Fin 9, (5 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 5 && y j)) ∨ (∃ j : Fin 9, (5 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 5 || y j))) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
(z17337 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → ((∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y 6)) ∨ (∃ j : Fin 9, (6 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 6 && y j)) ∨ (∃ j : Fin 9, (6 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 6 || y j))) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size))
(z17339 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → ((∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y 7)) ∨ (∃ j : Fin 9, (7 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 7 && y j)) ∨ (∃ j : Fin 9, (7 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 7 || y j))) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
(z17341 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → ((∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y 8)) ∨ (∃ j : Fin 9, (8 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 8 && y j)) ∨ (∃ j : Fin 9, (8 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 8 || y j))) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
 {s : ℕ} (h : HasCircuitSize 9 face s) : 16 ≤ s := by
 apply nine _ z17327 z17329 z17331 z17333 z17335 z17337 z17339 z17341 h
 apply merge
 exact ⟨z18290,z18298,z18300,z18302,z18304,z18306,z18308,z18310,z18312,z18314,z18316,z18318,z18320,z18322,z18324,z18326,z18328⟩
end PEqualNP.Outside.Leaf136904
namespace PEqualNP.Outside.Control136904
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def graph (x : Fin 10 → Bool) : Bool := (x 0 && x 5) || (x 0 && x 9) || (x 1 && x 4) || (x 1 && x 9) || (x 2 && x 3) || (x 2 && x 9) || (x 3 && x 4) || (x 3 && x 5) || (x 4 && x 7) || (x 5 && x 6) || (x 6 && x 7) || (x 6 && x 8) || (x 7 && x 8) || (x 8 && x 9)
def star : Circuit := ⟨[⟨.or,[5,9]⟩,⟨.and,[0,10]⟩,⟨.or,[4,9]⟩,⟨.and,[1,12]⟩,⟨.or,[2,4]⟩,⟨.or,[14,5]⟩,⟨.and,[3,15]⟩,⟨.or,[5,7]⟩,⟨.or,[17,8]⟩,⟨.and,[6,18]⟩,⟨.or,[4,8]⟩,⟨.and,[7,20]⟩,⟨.or,[2,8]⟩,⟨.and,[9,22]⟩,⟨.or,[11,13]⟩,⟨.or,[24,16]⟩,⟨.or,[25,19]⟩,⟨.or,[26,21]⟩,⟨.or,[27,23]⟩], 28⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem upper : HasCircuitSize 10 graph 19 := by
 refine ⟨star,?_,by decide,?_⟩
 · intro g hg
   simp only [star,List.mem_cons,List.not_mem_nil,or_false] at hg
   rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals first | exact ⟨Or.inl rfl, by decide⟩ | exact ⟨Or.inr (Or.inl rfl), by decide⟩
 · exact (by decide +kernel : ∀ x : Fin 10 → Bool, star.eval (List.ofFn x) = graph x)
end PEqualNP.Outside.Control136904

namespace PEqualNP.Outside.Reader136904
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity P2631 New7919 PEqualNP.Outside.Control136904
def marked (side : Bool) : Fin 10 := if side then 1 else 0
def coord (side : Bool) : Fin 10 → Fin 9 := if side then ![4,0,2,6,3,0,5,8,1,7] else ![0,4,2,6,0,3,8,5,1,7]

def flat (side : Bool) (x : Fin 10 → Bool) := graph (Function.update x (marked side) false)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem flat_eq (side : Bool) (x : Fin 9 → Bool) : flat side (x ∘ coord side) = PEqualNP.Outside.Leaf136904.face x := by
  have h : ∀ (b : Bool) (y : Fin 9 → Bool), flat b (y ∘ coord b) = PEqualNP.Outside.Leaf136904.face y := by decide +kernel
  exact h side x
abbrev Nine := ∀ t, HasCircuitSize 9 PEqualNP.Outside.Leaf136904.face t → 16 ≤ t
theorem faceFloor (coreFloor : Nine) (d : Bool) (t : ℕ)
    (hs : HasCircuitSize 10 (flat d) t) : 16 ≤ t := by
  have h := Helpers.PermInputs.relabel_size (coord d) (flat d) t hs
  have eq : (fun x : Fin 9 → Bool => flat d (x ∘ coord d)) = PEqualNP.Outside.Leaf136904.face := funext (flat_eq d)
  rw [eq] at h
  exact coreFloor t h
theorem faceNonconstant (d : Bool) : ∃ x y, flat d x ≠ flat d y :=
  ⟨fun _ => false,fun _ => true,by cases d <;> decide⟩
theorem budget (coreFloor : Nine)
 (C : Circuit) (F : FanInTwo C) (eval : circuitFun 10 C=graph) (d : Bool)
 (Q : Finset ℕ) (paid : ∀ k∈Q, Paid C (marked d) k) : 16+Q.card ≤ C.size := by
 have nc : ∃ x y,circuitFun 10 C (Function.update x (marked d) false)≠circuitFun 10 C (Function.update y (marked d) false) := by
  rw [eval]
  exact faceNonconstant d
 obtain ⟨t,cost,h⟩ := semanticPrice C (marked d) F nc Q paid
 rw [eval] at h
 have lo := faceFloor coreFloor d t h
 omega

theorem twoReaders (coreFloor : Nine)
 (C : Circuit) (F : FanInTwo C) (eval : circuitFun 10 C=graph) (d : Bool)
 (i j : ℕ) (g h : Gate) (ij : i≠j) (gi : C.gates[i]?=some g) (hj : C.gates[j]?=some h)
 (gv : (marked d).val∈eff g) (hv : (marked d).val∈eff h) : 18≤C.size := by
 have raw : Fixed C (marked d) (marked d).val := ⟨false,rawFixed C (marked d)⟩
 have pi : Paid C (marked d) i := ⟨g,gi,Or.inr ⟨_,gv,raw⟩⟩
 have pj : Paid C (marked d) j := ⟨h,hj,Or.inr ⟨_,hv,raw⟩⟩
 have lo := budget coreFloor C F eval d {i,j} (by intro k hk; simp only [Finset.mem_insert,Finset.mem_singleton] at hk; rcases hk with rfl|rfl <;> assumption)
 simpa [ij] using lo

theorem nonOrPrice (coreFloor : Nine)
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
 have lo := budget coreFloor C lm.1 eval d {i,k} (by intro j hj; simp only [Finset.mem_insert,Finset.mem_singleton] at hj; rcases hj with rfl|rfl <;> assumption)
 simpa [Nat.ne_of_lt ik] using lo

theorem mixed19 (coreFloor : Nine)
 (C : Circuit) (lm : IsMinimalCircuit 10 C) (eval : circuitFun 10 C=graph) (d : Bool)
 (i j : ℕ) (g h : Gate) (ij : i≠j) (gi : C.gates[i]?=some g) (hj : C.gates[j]?=some h)
 (gv : (marked d).val∈eff g) (hv : (marked d).val∈eff h) (op : g.op≠.or) : 19≤C.size := by
 have nc : ∃ x y,circuitFun 10 C (Function.update x (marked d) false)≠circuitFun 10 C (Function.update y (marked d) false) := by
  rw [eval]
  exact faceNonconstant d
 obtain ⟨x,y,diff⟩ := nc
 have nonconst : ∃ x y, circuitFun 10 C x ≠ circuitFun 10 C y := ⟨_,_,diff⟩
 have hmin (t : ℕ) : HasCircuitSize 10 (circuitFun 10 C) t → C.size≤t := by
  rintro ⟨D,fan,cost,eq⟩
  exact (lm.2 D fan (funext eq)).trans cost
 have nc' : ∃ x y,circuitFun 10 C (Function.update x (marked d) false)≠circuitFun 10 C (Function.update y (marked d) false) := ⟨_,_,diff⟩
 have fi := readerFixed C (marked d) lm.1 gi gv op
 obtain ⟨k,s,ik,ks,ksg⟩ := fixedConsumer C (marked d) lm nc' gi fi
 have kj : k≠j := by
  rintro rfl
  have sv : (marked d).val∈eff s := by rw [Option.some.inj (ks.symm.trans hj)];exact hv
  exact no_recombine (circuitFun 10 C) C (marked d) lm.1 (fun _ => rfl) hmin nonconst i k g s gi ks op gv ksg sv
 have pi : Paid C (marked d) i := ⟨g,gi,Or.inl fi⟩
 have pj : Paid C (marked d) j := ⟨h,hj,Or.inr ⟨_,hv,⟨false,rawFixed C (marked d)⟩⟩⟩
 have pk : Paid C (marked d) k := ⟨s,ks,Or.inr ⟨_,ksg,fi⟩⟩
 have lo := budget coreFloor C lm.1 eval d {i,j,k} (by intro u hu; simp only [Finset.mem_insert,Finset.mem_singleton] at hu; rcases hu with rfl|rfl|rfl <;> assumption)
 simpa [ij,kj.symm,Nat.ne_of_lt ik] using lo


theorem three_phys (h : Nine) (C : Circuit) (fan : FanInTwo C)
    (eval : circuitFun 10 C = graph) (d : Bool) (A : Finset ℕ)
    (read : ∀ i ∈ A, ∃ g, C.gates[i]? = some g ∧ (marked d).val ∈ eff g)
    (count : 3 ≤ A.card) : 19 ≤ C.size := by
  have raw : Fixed C (marked d) (marked d).val := ⟨false,rawFixed C (marked d)⟩
  have paid (i) (hi : i ∈ A) : Paid C (marked d) i := by
    obtain ⟨g,hg,hr⟩ := read i hi
    exact ⟨g,hg,Or.inr ⟨_,hr,raw⟩⟩
  have cost := budget h C fan eval d A paid
  omega

def pi0 : Fin 10 → Fin 10 := ![9,4,2,6,0,3,8,5,1,7]
def order0 (x : Fin 10→Bool) := graph (x ∘ pi0)
def low0 (x : Fin 9→Bool) := order0 (Fin.snoc x false)
theorem all17 (h9 : Nine) {t : ℕ} (h : HasCircuitSize 10 graph t) : 17 ≤ t := by
 by_contra! small
 obtain ⟨C,fan,sz,eq⟩ := h
 have sm : HasCircuitSize 10 graph 16 := ⟨C,fan,by omega,eq⟩
 have renamed := Helpers.PermInputs.relabel_size pi0 graph 16 sm
 have need : ∃ x : Fin 10 → Bool, order0 (Function.update x (Fin.last 9) (!x (Fin.last 9))) ≠ order0 x :=
  ⟨fun j=>decide (j=3),by decide +kernel⟩
 have live0 : ∃ x y : Fin 9 → Bool, order0 (Fin.snoc x false) ≠ order0 (Fin.snoc y false) :=
  ⟨fun _=>false,fun _=>true,by decide +kernel⟩
 have h15 : HasCircuitSize 9 low0 15 := Helpers.gate_elim 9 order0 false 15 need live0 renamed
 have he : low0=PEqualNP.Outside.Leaf136904.face := by
  funext x
  exact (by decide +kernel : ∀ y : Fin 9→Bool,low0 y=PEqualNP.Outside.Leaf136904.face y) x
 rw [he] at h15
 have := h9 15 h15
 omega

end PEqualNP.Outside.Reader136904
