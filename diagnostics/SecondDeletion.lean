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

namespace PEqualNP.Outside.Grant136814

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
def targetG (x : Fin 10 → Bool) : Bool := (x 0 && x 3) || (x 0 && x 4) || (x 1 && x 3) || (x 1 && x 9) || (x 2 && x 5) || (x 2 && x 9) || (x 3 && x 6) || (x 4 && x 5) || (x 4 && x 7) || (x 5 && x 6) || (x 6 && x 8) || (x 7 && x 8) || (x 7 && x 9) || (x 8 && x 9)

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
open PendantHelpers PendantHelpers.Readers

def core (x : Fin 9 → Bool) : Bool := (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) x
def first (C : Circuit) (i : Fin 9) : Prop :=
  (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y i)) ∨
  (∃ j : Fin 9, i<j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y i && y j)) ∨
  (∃ j : Fin 9, i<j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y i || y j))
theorem coreNC : ∃ x y, core x≠core y :=
  ⟨fun _=>false,fun _=>true,by decide +kernel⟩
theorem nonRaw : ∀ i : Fin 9, ∃ y : Fin 9 → Bool, y i≠core y := by decide +kernel
theorem firstOnLeast {gs : List Gate} {o : Nat} (L : Least 9 core gs o) :
    ∃ i : Fin 9, first ⟨gs,o⟩ i := by
  have pos : 0<gs.length := by
    by_contra! hz
    have e : gs=[] := List.length_eq_zero_iff.mp (by omega)
    subst gs
    by_cases small : o<9
    · obtain ⟨y,hy⟩ := nonRaw ⟨o,small⟩
      exact hy ((zz8 [] y o small).symm.trans (L.hev y))
    · have h := L.hev (fun _=>true)
      have past := zz11 [] (fun _ : Fin 9=>true) o (by simp; omega)
      rw [past] at h
      exact (by decide +kernel : false ≠ core (fun _=>true)) h
  let g := gs[0]
  have hg : gs[0]?=some g := List.getElem?_eq_getElem pos
  rcases L.hcl 0 g hg with ⟨hop,j,hj,inps⟩ | ⟨hop,j,k,hj,hk,inps⟩
  · have j9 : j<9 := by omega
    refine ⟨⟨j,j9⟩,Or.inl ?_⟩
    intro y
    change vl gs y (9+0) = _
    rw [zza gs L.hcl y 0 g hg,hop,inps]
    simp [GateOp.eval,zz8 gs y j j9]
  · have j9 : j<9 := by omega
    have k9 : k<9 := by omega
    have calcGate (y : Fin 9 → Bool) : vl gs y (9+0) = g.op.eval [y ⟨j,j9⟩,y ⟨k,k9⟩] := by
      rw [zza gs L.hcl y 0 g hg,inps]
      simp only [List.map_cons,List.map_nil,zz8 gs y j j9,zz8 gs y k k9]
    have ne : j≠k := by
      rintro rfl
      apply L.no_alias coreNC 0 pos j (by omega)
      intro y
      rw [calcGate,zz8 gs y j j9]
      rcases hop with h|h <;> simp [h,GateOp.eval]
    rcases Nat.lt_or_gt_of_ne ne with jk|kj
    · refine ⟨⟨j,j9⟩,?_⟩
      rcases hop with h|h
      · refine Or.inr (Or.inl ⟨⟨k,k9⟩,jk,?_⟩)
        intro y
        change vl gs y (9+0) = _
        rw [calcGate,h]
        simp [GateOp.eval]
      · refine Or.inr (Or.inr ⟨⟨k,k9⟩,jk,?_⟩)
        intro y
        change vl gs y (9+0) = _
        rw [calcGate,h]
        simp [GateOp.eval]
    · refine ⟨⟨k,k9⟩,?_⟩
      rcases hop with h|h
      · refine Or.inr (Or.inl ⟨⟨j,j9⟩,kj,?_⟩)
        intro y
        change vl gs y (9+0) = _
        rw [calcGate,h]
        simp [GateOp.eval,Bool.and_comm]
      · refine Or.inr (Or.inr ⟨⟨j,j9⟩,kj,?_⟩)
        intro y
        change vl gs y (9+0) = _
        rw [calcGate,h]
        simp [GateOp.eval,Bool.or_comm]

theorem combined
    (h17327 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → ((∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y 1)) ∨ (∃ j : Fin 9, (1 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 1 && y j)) ∨ (∃ j : Fin 9, (1 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 1 || y j))) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size))
    (h17329 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → ((∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y 2)) ∨ (∃ j : Fin 9, (2 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 2 && y j)) ∨ (∃ j : Fin 9, (2 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 2 || y j))) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
    (h17331 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → ((∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y 3)) ∨ (∃ j : Fin 9, (3 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 3 && y j)) ∨ (∃ j : Fin 9, (3 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 3 || y j))) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
    (h17333 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → ((∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y 4)) ∨ (∃ j : Fin 9, (4 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 4 && y j)) ∨ (∃ j : Fin 9, (4 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 4 || y j))) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size))
    (h17335 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → ((∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y 5)) ∨ (∃ j : Fin 9, (5 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 5 && y j)) ∨ (∃ j : Fin 9, (5 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 5 || y j))) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
    (h17337 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → ((∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y 6)) ∨ (∃ j : Fin 9, (6 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 6 && y j)) ∨ (∃ j : Fin 9, (6 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 6 || y j))) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size))
    (h17339 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → ((∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y 7)) ∨ (∃ j : Fin 9, (7 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 7 && y j)) ∨ (∃ j : Fin 9, (7 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 7 || y j))) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
    (h17341 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → ((∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y 8)) ∨ (∃ j : Fin 9, (8 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 8 && y j)) ∨ (∃ j : Fin 9, (8 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 8 || y j))) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
    (h18290 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y 0)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
    (h18298 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 && y 1)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
    (h18300 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 && y 2)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
    (h18302 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 && y 3)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
    (h18304 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 && y 4)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
    (h18306 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 && y 5)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
    (h18308 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 && y 6)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
    (h18310 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 && y 7)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
    (h18312 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 && y 8)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
    (h18314 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 || y 1)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
    (h18316 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 || y 2)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
    (h18318 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 || y 3)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
    (h18320 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 || y 4)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
    (h18322 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 || y 5)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
    (h18324 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 || y 6)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
    (h18326 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 || y 7)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
    (h18328 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 || y 8)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
    (h18375 : ((∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y 0)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size) → (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 && y 1)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size) → (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 && y 2)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size) → (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 && y 3)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size) → (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 && y 4)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size) → (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 && y 5)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size) → (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 && y 6)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size) → (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 && y 7)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size) → (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 && y 8)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size) → (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 || y 1)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size) → (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 || y 2)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size) → (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 || y 3)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size) → (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 || y 4)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size) → (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 || y 5)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size) → (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 || y 6)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size) → (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 || y 7)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size) → (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 || y 8)) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size) → (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → ((∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y 0)) ∨ (∃ j : Fin 9, (0 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 && y j)) ∨ (∃ j : Fin 9, (0 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 0 || y j))) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size))) :
    ∀ t, HasCircuitSize 10 (fun x=>targetG (Function.update x 2 false)) t → 16≤t := by
  have h0 := h18375 h18290 h18298 h18300 h18302 h18304 h18306 h18308 h18310 h18312 h18314 h18316 h18318 h18320 h18322 h18324 h18326 h18328
  intro t hc
  let pi : Fin 10 → Fin 9 := ![2,3,0,6,7,4,0,1,5,8]
  have h := PendantHelpers.PermInputs.relabel_size pi _ t hc
  have eq : (fun y : Fin 9 → Bool=>targetG (Function.update (y ∘ pi) 2 false))=core := by
    funext y
    exact (by decide +kernel : ∀ u : Fin 9 → Bool, targetG (Function.update (u ∘ pi) 2 false)=core u) y
  change HasCircuitSize 9 (fun y : Fin 9 → Bool=>targetG (Function.update (y ∘ pi) 2 false)) t at h
  rw [eq] at h
  obtain ⟨gs,o,L,small⟩ := exists_least 9 core t coreNC h
  obtain ⟨i,atFirst⟩ := firstOnLeast L
  let C : Circuit := ⟨gs,o⟩
  have fan : FanInTwo C := fun g hg => (clean_nok 9 gs L.hcl g hg).1
  have ev : circuitFun 9 C=core := funext L.hev
  have floor : 16≤C.size := by
    fin_cases i
    · exact h0 C fan atFirst ev
    · exact h17327 C fan atFirst ev
    · exact h17329 C fan atFirst ev
    · exact h17331 C fan atFirst ev
    · exact h17333 C fan atFirst ev
    · exact h17335 C fan atFirst ev
    · exact h17337 C fan atFirst ev
    · exact h17339 C fan atFirst ev
    · exact h17341 C fan atFirst ev
  change 16≤gs.length at floor
  omega
end PEqualNP.Outside.Grant136814
