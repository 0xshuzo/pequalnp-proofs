import PEqualNP.Outside.L_meta_9752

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

/-! ## Supports -/

theorem suppsFrom_append {n : ℕ} (pre post : List Gate) (L : List (Finset (Fin n))) :
    suppsFrom (pre ++ post) L = suppsFrom post (suppsFrom pre L) := by
  simp [suppsFrom, List.foldl_append]

theorem length_suppsFrom {n : ℕ} (gs : List Gate) : ∀ L : List (Finset (Fin n)),
    (suppsFrom gs L).length = L.length + gs.length := by
  induction gs with
  | nil => intro L; rfl
  | cons g gs ih =>
    intro L
    have h : suppsFrom (g :: gs) L = suppsFrom gs (L ++ [gateSupp L g]) := rfl
    rw [h, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- If no gate reads a wire of the set `D`, no wire outside `D` gets the last input in its
support. -/
theorem supp_noreadD (n : ℕ) (D : ℕ → Prop) (gs : List Gate) :
    ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, ∀ a ∈ g.inputs, ¬ D a) → (∀ j : ℕ, ¬ D j → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, ¬ D j → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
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
      exact h a (hno g List.mem_cons_self a ha) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

/-! ## Two gates saved -/

/-- If the output wire has the last input in its support and its status is never a constant,
then for some value of the last input the pass emits two gates fewer than it reads. -/
theorem two_saved (n : ℕ) (gs : List Gate) (hnok : ∀ g ∈ gs, NOk g) (o : ℕ)
    (hdep : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅)
    (hout : ∀ b c, (elim n gs (initStats n b, [])).1.getD o (Stat.const false) ≠ Stat.const c) :
    ∃ b, (elim n gs (initStats n b, [])).2.length + 2 ≤ gs.length := by
  have hon : o ≠ n := by
    intro e
    apply hout false false
    rw [e, elim_getD n n _ gs _ (by simp [initStats])]
    exact initStats_last n false
  by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
  swap
  · exfalso
    push Not at hread
    exact supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) o hon hdep
  obtain ⟨g, hg, hng⟩ := hread
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hg
  have hgn : NOk g := hnok g hg
  have hpren : ∀ g' ∈ pre, NOk g' := fun g' h => hnok g' (List.mem_append_left _ h)
  have hpostn : ∀ g' ∈ post, NOk g' :=
    fun g' h => hnok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hsplit : ∀ b, elim n (pre ++ g :: post) (initStats n b, [])
      = elim n post (elimStep n (elim n pre (initStats n b, [])) g) :=
    fun b => by rw [elim_append, elim_cons]
  have hAn : ∀ b, (elim n pre (initStats n b, [])).1.getD n (Stat.const false) = Stat.const b := by
    intro b
    rw [elim_getD n n _ pre _ (by simp [initStats])]
    exact initStats_last n b
  have hAl : ∀ b, (elim n pre (initStats n b, [])).1.length = n + 1 + pre.length := by
    intro b
    rw [elim_fst_len]
    simp [initStats]
  have hA2 : ∀ b, (elim n pre (initStats n b, [])).2.length ≤ 0 + pre.length :=
    fun b => elim_len n pre (initStats n b, [])
  have hB2 := fun b => elimStep_none n (elim n pre (initStats n b, [])) g hgn n hng b (hAn b)
  have hBl : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.length
      = n + 1 + pre.length + 1 := by
    intro b
    simp [elimStep, hAl b]
  have hBn : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.getD n (Stat.const false)
      = Stat.const b := by
    intro b
    show ((elim n pre (initStats n b, [])).1 ++ [_]).getD n _ = _
    rw [getD_snoc_ne _ _ _ _ (by rw [hAl b]; omega)]
    exact hAn b
  have hF := fun b => elim_len n post (elimStep n (elim n pre (initStats n b, [])) g)
  have hlen : (pre ++ g :: post).length = pre.length + post.length + 1 := by
    simp only [List.length_append, List.length_cons]; omega
  by_cases h1 : ∃ g' ∈ pre, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 : (elim n pre (initStats n false, [])).2.length + 1 ≤ 0 + pre.length :=
      elim_len_lt n n pre (initStats n false, []) hpren (by simp [initStats])
        ⟨false, initStats_last n false⟩ h1
    have := hF false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  by_cases h2 : ∃ g' ∈ post, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 := elim_len_lt n n post (elimStep n (elim n pre (initStats n false, [])) g) hpostn
      (by rw [hBl]; omega) ⟨false, hBn false⟩ h2
    have := hA2 false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  obtain ⟨c, hc⟩ := elimStep_const n (elim n pre (initStats n (fixBit g), [])) g hgn n hng
    (hAn (fixBit g))
  rw [hAl (fixBit g)] at hc
  refine ⟨fixBit g, ?_⟩
  by_cases h3 : ∃ g' ∈ post, (n + 1 + pre.length) ∈ g'.inputs
  · have a1 := elim_len_lt n (n + 1 + pre.length) post
      (elimStep n (elim n pre (initStats n (fixBit g), [])) g) hpostn
      (by rw [hBl]; omega) ⟨c, hc⟩ h3
    have := hA2 (fixBit g)
    have := hB2 (fixBit g)
    rw [hsplit, hlen]
    omega
  · exfalso
    have hom : o ≠ n + 1 + pre.length := by
      intro e
      apply hout (fixBit g) c
      rw [hsplit, e, elim_getD n _ _ post _ (by rw [hBl]; omega)]
      exact hc
    push Not at h1 h2 h3
    have hs : suppsFrom (pre ++ g :: post) (inputSupps (n + 1))
        = suppsFrom post (suppsFrom pre (inputSupps (n + 1))
          ++ [gateSupp (suppsFrom pre (inputSupps (n + 1))) g]) := by
      rw [suppsFrom_append]; rfl
    rw [hs] at hdep
    have hL := supp_noread n pre (inputSupps (n + 1)) h1 (inputSupps_noread n)
    have hLl : (suppsFrom pre (inputSupps (n + 1))).length = n + 1 + pre.length := by
      rw [length_suppsFrom]
      simp [inputSupps]
    refine supp_noreadD n (fun j => j = n ∨ j = n + 1 + pre.length) post _ ?_ ?_ o
      (by simp [hon, hom]) hdep
    · intro g' hg' a ha hD
      rcases hD with rfl | rfl
      · exact h2 g' hg' ha
      · exact h3 g' hg' ha
    · intro j hj
      have hj' : j ≠ n ∧ j ≠ n + 1 + pre.length := by
        constructor
        · exact fun e => hj (Or.inl e)
        · exact fun e => hj (Or.inr e)
      rw [getD_snoc_ne _ _ _ _ (by rw [hLl]; exact hj'.2)]
      exact hL j hj'.1

/-- Gate elimination saving two gates: if `f` depends on its last input and stays non-constant
whichever value that input is fixed to, then for some value `b` the restriction has a circuit
with two gates fewer. -/
theorem gate_elim_two (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∀ b : Bool, ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hl : gs.length = C.gates.length := by simp [hgs]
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
      ((elim n gs (initStats n b, [])).1.getD C.output (Stat.const false)).val
        (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y)) = f (Fin.snoc y b) := by
    intro b y
    rw [((hinv b y).2 C.output).2, hevg]
  have hout : ∀ b c,
      (elim n gs (initStats n b, [])).1.getD C.output (Stat.const false) ≠ Stat.const c := by
    intro b c hst
    obtain ⟨y, y', hne⟩ := hnc b
    apply hne
    rw [← hval b y, ← hval b y', hst]; rfl
  have hsupp : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD C.output ∅ := by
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
  obtain ⟨b, hb⟩ := two_saved n gs hnok C.output hsupp hout
  cases hst : (elim n gs (initStats n b, [])).1.getD C.output (Stat.const false) with
  | const c => exact absurd hst (hout b c)
  | wire j =>
    refine ⟨b, (elim n gs (initStats n b, [])).2.length, by omega,
      ⟨(elim n gs (initStats n b, [])).2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval b y
    rw [hst] at this
    exact this

/-! ## Parity -/

/-- Parity of `n` bits: the number of true bits is odd. -/
def par (n : ℕ) (x : Fin n → Bool) : Bool :=
  decide ((Finset.univ.filter fun i : Fin n => x i = true).card % 2 = 1)

theorem par_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    par (n + 1) (Fin.snoc y b) = xor (par n y) b := by
  unfold par
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  generalize (∑ i : Fin n, if y i = true then 1 else 0) = S
  have h := Nat.mod_two_eq_zero_or_one S
  cases b <;> rcases h with h | h <;> simp [Nat.add_mod, h]

/-- Parity or its complement on `n + 1` inputs needs `2 n` gates. -/
theorem par_lower : ∀ (n : ℕ) (c : Bool) (s : ℕ),
    HasCircuitSize (n + 1) (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) c) s →
      2 * n ≤ s := by
  intro n
  induction n with
  | zero => intro c s _; omega
  | succ n ih =>
    intro c s h
    have hdep : ∃ x : Fin (n + 1 + 1) → Bool,
        (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c)
          (Function.update x (Fin.last (n + 1)) (!x (Fin.last (n + 1))))
        ≠ (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c) x := by
      refine ⟨Fin.snoc (fun _ => false) false, ?_⟩
      simp only [Fin.snoc_last, Fin.update_snoc_last, par_snoc]
      simp
    have hnc : ∀ b : Bool, ∃ y y' : Fin (n + 1) → Bool,
        (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c) (Fin.snoc y b)
        ≠ (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c) (Fin.snoc y' b) := by
      intro b
      refine ⟨Fin.snoc (fun _ => false) false, Fin.snoc (fun _ => false) true, ?_⟩
      simp only [par_snoc]
      simp
    obtain ⟨b, s', hs, h'⟩ := gate_elim_two (n + 1) _ s hdep hnc h
    have e : (fun y : Fin (n + 1) → Bool =>
          (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c) (Fin.snoc y b))
        = fun y : Fin (n + 1) → Bool => xor (par (n + 1) y) (xor b c) := by
      funext y
      show xor (par (n + 1 + 1) (Fin.snoc y b)) c = _
      rw [par_snoc]
      cases par (n + 1) y <;> cases b <;> cases c <;> rfl
    rw [e] at h'
    have := ih _ _ h'
    omega

/-- Parity of `n` inputs needs at least `2 (n - 1)` gates. -/
theorem parity_lower : ∀ (n s : ℕ),
    HasCircuitSize n (fun x : Fin n → Bool =>
      decide ((Finset.univ.filter fun i : Fin n => x i = true).card % 2 = 1)) s →
    2 * (n - 1) ≤ s := by
  intro n s h
  cases n with
  | zero => omega
  | succ n =>
    have e : (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false)
        = fun x : Fin (n + 1) → Bool =>
          decide ((Finset.univ.filter fun i : Fin (n + 1) => x i = true).card % 2 = 1) := by
      funext x
      simp [par]
    have h' : HasCircuitSize (n + 1)
        (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false) s := by
      rw [e]; exact h
    have := par_lower n false s h'
    omega

end PEqualNP.MetaComplexity.Helpers


/-!
# Parity needs `3 (n - 1)` gates

Helper for `L-meta-025`. The pass of `Elim.lean` is run from other starting statuses: with no
input fixed it only cleans a circuit (every emitted gate is a NOT of one earlier wire or an
AND or OR of two earlier wires), and with input `i` fixed to `b` it restricts the circuit.

In a clean circuit the first gate `g0` reads only inputs. Let `x` be one of them. Three gates
disappear when `x` is fixed to a suitable constant. Some gate `g2` other than `g0` reads `x` or
`g0`, because the output depends on `x`. If `g2` becomes a constant for a suitable value of
`x`, a third gate reads `x`, `g0` or `g2`. Otherwise `g2` reads `g0` and not `x`, and then
either another gate reads `x`, or `g0` is the only reader of `x`. In the last case `g0` reads
`x` only (then its value can be set either way, which makes `g2` a constant) or `g0` reads a
second input `y`, and fixing `y` to the absorbing constant makes the circuit independent of
`x`, which parity does not allow.
-/

namespace PEqualNP.MetaComplexity.Helpers

open PEqualNP.CircuitLowerBounds

/-! ## Clean circuits -/

/-- A gate of a clean circuit, where `m` wires exist before it: a NOT of one earlier wire, or
an AND or OR of two earlier wires. -/
def CleanGate (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

/-- A clean list of gates on `m` inputs. -/
def CleanL (m : ℕ) (gs : List Gate) : Prop :=
  ∀ (p : ℕ) (g : Gate), gs[p]? = some g → CleanGate (m + p) g

theorem CleanGate.nok {m : ℕ} {g : Gate} (h : CleanGate m g) : NOk g := by
  rcases h with ⟨h1, j, _, h2⟩ | ⟨h1 | h1, j, k, _, _, h2⟩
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

theorem CleanGate.lt {m : ℕ} {g : Gate} (h : CleanGate m g) : ∀ a ∈ g.inputs, a < m := by
  intro a ha
  rcases h with ⟨_, j, hj, h2⟩ | ⟨_, j, k, hj, hk, h2⟩
  · rw [h2] at ha
    simp at ha
    subst ha; exact hj
  · rw [h2] at ha
    simp at ha
    rcases ha with rfl | rfl
    · exact hj
    · exact hk

theorem clean_nok (m : ℕ) (gs : List Gate) (h : CleanL m gs) : ∀ g ∈ gs, NOk g := by
  intro g hg
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hg
  exact (h p g hp).nok

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat) (hv : ∀ s ∈ ins, s.Valid m) :
    ∀ g ∈ (simplify op m ins).1, CleanGate m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    refine Or.inr ⟨Or.inl rfl, _, _, ?_, ?_, rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    refine Or.inr ⟨Or.inr rfl, _, _, ?_, ?_, rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    refine Or.inl ⟨rfl, _, ?_, rfl⟩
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

/-- The pass emits a clean list of gates. -/
theorem clean_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro w acc _ _ h; exact h
  | cons g gs ih =>
    intro w acc hok hinv hcl
    have hinv' : Inv n y (wiresFrom [g] w) (elimStep n acc g) :=
      inv_elim n y hy [g] w acc (fun g' hg' => hok g' (by simp at hg'; simp [hg'])) hinv
    refine ih _ (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg')) hinv' ?_
    intro p g' hp
    have hp' : (acc.2 ++ (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)[p]? = some g' := hp
    by_cases hlt : p < acc.2.length
    · rw [List.getElem?_append_left hlt] at hp'
      exact hcl p g' hp'
    · rw [List.getElem?_append_right (by omega)] at hp'
      obtain ⟨h0, hmem⟩ := toList_getElem? _ _ _ hp'
      have hpl : p = acc.2.length := by omega
      rw [hpl]
      exact simplify_clean _ _ _ (fun s hs => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        exact (hinv.2 a).1) g' hmem

/-- A clean circuit with at most `s` gates computes `f`. -/
def HasClean (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ (gs : List Gate) (o : ℕ), CleanL n gs ∧ gs.length ≤ s ∧
    ∀ x : Fin n → Bool, (wiresFrom gs (List.ofFn x)).getD o false = f x

/-- The statuses at the start when no input is fixed. -/
def idStats (n : ℕ) : List Stat := List.ofFn (fun i : Fin n => Stat.wire i)

theorem inv_id (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (idStats n, []) := by
  refine ⟨by simp [idStats], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [idStats, hlt, Stat.Valid, Stat.val, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [idStats]; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

/-- A circuit for a non-constant function can be cleaned without growing. -/
theorem clean_of (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) : HasClean n f s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  have hok : ∀ g ∈ C.gates, Ok g := ok
  set acc := elim n C.gates (idStats n, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ hok (inv_id n y)
  have hval : ∀ y : Fin n → Bool,
      (acc.1.getD C.output (Stat.const false)).val (wiresFrom acc.2 (List.ofFn y)) = f y := by
    intro y
    rw [((hinv y).2 C.output).2, ← hev y]; rfl
  cases hst : acc.1.getD C.output (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | wire j =>
    refine ⟨acc.2, j, ?_, ?_, ?_⟩
    · exact clean_elim n (List.ofFn fun _ : Fin n => false) (by simp) C.gates _ _ hok
        (inv_id n _) (by intro p g hp; simp at hp)
    · have := elim_len n C.gates (idStats n, [])
      rw [← hacc] at this
      simp only [List.length_nil, zero_add] at this
      omega
    · intro y
      have := hval y
      rw [hst] at this
      exact this

/-! ## Fixing input `i` -/

theorem getD_ofFn {α : Type} (m : ℕ) (F : Fin m → α) (d : α) (j : Fin m) :
    (List.ofFn F).getD j d = F j := by
  simp

/-- The statuses at the start when input `i` is fixed to `b`: the other inputs are the new
input wires, in order. -/
def statAt (n : ℕ) (i : Fin (n + 1)) (b : Bool) : List Stat :=
  List.ofFn (Fin.insertNth i (Stat.const b) (fun k : Fin n => Stat.wire k) : Fin (n + 1) → Stat)

theorem statAt_length (n : ℕ) (i : Fin (n + 1)) (b : Bool) : (statAt n i b).length = n + 1 := by
  simp [statAt]

theorem statAt_at (n : ℕ) (i : Fin (n + 1)) (b : Bool) :
    (statAt n i b).getD i (Stat.const false) = Stat.const b := by
  rw [statAt, getD_ofFn, Fin.insertNth_apply_same]

theorem statAt_above (n : ℕ) (i : Fin (n + 1)) (b : Bool) (k : Fin n) :
    (statAt n i b).getD (i.succAbove k) (Stat.const false) = Stat.wire k := by
  rw [statAt, getD_ofFn, Fin.insertNth_apply_succAbove]

theorem inv_at (n : ℕ) (i : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn (Fin.insertNth i b y : Fin (n + 1) → Bool))
      (statAt n i b, []) := by
  refine ⟨by simp [statAt], ?_⟩
  have key : ∀ j : Fin (n + 1),
      ((statAt n i b).getD j (Stat.const false)).Valid (n + 0) ∧
      ((statAt n i b).getD j (Stat.const false)).val (List.ofFn y)
        = (List.ofFn (Fin.insertNth i b y : Fin (n + 1) → Bool)).getD j false := by
    intro j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
    · rw [statAt_at, getD_ofFn, Fin.insertNth_apply_same]
      exact ⟨trivial, rfl⟩
    · rw [statAt_above, getD_ofFn, Fin.insertNth_apply_succAbove]
      refine ⟨?_, ?_⟩
      · show (k : ℕ) < n + 0
        have := k.isLt
        omega
      · show (List.ofFn y).getD k false = y k
        exact getD_ofFn n y false k
  intro j
  by_cases hlt : j < n + 1
  · exact key ⟨j, hlt⟩
  · show ((statAt n i b).getD j (Stat.const false)).Valid (n + 0) ∧
      ((statAt n i b).getD j (Stat.const false)).val (List.ofFn y)
        = (List.ofFn (Fin.insertNth i b y : Fin (n + 1) → Bool)).getD j false
    rw [List.getD_eq_default _ _ (by rw [statAt_length]; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

/-- The final status of old wire `a` when input `i` is fixed to `b`. -/
def stF (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (a : ℕ) : Stat :=
  (elim n gs (statAt n i b, [])).1.getD a (Stat.const false)

theorem stF_self (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) :
    stF n gs i b i = Stat.const b := by
  show (elim n gs (statAt n i b, [])).1.getD i (Stat.const false) = _
  rw [elim_getD n i _ gs _ (by
    show (i : ℕ) < (statAt n i b).length
    rw [statAt_length]; exact i.isLt)]
  exact statAt_at n i b

/-! ## The pass, position by position -/

theorem split_at {α : Type} : ∀ (l : List α) (p : ℕ) (g : α), l[p]? = some g →
    ∃ pre post, l = pre ++ g :: post ∧ pre.length = p := by
  intro l
  induction l with
  | nil => intro p g h; simp at h
  | cons x l ih =>
    intro p g h
    cases p with
    | zero =>
      simp at h
      subst h
      exact ⟨[], l, rfl, rfl⟩
    | succ p =>
      simp at h
      obtain ⟨pre, post, rfl, rfl⟩ := ih p g h
      exact ⟨x :: pre, post, rfl, rfl⟩

theorem elim_split_getD (n : ℕ) (pre : List Gate) (g : Gate) (post : List Gate)
    (acc : List Stat × List Gate) (a : ℕ) (d : Stat) (h : a ≤ acc.1.length + pre.length) :
    (elim n (pre ++ g :: post) acc).1.getD a d = (elimStep n (elim n pre acc) g).1.getD a d := by
  rw [elim_append, elim_cons, elim_getD n a d post _ (by
    show a < ((elim n pre acc).1 ++ [_]).length
    rw [List.length_append, elim_fst_len, List.length_singleton]; omega)]

theorem elim_split_getD_lt (n : ℕ) (pre : List Gate) (g : Gate) (post : List Gate)
    (acc : List Stat × List Gate) (a : ℕ) (d : Stat) (h : a < acc.1.length + pre.length) :
    (elim n (pre ++ g :: post) acc).1.getD a d = (elim n pre acc).1.getD a d := by
  rw [elim_split_getD n pre g post acc a d (le_of_lt h)]
  show ((elim n pre acc).1 ++ [_]).getD a d = _
  exact getD_snoc_ne _ _ _ _ (by rw [elim_fst_len]; omega)

/-- A gate that reads an earlier wire whose final status is the absorbing constant of the gate
has a constant final status. -/
theorem const_of_read (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) (p : ℕ) (g : Gate)
    (hp : gs[p]? = some g) (hg : NOk g) (a : ℕ) (ha : a ∈ g.inputs)
    (hlt : a < acc.1.length + p)
    (hc : (elim n gs acc).1.getD a (Stat.const false) = Stat.const (fixBit g)) :
    ∃ c, (elim n gs acc).1.getD (acc.1.length + p) (Stat.const false) = Stat.const c := by
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hp
  rw [elim_split_getD_lt n pre g post acc a _ hlt] at hc
  obtain ⟨c, hc'⟩ := elimStep_const n (elim n pre acc) g hg a ha hc
  refine ⟨c, ?_⟩
  rw [elim_split_getD n pre g post acc _ _ (le_refl _)]
  rw [elim_fst_len] at hc'
  exact hc'

/-- Every position of `S` holds a gate that reads an earlier wire of constant final status: the
pass emits at least `|S|` gates fewer than it reads. -/
theorem elim_count (n : ℕ) (acc : List Stat × List Gate) : ∀ gs : List Gate,
    (∀ g ∈ gs, NOk g) → ∀ S : Finset ℕ,
    (∀ p ∈ S, ∃ g, gs[p]? = some g ∧ ∃ a ∈ g.inputs, a < acc.1.length + p ∧
        ∃ c, (elim n gs acc).1.getD a (Stat.const false) = Stat.const c) →
      (elim n gs acc).2.length + S.card ≤ acc.2.length + gs.length := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ S hS
    have hE : S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨g, hg, _⟩ := hS p hp
      simp at hg
    subst hE
    simp [elim]
  | append_singleton gs g ih =>
    intro hok S hS
    have hstep : elim n (gs ++ [g]) acc = elimStep n (elim n gs acc) g := by
      rw [elim_append]; rfl
    have hpre : ∀ (a : ℕ) (d : Stat), a < acc.1.length + gs.length →
        (elim n (gs ++ [g]) acc).1.getD a d = (elim n gs acc).1.getD a d :=
      fun a d h => elim_split_getD_lt n gs g [] acc a d h
    have hok' : ∀ g' ∈ gs, NOk g' := fun g' h => hok g' (List.mem_append_left _ h)
    have ih' := ih hok' (S.erase gs.length) (by
      intro p hp
      obtain ⟨hne, hpS⟩ := Finset.mem_erase.1 hp
      obtain ⟨g', hg', a, ha, hlt, c, hc⟩ := hS p hpS
      have hpl : p < gs.length := by
        obtain ⟨h1, _⟩ := List.getElem?_eq_some_iff.1 hg'
        rw [List.length_append, List.length_singleton] at h1
        omega
      rw [List.getElem?_append_left hpl] at hg'
      rw [hpre a _ (by omega)] at hc
      exact ⟨g', hg', a, ha, hlt, c, hc⟩)
    rw [hstep, List.length_append, List.length_singleton]
    by_cases hin : gs.length ∈ S
    · obtain ⟨g', hg', a, ha, hlt, c, hc⟩ := hS _ hin
      have hgg : g' = g := by
        rw [List.getElem?_concat_length] at hg'
        exact (Option.some.inj hg').symm
      subst hgg
      rw [hpre a _ hlt] at hc
      have h2 := elimStep_none n (elim n gs acc) g' (hok g' (by simp)) a ha c hc
      have hcard := Finset.card_erase_of_mem hin
      have hpos : 1 ≤ S.card := Finset.card_pos.2 ⟨_, hin⟩
      omega
    · have h2 : (elimStep n (elim n gs acc) g).2.length ≤ (elim n gs acc).2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + (elim n gs acc).2.length)
          (g.inputs.map fun i => (elim n gs acc).1.getD i (Stat.const false))).1
        omega
      rw [Finset.erase_eq_of_notMem hin] at ih'
      omega

/-! ## Readers -/

/-- `B` is a set of wires containing input `i`. If every gate outside `B` reads no wire of `B`,
no wire outside `B` has `i` in its support. -/
theorem supp_B (m : ℕ) (i : Fin m) (B : ℕ → Prop) (hi : B i) : ∀ gs : List Gate,
    (∀ p g, gs[p]? = some g → ¬ B (m + p) → ∀ a ∈ g.inputs, ¬ B a) →
    ∀ j, ¬ B j → i ∉ (suppsFrom gs (inputSupps m)).getD j ∅ := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ j hj
    show i ∉ (inputSupps m).getD j ∅
    by_cases hlt : j < m
    · rw [inputSupps_getD m j hlt, Finset.mem_singleton]
      intro e
      apply hj
      have e' : (i : ℕ) = j := congrArg Fin.val e
      rw [← e']; exact hi
    · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp
  | append_singleton gs g ih =>
    intro h j hj
    have ih' := ih (fun p g' hp => h p g' (by
      obtain ⟨hpl, _⟩ := List.getElem?_eq_some_iff.1 hp
      rw [List.getElem?_append_left hpl]; exact hp))
    have hs : suppsFrom (gs ++ [g]) (inputSupps m) = suppsFrom gs (inputSupps m)
        ++ [gateSupp (suppsFrom gs (inputSupps m)) g] := by
      rw [suppsFrom_append]; rfl
    have hl : (suppsFrom gs (inputSupps m)).length = m + gs.length := by
      rw [length_suppsFrom]; simp [inputSupps]
    rw [hs]
    by_cases hjl : j = m + gs.length
    · subst hjl
      rw [getD_snoc_len _ _ _ _ hl]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp _ g _).1 hmem
      exact ih' a (h gs.length g List.getElem?_concat_length hj a ha) hia
    · rw [getD_snoc_ne _ _ _ _ (by rw [hl]; exact hjl)]
      exact ih' j hj

/-- If the wire `o` outside `B` has `i` in its support, some gate outside `B` reads a wire of
`B`. -/
theorem exists_reader (m : ℕ) (i : Fin m) (B : ℕ → Prop) (hi : B i) (gs : List Gate) (o : ℕ)
    (ho : ¬ B o) (hdep : i ∈ (suppsFrom gs (inputSupps m)).getD o ∅) :
    ∃ p g, gs[p]? = some g ∧ ¬ B (m + p) ∧ ∃ a ∈ g.inputs, B a := by
  by_contra hno
  exact supp_B m i B hi gs
    (fun p g hp hB a ha hBa => hno ⟨p, g, hp, hB, a, ha, hBa⟩) o ho hdep

/-- If no gate reads wire `k`, two wire lists that agree off `k` still agree off `k`. -/
theorem agree_except (k : ℕ) (gs : List Gate) : ∀ w w' : List Bool,
    (∀ g ∈ gs, k ∉ g.inputs) → w.length = w'.length →
    (∀ j, j ≠ k → w.getD j false = w'.getD j false) →
    ∀ j, j ≠ k → (wiresFrom gs w).getD j false = (wiresFrom gs w').getD j false := by
  induction gs with
  | nil => intro w w' _ _ h; exact h
  | cons g gs ih =>
    intro w w' hno hl h
    have hno' := hno g List.mem_cons_self
    have e : (g.inputs.map fun i => w.getD i false) = g.inputs.map fun i => w'.getD i false :=
      List.map_congr_left (fun a ha => h a (fun e => hno' (e ▸ ha)))
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
      (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg')) (by simp [hl])
    intro j hj
    by_cases hjl : j = w.length
    · rw [hjl, getD_snoc_eq, hl, getD_snoc_eq, e]
    · rw [getD_snoc_ne _ _ _ _ hjl, getD_snoc_ne _ _ _ _ (by omega)]
      exact h j hj

/-! ## Three gates saved -/

/-- Position `p` holds a gate that reads a wire of constant final status. -/
def RC (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (p : ℕ) : Prop :=
  ∃ g, gs[p]? = some g ∧ ∃ a ∈ g.inputs, ∃ c, stF n gs i b a = Stat.const c

theorem three_count (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (p1 p2 p3 : ℕ) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) (h3 : RC n gs i b p3) :
    (elim n gs (statAt n i b, [])).2.length + 3 ≤ gs.length := by
  have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
  have hcount := elim_count n (statAt n i b, []) gs (clean_nok _ gs hcl) {p1, p2, p3} (by
    intro p hp
    have hR : RC n gs i b p := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> assumption
    obtain ⟨g, hg, a, ha, c, hc⟩ := hR
    refine ⟨g, hg, a, ha, ?_, c, hc⟩
    rw [hL]
    exact (hcl p g hg).lt a ha)
  have hcard : ({p1, p2, p3} : Finset ℕ).card = 3 :=
    Finset.card_eq_three.2 ⟨p1, p2, p3, h12, h13, h23, rfl⟩
  rw [hcard] at hcount
  simpa using hcount

/-- The core of the count. `g0` is the first gate and reads input `i`. Either the status of
`g0` can be made any constant, or another gate reads input `i`. -/
theorem three_core (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (o : ℕ)
    (hsupp : ∀ i : Fin (n + 1), i ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅)
    (hout : ∀ (i : Fin (n + 1)) (b c : Bool), stF n gs i b o ≠ Stat.const c)
    (g0 : Gate) (h0 : gs[0]? = some g0) (i : Fin (n + 1)) (hi0 : (i : ℕ) ∈ g0.inputs)
    (halt : (∀ c, ∃ b, stF n gs i b (n + 1) = Stat.const c) ∨
      ∃ p' g', p' ≠ 0 ∧ gs[p']? = some g' ∧ (i : ℕ) ∈ g'.inputs) :
    ∃ b, (elim n gs (statAt n i b, [])).2.length + 3 ≤ gs.length := by
  have hnok := clean_nok _ gs hcl
  have hxi : ∀ b, stF n gs i b i = Stat.const b := stF_self n gs i
  have hrd : ∀ (b : Bool) (p : ℕ) (g : Gate) (a : ℕ), gs[p]? = some g → a ∈ g.inputs →
      stF n gs i b a = Stat.const (fixBit g) → ∃ c, stF n gs i b (n + 1 + p) = Stat.const c := by
    intro b p g a hp ha hc
    have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
    have := const_of_read n gs (statAt n i b, []) p g hp (hnok g (List.mem_of_getElem? hp)) a ha
      (by rw [hL]; exact (hcl p g hp).lt a ha) hc
    rw [hL] at this
    exact this
  have hg0c : ∃ c0, stF n gs i (fixBit g0) (n + 1) = Stat.const c0 :=
    hrd (fixBit g0) 0 g0 i h0 hi0 (hxi _)
  have hox : o ≠ i := fun e => hout i false false (by rw [e]; exact hxi false)
  have ho0 : o ≠ n + 1 := by
    intro e
    obtain ⟨c0, h⟩ := hg0c
    exact hout i (fixBit g0) c0 (by rw [e]; exact h)
  have R0 : ∀ b, RC n gs i b 0 := fun b => ⟨g0, h0, i, hi0, b, hxi b⟩
  obtain ⟨p, g2, hp, hBp, a, ha, hBa⟩ := exists_reader (n + 1) i
    (fun a => a = i ∨ a = n + 1) (Or.inl rfl) gs o
    (fun h => h.elim hox ho0) (hsupp i)
  have hp0 : p ≠ 0 := fun e => hBp (Or.inr (by omega))
  have ha2 : ∃ c, stF n gs i (fixBit g0) a = Stat.const c := by
    rcases hBa with h | h
    · exact ⟨fixBit g0, by rw [h]; exact hxi _⟩
    · rw [h]; exact hg0c
  -- the third gate, once `g2` has a constant status under some `b`
  have third : ∀ (b c2 : Bool), stF n gs i b (n + 1 + p) = Stat.const c2 →
      ∃ p3 g3, gs[p3]? = some g3 ∧ p3 ≠ 0 ∧ p3 ≠ p ∧
        ∃ a3 ∈ g3.inputs, a3 = (i : ℕ) ∨ a3 = n + 1 ∨ a3 = n + 1 + p := by
    intro b c2 hc2
    obtain ⟨p3, g3, hp3, hB3, a3, ha3, hBa3⟩ := exists_reader (n + 1) i
      (fun a => a = i ∨ a = n + 1 ∨ a = n + 1 + p) (Or.inl rfl) gs o
      (fun h => by
        rcases h with h | h | h
        · exact hox h
        · exact ho0 h
        · exact hout i b c2 (by rw [h]; exact hc2)) (hsupp i)
    exact ⟨p3, g3, hp3, fun e => hB3 (Or.inr (Or.inl (by omega))),
      fun e => hB3 (Or.inr (Or.inr (by omega))), a3, ha3, hBa3⟩
  by_cases hc2 : ∃ c, stF n gs i (fixBit g0) (n + 1 + p) = Stat.const c
  · obtain ⟨c2, hc2⟩ := hc2
    obtain ⟨p3, g3, hp3, h30, h3p, a3, ha3, hBa3⟩ := third (fixBit g0) c2 hc2
    refine ⟨fixBit g0, three_count n gs hcl i (fixBit g0) 0 p p3 (Ne.symm hp0) (Ne.symm h30)
      (Ne.symm h3p) (R0 _) ⟨g2, hp, a, ha, ha2⟩ ⟨g3, hp3, a3, ha3, ?_⟩⟩
    rcases hBa3 with h | h | h
    · exact ⟨fixBit g0, by rw [h]; exact hxi _⟩
    · rw [h]; exact hg0c
    · exact ⟨c2, by rw [h]; exact hc2⟩
  · by_cases hx : (i : ℕ) ∈ g2.inputs
    · obtain ⟨c2, hc2'⟩ := hrd (fixBit g2) p g2 i hp hx (hxi _)
      obtain ⟨p3, g3, hp3, h30, h3p, a3, ha3, hBa3⟩ := third (fixBit g2) c2 hc2'
      rcases hBa3 with h | h | h
      · exact ⟨fixBit g2, three_count n gs hcl i (fixBit g2) 0 p p3 (Ne.symm hp0) (Ne.symm h30)
          (Ne.symm h3p) (R0 _) ⟨g2, hp, i, hx, _, hxi _⟩
          ⟨g3, hp3, a3, ha3, fixBit g2, by rw [h]; exact hxi _⟩⟩
      · exact ⟨fixBit g0, three_count n gs hcl i (fixBit g0) 0 p p3 (Ne.symm hp0) (Ne.symm h30)
          (Ne.symm h3p) (R0 _) ⟨g2, hp, a, ha, ha2⟩
          ⟨g3, hp3, a3, ha3, by rw [h]; exact hg0c⟩⟩
      · exact ⟨fixBit g2, three_count n gs hcl i (fixBit g2) 0 p p3 (Ne.symm hp0) (Ne.symm h30)
          (Ne.symm h3p) (R0 _) ⟨g2, hp, i, hx, _, hxi _⟩
          ⟨g3, hp3, a3, ha3, c2, by rw [h]; exact hc2'⟩⟩
    · have ha' : a = n + 1 := by
        rcases hBa with h | h
        · exact absurd (h ▸ ha) hx
        · exact h
      rw [ha'] at ha
      rcases halt with hG | ⟨p', g', hp'0, hp', hx'⟩
      · obtain ⟨b, hb⟩ := hG (fixBit g2)
        obtain ⟨c2, hc2'⟩ := hrd b p g2 (n + 1) hp ha hb
        obtain ⟨p3, g3, hp3, h30, h3p, a3, ha3, hBa3⟩ := third b c2 hc2'
        refine ⟨b, three_count n gs hcl i b 0 p p3 (Ne.symm hp0) (Ne.symm h30)
          (Ne.symm h3p) (R0 _) ⟨g2, hp, n + 1, ha, _, hb⟩ ⟨g3, hp3, a3, ha3, ?_⟩⟩
        rcases hBa3 with h | h | h
        · exact ⟨b, by rw [h]; exact hxi _⟩
        · exact ⟨fixBit g2, by rw [h]; exact hb⟩
        · exact ⟨c2, by rw [h]; exact hc2'⟩
      · have hpp : p ≠ p' := by
          intro e
          rw [← e, hp] at hp'
          exact hx (Option.some.inj hp' ▸ hx')
        exact ⟨fixBit g0, three_count n gs hcl i (fixBit g0) 0 p p' (Ne.symm hp0)
          (Ne.symm hp'0) hpp (R0 _) ⟨g2, hp, n + 1, ha, hg0c⟩
          ⟨g', hp', i, hx', _, hxi _⟩⟩

/-- The final status of the first gate. -/
theorem stat_first (n : ℕ) (gs : List Gate) (g0 : Gate) (h0 : gs[0]? = some g0)
    (i : Fin (n + 1)) (b : Bool) :
    stF n gs i b (n + 1) = (simplify g0.op n
      (g0.inputs.map fun a => (statAt n i b).getD a (Stat.const false))).2 := by
  obtain ⟨pre, post, rfl, hpre⟩ := split_at gs 0 g0 h0
  have hnil : pre = [] := List.eq_nil_of_length_eq_zero hpre
  subst hnil
  show (elim n ([] ++ g0 :: post) (statAt n i b, [])).1.getD (n + 1) (Stat.const false) = _
  rw [elim_split_getD n [] g0 post _ (n + 1) _ (by
    show n + 1 ≤ (statAt n i b).length + 0
    rw [statAt_length])]
  exact getD_snoc_len (statAt n i b) _ _ _ (statAt_length n i b)

/-- A first gate that reads only input `i` can be given either constant status. -/
theorem first_any (n : ℕ) (gs : List Gate) (g0 : Gate) (h0 : gs[0]? = some g0)
    (i : Fin (n + 1))
    (hshape : (g0.op = GateOp.not ∧ g0.inputs = [(i : ℕ)]) ∨
      ((g0.op = GateOp.and ∨ g0.op = GateOp.or) ∧ g0.inputs = [(i : ℕ), (i : ℕ)])) :
    ∀ c, ∃ b, stF n gs i b (n + 1) = Stat.const c := by
  intro c
  rcases hshape with ⟨hop, hin⟩ | ⟨hop | hop, hin⟩
  · refine ⟨!c, ?_⟩
    rw [stat_first n gs g0 h0, hop, hin]
    simp only [List.map_cons, List.map_nil, statAt_at]
    simp [simplify, simpNot]
  · refine ⟨c, ?_⟩
    rw [stat_first n gs g0 h0, hop, hin]
    simp only [List.map_cons, List.map_nil, statAt_at]
    simp [simplify, simpAnd]
  · refine ⟨c, ?_⟩
    rw [stat_first n gs g0 h0, hop, hin]
    simp only [List.map_cons, List.map_nil, statAt_at]
    simp [simplify, simpOr]

/-- The first gate is an AND or OR of the inputs `i` and `k`, and no other gate reads input
`i`: then the output does not depend on input `i` once input `k` is the absorbing constant. -/
theorem single_reader (n : ℕ) (gs : List Gate) (o : ℕ) (g0 : Gate) (h0 : gs[0]? = some g0)
    (i k : Fin (n + 1)) (hik : k ≠ i) (hop : g0.op = GateOp.and ∨ g0.op = GateOp.or)
    (hin : g0.inputs = [(i : ℕ), (k : ℕ)]) (hoi : o ≠ i)
    (hno : ∀ p' g', gs[p']? = some g' → p' ≠ 0 → (i : ℕ) ∉ g'.inputs)
    (hdep : ∀ u : Fin (n + 1) → Bool,
      (wiresFrom gs (List.ofFn (Function.update u i (!u i)))).getD o false
        ≠ (wiresFrom gs (List.ofFn u)).getD o false) : False := by
  obtain ⟨pre, post, rfl, hpre⟩ := split_at gs 0 g0 h0
  have hnil : pre = [] := List.eq_nil_of_length_eq_zero hpre
  subst hnil
  have hno' : ∀ g ∈ post, (i : ℕ) ∉ g.inputs := by
    intro g hg
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hg
    exact hno (q + 1) g (by simpa using hq) (by omega)
  let u : Fin (n + 1) → Bool := fun j => if j = k then fixBit g0 else false
  have huk : u k = fixBit g0 := by simp [u]
  have hu'k : Function.update u i (!u i) k = fixBit g0 := by
    rw [Function.update_of_ne hik]; exact huk
  apply hdep u
  show (wiresFrom post (List.ofFn (Function.update u i (!u i)) ++
      [g0.op.eval (g0.inputs.map fun a => (List.ofFn (Function.update u i (!u i))).getD a false)])).getD
        o false
    = (wiresFrom post (List.ofFn u ++
      [g0.op.eval (g0.inputs.map fun a => (List.ofFn u).getD a false)])).getD o false
  apply agree_except i post _ _ hno' (by simp) ?_ o hoi
  intro j hj
  by_cases hjl : j = n + 1
  · rw [hjl, getD_snoc_len _ _ _ _ (by simp), getD_snoc_len _ _ _ _ (by simp), hin]
    simp only [List.map_cons, List.map_nil, getD_ofFn, huk, hu'k]
    rcases hop with hop | hop
    · have hf : fixBit g0 = false := by simp [fixBit, hop]
      rw [hop, hf]; simp [GateOp.eval]
    · have hf : fixBit g0 = true := by simp [fixBit, hop]
      rw [hop, hf]; simp [GateOp.eval]
  · rw [getD_snoc_ne _ _ _ _ (by simpa using hjl), getD_snoc_ne _ _ _ _ (by simpa using hjl)]
    by_cases hlt : j < n + 1
    · have e1 : (List.ofFn (Function.update u i (!u i))).getD j false
          = Function.update u i (!u i) ⟨j, hlt⟩ := getD_ofFn (n + 1) _ false ⟨j, hlt⟩
      have e2 : (List.ofFn u).getD j false = u ⟨j, hlt⟩ := getD_ofFn (n + 1) _ false ⟨j, hlt⟩
      rw [e1, e2]
      exact Function.update_of_ne (fun e => hj (congrArg Fin.val e)) _ _
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

/-- In a clean circuit whose output flips with every input and is never a constant after one
input is fixed, some input and some value of it make the pass emit three gates fewer. -/
theorem three_saved (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (o : ℕ)
    (hdep : ∀ (i : Fin (n + 1)) (u : Fin (n + 1) → Bool),
      (wiresFrom gs (List.ofFn (Function.update u i (!u i)))).getD o false
        ≠ (wiresFrom gs (List.ofFn u)).getD o false)
    (hout : ∀ (i : Fin (n + 1)) (b c : Bool), stF n gs i b o ≠ Stat.const c) :
    ∃ (i : Fin (n + 1)) (b : Bool),
      (elim n gs (statAt n i b, [])).2.length + 3 ≤ gs.length := by
  have hsupp : ∀ i : Fin (n + 1), i ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅ := by
    intro i
    by_contra hns
    refine hdep i (fun _ => false) ?_
    exact (agree_wiresFrom (Function.update (fun _ => false) i (!false)) (fun _ => false) gs _ _ _
      (agree_inputs _ _)).2.2 o (by
        intro k hk
        have : k ≠ i := fun e => hns (e ▸ hk)
        simp [Function.update_of_ne this])
  have hoi : ∀ i : Fin (n + 1), o ≠ i :=
    fun i e => hout i false false (by rw [e]; exact stF_self n gs i false)
  have hg0 : ∃ g0, gs[0]? = some g0 := by
    cases gs with
    | nil =>
      exfalso
      obtain ⟨p, g, hp, _⟩ := exists_reader (n + 1) 0 (fun a => a = ((0 : Fin (n + 1)) : ℕ)) rfl
        [] o (hoi 0) (hsupp 0)
      simp at hp
    | cons g _ => exact ⟨g, rfl⟩
  obtain ⟨g0, h0⟩ := hg0
  rcases hcl 0 g0 h0 with ⟨hop, j, hj, hin⟩ | ⟨hop, j, k, hj, hk, hin⟩
  · obtain ⟨b, hb⟩ := three_core n gs hcl o hsupp hout g0 h0 ⟨j, hj⟩
      (by rw [hin]; exact List.mem_cons_self)
      (Or.inl (first_any n gs g0 h0 ⟨j, hj⟩ (Or.inl ⟨hop, hin⟩)))
    exact ⟨⟨j, hj⟩, b, hb⟩
  · by_cases hjk : j = k
    · subst hjk
      obtain ⟨b, hb⟩ := three_core n gs hcl o hsupp hout g0 h0 ⟨j, hj⟩
        (by rw [hin]; exact List.mem_cons_self)
        (Or.inl (first_any n gs g0 h0 ⟨j, hj⟩ (Or.inr ⟨hop, hin⟩)))
      exact ⟨⟨j, hj⟩, b, hb⟩
    · by_cases hr : ∃ p' g', p' ≠ 0 ∧ gs[p']? = some g' ∧ j ∈ g'.inputs
      · obtain ⟨b, hb⟩ := three_core n gs hcl o hsupp hout g0 h0 ⟨j, hj⟩
          (by rw [hin]; exact List.mem_cons_self) (Or.inr hr)
        exact ⟨⟨j, hj⟩, b, hb⟩
      · exfalso
        exact single_reader n gs o g0 h0 ⟨j, hj⟩ ⟨k, hk⟩
          (fun e => hjk (congrArg Fin.val e).symm) hop hin (hoi ⟨j, hj⟩)
          (fun p' g' hp' hp0 hx => hr ⟨p', g', hp0, hp', hx⟩) (hdep ⟨j, hj⟩)

/-! ## Parity -/

theorem par_insertNth (n : ℕ) (i : Fin (n + 1)) (y : Fin n → Bool) (b : Bool) :
    par (n + 1) (Fin.insertNth i b y : Fin (n + 1) → Bool) = xor (par n y) b := by
  unfold par
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  generalize (∑ k : Fin n, if y k = true then 1 else 0) = S
  have h := Nat.mod_two_eq_zero_or_one S
  cases b <;> rcases h with h | h <;> simp [Nat.add_mod, h]

theorem par_flip (n : ℕ) (i : Fin (n + 1)) (u : Fin (n + 1) → Bool) :
    par (n + 1) (Function.update u i (!u i)) = !par (n + 1) u := by
  have key : ∀ (x : Bool) (p : Fin n → Bool),
      par (n + 1) (Function.update (Fin.insertNth i x p : Fin (n + 1) → Bool) i (!x))
        = !par (n + 1) (Fin.insertNth i x p : Fin (n + 1) → Bool) := by
    intro x p
    rw [Fin.update_insertNth, par_insertNth, par_insertNth]
    cases par n p <;> cases x <;> rfl
  have := key (u i) (Fin.removeNth i u)
  rw [Fin.insertNth_self_removeNth] at this
  exact this

/-- One step for parity or its complement: a clean circuit on `n + 2` inputs gives a clean
circuit on `n + 1` inputs with three gates fewer. -/
theorem clean_step (n : ℕ) (c : Bool) (s : ℕ)
    (h : HasClean (n + 1 + 1) (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c) s) :
    ∃ (c' : Bool) (s' : ℕ), s' + 3 ≤ s ∧
      HasClean (n + 1) (fun y : Fin (n + 1) → Bool => xor (par (n + 1) y) c') s' := by
  obtain ⟨gs, o, hcl, hsz, hev⟩ := h
  have hev' : ∀ x : Fin (n + 1 + 1) → Bool,
      (wiresFrom gs (List.ofFn x)).getD o false = xor (par (n + 1 + 1) x) c := hev
  have hok : ∀ g ∈ gs, Ok g := fun g hg => (clean_nok _ gs hcl g hg).1
  have hinv : ∀ (i : Fin (n + 1 + 1)) (b : Bool) (y : Fin (n + 1) → Bool),
      Inv (n + 1) (List.ofFn y)
        (wiresFrom gs (List.ofFn (Fin.insertNth i b y : Fin (n + 1 + 1) → Bool)))
        (elim (n + 1) gs (statAt (n + 1) i b, [])) :=
    fun i b y => inv_elim (n + 1) _ (by simp) gs _ _ hok (inv_at (n + 1) i b y)
  have hval : ∀ (i : Fin (n + 1 + 1)) (b : Bool) (y : Fin (n + 1) → Bool),
      (stF (n + 1) gs i b o).val (wiresFrom (elim (n + 1) gs (statAt (n + 1) i b, [])).2
        (List.ofFn y)) = xor (par (n + 1) y) (xor b c) := by
    intro i b y
    have := ((hinv i b y).2 o).2
    rw [hev', par_insertNth, Bool.xor_assoc] at this
    exact this
  have hout : ∀ (i : Fin (n + 1 + 1)) (b c' : Bool), stF (n + 1) gs i b o ≠ Stat.const c' := by
    intro i b c' hst
    have h1 := hval i b (Fin.snoc (fun _ => false) false)
    have h2 := hval i b (Fin.snoc (fun _ => false) true)
    rw [hst] at h1 h2
    have e := h1.symm.trans h2
    rw [par_snoc, par_snoc] at e
    revert e
    cases par n (fun _ => false) <;> cases b <;> cases c <;> simp
  have hdep : ∀ (i : Fin (n + 1 + 1)) (u : Fin (n + 1 + 1) → Bool),
      (wiresFrom gs (List.ofFn (Function.update u i (!u i)))).getD o false
        ≠ (wiresFrom gs (List.ofFn u)).getD o false := by
    intro i u
    rw [hev', hev', par_flip]
    cases par (n + 1 + 1) u <;> cases c <;> simp
  obtain ⟨i, b, hb⟩ := three_saved (n + 1) gs hcl o hdep hout
  cases hst : stF (n + 1) gs i b o with
  | const c' => exact absurd hst (hout i b c')
  | wire j =>
    refine ⟨xor b c, (elim (n + 1) gs (statAt (n + 1) i b, [])).2.length, by omega,
      (elim (n + 1) gs (statAt (n + 1) i b, [])).2, j, ?_, le_refl _, ?_⟩
    · exact clean_elim (n + 1) (List.ofFn fun _ : Fin (n + 1) => false) (by simp) gs _ _ hok
        (inv_at (n + 1) i b _) (by intro p g hp; simp at hp)
    · intro y
      have := hval i b y
      rw [hst] at this
      exact this

/-- A clean circuit for parity or its complement on `n + 1` inputs has at least `3 n` gates. -/
theorem par_lower3 : ∀ (n : ℕ) (c : Bool) (s : ℕ),
    HasClean (n + 1) (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) c) s → 3 * n ≤ s := by
  intro n
  induction n with
  | zero => intro c s _; omega
  | succ n ih =>
    intro c s h
    obtain ⟨c', s', hs, h'⟩ := clean_step n c s h
    have := ih c' s' h'
    omega

/-- Parity of `n` inputs needs at least `3 (n - 1)` gates. -/
theorem parity_lower3 : ∀ (n s : ℕ),
    HasCircuitSize n (fun x : Fin n → Bool =>
      decide ((Finset.univ.filter fun i : Fin n => x i = true).card % 2 = 1)) s →
    3 * (n - 1) ≤ s := by
  intro n s h
  cases n with
  | zero => omega
  | succ n =>
    have e : (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false)
        = fun x : Fin (n + 1) → Bool =>
          decide ((Finset.univ.filter fun i : Fin (n + 1) => x i = true).card % 2 = 1) := by
      funext x
      simp [par]
    have h' : HasCircuitSize (n + 1)
        (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false) s := by
      rw [e]; exact h
    have hnc : ∃ y y' : Fin (n + 1) → Bool,
        (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false) y
          ≠ (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false) y' := by
      refine ⟨Fin.snoc (fun _ => false) false, Fin.snoc (fun _ => false) true, ?_⟩
      simp only [par_snoc]
      simp
    have := par_lower3 n false s (clean_of (n + 1) _ s hnc h')
    omega

end PEqualNP.MetaComplexity.Helpers


/-!
# Parity needs `4 (n - 1)` gates

Helper for `L-meta-031`. Take a clean circuit of least size for parity or its complement on at
least two inputs. Least size gives two facts: no gate computes a constant, and no gate computes
the same function as an earlier wire, because such a gate can be dropped.

Fix one input to a constant and run the pass of `Elim.lean`. A gate is touched when it reads a
wire of constant status; touched gates are not emitted. It is shown that for some input and
some constant either four gates are touched, or three are touched and the restricted circuit
has a gate equal to an earlier wire, which is then dropped. So four gates are saved.

The argument, by contradiction. If two gates are constant for the same fixing, four gates are
touched. So no input has a NOT gate on it, and the first gate `G` is an AND or OR of two
inputs `x`, `y`. Each of `x`, `y` has exactly one other reader. If these readers differ, the
other reader of `x` copies `x` once `y` is fixed to the absorbing constant of `G`. If they are
the same gate `r`, then `G` has one reader `h1` and `r` has one reader `h2`, and each of the
second inputs of `h1`, `h2` must depend on the fixed input through the other gate, which the
order of the gates forbids.
-/

namespace PEqualNP.MetaComplexity.Helpers

open PEqualNP.CircuitLowerBounds

/-! ## Values of wires -/

/-- The value of wire `j` of the gate list `gs` on the input `u`. -/
def vl {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (j : ℕ) : Bool :=
  (wiresFrom gs (List.ofFn u)).getD j false

theorem vl_input {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (j : ℕ) (h : j < k) :
    vl gs u j = u ⟨j, h⟩ := by
  unfold vl
  rw [getD_wiresFrom gs _ j (by simpa using h)]
  exact getD_ofFn k u false ⟨j, h⟩

theorem vl_gate {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u : Fin k → Bool) (p : ℕ)
    (g : Gate) (hp : gs[p]? = some g) :
    vl gs u (k + p) = g.op.eval (g.inputs.map (vl gs u)) := by
  have hlt := (hcl p g hp).lt
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hp
  have hwl : (wiresFrom pre (List.ofFn u)).length = k + pre.length := by
    rw [length_wiresFrom]; simp
  have e : wiresFrom (pre ++ g :: post) (List.ofFn u)
      = wiresFrom post (wiresFrom pre (List.ofFn u) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn u)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have full : ∀ j, j < k + pre.length →
      (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD j false
        = (wiresFrom pre (List.ofFn u)).getD j false := by
    intro j hj
    rw [e, getD_wiresFrom _ _ j (by simp [hwl]; omega), getD_snoc_ne _ _ _ _ (by omega)]
  have top : (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD (k + pre.length) false
      = g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn u)).getD i false) := by
    rw [e, getD_wiresFrom _ _ _ (by simp [hwl]), getD_snoc_len _ _ _ _ hwl]
  show (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD (k + pre.length) false
    = g.op.eval (g.inputs.map fun j => (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD j false)
  rw [top]
  congr 1
  apply List.map_congr_left
  intro a ha
  exact (full a (hlt a ha)).symm

theorem vl_congr {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u u' : Fin k → Bool) (p : ℕ)
    (g : Gate) (hp : gs[p]? = some g) (h : ∀ a ∈ g.inputs, vl gs u a = vl gs u' a) :
    vl gs u (k + p) = vl gs u' (k + p) := by
  rw [vl_gate gs hcl u p g hp, vl_gate gs hcl u' p g hp]
  congr 1
  exact List.map_congr_left h

/-- An AND or OR gate with an input at its absorbing value has that value. -/
theorem vl_abs {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u : Fin k → Bool) (p : ℕ) (g : Gate)
    (hp : gs[p]? = some g) (hop : g.op = GateOp.and ∨ g.op = GateOp.or) (w : ℕ)
    (hw : w ∈ g.inputs) (hv : vl gs u w = fixBit g) : vl gs u (k + p) = fixBit g := by
  rw [vl_gate gs hcl u p g hp]
  rcases hop with h | h
  · have hf : fixBit g = false := by simp [fixBit, h]
    rw [hf] at hv ⊢
    rw [h]
    show (g.inputs.map (vl gs u)).all id = false
    rw [List.all_eq_false]
    exact ⟨vl gs u w, List.mem_map.2 ⟨w, hw, rfl⟩, by simp [hv]⟩
  · have hf : fixBit g = true := by simp [fixBit, h]
    rw [hf] at hv ⊢
    rw [h]
    show (g.inputs.map (vl gs u)).any id = true
    rw [List.any_eq_true]
    exact ⟨vl gs u w, List.mem_map.2 ⟨w, hw, rfl⟩, by simp [hv]⟩

/-- Two inputs that agree outside the wire set `B` give wires that agree outside `B`, below the
bound `L`, as soon as every gate outside `B` that reads `B` agrees whenever the earlier wires
outside `B` do. -/
theorem agree_B {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u u' : Fin k → Bool)
    (B : ℕ → Prop) (L : ℕ) (hin : ∀ j, j < k → ¬ B j → vl gs u j = vl gs u' j)
    (hstep : ∀ p g, gs[p]? = some g → k + p < L → ¬ B (k + p) → (∃ a ∈ g.inputs, B a) →
      (∀ j, j < k + p → ¬ B j → vl gs u j = vl gs u' j) → vl gs u (k + p) = vl gs u' (k + p)) :
    ∀ j, j < L → ¬ B j → vl gs u j = vl gs u' j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hjL hB
    by_cases hjk : j < k
    · exact hin j hjk hB
    · obtain ⟨p, rfl⟩ : ∃ p, j = k + p := ⟨j - k, by omega⟩
      cases hp : gs[p]? with
      | none =>
        have hlen : gs.length ≤ p := List.getElem?_eq_none_iff.1 hp
        have h1 : ∀ v : Fin k → Bool, vl gs v (k + p) = false := by
          intro v
          unfold vl
          exact List.getD_eq_default _ _ (by rw [length_wiresFrom]; simp; omega)
        rw [h1, h1]
      | some g =>
        by_cases hr : ∃ a ∈ g.inputs, B a
        · exact hstep p g hp hjL hB hr (fun j' hj' hB' => ih j' hj' (by omega) hB')
        · exact vl_congr gs hcl u u' p g hp (fun a ha =>
            ih a ((hcl p g hp).lt a ha) (by have := (hcl p g hp).lt a ha; omega)
              (fun hBa => hr ⟨a, ha, hBa⟩))

/-- A wire that is not a constant function takes both values. -/
theorem takes {k : ℕ} (gs : List Gate)
    (hM1 : ∀ p g, gs[p]? = some g → ∀ c, ¬ ∀ u : Fin k → Bool, vl gs u (k + p) = c)
    (w : ℕ) (hw : w < k + gs.length) (c : Bool) : ∃ u : Fin k → Bool, vl gs u w = c := by
  by_cases hwk : w < k
  · exact ⟨fun _ => c, by rw [vl_input gs _ w hwk]⟩
  · obtain ⟨p, rfl⟩ : ∃ p, w = k + p := ⟨w - k, by omega⟩
    have hpl : p < gs.length := by omega
    by_contra hno
    apply hM1 p gs[p] (List.getElem?_eq_getElem hpl) (!c)
    intro u
    have h := fun h => hno ⟨u, h⟩
    revert h
    cases vl gs u (k + p) <;> cases c <;> simp

theorem gate_eq {gs : List Gate} {p q : ℕ} {g g' : Gate} (h : gs[p]? = some g)
    (h' : gs[q]? = some g') (e : p = q) : g = g' := by
  subst e
  rw [h] at h'
  exact Option.some.inj h'

theorem two_inputs {m : ℕ} {g : Gate} (hg : CleanGate m g) (a b w : ℕ) (ha : a ∈ g.inputs)
    (hb : b ∈ g.inputs) (hab : a ≠ b) (hw : w ∈ g.inputs) : w = a ∨ w = b := by
  rcases hg with ⟨_, j, _, hin⟩ | ⟨_, j, k, _, _, hin⟩ <;> rw [hin] at ha hb hw <;>
    simp at ha hb hw <;> omega

/-! ## Dropping a gate -/

theorem drop_core (k : ℕ) (pre : List Gate) (g : Gate) (post : List Gate)
    (hcl : CleanL k (pre ++ g :: post)) (o : ℕ) (S : Stat)
    (hS : ∀ y : Fin k → Bool, S.Valid (k + (elim k pre (idStats k, [])).2.length) ∧
      S.val (wiresFrom (elim k pre (idStats k, [])).2 (List.ofFn y))
        = vl (pre ++ g :: post) y (k + pre.length))
    (hnc : ∃ y y' : Fin k → Bool, vl (pre ++ g :: post) y o ≠ vl (pre ++ g :: post) y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ (pre ++ g :: post).length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl (pre ++ g :: post) y o := by
  have hok : ∀ g' ∈ pre ++ g :: post, Ok g' := fun g' hg' => (clean_nok _ _ hcl g' hg').1
  have hokpre : ∀ g' ∈ pre, Ok g' := fun g' h => hok g' (List.mem_append_left _ h)
  have hokpost : ∀ g' ∈ post, Ok g' :=
    fun g' h => hok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have inv1 : ∀ y : Fin k → Bool, Inv k (List.ofFn y) (wiresFrom pre (List.ofFn y))
      (elim k pre (idStats k, [])) :=
    fun y => inv_elim k _ (by simp) pre _ _ hokpre (inv_id k y)
  have hwl : ∀ y : Fin k → Bool, (wiresFrom pre (List.ofFn y)).length = k + pre.length := by
    intro y; rw [length_wiresFrom]; simp
  have hfull : ∀ y : Fin k → Bool, wiresFrom (pre ++ g :: post) (List.ofFn y)
      = wiresFrom post (wiresFrom pre (List.ofFn y) ++
        [g.op.eval (g.inputs.map fun a => (wiresFrom pre (List.ofFn y)).getD a false)]) := by
    intro y; rw [wiresFrom_append]; rfl
  have hgv : ∀ y : Fin k → Bool, vl (pre ++ g :: post) y (k + pre.length)
      = g.op.eval (g.inputs.map fun a => (wiresFrom pre (List.ofFn y)).getD a false) := by
    intro y
    show (wiresFrom (pre ++ g :: post) (List.ofFn y)).getD (k + pre.length) false = _
    rw [hfull, getD_wiresFrom _ _ _ (by simp [hwl y]), getD_snoc_len _ _ _ _ (hwl y)]
  have inv2 : ∀ y : Fin k → Bool, Inv k (List.ofFn y)
      (wiresFrom pre (List.ofFn y) ++
        [g.op.eval (g.inputs.map fun a => (wiresFrom pre (List.ofFn y)).getD a false)])
      ((elim k pre (idStats k, [])).1 ++ [S], (elim k pre (idStats k, [])).2) := by
    intro y
    obtain ⟨hl, hi⟩ := inv1 y
    refine ⟨by simp [hl], ?_⟩
    intro a
    show (((elim k pre (idStats k, [])).1 ++ [S]).getD a (Stat.const false)).Valid
        (k + (elim k pre (idStats k, [])).2.length) ∧
      (((elim k pre (idStats k, [])).1 ++ [S]).getD a (Stat.const false)).val
        (wiresFrom (elim k pre (idStats k, [])).2 (List.ofFn y)) = _
    by_cases hal : a = (elim k pre (idStats k, [])).1.length
    · rw [hal, getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨(hS y).1, by rw [(hS y).2, hgv]⟩
    · rw [getD_snoc_ne _ _ _ _ hal, getD_snoc_ne _ _ _ _ (by omega)]
      exact hi a
  have inv3 : ∀ y : Fin k → Bool, Inv k (List.ofFn y)
      (wiresFrom (pre ++ g :: post) (List.ofFn y))
      (elim k post ((elim k pre (idStats k, [])).1 ++ [S], (elim k pre (idStats k, [])).2)) := by
    intro y
    rw [hfull]
    exact inv_elim k _ (by simp) post _ _ hokpost (inv2 y)
  have hc1 : CleanL k (elim k pre (idStats k, [])).2 :=
    clean_elim k (List.ofFn fun _ : Fin k => false) (by simp) pre _ _ hokpre (inv_id k _)
      (by intro p g' hp; simp at hp)
  have hc3 : CleanL k
      (elim k post ((elim k pre (idStats k, [])).1 ++ [S], (elim k pre (idStats k, [])).2)).2 :=
    clean_elim k (List.ofFn fun _ : Fin k => false) (by simp) post _ _ hokpost (inv2 _) hc1
  have hlen : (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
      (elim k pre (idStats k, [])).2)).2.length + 1 ≤ (pre ++ g :: post).length := by
    have h1 : (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
        (elim k pre (idStats k, [])).2)).2.length
        ≤ (elim k pre (idStats k, [])).2.length + post.length := elim_len k post _
    have h2 : (elim k pre (idStats k, [])).2.length ≤ 0 + pre.length :=
      elim_len k pre (idStats k, [])
    simp only [List.length_append, List.length_cons]
    omega
  have hval : ∀ y : Fin k → Bool,
      ((elim k post ((elim k pre (idStats k, [])).1 ++ [S],
        (elim k pre (idStats k, [])).2)).1.getD o (Stat.const false)).val
        (wiresFrom (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
          (elim k pre (idStats k, [])).2)).2 (List.ofFn y))
      = vl (pre ++ g :: post) y o := fun y => ((inv3 y).2 o).2
  cases hst : (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
      (elim k pre (idStats k, [])).2)).1.getD o (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]
    rfl
  | wire j =>
    refine ⟨_, j, hc3, hlen, ?_⟩
    intro y
    have h := hval y
    rw [hst] at h
    exact h

/-- A gate that computes the same function as an earlier wire can be dropped. -/
theorem drop_alias (k : ℕ) (gs : List Gate) (hcl : CleanL k gs) (o p j : ℕ) (hp : p < gs.length)
    (hj : j < k + p) (heq : ∀ y : Fin k → Bool, vl gs y (k + p) = vl gs y j)
    (hnc : ∃ y y' : Fin k → Bool, vl gs y o ≠ vl gs y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl gs y o := by
  obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hp⟩
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hg
  apply drop_core k pre g post hcl o ((elim k pre (idStats k, [])).1.getD j (Stat.const false))
    ?_ hnc
  intro y
  have hokpre : ∀ g' ∈ pre, Ok g' :=
    fun g' h => (clean_nok _ _ hcl g' (List.mem_append_left _ h)).1
  have inv1 := inv_elim k (List.ofFn y) (by simp) pre _ _ hokpre (inv_id k y)
  refine ⟨(inv1.2 j).1, ?_⟩
  rw [(inv1.2 j).2, heq y]
  show (wiresFrom pre (List.ofFn y)).getD j false
    = (wiresFrom (pre ++ g :: post) (List.ofFn y)).getD j false
  rw [wiresFrom_append, getD_wiresFrom (g :: post) (wiresFrom pre (List.ofFn y)) j
    (by rw [length_wiresFrom]; simp; omega)]

/-- A gate that computes a constant can be dropped. -/
theorem drop_const (k : ℕ) (gs : List Gate) (hcl : CleanL k gs) (o p : ℕ) (c : Bool)
    (hp : p < gs.length) (heq : ∀ y : Fin k → Bool, vl gs y (k + p) = c)
    (hnc : ∃ y y' : Fin k → Bool, vl gs y o ≠ vl gs y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl gs y o := by
  obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hp⟩
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hg
  exact drop_core k pre g post hcl o (Stat.const c) (fun y => ⟨trivial, (heq y).symm⟩) hnc

/-! ## Statuses -/

/-- The input `y` with the value `b` inserted at position `i`. -/
abbrev ins {n : ℕ} (i : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.insertNth i b y

/-- The gates the pass emits when input `i` is fixed to `b`. -/
def passG (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) : List Gate :=
  (elim n gs (statAt n i b, [])).2

/-- The final status of wire `a` is a constant when input `i` is fixed to `b`. -/
def IsC (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (a : ℕ) : Prop :=
  ∃ c, stF n gs i b a = Stat.const c

theorem inv_stF (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1)) (b : Bool)
    (y : Fin n → Bool) :
    Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (ins i b y))) (elim n gs (statAt n i b, [])) :=
  inv_elim n _ (by simp) gs _ _ (fun g hg => (clean_nok _ gs hcl g hg).1) (inv_at n i b y)

theorem st_val_const (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (j : ℕ) (c : Bool) (h : stF n gs i b j = Stat.const c) (y : Fin n → Bool) :
    vl gs (ins i b y) j = c := by
  have h1 := ((inv_stF n gs hcl i b y).2 j).2
  rw [show (elim n gs (statAt n i b, [])).1.getD j (Stat.const false) = Stat.const c from h] at h1
  exact h1.symm

theorem st_val_wire (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (j q : ℕ) (h : stF n gs i b j = Stat.wire q) (y : Fin n → Bool) :
    vl gs (ins i b y) j = vl (passG n gs i b) y q := by
  have h1 := ((inv_stF n gs hcl i b y).2 j).2
  rw [show (elim n gs (statAt n i b, [])).1.getD j (Stat.const false) = Stat.wire q from h] at h1
  exact h1.symm

theorem st_other (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (X : Fin (n + 1))
    (h : X ≠ i) : ∃ k, k < n ∧ stF n gs i b X = Stat.wire k := by
  rcases Fin.eq_self_or_eq_succAbove i X with e | ⟨k, e⟩
  · exact absurd e h
  · refine ⟨k, k.isLt, ?_⟩
    rw [e]
    show (elim n gs (statAt n i b, [])).1.getD (i.succAbove k) (Stat.const false) = _
    rw [elim_getD n _ _ gs _ (by
      show ((i.succAbove k : Fin (n + 1)) : ℕ) < (statAt n i b).length
      rw [statAt_length]; exact (i.succAbove k).isLt)]
    exact statAt_above n i b k

/-- The final status of a gate is what `simplify` makes of the final statuses of its inputs. -/
theorem st_gate (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1)) (b : Bool)
    (p : ℕ) (g : Gate) (hp : gs[p]? = some g) :
    ∃ t, stF n gs i b (n + 1 + p)
      = (simplify g.op (n + t) (g.inputs.map (stF n gs i b))).2 := by
  have hlt := (hcl p g hp).lt
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hp
  have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
  refine ⟨(elim n pre (statAt n i b, [])).2.length, ?_⟩
  have e1 : stF n (pre ++ g :: post) i b (n + 1 + pre.length)
      = (elimStep n (elim n pre (statAt n i b, [])) g).1.getD (n + 1 + pre.length)
        (Stat.const false) :=
    elim_split_getD n pre g post _ _ _ (by rw [hL])
  have e2 : (elimStep n (elim n pre (statAt n i b, [])) g).1.getD (n + 1 + pre.length)
        (Stat.const false)
      = (simplify g.op (n + (elim n pre (statAt n i b, [])).2.length)
          (g.inputs.map fun a => (elim n pre (statAt n i b, [])).1.getD a (Stat.const false))).2 :=
    getD_snoc_len _ _ _ _ (by rw [elim_fst_len, hL])
  have e3 : (g.inputs.map fun a => (elim n pre (statAt n i b, [])).1.getD a (Stat.const false))
      = g.inputs.map (stF n (pre ++ g :: post) i b) :=
    List.map_congr_left (fun a ha =>
      (elim_split_getD_lt n pre g post _ a _ (by rw [hL]; exact hlt a ha)).symm)
  rw [e1, e2, e3]

theorem simp_allconst (op : GateOp) (t : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (h : ∀ s ∈ ins, ∃ c, s = Stat.const c) : ∃ c, (simplify op t ins).2 = Stat.const c := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩
    · exact ⟨_, rfl⟩
    · obtain ⟨c, rfl⟩ := h a (by simp)
      exact ⟨_, rfl⟩
    · obtain ⟨c, rfl⟩ := h a (by simp)
      obtain ⟨c', rfl⟩ := h d (by simp)
      exact ⟨_, rfl⟩
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩
    · exact ⟨_, rfl⟩
    · obtain ⟨c, rfl⟩ := h a (by simp)
      exact ⟨_, rfl⟩
    · obtain ⟨c, rfl⟩ := h a (by simp)
      obtain ⟨c', rfl⟩ := h d (by simp)
      exact ⟨_, rfl⟩
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · exact ⟨_, rfl⟩
    · obtain ⟨c, rfl⟩ := h a (by simp)
      exact ⟨_, rfl⟩

theorem simp_fresh (g : Gate) (m : ℕ) (hg : CleanGate m g) (t : ℕ) (F : ℕ → Stat)
    (h : ∀ a ∈ g.inputs, ∀ c, F a ≠ Stat.const c) :
    (simplify g.op t (g.inputs.map F)).2 = Stat.wire t := by
  rcases hg with ⟨hop, j, _, hin⟩ | ⟨hop | hop, j, k, _, _, hin⟩
  · have h1 := h j (by rw [hin]; simp)
    rw [hop, hin]
    cases hF : F j with
    | const c => exact absurd hF (h1 c)
    | wire q => simp [simplify, simpNot, hF]
  · have h1 := h j (by rw [hin]; simp)
    have h2 := h k (by rw [hin]; simp)
    rw [hop, hin]
    cases hF : F j with
    | const c => exact absurd hF (h1 c)
    | wire q =>
      cases hF' : F k with
      | const c => exact absurd hF' (h2 c)
      | wire q' => simp [simplify, simpAnd, hF, hF']
  · have h1 := h j (by rw [hin]; simp)
    have h2 := h k (by rw [hin]; simp)
    rw [hop, hin]
    cases hF : F j with
    | const c => exact absurd hF (h1 c)
    | wire q =>
      cases hF' : F k with
      | const c => exact absurd hF' (h2 c)
      | wire q' => simp [simplify, simpOr, hF, hF']

theorem st_allconst (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (h : ∀ a ∈ g.inputs, IsC n gs i b a) : IsC n gs i b (n + 1 + p) := by
  obtain ⟨t, ht⟩ := st_gate n gs hcl i b p g hp
  have hn := (hcl p g hp).nok
  obtain ⟨c, hc⟩ := simp_allconst g.op (n + t) (g.inputs.map (stF n gs i b)) hn.1.1
    (by simpa using hn.1.2) (by
      intro s hs
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hs
      exact h a ha)
  exact ⟨c, by rw [ht]; exact hc⟩

/-- A gate that reads no wire of constant status gets a fresh wire. -/
theorem st_fresh (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1)) (b : Bool)
    (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (h : ∀ a ∈ g.inputs, ∀ c, stF n gs i b a ≠ Stat.const c) :
    ∃ q, n ≤ q ∧ stF n gs i b (n + 1 + p) = Stat.wire q := by
  obtain ⟨t, ht⟩ := st_gate n gs hcl i b p g hp
  exact ⟨n + t, by omega, by rw [ht]; exact simp_fresh g _ (hcl p g hp) _ _ h⟩

theorem rc_of_const (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (p : ℕ) (g : Gate) (hp : gs[p]? = some g) (hc : IsC n gs i b (n + 1 + p)) :
    RC n gs i b p := by
  by_contra hno
  obtain ⟨q, _, hq⟩ := st_fresh n gs hcl i b p g hp
    (fun a ha c' hc' => hno ⟨g, hp, a, ha, c', hc'⟩)
  obtain ⟨c, hc⟩ := hc
  rw [hq] at hc
  cases hc

theorem const_read (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (p : ℕ) (g : Gate) (hp : gs[p]? = some g) (a : ℕ) (ha : a ∈ g.inputs)
    (hc : stF n gs i b a = Stat.const (fixBit g)) : IsC n gs i b (n + 1 + p) := by
  have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
  have h := const_of_read n gs (statAt n i b, []) p g hp ((hcl p g hp).nok) a ha
    (by rw [hL]; exact (hcl p g hp).lt a ha) hc
  rw [hL] at h
  exact h

/-- A gate of non-constant status that reads a wire of constant status `c`: it is an AND or OR
gate, `c` is not its absorbing value, and another input has non-constant status. -/
theorem st_shape (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1)) (b : Bool)
    (p : ℕ) (g : Gate) (hp : gs[p]? = some g) (a : ℕ) (ha : a ∈ g.inputs) (c : Bool)
    (hc : stF n gs i b a = Stat.const c) (hn : ∀ c', stF n gs i b (n + 1 + p) ≠ Stat.const c') :
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ c ≠ fixBit g ∧
      ∃ w ∈ g.inputs, ∀ c', stF n gs i b w ≠ Stat.const c' := by
  have hw : ∃ w ∈ g.inputs, ∀ c', stF n gs i b w ≠ Stat.const c' := by
    by_contra hno
    obtain ⟨c', hc'⟩ := st_allconst n gs hcl i b p g hp (fun a' ha' => by
      by_contra h'
      exact hno ⟨a', ha', fun c' hc' => h' ⟨c', hc'⟩⟩)
    exact hn c' hc'
  refine ⟨?_, ?_, hw⟩
  · rcases hcl p g hp with ⟨_, j, _, hin⟩ | ⟨hop, _⟩
    · exfalso
      obtain ⟨w, hw1, hw2⟩ := hw
      have e1 : w = j := by rw [hin] at hw1; simpa using hw1
      have e2 : a = j := by rw [hin] at ha; simpa using ha
      exact hw2 c (by rw [e1, ← e2]; exact hc)
    · exact hop
  · intro e
    obtain ⟨c', hc'⟩ := const_read n gs hcl i b p g hp a ha (by rw [← e]; exact hc)
    exact hn c' hc'

theorem four_count (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (p1 p2 p3 p4 : ℕ) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4)
    (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) (h3 : RC n gs i b p3) (h4 : RC n gs i b p4) :
    (passG n gs i b).length + 4 ≤ gs.length := by
  have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
  have hcount := elim_count n (statAt n i b, []) gs (clean_nok _ gs hcl) {p1, p2, p3, p4} (by
    intro p hp
    have hR : RC n gs i b p := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> assumption
    obtain ⟨g, hg, a, ha, c, hc⟩ := hR
    refine ⟨g, hg, a, ha, ?_, c, hc⟩
    rw [hL]
    exact (hcl p g hg).lt a ha)
  have hcard : ({p1, p2, p3, p4} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_eq_three.2 ⟨p2, p3, p4, h23, h24, h34, rfl⟩]
  rw [hcard] at hcount
  simpa [passG] using hcount

/-! ## A least circuit that cannot be reduced by four -/

/-- Fixing some input of `gs` to some constant gives a clean circuit with four gates fewer. -/
def Red (n : ℕ) (gs : List Gate) (o : ℕ) : Prop :=
  ∃ (i : Fin (n + 1)) (b : Bool) (gs' : List Gate) (o' : ℕ), CleanL n gs' ∧
    gs'.length + 4 ≤ gs.length ∧ ∀ y : Fin n → Bool, vl gs' y o' = vl gs (ins i b y) o

/-- The hypotheses of the contradiction: a clean circuit whose output flips with every input,
whose restrictions are not constant, with no constant gate and no gate equal to an earlier
wire, and which cannot be reduced by four gates. -/
structure Min (n : ℕ) (gs : List Gate) (o : ℕ) : Prop where
  hcl : CleanL (n + 1) gs
  hdep : ∀ (i : Fin (n + 1)) (u : Fin (n + 1) → Bool),
    vl gs (Function.update u i (!u i)) o ≠ vl gs u o
  hnc : ∀ (i : Fin (n + 1)) (b : Bool), ∃ y y' : Fin n → Bool,
    vl gs (ins i b y) o ≠ vl gs (ins i b y') o
  m1 : ∀ p g, gs[p]? = some g → ∀ c, ¬ ∀ u : Fin (n + 1) → Bool, vl gs u (n + 1 + p) = c
  m2 : ∀ p g, gs[p]? = some g → ∀ j, j < n + 1 + p →
    ¬ ∀ u : Fin (n + 1) → Bool, vl gs u (n + 1 + p) = vl gs u j
  nored : ¬ Red n gs o

section

variable {n : ℕ} {gs : List Gate} {o : ℕ}

theorem Min.out (M : Min n gs o) (i : Fin (n + 1)) (b c : Bool) :
    stF n gs i b o ≠ Stat.const c := by
  intro h
  obtain ⟨y, y', hne⟩ := M.hnc i b
  exact hne ((st_val_const n gs M.hcl i b o c h y).trans
    (st_val_const n gs M.hcl i b o c h y').symm)

theorem Min.pass (M : Min n gs o) (i : Fin (n + 1)) (b : Bool) :
    ∃ j, CleanL n (passG n gs i b) ∧
      ∀ y : Fin n → Bool, vl (passG n gs i b) y j = vl gs (ins i b y) o := by
  cases hst : stF n gs i b o with
  | const c => exact absurd hst (M.out i b c)
  | wire j =>
    refine ⟨j, ?_, fun y => (st_val_wire n gs M.hcl i b o j hst y).symm⟩
    exact clean_elim n (List.ofFn fun _ : Fin n => false) (by simp) gs _ _
      (fun g hg => (clean_nok _ gs M.hcl g hg).1) (inv_at n i b _) (by intro p g hp; simp at hp)

theorem Min.nf4 (M : Min n gs o) (i : Fin (n + 1)) (b : Bool) (p1 p2 p3 p4 : ℕ) (h12 : p1 ≠ p2)
    (h13 : p1 ≠ p3) (h14 : p1 ≠ p4) (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) (h3 : RC n gs i b p3) (h4 : RC n gs i b p4) :
    False := by
  obtain ⟨j, hc, he⟩ := M.pass i b
  exact M.nored ⟨i, b, _, j, hc,
    four_count n gs M.hcl i b p1 p2 p3 p4 h12 h13 h14 h23 h24 h34 h1 h2 h3 h4, he⟩

/-- Three gates are touched and, after the pass, the old wire `p` is a new gate that agrees
with the old wire `j`, an earlier new wire: impossible. -/
theorem Min.ndup (M : Min n gs o) (i : Fin (n + 1)) (b : Bool) (p1 p2 p3 : ℕ) (h12 : p1 ≠ p2)
    (h13 : p1 ≠ p3) (h23 : p2 ≠ p3) (h1 : RC n gs i b p1) (h2 : RC n gs i b p2)
    (h3 : RC n gs i b p3) (p j q k : ℕ) (hq : stF n gs i b p = Stat.wire q) (hnq : n ≤ q)
    (hk : stF n gs i b j = Stat.wire k) (hkq : k < q)
    (heq : ∀ y : Fin n → Bool, vl gs (ins i b y) p = vl gs (ins i b y) j) : False := by
  obtain ⟨jo, hc, he⟩ := M.pass i b
  have h3c : (passG n gs i b).length + 3 ≤ gs.length :=
    three_count n gs M.hcl i b p1 p2 p3 h12 h13 h23 h1 h2 h3
  have hqv : q < n + (passG n gs i b).length := by
    have h := ((inv_stF n gs M.hcl i b (fun _ => false)).2 p).1
    rw [show (elim n gs (statAt n i b, [])).1.getD p (Stat.const false) = Stat.wire q from hq]
      at h
    exact h
  have heq1 : ∀ y : Fin n → Bool,
      vl (passG n gs i b) y (n + (q - n)) = vl (passG n gs i b) y k := by
    intro y
    rw [show n + (q - n) = q by omega, ← st_val_wire n gs M.hcl i b p q hq y,
      ← st_val_wire n gs M.hcl i b j k hk y]
    exact heq y
  obtain ⟨y, y', hne⟩ := M.hnc i b
  obtain ⟨gs2, o2, hc2, hl2, he2⟩ := drop_alias n (passG n gs i b) hc jo (q - n) k (by omega)
    (by omega) heq1 ⟨y, y', by rw [he y, he y']; exact hne⟩
  exact M.nored ⟨i, b, gs2, o2, hc2, by omega, fun y => by rw [he2 y, he y]⟩

theorem Min.reader (M : Min n gs o) (i : Fin (n + 1)) (B : ℕ → Prop) (hi : B i) (ho : ¬ B o) :
    ∃ p g, gs[p]? = some g ∧ ¬ B (n + 1 + p) ∧ ∃ a ∈ g.inputs, B a := by
  apply exists_reader (n + 1) i B hi gs o ho
  by_contra hns
  refine M.hdep i (fun _ => false) ?_
  exact (agree_wiresFrom (Function.update (fun _ => false) i (!false)) (fun _ => false) gs _ _ _
    (agree_inputs _ _)).2.2 o (by
      intro k hk
      have : k ≠ i := fun e => hns (e ▸ hk)
      simp [Function.update_of_ne this])

/-- A set `B` of wires of constant status containing the fixed input: two gates outside `B`
are touched. -/
theorem Min.cb (M : Min n gs o) (i : Fin (n + 1)) (b : Bool) (B : ℕ → Prop) (hi : B i)
    (hB : ∀ a, B a → IsC n gs i b a) :
    ∃ h1 h2, h1 ≠ h2 ∧ ¬ B (n + 1 + h1) ∧ ¬ B (n + 1 + h2) ∧ RC n gs i b h1 ∧ RC n gs i b h2 := by
  have ho : ¬ B o := fun h => by
    obtain ⟨c, hc⟩ := hB o h
    exact M.out i b c hc
  obtain ⟨h1, g1, hg1, hB1, a1, ha1, hBa1⟩ := M.reader i B hi ho
  have r1 : RC n gs i b h1 := ⟨g1, hg1, a1, ha1, hB a1 hBa1⟩
  by_cases hex : ∃ h2 g2, h2 ≠ h1 ∧ gs[h2]? = some g2 ∧ ¬ B (n + 1 + h2) ∧ ∃ a ∈ g2.inputs, B a
  · obtain ⟨h2, g2, hne, hg2, hB2, a2, ha2, hBa2⟩ := hex
    exact ⟨h1, h2, Ne.symm hne, hB1, hB2, r1, ⟨g2, hg2, a2, ha2, hB a2 hBa2⟩⟩
  by_cases hc1 : IsC n gs i b (n + 1 + h1)
  · obtain ⟨h2, g2, hg2, hB2, a2, ha2, hBa2⟩ := M.reader i (fun a => B a ∨ a = n + 1 + h1)
      (Or.inl hi) (fun h => h.elim ho (fun e => by
        obtain ⟨c, hc⟩ := hc1
        exact M.out i b c (by rw [e]; exact hc)))
    have hB2' : ¬ (B (n + 1 + h2) ∨ n + 1 + h2 = n + 1 + h1) := hB2
    have hBa2' : B a2 ∨ a2 = n + 1 + h1 := hBa2
    refine ⟨h1, h2, fun e => hB2' (Or.inr (by rw [e])), hB1, fun h => hB2' (Or.inl h), r1,
      g2, hg2, a2, ha2, ?_⟩
    rcases hBa2' with h | h
    · exact hB a2 h
    · rw [h]; exact hc1
  · exfalso
    obtain ⟨c1, hc1'⟩ := hB a1 hBa1
    obtain ⟨hop, _, w, hw, hwn⟩ := st_shape n gs M.hcl i b h1 g1 hg1 a1 ha1 c1 hc1'
      (fun c' h => hc1 ⟨c', h⟩)
    have hBw : ¬ B w := fun h => by
      obtain ⟨c, hc⟩ := hB w h
      exact hwn c hc
    have hwlt : w < n + 1 + h1 := (M.hcl h1 g1 hg1).lt w hw
    have hl1 : h1 < gs.length := (List.getElem?_eq_some_iff.1 hg1).1
    obtain ⟨u, hu⟩ := takes gs M.m1 w (by omega) (fixBit g1)
    apply M.hdep i u
    refine agree_B gs M.hcl _ _ B (o + 1) ?_ ?_ o (by omega) ho
    · intro j hj hBj
      rw [vl_input gs _ j hj, vl_input gs _ j hj]
      exact Function.update_of_ne
        (fun e => hBj (by rw [show j = (i : ℕ) from congrArg Fin.val e]; exact hi)) _ _
    · intro p g hp _ hBp hr hear
      obtain ⟨a, ha, hBa⟩ := hr
      have hp1 : p = h1 := by
        by_contra hne
        exact hex ⟨p, g, hne, hp, hBp, a, ha, hBa⟩
      rw [hp1] at hear ⊢
      rw [vl_abs gs M.hcl _ h1 g1 hg1 hop w hw (by rw [hear w hwlt hBw]; exact hu),
        vl_abs gs M.hcl u h1 g1 hg1 hop w hw hu]

/-- No two gates have constant status for the same fixing. -/
theorem Min.one_const (M : Min n gs o) (i : Fin (n + 1)) (b : Bool) (p q : ℕ) (hpq : p ≠ q)
    (gp gq : Gate) (hp : gs[p]? = some gp) (hq : gs[q]? = some gq)
    (cp : IsC n gs i b (n + 1 + p)) (cq : IsC n gs i b (n + 1 + q)) : False := by
  obtain ⟨h1, h2, h12, hB1, hB2, r1, r2⟩ := M.cb i b
    (fun a => a = (i : ℕ) ∨ a = n + 1 + p ∨ a = n + 1 + q) (Or.inl rfl) (by
      intro a ha
      rcases ha with e | e | e
      · rw [e]; exact ⟨b, stF_self n gs i b⟩
      · rw [e]; exact cp
      · rw [e]; exact cq)
  have hB1' : ¬ (n + 1 + h1 = (i : ℕ) ∨ n + 1 + h1 = n + 1 + p ∨ n + 1 + h1 = n + 1 + q) := hB1
  have hB2' : ¬ (n + 1 + h2 = (i : ℕ) ∨ n + 1 + h2 = n + 1 + p ∨ n + 1 + h2 = n + 1 + q) := hB2
  exact M.nf4 i b p q h1 h2 hpq (fun e => hB1' (Or.inr (Or.inl (by rw [e]))))
    (fun e => hB2' (Or.inr (Or.inl (by rw [e])))) (fun e => hB1' (Or.inr (Or.inr (by rw [e]))))
    (fun e => hB2' (Or.inr (Or.inr (by rw [e])))) h12
    (rc_of_const n gs M.hcl i b p gp hp cp) (rc_of_const n gs M.hcl i b q gq hq cq) r1 r2

theorem Min.reader_const (M : Min n gs o) (i : Fin (n + 1)) (p : ℕ) (g : Gate)
    (hp : gs[p]? = some g) (hr : (i : ℕ) ∈ g.inputs) : IsC n gs i (fixBit g) (n + 1 + p) :=
  const_read n gs M.hcl i _ p g hp i hr (stF_self n gs i _)

/-- No NOT gate reads an input. -/
theorem Min.no_not (M : Min n gs o) (i : Fin (n + 1)) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (hop : g.op = GateOp.not) (hr : (i : ℕ) ∈ g.inputs) : False := by
  have hin : g.inputs = [(i : ℕ)] := by
    rcases M.hcl p g hp with ⟨_, j, _, hin⟩ | ⟨h, _⟩
    · rw [hin] at hr
      have e : (i : ℕ) = j := by simpa using hr
      rw [hin, e]
    · rcases h with h | h <;> rw [hop] at h <;> cases h
  have hN : ∀ b, IsC n gs i b (n + 1 + p) := fun b =>
    st_allconst n gs M.hcl i b p g hp (fun a ha => by
      rw [hin] at ha
      have e : a = (i : ℕ) := by simpa using ha
      rw [e]; exact ⟨b, stF_self n gs i b⟩)
  have hNv : ∀ b, stF n gs i b (n + 1 + p) = Stat.const (!b) := by
    intro b
    obtain ⟨c, hc⟩ := hN b
    have h1 := st_val_const n gs M.hcl i b (n + 1 + p) c hc (fun _ => false)
    have h2 : vl gs (ins i b fun _ => false) (i : ℕ) = b := by
      rw [vl_input gs _ i i.isLt]; simp [ins]
    have h3 : c = !b := by
      rw [← h1, vl_gate gs M.hcl _ p g hp, hop, hin]
      simp [GateOp.eval, h2]
    rw [hc, h3]
  have ho : ¬ (o = (i : ℕ) ∨ o = n + 1 + p) := by
    intro h
    rcases h with e | e
    · exact M.out i false false (by rw [e]; exact stF_self n gs i false)
    · exact M.out i false _ (by rw [e]; exact hNv false)
  obtain ⟨q, gq, hq, hBq, a, ha, hBa⟩ :=
    M.reader i (fun a => a = (i : ℕ) ∨ a = n + 1 + p) (Or.inl rfl) ho
  have hBq' : ¬ (n + 1 + q = (i : ℕ) ∨ n + 1 + q = n + 1 + p) := hBq
  have hBa' : a = (i : ℕ) ∨ a = n + 1 + p := hBa
  have hpq : p ≠ q := fun e => hBq' (Or.inr (by rw [e]))
  have hcq : ∃ b, IsC n gs i b (n + 1 + q) := by
    rcases hBa' with e | e
    · exact ⟨fixBit gq, M.reader_const i q gq hq (e ▸ ha)⟩
    · refine ⟨!fixBit gq, const_read n gs M.hcl i _ q gq hq (n + 1 + p) (e ▸ ha) ?_⟩
      rw [hNv]; simp
  obtain ⟨b0, hb0⟩ := hcq
  exact M.one_const i b0 p q hpq g gq hp hq (hN b0) hb0

/-- The only readers of input `X` are the gates `p` and `q`. If `q` agrees on `u` and on `u`
with `X` flipped, or nothing reads `q`, then `p` has the value of `X` on `u`. -/
theorem Min.forced (M : Min n gs o) (X : Fin (n + 1)) (p q : ℕ) (gp : Gate)
    (hp : gs[p]? = some gp) (hXp : (X : ℕ) ∈ gp.inputs)
    (hR : ∀ p' g', gs[p']? = some g' → (X : ℕ) ∈ g'.inputs → p' = p ∨ p' = q)
    (hqo : o ≠ n + 1 + q) (u : Fin (n + 1) → Bool)
    (hq : vl gs (Function.update u X (!u X)) (n + 1 + q) = vl gs u (n + 1 + q) ∨
      ∀ (p' : ℕ) (g' : Gate), gs[p']? = some g' → (n + 1 + q) ∉ g'.inputs) :
    vl gs u (n + 1 + p) = u X := by
  by_contra hne
  have hX : vl gs u X = u X := vl_input gs u X X.isLt
  have hX' : vl gs (Function.update u X (!u X)) X = !u X := by
    rw [vl_input gs _ X X.isLt]; simp
  have key : vl gs (Function.update u X (!u X)) (n + 1 + p) = vl gs u (n + 1 + p) := by
    rcases M.hcl p gp hp with ⟨hopn, _⟩ | ⟨hop, j, k, _, _, hin⟩
    · exact (M.no_not X p gp hp hopn hXp).elim
    · have e1 : ∀ v : Fin (n + 1) → Bool,
          vl gs v (n + 1 + p) = gp.op.eval [vl gs v j, vl gs v k] := by
        intro v
        rw [vl_gate gs M.hcl v p gp hp, hin]
        rfl
      rw [e1 u] at hne
      rw [e1 u, e1 (Function.update u X (!u X))]
      have hjk : (X : ℕ) = j ∨ (X : ℕ) = k := by rw [hin] at hXp; simpa using hXp
      rcases hjk with e | e
      · rw [← e, hX] at hne
        rw [← e, hX', hX]
        revert hne
        generalize vl gs (Function.update u X (!u X)) k = w'
        generalize vl gs u k = w
        generalize u X = x
        rcases hop with hop | hop <;> rw [hop] <;> cases x <;> cases w <;> cases w' <;>
          simp [GateOp.eval]
      · rw [← e, hX] at hne
        rw [← e, hX', hX]
        revert hne
        generalize vl gs (Function.update u X (!u X)) j = w'
        generalize vl gs u j = w
        generalize u X = x
        rcases hop with hop | hop <;> rw [hop] <;> cases x <;> cases w <;> cases w' <;>
          simp [GateOp.eval]
  apply M.hdep X u
  refine agree_B gs M.hcl _ _ (fun a => a = (X : ℕ) ∨ a = n + 1 + q) (o + 1) ?_ ?_ o (by omega) ?_
  · intro j hj hBj
    have hBj' : ¬ (j = (X : ℕ) ∨ j = n + 1 + q) := hBj
    rw [vl_input gs _ j hj, vl_input gs _ j hj]
    exact Function.update_of_ne (fun e => hBj' (Or.inl (congrArg Fin.val e))) _ _
  · intro p' g' hp' _ hB' hr hear
    have hB'' : ¬ (n + 1 + p' = (X : ℕ) ∨ n + 1 + p' = n + 1 + q) := hB'
    obtain ⟨a, ha, hBa⟩ := hr
    have hBa' : a = (X : ℕ) ∨ a = n + 1 + q := hBa
    by_cases hx : (X : ℕ) ∈ g'.inputs
    · rcases hR p' g' hp' hx with e | e
      · rw [e]; exact key
      · exact absurd (Or.inr (by rw [e])) hB''
    · rcases hq with hq | hq
      · apply vl_congr gs M.hcl _ _ p' g' hp'
        intro a' ha'
        by_cases e1 : a' = n + 1 + q
        · rw [e1]; exact hq
        · exact hear a' ((M.hcl p' g' hp').lt a' ha')
            (fun hb => (hb : a' = (X : ℕ) ∨ a' = n + 1 + q).elim (fun e => hx (e ▸ ha')) e1)
      · rcases hBa' with e | e
        · exact absurd (e ▸ ha) hx
        · exact absurd (e ▸ ha) (hq p' g' hp')
  · exact fun (h : o = (X : ℕ) ∨ o = n + 1 + q) => h.elim
      (fun e => M.out X false false (by rw [e]; exact stF_self n gs X false)) hqo

/-- Flip input `Z`. Outside the wire set `B` only the gates `ha`, `hb` read `B`; `ha` has an
input outside `B` at its absorbing value and the inputs of `hb` in `B` agree: impossible. -/
theorem Min.block2 (M : Min n gs o) (Z : Fin (n + 1)) (B : ℕ → Prop) (hZ : B Z) (ho : ¬ B o)
    (u : Fin (n + 1) → Bool) (ha hb : ℕ) (ga gb : Gate) (hga : gs[ha]? = some ga)
    (hgb : gs[hb]? = some gb)
    (hout : ∀ p' g', gs[p']? = some g' → ¬ B (n + 1 + p') → (∃ a ∈ g'.inputs, B a) →
      p' = ha ∨ p' = hb)
    (hopa : ga.op = GateOp.and ∨ ga.op = GateOp.or) (w : ℕ) (hw : w ∈ ga.inputs) (hBw : ¬ B w)
    (hv : vl gs u w = fixBit ga)
    (hagree : ∀ a ∈ gb.inputs, B a → vl gs (Function.update u Z (!u Z)) a = vl gs u a) :
    False := by
  apply M.hdep Z u
  refine agree_B gs M.hcl _ _ B (o + 1) ?_ ?_ o (by omega) ho
  · intro j hj hBj
    rw [vl_input gs _ j hj, vl_input gs _ j hj]
    exact Function.update_of_ne
      (fun e => hBj (by rw [show j = (Z : ℕ) from congrArg Fin.val e]; exact hZ)) _ _
  · intro p' g' hp' _ hB' hr hear
    rcases hout p' g' hp' hB' hr with e | e
    · rw [e] at hear ⊢
      have hwlt : w < n + 1 + ha := (M.hcl ha ga hga).lt w hw
      rw [vl_abs gs M.hcl _ ha ga hga hopa w hw (by rw [hear w hwlt hBw]; exact hv),
        vl_abs gs M.hcl u ha ga hga hopa w hw hv]
    · rw [e] at hear ⊢
      apply vl_congr gs M.hcl _ _ hb gb hgb
      intro a haa
      by_cases hBa : B a
      · exact hagree a haa hBa
      · exact hear a ((M.hcl hb gb hgb).lt a haa) hBa

/-- A wire outside `B` that changes when input `Z` is flipped comes after some gate outside `B`
that reads `B`. -/
theorem Min.before (M : Min n gs o) (Z : Fin (n + 1)) (B : ℕ → Prop) (hZ : B Z)
    (u : Fin (n + 1) → Bool) (w : ℕ) (hBw : ¬ B w)
    (hne : vl gs (Function.update u Z (!u Z)) w ≠ vl gs u w) :
    ∃ p' g', gs[p']? = some g' ∧ n + 1 + p' ≤ w ∧ ¬ B (n + 1 + p') ∧ ∃ a ∈ g'.inputs, B a := by
  by_contra hno
  apply hne
  refine agree_B gs M.hcl _ _ B (w + 1) ?_ ?_ w (by omega) hBw
  · intro j hj hBj
    rw [vl_input gs _ j hj, vl_input gs _ j hj]
    exact Function.update_of_ne
      (fun e => hBj (by rw [show j = (Z : ℕ) from congrArg Fin.val e]; exact hZ)) _ _
  · intro p' g' hp' hlt hB' hr _
    exact (hno ⟨p', g', hp', by omega, hB', hr⟩).elim

/-- The gate `G` is an AND or OR of the inputs `X` and `Y`: another gate reads `X`. -/
theorem Min.second (M : Min n gs o) (X Y : Fin (n + 1)) (hXY : X ≠ Y) (pG : ℕ) (gG : Gate)
    (hG : gs[pG]? = some gG) (hop : gG.op = GateOp.and ∨ gG.op = GateOp.or)
    (hY : (Y : ℕ) ∈ gG.inputs) :
    ∃ r gr, r ≠ pG ∧ gs[r]? = some gr ∧ (X : ℕ) ∈ gr.inputs := by
  by_contra hno
  have hu : ∀ v : Fin (n + 1) → Bool, v Y = fixBit gG → vl gs v (n + 1 + pG) = fixBit gG :=
    fun v hv => vl_abs gs M.hcl v pG gG hG hop Y hY (by rw [vl_input gs v Y Y.isLt]; exact hv)
  apply M.hdep X (fun _ => fixBit gG)
  refine agree_B gs M.hcl _ _ (fun a => a = (X : ℕ)) (o + 1) ?_ ?_ o (by omega) ?_
  · intro j hj hBj
    have hBj' : ¬ (j = (X : ℕ)) := hBj
    rw [vl_input gs _ j hj, vl_input gs _ j hj]
    exact Function.update_of_ne (fun e => hBj' (congrArg Fin.val e)) _ _
  · intro p g hp _ _ hr _
    obtain ⟨a, ha, hBa⟩ := hr
    have hBa' : a = (X : ℕ) := hBa
    have hpG : p = pG := by
      by_contra hne
      exact hno ⟨p, g, hne, hp, hBa' ▸ ha⟩
    rw [hpG]
    rw [hu _ (by rw [Function.update_of_ne hXY.symm]), hu _ rfl]
  · exact fun (e : o = (X : ℕ)) => M.out X false false (by rw [e]; exact stF_self n gs X false)

/-- The gate `G` is an AND or OR of the inputs `X` and `Y`: exactly one other gate `r` reads
`X`. It is an AND or OR gate with the other absorbing value, and it does not read `G`. -/
theorem Min.side (M : Min n gs o) (X Y : Fin (n + 1)) (hXY : X ≠ Y) (pG : ℕ) (gG : Gate)
    (hG : gs[pG]? = some gG) (hop : gG.op = GateOp.and ∨ gG.op = GateOp.or)
    (hX : (X : ℕ) ∈ gG.inputs) (hY : (Y : ℕ) ∈ gG.inputs) :
    ∃ r gr, r ≠ pG ∧ gs[r]? = some gr ∧ (X : ℕ) ∈ gr.inputs ∧
      (∀ p' g', gs[p']? = some g' → (X : ℕ) ∈ g'.inputs → p' = r ∨ p' = pG) ∧
      IsC n gs X (!fixBit gG) (n + 1 + r) ∧ fixBit gr = !fixBit gG ∧
      (gr.op = GateOp.and ∨ gr.op = GateOp.or) ∧ (n + 1 + pG) ∉ gr.inputs := by
  have cG : IsC n gs X (fixBit gG) (n + 1 + pG) := M.reader_const X pG gG hG hX
  obtain ⟨r, gr, hrG, hr, hXr⟩ := M.second X Y hXY pG gG hG hop hY
  have ncr : ¬ IsC n gs X (fixBit gG) (n + 1 + r) :=
    fun h => M.one_const X _ pG r (Ne.symm hrG) gG gr hG hr cG h
  have cr := M.reader_const X r gr hr hXr
  have hfr : fixBit gr = !fixBit gG := by
    by_contra hne
    apply ncr
    have e : fixBit gr = fixBit gG := by
      revert hne
      cases fixBit gr <;> cases fixBit gG <;> simp
    rw [← e]; exact cr
  have cr' : IsC n gs X (!fixBit gG) (n + 1 + r) := by rw [← hfr]; exact cr
  refine ⟨r, gr, hrG, hr, hXr, ?_, cr', hfr, ?_, ?_⟩
  · intro p' g' hp' hx
    by_contra hne
    have h1 : p' ≠ r := fun e => hne (Or.inl e)
    have h2 : p' ≠ pG := fun e => hne (Or.inr e)
    have cp := M.reader_const X p' g' hp' hx
    by_cases e : fixBit g' = fixBit gG
    · rw [e] at cp
      exact M.one_const X _ pG p' (Ne.symm h2) gG g' hG hp' cG cp
    · have e' : fixBit g' = !fixBit gG := by
        revert e
        cases fixBit g' <;> cases fixBit gG <;> simp
      rw [e'] at cp
      exact M.one_const X _ r p' (Ne.symm h1) gr g' hr hp' cr' cp
  · rcases M.hcl r gr hr with ⟨hopn, _⟩ | ⟨h, _⟩
    · exact (M.no_not X r gr hr hopn hXr).elim
    · exact h
  · intro hGr
    obtain ⟨c0, hc0⟩ := cG
    obtain ⟨_, _, w, hw, hwn⟩ := st_shape n gs M.hcl X (fixBit gG) r gr hr (n + 1 + pG) hGr c0 hc0
      (fun c' h => ncr ⟨c', h⟩)
    rcases two_inputs (M.hcl r gr hr) (X : ℕ) (n + 1 + pG) w hXr hGr
      (by have := X.isLt; omega) hw with e | e
    · exact hwn _ (by rw [e]; exact stF_self n gs X _)
    · exact hwn c0 (by rw [e]; exact hc0)

/-- No gate is an AND or OR of two distinct inputs. -/
theorem Min.pair_false (M : Min n gs o) (X Y : Fin (n + 1)) (hXY : X ≠ Y) (pG : ℕ) (gG : Gate)
    (hG : gs[pG]? = some gG) (hop : gG.op = GateOp.and ∨ gG.op = GateOp.or)
    (hX : (X : ℕ) ∈ gG.inputs) (hY : (Y : ℕ) ∈ gG.inputs) : False := by
  have hXYn : (X : ℕ) ≠ (Y : ℕ) := fun e => hXY (Fin.ext e)
  obtain ⟨r, gr, hrG, hr, hXr, hRX, crX, hfr, hopr, hGr⟩ := M.side X Y hXY pG gG hG hop hX hY
  obtain ⟨r', gr', hr'G, hr', hYr', hRY, _, _, _, hGr'⟩ :=
    M.side Y X hXY.symm pG gG hG hop hY hX
  have cGX : IsC n gs X (fixBit gG) (n + 1 + pG) := M.reader_const X pG gG hG hX
  have cGY : IsC n gs Y (fixBit gG) (n + 1 + pG) := M.reader_const Y pG gG hG hY
  have hoX : o ≠ (X : ℕ) := fun e => M.out X false false (by rw [e]; exact stF_self n gs X false)
  have hoY : o ≠ (Y : ℕ) := fun e => M.out Y false false (by rw [e]; exact stF_self n gs Y false)
  have hoG : o ≠ n + 1 + pG := fun e => by
    have ⟨c, hc⟩ := cGX
    exact M.out X _ c (by rw [e]; exact hc)
  have hor : o ≠ n + 1 + r := fun e => by
    have ⟨c, hc⟩ := crX
    exact M.out X _ c (by rw [e]; exact hc)
  have hGv : ∀ (Z : Fin (n + 1)) (v : Fin (n + 1) → Bool), (Z : ℕ) ∈ gG.inputs →
      v Z = fixBit gG → vl gs v (n + 1 + pG) = fixBit gG :=
    fun Z v hZ hv => vl_abs gs M.hcl v pG gG hG hop Z hZ (by rw [vl_input gs v Z Z.isLt]; exact hv)
  have hrX : ∀ v : Fin (n + 1) → Bool, v X = fixBit gr → vl gs v (n + 1 + r) = fixBit gr :=
    fun v hv => vl_abs gs M.hcl v r gr hr hopr X hXr (by rw [vl_input gs v X X.isLt]; exact hv)
  have hGin : ∀ w ∈ gG.inputs, w = (X : ℕ) ∨ w = (Y : ℕ) :=
    fun w hw => two_inputs (M.hcl pG gG hG) X Y w hX hY hXYn hw
  have fX : ∀ u : Fin (n + 1) → Bool, u Y = fixBit gG → vl gs u (n + 1 + r) = u X := fun u hu =>
    M.forced X r pG gr hr hXr hRX hoG u (Or.inl (by
      rw [hGv Y _ hY (by rw [Function.update_of_ne hXY.symm]; exact hu), hGv Y u hY hu]))
  have hex1 : ∃ (h1 : ℕ) (g1 : Gate), gs[h1]? = some g1 ∧ (n + 1 + pG) ∈ g1.inputs := by
    by_contra hno
    refine M.m2 r gr hr X (by have := X.isLt; omega) (fun u => ?_)
    rw [vl_input gs u X X.isLt]
    exact M.forced X r pG gr hr hXr hRX hoG u
      (Or.inr (fun p' g' hp' hin => hno ⟨p', g', hp', hin⟩))
  obtain ⟨h1, g1, hg1, hGh1⟩ := hex1
  have h1G : h1 ≠ pG := fun e => by
    have := (M.hcl h1 g1 hg1).lt _ hGh1
    omega
  have h1r : h1 ≠ r := fun e => hGr (gate_eq hg1 hr e ▸ hGh1)
  have h1r' : h1 ≠ r' := fun e => hGr' (gate_eq hg1 hr' e ▸ hGh1)
  by_cases hrr : r = r'
  swap
  · by_cases hrc : RC n gs Y (fixBit gG) r
    · exact M.nf4 Y (fixBit gG) pG r' h1 r (Ne.symm hr'G) (Ne.symm h1G) (Ne.symm hrG)
        (Ne.symm h1r') (Ne.symm hrr) h1r ⟨gG, hG, Y, hY, _, stF_self n gs Y _⟩
        ⟨gr', hr', Y, hYr', _, stF_self n gs Y _⟩ ⟨g1, hg1, _, hGh1, cGY⟩ hrc
    · obtain ⟨q, hnq, hq⟩ := st_fresh n gs M.hcl Y (fixBit gG) r gr hr
        (fun a ha c hc => hrc ⟨gr, hr, a, ha, c, hc⟩)
      obtain ⟨k, hk, hkX⟩ := st_other n gs Y (fixBit gG) X hXY
      refine M.ndup Y (fixBit gG) pG r' h1 (Ne.symm hr'G) (Ne.symm h1G) (Ne.symm h1r')
        ⟨gG, hG, Y, hY, _, stF_self n gs Y _⟩ ⟨gr', hr', Y, hYr', _, stF_self n gs Y _⟩
        ⟨g1, hg1, _, hGh1, cGY⟩ (n + 1 + r) X q k hq hnq hkX (by omega) (fun y => ?_)
      rw [vl_input gs _ X X.isLt]
      exact fX _ (by simp [ins])
  · have hRY' : ∀ p' g', gs[p']? = some g' → (Y : ℕ) ∈ g'.inputs → p' = r ∨ p' = pG := by
      intro p' g' hp' hy
      rw [hrr]; exact hRY p' g' hp' hy
    have hex2 : ∃ (h2 : ℕ) (g2 : Gate), gs[h2]? = some g2 ∧ (n + 1 + r) ∈ g2.inputs := by
      by_contra hno
      refine M.m2 pG gG hG X (by have := X.isLt; omega) (fun u => ?_)
      rw [vl_input gs u X X.isLt]
      exact M.forced X pG r gG hG hX (fun p' g' hp' hx => (hRX p' g' hp' hx).symm) hor u
        (Or.inr (fun p' g' hp' hin => hno ⟨p', g', hp', hin⟩))
    obtain ⟨h2, g2, hg2, hrh2⟩ := hex2
    have hrG' : (n + 1 + r) ∉ gG.inputs := fun h => by
      rcases hGin _ h with e | e
      · have := X.isLt; omega
      · have := Y.isLt; omega
    have h2r : h2 ≠ r := fun e => by
      have := (M.hcl h2 g2 hg2).lt _ hrh2
      omega
    have h2G : h2 ≠ pG := fun e => hrG' (gate_eq hg2 hG e ▸ hrh2)
    have h1u : ∀ p' g', gs[p']? = some g' → (n + 1 + pG) ∈ g'.inputs → p' = h1 := by
      intro p' g' hp' hin
      by_contra hne
      have e1 : p' ≠ pG := fun e => by
        have := (M.hcl p' g' hp').lt _ hin
        omega
      have e2 : p' ≠ r := fun e => hGr (gate_eq hp' hr e ▸ hin)
      exact M.nf4 X (fixBit gG) pG r h1 p' (Ne.symm hrG) (Ne.symm h1G) (Ne.symm e1)
        (Ne.symm h1r) (Ne.symm e2) (Ne.symm hne) ⟨gG, hG, X, hX, _, stF_self n gs X _⟩
        ⟨gr, hr, X, hXr, _, stF_self n gs X _⟩ ⟨g1, hg1, _, hGh1, cGX⟩ ⟨g', hp', _, hin, cGX⟩
    have h2u : ∀ p' g', gs[p']? = some g' → (n + 1 + r) ∈ g'.inputs → p' = h2 := by
      intro p' g' hp' hin
      by_contra hne
      have e1 : p' ≠ pG := fun e => hrG' (gate_eq hp' hG e ▸ hin)
      have e2 : p' ≠ r := fun e => by
        have := (M.hcl p' g' hp').lt _ hin
        omega
      exact M.nf4 X (!fixBit gG) pG r h2 p' (Ne.symm hrG) (Ne.symm h2G) (Ne.symm e1)
        (Ne.symm h2r) (Ne.symm e2) (Ne.symm hne) ⟨gG, hG, X, hX, _, stF_self n gs X _⟩
        ⟨gr, hr, X, hXr, _, stF_self n gs X _⟩ ⟨g2, hg2, _, hrh2, crX⟩ ⟨g', hp', _, hin, crX⟩
    have n1X : ¬ IsC n gs X (fixBit gG) (n + 1 + h1) :=
      fun h => M.one_const X _ pG h1 (Ne.symm h1G) gG g1 hG hg1 cGX h
    have n2X : ¬ IsC n gs X (!fixBit gG) (n + 1 + h2) :=
      fun h => M.one_const X _ r h2 (Ne.symm h2r) gr g2 hr hg2 crX h
    have ⟨cg, hcg⟩ := cGX
    have ⟨cr, hcr⟩ := crX
    obtain ⟨hop1, hf1, w1, hw1, hw1n⟩ := st_shape n gs M.hcl X (fixBit gG) h1 g1 hg1 _ hGh1 cg hcg
      (fun c' h => n1X ⟨c', h⟩)
    obtain ⟨hop2, hf2, w2, hw2, hw2n⟩ := st_shape n gs M.hcl X (!fixBit gG) h2 g2 hg2 _ hrh2 cr
      hcr (fun c' h => n2X ⟨c', h⟩)
    have hcgv : cg = fixBit gG := by
      have h := st_val_const n gs M.hcl X (fixBit gG) (n + 1 + pG) cg hcg (fun _ => false)
      rw [hGv X _ hX (by simp [ins])] at h
      exact h.symm
    have hcrv : cr = fixBit gr := by
      have h := st_val_const n gs M.hcl X (!fixBit gG) (n + 1 + r) cr hcr (fun _ => false)
      rw [hrX _ (by simp [ins, hfr])] at h
      exact h.symm
    have f1 : fixBit g1 = !fixBit gG := by
      rw [hcgv] at hf1
      revert hf1
      cases fixBit g1 <;> cases fixBit gG <;> simp
    have f2 : fixBit g2 = fixBit gG := by
      rw [hcrv, hfr] at hf2
      revert hf2
      cases fixBit g2 <;> cases fixBit gG <;> simp
    have h12 : h1 ≠ h2 := fun e => by
      have e' : g1 = g2 := gate_eq hg1 hg2 e
      rw [e', f2] at f1
      revert f1
      cases fixBit gG <;> simp
    have hr1 : (n + 1 + r) ∉ g1.inputs := fun h => h12 (h2u h1 g1 hg1 h)
    have hG2 : (n + 1 + pG) ∉ g2.inputs := fun h => h12 (h1u h2 g2 hg2 h).symm
    have hX1 : (X : ℕ) ∉ g1.inputs := fun h => (hRX h1 g1 hg1 h).elim h1r h1G
    have hY1 : (Y : ℕ) ∉ g1.inputs := fun h => (hRY' h1 g1 hg1 h).elim h1r h1G
    have hX2 : (X : ℕ) ∉ g2.inputs := fun h => (hRX h2 g2 hg2 h).elim h2r h2G
    have hY2 : (Y : ℕ) ∉ g2.inputs := fun h => (hRY' h2 g2 hg2 h).elim h2r h2G
    have hBw1X : ¬ (w1 = (X : ℕ) ∨ w1 = n + 1 + pG ∨ w1 = n + 1 + r) := by
      intro h
      rcases h with e | e | e
      · exact hX1 (e ▸ hw1)
      · exact hw1n cg (by rw [e]; exact hcg)
      · exact hr1 (e ▸ hw1)
    have hBw1Y : ¬ (w1 = (Y : ℕ) ∨ w1 = n + 1 + pG ∨ w1 = n + 1 + r) := by
      intro h
      rcases h with e | e | e
      · exact hY1 (e ▸ hw1)
      · exact hw1n cg (by rw [e]; exact hcg)
      · exact hr1 (e ▸ hw1)
    have hBw2X : ¬ (w2 = (X : ℕ) ∨ w2 = n + 1 + pG ∨ w2 = n + 1 + r) := by
      intro h
      rcases h with e | e | e
      · exact hX2 (e ▸ hw2)
      · exact hG2 (e ▸ hw2)
      · exact hw2n cr (by rw [e]; exact hcr)
    have hBw2Y : ¬ (w2 = (Y : ℕ) ∨ w2 = n + 1 + pG ∨ w2 = n + 1 + r) := by
      intro h
      rcases h with e | e | e
      · exact hY2 (e ▸ hw2)
      · exact hG2 (e ▸ hw2)
      · exact hw2n cr (by rw [e]; exact hcr)
    have hout : ∀ (Z : Fin (n + 1)),
        (∀ p' g', gs[p']? = some g' → (Z : ℕ) ∈ g'.inputs → p' = r ∨ p' = pG) →
        ∀ p' g', gs[p']? = some g' →
          ¬ (n + 1 + p' = (Z : ℕ) ∨ n + 1 + p' = n + 1 + pG ∨ n + 1 + p' = n + 1 + r) →
          (∃ a ∈ g'.inputs, a = (Z : ℕ) ∨ a = n + 1 + pG ∨ a = n + 1 + r) →
          p' = h1 ∨ p' = h2 := by
      intro Z hRZ p' g' hp' hB hr
      obtain ⟨a, ha, hBa⟩ := hr
      rcases hBa with e | e | e
      · exfalso
        rcases hRZ p' g' hp' (e ▸ ha) with e' | e'
        · exact hB (Or.inr (Or.inr (by rw [e'])))
        · exact hB (Or.inr (Or.inl (by rw [e'])))
      · exact Or.inl (h1u p' g' hp' (e ▸ ha))
      · exact Or.inr (h2u p' g' hp' (e ▸ ha))
    have hoBY : ¬ (o = (Y : ℕ) ∨ o = n + 1 + pG ∨ o = n + 1 + r) := by
      intro h
      rcases h with e | e | e
      · exact hoY e
      · exact hoG e
      · exact hor e
    have A2 : ∀ u : Fin (n + 1) → Bool, vl gs u w2 = fixBit gG → u X = fixBit gG → False := by
      intro u hv hx
      refine M.block2 Y (fun a => a = (Y : ℕ) ∨ a = n + 1 + pG ∨ a = n + 1 + r) (Or.inl rfl)
        hoBY u h2 h1 g2 g1 hg2 hg1 (fun p' g' hp' hB hr => (hout Y hRY' p' g' hp' hB hr).symm)
        hop2 w2 hw2 hBw2Y (by rw [f2]; exact hv) ?_
      intro a ha hBa
      rcases (hBa : a = (Y : ℕ) ∨ a = n + 1 + pG ∨ a = n + 1 + r) with e | e | e
      · exact absurd (e ▸ ha) hY1
      · rw [e, hGv X _ hX (by rw [Function.update_of_ne hXY]; exact hx), hGv X u hX hx]
      · exact absurd (e ▸ ha) hr1
    have A4 : ∀ u : Fin (n + 1) → Bool, vl gs u w1 = !fixBit gG → u X = !fixBit gG → False := by
      intro u hv hx
      refine M.block2 Y (fun a => a = (Y : ℕ) ∨ a = n + 1 + pG ∨ a = n + 1 + r) (Or.inl rfl)
        hoBY u h1 h2 g1 g2 hg1 hg2 (hout Y hRY') hop1 w1 hw1 hBw1Y (by rw [f1]; exact hv) ?_
      intro a ha hBa
      rcases (hBa : a = (Y : ℕ) ∨ a = n + 1 + pG ∨ a = n + 1 + r) with e | e | e
      · exact absurd (e ▸ ha) hY2
      · exact absurd (e ▸ ha) hG2
      · rw [e, hrX _ (by rw [Function.update_of_ne hXY, hfr]; exact hx),
          hrX u (by rw [hfr]; exact hx)]
    have hl1 : h1 < gs.length := (List.getElem?_eq_some_iff.1 hg1).1
    have hl2 : h2 < gs.length := (List.getElem?_eq_some_iff.1 hg2).1
    have hw1lt := (M.hcl h1 g1 hg1).lt w1 hw1
    have hw2lt := (M.hcl h2 g2 hg2).lt w2 hw2
    have lt12 : h1 < h2 := by
      obtain ⟨u, hu⟩ := takes gs M.m1 w2 (by omega) (fixBit gG)
      have hx : u X = !fixBit gG := by
        have h := A2 u hu
        revert h
        cases u X <;> cases fixBit gG <;> simp
      have hne : vl gs (Function.update u X (!u X)) w2 ≠ vl gs u w2 := fun e =>
        A2 _ (by rw [e]; exact hu) (by simp [hx])
      obtain ⟨p', g', hp', hle, hB', hr'⟩ := M.before X
        (fun a => a = (X : ℕ) ∨ a = n + 1 + pG ∨ a = n + 1 + r) (Or.inl rfl) u w2 hBw2X hne
      rcases hout X hRX p' g' hp' hB' hr' with e | e
      · rw [e] at hle; omega
      · rw [e] at hle; omega
    have lt21 : h2 < h1 := by
      obtain ⟨u, hu⟩ := takes gs M.m1 w1 (by omega) (!fixBit gG)
      have hx : u X = fixBit gG := by
        have h := A4 u hu
        revert h
        cases u X <;> cases fixBit gG <;> simp
      have hne : vl gs (Function.update u X (!u X)) w1 ≠ vl gs u w1 := fun e =>
        A4 _ (by rw [e]; exact hu) (by simp [hx])
      obtain ⟨p', g', hp', hle, hB', hr'⟩ := M.before X
        (fun a => a = (X : ℕ) ∨ a = n + 1 + pG ∨ a = n + 1 + r) (Or.inl rfl) u w1 hBw1X hne
      rcases hout X hRX p' g' hp' hB' hr' with e | e
      · rw [e] at hle; omega
      · rw [e] at hle; omega
    omega

/-- The hypotheses are contradictory. -/
theorem Min.contra (M : Min n gs o) : False := by
  have hg0 : ∃ g0, gs[0]? = some g0 := by
    cases hgs : gs with
    | nil =>
      exfalso
      obtain ⟨p, g, hp, _⟩ := M.reader 0 (fun a => a = ((0 : Fin (n + 1)) : ℕ)) rfl
        (fun (e : o = ((0 : Fin (n + 1)) : ℕ)) =>
          M.out 0 false false (by rw [e]; exact stF_self n gs 0 false))
      rw [hgs] at hp
      simp at hp
    | cons g _ => exact ⟨g, rfl⟩
  obtain ⟨g0, h0⟩ := hg0
  rcases M.hcl 0 g0 h0 with ⟨hop, j, hj, hin⟩ | ⟨hop, j, k, hj, hk, hin⟩
  · exact M.no_not ⟨j, by omega⟩ 0 g0 h0 hop (by rw [hin]; simp)
  · by_cases hjk : j = k
    · refine M.m2 0 g0 h0 j (by omega) (fun u => ?_)
      rw [vl_gate gs M.hcl u 0 g0 h0, hin, hjk]
      rcases hop with h | h <;> rw [h] <;> simp [GateOp.eval]
    · exact M.pair_false ⟨j, by omega⟩ ⟨k, by omega⟩ (fun e => hjk (congrArg Fin.val e)) 0 g0 h0
        hop (by rw [hin]; simp) (by rw [hin]; simp)

end

/-! ## Parity -/

/-- A clean circuit for parity or its complement on `n + 1` inputs has at least `4 n` gates. -/
theorem par_lower4 : ∀ (n : ℕ) (c : Bool) (s : ℕ),
    HasClean (n + 1) (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) c) s → 4 * n ≤ s := by
  intro n
  induction n with
  | zero => intro c s _; omega
  | succ n ih =>
    intro c s h
    classical
    have hex : ∃ t, HasClean (n + 1 + 1)
        (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c) t := ⟨s, h⟩
    obtain ⟨gs, o, hcl, hsz, hev⟩ := Nat.find_spec hex
    have hfs : Nat.find hex ≤ s := Nat.find_min' hex h
    have hev' : ∀ x : Fin (n + 1 + 1) → Bool, vl gs x o = xor (par (n + 1 + 1) x) c := hev
    have hmin : ∀ (gs' : List Gate) (o' : ℕ), CleanL (n + 1 + 1) gs' →
        (∀ x : Fin (n + 1 + 1) → Bool, vl gs' x o' = xor (par (n + 1 + 1) x) c) →
        gs.length ≤ gs'.length := by
      intro gs' o' hc' he'
      by_contra hlt
      exact Nat.find_min hex (m := gs'.length) (by omega) ⟨gs', o', hc', le_refl _, he'⟩
    suffices 4 * (n + 1) ≤ gs.length by omega
    by_contra hsmall
    have hncf : ∃ y y' : Fin (n + 1 + 1) → Bool, vl gs y o ≠ vl gs y' o := by
      refine ⟨Fin.snoc (fun _ => false) false, Fin.snoc (fun _ => false) true, ?_⟩
      rw [hev', hev', par_snoc, par_snoc]
      cases par (n + 1) (fun _ => false) <;> cases c <;> simp
    have M : Min (n + 1) gs o :=
      { hcl := hcl
        hdep := by
          intro i u
          rw [hev', hev', par_flip]
          cases par (n + 1 + 1) u <;> cases c <;> simp
        hnc := by
          intro i b
          refine ⟨Fin.snoc (fun _ => false) false, Fin.snoc (fun _ => false) true, ?_⟩
          rw [hev', hev', par_insertNth, par_insertNth, par_snoc, par_snoc]
          cases par n (fun _ => false) <;> cases b <;> cases c <;> simp
        m1 := by
          intro p g hp c' hall
          have hpl : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
          obtain ⟨gs', o', hc', hl', he'⟩ := drop_const (n + 1 + 1) gs hcl o p c' hpl hall hncf
          have := hmin gs' o' hc' (fun x => by rw [he' x]; exact hev' x)
          omega
        m2 := by
          intro p g hp j hj hall
          have hpl : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
          obtain ⟨gs', o', hc', hl', he'⟩ :=
            drop_alias (n + 1 + 1) gs hcl o p j hpl hj hall hncf
          have := hmin gs' o' hc' (fun x => by rw [he' x]; exact hev' x)
          omega
        nored := by
          rintro ⟨i, b, gs', o', hc', hl', he'⟩
          have h' : HasClean (n + 1)
              (fun y : Fin (n + 1) → Bool => xor (par (n + 1) y) (xor b c)) gs'.length :=
            ⟨gs', o', hc', le_refl _, fun y => by
              show vl gs' y o' = _
              rw [he' y, hev', par_insertNth, Bool.xor_assoc]⟩
          have := ih _ _ h'
          omega }
    exact M.contra

/-- Parity of `n` inputs needs at least `4 (n - 1)` gates. -/
theorem parity_lower4 : ∀ (n s : ℕ),
    HasCircuitSize n (fun x : Fin n → Bool =>
      decide ((Finset.univ.filter fun i : Fin n => x i = true).card % 2 = 1)) s →
    4 * (n - 1) ≤ s := by
  intro n s h
  cases n with
  | zero => omega
  | succ n =>
    have e : (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false)
        = fun x : Fin (n + 1) → Bool =>
          decide ((Finset.univ.filter fun i : Fin (n + 1) => x i = true).card % 2 = 1) := by
      funext x
      simp [par]
    have h' : HasCircuitSize (n + 1)
        (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false) s := by
      rw [e]; exact h
    have hnc : ∃ y y' : Fin (n + 1) → Bool,
        (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false) y
          ≠ (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false) y' := by
      refine ⟨Fin.snoc (fun _ => false) false, Fin.snoc (fun _ => false) true, ?_⟩
      simp only [par_snoc]
      simp
    have := par_lower4 n false s (clean_of (n + 1) _ s hnc h')
    omega

end PEqualNP.MetaComplexity.Helpers


/-!
# Relabelling the inputs of a circuit, and fixing many inputs with two-gate savings

Helper module (proofs only, no statement may use it).

* `relabel_size`: if `h` on `n` inputs has a circuit with at most `s` gates, then for every map
  `π : Fin n → Fin m` the function `x ↦ h (x ∘ π)` on `m` inputs has one too. The input wires
  of the circuit are renamed along `π` and the gate wires are shifted by `m - n`; a wire that
  does not exist stays one that does not exist, so every wire keeps its value.
* `dep_lower_set`: a function that depends on every input of a set `T` has no circuit with
  fewer than `|T| - 1` gates (L-meta-011 for a set of inputs).
* `gate_elim_at`: the two-gate elimination `gate_elim_two` at any input position, the arity
  kept: the restriction is `x ↦ f (update x p b)`.
* `fix_many`: fixing the inputs of a list `L` one at a time, each saving two gates, then the
  inputs of `T` all matter: at least `|T| + 2 |L| - 1` gates.
-/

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

/-- L-meta-011 for a set of inputs. -/
theorem dep_lower_set (n : ℕ) (f : (Fin n → Bool) → Bool) (T : Finset (Fin n))
    (hdep : ∀ i ∈ T, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : T.card ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : T ⊆ S := by
    intro i hiT
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i hiT
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS] at hc
  have := Finset.card_le_card hall
  omega

theorem snoc_swap (n : ℕ) (p : Fin (n + 1)) (x : Fin (n + 1) → Bool) (b : Bool) :
    (Fin.snoc (fun j : Fin n => x (Equiv.swap p (Fin.last n) j.castSucc)) b :
        Fin (n + 1) → Bool) ∘ (Equiv.swap p (Fin.last n))
      = Function.update x p b := by
  funext j
  simp only [Function.comp_apply]
  by_cases hj : j = p
  · subst hj
    rw [Equiv.swap_apply_left, Fin.snoc_last, Function.update_self]
  · have hl : Equiv.swap p (Fin.last n) j ≠ Fin.last n := by
      intro e
      apply hj
      have := congrArg (Equiv.swap p (Fin.last n)) e
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
    obtain ⟨t, ht⟩ := Fin.exists_castSucc_eq.2 hl
    rw [← ht, Fin.snoc_castSucc, ht, Equiv.swap_apply_self, Function.update_of_ne hj]

/-- Two-gate elimination at any input position, the arity kept. -/
theorem gate_elim_at (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (p : Fin (n + 1)) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∀ b : Bool, ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x p b) ≠ f (Function.update y p b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      HasCircuitSize (n + 1) (fun x => f (Function.update x p b)) s' := by
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap p (Fin.last n) with hσ
  have hg : HasCircuitSize (n + 1) (fun x => f (x ∘ σ)) s := relabel_size (⇑σ) f s h
  have hss : ∀ x : Fin (n + 1) → Bool, (x ∘ σ) ∘ σ = x := by
    intro x; funext j; simp [hσ, Equiv.swap_apply_self]
  have hsl : σ.symm (Fin.last n) = p := by
    rw [hσ, Equiv.symm_swap, Equiv.swap_apply_right]
  have hdep' : ∃ x : Fin (n + 1) → Bool,
      (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
        ≠ (fun x => f (x ∘ σ)) x := by
    obtain ⟨x0, hx0⟩ := hdep
    refine ⟨x0 ∘ σ, ?_⟩
    simp only
    rw [Function.update_comp_equiv, hsl, hss]
    have : (x0 ∘ ⇑σ) (Fin.last n) = x0 p := by
      simp [hσ, Equiv.swap_apply_right]
    rw [this]
    exact hx0
  have hnc' : ∀ b : Bool, ∃ y y' : Fin n → Bool,
      (fun x => f (x ∘ σ)) (Fin.snoc y b) ≠ (fun x => f (x ∘ σ)) (Fin.snoc y' b) := by
    intro b
    obtain ⟨x, y, hxy⟩ := hnc b
    refine ⟨fun j => x (σ j.castSucc), fun j => y (σ j.castSucc), ?_⟩
    simp only
    rw [snoc_swap, snoc_swap]
    exact hxy
  obtain ⟨b, s', hs, h'⟩ := gate_elim_two n _ s hdep' hnc' hg
  refine ⟨b, s', hs, ?_⟩
  have h'' := relabel_size (fun j : Fin n => σ j.castSucc) _ s' h'
  have e : (fun x : Fin (n + 1) → Bool =>
      (fun y : Fin n → Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
        (x ∘ fun j : Fin n => σ j.castSucc))
      = fun x => f (Function.update x p b) := by
    funext x
    simp only
    exact congrArg f (snoc_swap n p x b)
  rw [e] at h''
  exact h''

/-- Fixing the inputs of `L` in order, each with a two-gate saving, then every input of `T`
matters. Condition on `L`: for every assignment `a` and every split `L = pre ++ p :: post`,
the function depends on `p` among the inputs agreeing with `a` on `pre`. Condition on `T`: for
every `a` and `i ∈ T`, the function depends on `i` among the inputs agreeing with `a` on `L`. -/
theorem fix_many {N : ℕ} (T : Finset (Fin N)) (hT : T.Nonempty) :
    ∀ (L : List (Fin N)) (f : (Fin N → Bool) → Bool), L.Nodup → (∀ p ∈ L, p ∉ T) →
    (∀ (a : Fin N → Bool) (pre post : List (Fin N)) (p : Fin N), L = pre ++ p :: post →
      ∃ x : Fin N → Bool, (∀ q ∈ pre, x q = a q) ∧ f (Function.update x p (!x p)) ≠ f x) →
    (∀ (a : Fin N → Bool), ∀ i ∈ T, ∃ x : Fin N → Bool, (∀ q ∈ L, x q = a q) ∧
      f (Function.update x i (!x i)) ≠ f x) →
    ∀ s : ℕ, HasCircuitSize N f s → T.card + 2 * L.length ≤ s + 1 := by
  obtain ⟨i0, hi0⟩ := hT
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := i0.2; omega⟩
  intro L
  induction L with
  | nil =>
    intro f _ _ _ hC s h
    have := dep_lower_set (n + 1) f T (fun i hi => by
      obtain ⟨x, _, hx⟩ := hC (fun _ => false) i hi
      exact ⟨x, hx⟩) s h
    simpa using this
  | cons p L ih =>
    intro f hnd hdis hA hC s h
    have hpL : p ∉ L := (List.nodup_cons.1 hnd).1
    have hpT : p ∉ T := hdis p List.mem_cons_self
    have hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x := by
      obtain ⟨x, _, hx⟩ := hA (fun _ => false) [] L p rfl
      exact ⟨x, hx⟩
    have hnc : ∀ b : Bool, ∃ x y : Fin (n + 1) → Bool,
        f (Function.update x p b) ≠ f (Function.update y p b) := by
      intro b
      obtain ⟨x, hxa, hx⟩ := hC (fun _ => b) i0 hi0
      have hxp : x p = b := hxa p List.mem_cons_self
      have hi0p : i0 ≠ p := fun e => hpT (e ▸ hi0)
      refine ⟨Function.update x i0 (!x i0), x, ?_⟩
      have e1 : Function.update (Function.update x i0 (!x i0)) p b
          = Function.update x i0 (!x i0) :=
        Function.update_eq_self_iff.2 (by rw [Function.update_of_ne (Ne.symm hi0p), hxp])
      have e2 : Function.update x p b = x := Function.update_eq_self_iff.2 hxp.symm
      rw [e1, e2]
      exact hx
    obtain ⟨b, s', hs, h'⟩ := gate_elim_at n f p s hdep hnc h
    have := ih (fun x => f (Function.update x p b)) (List.nodup_cons.1 hnd).2
      (fun q hq => hdis q (List.mem_cons_of_mem _ hq)) ?_ ?_ s' h'
    · simp only [List.length_cons]; omega
    · intro a pre post p' hL
      obtain ⟨x, hxa, hx⟩ := hA (Function.update a p b) (p :: pre) post p' (by rw [hL]; rfl)
      have hxp : x p = b := by
        rw [hxa p List.mem_cons_self, Function.update_self]
      have hp' : p' ≠ p := by
        intro e; apply hpL; rw [← e, hL]; simp
      refine ⟨x, fun q hq => ?_, ?_⟩
      · have hqp : q ≠ p := by
          intro e; apply hpL; rw [← e, hL]; simp [hq]
        rw [hxa q (List.mem_cons_of_mem _ hq), Function.update_of_ne hqp]
      · have e1 : Function.update (Function.update x p' (!x p')) p b
            = Function.update x p' (!x p') :=
          Function.update_eq_self_iff.2 (by rw [Function.update_of_ne (Ne.symm hp'), hxp])
        have e2 : Function.update x p b = x := Function.update_eq_self_iff.2 hxp.symm
        show f _ ≠ f _
        rw [e1, e2]
        exact hx
    · intro a i hi
      obtain ⟨x, hxa, hx⟩ := hC (Function.update a p b) i hi
      have hxp : x p = b := by
        rw [hxa p List.mem_cons_self, Function.update_self]
      have hip : i ≠ p := fun e => hpT (e ▸ hi)
      refine ⟨x, fun q hq => ?_, ?_⟩
      · have hqp : q ≠ p := fun e => hpL (e ▸ hq)
        rw [hxa q (List.mem_cons_of_mem _ hq), Function.update_of_ne hqp]
      · have e1 : Function.update (Function.update x i (!x i)) p b
            = Function.update x i (!x i) :=
          Function.update_eq_self_iff.2 (by rw [Function.update_of_ne (Ne.symm hip), hxp])
        have e2 : Function.update x p b = x := Function.update_eq_self_iff.2 hxp.symm
        show f _ ≠ f _
        rw [e1, e2]
        exact hx

end PEqualNP.MetaComplexity.Helpers.PermInputs


/-!
# One-gate elimination at any input, the arity kept

Helper for `L-meta-104` (proofs only, no statement may use it). The one-gate elimination
`gate_elim` of `Elim.lean` fixes the last input; renaming the inputs by a transposition moves
any input to the last place, as `gate_elim_at` of `PermInputs.lean` does for two gates.
-/

namespace PEqualNP.MetaComplexity.Helpers.Forest

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers.PermInputs

/-- One-gate elimination at input `p` with the chosen value `b`, the arity kept. -/
theorem one_gate_at (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (p : Fin (n + 1)) (b : Bool)
    (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x p b) ≠ f (Function.update y p b))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize (n + 1) (fun x => f (Function.update x p b)) s := by
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap p (Fin.last n) with hσ
  have hg : HasCircuitSize (n + 1) (fun x => f (x ∘ σ)) (s + 1) := relabel_size (⇑σ) f _ h
  have hss : ∀ x : Fin (n + 1) → Bool, (x ∘ σ) ∘ σ = x := by
    intro x; funext j; simp [hσ, Equiv.swap_apply_self]
  have hsl : σ.symm (Fin.last n) = p := by
    rw [hσ, Equiv.symm_swap, Equiv.swap_apply_right]
  have hdep' : ∃ x : Fin (n + 1) → Bool,
      (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
        ≠ (fun x => f (x ∘ σ)) x := by
    obtain ⟨x0, hx0⟩ := hdep
    refine ⟨x0 ∘ σ, ?_⟩
    simp only
    rw [Function.update_comp_equiv, hsl, hss]
    have : (x0 ∘ ⇑σ) (Fin.last n) = x0 p := by
      simp [hσ, Equiv.swap_apply_right]
    rw [this]
    exact hx0
  have hnc' : ∃ y y' : Fin n → Bool,
      (fun x => f (x ∘ σ)) (Fin.snoc y b) ≠ (fun x => f (x ∘ σ)) (Fin.snoc y' b) := by
    obtain ⟨x, y, hxy⟩ := hnc
    refine ⟨fun j => x (σ j.castSucc), fun j => y (σ j.castSucc), ?_⟩
    simp only
    rw [snoc_swap, snoc_swap]
    exact hxy
  have h' := PEqualNP.MetaComplexity.Helpers.gate_elim n _ b s hdep' hnc' hg
  have h'' := relabel_size (fun j : Fin n => σ j.castSucc) _ s h'
  have e : (fun x : Fin (n + 1) → Bool =>
      (fun y : Fin n → Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
        (x ∘ fun j : Fin n => σ j.castSucc))
      = fun x => f (Function.update x p b) := by
    funext x
    simp only
    exact congrArg f (snoc_swap n p x b)
  rw [e] at h''
  exact h''

end PEqualNP.MetaComplexity.Helpers.Forest


/-!
# Reader patterns of an input in a least circuit: definitions and the least circuit

Helper for `L-meta-107`. Layer A of the reader-pattern tool, on the names of `Parity3.lean`
and `Parity4.lean` (`CleanL`, `vl`, `stF`, `passG`, `IsC`, `RC`). A least circuit is a clean
gate list of least length for a function; it has no constant gate, no gate equal to an earlier
wire, and no dead gate. Fixing an input to a constant saves every gate that reads a wire of
constant status (`save`), and a gate of constant status is read by a later gate (`Least.next`).
-/

namespace PEqualNP.MetaComplexity.Helpers.Readers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers
open PEqualNP.MetaComplexity.Helpers.PermInputs

/-! ## Definitions on functions -/

/-- The function depends on input `p`. -/
def Dep {m : ℕ} (f : (Fin m → Bool) → Bool) (p : Fin m) : Prop :=
  ∃ x : Fin m → Bool, f (Function.update x p (!x p)) ≠ f x

/-- The input `x` with inputs `p` and `q` set to `a` and `b`. -/
abbrev set2 {m : ℕ} (x : Fin m → Bool) (p : Fin m) (a : Bool) (q : Fin m) (b : Bool) :
    Fin m → Bool :=
  Function.update (Function.update x p a) q b

/-- A pair funnel: of the four restrictions of `f` to the values of `(p, q)`, the three other
than the one at `(a, b)` coincide. -/
def PairFunnel {m : ℕ} (f : (Fin m → Bool) → Bool) (p q : Fin m) : Prop :=
  ∃ a b : Bool, ∀ x : Fin m → Bool,
    f (set2 x p (!a) q b) = f (set2 x p a q (!b)) ∧
    f (set2 x p a q (!b)) = f (set2 x p (!a) q (!b))

/-- Fixing input `y` to `b` saves `k` gates out of `s`, the arity kept. -/
def Drop {m : ℕ} (f : (Fin m → Bool) → Bool) (y : Fin m) (b : Bool) (k s : ℕ) : Prop :=
  ∃ s' : ℕ, s' + k ≤ s ∧ HasCircuitSize m (fun x => f (Function.update x y b)) s'

/-- The input `y` pays: drops `(3, 3)`, or `(4, 2)`, or `(2, 4)` at the values false, true. -/
def Pays {m : ℕ} (f : (Fin m → Bool) → Bool) (y : Fin m) (s : ℕ) : Prop :=
  (Drop f y false 3 s ∧ Drop f y true 3 s) ∨ (Drop f y false 4 s ∧ Drop f y true 2 s) ∨
    (Drop f y false 2 s ∧ Drop f y true 4 s)

/-- Both restrictions at every input the function depends on are not constant. -/
def RestrNC {m : ℕ} (f : (Fin m → Bool) → Bool) : Prop :=
  ∀ p : Fin m, Dep f p → ∀ b : Bool, ∃ x y : Fin m → Bool,
    f (Function.update x p b) ≠ f (Function.update y p b)

/-- No two inputs the function depends on form a pair funnel. -/
def NoFunnel {m : ℕ} (f : (Fin m → Bool) → Bool) : Prop :=
  ∀ p q : Fin m, p ≠ q → Dep f p → Dep f q → ¬ PairFunnel f p q

/-! ## Layer A: the least circuit -/

/-- A clean circuit of least size for `f`. -/
structure Least (m : ℕ) (f : (Fin m → Bool) → Bool) (gs : List Gate) (o : ℕ) : Prop where
  hcl : CleanL m gs
  hev : ∀ x : Fin m → Bool, vl gs x o = f x
  hmin : ∀ (gs' : List Gate) (o' : ℕ), CleanL m gs' → (∀ x : Fin m → Bool, vl gs' x o' = f x) →
    gs.length ≤ gs'.length

/-- Gate `p` of `gs` reads wire `w`. -/
def Reads (gs : List Gate) (p w : ℕ) : Prop := ∃ g, gs[p]? = some g ∧ w ∈ g.inputs

/-! ## Small facts -/

theorem dep_nc {m : ℕ} {f : (Fin m → Bool) → Bool} {p : Fin m} (h : Dep f p) :
    ∃ x y : Fin m → Bool, f x ≠ f y := by
  obtain ⟨x, hx⟩ := h
  exact ⟨_, _, hx⟩

theorem Drop.mono {m : ℕ} {f : (Fin m → Bool) → Bool} {y : Fin m} {b : Bool} {k s k' s' : ℕ}
    (h : Drop f y b k s) (hk : k' ≤ k) (hs : s ≤ s') : Drop f y b k' s' := by
  obtain ⟨t, ht, hc⟩ := h
  exact ⟨t, by omega, hc⟩

/-- A clean gate list is a circuit. -/
theorem has_of_clean (k : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL k gs) :
    HasCircuitSize k (fun y => vl gs y o) gs.length := by
  refine ⟨⟨gs, o⟩, ?_, le_refl _, fun y => rfl⟩
  intro g hg
  exact (clean_nok k gs hcl g hg).1

theorem reads_lt {k : ℕ} {gs : List Gate} (hcl : CleanL k gs) {q w : ℕ} (h : Reads gs q w) :
    w < k + q := by
  obtain ⟨g, hg, hw⟩ := h
  exact (hcl q g hg).lt w hw

theorem reads_len {gs : List Gate} {q w : ℕ} (h : Reads gs q w) : q < gs.length := by
  obtain ⟨g, hg, _⟩ := h
  exact (List.getElem?_eq_some_iff.1 hg).1

theorem vl_beyond {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (w : ℕ) (h : k + gs.length ≤ w) :
    vl gs u w = false := by
  unfold vl
  exact List.getD_eq_default _ _ (by rw [length_wiresFrom]; simp; omega)

theorem vl_not {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u : Fin k → Bool) (q : ℕ) (g : Gate)
    (hq : gs[q]? = some g) (j : ℕ) (hop : g.op = GateOp.not) (hin : g.inputs = [j]) :
    vl gs u (k + q) = !vl gs u j := by
  rw [vl_gate gs hcl u q g hq, hop, hin]
  rfl

/-! ## A1: a least circuit exists -/

/-- A1. A function that is not constant and has a circuit has a least clean one. -/
theorem exists_least (m : ℕ) (f : (Fin m → Bool) → Bool) (s : ℕ)
    (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (h : HasCircuitSize m f s) :
    ∃ (gs : List Gate) (o : ℕ), Least m f gs o ∧ gs.length ≤ s := by
  classical
  have hc := clean_of m f s hnc h
  have hex : ∃ t, HasClean m f t := ⟨s, hc⟩
  obtain ⟨gs, o, hcl, hsz, hev⟩ := Nat.find_spec hex
  have hfs : Nat.find hex ≤ s := Nat.find_min' hex hc
  refine ⟨gs, o, ⟨hcl, hev, ?_⟩, by omega⟩
  intro gs' o' hc' he'
  have := Nat.find_min' hex ⟨gs', o', hc', le_refl _, he'⟩
  omega

/-! ## A2: a dead gate can be dropped -/

/-- A2. A gate that no gate reads and that is not the output can be dropped. -/
theorem drop_dead (k : ℕ) (gs : List Gate) (hcl : CleanL k gs) (o p : ℕ) (hp : p < gs.length)
    (ho : o ≠ k + p) (hno : ∀ q, ¬ Reads gs q (k + p))
    (hnc : ∃ y y' : Fin k → Bool, vl gs y o ≠ vl gs y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl gs y o := by
  obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hp⟩
  have hpos : 0 < k + p := by
    rcases hcl p g hg with ⟨_, j, hj, _⟩ | ⟨_, j, _, hj, _, _⟩ <;> omega
  let g0 : Gate := ⟨GateOp.and, [0, 0]⟩
  let gs' := gs.set p g0
  have hlen : gs'.length = gs.length := by simp [gs']
  have hget_p : gs'[p]? = some g0 := by simp [gs', hp]
  have hget_ne : ∀ r, r ≠ p → gs'[r]? = gs[r]? := by
    intro r hr
    simp [gs', Ne.symm hr]
  have hcl' : CleanL k gs' := by
    intro r g' hr'
    by_cases hrp : r = p
    · subst hrp
      rw [hget_p] at hr'
      cases hr'
      exact Or.inr ⟨Or.inl rfl, 0, 0, hpos, hpos, rfl⟩
    · rw [hget_ne r hrp] at hr'
      exact hcl r g' hr'
  have hagree : ∀ y : Fin k → Bool, ∀ w, w ≠ k + p → vl gs' y w = vl gs y w := by
    intro y w
    induction w using Nat.strong_induction_on with
    | _ w ih =>
      intro hw
      by_cases hwk : w < k
      · rw [vl_input gs' y w hwk, vl_input gs y w hwk]
      · obtain ⟨r, rfl⟩ : ∃ r, w = k + r := ⟨w - k, by omega⟩
        have hrp : r ≠ p := fun e => hw (by rw [e])
        cases hr : gs[r]? with
        | none =>
          have hl : gs.length ≤ r := List.getElem?_eq_none_iff.1 hr
          rw [vl_beyond gs' y _ (by omega), vl_beyond gs y _ (by omega)]
        | some g' =>
          have hr' : gs'[r]? = some g' := by rw [hget_ne r hrp]; exact hr
          rw [vl_gate gs' hcl' y r g' hr', vl_gate gs hcl y r g' hr]
          congr 1
          apply List.map_congr_left
          intro a ha
          have hlt := (hcl r g' hr).lt a ha
          exact ih a hlt (fun e => hno r ⟨g', hr, e ▸ ha⟩)
  have halias : ∀ y : Fin k → Bool, vl gs' y (k + p) = vl gs' y 0 := by
    intro y
    rw [vl_gate gs' hcl' y p g0 hget_p]
    simp [g0, GateOp.eval]
  have hnc' : ∃ y y' : Fin k → Bool, vl gs' y o ≠ vl gs' y' o := by
    obtain ⟨y, y', h⟩ := hnc
    exact ⟨y, y', by rw [hagree y o ho, hagree y' o ho]; exact h⟩
  obtain ⟨gs'', o'', hc'', hl'', he''⟩ :=
    drop_alias k gs' hcl' o p 0 (by omega) hpos halias hnc'
  exact ⟨gs'', o'', hc'', by omega, fun y => by rw [he'' y, hagree y o ho]⟩

/-! ## A3: no constant, no alias, no dead gate -/

section

variable {m : ℕ} {f : (Fin m → Bool) → Bool} {gs : List Gate} {o : ℕ}

theorem Least.ncv (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) :
    ∃ y y' : Fin m → Bool, vl gs y o ≠ vl gs y' o := by
  obtain ⟨x, y, h⟩ := hnc
  exact ⟨x, y, by rw [L.hev, L.hev]; exact h⟩

/-- A least circuit is no longer than any circuit for the function. -/
theorem Least.lower (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (s : ℕ)
    (h : HasCircuitSize m f s) : gs.length ≤ s := by
  obtain ⟨gs', o', hc', hl', he'⟩ := clean_of m f s hnc h
  have := L.hmin gs' o' hc' he'
  omega

/-- A3. No gate of a least circuit computes a constant. -/
theorem Least.no_const (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (p : ℕ)
    (hp : p < gs.length) (c : Bool) : ¬ ∀ u : Fin m → Bool, vl gs u (m + p) = c := by
  intro hall
  obtain ⟨gs', o', hc', hl', he'⟩ := drop_const m gs L.hcl o p c hp hall (L.ncv hnc)
  have := L.hmin gs' o' hc' (fun x => by rw [he' x]; exact L.hev x)
  omega

/-- A3. No gate of a least circuit computes the function of an earlier wire, inputs included. -/
theorem Least.no_alias (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (p : ℕ)
    (hp : p < gs.length) (j : ℕ) (hj : j < m + p) :
    ¬ ∀ u : Fin m → Bool, vl gs u (m + p) = vl gs u j := by
  intro hall
  obtain ⟨gs', o', hc', hl', he'⟩ := drop_alias m gs L.hcl o p j hp hj hall (L.ncv hnc)
  have := L.hmin gs' o' hc' (fun x => by rw [he' x]; exact L.hev x)
  omega

/-- A3. Every gate of a least circuit is the output or is read by a later gate. -/
theorem Least.live (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (p : ℕ)
    (hp : p < gs.length) (ho : o ≠ m + p) : ∃ q, p < q ∧ Reads gs q (m + p) := by
  by_contra hno
  have hno' : ∀ q, ¬ Reads gs q (m + p) := by
    intro q hq
    by_cases hpq : p < q
    · exact hno ⟨q, hpq, hq⟩
    · have := reads_lt L.hcl hq
      omega
  obtain ⟨gs', o', hc', hl', he'⟩ := drop_dead m gs L.hcl o p hp ho hno' (L.ncv hnc)
  have := L.hmin gs' o' hc' (fun x => by rw [he' x]; exact L.hev x)
  omega

/-- A3. An input the function depends on is read by some gate. -/
theorem Least.dep_read (L : Least m f gs o) (i : Fin m) (hd : Dep f i)
    (hnc : ∀ b : Bool, ∃ x y : Fin m → Bool,
      f (Function.update x i b) ≠ f (Function.update y i b)) : ∃ q, Reads gs q i := by
  by_contra hno
  have hno' : ∀ g ∈ gs, (i : ℕ) ∉ g.inputs := by
    intro g hg hi
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hg
    exact hno ⟨q, g, hq, hi⟩
  have hoi : o ≠ i := by
    intro e
    obtain ⟨x, y, hxy⟩ := hnc false
    apply hxy
    rw [← L.hev, ← L.hev, e, vl_input gs _ i i.isLt, vl_input gs _ i i.isLt]
    simp
  obtain ⟨x, hx⟩ := hd
  apply hx
  rw [← L.hev, ← L.hev]
  refine agree_except i gs _ _ hno' (by simp) ?_ o hoi
  intro j hj
  by_cases hjm : j < m
  · rw [show (List.ofFn (Function.update x i (!x i))).getD j false
        = Function.update x i (!x i) ⟨j, hjm⟩ from getD_ofFn m _ false ⟨j, hjm⟩,
      show (List.ofFn x).getD j false = x ⟨j, hjm⟩ from getD_ofFn m x false ⟨j, hjm⟩]
    exact Function.update_of_ne (fun e => hj (congrArg Fin.val e)) _ _
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

end

/-! ## A4: the count as a size statement -/

theorem upd_ins {n : ℕ} (i : Fin (n + 1)) (b : Bool) (x : Fin (n + 1) → Bool) :
    Function.update x i b = ins i b (Fin.removeNth i x) :=
  (Fin.insertNth_removeNth i b x).symm

theorem restr_const {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {o : ℕ}
    (hcl : CleanL (n + 1) gs) (hev : ∀ x : Fin (n + 1) → Bool, vl gs x o = f x)
    (i : Fin (n + 1)) (b c : Bool) (h : stF n gs i b o = Stat.const c) (x : Fin (n + 1) → Bool) :
    f (Function.update x i b) = c := by
  rw [upd_ins, ← hev]
  exact st_val_const n gs hcl i b o c h _

/-- A4. Fix input `i` of a clean circuit to `b`; if the restriction is not constant, every set
`S` of gates that read a wire of constant status is saved. -/
theorem save (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (gs : List Gate) (o : ℕ)
    (hcl : CleanL (n + 1) gs) (hev : ∀ x : Fin (n + 1) → Bool, vl gs x o = f x)
    (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (S : Finset ℕ) (hS : ∀ p ∈ S, RC n gs i b p) : Drop f i b S.card gs.length := by
  have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
  have hcount := elim_count n (statAt n i b, []) gs (clean_nok _ gs hcl) S (by
    intro p hp
    obtain ⟨g, hg, a, ha, c, hc⟩ := hS p hp
    refine ⟨g, hg, a, ha, ?_, c, hc⟩
    rw [hL]
    exact (hcl p g hg).lt a ha)
  simp only [List.length_nil, zero_add] at hcount
  cases hst : stF n gs i b o with
  | const c =>
    exfalso
    obtain ⟨x, y, hxy⟩ := hnc
    exact hxy ((restr_const hcl hev i b c hst x).trans (restr_const hcl hev i b c hst y).symm)
  | wire j =>
    have hc : CleanL n (passG n gs i b) :=
      clean_elim n (List.ofFn fun _ : Fin n => false) (by simp) gs _ _
        (fun g hg => (clean_nok _ gs hcl g hg).1) (inv_at n i b _) (by intro p g hp; simp at hp)
    have h2 := relabel_size (Fin.succAbove i) _ _ (has_of_clean n (passG n gs i b) j hc)
    have e : (fun x : Fin (n + 1) → Bool => f (Function.update x i b))
        = fun x => vl (passG n gs i b) (x ∘ Fin.succAbove i) j := by
      funext x
      rw [upd_ins, ← hev, st_val_wire n gs hcl i b o j hst]
      rfl
    refine ⟨(passG n gs i b).length, hcount, ?_⟩
    rw [e]
    exact h2

/-! ## A5 and helpers at arity `n + 1` -/

section

variable {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {o : ℕ}

theorem Least.save (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (S : Finset ℕ) (hS : ∀ p ∈ S, RC n gs i b p) : Drop f i b S.card gs.length :=
  PEqualNP.MetaComplexity.Helpers.Readers.save n f gs o L.hcl L.hev i b hnc S hS

theorem Least.save2 (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (p1 p2 : ℕ) (h12 : p1 ≠ p2) (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) :
    Drop f i b 2 gs.length := by
  have := L.save i b hnc {p1, p2} (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption)
  rwa [Finset.card_pair h12] at this

theorem Least.save3 (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (p1 p2 p3 : ℕ) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) (h3 : RC n gs i b p3) :
    Drop f i b 3 gs.length := by
  have := L.save i b hnc {p1, p2, p3} (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption)
  rwa [Finset.card_eq_three.2 ⟨p1, p2, p3, h12, h13, h23, rfl⟩] at this

theorem Least.save4 (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (p1 p2 p3 p4 : ℕ) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4)
    (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) (h3 : RC n gs i b p3) (h4 : RC n gs i b p4) :
    Drop f i b 4 gs.length := by
  have := L.save i b hnc {p1, p2, p3, p4} (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption)
  have hcard : ({p1, p2, p3, p4} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_eq_three.2 ⟨p2, p3, p4, h23, h24, h34, rfl⟩]
  rwa [hcard] at this

theorem rc_input {gs : List Gate} {q : ℕ} {i : Fin (n + 1)} (b : Bool) (h : Reads gs q i) :
    RC n gs i b q := by
  obtain ⟨g, hg, hin⟩ := h
  exact ⟨g, hg, i, hin, b, stF_self n gs i b⟩

theorem rc_of_reads {gs : List Gate} {q w : ℕ} {i : Fin (n + 1)} {b : Bool} (h : Reads gs q w)
    (hc : IsC n gs i b w) : RC n gs i b q := by
  obtain ⟨g, hg, hin⟩ := h
  obtain ⟨c, hc⟩ := hc
  exact ⟨g, hg, w, hin, c, hc⟩

/-- A3. An input that some gate of a least circuit reads is one the function depends on. -/
theorem Least.read_dep (L : Least (n + 1) f gs o) (hnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y)
    (i : Fin (n + 1)) (q : ℕ) (hq : Reads gs q i) : Dep f i := by
  by_contra hnd
  have hnd' : ∀ x : Fin (n + 1) → Bool, f (Function.update x i (!x i)) = f x := by
    intro x
    by_contra h
    exact hnd ⟨x, h⟩
  have hfix : ∀ x : Fin (n + 1) → Bool, f (Function.update x i false) = f x := by
    intro x
    by_cases hx : x i = false
    · have e : Function.update x i false = x := by
        rw [← hx]
        exact Function.update_eq_self i x
      rw [e]
    · have e : (!x i) = false := by simpa using hx
      have := hnd' x
      rwa [e] at this
  have hnc' : ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x i false) ≠ f (Function.update y i false) := by
    obtain ⟨x, y, h⟩ := hnc
    exact ⟨x, y, by rw [hfix, hfix]; exact h⟩
  obtain ⟨s', hs', hc⟩ := L.save i false hnc' {q} (by
    intro p hp
    rw [Finset.mem_singleton] at hp
    subst hp
    exact rc_input false hq)
  rw [Finset.card_singleton] at hs'
  have e : (fun x : Fin (n + 1) → Bool => f (Function.update x i false)) = f := funext hfix
  rw [e] at hc
  have := L.lower hnc s' hc
  omega

/-- A5. The successor step: in a least circuit, a gate whose status is a constant under a
fixing with a restriction that is not constant is read by a later gate (which is then touched). -/
theorem Least.next (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (p : ℕ) (hp : p < gs.length) (hc : IsC n gs i b (n + 1 + p)) :
    ∃ q, p < q ∧ Reads gs q (n + 1 + p) ∧ RC n gs i b q := by
  have hfnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y := by
    obtain ⟨x, y, h⟩ := hnc
    exact ⟨_, _, h⟩
  have ho : o ≠ n + 1 + p := by
    intro e
    obtain ⟨c, hc'⟩ := hc
    obtain ⟨x, y, hxy⟩ := hnc
    rw [← e] at hc'
    exact hxy ((restr_const L.hcl L.hev i b c hc' x).trans (restr_const L.hcl L.hev i b c hc' y).symm)
  obtain ⟨q, hpq, hr⟩ := L.live hfnc p hp ho
  exact ⟨q, hpq, hr, rc_of_reads hr hc⟩

end

end PEqualNP.MetaComplexity.Helpers.Readers


/-!
# Reader patterns of an input in a least circuit: two readers

Helper for `L-meta-107`. If gate `p` reads wire `a` and gate `q` reads both `a` and gate `p`,
then gate `q` is a constant or equal to `a` or to gate `p`, which a least circuit forbids
(`Least.no_tri`). With it, two distinct readers of an input pay `(3, 3)`, `(4, 2)` or `(2, 4)`,
and a NOT gate on an input with two readers pays `(3, 3)`.
-/

namespace PEqualNP.MetaComplexity.Helpers.Readers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers

/-- The shape of a gate that reads wire `a`: a NOT of `a`, or an AND or OR of `a` and `w`. -/
theorem gate_cases {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (q : ℕ) (g : Gate)
    (hq : gs[q]? = some g) (a : ℕ) (ha : a ∈ g.inputs) :
    (g.op = GateOp.not ∧ g.inputs = [a] ∧ ∀ u : Fin k → Bool, vl gs u (k + q) = !vl gs u a) ∨
    ∃ w, (g.inputs = [a, w] ∨ g.inputs = [w, a]) ∧
      ((g.op = GateOp.and ∧ ∀ u : Fin k → Bool, vl gs u (k + q) = (vl gs u a && vl gs u w)) ∨
       (g.op = GateOp.or ∧ ∀ u : Fin k → Bool, vl gs u (k + q) = (vl gs u a || vl gs u w))) := by
  rcases hcl q g hq with ⟨hop, j, _, hin⟩ | ⟨hop, j, j', _, _, hin⟩
  · left
    have e : a = j := by rw [hin] at ha; simpa using ha
    subst e
    exact ⟨hop, hin, fun u => vl_not gs hcl u q g hq a hop hin⟩
  · right
    have e : a = j ∨ a = j' := by rw [hin] at ha; simpa using ha
    rcases e with e | e
    · subst e
      refine ⟨j', Or.inl hin, ?_⟩
      rcases hop with hop | hop
      · exact Or.inl ⟨hop, fun u => by rw [vl_gate gs hcl u q g hq, hop, hin]; simp [GateOp.eval]⟩
      · exact Or.inr ⟨hop, fun u => by rw [vl_gate gs hcl u q g hq, hop, hin]; simp [GateOp.eval]⟩
    · subst e
      refine ⟨j, Or.inr hin, ?_⟩
      rcases hop with hop | hop
      · refine Or.inl ⟨hop, fun u => ?_⟩
        rw [vl_gate gs hcl u q g hq, hop, hin]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id,
          Bool.and_true]
        exact Bool.and_comm _ _
      · refine Or.inr ⟨hop, fun u => ?_⟩
        rw [vl_gate gs hcl u q g hq, hop, hin]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id,
          Bool.or_false]
        exact Bool.or_comm _ _

section

variable {m : ℕ} {f : (Fin m → Bool) → Bool} {gs : List Gate} {o : ℕ}

/-- In a least circuit no gate reads both a wire `a` and a gate that reads `a`. -/
theorem Least.no_tri (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (p q a : ℕ)
    (hpa : Reads gs p a) (hqa : Reads gs q a) (hqp : Reads gs q (m + p)) : False := by
  obtain ⟨gp, hgp, hap⟩ := hpa
  obtain ⟨gq, hgq, haq⟩ := hqa
  obtain ⟨gq', hgq', hpq⟩ := hqp
  have e : gq' = gq := by rw [hgq] at hgq'; exact (Option.some.inj hgq').symm
  subst e
  have hlt_a : a < m + p := (L.hcl p gp hgp).lt a hap
  have hlt_p : m + p < m + q := (L.hcl q gq' hgq).lt _ hpq
  have hqlen : q < gs.length := (List.getElem?_eq_some_iff.1 hgq).1
  rcases gate_cases gs L.hcl q gq' hgq a haq with ⟨_, hin, _⟩ | ⟨w, hin, hq⟩
  · rw [hin] at hpq
    simp at hpq
    omega
  · have hw : w = m + p := by
      rcases hin with hin | hin <;> rw [hin] at hpq <;> simp at hpq <;> omega
    subst hw
    rcases gate_cases gs L.hcl p gp hgp a hap with ⟨_, _, hp⟩ | ⟨w', _, hp⟩
    · rcases hq with ⟨_, hq⟩ | ⟨_, hq⟩
      · exact L.no_const hnc q hqlen false (fun u => by
          rw [hq u, hp u]; cases vl gs u a <;> rfl)
      · exact L.no_const hnc q hqlen true (fun u => by
          rw [hq u, hp u]; cases vl gs u a <;> rfl)
    · rcases hq with ⟨_, hq⟩ | ⟨_, hq⟩ <;> rcases hp with ⟨_, hp⟩ | ⟨_, hp⟩
      · exact L.no_alias hnc q hqlen (m + p) hlt_p (fun u => by
          rw [hq u, hp u]; cases vl gs u a <;> cases vl gs u w' <;> rfl)
      · exact L.no_alias hnc q hqlen a (by omega) (fun u => by
          rw [hq u, hp u]; cases vl gs u a <;> cases vl gs u w' <;> rfl)
      · exact L.no_alias hnc q hqlen a (by omega) (fun u => by
          rw [hq u, hp u]; cases vl gs u a <;> cases vl gs u w' <;> rfl)
      · exact L.no_alias hnc q hqlen (m + p) hlt_p (fun u => by
          rw [hq u, hp u]; cases vl gs u a <;> cases vl gs u w' <;> rfl)

end

section

variable {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {o : ℕ}

/-- A gate that reads input `i` has constant status when `i` is fixed to its absorbing value,
and at both values if it is a NOT gate. -/
theorem isC_reader (hcl : CleanL (n + 1) gs) (i : Fin (n + 1)) (p : ℕ) (gp : Gate)
    (hgp : gs[p]? = some gp) (hip : (i : ℕ) ∈ gp.inputs) (b : Bool)
    (h : gp.op = GateOp.not ∨ b = fixBit gp) : IsC n gs i b (n + 1 + p) := by
  rcases h with h | rfl
  · apply st_allconst n gs hcl i b p gp hgp
    intro a ha
    rcases hcl p gp hgp with ⟨_, j, _, hin⟩ | ⟨hop, _⟩
    · rw [hin] at ha hip
      simp at ha hip
      rw [ha, ← hip]
      exact ⟨b, stF_self n gs i b⟩
    · rcases hop with hop | hop <;> rw [hop] at h <;> cases h
  · exact const_read n gs hcl i _ p gp hgp i hip (stF_self n gs i _)

/-- Two readers of input `i`, the first of constant status: three gates saved. -/
theorem Least.third (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (p q : ℕ) (hpq : p ≠ q) (hp : Reads gs p i) (hq : Reads gs q i)
    (hc : IsC n gs i b (n + 1 + p)) : Drop f i b 3 gs.length := by
  have hfnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y := by
    obtain ⟨x, y, h⟩ := hnc
    exact ⟨_, _, h⟩
  obtain ⟨J, hJp, hJr, hJrc⟩ := L.next i b hnc p (reads_len hp) hc
  have hJq : J ≠ q := by
    rintro rfl
    exact L.no_tri hfnc p J i hp hq hJr
  exact L.save3 i b hnc p q J hpq (by omega) (Ne.symm hJq) (rc_input b hp) (rc_input b hq) hJrc

/-- Two readers of input `i`, both of constant status: four gates saved. -/
theorem Least.fourth (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (p q : ℕ) (hpq : p ≠ q) (hp : Reads gs p i) (hq : Reads gs q i)
    (hcp : IsC n gs i b (n + 1 + p)) (hcq : IsC n gs i b (n + 1 + q)) :
    Drop f i b 4 gs.length := by
  have hfnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y := by
    obtain ⟨x, y, h⟩ := hnc
    exact ⟨_, _, h⟩
  obtain ⟨J1, h1p, h1r, h1rc⟩ := L.next i b hnc p (reads_len hp) hcp
  obtain ⟨J2, h2q, h2r, h2rc⟩ := L.next i b hnc q (reads_len hq) hcq
  have h1q : J1 ≠ q := by
    rintro rfl
    exact L.no_tri hfnc p J1 i hp hq h1r
  have h2p : J2 ≠ p := by
    rintro rfl
    exact L.no_tri hfnc q J2 i hq hp h2r
  by_cases h12 : J1 = J2
  · have h2r' : Reads gs J1 (n + 1 + q) := by rw [h12]; exact h2r
    have h2q' : q < J1 := by rw [h12]; exact h2q
    obtain ⟨gJ, hgJ, hinp⟩ := h1r
    obtain ⟨gJ', hgJ', hinq⟩ := h2r'
    have e : gJ' = gJ := gate_eq hgJ' hgJ rfl
    subst e
    have hcJ : IsC n gs i b (n + 1 + J1) := st_allconst n gs L.hcl i b J1 gJ' hgJ (fun a ha => by
      rcases two_inputs (L.hcl J1 gJ' hgJ) (n + 1 + p) (n + 1 + q) a hinp hinq (by omega) ha
        with e | e
      · rw [e]; exact hcp
      · rw [e]; exact hcq)
    obtain ⟨K, hKJ, _, hKrc⟩ := L.next i b hnc J1 (List.getElem?_eq_some_iff.1 hgJ).1 hcJ
    exact L.save4 i b hnc p q J1 K hpq (by omega) (by omega) (Ne.symm h1q) (by omega) (by omega)
      (rc_input b hp) (rc_input b hq) h1rc hKrc
  · exact L.save4 i b hnc p q J1 J2 hpq (by omega) (Ne.symm h2p) (Ne.symm h1q) (by omega) h12
      (rc_input b hp) (rc_input b hq) h1rc h2rc

/-- A6. The death table at fan-out two: two distinct gates read input `i`. -/
theorem Least.two_readers (L : Least (n + 1) f gs o) (i : Fin (n + 1))
    (hnc : ∀ b : Bool, ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x i b) ≠ f (Function.update y i b))
    (p q : ℕ) (hpq : p ≠ q) (hp : Reads gs p i) (hq : Reads gs q i) : Pays f i gs.length := by
  obtain ⟨gp, hgp, hip⟩ := hp
  obtain ⟨gq, hgq, hiq⟩ := hq
  have hp : Reads gs p i := ⟨gp, hgp, hip⟩
  have hq : Reads gs q i := ⟨gq, hgq, hiq⟩
  have cp := isC_reader L.hcl i p gp hgp hip
  have cq := isC_reader L.hcl i q gq hgq hiq
  by_cases hnp : gp.op = GateOp.not
  · exact Or.inl ⟨L.third i false (hnc false) p q hpq hp hq (cp false (Or.inl hnp)),
      L.third i true (hnc true) p q hpq hp hq (cp true (Or.inl hnp))⟩
  by_cases hnq : gq.op = GateOp.not
  · exact Or.inl ⟨L.third i false (hnc false) q p (Ne.symm hpq) hq hp (cq false (Or.inl hnq)),
      L.third i true (hnc true) q p (Ne.symm hpq) hq hp (cq true (Or.inl hnq))⟩
  by_cases hfb : fixBit gp = fixBit gq
  · cases hc : fixBit gp
    · exact Or.inr (Or.inl ⟨L.fourth i false (hnc false) p q hpq hp hq
        (cp false (Or.inr hc.symm)) (cq false (Or.inr (by rw [← hfb, hc]))),
        L.save2 i true (hnc true) p q hpq (rc_input true hp) (rc_input true hq)⟩)
    · exact Or.inr (Or.inr ⟨L.save2 i false (hnc false) p q hpq (rc_input false hp)
        (rc_input false hq), L.fourth i true (hnc true) p q hpq hp hq
        (cp true (Or.inr hc.symm)) (cq true (Or.inr (by rw [← hfb, hc])))⟩)
  · have key : ∀ b, Drop f i b 3 gs.length := by
      intro b
      by_cases hb : b = fixBit gp
      · exact L.third i b (hnc b) p q hpq hp hq (cp b (Or.inr hb))
      · have hb' : b = fixBit gq := by
          revert hb hfb
          cases b <;> cases fixBit gp <;> cases fixBit gq <;> simp
        exact L.third i b (hnc b) q p (Ne.symm hpq) hq hp (cq b (Or.inr hb'))
    exact Or.inl ⟨key false, key true⟩

/-- A6. A NOT gate on input `i` with two distinct readers: three gates at both values. -/
theorem Least.not_two_readers (L : Least (n + 1) f gs o) (i : Fin (n + 1))
    (hnc : ∀ b : Bool, ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x i b) ≠ f (Function.update y i b))
    (r : ℕ) (g : Gate) (hr : gs[r]? = some g) (hop : g.op = GateOp.not)
    (hin : (i : ℕ) ∈ g.inputs) (p q : ℕ) (hpq : p ≠ q) (hp : Reads gs p (n + 1 + r))
    (hq : Reads gs q (n + 1 + r)) : Drop f i false 3 gs.length ∧ Drop f i true 3 gs.length := by
  have key : ∀ b, Drop f i b 3 gs.length := by
    intro b
    have hc := isC_reader L.hcl i r g hr hin b (Or.inl hop)
    have hpr := reads_lt L.hcl hp
    have hqr := reads_lt L.hcl hq
    exact L.save3 i b (hnc b) r p q (by omega) (by omega) hpq (rc_input b ⟨g, hr, hin⟩)
      (rc_of_reads hp hc) (rc_of_reads hq hc)
  exact ⟨key false, key true⟩

end

end PEqualNP.MetaComplexity.Helpers.Readers


/-!
# Reader patterns of an input in a least circuit: the first binary gate

Helper for `L-meta-107`. In a least circuit every gate before the first AND or OR gate `t` is
a NOT gate on an input (a NOT of a NOT gate would equal an earlier wire). So the two operands
of `t` are literals of inputs `p`, `q`. If every input and every NOT gate on an input has at
most one reader, then `p ≠ q`, the only gate outside `{p, q, operands}` that reads one of them
is `t`, and the function sees `x p`, `x q` only through `t`: three of the four restrictions to
the values of `(p, q)` coincide.
-/

namespace PEqualNP.MetaComplexity.Helpers.Readers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers

/-- A function that is a literal contradicts `RestrNC`. -/
theorem lit_contra {m : ℕ} {f : (Fin m → Bool) → Bool} (hnc : RestrNC f) (v : Fin m) (c : Bool)
    (h : ∀ u, f u = xor (u v) c) : False := by
  have hd : Dep f v := ⟨fun _ => false, by rw [h, h]; cases c <;> simp⟩
  obtain ⟨x, y, hxy⟩ := hnc v hd false
  apply hxy
  rw [h, h]
  simp

theorem set2_p {m : ℕ} (x : Fin m → Bool) {p q : Fin m} (h : p ≠ q) (a b : Bool) :
    set2 x p a q b p = a := by
  simp [set2, Function.update_of_ne h]

theorem set2_q {m : ℕ} (x : Fin m → Bool) (p q : Fin m) (a b : Bool) :
    set2 x p a q b q = b := by
  simp [set2]

theorem set2_o {m : ℕ} (x : Fin m → Bool) (p q : Fin m) (a b : Bool) (i : Fin m) (hp : i ≠ p)
    (hq : i ≠ q) : set2 x p a q b i = x i := by
  simp [set2, Function.update_of_ne hp, Function.update_of_ne hq]

section

variable {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {o : ℕ}

/-- Before a position `t` with only NOT gates in front, every gate is a NOT gate on an input. -/
theorem Least.not_input (L : Least (n + 1) f gs o) (hfnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y)
    (t : ℕ) (ht : ∀ r < t, ∀ g, gs[r]? = some g → g.op = GateOp.not) (r : ℕ) (hr : r < t)
    (g : Gate) (hg : gs[r]? = some g) : ∃ v : Fin (n + 1), g.inputs = [(v : ℕ)] := by
  rcases L.hcl r g hg with ⟨hop, j, hj, hin⟩ | ⟨hop, _⟩
  · by_cases hjn : j < n + 1
    · exact ⟨⟨j, hjn⟩, hin⟩
    · exfalso
      obtain ⟨r', rfl⟩ : ∃ r', j = n + 1 + r' := ⟨j - (n + 1), by omega⟩
      have hrl : r < gs.length := (List.getElem?_eq_some_iff.1 hg).1
      obtain ⟨g', hg'⟩ : ∃ g', gs[r']? = some g' :=
        ⟨gs[r'], List.getElem?_eq_getElem (by omega)⟩
      have hop' := ht r' (by omega) g' hg'
      rcases L.hcl r' g' hg' with ⟨_, j', hj', hin'⟩ | ⟨hop2, _⟩
      · exact L.no_alias hfnc r hrl j' (by omega) (fun u => by
          rw [vl_not gs L.hcl u r g hg _ hop hin, vl_not gs L.hcl u r' g' hg' _ hop' hin']
          simp)
      · rcases hop2 with h | h <;> rw [h] at hop' <;> cases hop'
  · rcases hop with h | h <;> rw [ht r hr g hg] at h <;> cases h

/-- Before such a position, every wire is a literal: an input or a NOT gate on an input. -/
theorem Least.lit_wire (L : Least (n + 1) f gs o) (hfnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y)
    (t : ℕ) (ht : ∀ r < t, ∀ g, gs[r]? = some g → g.op = GateOp.not) (w : ℕ)
    (hw : w < n + 1 + t) (hwl : w < n + 1 + gs.length) :
    ∃ (v : Fin (n + 1)) (c : Bool), (∀ u, vl gs u w = xor (u v) c) ∧
      (w = v ∨ ∃ r g, r < t ∧ w = n + 1 + r ∧ gs[r]? = some g ∧ g.op = GateOp.not ∧
        g.inputs = [(v : ℕ)]) := by
  by_cases hwn : w < n + 1
  · exact ⟨⟨w, hwn⟩, false, fun u => by rw [vl_input gs u w hwn]; simp, Or.inl rfl⟩
  · obtain ⟨r, rfl⟩ : ∃ r, w = n + 1 + r := ⟨w - (n + 1), by omega⟩
    obtain ⟨g, hg⟩ : ∃ g, gs[r]? = some g := ⟨gs[r], List.getElem?_eq_getElem (by omega)⟩
    have hop := ht r (by omega) g hg
    obtain ⟨v, hin⟩ := L.not_input hfnc t ht r (by omega) g hg
    exact ⟨v, true, fun u => by
      rw [vl_not gs L.hcl u r g hg _ hop hin, vl_input gs u v v.isLt]; simp,
      Or.inr ⟨r, g, by omega, rfl, hg, hop, hin⟩⟩

/-- A7. The first binary gate: if every input has at most one reader and every NOT gate on an
input has at most one reader, the function has a pair funnel. -/
theorem Least.funnel (L : Least (n + 1) f gs o) (hdep : ∃ p, Dep f p) (hnc : RestrNC f)
    (h1 : ∀ (i : Fin (n + 1)) (p q : ℕ), Reads gs p i → Reads gs q i → p = q)
    (h2 : ∀ (i : Fin (n + 1)) (r : ℕ) (g : Gate), gs[r]? = some g → g.op = GateOp.not →
      (i : ℕ) ∈ g.inputs → ∀ p q : ℕ, Reads gs p (n + 1 + r) → Reads gs q (n + 1 + r) → p = q) :
    ∃ p q : Fin (n + 1), p ≠ q ∧ Dep f p ∧ Dep f q ∧ PairFunnel f p q := by
  classical
  have hfnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y := by
    obtain ⟨p, hp⟩ := hdep
    exact dep_nc hp
  by_cases hex : ∃ (t : ℕ) (g : Gate), gs[t]? = some g ∧ g.op ≠ GateOp.not
  swap
  · exfalso
    push Not at hex
    have ht : ∀ r < gs.length, ∀ g, gs[r]? = some g → g.op = GateOp.not :=
      fun r _ g hg => hex r g hg
    by_cases hol : o < n + 1 + gs.length
    · obtain ⟨v, c, hv, _⟩ := L.lit_wire hfnc gs.length ht o hol hol
      exact lit_contra hnc v c (fun u => by rw [← L.hev, hv])
    · obtain ⟨x, y, hxy⟩ := hfnc
      apply hxy
      rw [← L.hev, ← L.hev, vl_beyond gs x o (by omega), vl_beyond gs y o (by omega)]
  obtain ⟨g, hg, hgop⟩ := Nat.find_spec hex
  set t := Nat.find hex with htdef
  have ht : ∀ r < t, ∀ g', gs[r]? = some g' → g'.op = GateOp.not := by
    intro r hr g' hg'
    by_contra hne
    exact Nat.find_min hex hr ⟨g', hg', hne⟩
  have htl : t < gs.length := (List.getElem?_eq_some_iff.1 hg).1
  rcases L.hcl t g hg with ⟨hop, _⟩ | ⟨hop, j, k, hj, hk, hin⟩
  · exact absurd hop hgop
  obtain ⟨vj, cj, hvj, hsj⟩ := L.lit_wire hfnc t ht j hj (by omega)
  obtain ⟨vk, ck, hvk, hsk⟩ := L.lit_wire hfnc t ht k hk (by omega)
  have hRj : Reads gs t j := ⟨g, hg, by rw [hin]; simp⟩
  have hRk : Reads gs t k := ⟨g, hg, by rw [hin]; simp⟩
  -- a reader of the variable of an operand
  have hRv : ∀ (w : ℕ) (v : Fin (n + 1)), Reads gs t w →
      (w = v ∨ ∃ r g', r < t ∧ w = n + 1 + r ∧ gs[r]? = some g' ∧ g'.op = GateOp.not ∧
        g'.inputs = [(v : ℕ)]) → ∃ r, Reads gs r v := by
    intro w v hw hs
    rcases hs with e | ⟨r, g', _, _, hg', _, hin'⟩
    · exact ⟨t, by rw [← e]; exact hw⟩
    · exact ⟨r, g', hg', by rw [hin']; simp⟩
  -- the only reader outside the operand of the operand and its variable is `t`
  have hopnd : ∀ (w : ℕ) (v : Fin (n + 1)), Reads gs t w →
      (w = v ∨ ∃ r g', r < t ∧ w = n + 1 + r ∧ gs[r]? = some g' ∧ g'.op = GateOp.not ∧
        g'.inputs = [(v : ℕ)]) →
      ∀ p' a, (a = (v : ℕ) ∨ a = w) → Reads gs p' a → n + 1 + p' ≠ w → p' = t := by
    intro w v hw hs p' a ha hr hne
    rcases hs with e | ⟨r, g', _, er, hg', hop', hin'⟩
    · have ha' : a = v := by
        rcases ha with ha | ha
        · exact ha
        · rw [ha, e]
      rw [ha'] at hr
      exact h1 v p' t hr (by rw [← e]; exact hw)
    · have hrv : Reads gs r v := ⟨g', hg', by rw [hin']; simp⟩
      rcases ha with ha | ha
      · rw [ha] at hr
        have := h1 v p' r hr hrv
        exact (hne (by rw [this, er])).elim
      · rw [ha, er] at hr
        rw [er] at hw
        exact h2 v r g' hg' hop' (by rw [hin']; simp) p' t hr hw
  -- the two variables differ
  have hvjk : vj ≠ vk := by
    intro e
    have hjk : j ≠ k := by
      intro e'
      subst e'
      exact L.no_alias hfnc t htl j hj (fun u => by
        rw [vl_gate gs L.hcl u t g hg, hin]
        rcases hop with h | h <;> rw [h] <;> simp [GateOp.eval])
    rcases hsj with ej | ⟨r1, g1, hr1, ej, hg1, hop1, hin1⟩ <;>
      rcases hsk with ek | ⟨r2, g2, hr2, ek, hg2, hop2, hin2⟩
    · exact hjk (by rw [ej, ek, e])
    · have := h1 vj t r2 (by rw [← ej]; exact hRj) ⟨g2, hg2, by rw [hin2, ← e]; simp⟩
      omega
    · have := h1 vk t r1 (by rw [← ek]; exact hRk) ⟨g1, hg1, by rw [hin1, e]; simp⟩
      omega
    · have := h1 vj r1 r2 ⟨g1, hg1, by rw [hin1]; simp⟩ ⟨g2, hg2, by rw [hin2, ← e]; simp⟩
      exact hjk (by rw [ej, ek, this])
  obtain ⟨rj, hrj⟩ := hRv j vj hRj hsj
  obtain ⟨rk, hrk⟩ := hRv k vk hRk hsk
  have hdj := L.read_dep hfnc vj rj hrj
  have hdk := L.read_dep hfnc vk rk hrk
  -- the function sees `x vj`, `x vk` only through gate `t`
  have KC : ∀ u u' : Fin (n + 1) → Bool, (∀ i, i ≠ vj → i ≠ vk → u i = u' i) →
      vl gs u (n + 1 + t) = vl gs u' (n + 1 + t) → f u = f u' := by
    intro u u' hagr hgv
    rw [← L.hev, ← L.hev]
    refine agree_B gs L.hcl u u' (fun a => a = (vj : ℕ) ∨ a = (vk : ℕ) ∨ a = j ∨ a = k) (o + 1)
      ?_ ?_ o (by omega) ?_
    · intro a ha hBa
      have hBa' : ¬ (a = (vj : ℕ) ∨ a = (vk : ℕ) ∨ a = j ∨ a = k) := hBa
      rw [vl_input gs u a ha, vl_input gs u' a ha]
      apply hagr
      · intro e
        exact hBa' (Or.inl (congrArg Fin.val e))
      · intro e
        exact hBa' (Or.inr (Or.inl (congrArg Fin.val e)))
    · intro p' g' hp' _ hB' hr _
      have hB'' : ¬ (n + 1 + p' = (vj : ℕ) ∨ n + 1 + p' = (vk : ℕ) ∨ n + 1 + p' = j ∨
          n + 1 + p' = k) := hB'
      obtain ⟨a, ha, hBa⟩ := hr
      have hBa' : a = (vj : ℕ) ∨ a = (vk : ℕ) ∨ a = j ∨ a = k := hBa
      have hR : Reads gs p' a := ⟨g', hp', ha⟩
      have hpt : p' = t := by
        rcases hBa' with e | e | e | e
        · exact hopnd j vj hRj hsj p' a (Or.inl e) hR
            (fun e' => hB'' (Or.inr (Or.inr (Or.inl e'))))
        · exact hopnd k vk hRk hsk p' a (Or.inl e) hR
            (fun e' => hB'' (Or.inr (Or.inr (Or.inr e'))))
        · exact hopnd j vj hRj hsj p' a (Or.inr e) hR
            (fun e' => hB'' (Or.inr (Or.inr (Or.inl e'))))
        · exact hopnd k vk hRk hsk p' a (Or.inr e) hR
            (fun e' => hB'' (Or.inr (Or.inr (Or.inr e'))))
      rw [hpt]
      exact hgv
    · intro hB
      have hB' : o = (vj : ℕ) ∨ o = (vk : ℕ) ∨ o = j ∨ o = k := hB
      rcases hB' with e | e | e | e
      · exact lit_contra hnc vj false (fun x => by
          rw [← L.hev, e, vl_input gs x vj vj.isLt]; simp)
      · exact lit_contra hnc vk false (fun x => by
          rw [← L.hev, e, vl_input gs x vk vk.isLt]; simp)
      · exact lit_contra hnc vj cj (fun x => by rw [← L.hev, e, hvj])
      · exact lit_contra hnc vk ck (fun x => by rw [← L.hev, e, hvk])
  have hag : ∀ (x : Fin (n + 1) → Bool) (a b a' b' : Bool), ∀ i, i ≠ vj → i ≠ vk →
      set2 x vj a vk b i = set2 x vj a' vk b' i := by
    intro x a b a' b' i e1 e2
    rw [set2_o x vj vk a b i e1 e2, set2_o x vj vk a' b' i e1 e2]
  have hval : ∀ (x : Fin (n + 1) → Bool) (a b : Bool),
      vl gs (set2 x vj a vk b) (n + 1 + t) = g.op.eval [xor a cj, xor b ck] := by
    intro x a b
    rw [vl_gate gs L.hcl _ t g hg, hin]
    simp only [List.map_cons, List.map_nil]
    rw [hvj, hvk, set2_p x hvjk, set2_q x]
  refine ⟨vj, vk, hvjk, hdj, hdk, ?_⟩
  rcases hop with hop | hop
  · refine ⟨!cj, !ck, fun x => ⟨KC _ _ (hag x _ _ _ _) ?_, KC _ _ (hag x _ _ _ _) ?_⟩⟩ <;>
      rw [hval, hval, hop] <;> cases cj <;> cases ck <;> rfl
  · refine ⟨cj, ck, fun x => ⟨KC _ _ (hag x _ _ _ _) ?_, KC _ _ (hag x _ _ _ _) ?_⟩⟩ <;>
      rw [hval, hval, hop] <;> cases cj <;> cases ck <;> rfl

end

end PEqualNP.MetaComplexity.Helpers.Readers


/-!
# Reader patterns of an input in a least circuit: the exports

Helper for `L-meta-107`. Statements about `HasCircuitSize` only. Take a least circuit. An
input with two readers pays (`Least.two_readers`), a NOT gate on an input with two readers
pays (`Least.not_two_readers`), and otherwise the first binary gate is a pair funnel
(`Least.funnel`).
-/

namespace PEqualNP.MetaComplexity.Helpers.Readers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers

/-- B1. The fan-out step. A function that depends on some input, whose restrictions at the
inputs it depends on are not constant, and that has no pair funnel: in any circuit, some input
pays `(3, 3)`, `(4, 2)` or `(2, 4)`. -/
theorem fanout_step (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ) (hdep : ∃ p, Dep f p)
    (hnc : RestrNC f) (hnf : NoFunnel f) (h : HasCircuitSize (n + 1) f s) :
    ∃ y : Fin (n + 1), Dep f y ∧ Pays f y s := by
  classical
  have hfnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y := by
    obtain ⟨p, hp⟩ := hdep
    exact dep_nc hp
  obtain ⟨gs, o, L, hls⟩ := exists_least (n + 1) f s hfnc h
  have mono : ∀ y, Pays f y gs.length → Pays f y s := by
    intro y hp
    rcases hp with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨a.mono le_rfl hls, b.mono le_rfl hls⟩
    · exact Or.inr (Or.inl ⟨a.mono le_rfl hls, b.mono le_rfl hls⟩)
    · exact Or.inr (Or.inr ⟨a.mono le_rfl hls, b.mono le_rfl hls⟩)
  by_cases hA : ∃ (i : Fin (n + 1)) (p q : ℕ), p ≠ q ∧ Reads gs p i ∧ Reads gs q i
  · obtain ⟨i, p, q, hpq, hp, hq⟩ := hA
    have hd := L.read_dep hfnc i p hp
    exact ⟨i, hd, mono i (L.two_readers i (hnc i hd) p q hpq hp hq)⟩
  by_cases hB : ∃ (i : Fin (n + 1)) (r : ℕ) (g : Gate), gs[r]? = some g ∧ g.op = GateOp.not ∧
      (i : ℕ) ∈ g.inputs ∧ ∃ p q : ℕ, p ≠ q ∧ Reads gs p (n + 1 + r) ∧ Reads gs q (n + 1 + r)
  · obtain ⟨i, r, g, hr, hop, hin, p, q, hpq, hp, hq⟩ := hB
    have hd := L.read_dep hfnc i r ⟨g, hr, hin⟩
    obtain ⟨d1, d2⟩ := L.not_two_readers i (hnc i hd) r g hr hop hin p q hpq hp hq
    exact ⟨i, hd, mono i (Or.inl ⟨d1, d2⟩)⟩
  exfalso
  obtain ⟨p, q, hpq, hdp, hdq, hf⟩ := L.funnel hdep hnc
    (fun i p q hp hq => by
      by_contra hne
      exact hA ⟨i, p, q, hne, hp, hq⟩)
    (fun i r g hr hop hin p q hp hq => by
      by_contra hne
      exact hB ⟨i, r, g, hr, hop, hin, p, q, hne, hp, hq⟩)
  exact hnf p q hpq hdp hdq hf

/-- B2, the headline: three gates at false for some input, or four at true for some input. -/
theorem fanout_step_3_4 (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ) (hdep : ∃ p, Dep f p)
    (hnc : RestrNC f) (hnf : NoFunnel f) (h : HasCircuitSize (n + 1) f s) :
    (∃ (y : Fin (n + 1)) (s' : ℕ), s' + 3 ≤ s ∧
        HasCircuitSize (n + 1) (fun x => f (Function.update x y false)) s') ∨
      (∃ (y : Fin (n + 1)) (s' : ℕ), s' + 4 ≤ s ∧
        HasCircuitSize (n + 1) (fun x => f (Function.update x y true)) s') := by
  obtain ⟨y, _, hp⟩ := fanout_step n f s hdep hnc hnf h
  rcases hp with ⟨⟨s', h1, h2⟩, _⟩ | ⟨⟨s', h1, h2⟩, _⟩ | ⟨_, ⟨s', h1, h2⟩⟩
  · exact Or.inl ⟨y, s', h1, h2⟩
  · exact Or.inl ⟨y, s', by omega, h2⟩
  · exact Or.inr ⟨y, s', h1, h2⟩

/-- B3. A way to prove `NoFunnel`: the restrictions at `(0, 0)`, `(1, 0)`, `(0, 1)` are
pairwise distinct for every two inputs. Any three of the four points contain two of these. -/
theorem noFunnel_of_sep {m : ℕ} (f : (Fin m → Bool) → Bool)
    (h : ∀ p q : Fin m, p ≠ q → Dep f p → Dep f q →
      (∃ x, f (set2 x p true q false) ≠ f (set2 x p false q false)) ∧
      (∃ x, f (set2 x p false q true) ≠ f (set2 x p false q false)) ∧
      (∃ x, f (set2 x p true q false) ≠ f (set2 x p false q true))) : NoFunnel f := by
  intro p q hpq hdp hdq hf
  obtain ⟨a, b, hab⟩ := hf
  obtain ⟨⟨x1, h1⟩, ⟨x2, h2⟩, ⟨x3, h3⟩⟩ := h p q hpq hdp hdq
  cases a <;> cases b
  · exact h3 (hab x3).1
  · exact h1 (hab x1).2.symm
  · exact h2 ((hab x2).1.trans (hab x2).2).symm
  · exact h1 (hab x1).2

end PEqualNP.MetaComplexity.Helpers.Readers


namespace PEqualNP.Outside.FormReplay9829
abbrev V := Fin 24
abbrev X := V → Bool
abbrev F := Finset (Finset V)
def holds (f : F) (x : X) : Prop :=
  ∃ a ∈ f, ∀ i ∈ a, x i = true
instance (f : F) (x : X) : Decidable (holds f x) := by unfold holds; infer_instance
def ev (f : F) (x : X) := decide (holds f x)

def pin (f : F) (p : V) (b : Bool) : F :=
  (f.filter (fun a => b = true ∨ p ∉ a)).image (fun a => a.erase p)

theorem pinEval (f : F) (p : V) (b : Bool) (x : X) :
    ev (pin f p b) x = ev f (Function.update x p b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [ev, decide_eq_true_eq]
  constructor
  · rintro ⟨a,ha,vals⟩
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨mem,active⟩ := Finset.mem_filter.mp hs
    refine ⟨s,mem,?_⟩
    intro i hi
    by_cases e : i=p
    · subst i
      simpa using active.resolve_right (fun h => h hi)
    · simpa [Function.update_of_ne e] using vals i (Finset.mem_erase.mpr ⟨e,hi⟩)
  · rintro ⟨s,hs,vals⟩
    refine ⟨s.erase p,Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨hs,?_⟩,rfl⟩,?_⟩
    · by_cases h : p∈s
      · exact Or.inl (by simpa using vals p h)
      · exact Or.inr h
    · intro i hi
      obtain ⟨ne,isin⟩ := Finset.mem_erase.mp hi
      simpa [Function.update_of_ne ne] using vals i isin

def rename (f : F) (σ : V → V) : F := f.image (fun a => a.image σ)

theorem renameEval (f : F) (σ : V → V) (x : X) :
    ev (rename f σ) x = ev f (x ∘ σ) := by
  apply Bool.eq_iff_iff.mpr
  simp only [ev,decide_eq_true_eq]
  constructor
  · rintro ⟨a,ha,vals⟩
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨p,hp,fun i hi => vals (σ i) (Finset.mem_image.mpr ⟨i,hi,rfl⟩)⟩
  · rintro ⟨a,ha,vals⟩
    refine ⟨a.image σ,Finset.mem_image.mpr ⟨a,ha,rfl⟩,?_⟩
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact vals j hj

def raw (f : F) := f.biUnion id

theorem agree (f : F) (x y : X) (eqn : ∀ i ∈ raw f, x i = y i) : ev f x = ev f y := by
  apply Bool.eq_iff_iff.mpr
  simp only [ev,decide_eq_true_eq]
  constructor
  · rintro ⟨a,ha,vals⟩
    exact ⟨a,ha,fun i hi => (eqn i (Finset.mem_biUnion.mpr ⟨a,ha,hi⟩)).symm.trans (vals i hi)⟩
  · rintro ⟨a,ha,vals⟩
    exact ⟨a,ha,fun i hi => (eqn i (Finset.mem_biUnion.mpr ⟨a,ha,hi⟩)).trans (vals i hi)⟩

end PEqualNP.Outside.FormReplay9829
namespace PEqualNP.Outside.FormReplay9829
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers.Readers
open PEqualNP.MetaComplexity.Helpers.PermInputs PEqualNP.MetaComplexity.Helpers.Forest
def Bound (f : F) (n : Nat) := ∀ k, HasCircuitSize 24 (ev f) k → n ≤ k
def atom (v : Nat) (i : V) := v.testBit i.val
def flipWitness (f : F) (p : V) (v : Nat) := ev f (Function.update (atom v) p (!(atom v p))) != ev f (atom v)
def liveWitness (f : F) (p : V) (b : Bool) (v : Nat) :=
  ev f (Function.update (atom v) p b) != ev f (Function.update (atom 0) p b)
theorem depOf (f : F) (p : V) (v : Nat) (ok : flipWitness f p v = true) : Dep (ev f) p :=
  ⟨atom v, by simpa [flipWitness] using ok⟩
theorem ncOf (f : F) (p : V) (b : Bool) (v : Nat) (ok : liveWitness f p b v = true) :
    ∃ x y, ev f (Function.update x p b) ≠ ev f (Function.update y p b) :=
  ⟨atom v,atom 0,by simpa [liveWitness] using ok⟩
theorem raiseCap {f : X → Bool} {s t : Nat} (le : s ≤ t) (x : HasCircuitSize 24 f s) :
    HasCircuitSize 24 f t := by
  obtain ⟨C,fan,cost,sem⟩ := x
  exact ⟨C,fan,cost.trans le,sem⟩
theorem one (f : F) (p : V) (b : Bool) (s v w : Nat)
    (hd : flipWitness f p v = true) (hc : liveWitness f p b w = true)
    (hb : Bound (pin f p b) (s+1)) : Bound f (s+2) := by
  intro k called
  by_contra! small
  have q := one_gate_at 23 (ev f) p b s (depOf f p v hd) (ncOf f p b w hc)
    (raiseCap (by omega) called)
  have e : (fun x => ev f (Function.update x p b)) = ev (pin f p b) :=
    funext (fun x => (pinEval f p b x).symm)
  rw [e] at q
  have := hb s q
  omega
theorem two (f : F) (p : V) (s v w : Nat)
    (hd : flipWitness f p v = true) (hc : ∀ b, liveWitness f p b w = true)
    (hb : ∀ b, Bound (pin f p b) s) : Bound f (s+2) := by
  intro k called
  obtain ⟨b,r,le,q⟩ := gate_elim_at 23 (ev f) p k
    (depOf f p v hd) (fun b => ncOf f p b w (hc b)) called
  have e : (fun x => ev f (Function.update x p b)) = ev (pin f p b) :=
    funext (fun x => (pinEval f p b x).symm)
  rw [e] at q
  have := hb b r q
  omega
theorem rel (f h : F) (π : V → V) (n : Nat) (eqn : rename f π = h) (hb : Bound h n) :
    Bound f n := by
  intro k called
  have q := relabel_size π (ev f) k called
  have e : (fun x => ev f (x ∘ π)) = ev h := funext (fun x => by rw [←eqn,renameEval])
  rw [e] at q
  exact hb k q
theorem active (f : F) (p : V) (dep : Dep (ev f) p) : p ∈ raw f := by
  by_contra no
  obtain ⟨x,h⟩ := dep
  apply h (agree _ _ _ ?_)
  intro i hi
  have ne : i ≠ p := by rintro rfl; exact no hi
  simp [Function.update_of_ne ne]
theorem fan (f : F) (n : Nat)
    (hd : ∃ p, Dep (ev f) p) (nc : RestrNC (ev f)) (nf : NoFunnel (ev f))
    (arm : ∀ p ∈ raw f, ∀ k, Pays (ev f) p k → n ≤ k) : Bound f n := by
  intro k h
  obtain ⟨p,dep,hp⟩ := fanout_step 23 (ev f) k hd nc nf h
  exact arm p (active _ _ dep) k hp
theorem dropBound (f : F) (p : V) (b : Bool) (n d k : Nat)
    (pr : Bound (pin f p b) n) (payment : Drop (ev f) p b d k) : n+d ≤ k := by
  obtain ⟨s,le,h⟩ := payment
  have e : (fun x => ev f (Function.update x p b)) = ev (pin f p b) :=
    funext (fun x => (pinEval f p b x).symm)
  rw [e] at h
  have := pr s h
  omega
theorem arms (f : F) (p : V) (n a b : Nat)
    (ha : Bound (pin f p false) a) (hb : Bound (pin f p true) b)
    (cost : n ≤ min (max (a+3) (b+3)) (min (max (a+4) (b+2)) (max (a+2) (b+4)))) :
    ∀ k, Pays (ev f) p k → n ≤ k := by
  intro k hp
  rcases hp with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩
  all_goals have hl := dropBound _ _ _ _ _ _ ha l
  all_goals have hr := dropBound _ _ _ _ _ _ hb r
  all_goals omega
end PEqualNP.Outside.FormReplay9829
namespace PEqualNP.Outside.FormReplay9829
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers.Readers
open PEqualNP.MetaComplexity.Helpers.PermInputs
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
def form (es : List (V × V)) : F :=
  (es.map (fun e => ({e.1,e.2} : Finset V))).toFinset
theorem formEval (es : List (V × V)) (x : X) :
    ev (form es) x = es.any (fun e => x e.1 && x e.2) := by
  apply Bool.eq_iff_iff.mpr
  simp only [ev,decide_eq_true_eq,holds,form,List.mem_toFinset,List.any_eq_true]
  constructor
  · rintro ⟨s,mem,h⟩
    obtain ⟨e,he,eqn⟩ := List.mem_map.mp mem
    subst s
    exact ⟨e,he,by simp [h e.1 (by simp),h e.2 (by simp)]⟩
  · rintro ⟨e,mem,h⟩
    refine ⟨{e.1,e.2},List.mem_map.mpr ⟨e,mem,rfl⟩,?_⟩
    have hv : x e.1 = true ∧ x e.2 = true := by simpa only [Bool.and_eq_true] using h
    intro i hi
    rcases Finset.mem_insert.mp hi with eq|eq
    · simpa [eq] using hv.1
    · simpa [Finset.mem_singleton.mp eq] using hv.2
def donor (x : Fin 12 → Bool) : Bool := (x 0 && x 6) || (x 0 && x 10) || (x 0 && x 11) || (x 1 && x 5) || (x 1 && x 9) || (x 1 && x 10) || (x 2 && x 8) || (x 2 && x 9) || (x 2 && x 11) || (x 3 && x 7) || (x 3 && x 8) || (x 3 && x 10) || (x 4 && x 6) || (x 4 && x 7) || (x 4 && x 9)
def g385532 := form [(2,13),(3,13),(3,14),(3,18),(4,14),(4,15),(5,13),(5,15),(5,16),(6,14),(6,16),(7,15),(7,18),(8,16),(8,18)]
def g387576 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(5,13),(5,15),(5,16),(6,14),(6,16),(7,15),(7,18),(8,16),(8,18),(11,13)]
def g451836 := form [(2,13),(2,17),(3,13),(3,14),(3,18),(4,14),(4,15),(5,13),(5,15),(6,14),(6,17),(7,15),(7,17),(7,18),(10,18)]
def g500205 := form [(0,15),(2,13),(2,17),(3,13),(3,18),(5,13),(5,15),(5,16),(6,16),(6,17),(7,15),(7,17),(7,18),(8,16),(8,18)]
def g846328 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(6,14),(7,15),(7,18),(8,18),(8,19),(11,13),(11,19)]
def g895418 := form [(1,16),(3,13),(3,18),(4,15),(4,19),(5,13),(5,15),(5,16),(7,15),(7,18),(8,16),(8,18),(8,19),(11,13),(11,19)]
def g895480 := form [(3,13),(3,18),(4,15),(4,19),(5,13),(5,15),(5,16),(6,16),(7,15),(7,18),(8,16),(8,18),(8,19),(11,13),(11,19)]
def g981432 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(7,15),(7,17),(7,18),(8,18),(8,19),(11,13),(11,19),(12,14)]
def g1024508 := form [(2,13),(2,17),(3,13),(3,18),(4,15),(4,19),(5,13),(5,15),(5,16),(6,16),(6,17),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19)]
def g1026490 := form [(1,16),(3,13),(3,18),(4,15),(4,19),(5,13),(5,15),(5,16),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19),(11,13),(11,19)]
def g1026552 := form [(3,13),(3,18),(4,15),(4,19),(5,13),(5,15),(5,16),(6,16),(6,17),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19),(11,13),(11,19)]
def g1026556 := form [(2,13),(2,17),(3,13),(3,18),(4,15),(4,19),(5,13),(5,15),(5,16),(6,16),(6,17),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19),(11,13),(11,19)]
def g1027068 := form [(2,13),(2,17),(3,13),(3,18),(4,15),(4,19),(5,13),(5,15),(5,16),(6,16),(6,17),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19),(9,17),(9,19),(11,13),(11,19)]
def g1040632 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(6,14),(6,16),(6,17),(7,15),(7,17),(7,18)]
def g1040760 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(6,14),(6,16),(6,17),(8,16),(8,18),(8,19)]
def g1040824 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19)]
def g1044728 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(6,14),(6,16),(6,17),(7,15),(7,17),(7,18),(12,14)]
def g1500412 := form [(2,13),(2,17),(3,13),(3,14),(3,18),(4,14),(4,15),(5,13),(5,15),(5,20),(6,14),(6,17),(7,15),(7,17),(7,18),(10,18),(10,20)]
def g2024700 := form [(2,13),(2,17),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,20),(6,14),(6,17),(7,15),(7,17),(7,18),(10,18),(10,20)]
def g2025976 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,20),(6,14),(6,17),(7,15),(7,17),(7,18),(8,18),(8,19),(11,13),(11,19)]
def g2026748 := form [(2,13),(2,17),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,20),(6,14),(6,17),(7,15),(7,17),(7,18),(10,18),(10,20),(11,13),(11,19)]
def g2027260 := form [(2,13),(2,17),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,20),(6,14),(6,17),(7,15),(7,17),(7,18),(9,17),(9,19),(9,20),(10,18),(10,20),(11,13),(11,19)]
def g2027261 := form [(0,15),(2,13),(2,17),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,20),(6,14),(6,17),(7,15),(7,17),(7,18),(9,17),(9,19),(9,20),(10,18),(10,20),(11,13),(11,19)]
def g2030072 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,20),(6,14),(6,17),(7,15),(7,17),(7,18),(8,18),(8,19),(11,13),(11,19),(12,14),(12,20)]
def g2030584 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,20),(6,14),(6,17),(7,15),(7,17),(7,18),(8,18),(8,19),(9,17),(9,19),(9,20),(11,13),(11,19),(12,14),(12,20)]
def g2030588 := form [(2,13),(2,17),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,20),(6,14),(6,17),(7,15),(7,17),(7,18),(8,18),(8,19),(9,17),(9,19),(9,20),(11,13),(11,19),(12,14),(12,20)]
def g2089208 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(7,15),(7,17),(7,18)]
def g2089336 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(8,16),(8,18),(8,19)]
def g2089400 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19)]
def g2091984 := form [(4,14),(4,15),(4,19),(6,14),(6,16),(6,17),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19),(9,17),(9,19),(9,20),(11,13),(11,19)]
def g2092016 := form [(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19),(9,17),(9,19),(9,20),(11,13),(11,19)]
def g3074777 := form [(0,15),(0,21),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(6,14),(6,17),(6,21),(7,15),(7,17),(7,18),(9,17),(9,19),(11,13),(11,19),(11,21)]
def g3074809 := form [(0,15),(0,21),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(6,14),(6,17),(6,21),(7,15),(7,17),(7,18),(9,17),(9,19),(11,13),(11,19),(11,21)]
def g3075037 := form [(0,15),(0,21),(2,13),(2,17),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(6,14),(6,17),(6,21),(7,15),(7,17),(7,18),(8,18),(8,19),(9,17),(9,19),(11,13),(11,19),(11,21)]
def g3075837 := form [(0,15),(0,21),(2,13),(2,17),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(6,14),(6,17),(6,21),(7,15),(7,17),(7,18),(9,17),(9,19),(10,18),(10,21),(11,13),(11,19),(11,21)]
def g3078584 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(7,15),(7,17),(7,18),(8,18),(8,19),(11,13),(11,19),(11,21),(12,14)]
def g3078648 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(6,14),(6,17),(6,21),(7,15),(7,17),(7,18),(8,18),(8,19),(11,13),(11,19),(11,21),(12,14)]
def g3078649 := form [(0,15),(0,21),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(6,14),(6,17),(6,21),(7,15),(7,17),(7,18),(8,18),(8,19),(11,13),(11,19),(11,21),(12,14)]
def g3078653 := form [(0,15),(0,21),(2,13),(2,17),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(6,14),(6,17),(6,21),(7,15),(7,17),(7,18),(8,18),(8,19),(11,13),(11,19),(11,21),(12,14)]
def g3121645 := form [(0,15),(0,21),(2,13),(2,17),(3,13),(3,18),(5,13),(5,15),(5,16),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19)]
def g3122172 := form [(2,13),(2,17),(3,13),(3,18),(4,15),(4,19),(5,13),(5,15),(5,16),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19),(9,17),(9,19)]
def g3122174 := form [(1,16),(2,13),(2,17),(3,13),(3,18),(4,15),(4,19),(5,13),(5,15),(5,16),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19),(9,17),(9,19)]
def g3122175 := form [(0,15),(0,21),(1,16),(2,13),(2,17),(3,13),(3,18),(4,15),(4,19),(5,13),(5,15),(5,16),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19),(9,17),(9,19)]
def g3123199 := form [(0,15),(0,21),(1,16),(2,13),(2,17),(3,13),(3,18),(4,15),(4,19),(5,13),(5,15),(5,16),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19),(9,17),(9,19),(10,18),(10,21)]
def g3123431 := form [(0,15),(0,21),(1,16),(2,13),(2,17),(5,13),(5,15),(5,16),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(11,13),(11,19),(11,21)]
def g3123439 := form [(0,15),(0,21),(1,16),(2,13),(2,17),(3,13),(3,18),(5,13),(5,15),(5,16),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(11,13),(11,19),(11,21)]
def g3123685 := form [(0,15),(0,21),(2,13),(2,17),(5,13),(5,15),(5,16),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19),(11,13),(11,19),(11,21)]
def g3123693 := form [(0,15),(0,21),(2,13),(2,17),(3,13),(3,18),(5,13),(5,15),(5,16),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19),(11,13),(11,19),(11,21)]
def g3123709 := form [(0,15),(0,21),(2,13),(2,17),(3,13),(3,18),(4,15),(4,19),(5,13),(5,15),(5,16),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19),(11,13),(11,19),(11,21)]
def g3123959 := form [(0,15),(0,21),(1,16),(2,13),(2,17),(4,15),(4,19),(5,13),(5,15),(5,16),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(9,17),(9,19),(11,13),(11,19),(11,21)]
def g3123967 := form [(0,15),(0,21),(1,16),(2,13),(2,17),(3,13),(3,18),(4,15),(4,19),(5,13),(5,15),(5,16),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(9,17),(9,19),(11,13),(11,19),(11,21)]
def g3124991 := form [(0,15),(0,21),(1,16),(2,13),(2,17),(3,13),(3,18),(4,15),(4,19),(5,13),(5,15),(5,16),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(9,17),(9,19),(10,18),(10,21),(11,13),(11,19),(11,21)]
def g3137784 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18)]
def g3138041 := form [(0,15),(0,21),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19)]
def g4121852 := form [(2,13),(2,17),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,20),(6,14),(6,17),(6,21),(7,15),(7,17),(7,18),(10,18),(10,20),(10,21)]
def g4122361 := form [(0,15),(0,21),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,20),(6,14),(6,17),(6,21),(7,15),(7,17),(7,18),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21)]
def g4122365 := form [(0,15),(0,21),(2,13),(2,17),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,20),(6,14),(6,17),(6,21),(7,15),(7,17),(7,18),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21)]
def g4123128 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,20),(6,14),(6,17),(6,21),(7,15),(7,17),(7,18),(8,18),(8,19),(11,13),(11,19),(11,21)]
def g4123385 := form [(0,15),(0,21),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,20),(6,14),(6,17),(6,21),(7,15),(7,17),(7,18),(9,17),(9,19),(9,20),(11,13),(11,19),(11,21)]
def g4123389 := form [(0,15),(0,21),(2,13),(2,17),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,20),(6,14),(6,17),(6,21),(7,15),(7,17),(7,18),(9,17),(9,19),(9,20),(11,13),(11,19),(11,21)]
def g4123640 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,20),(6,14),(6,17),(6,21),(7,15),(7,17),(7,18),(8,18),(8,19),(9,17),(9,19),(9,20),(11,13),(11,19),(11,21)]
def g4124409 := form [(0,15),(0,21),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,20),(6,14),(6,17),(6,21),(7,15),(7,17),(7,18),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21)]
def g4124413 := form [(0,15),(0,21),(2,13),(2,17),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,20),(6,14),(6,17),(6,21),(7,15),(7,17),(7,18),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21)]
def g4124664 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,20),(6,14),(6,17),(6,21),(7,15),(7,17),(7,18),(8,18),(8,19),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21)]
def g4125680 := form [(4,14),(4,15),(4,19),(5,13),(5,15),(5,20),(6,14),(6,17),(6,21),(7,15),(7,17),(7,18),(8,18),(8,19),(9,17),(9,19),(9,20),(12,14),(12,20)]
def g4125688 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,20),(6,14),(6,17),(6,21),(7,15),(7,17),(7,18),(8,18),(8,19),(9,17),(9,19),(9,20),(12,14),(12,20)]
def g4126712 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,20),(6,14),(6,17),(6,21),(7,15),(7,17),(7,18),(8,18),(8,19),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(12,14),(12,20)]
def g4127224 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,20),(6,14),(6,17),(6,21),(7,15),(7,17),(7,18),(8,18),(8,19),(11,13),(11,19),(11,21),(12,14),(12,20)]
def g4127736 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,20),(6,14),(6,17),(6,21),(7,15),(7,17),(7,18),(8,18),(8,19),(9,17),(9,19),(9,20),(11,13),(11,19),(11,21),(12,14),(12,20)]
def g4128760 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,20),(6,14),(6,17),(6,21),(7,15),(7,17),(7,18),(8,18),(8,19),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21),(12,14),(12,20)]
def g4128761 := form [(0,15),(0,21),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,20),(6,14),(6,17),(6,21),(7,15),(7,17),(7,18),(8,18),(8,19),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21),(12,14),(12,20)]
def g4128765 := form [(0,15),(0,21),(2,13),(2,17),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,20),(6,14),(6,17),(6,21),(7,15),(7,17),(7,18),(8,18),(8,19),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21),(12,14),(12,20)]
def g4186488 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(8,16),(8,18),(8,19)]
def g4186864 := form [(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(9,17),(9,19),(9,20)]
def g4186992 := form [(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(8,16),(8,18),(8,19),(9,17),(9,19),(9,20)]
def g4187000 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(8,16),(8,18),(8,19),(9,17),(9,19),(9,20)]
def g4187640 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19),(10,18),(10,20),(10,21)]
def g4188024 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(8,16),(8,18),(8,19),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21)]
def g4188912 := form [(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(9,17),(9,19),(9,20),(11,13),(11,19),(11,21)]
def g4188920 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(9,17),(9,19),(9,20),(11,13),(11,19),(11,21)]
def g4189104 := form [(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19),(9,17),(9,19),(9,20),(11,13),(11,19),(11,21)]
def g4189168 := form [(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19),(9,17),(9,19),(9,20),(11,13),(11,19),(11,21)]
def g4189944 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21)]
def g4193264 := form [(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19),(9,17),(9,19),(9,20),(11,13),(11,19),(11,21),(12,14),(12,20)]
def g4193272 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19),(9,17),(9,19),(9,20),(11,13),(11,19),(11,21),(12,14),(12,20)]
def g4194296 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21),(12,14),(12,20)]
def g4194297 := form [(0,15),(0,21),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21),(12,14),(12,20)]
def g4194301 := form [(0,15),(0,21),(2,13),(2,17),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21),(12,14),(12,20)]
def g4579836 := form [(2,13),(3,13),(3,14),(3,18),(4,14),(4,15),(5,13),(5,15),(5,16),(6,14),(6,16),(7,15),(7,18),(7,22),(8,16),(8,18)]
def g4581880 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(5,13),(5,15),(5,16),(6,14),(6,16),(7,15),(7,18),(7,22),(8,16),(8,18),(11,13),(11,22)]
def g4974969 := form [(0,15),(3,13),(3,14),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(6,14),(6,16),(6,17),(8,16),(8,19),(11,13),(11,19),(11,22)]
def g4977648 := form [(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(6,14),(6,16),(6,17),(7,15),(7,17),(7,22),(8,16),(8,19),(9,17),(9,19),(12,14),(12,22)]
def g4979192 := form [(3,13),(3,14),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(6,14),(6,16),(6,17),(7,15),(7,17),(7,22),(8,16),(8,19),(11,13),(11,19),(11,22),(12,14),(12,22)]
def g4979704 := form [(3,13),(3,14),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(6,14),(6,16),(6,17),(7,15),(7,17),(7,22),(8,16),(8,19),(9,17),(9,19),(11,13),(11,19),(11,22),(12,14),(12,22)]
def g5104056 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(7,15),(7,18),(7,22),(8,16),(8,18),(8,19)]
def g5234936 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(6,14),(6,16),(6,17),(7,15),(7,17),(7,18),(7,22)]
def g5236920 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(7,15),(7,17),(7,18),(7,22),(11,13),(11,19),(11,22)]
def g5237176 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(11,13),(11,19),(11,22)]
def g5237180 := form [(2,13),(2,17),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(11,13),(11,19),(11,22)]
def g5239288 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(6,14),(6,16),(6,17),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(12,14),(12,22)]
def g6251004 := form [(2,13),(2,17),(3,13),(3,14),(3,18),(4,14),(4,19),(5,13),(5,16),(5,20),(6,14),(6,16),(6,17),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19)]
def g6254072 := form [(3,13),(3,14),(3,18),(4,14),(4,19),(5,13),(5,16),(5,20),(6,14),(6,16),(6,17),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(10,18),(10,20),(11,13),(11,19),(11,22)]
def g6254584 := form [(3,13),(3,14),(3,18),(4,14),(4,19),(5,13),(5,16),(5,20),(6,14),(6,16),(6,17),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(9,17),(9,19),(9,20),(10,18),(10,20),(11,13),(11,19),(11,22)]
def g6254588 := form [(2,13),(2,17),(3,13),(3,14),(3,18),(4,14),(4,19),(5,13),(5,16),(5,20),(6,14),(6,16),(6,17),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(9,17),(9,19),(9,20),(10,18),(10,20),(11,13),(11,19),(11,22)]
def g6254590 := form [(1,16),(1,22),(2,13),(2,17),(3,13),(3,14),(3,18),(4,14),(4,19),(5,13),(5,16),(5,20),(6,14),(6,16),(6,17),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(9,17),(9,19),(9,20),(10,18),(10,20),(11,13),(11,19),(11,22)]
def g6283704 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19)]
def g6283708 := form [(2,13),(2,17),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19)]
def g6285560 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(7,15),(7,17),(7,18),(7,22),(11,13),(11,19),(11,22)]
def g6285816 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(11,13),(11,19),(11,22)]
def g6286072 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(7,15),(7,17),(7,18),(7,22),(9,17),(9,19),(9,20),(11,13),(11,19),(11,22)]
def g6286264 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(9,17),(9,19),(9,20),(11,13),(11,19),(11,22)]
def g6286320 := form [(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(9,17),(9,19),(9,20),(11,13),(11,19),(11,22)]
def g6286584 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(7,15),(7,17),(7,18),(7,22),(10,18),(10,20),(11,13),(11,19),(11,22)]
def g6287096 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(7,15),(7,17),(7,18),(7,22),(9,17),(9,19),(9,20),(10,18),(10,20),(11,13),(11,19),(11,22)]
def g6289912 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(11,13),(11,19),(11,22),(12,14),(12,20),(12,22)]
def g6290424 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(9,17),(9,19),(9,20),(11,13),(11,19),(11,22),(12,14),(12,20),(12,22)]
def g6290428 := form [(2,13),(2,17),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(9,17),(9,19),(9,20),(11,13),(11,19),(11,22),(12,14),(12,20),(12,22)]
def g7334072 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(7,15),(7,17),(7,18),(7,22),(11,13),(11,19),(11,21),(11,22)]
def g7334136 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(11,13),(11,19),(11,21),(11,22)]
def g7334328 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(11,13),(11,19),(11,21),(11,22)]
def g7334361 := form [(0,15),(0,21),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(11,13),(11,19),(11,21),(11,22)]
def g7334365 := form [(0,15),(0,21),(2,13),(2,17),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(11,13),(11,19),(11,21),(11,22)]
def g7338424 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(11,13),(11,19),(11,21),(11,22),(12,14),(12,22)]
def g7338488 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(11,13),(11,19),(11,21),(11,22),(12,14),(12,22)]
def g7338489 := form [(0,15),(0,21),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(11,13),(11,19),(11,21),(11,22),(12,14),(12,22)]
def g7338493 := form [(0,15),(0,21),(2,13),(2,17),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(11,13),(11,19),(11,21),(11,22),(12,14),(12,22)]
def g8381168 := form [(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(9,17),(9,19),(9,20)]
def g8381176 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(9,17),(9,19),(9,20)]
def g8381944 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(10,18),(10,20),(10,21)]
def g8382200 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21)]
def g8382202 := form [(1,16),(1,22),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21)]
def g8382712 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(11,13),(11,19),(11,21),(11,22)]
def g8383224 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(9,17),(9,19),(9,20),(11,13),(11,19),(11,21),(11,22)]
def g8383416 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(9,17),(9,19),(9,20),(11,13),(11,19),(11,21),(11,22)]
def g8383472 := form [(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(9,17),(9,19),(9,20),(11,13),(11,19),(11,21),(11,22)]
def g8383480 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(9,17),(9,19),(9,20),(11,13),(11,19),(11,21),(11,22)]
def g8384248 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21),(11,22)]
def g8384250 := form [(1,16),(1,22),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21),(11,22)]
def g8384504 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21),(11,22)]
def g8384506 := form [(1,16),(1,22),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21),(11,22)]
def g8384507 := form [(0,15),(0,21),(1,16),(1,22),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21),(11,22)]
def g8384511 := form [(0,15),(0,21),(1,16),(1,22),(2,13),(2,17),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21),(11,22)]
def g8385016 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(12,14),(12,20),(12,22)]
def g8385520 := form [(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(9,17),(9,19),(9,20),(12,14),(12,20),(12,22)]
def g8385528 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(9,17),(9,19),(9,20),(12,14),(12,20),(12,22)]
def g8386552 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(12,14),(12,20),(12,22)]
def g8386554 := form [(1,16),(1,22),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(12,14),(12,20),(12,22)]
def g8386555 := form [(0,15),(0,21),(1,16),(1,22),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(12,14),(12,20),(12,22)]
def g8386559 := form [(0,15),(0,21),(1,16),(1,22),(2,13),(2,17),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(12,14),(12,20),(12,22)]
def g8387064 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(11,13),(11,19),(11,21),(11,22),(12,14),(12,20),(12,22)]
def g8387576 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(9,17),(9,19),(9,20),(11,13),(11,19),(11,21),(11,22),(12,14),(12,20),(12,22)]
def g8388600 := form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21),(11,22),(12,14),(12,20),(12,22)]
def g8388602 := form [(1,16),(1,22),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21),(11,22),(12,14),(12,20),(12,22)]
def g8388603 := form [(0,15),(0,21),(1,16),(1,22),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21),(11,22),(12,14),(12,20),(12,22)]
def g8388607 := form [(0,15),(0,21),(1,16),(1,22),(2,13),(2,17),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21),(11,22),(12,14),(12,20),(12,22)]
def g12511717 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(5,13),(5,15),(5,20),(6,14),(6,17),(6,21),(7,15),(7,17),(7,18),(8,18),(8,19),(8,23),(11,13),(11,19),(11,21)]
def g12511725 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(5,13),(5,15),(5,20),(6,14),(6,17),(6,21),(7,15),(7,17),(7,18),(8,18),(8,19),(8,23),(11,13),(11,19),(11,21)]
def g12512245 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(4,14),(4,15),(4,19),(5,13),(5,15),(5,20),(6,14),(6,17),(6,21),(7,15),(7,17),(7,18),(8,18),(8,19),(8,23),(9,17),(9,19),(9,20),(11,13),(11,19),(11,21)]
def g12512253 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,20),(6,14),(6,17),(6,21),(7,15),(7,17),(7,18),(8,18),(8,19),(8,23),(9,17),(9,19),(9,20),(11,13),(11,19),(11,21)]
def g12513021 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,20),(6,14),(6,17),(6,21),(7,15),(7,17),(7,18),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21)]
def g12513277 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,20),(6,14),(6,17),(6,21),(7,15),(7,17),(7,18),(8,18),(8,19),(8,23),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21)]
def g12515813 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(5,13),(5,15),(5,20),(6,14),(6,17),(6,21),(7,15),(7,17),(7,18),(8,18),(8,19),(8,23),(11,13),(11,19),(11,21),(12,14),(12,20),(12,23)]
def g12515821 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(5,13),(5,15),(5,20),(6,14),(6,17),(6,21),(7,15),(7,17),(7,18),(8,18),(8,19),(8,23),(11,13),(11,19),(11,21),(12,14),(12,20),(12,23)]
def g12515837 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,20),(6,14),(6,17),(6,21),(7,15),(7,17),(7,18),(8,18),(8,19),(8,23),(11,13),(11,19),(11,21),(12,14),(12,20),(12,23)]
def g12516349 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,20),(6,14),(6,17),(6,21),(7,15),(7,17),(7,18),(8,18),(8,19),(8,23),(9,17),(9,19),(9,20),(11,13),(11,19),(11,21),(12,14),(12,20),(12,23)]
def g12517373 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,20),(6,14),(6,17),(6,21),(7,15),(7,17),(7,18),(8,18),(8,19),(8,23),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21),(12,14),(12,20),(12,23)]
def g12575077 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(8,16),(8,18),(8,19),(8,23)]
def g12575085 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(8,16),(8,18),(8,19),(8,23)]
def g12575101 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(8,16),(8,18),(8,19),(8,23)]
def g12575613 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(8,16),(8,18),(8,19),(8,23),(9,17),(9,19),(9,20)]
def g12576637 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(8,16),(8,18),(8,19),(8,23),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21)]
def g12577004 := form [(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(11,13),(11,19),(11,21)]
def g12577260 := form [(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19),(8,23),(11,13),(11,19),(11,21)]
def g12577521 := form [(0,15),(0,21),(0,23),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(9,17),(9,19),(9,20),(11,13),(11,19),(11,21)]
def g12577532 := form [(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(9,17),(9,19),(9,20),(11,13),(11,19),(11,21)]
def g12577757 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19),(8,23),(9,17),(9,19),(9,20),(11,13),(11,19),(11,21)]
def g12577772 := form [(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19),(8,23),(9,17),(9,19),(9,20),(11,13),(11,19),(11,21)]
def g12577774 := form [(1,16),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19),(8,23),(9,17),(9,19),(9,20),(11,13),(11,19),(11,21)]
def g12577781 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19),(8,23),(9,17),(9,19),(9,20),(11,13),(11,19),(11,21)]
def g12577783 := form [(0,15),(0,21),(0,23),(1,16),(2,13),(2,17),(2,23),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19),(8,23),(9,17),(9,19),(9,20),(11,13),(11,19),(11,21)]
def g12577789 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19),(8,23),(9,17),(9,19),(9,20),(11,13),(11,19),(11,21)]
def g12577791 := form [(0,15),(0,21),(0,23),(1,16),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19),(8,23),(9,17),(9,19),(9,20),(11,13),(11,19),(11,21)]
def g12578557 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21)]
def g12578559 := form [(0,15),(0,21),(0,23),(1,16),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21)]
def g12578813 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19),(8,23),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21)]
def g12578815 := form [(0,15),(0,21),(0,23),(1,16),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19),(8,23),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21)]
def g12581100 := form [(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(11,13),(11,19),(11,21),(12,14),(12,20),(12,23)]
def g12581113 := form [(0,15),(0,21),(0,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(11,13),(11,19),(11,21),(12,14),(12,20),(12,23)]
def g12581117 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(11,13),(11,19),(11,21),(12,14),(12,20),(12,23)]
def g12581349 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19),(8,23),(11,13),(11,19),(11,21),(12,14),(12,20),(12,23)]
def g12581357 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19),(8,23),(11,13),(11,19),(11,21),(12,14),(12,20),(12,23)]
def g12581373 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19),(8,23),(11,13),(11,19),(11,21),(12,14),(12,20),(12,23)]
def g12581629 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(9,17),(9,19),(9,20),(11,13),(11,19),(11,21),(12,14),(12,20),(12,23)]
def g12581885 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19),(8,23),(9,17),(9,19),(9,20),(11,13),(11,19),(11,21),(12,14),(12,20),(12,23)]
def g12582653 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21),(12,14),(12,20),(12,23)]
def g12582655 := form [(0,15),(0,21),(0,23),(1,16),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21),(12,14),(12,20),(12,23)]
def g12582909 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19),(8,23),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21),(12,14),(12,20),(12,23)]
def g12582911 := form [(0,15),(0,21),(0,23),(1,16),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(8,16),(8,18),(8,19),(8,23),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21),(12,14),(12,20),(12,23)]
def g16769525 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(8,23)]
def g16769533 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(8,23)]
def g16769535 := form [(0,15),(0,21),(0,23),(1,16),(1,22),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(8,23)]
def g16770047 := form [(0,15),(0,21),(0,23),(1,16),(1,22),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(8,23),(9,17),(9,19),(9,20)]
def g16771071 := form [(0,15),(0,21),(0,23),(1,16),(1,22),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(8,23),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21)]
def g16771309 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(11,13),(11,19),(11,21),(11,22)]
def g16771325 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(11,13),(11,19),(11,21),(11,22)]
def g16771564 := form [(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(8,23),(11,13),(11,19),(11,21),(11,22)]
def g16771581 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(8,23),(11,13),(11,19),(11,21),(11,22)]
def g16771837 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(9,17),(9,19),(9,20),(11,13),(11,19),(11,21),(11,22)]
def g16772076 := form [(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(8,23),(9,17),(9,19),(9,20),(11,13),(11,19),(11,21),(11,22)]
def g16772078 := form [(1,16),(1,22),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(8,23),(9,17),(9,19),(9,20),(11,13),(11,19),(11,21),(11,22)]
def g16772085 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(8,23),(9,17),(9,19),(9,20),(11,13),(11,19),(11,21),(11,22)]
def g16772087 := form [(0,15),(0,21),(0,23),(1,16),(1,22),(2,13),(2,17),(2,23),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(8,23),(9,17),(9,19),(9,20),(11,13),(11,19),(11,21),(11,22)]
def g16772093 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(8,23),(9,17),(9,19),(9,20),(11,13),(11,19),(11,21),(11,22)]
def g16772095 := form [(0,15),(0,21),(0,23),(1,16),(1,22),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(8,23),(9,17),(9,19),(9,20),(11,13),(11,19),(11,21),(11,22)]
def g16772861 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21),(11,22)]
def g16772863 := form [(0,15),(0,21),(0,23),(1,16),(1,22),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21),(11,22)]
def g16773117 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(8,23),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21),(11,22)]
def g16773119 := form [(0,15),(0,21),(0,23),(1,16),(1,22),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(8,23),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21),(11,22)]
def g16775677 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(8,23),(11,13),(11,19),(11,21),(11,22),(12,14),(12,20),(12,22),(12,23)]
def g16775679 := form [(0,15),(0,21),(0,23),(1,16),(1,22),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(8,23),(11,13),(11,19),(11,21),(11,22),(12,14),(12,20),(12,22),(12,23)]
def g16776189 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(8,23),(9,17),(9,19),(9,20),(11,13),(11,19),(11,21),(11,22),(12,14),(12,20),(12,22),(12,23)]
def g16776191 := form [(0,15),(0,21),(0,23),(1,16),(1,22),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(8,23),(9,17),(9,19),(9,20),(11,13),(11,19),(11,21),(11,22),(12,14),(12,20),(12,22),(12,23)]
def g16777213 := form [(0,15),(0,21),(0,23),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(8,23),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21),(11,22),(12,14),(12,20),(12,22),(12,23)]
def g16777215 := form [(0,15),(0,21),(0,23),(1,16),(1,22),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(8,23),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21),(11,22),(12,14),(12,20),(12,22),(12,23)]
def p0 : V → V := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]
def p1 : V → V := ![2,1,0,4,3,5,6,11,8,10,9,7,12,15,14,13,16,21,19,18,20,17,22,23]
def p2 : V → V := ![0,1,2,9,10,6,5,11,8,3,4,7,12,17,20,21,16,13,19,18,14,15,22,23]
def p3 : V → V := ![2,1,0,10,9,6,5,7,8,4,3,11,12,21,20,17,16,15,18,19,14,13,22,23]
def p4 : V → V := ![0,1,2,9,4,7,11,5,12,3,10,6,8,17,19,15,22,13,20,14,18,21,16,23]
def p5 : V → V := ![2,1,0,4,9,7,11,6,12,10,3,5,8,15,19,17,22,21,14,20,18,13,16,23]
def p6 : V → V := ![0,1,2,3,10,11,7,6,12,9,4,5,8,13,18,21,22,17,14,20,19,15,16,23]
def p7 : V → V := ![2,1,0,10,3,11,7,5,12,4,9,6,8,21,18,13,22,15,20,14,19,17,16,23]
def p8 : V → V := ![0,1,4,3,10,6,8,11,5,9,2,12,7,14,18,21,16,19,13,20,17,23,22,15]
def p9 : V → V := ![4,1,0,10,3,6,8,12,5,2,9,11,7,21,18,14,16,23,20,13,17,19,22,15]
def p10 : V → V := ![0,1,4,9,2,8,6,12,5,3,10,11,7,19,17,23,16,14,20,13,18,21,22,15]
def p11 : V → V := ![4,1,0,2,9,8,6,11,5,10,3,12,7,23,17,19,16,21,13,20,18,14,22,15]
def p12 : V → V := ![0,1,4,9,10,11,12,6,7,3,2,8,5,19,20,21,22,14,17,18,13,23,16,15]
def p13 : V → V := ![4,1,0,10,9,11,12,8,7,2,3,6,5,21,20,19,22,23,18,17,13,14,16,15]
def p14 : V → V := ![0,1,4,3,2,12,11,8,7,9,10,6,5,14,13,23,22,19,18,17,20,21,16,15]
def p15 : V → V := ![4,1,0,2,3,12,11,6,7,10,9,8,5,23,13,14,22,21,17,18,20,19,16,15]
def p16 : V → V := ![0,1,10,9,4,5,8,7,6,3,2,12,11,20,19,15,16,18,17,14,13,23,22,21]
def p17 : V → V := ![10,1,0,4,9,5,8,12,6,2,3,7,11,15,19,20,16,23,14,17,13,18,22,21]
def p18 : V → V := ![0,1,10,3,4,7,12,5,11,9,2,8,6,18,14,15,22,20,13,19,17,23,16,21]
def p19 : V → V := ![10,1,0,4,3,7,12,8,11,2,9,5,6,15,14,18,22,23,19,13,17,20,16,21]
def p20 : V → V := ![0,1,10,3,2,8,5,12,6,9,4,7,11,18,13,23,16,20,14,17,19,15,22,21]
def p21 : V → V := ![10,1,0,2,3,8,5,7,6,4,9,12,11,23,13,18,16,15,17,14,19,20,22,21]
def p22 : V → V := ![0,1,10,9,2,12,7,8,11,3,4,5,6,20,17,23,22,18,19,13,14,15,16,21]
def p23 : V → V := ![10,1,0,2,9,12,7,5,11,4,3,8,6,23,17,20,22,15,13,19,14,18,16,21]
def p24 : V → V := ![2,1,3,4,9,6,8,7,5,10,0,12,11,14,19,17,16,18,15,20,21,23,22,13]
def p25 : V → V := ![3,1,2,9,4,6,8,12,5,0,10,7,11,17,19,14,16,23,20,15,21,18,22,13]
def p26 : V → V := ![2,1,3,10,9,7,12,6,11,4,0,8,5,18,20,17,22,14,21,19,15,23,16,13]
def p27 : V → V := ![3,1,2,9,10,7,12,8,11,0,4,6,5,17,20,18,22,23,19,21,15,14,16,13]
def p28 : V → V := ![2,1,3,10,0,8,6,12,5,4,9,7,11,18,21,23,16,14,20,15,19,17,22,13]
def p29 : V → V := ![3,1,2,0,10,8,6,7,5,9,4,12,11,23,21,18,16,17,15,20,19,14,22,13]
def p30 : V → V := ![2,1,3,4,0,12,7,8,11,10,9,6,5,14,15,23,22,18,19,21,20,17,16,13]
def p31 : V → V := ![3,1,2,0,4,12,7,6,11,9,10,8,5,23,15,14,22,17,21,19,20,18,16,13]
def p32 : V → V := ![2,1,9,10,3,5,8,11,6,4,0,12,7,20,18,13,16,19,21,14,15,23,22,17]
def p33 : V → V := ![9,1,2,3,10,5,8,12,6,0,4,11,7,13,18,20,16,23,14,21,15,19,22,17]
def p34 : V → V := ![2,1,9,4,0,8,5,12,6,10,3,11,7,19,15,23,16,20,14,21,18,13,22,17]
def p35 : V → V := ![9,1,2,0,4,8,5,11,6,3,10,12,7,23,15,19,16,13,21,14,18,20,22,17]
def p36 : V → V := ![2,1,9,4,3,11,12,5,7,10,0,8,6,19,14,13,22,20,15,18,21,23,16,17]
def p37 : V → V := ![9,1,2,3,4,11,12,8,7,0,10,5,6,13,14,19,22,23,18,15,21,20,16,17]
def p38 : V → V := ![2,1,9,10,0,12,11,8,7,4,3,5,6,20,21,23,22,19,18,15,14,13,16,17]
def p39 : V → V := ![9,1,2,0,10,12,11,5,7,3,4,8,6,23,21,20,22,13,15,18,14,19,16,17]
def p40 : V → V := ![3,1,4,0,2,5,8,11,6,9,10,7,12,15,23,13,16,19,21,17,20,18,22,14]
def p41 : V → V := ![4,1,3,2,0,5,8,7,6,10,9,11,12,13,23,15,16,18,17,21,20,19,22,14]
def p42 : V → V := ![3,1,4,0,10,7,11,8,12,9,2,5,6,15,21,18,22,19,23,20,17,13,16,14]
def p43 : V → V := ![4,1,3,10,0,7,11,5,12,2,9,8,6,18,21,15,22,13,20,23,17,19,16,14]
def p44 : V → V := ![3,1,4,9,10,8,5,7,6,0,2,11,12,19,20,18,16,15,17,21,23,13,22,14]
def p45 : V → V := ![4,1,3,10,9,8,5,11,6,2,0,7,12,18,20,19,16,13,21,17,23,15,22,14]
def p46 : V → V := ![3,1,4,9,2,11,7,5,12,0,10,8,6,19,17,13,22,15,20,23,21,18,16,14]
def p47 : V → V := ![4,1,3,2,9,11,7,8,12,10,0,5,6,13,17,19,22,18,23,20,21,15,16,14]
def p48 : V → V := ![3,1,10,9,2,5,6,11,8,0,4,12,7,20,17,13,16,21,19,23,15,14,22,18]
def p49 : V → V := ![10,1,3,2,9,5,6,12,8,4,0,11,7,13,17,20,16,14,23,19,15,21,22,18]
def p50 : V → V := ![3,1,10,0,4,6,5,12,8,9,2,11,7,21,15,14,16,20,23,19,17,13,22,18]
def p51 : V → V := ![10,1,3,4,0,6,5,11,8,2,9,12,7,14,15,21,16,13,19,23,17,20,22,18]
def p52 : V → V := ![3,1,10,0,2,11,12,5,7,9,4,6,8,21,23,13,22,20,15,17,19,14,16,18]
def p53 : V → V := ![10,1,3,2,0,11,12,6,7,4,9,5,8,13,23,21,22,14,17,15,19,20,16,18]
def p54 : V → V := ![3,1,10,9,4,12,11,6,7,0,2,5,8,20,19,14,22,21,17,15,23,13,16,18]
def p55 : V → V := ![10,1,3,4,9,12,11,5,7,2,0,6,8,14,19,20,22,13,15,17,23,21,16,18]
def p56 : V → V := ![4,1,9,10,0,5,6,7,8,2,3,12,11,20,21,15,16,17,18,23,13,14,22,19]
def p57 : V → V := ![9,1,4,0,10,5,6,12,8,3,2,7,11,15,21,20,16,14,23,18,13,17,22,19]
def p58 : V → V := ![4,1,9,2,3,6,5,12,8,10,0,7,11,17,13,14,16,20,23,18,21,15,22,19]
def p59 : V → V := ![9,1,4,3,2,6,5,7,8,0,10,12,11,14,13,17,16,15,18,23,21,20,22,19]
def p60 : V → V := ![4,1,9,2,0,7,12,5,11,10,3,6,8,17,23,15,22,20,13,21,18,14,16,19]
def p61 : V → V := ![9,1,4,0,2,7,12,6,11,3,10,5,8,15,23,17,22,14,21,13,18,20,16,19]
def p62 : V → V := ![4,1,9,10,3,12,7,6,11,2,0,5,8,20,18,14,22,17,21,13,23,15,16,19]
def p63 : V → V := ![9,1,4,3,10,12,7,5,11,0,2,6,8,14,18,20,22,15,13,21,23,17,16,19]
def p64 : V → V := ![9,1,10,0,2,6,8,7,5,3,4,11,12,21,23,17,16,18,15,13,14,19,22,20]
def p65 : V → V := ![10,1,9,2,0,6,8,11,5,4,3,7,12,17,23,21,16,19,13,15,14,18,22,20]
def p66 : V → V := ![9,1,10,3,2,7,11,6,12,0,4,8,5,18,13,17,22,21,14,23,15,19,16,20]
def p67 : V → V := ![10,1,9,2,3,7,11,8,12,4,0,6,5,17,13,18,22,19,23,14,15,21,16,20]
def p68 : V → V := ![9,1,10,3,4,8,6,11,5,0,2,7,12,18,14,19,16,21,13,15,23,17,22,20]
def p69 : V → V := ![10,1,9,4,3,8,6,7,5,2,0,11,12,19,14,18,16,17,15,13,23,21,22,20]
def p70 : V → V := ![9,1,10,0,4,11,7,8,12,3,2,6,5,21,15,19,22,18,23,14,13,17,16,20]
def p71 : V → V := ![10,1,9,4,0,11,7,6,12,2,3,8,5,19,15,21,22,17,14,23,13,18,16,20]
private def d5104056 : V → Fin 12 := ![0,0,0,0,2,4,0,1,3,0,0,0,0,6,11,9,7,0,10,8,0,0,5,0]
private theorem v5104056_19 : Bound g5104056 19 := by
  intro k h
  by_contra! lt
  have h18 := relabel_size d5104056 (ev g5104056) 18 (raiseCap (by omega) h)
  have e : (fun x => ev g5104056 (x ∘ d5104056)) = donor := by
    funext x
    change ev (form _) _ = donor _
    rw [formEval]
    simp [Function.comp_def,d5104056,donor,List.any] <;> ac_rfl
  rw [e] at h18
  exact PEqualNP.Outside.L_meta_9752 h18
private def d895480 : V → Fin 12 := ![0,0,0,8,6,9,5,7,10,0,0,11,0,2,0,4,1,0,3,0,0,0,0,0]
private theorem v895480_19 : Bound g895480 19 := by
  intro k h
  by_contra! lt
  have h18 := relabel_size d895480 (ev g895480) 18 (raiseCap (by omega) h)
  have e : (fun x => ev g895480 (x ∘ d895480)) = donor := by
    funext x
    change ev (form _) _ = donor _
    rw [formEval]
    simp [Function.comp_def,d895480,donor,List.any] <;> ac_rfl
  rw [e] at h18
  exact PEqualNP.Outside.L_meta_9752 h18
private def d387576 : V → Fin 12 := ![0,0,0,9,8,10,11,7,6,0,0,5,0,1,2,3,0,0,4,0,0,0,0,0]
private theorem v387576_19 : Bound g387576 19 := by
  intro k h
  by_contra! lt
  have h18 := relabel_size d387576 (ev g387576) 18 (raiseCap (by omega) h)
  have e : (fun x => ev g387576 (x ∘ d387576)) = donor := by
    funext x
    change ev (form _) _ = donor _
    rw [formEval]
    simp [Function.comp_def,d387576,donor,List.any] <;> ac_rfl
  rw [e] at h18
  exact PEqualNP.Outside.L_meta_9752 h18
private def d1040760 : V → Fin 12 := ![0,0,0,2,4,0,1,0,3,0,0,0,0,11,9,6,10,5,8,7,0,0,0,0]
private theorem v1040760_19 : Bound g1040760 19 := by
  intro k h
  by_contra! lt
  have h18 := relabel_size d1040760 (ev g1040760) 18 (raiseCap (by omega) h)
  have e : (fun x => ev g1040760 (x ∘ d1040760)) = donor := by
    funext x
    change ev (form _) _ = donor _
    rw [formEval]
    simp [Function.comp_def,d1040760,donor,List.any] <;> ac_rfl
  rw [e] at h18
  exact PEqualNP.Outside.L_meta_9752 h18
private def d1040632 : V → Fin 12 := ![0,0,0,2,1,0,4,3,0,0,0,0,0,11,9,10,6,7,8,5,0,0,0,0]
private theorem v1040632_19 : Bound g1040632 19 := by
  intro k h
  by_contra! lt
  have h18 := relabel_size d1040632 (ev g1040632) 18 (raiseCap (by omega) h)
  have e : (fun x => ev g1040632 (x ∘ d1040632)) = donor := by
    funext x
    change ev (form _) _ = donor _
    rw [formEval]
    simp [Function.comp_def,d1040632,donor,List.any] <;> ac_rfl
  rw [e] at h18
  exact PEqualNP.Outside.L_meta_9752 h18
private def d1040824 : V → Fin 12 := ![0,0,0,0,2,4,0,1,3,0,0,0,0,6,11,9,7,5,10,8,0,0,0,0]
private theorem v1040824_19 : Bound g1040824 19 := by
  intro k h
  by_contra! lt
  have h18 := relabel_size d1040824 (ev g1040824) 18 (raiseCap (by omega) h)
  have e : (fun x => ev g1040824 (x ∘ d1040824)) = donor := by
    funext x
    change ev (form _) _ = donor _
    rw [formEval]
    simp [Function.comp_def,d1040824,donor,List.any] <;> ac_rfl
  rw [e] at h18
  exact PEqualNP.Outside.L_meta_9752 h18
private def d846328 : V → Fin 12 := ![0,0,0,9,10,8,5,7,6,0,0,11,0,2,1,3,0,0,4,0,0,0,0,0]
private theorem v846328_19 : Bound g846328 19 := by
  intro k h
  by_contra! lt
  have h18 := relabel_size d846328 (ev g846328) 18 (raiseCap (by omega) h)
  have e : (fun x => ev g846328 (x ∘ d846328)) = donor := by
    funext x
    change ev (form _) _ = donor _
    rw [formEval]
    simp [Function.comp_def,d846328,donor,List.any] <;> ac_rfl
  rw [e] at h18
  exact PEqualNP.Outside.L_meta_9752 h18
private def d385532 : V → Fin 12 := ![0,0,5,9,8,10,11,7,6,0,0,0,0,1,2,3,0,0,4,0,0,0,0,0]
private theorem v385532_19 : Bound g385532 19 := by
  intro k h
  by_contra! lt
  have h18 := relabel_size d385532 (ev g385532) 18 (raiseCap (by omega) h)
  have e : (fun x => ev g385532 (x ∘ d385532)) = donor := by
    funext x
    change ev (form _) _ = donor _
    rw [formEval]
    simp [Function.comp_def,d385532,donor,List.any] <;> ac_rfl
  rw [e] at h18
  exact PEqualNP.Outside.L_meta_9752 h18
private def d895418 : V → Fin 12 := ![0,5,0,8,6,9,0,7,10,0,0,11,0,2,0,4,1,0,3,0,0,0,0,0]
private theorem v895418_19 : Bound g895418 19 := by
  intro k h
  by_contra! lt
  have h18 := relabel_size d895418 (ev g895418) 18 (raiseCap (by omega) h)
  have e : (fun x => ev g895418 (x ∘ d895418)) = donor := by
    funext x
    change ev (form _) _ = donor _
    rw [formEval]
    simp [Function.comp_def,d895418,donor,List.any] <;> ac_rfl
  rw [e] at h18
  exact PEqualNP.Outside.L_meta_9752 h18
private def d500205 : V → Fin 12 := ![5,0,8,11,0,9,7,10,6,0,0,0,0,2,0,1,4,3,0,0,0,0,0,0]
private theorem v500205_19 : Bound g500205 19 := by
  intro k h
  by_contra! lt
  have h18 := relabel_size d500205 (ev g500205) 18 (raiseCap (by omega) h)
  have e : (fun x => ev g500205 (x ∘ d500205)) = donor := by
    funext x
    change ev (form _) _ = donor _
    rw [formEval]
    simp [Function.comp_def,d500205,donor,List.any] <;> ac_rfl
  rw [e] at h18
  exact PEqualNP.Outside.L_meta_9752 h18
private def d451836 : V → Fin 12 := ![0,0,8,9,6,11,7,10,0,0,5,0,0,2,4,0,0,3,1,0,0,0,0,0]
private theorem v451836_19 : Bound g451836 19 := by
  intro k h
  by_contra! lt
  have h18 := relabel_size d451836 (ev g451836) 18 (raiseCap (by omega) h)
  have e : (fun x => ev g451836 (x ∘ d451836)) = donor := by
    funext x
    change ev (form _) _ = donor _
    rw [formEval]
    simp [Function.comp_def,d451836,donor,List.any] <;> ac_rfl
  rw [e] at h18
  exact PEqualNP.Outside.L_meta_9752 h18
def single (r : V) (i : V) : Bool := decide (i = r)
def dyad (p r : V) (i : V) : Bool := decide (i = p ∨ i = r)
theorem samples (p q r : V) (pq : p ≠ q) (rp : r ≠ p) (rq : r ≠ q) :
    set2 (single r) p false q false = single r ∧
    set2 (single r) p true q false = dyad p r ∧
    set2 (single r) p false q true = dyad q r := by
  refine ⟨?_,?_,?_⟩ <;> funext i <;> dsimp only [set2]
  all_goals
    by_cases iq : i = q
    · subst i
      simp [single,dyad,Ne.symm pq,Ne.symm rq]
    · rw [Function.update_of_ne iq]
      by_cases ip : i = p
      · subst i
        simp [single,dyad,pq,Ne.symm rp]
      · simp [Function.update_of_ne ip,single,dyad,ip,iq]
def Matches (f : F) (t : V → Nat) : Prop :=
  (∀ r, ev f (single r) = false) ∧ (∀ p r, p ≠ r → ev f (dyad p r) = (t p).testBit r.val)
def SepRows (carrier : Finset V) (t : V → Nat) : Prop :=
  ∀ p ∈ carrier, ∀ q ∈ carrier, p ≠ q →
    (∃ r : V, r ≠ p ∧ r ≠ q ∧ (t p).testBit r.val = true) ∧
    (∃ r : V, r ≠ p ∧ r ≠ q ∧ (t q).testBit r.val = true) ∧
    (∃ r : V, r ≠ p ∧ r ≠ q ∧ (t p).testBit r.val ≠ (t q).testBit r.val)
instance (c : Finset V) (t : V → Nat) : Decidable (SepRows c t) := by unfold SepRows; infer_instance
instance (f : F) (t : V → Nat) : Decidable (Matches f t) := by unfold Matches; infer_instance
theorem noFunnelRows (f : F) (t : V → Nat) (m : Matches f t) (s : SepRows (raw f) t) :
    NoFunnel (ev f) := by
  apply noFunnel_of_sep
  intro p q pq hp hq
  obtain ⟨⟨a,ap,aq,hit⟩,⟨b,bp,bq,hit2⟩,⟨c,cp,cq,ne⟩⟩ := s p (active _ _ hp) q (active _ _ hq) pq
  obtain ⟨a0,a1,_⟩ := samples p q a pq ap aq
  obtain ⟨b0,_,b1⟩ := samples p q b pq bp bq
  obtain ⟨_,c1,c2⟩ := samples p q c pq cp cq
  refine ⟨⟨single a,?_⟩,⟨single b,?_⟩,⟨single c,?_⟩⟩
  · rw [a1,a0,m.1,m.2 _ _ ap.symm,hit]
    decide
  · rw [b1,b0,m.1,m.2 _ _ bq.symm,hit2]
    decide
  · rw [c1,c2,m.2 _ _ cp.symm,m.2 _ _ cq.symm]
    exact ne
def drow8384248 : V → Nat := ![0,0,0,286720,573440,1155072,2310144,4620288,0,1703936,3407872,6823936,0,2088,88,176,96,704,1160,2576,1568,3136,2176,0]
private theorem zeros8384248 : ∀ r, ev g8384248 (single r) = false := by
  simp only [g8384248,formEval]
  decide +kernel
private theorem row8384248_0 : ∀ r : V, (0 : V) ≠ r → ev g8384248 (dyad 0 r) = (0 : Nat).testBit r.val := by
  simp only [g8384248,formEval]
  decide +kernel
private theorem row8384248_1 : ∀ r : V, (1 : V) ≠ r → ev g8384248 (dyad 1 r) = (0 : Nat).testBit r.val := by
  simp only [g8384248,formEval]
  decide +kernel
private theorem row8384248_2 : ∀ r : V, (2 : V) ≠ r → ev g8384248 (dyad 2 r) = (0 : Nat).testBit r.val := by
  simp only [g8384248,formEval]
  decide +kernel
private theorem row8384248_3 : ∀ r : V, (3 : V) ≠ r → ev g8384248 (dyad 3 r) = (286720 : Nat).testBit r.val := by
  simp only [g8384248,formEval]
  decide +kernel
private theorem row8384248_4 : ∀ r : V, (4 : V) ≠ r → ev g8384248 (dyad 4 r) = (573440 : Nat).testBit r.val := by
  simp only [g8384248,formEval]
  decide +kernel
private theorem row8384248_5 : ∀ r : V, (5 : V) ≠ r → ev g8384248 (dyad 5 r) = (1155072 : Nat).testBit r.val := by
  simp only [g8384248,formEval]
  decide +kernel
private theorem row8384248_6 : ∀ r : V, (6 : V) ≠ r → ev g8384248 (dyad 6 r) = (2310144 : Nat).testBit r.val := by
  simp only [g8384248,formEval]
  decide +kernel
private theorem row8384248_7 : ∀ r : V, (7 : V) ≠ r → ev g8384248 (dyad 7 r) = (4620288 : Nat).testBit r.val := by
  simp only [g8384248,formEval]
  decide +kernel
private theorem row8384248_8 : ∀ r : V, (8 : V) ≠ r → ev g8384248 (dyad 8 r) = (0 : Nat).testBit r.val := by
  simp only [g8384248,formEval]
  decide +kernel
private theorem row8384248_9 : ∀ r : V, (9 : V) ≠ r → ev g8384248 (dyad 9 r) = (1703936 : Nat).testBit r.val := by
  simp only [g8384248,formEval]
  decide +kernel
private theorem row8384248_10 : ∀ r : V, (10 : V) ≠ r → ev g8384248 (dyad 10 r) = (3407872 : Nat).testBit r.val := by
  simp only [g8384248,formEval]
  decide +kernel
private theorem row8384248_11 : ∀ r : V, (11 : V) ≠ r → ev g8384248 (dyad 11 r) = (6823936 : Nat).testBit r.val := by
  simp only [g8384248,formEval]
  decide +kernel
private theorem row8384248_12 : ∀ r : V, (12 : V) ≠ r → ev g8384248 (dyad 12 r) = (0 : Nat).testBit r.val := by
  simp only [g8384248,formEval]
  decide +kernel
private theorem row8384248_13 : ∀ r : V, (13 : V) ≠ r → ev g8384248 (dyad 13 r) = (2088 : Nat).testBit r.val := by
  simp only [g8384248,formEval]
  decide +kernel
private theorem row8384248_14 : ∀ r : V, (14 : V) ≠ r → ev g8384248 (dyad 14 r) = (88 : Nat).testBit r.val := by
  simp only [g8384248,formEval]
  decide +kernel
private theorem row8384248_15 : ∀ r : V, (15 : V) ≠ r → ev g8384248 (dyad 15 r) = (176 : Nat).testBit r.val := by
  simp only [g8384248,formEval]
  decide +kernel
private theorem row8384248_16 : ∀ r : V, (16 : V) ≠ r → ev g8384248 (dyad 16 r) = (96 : Nat).testBit r.val := by
  simp only [g8384248,formEval]
  decide +kernel
private theorem row8384248_17 : ∀ r : V, (17 : V) ≠ r → ev g8384248 (dyad 17 r) = (704 : Nat).testBit r.val := by
  simp only [g8384248,formEval]
  decide +kernel
private theorem row8384248_18 : ∀ r : V, (18 : V) ≠ r → ev g8384248 (dyad 18 r) = (1160 : Nat).testBit r.val := by
  simp only [g8384248,formEval]
  decide +kernel
private theorem row8384248_19 : ∀ r : V, (19 : V) ≠ r → ev g8384248 (dyad 19 r) = (2576 : Nat).testBit r.val := by
  simp only [g8384248,formEval]
  decide +kernel
private theorem row8384248_20 : ∀ r : V, (20 : V) ≠ r → ev g8384248 (dyad 20 r) = (1568 : Nat).testBit r.val := by
  simp only [g8384248,formEval]
  decide +kernel
private theorem row8384248_21 : ∀ r : V, (21 : V) ≠ r → ev g8384248 (dyad 21 r) = (3136 : Nat).testBit r.val := by
  simp only [g8384248,formEval]
  decide +kernel
private theorem row8384248_22 : ∀ r : V, (22 : V) ≠ r → ev g8384248 (dyad 22 r) = (2176 : Nat).testBit r.val := by
  simp only [g8384248,formEval]
  decide +kernel
private theorem row8384248_23 : ∀ r : V, (23 : V) ≠ r → ev g8384248 (dyad 23 r) = (0 : Nat).testBit r.val := by
  simp only [g8384248,formEval]
  decide +kernel
private theorem checked8384248 : NoFunnel (ev g8384248) := by
  apply noFunnelRows _ drow8384248
  · refine ⟨zeros8384248,?_⟩
    intro p
    fin_cases p
    · exact row8384248_0
    · exact row8384248_1
    · exact row8384248_2
    · exact row8384248_3
    · exact row8384248_4
    · exact row8384248_5
    · exact row8384248_6
    · exact row8384248_7
    · exact row8384248_8
    · exact row8384248_9
    · exact row8384248_10
    · exact row8384248_11
    · exact row8384248_12
    · exact row8384248_13
    · exact row8384248_14
    · exact row8384248_15
    · exact row8384248_16
    · exact row8384248_17
    · exact row8384248_18
    · exact row8384248_19
    · exact row8384248_20
    · exact row8384248_21
    · exact row8384248_22
    · exact row8384248_23
  · have elems : raw g8384248 = ({3,4,5,6,7,9,10,11,13,14,15,16,17,18,19,20,21,22} : Finset V) := by decide +kernel
    rw [elems]
    decide +kernel
def drow4124413 : V → Nat := ![2129920,0,139264,286720,573440,1089536,2244608,425984,0,1703936,3407872,2629632,0,2092,88,177,0,708,1160,2576,1568,3137,0,0]
private theorem zeros4124413 : ∀ r, ev g4124413 (single r) = false := by
  simp only [g4124413,formEval]
  decide +kernel
private theorem row4124413_0 : ∀ r : V, (0 : V) ≠ r → ev g4124413 (dyad 0 r) = (2129920 : Nat).testBit r.val := by
  simp only [g4124413,formEval]
  decide +kernel
private theorem row4124413_1 : ∀ r : V, (1 : V) ≠ r → ev g4124413 (dyad 1 r) = (0 : Nat).testBit r.val := by
  simp only [g4124413,formEval]
  decide +kernel
private theorem row4124413_2 : ∀ r : V, (2 : V) ≠ r → ev g4124413 (dyad 2 r) = (139264 : Nat).testBit r.val := by
  simp only [g4124413,formEval]
  decide +kernel
private theorem row4124413_3 : ∀ r : V, (3 : V) ≠ r → ev g4124413 (dyad 3 r) = (286720 : Nat).testBit r.val := by
  simp only [g4124413,formEval]
  decide +kernel
private theorem row4124413_4 : ∀ r : V, (4 : V) ≠ r → ev g4124413 (dyad 4 r) = (573440 : Nat).testBit r.val := by
  simp only [g4124413,formEval]
  decide +kernel
private theorem row4124413_5 : ∀ r : V, (5 : V) ≠ r → ev g4124413 (dyad 5 r) = (1089536 : Nat).testBit r.val := by
  simp only [g4124413,formEval]
  decide +kernel
private theorem row4124413_6 : ∀ r : V, (6 : V) ≠ r → ev g4124413 (dyad 6 r) = (2244608 : Nat).testBit r.val := by
  simp only [g4124413,formEval]
  decide +kernel
private theorem row4124413_7 : ∀ r : V, (7 : V) ≠ r → ev g4124413 (dyad 7 r) = (425984 : Nat).testBit r.val := by
  simp only [g4124413,formEval]
  decide +kernel
private theorem row4124413_8 : ∀ r : V, (8 : V) ≠ r → ev g4124413 (dyad 8 r) = (0 : Nat).testBit r.val := by
  simp only [g4124413,formEval]
  decide +kernel
private theorem row4124413_9 : ∀ r : V, (9 : V) ≠ r → ev g4124413 (dyad 9 r) = (1703936 : Nat).testBit r.val := by
  simp only [g4124413,formEval]
  decide +kernel
private theorem row4124413_10 : ∀ r : V, (10 : V) ≠ r → ev g4124413 (dyad 10 r) = (3407872 : Nat).testBit r.val := by
  simp only [g4124413,formEval]
  decide +kernel
private theorem row4124413_11 : ∀ r : V, (11 : V) ≠ r → ev g4124413 (dyad 11 r) = (2629632 : Nat).testBit r.val := by
  simp only [g4124413,formEval]
  decide +kernel
private theorem row4124413_12 : ∀ r : V, (12 : V) ≠ r → ev g4124413 (dyad 12 r) = (0 : Nat).testBit r.val := by
  simp only [g4124413,formEval]
  decide +kernel
private theorem row4124413_13 : ∀ r : V, (13 : V) ≠ r → ev g4124413 (dyad 13 r) = (2092 : Nat).testBit r.val := by
  simp only [g4124413,formEval]
  decide +kernel
private theorem row4124413_14 : ∀ r : V, (14 : V) ≠ r → ev g4124413 (dyad 14 r) = (88 : Nat).testBit r.val := by
  simp only [g4124413,formEval]
  decide +kernel
private theorem row4124413_15 : ∀ r : V, (15 : V) ≠ r → ev g4124413 (dyad 15 r) = (177 : Nat).testBit r.val := by
  simp only [g4124413,formEval]
  decide +kernel
private theorem row4124413_16 : ∀ r : V, (16 : V) ≠ r → ev g4124413 (dyad 16 r) = (0 : Nat).testBit r.val := by
  simp only [g4124413,formEval]
  decide +kernel
private theorem row4124413_17 : ∀ r : V, (17 : V) ≠ r → ev g4124413 (dyad 17 r) = (708 : Nat).testBit r.val := by
  simp only [g4124413,formEval]
  decide +kernel
private theorem row4124413_18 : ∀ r : V, (18 : V) ≠ r → ev g4124413 (dyad 18 r) = (1160 : Nat).testBit r.val := by
  simp only [g4124413,formEval]
  decide +kernel
private theorem row4124413_19 : ∀ r : V, (19 : V) ≠ r → ev g4124413 (dyad 19 r) = (2576 : Nat).testBit r.val := by
  simp only [g4124413,formEval]
  decide +kernel
private theorem row4124413_20 : ∀ r : V, (20 : V) ≠ r → ev g4124413 (dyad 20 r) = (1568 : Nat).testBit r.val := by
  simp only [g4124413,formEval]
  decide +kernel
private theorem row4124413_21 : ∀ r : V, (21 : V) ≠ r → ev g4124413 (dyad 21 r) = (3137 : Nat).testBit r.val := by
  simp only [g4124413,formEval]
  decide +kernel
private theorem row4124413_22 : ∀ r : V, (22 : V) ≠ r → ev g4124413 (dyad 22 r) = (0 : Nat).testBit r.val := by
  simp only [g4124413,formEval]
  decide +kernel
private theorem row4124413_23 : ∀ r : V, (23 : V) ≠ r → ev g4124413 (dyad 23 r) = (0 : Nat).testBit r.val := by
  simp only [g4124413,formEval]
  decide +kernel
private theorem checked4124413 : NoFunnel (ev g4124413) := by
  apply noFunnelRows _ drow4124413
  · refine ⟨zeros4124413,?_⟩
    intro p
    fin_cases p
    · exact row4124413_0
    · exact row4124413_1
    · exact row4124413_2
    · exact row4124413_3
    · exact row4124413_4
    · exact row4124413_5
    · exact row4124413_6
    · exact row4124413_7
    · exact row4124413_8
    · exact row4124413_9
    · exact row4124413_10
    · exact row4124413_11
    · exact row4124413_12
    · exact row4124413_13
    · exact row4124413_14
    · exact row4124413_15
    · exact row4124413_16
    · exact row4124413_17
    · exact row4124413_18
    · exact row4124413_19
    · exact row4124413_20
    · exact row4124413_21
    · exact row4124413_22
    · exact row4124413_23
  · have elems : raw g4124413 = ({0,2,3,4,5,6,7,9,10,11,13,14,15,17,18,19,20,21} : Finset V) := by decide +kernel
    rw [elems]
    decide +kernel
def drow4128760 : V → Nat := ![0,0,0,286720,573440,1089536,2244608,425984,786432,1703936,3407872,2629632,1064960,2088,4184,176,0,704,1416,2832,5664,3136,0,0]
private theorem zeros4128760 : ∀ r, ev g4128760 (single r) = false := by
  simp only [g4128760,formEval]
  decide +kernel
private theorem row4128760_0 : ∀ r : V, (0 : V) ≠ r → ev g4128760 (dyad 0 r) = (0 : Nat).testBit r.val := by
  simp only [g4128760,formEval]
  decide +kernel
private theorem row4128760_1 : ∀ r : V, (1 : V) ≠ r → ev g4128760 (dyad 1 r) = (0 : Nat).testBit r.val := by
  simp only [g4128760,formEval]
  decide +kernel
private theorem row4128760_2 : ∀ r : V, (2 : V) ≠ r → ev g4128760 (dyad 2 r) = (0 : Nat).testBit r.val := by
  simp only [g4128760,formEval]
  decide +kernel
private theorem row4128760_3 : ∀ r : V, (3 : V) ≠ r → ev g4128760 (dyad 3 r) = (286720 : Nat).testBit r.val := by
  simp only [g4128760,formEval]
  decide +kernel
private theorem row4128760_4 : ∀ r : V, (4 : V) ≠ r → ev g4128760 (dyad 4 r) = (573440 : Nat).testBit r.val := by
  simp only [g4128760,formEval]
  decide +kernel
private theorem row4128760_5 : ∀ r : V, (5 : V) ≠ r → ev g4128760 (dyad 5 r) = (1089536 : Nat).testBit r.val := by
  simp only [g4128760,formEval]
  decide +kernel
private theorem row4128760_6 : ∀ r : V, (6 : V) ≠ r → ev g4128760 (dyad 6 r) = (2244608 : Nat).testBit r.val := by
  simp only [g4128760,formEval]
  decide +kernel
private theorem row4128760_7 : ∀ r : V, (7 : V) ≠ r → ev g4128760 (dyad 7 r) = (425984 : Nat).testBit r.val := by
  simp only [g4128760,formEval]
  decide +kernel
private theorem row4128760_8 : ∀ r : V, (8 : V) ≠ r → ev g4128760 (dyad 8 r) = (786432 : Nat).testBit r.val := by
  simp only [g4128760,formEval]
  decide +kernel
private theorem row4128760_9 : ∀ r : V, (9 : V) ≠ r → ev g4128760 (dyad 9 r) = (1703936 : Nat).testBit r.val := by
  simp only [g4128760,formEval]
  decide +kernel
private theorem row4128760_10 : ∀ r : V, (10 : V) ≠ r → ev g4128760 (dyad 10 r) = (3407872 : Nat).testBit r.val := by
  simp only [g4128760,formEval]
  decide +kernel
private theorem row4128760_11 : ∀ r : V, (11 : V) ≠ r → ev g4128760 (dyad 11 r) = (2629632 : Nat).testBit r.val := by
  simp only [g4128760,formEval]
  decide +kernel
private theorem row4128760_12 : ∀ r : V, (12 : V) ≠ r → ev g4128760 (dyad 12 r) = (1064960 : Nat).testBit r.val := by
  simp only [g4128760,formEval]
  decide +kernel
private theorem row4128760_13 : ∀ r : V, (13 : V) ≠ r → ev g4128760 (dyad 13 r) = (2088 : Nat).testBit r.val := by
  simp only [g4128760,formEval]
  decide +kernel
private theorem row4128760_14 : ∀ r : V, (14 : V) ≠ r → ev g4128760 (dyad 14 r) = (4184 : Nat).testBit r.val := by
  simp only [g4128760,formEval]
  decide +kernel
private theorem row4128760_15 : ∀ r : V, (15 : V) ≠ r → ev g4128760 (dyad 15 r) = (176 : Nat).testBit r.val := by
  simp only [g4128760,formEval]
  decide +kernel
private theorem row4128760_16 : ∀ r : V, (16 : V) ≠ r → ev g4128760 (dyad 16 r) = (0 : Nat).testBit r.val := by
  simp only [g4128760,formEval]
  decide +kernel
private theorem row4128760_17 : ∀ r : V, (17 : V) ≠ r → ev g4128760 (dyad 17 r) = (704 : Nat).testBit r.val := by
  simp only [g4128760,formEval]
  decide +kernel
private theorem row4128760_18 : ∀ r : V, (18 : V) ≠ r → ev g4128760 (dyad 18 r) = (1416 : Nat).testBit r.val := by
  simp only [g4128760,formEval]
  decide +kernel
private theorem row4128760_19 : ∀ r : V, (19 : V) ≠ r → ev g4128760 (dyad 19 r) = (2832 : Nat).testBit r.val := by
  simp only [g4128760,formEval]
  decide +kernel
private theorem row4128760_20 : ∀ r : V, (20 : V) ≠ r → ev g4128760 (dyad 20 r) = (5664 : Nat).testBit r.val := by
  simp only [g4128760,formEval]
  decide +kernel
private theorem row4128760_21 : ∀ r : V, (21 : V) ≠ r → ev g4128760 (dyad 21 r) = (3136 : Nat).testBit r.val := by
  simp only [g4128760,formEval]
  decide +kernel
private theorem row4128760_22 : ∀ r : V, (22 : V) ≠ r → ev g4128760 (dyad 22 r) = (0 : Nat).testBit r.val := by
  simp only [g4128760,formEval]
  decide +kernel
private theorem row4128760_23 : ∀ r : V, (23 : V) ≠ r → ev g4128760 (dyad 23 r) = (0 : Nat).testBit r.val := by
  simp only [g4128760,formEval]
  decide +kernel
private theorem checked4128760 : NoFunnel (ev g4128760) := by
  apply noFunnelRows _ drow4128760
  · refine ⟨zeros4128760,?_⟩
    intro p
    fin_cases p
    · exact row4128760_0
    · exact row4128760_1
    · exact row4128760_2
    · exact row4128760_3
    · exact row4128760_4
    · exact row4128760_5
    · exact row4128760_6
    · exact row4128760_7
    · exact row4128760_8
    · exact row4128760_9
    · exact row4128760_10
    · exact row4128760_11
    · exact row4128760_12
    · exact row4128760_13
    · exact row4128760_14
    · exact row4128760_15
    · exact row4128760_16
    · exact row4128760_17
    · exact row4128760_18
    · exact row4128760_19
    · exact row4128760_20
    · exact row4128760_21
    · exact row4128760_22
    · exact row4128760_23
  · have elems : raw g4128760 = ({3,4,5,6,7,8,9,10,11,12,13,14,15,17,18,19,20,21} : Finset V) := by decide +kernel
    rw [elems]
    decide +kernel
def drow8388600 : V → Nat := ![0,0,0,286720,573440,1155072,2310144,4620288,851968,1703936,3407872,6823936,5259264,2088,4184,176,352,704,1416,2832,5664,3136,6272,0]
private theorem zeros8388600 : ∀ r, ev g8388600 (single r) = false := by
  simp only [g8388600,formEval]
  decide +kernel
private theorem row8388600_0 : ∀ r : V, (0 : V) ≠ r → ev g8388600 (dyad 0 r) = (0 : Nat).testBit r.val := by
  simp only [g8388600,formEval]
  decide +kernel
private theorem row8388600_1 : ∀ r : V, (1 : V) ≠ r → ev g8388600 (dyad 1 r) = (0 : Nat).testBit r.val := by
  simp only [g8388600,formEval]
  decide +kernel
private theorem row8388600_2 : ∀ r : V, (2 : V) ≠ r → ev g8388600 (dyad 2 r) = (0 : Nat).testBit r.val := by
  simp only [g8388600,formEval]
  decide +kernel
private theorem row8388600_3 : ∀ r : V, (3 : V) ≠ r → ev g8388600 (dyad 3 r) = (286720 : Nat).testBit r.val := by
  simp only [g8388600,formEval]
  decide +kernel
private theorem row8388600_4 : ∀ r : V, (4 : V) ≠ r → ev g8388600 (dyad 4 r) = (573440 : Nat).testBit r.val := by
  simp only [g8388600,formEval]
  decide +kernel
private theorem row8388600_5 : ∀ r : V, (5 : V) ≠ r → ev g8388600 (dyad 5 r) = (1155072 : Nat).testBit r.val := by
  simp only [g8388600,formEval]
  decide +kernel
private theorem row8388600_6 : ∀ r : V, (6 : V) ≠ r → ev g8388600 (dyad 6 r) = (2310144 : Nat).testBit r.val := by
  simp only [g8388600,formEval]
  decide +kernel
private theorem row8388600_7 : ∀ r : V, (7 : V) ≠ r → ev g8388600 (dyad 7 r) = (4620288 : Nat).testBit r.val := by
  simp only [g8388600,formEval]
  decide +kernel
private theorem row8388600_8 : ∀ r : V, (8 : V) ≠ r → ev g8388600 (dyad 8 r) = (851968 : Nat).testBit r.val := by
  simp only [g8388600,formEval]
  decide +kernel
private theorem row8388600_9 : ∀ r : V, (9 : V) ≠ r → ev g8388600 (dyad 9 r) = (1703936 : Nat).testBit r.val := by
  simp only [g8388600,formEval]
  decide +kernel
private theorem row8388600_10 : ∀ r : V, (10 : V) ≠ r → ev g8388600 (dyad 10 r) = (3407872 : Nat).testBit r.val := by
  simp only [g8388600,formEval]
  decide +kernel
private theorem row8388600_11 : ∀ r : V, (11 : V) ≠ r → ev g8388600 (dyad 11 r) = (6823936 : Nat).testBit r.val := by
  simp only [g8388600,formEval]
  decide +kernel
private theorem row8388600_12 : ∀ r : V, (12 : V) ≠ r → ev g8388600 (dyad 12 r) = (5259264 : Nat).testBit r.val := by
  simp only [g8388600,formEval]
  decide +kernel
private theorem row8388600_13 : ∀ r : V, (13 : V) ≠ r → ev g8388600 (dyad 13 r) = (2088 : Nat).testBit r.val := by
  simp only [g8388600,formEval]
  decide +kernel
private theorem row8388600_14 : ∀ r : V, (14 : V) ≠ r → ev g8388600 (dyad 14 r) = (4184 : Nat).testBit r.val := by
  simp only [g8388600,formEval]
  decide +kernel
private theorem row8388600_15 : ∀ r : V, (15 : V) ≠ r → ev g8388600 (dyad 15 r) = (176 : Nat).testBit r.val := by
  simp only [g8388600,formEval]
  decide +kernel
private theorem row8388600_16 : ∀ r : V, (16 : V) ≠ r → ev g8388600 (dyad 16 r) = (352 : Nat).testBit r.val := by
  simp only [g8388600,formEval]
  decide +kernel
private theorem row8388600_17 : ∀ r : V, (17 : V) ≠ r → ev g8388600 (dyad 17 r) = (704 : Nat).testBit r.val := by
  simp only [g8388600,formEval]
  decide +kernel
private theorem row8388600_18 : ∀ r : V, (18 : V) ≠ r → ev g8388600 (dyad 18 r) = (1416 : Nat).testBit r.val := by
  simp only [g8388600,formEval]
  decide +kernel
private theorem row8388600_19 : ∀ r : V, (19 : V) ≠ r → ev g8388600 (dyad 19 r) = (2832 : Nat).testBit r.val := by
  simp only [g8388600,formEval]
  decide +kernel
private theorem row8388600_20 : ∀ r : V, (20 : V) ≠ r → ev g8388600 (dyad 20 r) = (5664 : Nat).testBit r.val := by
  simp only [g8388600,formEval]
  decide +kernel
private theorem row8388600_21 : ∀ r : V, (21 : V) ≠ r → ev g8388600 (dyad 21 r) = (3136 : Nat).testBit r.val := by
  simp only [g8388600,formEval]
  decide +kernel
private theorem row8388600_22 : ∀ r : V, (22 : V) ≠ r → ev g8388600 (dyad 22 r) = (6272 : Nat).testBit r.val := by
  simp only [g8388600,formEval]
  decide +kernel
private theorem row8388600_23 : ∀ r : V, (23 : V) ≠ r → ev g8388600 (dyad 23 r) = (0 : Nat).testBit r.val := by
  simp only [g8388600,formEval]
  decide +kernel
private theorem checked8388600 : NoFunnel (ev g8388600) := by
  apply noFunnelRows _ drow8388600
  · refine ⟨zeros8388600,?_⟩
    intro p
    fin_cases p
    · exact row8388600_0
    · exact row8388600_1
    · exact row8388600_2
    · exact row8388600_3
    · exact row8388600_4
    · exact row8388600_5
    · exact row8388600_6
    · exact row8388600_7
    · exact row8388600_8
    · exact row8388600_9
    · exact row8388600_10
    · exact row8388600_11
    · exact row8388600_12
    · exact row8388600_13
    · exact row8388600_14
    · exact row8388600_15
    · exact row8388600_16
    · exact row8388600_17
    · exact row8388600_18
    · exact row8388600_19
    · exact row8388600_20
    · exact row8388600_21
    · exact row8388600_22
    · exact row8388600_23
  · have elems : raw g8388600 = ({3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22} : Finset V) := by decide +kernel
    rw [elems]
    decide +kernel
def drow12517373 : V → Nat := ![10518528,0,8527872,286720,573440,1089536,2244608,425984,9175040,1703936,3407872,2629632,9453568,2092,4184,177,0,708,1416,2832,5664,3137,0,4357]
private theorem zeros12517373 : ∀ r, ev g12517373 (single r) = false := by
  simp only [g12517373,formEval]
  decide +kernel
private theorem row12517373_0 : ∀ r : V, (0 : V) ≠ r → ev g12517373 (dyad 0 r) = (10518528 : Nat).testBit r.val := by
  simp only [g12517373,formEval]
  decide +kernel
private theorem row12517373_1 : ∀ r : V, (1 : V) ≠ r → ev g12517373 (dyad 1 r) = (0 : Nat).testBit r.val := by
  simp only [g12517373,formEval]
  decide +kernel
private theorem row12517373_2 : ∀ r : V, (2 : V) ≠ r → ev g12517373 (dyad 2 r) = (8527872 : Nat).testBit r.val := by
  simp only [g12517373,formEval]
  decide +kernel
private theorem row12517373_3 : ∀ r : V, (3 : V) ≠ r → ev g12517373 (dyad 3 r) = (286720 : Nat).testBit r.val := by
  simp only [g12517373,formEval]
  decide +kernel
private theorem row12517373_4 : ∀ r : V, (4 : V) ≠ r → ev g12517373 (dyad 4 r) = (573440 : Nat).testBit r.val := by
  simp only [g12517373,formEval]
  decide +kernel
private theorem row12517373_5 : ∀ r : V, (5 : V) ≠ r → ev g12517373 (dyad 5 r) = (1089536 : Nat).testBit r.val := by
  simp only [g12517373,formEval]
  decide +kernel
private theorem row12517373_6 : ∀ r : V, (6 : V) ≠ r → ev g12517373 (dyad 6 r) = (2244608 : Nat).testBit r.val := by
  simp only [g12517373,formEval]
  decide +kernel
private theorem row12517373_7 : ∀ r : V, (7 : V) ≠ r → ev g12517373 (dyad 7 r) = (425984 : Nat).testBit r.val := by
  simp only [g12517373,formEval]
  decide +kernel
private theorem row12517373_8 : ∀ r : V, (8 : V) ≠ r → ev g12517373 (dyad 8 r) = (9175040 : Nat).testBit r.val := by
  simp only [g12517373,formEval]
  decide +kernel
private theorem row12517373_9 : ∀ r : V, (9 : V) ≠ r → ev g12517373 (dyad 9 r) = (1703936 : Nat).testBit r.val := by
  simp only [g12517373,formEval]
  decide +kernel
private theorem row12517373_10 : ∀ r : V, (10 : V) ≠ r → ev g12517373 (dyad 10 r) = (3407872 : Nat).testBit r.val := by
  simp only [g12517373,formEval]
  decide +kernel
private theorem row12517373_11 : ∀ r : V, (11 : V) ≠ r → ev g12517373 (dyad 11 r) = (2629632 : Nat).testBit r.val := by
  simp only [g12517373,formEval]
  decide +kernel
private theorem row12517373_12 : ∀ r : V, (12 : V) ≠ r → ev g12517373 (dyad 12 r) = (9453568 : Nat).testBit r.val := by
  simp only [g12517373,formEval]
  decide +kernel
private theorem row12517373_13 : ∀ r : V, (13 : V) ≠ r → ev g12517373 (dyad 13 r) = (2092 : Nat).testBit r.val := by
  simp only [g12517373,formEval]
  decide +kernel
private theorem row12517373_14 : ∀ r : V, (14 : V) ≠ r → ev g12517373 (dyad 14 r) = (4184 : Nat).testBit r.val := by
  simp only [g12517373,formEval]
  decide +kernel
private theorem row12517373_15 : ∀ r : V, (15 : V) ≠ r → ev g12517373 (dyad 15 r) = (177 : Nat).testBit r.val := by
  simp only [g12517373,formEval]
  decide +kernel
private theorem row12517373_16 : ∀ r : V, (16 : V) ≠ r → ev g12517373 (dyad 16 r) = (0 : Nat).testBit r.val := by
  simp only [g12517373,formEval]
  decide +kernel
private theorem row12517373_17 : ∀ r : V, (17 : V) ≠ r → ev g12517373 (dyad 17 r) = (708 : Nat).testBit r.val := by
  simp only [g12517373,formEval]
  decide +kernel
private theorem row12517373_18 : ∀ r : V, (18 : V) ≠ r → ev g12517373 (dyad 18 r) = (1416 : Nat).testBit r.val := by
  simp only [g12517373,formEval]
  decide +kernel
private theorem row12517373_19 : ∀ r : V, (19 : V) ≠ r → ev g12517373 (dyad 19 r) = (2832 : Nat).testBit r.val := by
  simp only [g12517373,formEval]
  decide +kernel
private theorem row12517373_20 : ∀ r : V, (20 : V) ≠ r → ev g12517373 (dyad 20 r) = (5664 : Nat).testBit r.val := by
  simp only [g12517373,formEval]
  decide +kernel
private theorem row12517373_21 : ∀ r : V, (21 : V) ≠ r → ev g12517373 (dyad 21 r) = (3137 : Nat).testBit r.val := by
  simp only [g12517373,formEval]
  decide +kernel
private theorem row12517373_22 : ∀ r : V, (22 : V) ≠ r → ev g12517373 (dyad 22 r) = (0 : Nat).testBit r.val := by
  simp only [g12517373,formEval]
  decide +kernel
private theorem row12517373_23 : ∀ r : V, (23 : V) ≠ r → ev g12517373 (dyad 23 r) = (4357 : Nat).testBit r.val := by
  simp only [g12517373,formEval]
  decide +kernel
private theorem checked12517373 : NoFunnel (ev g12517373) := by
  apply noFunnelRows _ drow12517373
  · refine ⟨zeros12517373,?_⟩
    intro p
    fin_cases p
    · exact row12517373_0
    · exact row12517373_1
    · exact row12517373_2
    · exact row12517373_3
    · exact row12517373_4
    · exact row12517373_5
    · exact row12517373_6
    · exact row12517373_7
    · exact row12517373_8
    · exact row12517373_9
    · exact row12517373_10
    · exact row12517373_11
    · exact row12517373_12
    · exact row12517373_13
    · exact row12517373_14
    · exact row12517373_15
    · exact row12517373_16
    · exact row12517373_17
    · exact row12517373_18
    · exact row12517373_19
    · exact row12517373_20
    · exact row12517373_21
    · exact row12517373_22
    · exact row12517373_23
  · have elems : raw g12517373 = ({0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,18,19,20,21,23} : Finset V) := by decide +kernel
    rw [elems]
    decide +kernel
def drow12582909 : V → Nat := ![10518528,0,8527872,286720,573440,1155072,2310144,425984,9240576,1703936,3407872,2629632,9453568,2092,4184,177,352,708,1416,2832,5664,3137,0,4357]
private theorem zeros12582909 : ∀ r, ev g12582909 (single r) = false := by
  simp only [g12582909,formEval]
  decide +kernel
private theorem row12582909_0 : ∀ r : V, (0 : V) ≠ r → ev g12582909 (dyad 0 r) = (10518528 : Nat).testBit r.val := by
  simp only [g12582909,formEval]
  decide +kernel
private theorem row12582909_1 : ∀ r : V, (1 : V) ≠ r → ev g12582909 (dyad 1 r) = (0 : Nat).testBit r.val := by
  simp only [g12582909,formEval]
  decide +kernel
private theorem row12582909_2 : ∀ r : V, (2 : V) ≠ r → ev g12582909 (dyad 2 r) = (8527872 : Nat).testBit r.val := by
  simp only [g12582909,formEval]
  decide +kernel
private theorem row12582909_3 : ∀ r : V, (3 : V) ≠ r → ev g12582909 (dyad 3 r) = (286720 : Nat).testBit r.val := by
  simp only [g12582909,formEval]
  decide +kernel
private theorem row12582909_4 : ∀ r : V, (4 : V) ≠ r → ev g12582909 (dyad 4 r) = (573440 : Nat).testBit r.val := by
  simp only [g12582909,formEval]
  decide +kernel
private theorem row12582909_5 : ∀ r : V, (5 : V) ≠ r → ev g12582909 (dyad 5 r) = (1155072 : Nat).testBit r.val := by
  simp only [g12582909,formEval]
  decide +kernel
private theorem row12582909_6 : ∀ r : V, (6 : V) ≠ r → ev g12582909 (dyad 6 r) = (2310144 : Nat).testBit r.val := by
  simp only [g12582909,formEval]
  decide +kernel
private theorem row12582909_7 : ∀ r : V, (7 : V) ≠ r → ev g12582909 (dyad 7 r) = (425984 : Nat).testBit r.val := by
  simp only [g12582909,formEval]
  decide +kernel
private theorem row12582909_8 : ∀ r : V, (8 : V) ≠ r → ev g12582909 (dyad 8 r) = (9240576 : Nat).testBit r.val := by
  simp only [g12582909,formEval]
  decide +kernel
private theorem row12582909_9 : ∀ r : V, (9 : V) ≠ r → ev g12582909 (dyad 9 r) = (1703936 : Nat).testBit r.val := by
  simp only [g12582909,formEval]
  decide +kernel
private theorem row12582909_10 : ∀ r : V, (10 : V) ≠ r → ev g12582909 (dyad 10 r) = (3407872 : Nat).testBit r.val := by
  simp only [g12582909,formEval]
  decide +kernel
private theorem row12582909_11 : ∀ r : V, (11 : V) ≠ r → ev g12582909 (dyad 11 r) = (2629632 : Nat).testBit r.val := by
  simp only [g12582909,formEval]
  decide +kernel
private theorem row12582909_12 : ∀ r : V, (12 : V) ≠ r → ev g12582909 (dyad 12 r) = (9453568 : Nat).testBit r.val := by
  simp only [g12582909,formEval]
  decide +kernel
private theorem row12582909_13 : ∀ r : V, (13 : V) ≠ r → ev g12582909 (dyad 13 r) = (2092 : Nat).testBit r.val := by
  simp only [g12582909,formEval]
  decide +kernel
private theorem row12582909_14 : ∀ r : V, (14 : V) ≠ r → ev g12582909 (dyad 14 r) = (4184 : Nat).testBit r.val := by
  simp only [g12582909,formEval]
  decide +kernel
private theorem row12582909_15 : ∀ r : V, (15 : V) ≠ r → ev g12582909 (dyad 15 r) = (177 : Nat).testBit r.val := by
  simp only [g12582909,formEval]
  decide +kernel
private theorem row12582909_16 : ∀ r : V, (16 : V) ≠ r → ev g12582909 (dyad 16 r) = (352 : Nat).testBit r.val := by
  simp only [g12582909,formEval]
  decide +kernel
private theorem row12582909_17 : ∀ r : V, (17 : V) ≠ r → ev g12582909 (dyad 17 r) = (708 : Nat).testBit r.val := by
  simp only [g12582909,formEval]
  decide +kernel
private theorem row12582909_18 : ∀ r : V, (18 : V) ≠ r → ev g12582909 (dyad 18 r) = (1416 : Nat).testBit r.val := by
  simp only [g12582909,formEval]
  decide +kernel
private theorem row12582909_19 : ∀ r : V, (19 : V) ≠ r → ev g12582909 (dyad 19 r) = (2832 : Nat).testBit r.val := by
  simp only [g12582909,formEval]
  decide +kernel
private theorem row12582909_20 : ∀ r : V, (20 : V) ≠ r → ev g12582909 (dyad 20 r) = (5664 : Nat).testBit r.val := by
  simp only [g12582909,formEval]
  decide +kernel
private theorem row12582909_21 : ∀ r : V, (21 : V) ≠ r → ev g12582909 (dyad 21 r) = (3137 : Nat).testBit r.val := by
  simp only [g12582909,formEval]
  decide +kernel
private theorem row12582909_22 : ∀ r : V, (22 : V) ≠ r → ev g12582909 (dyad 22 r) = (0 : Nat).testBit r.val := by
  simp only [g12582909,formEval]
  decide +kernel
private theorem row12582909_23 : ∀ r : V, (23 : V) ≠ r → ev g12582909 (dyad 23 r) = (4357 : Nat).testBit r.val := by
  simp only [g12582909,formEval]
  decide +kernel
private theorem checked12582909 : NoFunnel (ev g12582909) := by
  apply noFunnelRows _ drow12582909
  · refine ⟨zeros12582909,?_⟩
    intro p
    fin_cases p
    · exact row12582909_0
    · exact row12582909_1
    · exact row12582909_2
    · exact row12582909_3
    · exact row12582909_4
    · exact row12582909_5
    · exact row12582909_6
    · exact row12582909_7
    · exact row12582909_8
    · exact row12582909_9
    · exact row12582909_10
    · exact row12582909_11
    · exact row12582909_12
    · exact row12582909_13
    · exact row12582909_14
    · exact row12582909_15
    · exact row12582909_16
    · exact row12582909_17
    · exact row12582909_18
    · exact row12582909_19
    · exact row12582909_20
    · exact row12582909_21
    · exact row12582909_22
    · exact row12582909_23
  · have elems : raw g12582909 = ({0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,23} : Finset V) := by decide +kernel
    rw [elems]
    decide +kernel
def drow16773119 : V → Nat := ![10518528,4259840,8527872,286720,573440,1155072,2310144,4620288,9240576,1703936,3407872,6823936,0,2092,88,177,354,708,1416,2832,1568,3137,2178,261]
private theorem zeros16773119 : ∀ r, ev g16773119 (single r) = false := by
  simp only [g16773119,formEval]
  decide +kernel
private theorem row16773119_0 : ∀ r : V, (0 : V) ≠ r → ev g16773119 (dyad 0 r) = (10518528 : Nat).testBit r.val := by
  simp only [g16773119,formEval]
  decide +kernel
private theorem row16773119_1 : ∀ r : V, (1 : V) ≠ r → ev g16773119 (dyad 1 r) = (4259840 : Nat).testBit r.val := by
  simp only [g16773119,formEval]
  decide +kernel
private theorem row16773119_2 : ∀ r : V, (2 : V) ≠ r → ev g16773119 (dyad 2 r) = (8527872 : Nat).testBit r.val := by
  simp only [g16773119,formEval]
  decide +kernel
private theorem row16773119_3 : ∀ r : V, (3 : V) ≠ r → ev g16773119 (dyad 3 r) = (286720 : Nat).testBit r.val := by
  simp only [g16773119,formEval]
  decide +kernel
private theorem row16773119_4 : ∀ r : V, (4 : V) ≠ r → ev g16773119 (dyad 4 r) = (573440 : Nat).testBit r.val := by
  simp only [g16773119,formEval]
  decide +kernel
private theorem row16773119_5 : ∀ r : V, (5 : V) ≠ r → ev g16773119 (dyad 5 r) = (1155072 : Nat).testBit r.val := by
  simp only [g16773119,formEval]
  decide +kernel
private theorem row16773119_6 : ∀ r : V, (6 : V) ≠ r → ev g16773119 (dyad 6 r) = (2310144 : Nat).testBit r.val := by
  simp only [g16773119,formEval]
  decide +kernel
private theorem row16773119_7 : ∀ r : V, (7 : V) ≠ r → ev g16773119 (dyad 7 r) = (4620288 : Nat).testBit r.val := by
  simp only [g16773119,formEval]
  decide +kernel
private theorem row16773119_8 : ∀ r : V, (8 : V) ≠ r → ev g16773119 (dyad 8 r) = (9240576 : Nat).testBit r.val := by
  simp only [g16773119,formEval]
  decide +kernel
private theorem row16773119_9 : ∀ r : V, (9 : V) ≠ r → ev g16773119 (dyad 9 r) = (1703936 : Nat).testBit r.val := by
  simp only [g16773119,formEval]
  decide +kernel
private theorem row16773119_10 : ∀ r : V, (10 : V) ≠ r → ev g16773119 (dyad 10 r) = (3407872 : Nat).testBit r.val := by
  simp only [g16773119,formEval]
  decide +kernel
private theorem row16773119_11 : ∀ r : V, (11 : V) ≠ r → ev g16773119 (dyad 11 r) = (6823936 : Nat).testBit r.val := by
  simp only [g16773119,formEval]
  decide +kernel
private theorem row16773119_12 : ∀ r : V, (12 : V) ≠ r → ev g16773119 (dyad 12 r) = (0 : Nat).testBit r.val := by
  simp only [g16773119,formEval]
  decide +kernel
private theorem row16773119_13 : ∀ r : V, (13 : V) ≠ r → ev g16773119 (dyad 13 r) = (2092 : Nat).testBit r.val := by
  simp only [g16773119,formEval]
  decide +kernel
private theorem row16773119_14 : ∀ r : V, (14 : V) ≠ r → ev g16773119 (dyad 14 r) = (88 : Nat).testBit r.val := by
  simp only [g16773119,formEval]
  decide +kernel
private theorem row16773119_15 : ∀ r : V, (15 : V) ≠ r → ev g16773119 (dyad 15 r) = (177 : Nat).testBit r.val := by
  simp only [g16773119,formEval]
  decide +kernel
private theorem row16773119_16 : ∀ r : V, (16 : V) ≠ r → ev g16773119 (dyad 16 r) = (354 : Nat).testBit r.val := by
  simp only [g16773119,formEval]
  decide +kernel
private theorem row16773119_17 : ∀ r : V, (17 : V) ≠ r → ev g16773119 (dyad 17 r) = (708 : Nat).testBit r.val := by
  simp only [g16773119,formEval]
  decide +kernel
private theorem row16773119_18 : ∀ r : V, (18 : V) ≠ r → ev g16773119 (dyad 18 r) = (1416 : Nat).testBit r.val := by
  simp only [g16773119,formEval]
  decide +kernel
private theorem row16773119_19 : ∀ r : V, (19 : V) ≠ r → ev g16773119 (dyad 19 r) = (2832 : Nat).testBit r.val := by
  simp only [g16773119,formEval]
  decide +kernel
private theorem row16773119_20 : ∀ r : V, (20 : V) ≠ r → ev g16773119 (dyad 20 r) = (1568 : Nat).testBit r.val := by
  simp only [g16773119,formEval]
  decide +kernel
private theorem row16773119_21 : ∀ r : V, (21 : V) ≠ r → ev g16773119 (dyad 21 r) = (3137 : Nat).testBit r.val := by
  simp only [g16773119,formEval]
  decide +kernel
private theorem row16773119_22 : ∀ r : V, (22 : V) ≠ r → ev g16773119 (dyad 22 r) = (2178 : Nat).testBit r.val := by
  simp only [g16773119,formEval]
  decide +kernel
private theorem row16773119_23 : ∀ r : V, (23 : V) ≠ r → ev g16773119 (dyad 23 r) = (261 : Nat).testBit r.val := by
  simp only [g16773119,formEval]
  decide +kernel
private theorem checked16773119 : NoFunnel (ev g16773119) := by
  apply noFunnelRows _ drow16773119
  · refine ⟨zeros16773119,?_⟩
    intro p
    fin_cases p
    · exact row16773119_0
    · exact row16773119_1
    · exact row16773119_2
    · exact row16773119_3
    · exact row16773119_4
    · exact row16773119_5
    · exact row16773119_6
    · exact row16773119_7
    · exact row16773119_8
    · exact row16773119_9
    · exact row16773119_10
    · exact row16773119_11
    · exact row16773119_12
    · exact row16773119_13
    · exact row16773119_14
    · exact row16773119_15
    · exact row16773119_16
    · exact row16773119_17
    · exact row16773119_18
    · exact row16773119_19
    · exact row16773119_20
    · exact row16773119_21
    · exact row16773119_22
    · exact row16773119_23
  · have elems : raw g16773119 = ({0,1,2,3,4,5,6,7,8,9,10,11,13,14,15,16,17,18,19,20,21,22,23} : Finset V) := by decide +kernel
    rw [elems]
    decide +kernel
def drow16777215 : V → Nat := ![10518528,4259840,8527872,286720,573440,1155072,2310144,4620288,9240576,1703936,3407872,6823936,13647872,2092,4184,177,354,708,1416,2832,5664,3137,6274,4357]
private theorem zeros16777215 : ∀ r, ev g16777215 (single r) = false := by
  simp only [g16777215,formEval]
  decide +kernel
private theorem row16777215_0 : ∀ r : V, (0 : V) ≠ r → ev g16777215 (dyad 0 r) = (10518528 : Nat).testBit r.val := by
  simp only [g16777215,formEval]
  decide +kernel
private theorem row16777215_1 : ∀ r : V, (1 : V) ≠ r → ev g16777215 (dyad 1 r) = (4259840 : Nat).testBit r.val := by
  simp only [g16777215,formEval]
  decide +kernel
private theorem row16777215_2 : ∀ r : V, (2 : V) ≠ r → ev g16777215 (dyad 2 r) = (8527872 : Nat).testBit r.val := by
  simp only [g16777215,formEval]
  decide +kernel
private theorem row16777215_3 : ∀ r : V, (3 : V) ≠ r → ev g16777215 (dyad 3 r) = (286720 : Nat).testBit r.val := by
  simp only [g16777215,formEval]
  decide +kernel
private theorem row16777215_4 : ∀ r : V, (4 : V) ≠ r → ev g16777215 (dyad 4 r) = (573440 : Nat).testBit r.val := by
  simp only [g16777215,formEval]
  decide +kernel
private theorem row16777215_5 : ∀ r : V, (5 : V) ≠ r → ev g16777215 (dyad 5 r) = (1155072 : Nat).testBit r.val := by
  simp only [g16777215,formEval]
  decide +kernel
private theorem row16777215_6 : ∀ r : V, (6 : V) ≠ r → ev g16777215 (dyad 6 r) = (2310144 : Nat).testBit r.val := by
  simp only [g16777215,formEval]
  decide +kernel
private theorem row16777215_7 : ∀ r : V, (7 : V) ≠ r → ev g16777215 (dyad 7 r) = (4620288 : Nat).testBit r.val := by
  simp only [g16777215,formEval]
  decide +kernel
private theorem row16777215_8 : ∀ r : V, (8 : V) ≠ r → ev g16777215 (dyad 8 r) = (9240576 : Nat).testBit r.val := by
  simp only [g16777215,formEval]
  decide +kernel
private theorem row16777215_9 : ∀ r : V, (9 : V) ≠ r → ev g16777215 (dyad 9 r) = (1703936 : Nat).testBit r.val := by
  simp only [g16777215,formEval]
  decide +kernel
private theorem row16777215_10 : ∀ r : V, (10 : V) ≠ r → ev g16777215 (dyad 10 r) = (3407872 : Nat).testBit r.val := by
  simp only [g16777215,formEval]
  decide +kernel
private theorem row16777215_11 : ∀ r : V, (11 : V) ≠ r → ev g16777215 (dyad 11 r) = (6823936 : Nat).testBit r.val := by
  simp only [g16777215,formEval]
  decide +kernel
private theorem row16777215_12 : ∀ r : V, (12 : V) ≠ r → ev g16777215 (dyad 12 r) = (13647872 : Nat).testBit r.val := by
  simp only [g16777215,formEval]
  decide +kernel
private theorem row16777215_13 : ∀ r : V, (13 : V) ≠ r → ev g16777215 (dyad 13 r) = (2092 : Nat).testBit r.val := by
  simp only [g16777215,formEval]
  decide +kernel
private theorem row16777215_14 : ∀ r : V, (14 : V) ≠ r → ev g16777215 (dyad 14 r) = (4184 : Nat).testBit r.val := by
  simp only [g16777215,formEval]
  decide +kernel
private theorem row16777215_15 : ∀ r : V, (15 : V) ≠ r → ev g16777215 (dyad 15 r) = (177 : Nat).testBit r.val := by
  simp only [g16777215,formEval]
  decide +kernel
private theorem row16777215_16 : ∀ r : V, (16 : V) ≠ r → ev g16777215 (dyad 16 r) = (354 : Nat).testBit r.val := by
  simp only [g16777215,formEval]
  decide +kernel
private theorem row16777215_17 : ∀ r : V, (17 : V) ≠ r → ev g16777215 (dyad 17 r) = (708 : Nat).testBit r.val := by
  simp only [g16777215,formEval]
  decide +kernel
private theorem row16777215_18 : ∀ r : V, (18 : V) ≠ r → ev g16777215 (dyad 18 r) = (1416 : Nat).testBit r.val := by
  simp only [g16777215,formEval]
  decide +kernel
private theorem row16777215_19 : ∀ r : V, (19 : V) ≠ r → ev g16777215 (dyad 19 r) = (2832 : Nat).testBit r.val := by
  simp only [g16777215,formEval]
  decide +kernel
private theorem row16777215_20 : ∀ r : V, (20 : V) ≠ r → ev g16777215 (dyad 20 r) = (5664 : Nat).testBit r.val := by
  simp only [g16777215,formEval]
  decide +kernel
private theorem row16777215_21 : ∀ r : V, (21 : V) ≠ r → ev g16777215 (dyad 21 r) = (3137 : Nat).testBit r.val := by
  simp only [g16777215,formEval]
  decide +kernel
private theorem row16777215_22 : ∀ r : V, (22 : V) ≠ r → ev g16777215 (dyad 22 r) = (6274 : Nat).testBit r.val := by
  simp only [g16777215,formEval]
  decide +kernel
private theorem row16777215_23 : ∀ r : V, (23 : V) ≠ r → ev g16777215 (dyad 23 r) = (4357 : Nat).testBit r.val := by
  simp only [g16777215,formEval]
  decide +kernel
private theorem checked16777215 : NoFunnel (ev g16777215) := by
  apply noFunnelRows _ drow16777215
  · refine ⟨zeros16777215,?_⟩
    intro p
    fin_cases p
    · exact row16777215_0
    · exact row16777215_1
    · exact row16777215_2
    · exact row16777215_3
    · exact row16777215_4
    · exact row16777215_5
    · exact row16777215_6
    · exact row16777215_7
    · exact row16777215_8
    · exact row16777215_9
    · exact row16777215_10
    · exact row16777215_11
    · exact row16777215_12
    · exact row16777215_13
    · exact row16777215_14
    · exact row16777215_15
    · exact row16777215_16
    · exact row16777215_17
    · exact row16777215_18
    · exact row16777215_19
    · exact row16777215_20
    · exact row16777215_21
    · exact row16777215_22
    · exact row16777215_23
  · have elems : raw g16777215 = ({0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23} : Finset V) := by decide +kernel
    rw [elems]
    decide +kernel
structure NFacts : Prop where
  n8384248 : NoFunnel (ev g8384248)
  n4124413 : NoFunnel (ev g4124413)
  n4128760 : NoFunnel (ev g4128760)
  n8388600 : NoFunnel (ev g8388600)
  n12517373 : NoFunnel (ev g12517373)
  n12582909 : NoFunnel (ev g12582909)
  n16773119 : NoFunnel (ev g16773119)
  n16777215 : NoFunnel (ev g16777215)
section
variable (K : NFacts)
include K
private theorem v5236920_20 : Bound g5236920 20 := by
  have lo : Bound (pin g5236920 17 false) 19 := (rel (pin g5236920 17 false) g5104056 p18 19 (by decide +kernel) v5104056_19)
  exact one g5236920 17 false 18 128 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v1026552_20 : Bound g1026552 20 := by
  have lo : Bound (pin g1026552 17 false) 19 := (rel (pin g1026552 17 false) g895480 p0 19 (by decide +kernel) v895480_19)
  exact one g1026552 17 false 18 64 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v4581880_20 : Bound g4581880 20 := by
  have lo : Bound (pin g4581880 22 false) 19 := (rel (pin g4581880 22 false) g387576 p0 19 (by decide +kernel) v387576_19)
  exact one g4581880 22 false 18 128 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v5234936_20 : Bound g5234936 20 := by
  have lo : Bound (pin g5234936 22 false) 19 := (rel (pin g5234936 22 false) g1040632 p0 19 (by decide +kernel) v1040632_19)
  exact one g5234936 22 false 18 128 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v2089208_20 : Bound g2089208 20 := by
  have lo : Bound (pin g2089208 20 false) 19 := (rel (pin g2089208 20 false) g1040632 p0 19 (by decide +kernel) v1040632_19)
  exact one g2089208 20 false 18 32 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v2089336_20 : Bound g2089336 20 := by
  have lo : Bound (pin g2089336 20 false) 19 := (rel (pin g2089336 20 false) g1040760 p0 19 (by decide +kernel) v1040760_19)
  exact one g2089336 20 false 18 32 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v2089400_20 : Bound g2089400 20 := by
  have lo : Bound (pin g2089400 20 false) 19 := (rel (pin g2089400 20 false) g1040824 p0 19 (by decide +kernel) v1040824_19)
  exact one g2089400 20 false 18 32 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v981432_20 : Bound g981432 20 := by
  have lo : Bound (pin g981432 17 false) 19 := (rel (pin g981432 17 false) g846328 p18 19 (by decide +kernel) v846328_19)
  exact one g981432 17 false 18 128 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v4579836_20 : Bound g4579836 20 := by
  have lo : Bound (pin g4579836 22 false) 19 := (rel (pin g4579836 22 false) g385532 p0 19 (by decide +kernel) v385532_19)
  exact one g4579836 22 false 18 128 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v1026490_20 : Bound g1026490 20 := by
  have lo : Bound (pin g1026490 17 false) 19 := (rel (pin g1026490 17 false) g895418 p0 19 (by decide +kernel) v895418_19)
  exact one g1026490 17 false 18 128 65538 (by decide +kernel) (by decide +kernel) lo
private theorem v3137784_20 : Bound g3137784 20 := by
  have lo : Bound (pin g3137784 21 false) 19 := (rel (pin g3137784 21 false) g1040632 p0 19 (by decide +kernel) v1040632_19)
  exact one g3137784 21 false 18 64 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v1024508_20 : Bound g1024508 20 := by
  have lo : Bound (pin g1024508 19 false) 19 := (rel (pin g1024508 19 false) g500205 p41 19 (by decide +kernel) v500205_19)
  exact one g1024508 19 false 18 16 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v1044728_20 : Bound g1044728 20 := by
  have lo : Bound (pin g1044728 12 false) 19 := (rel (pin g1044728 12 false) g1040632 p0 19 (by decide +kernel) v1040632_19)
  exact one g1044728 12 false 18 16384 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v1500412_20 : Bound g1500412 20 := by
  have lo : Bound (pin g1500412 20 false) 19 := (rel (pin g1500412 20 false) g451836 p0 19 (by decide +kernel) v451836_19)
  exact one g1500412 20 false 18 32 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v4977648_21 : Bound g4977648 21 := by
  have lo : Bound (pin g4977648 13 false) 20 := (rel (pin g4977648 13 false) g4581880 p21 20 (by decide +kernel) (v4581880_20 K))
  exact one g4977648 13 false 19 32 16400 (by decide +kernel) (by decide +kernel) lo
private theorem v1026556_21 : Bound g1026556 21 := by
  have lo : Bound (pin g1026556 2 false) 20 := (rel (pin g1026556 2 false) g1026552 p0 20 (by decide +kernel) (v1026552_20 K))
  exact one g1026556 2 false 19 8192 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v3123685_21 : Bound g3123685 21 := by
  have lo : Bound (pin g3123685 18 false) 20 := (rel (pin g3123685 18 false) g1026552 p40 20 (by decide +kernel) (v1026552_20 K))
  exact one g3123685 18 false 19 128 32769 (by decide +kernel) (by decide +kernel) lo
private theorem v6283704_21 : Bound g6283704 21 := by
  have lo : Bound (pin g6283704 17 false) 20 := (rel (pin g6283704 17 false) g5236920 p18 20 (by decide +kernel) (v5236920_20 K))
  exact one g6283704 17 false 19 128 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v5237176_21 : Bound g5237176 21 := by
  let f_0 := pin (pin g5237176 17 true) 7 false
  have z : Bound f_0 19 := (rel f_0 g5104056 p1 19 (by decide +kernel) v5104056_19)
  have h_0 : Bound (pin g5237176 17 true) 20 := one (pin g5237176 17 true) 7 false 18 0 8200 (by decide +kernel) (by decide +kernel) z
  exact one g5237176 17 true 19 128 8200 (by decide +kernel) (by decide +kernel) h_0
private theorem v7334072_21 : Bound g7334072 21 := by
  have lo : Bound (pin g7334072 17 false) 20 := (rel (pin g7334072 17 false) g5236920 p1 20 (by decide +kernel) (v5236920_20 K))
  exact one g7334072 17 false 19 128 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v4186992_21 : Bound g4186992 21 := by
  have lo : Bound (pin g4186992 13 false) 20 := (rel (pin g4186992 13 false) g2089336 p21 20 (by decide +kernel) (v2089336_20 K))
  exact one g4186992 13 false 19 32 16400 (by decide +kernel) (by decide +kernel) lo
private theorem v4186864_21 : Bound g4186864 21 := by
  have lo : Bound (pin g4186864 13 false) 20 := (rel (pin g4186864 13 false) g2089400 p21 20 (by decide +kernel) (v2089400_20 K))
  exact one g4186864 13 false 19 32 16400 (by decide +kernel) (by decide +kernel) lo
private theorem v2025976_21 : Bound g2025976 21 := by
  have lo : Bound (pin g2025976 17 false) 20 := (rel (pin g2025976 17 false) g981432 p18 20 (by decide +kernel) (v981432_20 K))
  exact one g2025976 17 false 19 64 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v4974969_21 : Bound g4974969 21 := by
  have lo : Bound (pin g4974969 17 false) 20 := (rel (pin g4974969 17 false) g4579836 p1 20 (by decide +kernel) (v4579836_20 K))
  exact one g4974969 17 false 19 64 32769 (by decide +kernel) (by decide +kernel) lo
private theorem v3123431_21 : Bound g3123431 21 := by
  have lo : Bound (pin g3123431 18 false) 20 := (rel (pin g3123431 18 false) g1026490 p40 20 (by decide +kernel) (v1026490_20 K))
  exact one g3123431 18 false 19 128 32769 (by decide +kernel) (by decide +kernel) lo
private theorem v3121645_21 : Bound g3121645 21 := by
  have lo : Bound (pin g3121645 19 false) 20 := (rel (pin g3121645 19 false) g1024508 p41 20 (by decide +kernel) (v1024508_20 K))
  exact one g3121645 19 false 19 256 32769 (by decide +kernel) (by decide +kernel) lo
private theorem v3074777_21 : Bound g3074777 21 := by
  have lo : Bound (pin g3074777 13 false) 20 := (rel (pin g3074777 13 false) g1500412 p7 20 (by decide +kernel) (v1500412_20 K))
  exact one g3074777 13 false 19 8 32769 (by decide +kernel) (by decide +kernel) lo
private theorem v2024700_21 : Bound g2024700 21 := by
  have lo : Bound (pin g2024700 19 false) 20 := (rel (pin g2024700 19 false) g1500412 p0 20 (by decide +kernel) (v1500412_20 K))
  exact one g2024700 19 false 19 16 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v4186488_21 : Bound g4186488 21 := by
  have lo : Bound (pin g4186488 17 false) 20 := (rel (pin g4186488 17 false) g2089336 p1 20 (by decide +kernel) (v2089336_20 K))
  exact one g4186488 17 false 19 64 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v3078584_21 : Bound g3078584 21 := by
  have lo : Bound (pin g3078584 17 false) 20 := (rel (pin g3078584 17 false) g981432 p1 20 (by decide +kernel) (v981432_20 K))
  exact one g3078584 17 false 19 128 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v2091984_22 : Bound g2091984 22 := by
  have lo : Bound (pin g2091984 13 false) 20 := (rel (pin g2091984 13 false) g1044728 p21 20 (by decide +kernel) (v1044728_20 K))
  let f_0 := pin (pin g2091984 13 true) 11 false
  have z : Bound f_0 19 := (rel f_0 g1040632 p21 19 (by decide +kernel) v1040632_19)
  have h_0 : Bound (pin g2091984 13 true) 20 := one (pin g2091984 13 true) 11 false 18 0 16400 (by decide +kernel) (by decide +kernel) z
  apply two g2091984 13 20 2048 16400 (by decide +kernel) (by decide +kernel)
  intro b
  cases b
  · exact lo
  · exact h_0
private theorem v4979192_22 : Bound g4979192 22 := by
  have lo : Bound (pin g4979192 6 false) 21 := (rel (pin g4979192 6 false) g4977648 p4 21 (by decide +kernel) (v4977648_21 K))
  exact one g4979192 6 false 20 16384 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v5237180_22 : Bound g5237180 22 := by
  let f_0 := pin (pin g5237180 17 true) 2 false
  let f_1 := pin f_0 7 false
  have z : Bound f_1 19 := (rel f_1 g5104056 p1 19 (by decide +kernel) v5104056_19)
  have h_1 : Bound f_0 20 := one f_0 7 false 18 0 8200 (by decide +kernel) (by decide +kernel) z
  have h_0 : Bound (pin g5237180 17 true) 21 := one (pin g5237180 17 true) 2 false 19 0 8200 (by decide +kernel) (by decide +kernel) h_1
  exact one g5237180 17 true 20 4 8196 (by decide +kernel) (by decide +kernel) h_0
private theorem v1027068_22 : Bound g1027068 22 := by
  have lo : Bound (pin g1027068 2 false) 21 := (rel (pin g1027068 2 false) g1026556 p69 21 (by decide +kernel) (v1026556_21 K))
  exact one g1027068 2 false 20 8192 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v5239288_22 : Bound g5239288 22 := by
  let f_0 := pin (pin g5239288 22 true) 7 false
  let f_1 := pin f_0 12 false
  have z : Bound f_1 19 := (rel f_1 g1040760 p0 19 (by decide +kernel) v1040760_19)
  have h_1 : Bound f_0 20 := one f_0 12 false 18 0 8200 (by decide +kernel) (by decide +kernel) z
  have h_0 : Bound (pin g5239288 22 true) 21 := one (pin g5239288 22 true) 7 false 19 0 8200 (by decide +kernel) (by decide +kernel) h_1
  exact one g5239288 22 true 20 128 8200 (by decide +kernel) (by decide +kernel) h_0
private theorem v3123693_22 : Bound g3123693 22 := by
  have lo : Bound (pin g3123693 3 false) 21 := (rel (pin g3123693 3 false) g3123685 p0 21 (by decide +kernel) (v3123685_21 K))
  exact one g3123693 3 false 20 8192 32769 (by decide +kernel) (by decide +kernel) lo
private theorem v6285560_22 : Bound g6285560 22 := by
  have lo : Bound (pin g6285560 6 false) 21 := (rel (pin g6285560 6 false) g6283704 p18 21 (by decide +kernel) (v6283704_21 K))
  exact one g6285560 6 false 20 16384 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v7334328_22 : Bound g7334328 22 := by
  have lo : Bound (pin g7334328 17 false) 21 := (rel (pin g7334328 17 false) g5237176 p1 21 (by decide +kernel) (v5237176_21 K))
  exact one g7334328 17 false 20 128 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v7334136_22 : Bound g7334136 22 := by
  have lo : Bound (pin g7334136 6 false) 21 := (rel (pin g7334136 6 false) g7334072 p0 21 (by decide +kernel) (v7334072_21 K))
  exact one g7334136 6 false 20 16384 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v2092016_22 : Bound g2092016 22 := by
  let f_0 := pin (pin g2092016 13 true) 5 false
  let f_1 := pin f_0 11 false
  have z : Bound f_1 19 := (rel f_1 g1040632 p21 19 (by decide +kernel) v1040632_19)
  have h_1 : Bound f_0 20 := one f_0 11 false 18 0 16400 (by decide +kernel) (by decide +kernel) z
  have h_0 : Bound (pin g2092016 13 true) 21 := one (pin g2092016 13 true) 5 false 19 0 16400 (by decide +kernel) (by decide +kernel) h_1
  exact one g2092016 13 true 20 32 16400 (by decide +kernel) (by decide +kernel) h_0
private theorem v4187000_22 : Bound g4187000 22 := by
  have lo : Bound (pin g4187000 3 false) 21 := (rel (pin g4187000 3 false) g4186992 p0 21 (by decide +kernel) (v4186992_21 K))
  exact one g4187000 3 false 20 8192 16400 (by decide +kernel) (by decide +kernel) lo
private theorem v8381168_22 : Bound g8381168 22 := by
  have lo : Bound (pin g8381168 13 false) 21 := (rel (pin g8381168 13 false) g6283704 p21 21 (by decide +kernel) (v6283704_21 K))
  exact one g8381168 13 false 20 32 16400 (by decide +kernel) (by decide +kernel) lo
private theorem v6283708_22 : Bound g6283708 22 := by
  have lo : Bound (pin g6283708 2 false) 21 := (rel (pin g6283708 2 false) g6283704 p0 21 (by decide +kernel) (v6283704_21 K))
  exact one g6283708 2 false 20 8192 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v4188912_22 : Bound g4188912 22 := by
  have lo : Bound (pin g4188912 11 false) 21 := (rel (pin g4188912 11 false) g4186864 p0 21 (by decide +kernel) (v4186864_21 K))
  exact one g4188912 11 false 20 8192 16400 (by decide +kernel) (by decide +kernel) lo
private theorem v4123128_22 : Bound g4123128 22 := by
  have lo : Bound (pin g4123128 17 false) 21 := (rel (pin g4123128 17 false) g2025976 p1 21 (by decide +kernel) (v2025976_21 K))
  exact one g4123128 17 false 20 64 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v4125680_22 : Bound g4125680 22 := by
  have lo : Bound (pin g4125680 13 false) 21 := (rel (pin g4125680 13 false) g2025976 p21 21 (by decide +kernel) (v2025976_21 K))
  exact one g4125680 13 false 20 32 16400 (by decide +kernel) (by decide +kernel) lo
private theorem v6251004_22 : Bound g6251004 22 := by
  have lo : Bound (pin g6251004 19 false) 21 := (rel (pin g6251004 19 false) g4974969 p51 21 (by decide +kernel) (v4974969_21 K))
  exact one g6251004 19 false 20 16 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v3123439_22 : Bound g3123439 22 := by
  have lo : Bound (pin g3123439 3 false) 21 := (rel (pin g3123439 3 false) g3123431 p0 21 (by decide +kernel) (v3123431_21 K))
  exact one g3123439 3 false 20 8192 32769 (by decide +kernel) (by decide +kernel) lo
private theorem v3138041_22 : Bound g3138041 22 := by
  let f_0 := pin (pin g3138041 21 true) 0 false
  let f_1 := pin f_0 6 false
  have z : Bound f_1 19 := (rel f_1 g1040824 p0 19 (by decide +kernel) v1040824_19)
  have h_1 : Bound f_0 20 := one f_0 6 false 18 0 8200 (by decide +kernel) (by decide +kernel) z
  have h_0 : Bound (pin g3138041 21 true) 21 := one (pin g3138041 21 true) 0 false 19 0 8200 (by decide +kernel) (by decide +kernel) h_1
  exact one g3138041 21 true 20 1 32769 (by decide +kernel) (by decide +kernel) h_0
private theorem v3122172_22 : Bound g3122172 22 := by
  have lo : Bound (pin g3122172 2 false) 21 := (rel (pin g3122172 2 false) g3121645 p64 21 (by decide +kernel) (v3121645_21 K))
  exact one g3122172 2 false 20 8192 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v4121852_22 : Bound g4121852 22 := by
  have lo : Bound (pin g4121852 19 false) 21 := (rel (pin g4121852 19 false) g3074777 p5 21 (by decide +kernel) (v3074777_21 K))
  exact one g4121852 19 false 20 16 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v2026748_22 : Bound g2026748 22 := by
  have lo : Bound (pin g2026748 11 false) 21 := (rel (pin g2026748 11 false) g2024700 p0 21 (by decide +kernel) (v2024700_21 K))
  exact one g2026748 11 false 20 8192 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v3074809_22 : Bound g3074809 22 := by
  have lo : Bound (pin g3074809 5 false) 21 := (rel (pin g3074809 5 false) g3074777 p0 21 (by decide +kernel) (v3074777_21 K))
  exact one g3074809 5 false 20 8192 32769 (by decide +kernel) (by decide +kernel) lo
private theorem v12575077_22 : Bound g12575077 22 := by
  have lo : Bound (pin g12575077 14 false) 21 := (rel (pin g12575077 14 false) g4186488 p40 21 (by decide +kernel) (v4186488_21 K))
  exact one g12575077 14 false 20 64 32769 (by decide +kernel) (by decide +kernel) lo
private theorem v2030072_22 : Bound g2030072 22 := by
  have lo : Bound (pin g2030072 6 false) 21 := (rel (pin g2030072 6 false) g2025976 p18 21 (by decide +kernel) (v2025976_21 K))
  exact one g2030072 6 false 20 16384 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v3078648_22 : Bound g3078648 22 := by
  have lo : Bound (pin g3078648 6 false) 21 := (rel (pin g3078648 6 false) g3078584 p0 21 (by decide +kernel) (v3078584_21 K))
  exact one g3078648 6 false 20 16384 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v4189104_23 : Bound g4189104 23 := by
  have lo : Bound (pin g4189104 13 false) 22 := (rel (pin g4189104 13 false) g2091984 p3 22 (by decide +kernel) (v2091984_22 K))
  exact one g4189104 13 false 21 32 16400 (by decide +kernel) (by decide +kernel) lo
private theorem v6285816_23 : Bound g6285816 23 := by
  let f_0 := pin (pin g6285816 17 true) 6 false
  let f_1 := pin f_0 7 false
  have z : Bound f_1 20 := (rel f_1 g5236920 p19 20 (by decide +kernel) (v5236920_20 K))
  have h_1 : Bound f_0 21 := one f_0 7 false 19 0 8200 (by decide +kernel) (by decide +kernel) z
  have h_0 : Bound (pin g6285816 17 true) 22 := one (pin g6285816 17 true) 6 false 20 0 8200 (by decide +kernel) (by decide +kernel) h_1
  exact one g6285816 17 true 21 64 8200 (by decide +kernel) (by decide +kernel) h_0
private theorem v4979704_23 : Bound g4979704 23 := by
  have lo : Bound (pin g4979704 3 false) 22 := (rel (pin g4979704 3 false) g4979192 p4 22 (by decide +kernel) (v4979192_22 K))
  exact one g4979704 3 false 21 8192 16400 (by decide +kernel) (by decide +kernel) lo
private theorem v3123709_23 : Bound g3123709 23 := by
  have lo : Bound (pin g3123709 0 false) 22 := (rel (pin g3123709 0 false) g3123693 p41 22 (by decide +kernel) (v3123693_22 K))
  exact one g3123709 0 false 21 32768 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v6286072_23 : Bound g6286072 23 := by
  have lo : Bound (pin g6286072 3 false) 22 := (rel (pin g6286072 3 false) g6285560 p4 22 (by decide +kernel) (v6285560_22 K))
  exact one g6286072 3 false 21 8192 16400 (by decide +kernel) (by decide +kernel) lo
private theorem v7338424_23 : Bound g7338424 23 := by
  have lo : Bound (pin g7338424 12 false) 22 := (rel (pin g7338424 12 false) g7334328 p0 22 (by decide +kernel) (v7334328_22 K))
  exact one g7338424 12 false 21 16384 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v4188024_23 : Bound g4188024 23 := by
  have lo : Bound (pin g4188024 3 false) 22 := (rel (pin g4188024 3 false) g4187000 p3 22 (by decide +kernel) (v4187000_22 K))
  exact one g4188024 3 false 21 8192 16400 (by decide +kernel) (by decide +kernel) lo
private theorem v8382712_23 : Bound g8382712 23 := by
  have lo : Bound (pin g8382712 6 false) 22 := (rel (pin g8382712 6 false) g8381168 p4 22 (by decide +kernel) (v8381168_22 K))
  exact one g8382712 6 false 21 16384 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v8381176_23 : Bound g8381176 23 := by
  have lo : Bound (pin g8381176 3 false) 22 := (rel (pin g8381176 3 false) g8381168 p0 22 (by decide +kernel) (v8381168_22 K))
  exact one g8381176 3 false 21 8192 16400 (by decide +kernel) (by decide +kernel) lo
private theorem v6286584_23 : Bound g6286584 23 := by
  have lo : Bound (pin g6286584 6 false) 22 := (rel (pin g6286584 6 false) g6283708 p18 22 (by decide +kernel) (v6283708_22 K))
  exact one g6286584 6 false 21 16384 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v7334361_23 : Bound g7334361 23 := by
  have lo : Bound (pin g7334361 0 false) 22 := (rel (pin g7334361 0 false) g7334136 p68 22 (by decide +kernel) (v7334136_22 K))
  exact one g7334361 0 false 21 32768 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v4188920_23 : Bound g4188920 23 := by
  have lo : Bound (pin g4188920 3 false) 22 := (rel (pin g4188920 3 false) g4188912 p0 22 (by decide +kernel) (v4188912_22 K))
  exact one g4188920 3 false 21 8192 16400 (by decide +kernel) (by decide +kernel) lo
private theorem v12511717_23 : Bound g12511717 23 := by
  have lo : Bound (pin g12511717 14 false) 22 := (rel (pin g12511717 14 false) g4123128 p40 22 (by decide +kernel) (v4123128_22 K))
  exact one g12511717 14 false 21 64 32769 (by decide +kernel) (by decide +kernel) lo
private theorem v4127224_23 : Bound g4127224 23 := by
  have lo : Bound (pin g4127224 6 false) 22 := (rel (pin g4127224 6 false) g4125680 p4 22 (by decide +kernel) (v4125680_22 K))
  exact one g4127224 6 false 21 16384 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v6254072_23 : Bound g6254072 23 := by
  have lo : Bound (pin g6254072 7 false) 22 := (rel (pin g6254072 7 false) g6251004 p20 22 (by decide +kernel) (v6251004_22 K))
  exact one g6254072 7 false 21 131072 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v3123959_23 : Bound g3123959 23 := by
  have lo : Bound (pin g3123959 4 false) 22 := (rel (pin g3123959 4 false) g3123439 p2 22 (by decide +kernel) (v3123439_22 K))
  exact one g3123959 4 false 21 32768 32769 (by decide +kernel) (by decide +kernel) lo
private theorem v3122174_23 : Bound g3122174 23 := by
  have lo : Bound (pin g3122174 1 false) 22 := (rel (pin g3122174 1 false) g3122172 p0 22 (by decide +kernel) (v3122172_22 K))
  exact one g3122174 1 false 21 65536 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v4123385_23 : Bound g4123385 23 := by
  have lo : Bound (pin g4123385 5 false) 22 := (rel (pin g4123385 5 false) g4121852 p7 22 (by decide +kernel) (v4121852_22 K))
  exact one g4123385 5 false 21 8192 32769 (by decide +kernel) (by decide +kernel) lo
private theorem v4122361_23 : Bound g4122361 23 := by
  have lo : Bound (pin g4122361 4 false) 22 := (rel (pin g4122361 4 false) g4121852 p3 22 (by decide +kernel) (v4121852_22 K))
  exact one g4122361 4 false 21 16384 32769 (by decide +kernel) (by decide +kernel) lo
private theorem v2027260_23 : Bound g2027260 23 := by
  have lo : Bound (pin g2027260 3 false) 22 := (rel (pin g2027260 3 false) g2026748 p4 22 (by decide +kernel) (v2026748_22 K))
  exact one g2027260 3 false 21 8192 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v3075037_23 : Bound g3075037 23 := by
  have lo : Bound (pin g3075037 2 false) 22 := (rel (pin g3075037 2 false) g3074809 p68 22 (by decide +kernel) (v3074809_22 K))
  exact one g3075037 2 false 21 8192 32769 (by decide +kernel) (by decide +kernel) lo
private theorem v12575085_23 : Bound g12575085 23 := by
  have lo : Bound (pin g12575085 0 false) 22 := (rel (pin g12575085 0 false) g12575077 p11 22 (by decide +kernel) (v12575077_22 K))
  exact one g12575085 0 false 21 32768 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v4125688_23 : Bound g4125688 23 := by
  have lo : Bound (pin g4125688 3 false) 22 := (rel (pin g4125688 3 false) g4125680 p0 22 (by decide +kernel) (v4125680_22 K))
  exact one g4125688 3 false 21 8192 16400 (by decide +kernel) (by decide +kernel) lo
private theorem v4123640_23 : Bound g4123640 23 := by
  have lo : Bound (pin g4123640 9 false) 22 := (rel (pin g4123640 9 false) g4123128 p0 22 (by decide +kernel) (v4123128_22 K))
  exact one g4123640 9 false 21 131072 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v2030584_23 : Bound g2030584 23 := by
  have lo : Bound (pin g2030584 3 false) 22 := (rel (pin g2030584 3 false) g2030072 p4 22 (by decide +kernel) (v2030072_22 K))
  exact one g2030584 3 false 21 8192 16400 (by decide +kernel) (by decide +kernel) lo
private theorem v3078649_23 : Bound g3078649 23 := by
  have lo : Bound (pin g3078649 0 false) 22 := (rel (pin g3078649 0 false) g3078648 p0 22 (by decide +kernel) (v3078648_22 K))
  exact one g3078649 0 false 21 32768 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v6286264_24 : Bound g6286264 24 := by
  have lo : Bound (pin g6286264 17 false) 22 := (rel (pin g6286264 17 false) g5237180 p19 22 (by decide +kernel) (v5237180_22 K))
  let f_0 := pin (pin g6286264 17 true) 7 false
  let f_1 := pin f_0 9 false
  have z : Bound f_1 20 := (rel f_1 g5236920 p19 20 (by decide +kernel) (v5236920_20 K))
  have h_1 : Bound f_0 21 := one f_0 9 false 19 0 8200 (by decide +kernel) (by decide +kernel) z
  have h_0 : Bound (pin g6286264 17 true) 22 := one (pin g6286264 17 true) 7 false 20 0 8200 (by decide +kernel) (by decide +kernel) h_1
  apply two g6286264 17 22 128 8200 (by decide +kernel) (by decide +kernel)
  intro b
  cases b
  · exact lo
  · exact h_0
private theorem v6286320_24 : Bound g6286320 24 := by
  have lo : Bound (pin g6286320 13 false) 22 := (rel (pin g6286320 13 false) g5239288 p16 22 (by decide +kernel) (v5239288_22 K))
  let f_0 := pin (pin g6286320 13 true) 5 false
  let f_1 := pin f_0 11 false
  have z : Bound f_1 20 := (rel f_1 g5234936 p21 20 (by decide +kernel) (v5234936_20 K))
  have h_1 : Bound f_0 21 := one f_0 11 false 19 0 16400 (by decide +kernel) (by decide +kernel) z
  have h_0 : Bound (pin g6286320 13 true) 22 := one (pin g6286320 13 true) 5 false 20 0 16400 (by decide +kernel) (by decide +kernel) h_1
  apply two g6286320 13 22 32 16400 (by decide +kernel) (by decide +kernel)
  intro b
  cases b
  · exact lo
  · exact h_0
private theorem v4189168_24 : Bound g4189168 24 := by
  have lo : Bound (pin g4189168 13 false) 22 := (rel (pin g4189168 13 false) g2092016 p3 22 (by decide +kernel) (v2092016_22 K))
  let f_0 := pin (pin g4189168 13 true) 5 false
  let f_1 := pin f_0 11 false
  have z : Bound f_1 20 := (rel f_1 g2089208 p21 20 (by decide +kernel) (v2089208_20 K))
  have h_1 : Bound f_0 21 := one f_0 11 false 19 0 16400 (by decide +kernel) (by decide +kernel) z
  have h_0 : Bound (pin g4189168 13 true) 22 := one (pin g4189168 13 true) 5 false 20 0 16400 (by decide +kernel) (by decide +kernel) h_1
  apply two g4189168 13 22 32 16400 (by decide +kernel) (by decide +kernel)
  intro b
  cases b
  · exact lo
  · exact h_0
private theorem v4187640_24 : Bound g4187640 24 := by
  have lo : Bound (pin g4187640 20 false) 22 := (rel (pin g4187640 20 false) g3138041 p69 22 (by decide +kernel) (v3138041_22 K))
  let f_0 := pin (pin g4187640 20 true) 5 false
  let f_1 := pin f_0 10 false
  have z : Bound f_1 20 := (rel f_1 g3137784 p69 20 (by decide +kernel) (v3137784_20 K))
  have h_1 : Bound f_0 21 := one f_0 10 false 19 0 8200 (by decide +kernel) (by decide +kernel) z
  have h_0 : Bound (pin g4187640 20 true) 22 := one (pin g4187640 20 true) 5 false 20 0 8200 (by decide +kernel) (by decide +kernel) h_1
  apply two g4187640 20 22 32 8200 (by decide +kernel) (by decide +kernel)
  intro b
  cases b
  · exact lo
  · exact h_0
private theorem v12577004_24 : Bound g12577004 24 := by
  have lo : Bound (pin g12577004 20 false) 23 := (rel (pin g12577004 20 false) g4189104 p44 23 (by decide +kernel) (v4189104_23 K))
  exact one g12577004 20 false 22 32 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v8385520_24 : Bound g8385520 24 := by
  have lo : Bound (pin g8385520 13 false) 23 := (rel (pin g8385520 13 false) g6285816 p21 23 (by decide +kernel) (v6285816_23 K))
  exact one g8385520 13 false 22 32 16400 (by decide +kernel) (by decide +kernel) lo
private theorem v8383224_24 : Bound g8383224 24 := by
  have lo : Bound (pin g8383224 3 false) 23 := (rel (pin g8383224 3 false) g8382712 p4 23 (by decide +kernel) (v8382712_23 K))
  exact one g8383224 3 false 22 8192 16400 (by decide +kernel) (by decide +kernel) lo
private theorem v8382200_24 : Bound g8382200 24 := by
  have lo : Bound (pin g8382200 3 false) 23 := (rel (pin g8382200 3 false) g8381176 p3 23 (by decide +kernel) (v8381176_23 K))
  exact one g8382200 3 false 22 8192 16400 (by decide +kernel) (by decide +kernel) lo
private theorem v6287096_24 : Bound g6287096 24 := by
  have lo : Bound (pin g6287096 3 false) 23 := (rel (pin g6287096 3 false) g6286584 p4 23 (by decide +kernel) (v6286584_23 K))
  exact one g6287096 3 false 22 8192 16400 (by decide +kernel) (by decide +kernel) lo
private theorem v7334365_24 : Bound g7334365 24 := by
  have lo : Bound (pin g7334365 0 false) 23 := (rel (pin g7334365 0 false) g7334361 p1 23 (by decide +kernel) (v7334361_23 K))
  exact one g7334365 0 false 22 32768 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v4189944_24 : Bound g4189944 24 := by
  have lo : Bound (pin g4189944 3 false) 23 := (rel (pin g4189944 3 false) g4188920 p3 23 (by decide +kernel) (v4188920_23 K))
  exact one g4189944 3 false 22 8192 16400 (by decide +kernel) (by decide +kernel) lo
private theorem v12515813_24 : Bound g12515813 24 := by
  have lo : Bound (pin g12515813 8 false) 23 := (rel (pin g12515813 8 false) g12511717 p4 23 (by decide +kernel) (v12511717_23 K))
  exact one g12515813 8 false 22 262144 32769 (by decide +kernel) (by decide +kernel) lo
private theorem v12511725_24 : Bound g12511725 24 := by
  have lo : Bound (pin g12511725 3 false) 23 := (rel (pin g12511725 3 false) g12511717 p0 23 (by decide +kernel) (v12511717_23 K))
  exact one g12511725 3 false 22 8192 32769 (by decide +kernel) (by decide +kernel) lo
private theorem v4127736_24 : Bound g4127736 24 := by
  have lo : Bound (pin g4127736 3 false) 23 := (rel (pin g4127736 3 false) g4127224 p4 23 (by decide +kernel) (v4127224_23 K))
  exact one g4127736 3 false 22 8192 16400 (by decide +kernel) (by decide +kernel) lo
private theorem v6254584_24 : Bound g6254584 24 := by
  have lo : Bound (pin g6254584 3 false) 23 := (rel (pin g6254584 3 false) g6254072 p2 23 (by decide +kernel) (v6254072_23 K))
  exact one g6254584 3 false 22 8192 16400 (by decide +kernel) (by decide +kernel) lo
private theorem v3123967_24 : Bound g3123967 24 := by
  have lo : Bound (pin g3123967 3 false) 23 := (rel (pin g3123967 3 false) g3123959 p0 23 (by decide +kernel) (v3123959_23 K))
  exact one g3123967 3 false 22 8192 32769 (by decide +kernel) (by decide +kernel) lo
private theorem v3122175_24 : Bound g3122175 24 := by
  have lo : Bound (pin g3122175 0 false) 23 := (rel (pin g3122175 0 false) g3122174 p0 23 (by decide +kernel) (v3122174_23 K))
  exact one g3122175 0 false 22 32768 65538 (by decide +kernel) (by decide +kernel) lo
private theorem v4124409_24 : Bound g4124409 24 := by
  have lo : Bound (pin g4124409 4 false) 23 := (rel (pin g4124409 4 false) g4123385 p2 23 (by decide +kernel) (v4123385_23 K))
  exact one g4124409 4 false 22 16384 32769 (by decide +kernel) (by decide +kernel) lo
private theorem v4123389_24 : Bound g4123389 24 := by
  have lo : Bound (pin g4123389 2 false) 23 := (rel (pin g4123389 2 false) g4123385 p0 23 (by decide +kernel) (v4123385_23 K))
  exact one g4123389 2 false 22 8192 32769 (by decide +kernel) (by decide +kernel) lo
private theorem v4122365_24 : Bound g4122365 24 := by
  have lo : Bound (pin g4122365 0 false) 23 := (rel (pin g4122365 0 false) g4122361 p3 23 (by decide +kernel) (v4122361_23 K))
  exact one g4122365 0 false 22 32768 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v2027261_24 : Bound g2027261 24 := by
  have lo : Bound (pin g2027261 0 false) 23 := (rel (pin g2027261 0 false) g2027260 p0 23 (by decide +kernel) (v2027260_23 K))
  exact one g2027261 0 false 22 32768 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v3075837_24 : Bound g3075837 24 := by
  have lo : Bound (pin g3075837 0 false) 23 := (rel (pin g3075837 0 false) g3075037 p69 23 (by decide +kernel) (v3075037_23 K))
  exact one g3075837 0 false 22 32768 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v12575101_24 : Bound g12575101 24 := by
  have lo : Bound (pin g12575101 0 false) 23 := (rel (pin g12575101 0 false) g12575085 p21 23 (by decide +kernel) (v12575085_23 K))
  exact one g12575101 0 false 22 32768 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v4126712_24 : Bound g4126712 24 := by
  have lo : Bound (pin g4126712 3 false) 23 := (rel (pin g4126712 3 false) g4125688 p3 23 (by decide +kernel) (v4125688_23 K))
  exact one g4126712 3 false 22 8192 16400 (by decide +kernel) (by decide +kernel) lo
private theorem v4124664_24 : Bound g4124664 24 := by
  have lo : Bound (pin g4124664 3 false) 23 := (rel (pin g4124664 3 false) g4123640 p3 23 (by decide +kernel) (v4123640_23 K))
  exact one g4124664 3 false 22 8192 16400 (by decide +kernel) (by decide +kernel) lo
private theorem v2030588_24 : Bound g2030588 24 := by
  have lo : Bound (pin g2030588 2 false) 23 := (rel (pin g2030588 2 false) g2030584 p0 23 (by decide +kernel) (v2030584_23 K))
  exact one g2030588 2 false 22 8192 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v3078653_24 : Bound g3078653 24 := by
  have lo : Bound (pin g3078653 0 false) 23 := (rel (pin g3078653 0 false) g3078649 p1 23 (by decide +kernel) (v3078649_23 K))
  exact one g3078653 0 false 22 32768 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v8383416_25 : Bound g8383416 25 := by
  have lo : Bound (pin g8383416 21 false) 24 := (rel (pin g8383416 21 false) g6286264 p0 24 (by decide +kernel) (v6286264_24 K))
  exact one g8383416 21 false 23 2048 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v8383472_25 : Bound g8383472 25 := by
  have lo : Bound (pin g8383472 13 false) 24 := (rel (pin g8383472 13 false) g6286320 p3 24 (by decide +kernel) (v6286320_24 K))
  exact one g8383472 13 false 23 32 16400 (by decide +kernel) (by decide +kernel) lo
private theorem v6289912_25 : Bound g6289912 25 := by
  have lo : Bound (pin g6289912 6 false) 23 := (rel (pin g6289912 6 false) g6285816 p18 23 (by decide +kernel) (v6285816_23 K))
  let f_0 := pin (pin g6289912 6 true) 14 false
  let f_1 := pin f_0 16 false
  let f_2 := pin f_1 17 false
  have z : Bound f_2 20 := (rel f_2 g1026552 p18 20 (by decide +kernel) (v1026552_20 K))
  have h_2 : Bound f_1 21 := one f_1 17 false 19 0 8200 (by decide +kernel) (by decide +kernel) z
  have h_1 : Bound f_0 22 := one f_0 16 false 20 0 8200 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g6289912 6 true) 23 := one (pin g6289912 6 true) 14 false 21 0 8200 (by decide +kernel) (by decide +kernel) h_1
  apply two g6289912 6 23 16384 8200 (by decide +kernel) (by decide +kernel)
  intro b
  cases b
  · exact lo
  · exact h_0
private theorem v7338488_25 : Bound g7338488 25 := by
  have lo : Bound (pin g7338488 6 false) 23 := (rel (pin g7338488 6 false) g7338424 p0 23 (by decide +kernel) (v7338424_23 K))
  let f_0 := pin (pin g7338488 6 true) 14 false
  let f_1 := pin f_0 16 false
  let f_2 := pin f_1 17 false
  let f_3 := pin f_2 21 false
  have z : Bound f_3 19 := (rel f_3 g895480 p18 19 (by decide +kernel) v895480_19)
  have h_3 : Bound f_2 20 := one f_2 21 false 18 0 8200 (by decide +kernel) (by decide +kernel) z
  have h_2 : Bound f_1 21 := one f_1 17 false 19 0 8200 (by decide +kernel) (by decide +kernel) h_3
  have h_1 : Bound f_0 22 := one f_0 16 false 20 0 8200 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g7338488 6 true) 23 := one (pin g7338488 6 true) 14 false 21 0 8200 (by decide +kernel) (by decide +kernel) h_1
  apply two g7338488 6 23 16384 8200 (by decide +kernel) (by decide +kernel)
  intro b
  cases b
  · exact lo
  · exact h_0
private theorem v4193264_25 : Bound g4193264 25 := by
  have lo : Bound (pin g4193264 12 false) 24 := (rel (pin g4193264 12 false) g4189168 p0 24 (by decide +kernel) (v4189168_24 K))
  exact one g4193264 12 false 23 16384 16400 (by decide +kernel) (by decide +kernel) lo
private theorem v8385016_25 : Bound g8385016 25 := by
  have lo : Bound (pin g8385016 21 false) 24 := (rel (pin g8385016 21 false) g6286320 p16 24 (by decide +kernel) (v6286320_24 K))
  exact one g8385016 21 false 23 64 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v8381944_25 : Bound g8381944 25 := by
  have lo : Bound (pin g8381944 22 false) 24 := (rel (pin g8381944 22 false) g4187640 p0 24 (by decide +kernel) (v4187640_24 K))
  exact one g8381944 22 false 23 128 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v12577521_25 : Bound g12577521 25 := by
  have lo : Bound (pin g12577521 9 false) 24 := (rel (pin g12577521 9 false) g12577004 p1 24 (by decide +kernel) (v12577004_24 K))
  exact one g12577521 9 false 23 131072 32769 (by decide +kernel) (by decide +kernel) lo
private theorem v12577260_25 : Bound g12577260 25 := by
  have lo : Bound (pin g12577260 20 false) 24 := (rel (pin g12577260 20 false) g4189168 p44 24 (by decide +kernel) (v4189168_24 K))
  exact one g12577260 20 false 23 32 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v12581100_25 : Bound g12581100 25 := by
  have lo : Bound (pin g12581100 7 false) 24 := (rel (pin g12581100 7 false) g12577004 p49 24 (by decide +kernel) (v12577004_24 K))
  exact one g12581100 7 false 23 32768 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v12515821_25 : Bound g12515821 25 := by
  have lo : Bound (pin g12515821 0 false) 24 := (rel (pin g12515821 0 false) g12515813 p11 24 (by decide +kernel) (v12515813_24 K))
  exact one g12515821 0 false 23 32768 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v12512245_25 : Bound g12512245 25 := by
  have lo : Bound (pin g12512245 4 false) 24 := (rel (pin g12512245 4 false) g12511725 p2 24 (by decide +kernel) (v12511725_24 K))
  exact one g12512245 4 false 23 16384 32769 (by decide +kernel) (by decide +kernel) lo
private theorem v4128760_25 : Bound g4128760 25 := by
  have lo : Bound (pin g4128760 3 false) 24 := (rel (pin g4128760 3 false) g4127736 p3 24 (by decide +kernel) (v4127736_24 K))
  exact one g4128760 3 false 23 8192 16400 (by decide +kernel) (by decide +kernel) lo
private theorem v6254588_25 : Bound g6254588 25 := by
  have lo : Bound (pin g6254588 2 false) 24 := (rel (pin g6254588 2 false) g6254584 p0 24 (by decide +kernel) (v6254584_24 K))
  exact one g6254588 2 false 23 8192 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v3124991_25 : Bound g3124991 25 := by
  have lo : Bound (pin g3124991 3 false) 24 := (rel (pin g3124991 3 false) g3123967 p3 24 (by decide +kernel) (v3123967_24 K))
  exact one g3124991 3 false 23 8192 32769 (by decide +kernel) (by decide +kernel) lo
private theorem v3123199_25 : Bound g3123199 25 := by
  have lo : Bound (pin g3123199 0 false) 24 := (rel (pin g3123199 0 false) g3122175 p69 24 (by decide +kernel) (v3122175_24 K))
  exact one g3123199 0 false 23 32768 65538 (by decide +kernel) (by decide +kernel) lo
private theorem v8382202_25 : Bound g8382202 25 := by
  have lo : Bound (pin g8382202 1 false) 24 := (rel (pin g8382202 1 false) g8382200 p0 24 (by decide +kernel) (v8382200_24 K))
  exact one g8382202 1 false 23 65536 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v8384248_25 : Bound g8384248 25 := by
  have lo : Bound (pin g8384248 3 false) 24 := (rel (pin g8384248 3 false) g8383224 p3 24 (by decide +kernel) (v8383224_24 K))
  exact one g8384248 3 false 23 8192 16400 (by decide +kernel) (by decide +kernel) lo
private theorem v12575613_25 : Bound g12575613 25 := by
  have lo : Bound (pin g12575613 0 false) 24 := (rel (pin g12575613 0 false) g12575101 p21 24 (by decide +kernel) (v12575101_24 K))
  exact one g12575613 0 false 23 32768 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v8387064_26 : Bound g8387064 26 := by
  have lo : Bound (pin g8387064 6 false) 24 := (rel (pin g8387064 6 false) g8385520 p4 24 (by decide +kernel) (v8385520_24 K))
  let f_0 := pin (pin g8387064 6 true) 14 false
  let f_1 := pin f_0 16 false
  let f_2 := pin f_1 17 false
  let f_3 := pin f_2 21 false
  have z : Bound f_3 20 := (rel f_3 g1026552 p18 20 (by decide +kernel) (v1026552_20 K))
  have h_3 : Bound f_2 21 := one f_2 21 false 19 0 8200 (by decide +kernel) (by decide +kernel) z
  have h_2 : Bound f_1 22 := one f_1 17 false 20 0 8200 (by decide +kernel) (by decide +kernel) h_3
  have h_1 : Bound f_0 23 := one f_0 16 false 21 0 8200 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g8387064 6 true) 24 := one (pin g8387064 6 true) 14 false 22 0 8200 (by decide +kernel) (by decide +kernel) h_1
  apply two g8387064 6 24 16384 8200 (by decide +kernel) (by decide +kernel)
  intro b
  cases b
  · exact lo
  · exact h_0
private theorem v8385528_26 : Bound g8385528 26 := by
  have lo : Bound (pin g8385528 8 false) 25 := (rel (pin g8385528 8 false) g8383416 p4 25 (by decide +kernel) (v8383416_25 K))
  exact one g8385528 8 false 24 65536 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v8383480_26 : Bound g8383480 26 := by
  have lo : Bound (pin g8383480 3 false) 25 := (rel (pin g8383480 3 false) g8383472 p0 25 (by decide +kernel) (v8383472_25 K))
  exact one g8383480 3 false 24 8192 16400 (by decide +kernel) (by decide +kernel) lo
private theorem v6290424_26 : Bound g6290424 26 := by
  have lo : Bound (pin g6290424 3 false) 25 := (rel (pin g6290424 3 false) g6289912 p4 25 (by decide +kernel) (v6289912_25 K))
  exact one g6290424 3 false 24 8192 16400 (by decide +kernel) (by decide +kernel) lo
private theorem v7338489_26 : Bound g7338489 26 := by
  have lo : Bound (pin g7338489 0 false) 25 := (rel (pin g7338489 0 false) g7338488 p0 25 (by decide +kernel) (v7338488_25 K))
  exact one g7338489 0 false 24 32768 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v4193272_26 : Bound g4193272 26 := by
  have lo : Bound (pin g4193272 3 false) 25 := (rel (pin g4193272 3 false) g4193264 p0 25 (by decide +kernel) (v4193264_25 K))
  exact one g4193272 3 false 24 8192 16400 (by decide +kernel) (by decide +kernel) lo
private theorem a8384248_3 : ∀ k, Pays (ev g8384248) 3 k → 26 ≤ k := by
  have lo : Bound (pin g8384248 3 false) 24 := (rel (pin g8384248 3 false) g8383224 p3 24 (by decide +kernel) (v8383224_24 K))
  have hi : Bound (pin g8384248 3 true) 0 := fun k _ => Nat.zero_le k
  exact arms g8384248 3 26 24 0 lo hi (by decide)
private theorem a8384248_4 : ∀ k, Pays (ev g8384248) 4 k → 26 ≤ k := by
  have lo : Bound (pin g8384248 4 false) 24 := (rel (pin g8384248 4 false) g8383224 p2 24 (by decide +kernel) (v8383224_24 K))
  have hi : Bound (pin g8384248 4 true) 0 := fun k _ => Nat.zero_le k
  exact arms g8384248 4 26 24 0 lo hi (by decide)
private theorem a8384248_5 : ∀ k, Pays (ev g8384248) 5 k → 26 ≤ k := by
  have lo : Bound (pin g8384248 5 false) 24 := (rel (pin g8384248 5 false) g8382200 p6 24 (by decide +kernel) (v8382200_24 K))
  have hi : Bound (pin g8384248 5 true) 0 := fun k _ => Nat.zero_le k
  exact arms g8384248 5 26 24 0 lo hi (by decide)
private theorem a8384248_6 : ∀ k, Pays (ev g8384248) 6 k → 26 ≤ k := by
  have lo : Bound (pin g8384248 6 false) 24 := (rel (pin g8384248 6 false) g8382200 p4 24 (by decide +kernel) (v8382200_24 K))
  have hi : Bound (pin g8384248 6 true) 0 := fun k _ => Nat.zero_le k
  exact arms g8384248 6 26 24 0 lo hi (by decide)
private theorem a8384248_7 : ∀ k, Pays (ev g8384248) 7 k → 26 ≤ k := by
  have lo : Bound (pin g8384248 7 false) 24 := (rel (pin g8384248 7 false) g8382200 p1 24 (by decide +kernel) (v8382200_24 K))
  have hi : Bound (pin g8384248 7 true) 0 := fun k _ => Nat.zero_le k
  exact arms g8384248 7 26 24 0 lo hi (by decide)
private theorem a8384248_9 : ∀ k, Pays (ev g8384248) 9 k → 26 ≤ k := by
  have lo : Bound (pin g8384248 9 false) 24 := (rel (pin g8384248 9 false) g8383224 p1 24 (by decide +kernel) (v8383224_24 K))
  have hi : Bound (pin g8384248 9 true) 0 := fun k _ => Nat.zero_le k
  exact arms g8384248 9 26 24 0 lo hi (by decide)
private theorem a8384248_10 : ∀ k, Pays (ev g8384248) 10 k → 26 ≤ k := by
  have lo : Bound (pin g8384248 10 false) 24 := (rel (pin g8384248 10 false) g8383224 p0 24 (by decide +kernel) (v8383224_24 K))
  have hi : Bound (pin g8384248 10 true) 0 := fun k _ => Nat.zero_le k
  exact arms g8384248 10 26 24 0 lo hi (by decide)
private theorem a8384248_11 : ∀ k, Pays (ev g8384248) 11 k → 26 ≤ k := by
  have lo : Bound (pin g8384248 11 false) 24 := (rel (pin g8384248 11 false) g8382200 p0 24 (by decide +kernel) (v8382200_24 K))
  have hi : Bound (pin g8384248 11 true) 0 := fun k _ => Nat.zero_le k
  exact arms g8384248 11 26 24 0 lo hi (by decide)
private theorem a8384248_13 : ∀ k, Pays (ev g8384248) 13 k → 26 ≤ k := by
  have lo : Bound (pin g8384248 13 false) 24 := (rel (pin g8384248 13 false) g6287096 p3 24 (by decide +kernel) (v6287096_24 K))
  have hi : Bound (pin g8384248 13 true) 0 := fun k _ => Nat.zero_le k
  exact arms g8384248 13 26 24 0 lo hi (by decide)
private theorem a8384248_14 : ∀ k, Pays (ev g8384248) 14 k → 26 ≤ k := by
  have lo : Bound (pin g8384248 14 false) 24 := (rel (pin g8384248 14 false) g7334365 p64 24 (by decide +kernel) (v7334365_24 K))
  have hi : Bound (pin g8384248 14 true) 0 := fun k _ => Nat.zero_le k
  exact arms g8384248 14 26 24 0 lo hi (by decide)
private theorem a8384248_15 : ∀ k, Pays (ev g8384248) 15 k → 26 ≤ k := by
  have lo : Bound (pin g8384248 15 false) 24 := (rel (pin g8384248 15 false) g6287096 p2 24 (by decide +kernel) (v6287096_24 K))
  have hi : Bound (pin g8384248 15 true) 0 := fun k _ => Nat.zero_le k
  exact arms g8384248 15 26 24 0 lo hi (by decide)
private theorem a8384248_16 : ∀ k, Pays (ev g8384248) 16 k → 26 ≤ k := by
  have lo : Bound (pin g8384248 16 false) 24 := (rel (pin g8384248 16 false) g4189944 p4 24 (by decide +kernel) (v4189944_24 K))
  have hi : Bound (pin g8384248 16 true) 0 := fun k _ => Nat.zero_le k
  exact arms g8384248 16 26 24 0 lo hi (by decide)
private theorem a8384248_17 : ∀ k, Pays (ev g8384248) 17 k → 26 ≤ k := by
  have lo : Bound (pin g8384248 17 false) 24 := (rel (pin g8384248 17 false) g6287096 p1 24 (by decide +kernel) (v6287096_24 K))
  have hi : Bound (pin g8384248 17 true) 0 := fun k _ => Nat.zero_le k
  exact arms g8384248 17 26 24 0 lo hi (by decide)
private theorem a8384248_18 : ∀ k, Pays (ev g8384248) 18 k → 26 ≤ k := by
  have lo : Bound (pin g8384248 18 false) 24 := (rel (pin g8384248 18 false) g7334365 p67 24 (by decide +kernel) (v7334365_24 K))
  have hi : Bound (pin g8384248 18 true) 0 := fun k _ => Nat.zero_le k
  exact arms g8384248 18 26 24 0 lo hi (by decide)
private theorem a8384248_19 : ∀ k, Pays (ev g8384248) 19 k → 26 ≤ k := by
  have lo : Bound (pin g8384248 19 false) 24 := (rel (pin g8384248 19 false) g7334365 p66 24 (by decide +kernel) (v7334365_24 K))
  have hi : Bound (pin g8384248 19 true) 0 := fun k _ => Nat.zero_le k
  exact arms g8384248 19 26 24 0 lo hi (by decide)
private theorem a8384248_20 : ∀ k, Pays (ev g8384248) 20 k → 26 ≤ k := by
  have lo : Bound (pin g8384248 20 false) 24 := (rel (pin g8384248 20 false) g7334365 p68 24 (by decide +kernel) (v7334365_24 K))
  have hi : Bound (pin g8384248 20 true) 0 := fun k _ => Nat.zero_le k
  exact arms g8384248 20 26 24 0 lo hi (by decide)
private theorem a8384248_21 : ∀ k, Pays (ev g8384248) 21 k → 26 ≤ k := by
  have lo : Bound (pin g8384248 21 false) 24 := (rel (pin g8384248 21 false) g6287096 p0 24 (by decide +kernel) (v6287096_24 K))
  have hi : Bound (pin g8384248 21 true) 0 := fun k _ => Nat.zero_le k
  exact arms g8384248 21 26 24 0 lo hi (by decide)
private theorem a8384248_22 : ∀ k, Pays (ev g8384248) 22 k → 26 ≤ k := by
  have lo : Bound (pin g8384248 22 false) 24 := (rel (pin g8384248 22 false) g4189944 p0 24 (by decide +kernel) (v4189944_24 K))
  have hi : Bound (pin g8384248 22 true) 0 := fun k _ => Nat.zero_le k
  exact arms g8384248 22 26 24 0 lo hi (by decide)
private theorem v8384248_26 : Bound g8384248 26 := by
  refine fan _ _ ⟨3,depOf _ 3 8192 (by decide +kernel)⟩ ?_ (K.n8384248) ?_
  · intro p dep b
    fin_cases p
    · exact False.elim ((by decide +kernel : (0 : V) ∉ raw g8384248) (active _ _ dep))
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g8384248) (active _ _ dep))
    · exact False.elim ((by decide +kernel : (2 : V) ∉ raw g8384248) (active _ _ dep))
    · exact ncOf _ 3 b 16400 (by cases b <;> decide +kernel)
    · exact ncOf _ 4 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 5 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 6 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 7 b 8200 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (8 : V) ∉ raw g8384248) (active _ _ dep))
    · exact ncOf _ 9 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 10 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 11 b 8200 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (12 : V) ∉ raw g8384248) (active _ _ dep))
    · exact ncOf _ 13 b 16392 (by cases b <;> decide +kernel)
    · exact ncOf _ 14 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 15 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 16 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 17 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 18 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 19 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 20 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 21 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 22 b 8200 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (23 : V) ∉ raw g8384248) (active _ _ dep))
  · intro p mem
    fin_cases p
    · exact False.elim ((by decide +kernel : (0 : V) ∉ raw g8384248) mem)
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g8384248) mem)
    · exact False.elim ((by decide +kernel : (2 : V) ∉ raw g8384248) mem)
    · exact a8384248_3 K
    · exact a8384248_4 K
    · exact a8384248_5 K
    · exact a8384248_6 K
    · exact a8384248_7 K
    · exact False.elim ((by decide +kernel : (8 : V) ∉ raw g8384248) mem)
    · exact a8384248_9 K
    · exact a8384248_10 K
    · exact a8384248_11 K
    · exact False.elim ((by decide +kernel : (12 : V) ∉ raw g8384248) mem)
    · exact a8384248_13 K
    · exact a8384248_14 K
    · exact a8384248_15 K
    · exact a8384248_16 K
    · exact a8384248_17 K
    · exact a8384248_18 K
    · exact a8384248_19 K
    · exact a8384248_20 K
    · exact a8384248_21 K
    · exact a8384248_22 K
    · exact False.elim ((by decide +kernel : (23 : V) ∉ raw g8384248) mem)
private theorem v16771564_26 : Bound g16771564 26 := by
  have lo : Bound (pin g16771564 19 false) 25 := (rel (pin g16771564 19 false) g8385016 p59 25 (by decide +kernel) (v8385016_25 K))
  exact one g16771564 19 false 24 256 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v16771309_26 : Bound g16771309 26 := by
  have lo : Bound (pin g16771309 19 false) 25 := (rel (pin g16771309 19 false) g8383416 p46 25 (by decide +kernel) (v8383416_25 K))
  exact one g16771309 19 false 24 2048 32769 (by decide +kernel) (by decide +kernel) lo
private theorem v16769525_26 : Bound g16769525 26 := by
  have lo : Bound (pin g16769525 20 false) 25 := (rel (pin g16769525 20 false) g8381944 p44 25 (by decide +kernel) (v8381944_25 K))
  exact one g16769525 20 false 24 32 32769 (by decide +kernel) (by decide +kernel) lo
private theorem v12577532_26 : Bound g12577532 26 := by
  have lo : Bound (pin g12577532 3 false) 25 := (rel (pin g12577532 3 false) g12577521 p3 25 (by decide +kernel) (v12577521_25 K))
  exact one g12577532 3 false 24 8192 8196 (by decide +kernel) (by decide +kernel) lo
private theorem a4124413_0 : ∀ k, Pays (ev g4124413) 0 k → 26 ≤ k := by
  have lo : Bound (pin g4124413 0 false) 24 := (rel (pin g4124413 0 false) g4124409 p1 24 (by decide +kernel) (v4124409_24 K))
  have hi : Bound (pin g4124413 0 true) 0 := fun k _ => Nat.zero_le k
  exact arms g4124413 0 26 24 0 lo hi (by decide)
private theorem a4124413_2 : ∀ k, Pays (ev g4124413) 2 k → 26 ≤ k := by
  have lo : Bound (pin g4124413 2 false) 24 := (rel (pin g4124413 2 false) g4124409 p0 24 (by decide +kernel) (v4124409_24 K))
  have hi : Bound (pin g4124413 2 true) 0 := fun k _ => Nat.zero_le k
  exact arms g4124413 2 26 24 0 lo hi (by decide)
private theorem a4124413_3 : ∀ k, Pays (ev g4124413) 3 k → 26 ≤ k := by
  have lo : Bound (pin g4124413 3 false) 24 := (rel (pin g4124413 3 false) g4123389 p3 24 (by decide +kernel) (v4123389_24 K))
  have hi : Bound (pin g4124413 3 true) 0 := fun k _ => Nat.zero_le k
  exact arms g4124413 3 26 24 0 lo hi (by decide)
private theorem a4124413_4 : ∀ k, Pays (ev g4124413) 4 k → 26 ≤ k := by
  have lo : Bound (pin g4124413 4 false) 24 := (rel (pin g4124413 4 false) g4123389 p2 24 (by decide +kernel) (v4123389_24 K))
  have hi : Bound (pin g4124413 4 true) 0 := fun k _ => Nat.zero_le k
  exact arms g4124413 4 26 24 0 lo hi (by decide)
private theorem a4124413_5 : ∀ k, Pays (ev g4124413) 5 k → 26 ≤ k := by
  have lo : Bound (pin g4124413 5 false) 24 := (rel (pin g4124413 5 false) g4122365 p6 24 (by decide +kernel) (v4122365_24 K))
  have hi : Bound (pin g4124413 5 true) 0 := fun k _ => Nat.zero_le k
  exact arms g4124413 5 26 24 0 lo hi (by decide)
private theorem a4124413_6 : ∀ k, Pays (ev g4124413) 6 k → 26 ≤ k := by
  have lo : Bound (pin g4124413 6 false) 24 := (rel (pin g4124413 6 false) g4122365 p4 24 (by decide +kernel) (v4122365_24 K))
  have hi : Bound (pin g4124413 6 true) 0 := fun k _ => Nat.zero_le k
  exact arms g4124413 6 26 24 0 lo hi (by decide)
private theorem a4124413_7 : ∀ k, Pays (ev g4124413) 7 k → 26 ≤ k := by
  have lo : Bound (pin g4124413 7 false) 24 := (rel (pin g4124413 7 false) g4122365 p1 24 (by decide +kernel) (v4122365_24 K))
  have hi : Bound (pin g4124413 7 true) 0 := fun k _ => Nat.zero_le k
  exact arms g4124413 7 26 24 0 lo hi (by decide)
private theorem a4124413_9 : ∀ k, Pays (ev g4124413) 9 k → 26 ≤ k := by
  have lo : Bound (pin g4124413 9 false) 24 := (rel (pin g4124413 9 false) g4123389 p1 24 (by decide +kernel) (v4123389_24 K))
  have hi : Bound (pin g4124413 9 true) 0 := fun k _ => Nat.zero_le k
  exact arms g4124413 9 26 24 0 lo hi (by decide)
private theorem a4124413_10 : ∀ k, Pays (ev g4124413) 10 k → 26 ≤ k := by
  have lo : Bound (pin g4124413 10 false) 24 := (rel (pin g4124413 10 false) g4123389 p0 24 (by decide +kernel) (v4123389_24 K))
  have hi : Bound (pin g4124413 10 true) 0 := fun k _ => Nat.zero_le k
  exact arms g4124413 10 26 24 0 lo hi (by decide)
private theorem a4124413_11 : ∀ k, Pays (ev g4124413) 11 k → 26 ≤ k := by
  have lo : Bound (pin g4124413 11 false) 24 := (rel (pin g4124413 11 false) g4122365 p0 24 (by decide +kernel) (v4122365_24 K))
  have hi : Bound (pin g4124413 11 true) 0 := fun k _ => Nat.zero_le k
  exact arms g4124413 11 26 24 0 lo hi (by decide)
private theorem a4124413_13 : ∀ k, Pays (ev g4124413) 13 k → 26 ≤ k := by
  have lo : Bound (pin g4124413 13 false) 24 := (rel (pin g4124413 13 false) g2027261 p3 24 (by decide +kernel) (v2027261_24 K))
  have hi : Bound (pin g4124413 13 true) 0 := fun k _ => Nat.zero_le k
  exact arms g4124413 13 26 24 0 lo hi (by decide)
private theorem a4124413_14 : ∀ k, Pays (ev g4124413) 14 k → 26 ≤ k := by
  have lo : Bound (pin g4124413 14 false) 24 := (rel (pin g4124413 14 false) g3075837 p2 24 (by decide +kernel) (v3075837_24 K))
  have hi : Bound (pin g4124413 14 true) 0 := fun k _ => Nat.zero_le k
  exact arms g4124413 14 26 24 0 lo hi (by decide)
private theorem a4124413_15 : ∀ k, Pays (ev g4124413) 15 k → 26 ≤ k := by
  have lo : Bound (pin g4124413 15 false) 24 := (rel (pin g4124413 15 false) g2027261 p2 24 (by decide +kernel) (v2027261_24 K))
  have hi : Bound (pin g4124413 15 true) 0 := fun k _ => Nat.zero_le k
  exact arms g4124413 15 26 24 0 lo hi (by decide)
private theorem a4124413_17 : ∀ k, Pays (ev g4124413) 17 k → 26 ≤ k := by
  have lo : Bound (pin g4124413 17 false) 24 := (rel (pin g4124413 17 false) g2027261 p1 24 (by decide +kernel) (v2027261_24 K))
  have hi : Bound (pin g4124413 17 true) 0 := fun k _ => Nat.zero_le k
  exact arms g4124413 17 26 24 0 lo hi (by decide)
private theorem a4124413_18 : ∀ k, Pays (ev g4124413) 18 k → 26 ≤ k := by
  have lo : Bound (pin g4124413 18 false) 24 := (rel (pin g4124413 18 false) g3075837 p4 24 (by decide +kernel) (v3075837_24 K))
  have hi : Bound (pin g4124413 18 true) 0 := fun k _ => Nat.zero_le k
  exact arms g4124413 18 26 24 0 lo hi (by decide)
private theorem a4124413_19 : ∀ k, Pays (ev g4124413) 19 k → 26 ≤ k := by
  have lo : Bound (pin g4124413 19 false) 24 := (rel (pin g4124413 19 false) g3075837 p5 24 (by decide +kernel) (v3075837_24 K))
  have hi : Bound (pin g4124413 19 true) 0 := fun k _ => Nat.zero_le k
  exact arms g4124413 19 26 24 0 lo hi (by decide)
private theorem a4124413_20 : ∀ k, Pays (ev g4124413) 20 k → 26 ≤ k := by
  have lo : Bound (pin g4124413 20 false) 24 := (rel (pin g4124413 20 false) g3075837 p0 24 (by decide +kernel) (v3075837_24 K))
  have hi : Bound (pin g4124413 20 true) 0 := fun k _ => Nat.zero_le k
  exact arms g4124413 20 26 24 0 lo hi (by decide)
private theorem a4124413_21 : ∀ k, Pays (ev g4124413) 21 k → 26 ≤ k := by
  have lo : Bound (pin g4124413 21 false) 24 := (rel (pin g4124413 21 false) g2027261 p0 24 (by decide +kernel) (v2027261_24 K))
  have hi : Bound (pin g4124413 21 true) 0 := fun k _ => Nat.zero_le k
  exact arms g4124413 21 26 24 0 lo hi (by decide)
private theorem v4124413_26 : Bound g4124413 26 := by
  refine fan _ _ ⟨0,depOf _ 0 32768 (by decide +kernel)⟩ ?_ (K.n4124413) ?_
  · intro p dep b
    fin_cases p
    · exact ncOf _ 0 b 8196 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g4124413) (active _ _ dep))
    · exact ncOf _ 2 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 3 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 4 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 5 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 6 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 7 b 32769 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (8 : V) ∉ raw g4124413) (active _ _ dep))
    · exact ncOf _ 9 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 10 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 11 b 32769 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (12 : V) ∉ raw g4124413) (active _ _ dep))
    · exact ncOf _ 13 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 14 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 15 b 2097153 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (16 : V) ∉ raw g4124413) (active _ _ dep))
    · exact ncOf _ 17 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 18 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 19 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 20 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 21 b 32769 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (22 : V) ∉ raw g4124413) (active _ _ dep))
    · exact False.elim ((by decide +kernel : (23 : V) ∉ raw g4124413) (active _ _ dep))
  · intro p mem
    fin_cases p
    · exact a4124413_0 K
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g4124413) mem)
    · exact a4124413_2 K
    · exact a4124413_3 K
    · exact a4124413_4 K
    · exact a4124413_5 K
    · exact a4124413_6 K
    · exact a4124413_7 K
    · exact False.elim ((by decide +kernel : (8 : V) ∉ raw g4124413) mem)
    · exact a4124413_9 K
    · exact a4124413_10 K
    · exact a4124413_11 K
    · exact False.elim ((by decide +kernel : (12 : V) ∉ raw g4124413) mem)
    · exact a4124413_13 K
    · exact a4124413_14 K
    · exact a4124413_15 K
    · exact False.elim ((by decide +kernel : (16 : V) ∉ raw g4124413) mem)
    · exact a4124413_17 K
    · exact a4124413_18 K
    · exact a4124413_19 K
    · exact a4124413_20 K
    · exact a4124413_21 K
    · exact False.elim ((by decide +kernel : (22 : V) ∉ raw g4124413) mem)
    · exact False.elim ((by decide +kernel : (23 : V) ∉ raw g4124413) mem)
private theorem v12577772_26 : Bound g12577772 26 := by
  have lo : Bound (pin g12577772 3 false) 25 := (rel (pin g12577772 3 false) g12577260 p2 25 (by decide +kernel) (v12577260_25 K))
  exact one g12577772 3 false 24 8192 8196 (by decide +kernel) (by decide +kernel) lo
private theorem a4128760_3 : ∀ k, Pays (ev g4128760) 3 k → 26 ≤ k := by
  have lo : Bound (pin g4128760 3 false) 24 := (rel (pin g4128760 3 false) g4127736 p3 24 (by decide +kernel) (v4127736_24 K))
  have hi : Bound (pin g4128760 3 true) 0 := fun k _ => Nat.zero_le k
  exact arms g4128760 3 26 24 0 lo hi (by decide)
private theorem a4128760_4 : ∀ k, Pays (ev g4128760) 4 k → 26 ≤ k := by
  have lo : Bound (pin g4128760 4 false) 24 := (rel (pin g4128760 4 false) g4127736 p2 24 (by decide +kernel) (v4127736_24 K))
  have hi : Bound (pin g4128760 4 true) 0 := fun k _ => Nat.zero_le k
  exact arms g4128760 4 26 24 0 lo hi (by decide)
private theorem a4128760_5 : ∀ k, Pays (ev g4128760) 5 k → 26 ≤ k := by
  have lo : Bound (pin g4128760 5 false) 24 := (rel (pin g4128760 5 false) g4126712 p6 24 (by decide +kernel) (v4126712_24 K))
  have hi : Bound (pin g4128760 5 true) 0 := fun k _ => Nat.zero_le k
  exact arms g4128760 5 26 24 0 lo hi (by decide)
private theorem a4128760_6 : ∀ k, Pays (ev g4128760) 6 k → 26 ≤ k := by
  have lo : Bound (pin g4128760 6 false) 24 := (rel (pin g4128760 6 false) g4126712 p4 24 (by decide +kernel) (v4126712_24 K))
  have hi : Bound (pin g4128760 6 true) 0 := fun k _ => Nat.zero_le k
  exact arms g4128760 6 26 24 0 lo hi (by decide)
private theorem a4128760_7 : ∀ k, Pays (ev g4128760) 7 k → 26 ≤ k := by
  have lo : Bound (pin g4128760 7 false) 24 := (rel (pin g4128760 7 false) g4126712 p1 24 (by decide +kernel) (v4126712_24 K))
  have hi : Bound (pin g4128760 7 true) 0 := fun k _ => Nat.zero_le k
  exact arms g4128760 7 26 24 0 lo hi (by decide)
private theorem a4128760_8 : ∀ k, Pays (ev g4128760) 8 k → 26 ≤ k := by
  have lo : Bound (pin g4128760 8 false) 24 := (rel (pin g4128760 8 false) g4124664 p4 24 (by decide +kernel) (v4124664_24 K))
  have hi : Bound (pin g4128760 8 true) 0 := fun k _ => Nat.zero_le k
  exact arms g4128760 8 26 24 0 lo hi (by decide)
private theorem a4128760_9 : ∀ k, Pays (ev g4128760) 9 k → 26 ≤ k := by
  have lo : Bound (pin g4128760 9 false) 24 := (rel (pin g4128760 9 false) g4127736 p1 24 (by decide +kernel) (v4127736_24 K))
  have hi : Bound (pin g4128760 9 true) 0 := fun k _ => Nat.zero_le k
  exact arms g4128760 9 26 24 0 lo hi (by decide)
private theorem a4128760_10 : ∀ k, Pays (ev g4128760) 10 k → 26 ≤ k := by
  have lo : Bound (pin g4128760 10 false) 24 := (rel (pin g4128760 10 false) g4127736 p0 24 (by decide +kernel) (v4127736_24 K))
  have hi : Bound (pin g4128760 10 true) 0 := fun k _ => Nat.zero_le k
  exact arms g4128760 10 26 24 0 lo hi (by decide)
private theorem a4128760_11 : ∀ k, Pays (ev g4128760) 11 k → 26 ≤ k := by
  have lo : Bound (pin g4128760 11 false) 24 := (rel (pin g4128760 11 false) g4126712 p0 24 (by decide +kernel) (v4126712_24 K))
  have hi : Bound (pin g4128760 11 true) 0 := fun k _ => Nat.zero_le k
  exact arms g4128760 11 26 24 0 lo hi (by decide)
private theorem a4128760_12 : ∀ k, Pays (ev g4128760) 12 k → 26 ≤ k := by
  have lo : Bound (pin g4128760 12 false) 24 := (rel (pin g4128760 12 false) g4124664 p0 24 (by decide +kernel) (v4124664_24 K))
  have hi : Bound (pin g4128760 12 true) 0 := fun k _ => Nat.zero_le k
  exact arms g4128760 12 26 24 0 lo hi (by decide)
private theorem a4128760_13 : ∀ k, Pays (ev g4128760) 13 k → 26 ≤ k := by
  have lo : Bound (pin g4128760 13 false) 24 := (rel (pin g4128760 13 false) g2030588 p21 24 (by decide +kernel) (v2030588_24 K))
  have hi : Bound (pin g4128760 13 true) 0 := fun k _ => Nat.zero_le k
  exact arms g4128760 13 26 24 0 lo hi (by decide)
private theorem a4128760_14 : ∀ k, Pays (ev g4128760) 14 k → 26 ≤ k := by
  have lo : Bound (pin g4128760 14 false) 24 := (rel (pin g4128760 14 false) g3078653 p64 24 (by decide +kernel) (v3078653_24 K))
  have hi : Bound (pin g4128760 14 true) 0 := fun k _ => Nat.zero_le k
  exact arms g4128760 14 26 24 0 lo hi (by decide)
private theorem a4128760_15 : ∀ k, Pays (ev g4128760) 15 k → 26 ≤ k := by
  have lo : Bound (pin g4128760 15 false) 24 := (rel (pin g4128760 15 false) g2030588 p20 24 (by decide +kernel) (v2030588_24 K))
  have hi : Bound (pin g4128760 15 true) 0 := fun k _ => Nat.zero_le k
  exact arms g4128760 15 26 24 0 lo hi (by decide)
private theorem a4128760_17 : ∀ k, Pays (ev g4128760) 17 k → 26 ≤ k := by
  have lo : Bound (pin g4128760 17 false) 24 := (rel (pin g4128760 17 false) g2030588 p17 24 (by decide +kernel) (v2030588_24 K))
  have hi : Bound (pin g4128760 17 true) 0 := fun k _ => Nat.zero_le k
  exact arms g4128760 17 26 24 0 lo hi (by decide)
private theorem a4128760_18 : ∀ k, Pays (ev g4128760) 18 k → 26 ≤ k := by
  have lo : Bound (pin g4128760 18 false) 24 := (rel (pin g4128760 18 false) g3078653 p67 24 (by decide +kernel) (v3078653_24 K))
  have hi : Bound (pin g4128760 18 true) 0 := fun k _ => Nat.zero_le k
  exact arms g4128760 18 26 24 0 lo hi (by decide)
private theorem a4128760_19 : ∀ k, Pays (ev g4128760) 19 k → 26 ≤ k := by
  have lo : Bound (pin g4128760 19 false) 24 := (rel (pin g4128760 19 false) g3078653 p66 24 (by decide +kernel) (v3078653_24 K))
  have hi : Bound (pin g4128760 19 true) 0 := fun k _ => Nat.zero_le k
  exact arms g4128760 19 26 24 0 lo hi (by decide)
private theorem a4128760_20 : ∀ k, Pays (ev g4128760) 20 k → 26 ≤ k := by
  have lo : Bound (pin g4128760 20 false) 24 := (rel (pin g4128760 20 false) g3078653 p68 24 (by decide +kernel) (v3078653_24 K))
  have hi : Bound (pin g4128760 20 true) 0 := fun k _ => Nat.zero_le k
  exact arms g4128760 20 26 24 0 lo hi (by decide)
private theorem a4128760_21 : ∀ k, Pays (ev g4128760) 21 k → 26 ≤ k := by
  have lo : Bound (pin g4128760 21 false) 24 := (rel (pin g4128760 21 false) g2030588 p16 24 (by decide +kernel) (v2030588_24 K))
  have hi : Bound (pin g4128760 21 true) 0 := fun k _ => Nat.zero_le k
  exact arms g4128760 21 26 24 0 lo hi (by decide)
private theorem v4128760_26 : Bound g4128760 26 := by
  refine fan _ _ ⟨3,depOf _ 3 8192 (by decide +kernel)⟩ ?_ (K.n4128760) ?_
  · intro p dep b
    fin_cases p
    · exact False.elim ((by decide +kernel : (0 : V) ∉ raw g4128760) (active _ _ dep))
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g4128760) (active _ _ dep))
    · exact False.elim ((by decide +kernel : (2 : V) ∉ raw g4128760) (active _ _ dep))
    · exact ncOf _ 3 b 16400 (by cases b <;> decide +kernel)
    · exact ncOf _ 4 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 5 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 6 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 7 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 8 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 9 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 10 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 11 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 12 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 13 b 16392 (by cases b <;> decide +kernel)
    · exact ncOf _ 14 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 15 b 8200 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (16 : V) ∉ raw g4128760) (active _ _ dep))
    · exact ncOf _ 17 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 18 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 19 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 20 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 21 b 8200 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (22 : V) ∉ raw g4128760) (active _ _ dep))
    · exact False.elim ((by decide +kernel : (23 : V) ∉ raw g4128760) (active _ _ dep))
  · intro p mem
    fin_cases p
    · exact False.elim ((by decide +kernel : (0 : V) ∉ raw g4128760) mem)
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g4128760) mem)
    · exact False.elim ((by decide +kernel : (2 : V) ∉ raw g4128760) mem)
    · exact a4128760_3 K
    · exact a4128760_4 K
    · exact a4128760_5 K
    · exact a4128760_6 K
    · exact a4128760_7 K
    · exact a4128760_8 K
    · exact a4128760_9 K
    · exact a4128760_10 K
    · exact a4128760_11 K
    · exact a4128760_12 K
    · exact a4128760_13 K
    · exact a4128760_14 K
    · exact a4128760_15 K
    · exact False.elim ((by decide +kernel : (16 : V) ∉ raw g4128760) mem)
    · exact a4128760_17 K
    · exact a4128760_18 K
    · exact a4128760_19 K
    · exact a4128760_20 K
    · exact a4128760_21 K
    · exact False.elim ((by decide +kernel : (22 : V) ∉ raw g4128760) mem)
    · exact False.elim ((by decide +kernel : (23 : V) ∉ raw g4128760) mem)
private theorem v12581349_26 : Bound g12581349 26 := by
  have lo : Bound (pin g12581349 7 false) 25 := (rel (pin g12581349 7 false) g12577260 p25 25 (by decide +kernel) (v12577260_25 K))
  exact one g12581349 7 false 24 32768 32769 (by decide +kernel) (by decide +kernel) lo
private theorem v12581113_26 : Bound g12581113 26 := by
  have lo : Bound (pin g12581113 0 false) 25 := (rel (pin g12581113 0 false) g12581100 p58 25 (by decide +kernel) (v12581100_25 K))
  exact one g12581113 0 false 24 32768 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v12515837_26 : Bound g12515837 26 := by
  have lo : Bound (pin g12515837 0 false) 25 := (rel (pin g12515837 0 false) g12515821 p15 25 (by decide +kernel) (v12515821_25 K))
  exact one g12515837 0 false 24 32768 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v12512253_26 : Bound g12512253 26 := by
  have lo : Bound (pin g12512253 0 false) 25 := (rel (pin g12512253 0 false) g12512245 p40 25 (by decide +kernel) (v12512245_25 K))
  exact one g12512253 0 false 24 32768 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v4128761_26 : Bound g4128761 26 := by
  have lo : Bound (pin g4128761 0 false) 25 := (rel (pin g4128761 0 false) g4128760 p0 25 (by decide +kernel) (v4128760_25 K))
  exact one g4128761 0 false 24 32768 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v6254590_26 : Bound g6254590 26 := by
  have lo : Bound (pin g6254590 1 false) 25 := (rel (pin g6254590 1 false) g6254588 p0 25 (by decide +kernel) (v6254588_25 K))
  exact one g6254590 1 false 24 65536 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v8384250_26 : Bound g8384250 26 := by
  have lo : Bound (pin g8384250 1 false) 25 := (rel (pin g8384250 1 false) g8384248 p0 25 (by decide +kernel) (v8384248_25 K))
  exact one g8384250 1 false 24 65536 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v12576637_26 : Bound g12576637 26 := by
  have lo : Bound (pin g12576637 0 false) 25 := (rel (pin g12576637 0 false) g12575613 p17 25 (by decide +kernel) (v12575613_25 K))
  exact one g12576637 0 false 24 32768 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v8387576_27 : Bound g8387576 27 := by
  have lo : Bound (pin g8387576 3 false) 26 := (rel (pin g8387576 3 false) g8387064 p4 26 (by decide +kernel) (v8387064_26 K))
  exact one g8387576 3 false 25 8192 16400 (by decide +kernel) (by decide +kernel) lo
private theorem v8386552_27 : Bound g8386552 27 := by
  have lo : Bound (pin g8386552 3 false) 26 := (rel (pin g8386552 3 false) g8385528 p3 26 (by decide +kernel) (v8385528_26 K))
  exact one g8386552 3 false 25 8192 16400 (by decide +kernel) (by decide +kernel) lo
private theorem v8384504_27 : Bound g8384504 27 := by
  have lo : Bound (pin g8384504 3 false) 26 := (rel (pin g8384504 3 false) g8383480 p3 26 (by decide +kernel) (v8383480_26 K))
  exact one g8384504 3 false 25 8192 16400 (by decide +kernel) (by decide +kernel) lo
private theorem v6290428_27 : Bound g6290428 27 := by
  have lo : Bound (pin g6290428 2 false) 26 := (rel (pin g6290428 2 false) g6290424 p0 26 (by decide +kernel) (v6290424_26 K))
  exact one g6290428 2 false 25 8192 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v7338493_27 : Bound g7338493 27 := by
  have lo : Bound (pin g7338493 0 false) 26 := (rel (pin g7338493 0 false) g7338489 p1 26 (by decide +kernel) (v7338489_26 K))
  exact one g7338493 0 false 25 32768 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v4194296_27 : Bound g4194296 27 := by
  have lo : Bound (pin g4194296 3 false) 26 := (rel (pin g4194296 3 false) g4193272 p3 26 (by decide +kernel) (v4193272_26 K))
  exact one g4194296 3 false 25 8192 16400 (by decide +kernel) (by decide +kernel) lo
private theorem v16772076_27 : Bound g16772076 27 := by
  have lo : Bound (pin g16772076 3 false) 26 := (rel (pin g16772076 3 false) g16771564 p2 26 (by decide +kernel) (v16771564_26 K))
  exact one g16772076 3 false 25 8192 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v16771325_27 : Bound g16771325 27 := by
  have lo : Bound (pin g16771325 3 false) 26 := (rel (pin g16771325 3 false) g16771309 p1 26 (by decide +kernel) (v16771309_26 K))
  exact one g16771325 3 false 25 8192 32769 (by decide +kernel) (by decide +kernel) lo
private theorem v16769533_27 : Bound g16769533 27 := by
  have lo : Bound (pin g16769533 2 false) 26 := (rel (pin g16769533 2 false) g16769525 p41 26 (by decide +kernel) (v16769525_26 K))
  exact one g16769533 2 false 25 8192 32769 (by decide +kernel) (by decide +kernel) lo
private theorem v12577757_27 : Bound g12577757 27 := by
  have lo : Bound (pin g12577757 0 false) 26 := (rel (pin g12577757 0 false) g12577532 p69 26 (by decide +kernel) (v12577532_26 K))
  exact one g12577757 0 false 25 32768 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v12513021_27 : Bound g12513021 27 := by
  have lo : Bound (pin g12513021 23 false) 26 := (rel (pin g12513021 23 false) g4124413 p0 26 (by decide +kernel) (v4124413_26 K))
  exact one g12513021 23 false 25 1 32769 (by decide +kernel) (by decide +kernel) lo
private theorem v12577774_27 : Bound g12577774 27 := by
  have lo : Bound (pin g12577774 1 false) 26 := (rel (pin g12577774 1 false) g12577772 p0 26 (by decide +kernel) (v12577772_26 K))
  exact one g12577774 1 false 25 65536 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v8384250_27 : Bound g8384250 27 := by
  have lo : Bound (pin g8384250 1 false) 26 := (rel (pin g8384250 1 false) g8384248 p0 26 (by decide +kernel) (v8384248_26 K))
  exact one g8384250 1 false 25 65536 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v12581357_27 : Bound g12581357 27 := by
  have lo : Bound (pin g12581357 0 false) 26 := (rel (pin g12581357 0 false) g12581349 p11 26 (by decide +kernel) (v12581349_26 K))
  exact one g12581357 0 false 25 32768 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v12581117_27 : Bound g12581117 27 := by
  have lo : Bound (pin g12581117 0 false) 26 := (rel (pin g12581117 0 false) g12581113 p1 26 (by decide +kernel) (v12581113_26 K))
  exact one g12581117 0 false 25 32768 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v12577781_27 : Bound g12577781 27 := by
  have lo : Bound (pin g12577781 0 false) 26 := (rel (pin g12577781 0 false) g12577772 p45 26 (by decide +kernel) (v12577772_26 K))
  exact one g12577781 0 false 25 32768 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v12515837_27 : Bound g12515837 27 := by
  have lo : Bound (pin g12515837 20 false) 26 := (rel (pin g12515837 20 false) g4128760 p44 26 (by decide +kernel) (v4128760_26 K))
  exact one g12515837 20 false 25 32 32769 (by decide +kernel) (by decide +kernel) lo
private theorem v4128761_27 : Bound g4128761 27 := by
  have lo : Bound (pin g4128761 0 false) 26 := (rel (pin g4128761 0 false) g4128760 p0 26 (by decide +kernel) (v4128760_26 K))
  exact one g4128761 0 false 25 32768 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v12516349_27 : Bound g12516349 27 := by
  have lo : Bound (pin g12516349 0 false) 26 := (rel (pin g12516349 0 false) g12515837 p19 26 (by decide +kernel) (v12515837_26 K))
  exact one g12516349 0 false 25 32768 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v12513277_27 : Bound g12513277 27 := by
  have lo : Bound (pin g12513277 0 false) 26 := (rel (pin g12513277 0 false) g12512253 p65 26 (by decide +kernel) (v12512253_26 K))
  exact one g12513277 0 false 25 32768 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v4128765_27 : Bound g4128765 27 := by
  have lo : Bound (pin g4128765 0 false) 26 := (rel (pin g4128765 0 false) g4128761 p1 26 (by decide +kernel) (v4128761_26 K))
  exact one g4128765 0 false 25 32768 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v16772078_28 : Bound g16772078 28 := by
  have lo : Bound (pin g16772078 1 false) 27 := (rel (pin g16772078 1 false) g16772076 p0 27 (by decide +kernel) (v16772076_27 K))
  exact one g16772078 1 false 26 65536 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v16772085_28 : Bound g16772085 28 := by
  have lo : Bound (pin g16772085 0 false) 27 := (rel (pin g16772085 0 false) g16772076 p45 27 (by decide +kernel) (v16772076_27 K))
  exact one g16772085 0 false 26 32768 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v16771837_28 : Bound g16771837 28 := by
  have lo : Bound (pin g16771837 3 false) 27 := (rel (pin g16771837 3 false) g16771325 p4 27 (by decide +kernel) (v16771325_27 K))
  exact one g16771837 3 false 26 8192 32769 (by decide +kernel) (by decide +kernel) lo
private theorem v16769535_28 : Bound g16769535 28 := by
  have lo : Bound (pin g16769535 1 false) 27 := (rel (pin g16769535 1 false) g16769533 p0 27 (by decide +kernel) (v16769533_27 K))
  exact one g16769535 1 false 26 65536 32769 (by decide +kernel) (by decide +kernel) lo
private theorem v8386554_28 : Bound g8386554 28 := by
  have lo : Bound (pin g8386554 1 false) 27 := (rel (pin g8386554 1 false) g8386552 p0 27 (by decide +kernel) (v8386552_27 K))
  exact one g8386554 1 false 26 65536 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v8384506_28 : Bound g8384506 28 := by
  have lo : Bound (pin g8384506 1 false) 27 := (rel (pin g8384506 1 false) g8384504 p0 27 (by decide +kernel) (v8384504_27 K))
  exact one g8384506 1 false 26 65536 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v12578557_28 : Bound g12578557 28 := by
  have lo : Bound (pin g12578557 0 false) 27 := (rel (pin g12578557 0 false) g12577757 p65 27 (by decide +kernel) (v12577757_27 K))
  exact one g12578557 0 false 26 32768 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v12577783_28 : Bound g12577783 28 := by
  have lo : Bound (pin g12577783 0 false) 27 := (rel (pin g12577783 0 false) g12577774 p45 27 (by decide +kernel) (v12577774_27 K))
  exact one g12577783 0 false 26 32768 65538 (by decide +kernel) (by decide +kernel) lo
private theorem v8388600_28 : Bound g8388600 28 := by
  have lo : Bound (pin g8388600 3 false) 27 := (rel (pin g8388600 3 false) g8387576 p3 27 (by decide +kernel) (v8387576_27 K))
  exact one g8388600 3 false 26 8192 16400 (by decide +kernel) (by decide +kernel) lo
private theorem v12581373_28 : Bound g12581373 28 := by
  have lo : Bound (pin g12581373 0 false) 27 := (rel (pin g12581373 0 false) g12581357 p21 27 (by decide +kernel) (v12581357_27 K))
  exact one g12581373 0 false 26 32768 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v12581629_28 : Bound g12581629 28 := by
  have lo : Bound (pin g12581629 0 false) 27 := (rel (pin g12581629 0 false) g12581117 p51 27 (by decide +kernel) (v12581117_27 K))
  exact one g12581629 0 false 26 32768 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v12577789_28 : Bound g12577789 28 := by
  have lo : Bound (pin g12577789 0 false) 27 := (rel (pin g12577789 0 false) g12577781 p40 27 (by decide +kernel) (v12577781_27 K))
  exact one g12577789 0 false 26 32768 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v4194297_28 : Bound g4194297 28 := by
  have lo : Bound (pin g4194297 0 false) 27 := (rel (pin g4194297 0 false) g4194296 p0 27 (by decide +kernel) (v4194296_27 K))
  exact one g4194297 0 false 26 32768 8200 (by decide +kernel) (by decide +kernel) lo
private theorem v12516349_28 : Bound g12516349 28 := by
  have lo : Bound (pin g12516349 0 false) 27 := (rel (pin g12516349 0 false) g12515837 p19 27 (by decide +kernel) (v12515837_27 K))
  exact one g12516349 0 false 26 32768 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v12513277_28 : Bound g12513277 28 := by
  have lo : Bound (pin g12513277 5 false) 27 := (rel (pin g12513277 5 false) g12513021 p44 27 (by decide +kernel) (v12513021_27 K))
  exact one g12513277 5 false 26 8192 32769 (by decide +kernel) (by decide +kernel) lo
private theorem v4128765_28 : Bound g4128765 28 := by
  have lo : Bound (pin g4128765 0 false) 27 := (rel (pin g4128765 0 false) g4128761 p1 27 (by decide +kernel) (v4128761_27 K))
  exact one g4128765 0 false 26 32768 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v16771581_29 : Bound g16771581 29 := by
  have lo : Bound (pin g16771581 20 false) 27 := (rel (pin g16771581 20 false) g8384504 p44 27 (by decide +kernel) (v8384504_27 K))
  let f_0 := pin (pin g16771581 20 true) 5 false
  have z : Bound f_0 26 := (rel f_0 g8384248 p44 26 (by decide +kernel) (v8384248_26 K))
  have h_0 : Bound (pin g16771581 20 true) 27 := one (pin g16771581 20 true) 5 false 25 0 32769 (by decide +kernel) (by decide +kernel) z
  apply two g16771581 20 27 32 32769 (by decide +kernel) (by decide +kernel)
  intro b
  cases b
  · exact lo
  · exact h_0
private theorem a8388600_3 : ∀ k, Pays (ev g8388600) 3 k → 30 ≤ k := by
  have lo : Bound (pin g8388600 3 false) 27 := (rel (pin g8388600 3 false) g8387576 p3 27 (by decide +kernel) (v8387576_27 K))
  let f_0 := pin (pin g8388600 3 true) 13 false
  let f_1 := pin f_0 14 false
  let f_2 := pin f_1 18 false
  have z : Bound f_2 23 := (rel f_2 g4979704 p3 23 (by decide +kernel) (v4979704_23 K))
  have h_2 : Bound f_1 24 := one f_1 18 false 22 0 32784 (by decide +kernel) (by decide +kernel) z
  have h_1 : Bound f_0 25 := one f_0 14 false 23 0 32784 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g8388600 3 true) 26 := one (pin g8388600 3 true) 13 false 24 0 32784 (by decide +kernel) (by decide +kernel) h_1
  exact arms g8388600 3 30 27 26 lo h_0 (by decide)
private theorem a8388600_4 : ∀ k, Pays (ev g8388600) 4 k → 30 ≤ k := by
  have lo : Bound (pin g8388600 4 false) 27 := (rel (pin g8388600 4 false) g8387576 p2 27 (by decide +kernel) (v8387576_27 K))
  let f_0 := pin (pin g8388600 4 true) 14 false
  let f_1 := pin f_0 15 false
  let f_2 := pin f_1 19 false
  have z : Bound f_2 23 := (rel f_2 g4979704 p2 23 (by decide +kernel) (v4979704_23 K))
  have h_2 : Bound f_1 24 := one f_1 19 false 22 0 8200 (by decide +kernel) (by decide +kernel) z
  have h_1 : Bound f_0 25 := one f_0 15 false 23 0 8200 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g8388600 4 true) 26 := one (pin g8388600 4 true) 14 false 24 0 8200 (by decide +kernel) (by decide +kernel) h_1
  exact arms g8388600 4 30 27 26 lo h_0 (by decide)
private theorem a8388600_5 : ∀ k, Pays (ev g8388600) 5 k → 30 ≤ k := by
  have lo : Bound (pin g8388600 5 false) 27 := (rel (pin g8388600 5 false) g8386552 p6 27 (by decide +kernel) (v8386552_27 K))
  let f_0 := pin (pin g8388600 5 true) 13 false
  let f_1 := pin f_0 15 false
  let f_2 := pin f_1 16 false
  let f_3 := pin f_2 20 false
  have z : Bound f_3 22 := (rel f_3 g1027068 p22 22 (by decide +kernel) (v1027068_22 K))
  have h_3 : Bound f_2 23 := one f_2 20 false 21 0 16392 (by decide +kernel) (by decide +kernel) z
  have h_2 : Bound f_1 24 := one f_1 16 false 22 0 16392 (by decide +kernel) (by decide +kernel) h_3
  have h_1 : Bound f_0 25 := one f_0 15 false 23 0 16392 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g8388600 5 true) 26 := one (pin g8388600 5 true) 13 false 24 0 16392 (by decide +kernel) (by decide +kernel) h_1
  exact arms g8388600 5 30 27 26 lo h_0 (by decide)
private theorem a8388600_6 : ∀ k, Pays (ev g8388600) 6 k → 30 ≤ k := by
  have lo : Bound (pin g8388600 6 false) 27 := (rel (pin g8388600 6 false) g8386552 p4 27 (by decide +kernel) (v8386552_27 K))
  let f_0 := pin (pin g8388600 6 true) 14 false
  let f_1 := pin f_0 16 false
  let f_2 := pin f_1 17 false
  let f_3 := pin f_2 21 false
  have z : Bound f_3 22 := (rel f_3 g1027068 p18 22 (by decide +kernel) (v1027068_22 K))
  have h_3 : Bound f_2 23 := one f_2 21 false 21 0 8200 (by decide +kernel) (by decide +kernel) z
  have h_2 : Bound f_1 24 := one f_1 17 false 22 0 8200 (by decide +kernel) (by decide +kernel) h_3
  have h_1 : Bound f_0 25 := one f_0 16 false 23 0 8200 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g8388600 6 true) 26 := one (pin g8388600 6 true) 14 false 24 0 8200 (by decide +kernel) (by decide +kernel) h_1
  exact arms g8388600 6 30 27 26 lo h_0 (by decide)
private theorem a8388600_7 : ∀ k, Pays (ev g8388600) 7 k → 30 ≤ k := by
  have lo : Bound (pin g8388600 7 false) 27 := (rel (pin g8388600 7 false) g8386552 p1 27 (by decide +kernel) (v8386552_27 K))
  let f_0 := pin (pin g8388600 7 true) 15 false
  let f_1 := pin f_0 17 false
  let f_2 := pin f_1 18 false
  let f_3 := pin f_2 22 false
  have z : Bound f_3 22 := (rel f_3 g1027068 p17 22 (by decide +kernel) (v1027068_22 K))
  have h_3 : Bound f_2 23 := one f_2 22 false 21 0 8200 (by decide +kernel) (by decide +kernel) z
  have h_2 : Bound f_1 24 := one f_1 18 false 22 0 8200 (by decide +kernel) (by decide +kernel) h_3
  have h_1 : Bound f_0 25 := one f_0 17 false 23 0 8200 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g8388600 7 true) 26 := one (pin g8388600 7 true) 15 false 24 0 8200 (by decide +kernel) (by decide +kernel) h_1
  exact arms g8388600 7 30 27 26 lo h_0 (by decide)
private theorem a8388600_8 : ∀ k, Pays (ev g8388600) 8 k → 30 ≤ k := by
  have lo : Bound (pin g8388600 8 false) 27 := (rel (pin g8388600 8 false) g8384504 p4 27 (by decide +kernel) (v8384504_27 K))
  let f_0 := pin (pin g8388600 8 true) 16 false
  let f_1 := pin f_0 18 false
  let f_2 := pin f_1 19 false
  have z : Bound f_2 23 := (rel f_2 g3123709 p66 23 (by decide +kernel) (v3123709_23 K))
  have h_2 : Bound f_1 24 := one f_1 19 false 22 0 8200 (by decide +kernel) (by decide +kernel) z
  have h_1 : Bound f_0 25 := one f_0 18 false 23 0 8200 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g8388600 8 true) 26 := one (pin g8388600 8 true) 16 false 24 0 8200 (by decide +kernel) (by decide +kernel) h_1
  exact arms g8388600 8 30 27 26 lo h_0 (by decide)
private theorem a8388600_9 : ∀ k, Pays (ev g8388600) 9 k → 30 ≤ k := by
  have lo : Bound (pin g8388600 9 false) 27 := (rel (pin g8388600 9 false) g8387576 p1 27 (by decide +kernel) (v8387576_27 K))
  let f_0 := pin (pin g8388600 9 true) 17 false
  let f_1 := pin f_0 19 false
  let f_2 := pin f_1 20 false
  have z : Bound f_2 23 := (rel f_2 g4979704 p1 23 (by decide +kernel) (v4979704_23 K))
  have h_2 : Bound f_1 24 := one f_1 20 false 22 0 8200 (by decide +kernel) (by decide +kernel) z
  have h_1 : Bound f_0 25 := one f_0 19 false 23 0 8200 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g8388600 9 true) 26 := one (pin g8388600 9 true) 17 false 24 0 8200 (by decide +kernel) (by decide +kernel) h_1
  exact arms g8388600 9 30 27 26 lo h_0 (by decide)
private theorem a8388600_10 : ∀ k, Pays (ev g8388600) 10 k → 30 ≤ k := by
  have lo : Bound (pin g8388600 10 false) 27 := (rel (pin g8388600 10 false) g8387576 p0 27 (by decide +kernel) (v8387576_27 K))
  let f_0 := pin (pin g8388600 10 true) 18 false
  let f_1 := pin f_0 20 false
  let f_2 := pin f_1 21 false
  have z : Bound f_2 23 := (rel f_2 g4979704 p0 23 (by decide +kernel) (v4979704_23 K))
  have h_2 : Bound f_1 24 := one f_1 21 false 22 0 8200 (by decide +kernel) (by decide +kernel) z
  have h_1 : Bound f_0 25 := one f_0 20 false 23 0 8200 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g8388600 10 true) 26 := one (pin g8388600 10 true) 18 false 24 0 8200 (by decide +kernel) (by decide +kernel) h_1
  exact arms g8388600 10 30 27 26 lo h_0 (by decide)
private theorem a8388600_11 : ∀ k, Pays (ev g8388600) 11 k → 30 ≤ k := by
  have lo : Bound (pin g8388600 11 false) 27 := (rel (pin g8388600 11 false) g8386552 p0 27 (by decide +kernel) (v8386552_27 K))
  let f_0 := pin (pin g8388600 11 true) 13 false
  let f_1 := pin f_0 19 false
  let f_2 := pin f_1 21 false
  let f_3 := pin f_2 22 false
  have z : Bound f_3 22 := (rel f_3 g1027068 p16 22 (by decide +kernel) (v1027068_22 K))
  have h_3 : Bound f_2 23 := one f_2 22 false 21 0 16392 (by decide +kernel) (by decide +kernel) z
  have h_2 : Bound f_1 24 := one f_1 21 false 22 0 16392 (by decide +kernel) (by decide +kernel) h_3
  have h_1 : Bound f_0 25 := one f_0 19 false 23 0 16392 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g8388600 11 true) 26 := one (pin g8388600 11 true) 13 false 24 0 16392 (by decide +kernel) (by decide +kernel) h_1
  exact arms g8388600 11 30 27 26 lo h_0 (by decide)
private theorem a8388600_12 : ∀ k, Pays (ev g8388600) 12 k → 30 ≤ k := by
  have lo : Bound (pin g8388600 12 false) 27 := (rel (pin g8388600 12 false) g8384504 p0 27 (by decide +kernel) (v8384504_27 K))
  let f_0 := pin (pin g8388600 12 true) 14 false
  let f_1 := pin f_0 20 false
  let f_2 := pin f_1 22 false
  have z : Bound f_2 23 := (rel f_2 g3123709 p64 23 (by decide +kernel) (v3123709_23 K))
  have h_2 : Bound f_1 24 := one f_1 22 false 22 0 8200 (by decide +kernel) (by decide +kernel) z
  have h_1 : Bound f_0 25 := one f_0 20 false 23 0 8200 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g8388600 12 true) 26 := one (pin g8388600 12 true) 14 false 24 0 8200 (by decide +kernel) (by decide +kernel) h_1
  exact arms g8388600 12 30 27 26 lo h_0 (by decide)
private theorem a8388600_13 : ∀ k, Pays (ev g8388600) 13 k → 30 ≤ k := by
  have lo : Bound (pin g8388600 13 false) 27 := (rel (pin g8388600 13 false) g6290428 p21 27 (by decide +kernel) (v6290428_27 K))
  let f_0 := pin (pin g8388600 13 true) 3 false
  let f_1 := pin f_0 5 false
  let f_2 := pin f_1 11 false
  have z : Bound f_2 23 := (rel f_2 g6286072 p21 23 (by decide +kernel) (v6286072_23 K))
  have h_2 : Bound f_1 24 := one f_1 11 false 22 0 16400 (by decide +kernel) (by decide +kernel) z
  have h_1 : Bound f_0 25 := one f_0 5 false 23 0 16400 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g8388600 13 true) 26 := one (pin g8388600 13 true) 3 false 24 0 16400 (by decide +kernel) (by decide +kernel) h_1
  exact arms g8388600 13 30 27 26 lo h_0 (by decide)
private theorem a8388600_14 : ∀ k, Pays (ev g8388600) 14 k → 30 ≤ k := by
  have lo : Bound (pin g8388600 14 false) 27 := (rel (pin g8388600 14 false) g7338493 p64 27 (by decide +kernel) (v7338493_27 K))
  let f_0 := pin (pin g8388600 14 true) 3 false
  let f_1 := pin f_0 4 false
  let f_2 := pin f_1 6 false
  let f_3 := pin f_2 12 false
  have z : Bound f_3 22 := (rel f_3 g7334136 p64 22 (by decide +kernel) (v7334136_22 K))
  have h_3 : Bound f_2 23 := one f_2 12 false 21 0 8224 (by decide +kernel) (by decide +kernel) z
  have h_2 : Bound f_1 24 := one f_1 6 false 22 0 8224 (by decide +kernel) (by decide +kernel) h_3
  have h_1 : Bound f_0 25 := one f_0 4 false 23 0 8224 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g8388600 14 true) 26 := one (pin g8388600 14 true) 3 false 24 0 8224 (by decide +kernel) (by decide +kernel) h_1
  exact arms g8388600 14 30 27 26 lo h_0 (by decide)
private theorem a8388600_15 : ∀ k, Pays (ev g8388600) 15 k → 30 ≤ k := by
  have lo : Bound (pin g8388600 15 false) 27 := (rel (pin g8388600 15 false) g6290428 p20 27 (by decide +kernel) (v6290428_27 K))
  let f_0 := pin (pin g8388600 15 true) 4 false
  let f_1 := pin f_0 5 false
  let f_2 := pin f_1 7 false
  have z : Bound f_2 23 := (rel f_2 g6286072 p20 23 (by decide +kernel) (v6286072_23 K))
  have h_2 : Bound f_1 24 := one f_1 7 false 22 0 8200 (by decide +kernel) (by decide +kernel) z
  have h_1 : Bound f_0 25 := one f_0 5 false 23 0 8200 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g8388600 15 true) 26 := one (pin g8388600 15 true) 4 false 24 0 8200 (by decide +kernel) (by decide +kernel) h_1
  exact arms g8388600 15 30 27 26 lo h_0 (by decide)
private theorem a8388600_16 : ∀ k, Pays (ev g8388600) 16 k → 30 ≤ k := by
  have lo : Bound (pin g8388600 16 false) 27 := (rel (pin g8388600 16 false) g4194296 p4 27 (by decide +kernel) (v4194296_27 K))
  let f_0 := pin (pin g8388600 16 true) 5 false
  let f_1 := pin f_0 6 false
  let f_2 := pin f_1 8 false
  have z : Bound f_2 23 := (rel f_2 g4188024 p4 23 (by decide +kernel) (v4188024_23 K))
  have h_2 : Bound f_1 24 := one f_1 8 false 22 0 8200 (by decide +kernel) (by decide +kernel) z
  have h_1 : Bound f_0 25 := one f_0 6 false 23 0 8200 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g8388600 16 true) 26 := one (pin g8388600 16 true) 5 false 24 0 8200 (by decide +kernel) (by decide +kernel) h_1
  exact arms g8388600 16 30 27 26 lo h_0 (by decide)
private theorem a8388600_17 : ∀ k, Pays (ev g8388600) 17 k → 30 ≤ k := by
  have lo : Bound (pin g8388600 17 false) 27 := (rel (pin g8388600 17 false) g6290428 p17 27 (by decide +kernel) (v6290428_27 K))
  let f_0 := pin (pin g8388600 17 true) 6 false
  let f_1 := pin f_0 7 false
  let f_2 := pin f_1 9 false
  have z : Bound f_2 23 := (rel f_2 g6286072 p17 23 (by decide +kernel) (v6286072_23 K))
  have h_2 : Bound f_1 24 := one f_1 9 false 22 0 8200 (by decide +kernel) (by decide +kernel) z
  have h_1 : Bound f_0 25 := one f_0 7 false 23 0 8200 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g8388600 17 true) 26 := one (pin g8388600 17 true) 6 false 24 0 8200 (by decide +kernel) (by decide +kernel) h_1
  exact arms g8388600 17 30 27 26 lo h_0 (by decide)
private theorem a8388600_18 : ∀ k, Pays (ev g8388600) 18 k → 30 ≤ k := by
  have lo : Bound (pin g8388600 18 false) 27 := (rel (pin g8388600 18 false) g7338493 p67 27 (by decide +kernel) (v7338493_27 K))
  let f_0 := pin (pin g8388600 18 true) 3 false
  let f_1 := pin f_0 7 false
  let f_2 := pin f_1 8 false
  let f_3 := pin f_2 10 false
  have z : Bound f_3 22 := (rel f_3 g7334136 p67 22 (by decide +kernel) (v7334136_22 K))
  have h_3 : Bound f_2 23 := one f_2 10 false 21 0 16400 (by decide +kernel) (by decide +kernel) z
  have h_2 : Bound f_1 24 := one f_1 8 false 22 0 16400 (by decide +kernel) (by decide +kernel) h_3
  have h_1 : Bound f_0 25 := one f_0 7 false 23 0 16400 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g8388600 18 true) 26 := one (pin g8388600 18 true) 3 false 24 0 16400 (by decide +kernel) (by decide +kernel) h_1
  exact arms g8388600 18 30 27 26 lo h_0 (by decide)
private theorem a8388600_19 : ∀ k, Pays (ev g8388600) 19 k → 30 ≤ k := by
  have lo : Bound (pin g8388600 19 false) 27 := (rel (pin g8388600 19 false) g7338493 p66 27 (by decide +kernel) (v7338493_27 K))
  let f_0 := pin (pin g8388600 19 true) 4 false
  let f_1 := pin f_0 8 false
  let f_2 := pin f_1 9 false
  let f_3 := pin f_2 11 false
  have z : Bound f_3 22 := (rel f_3 g7334136 p66 22 (by decide +kernel) (v7334136_22 K))
  have h_3 : Bound f_2 23 := one f_2 11 false 21 0 8200 (by decide +kernel) (by decide +kernel) z
  have h_2 : Bound f_1 24 := one f_1 9 false 22 0 8200 (by decide +kernel) (by decide +kernel) h_3
  have h_1 : Bound f_0 25 := one f_0 8 false 23 0 8200 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g8388600 19 true) 26 := one (pin g8388600 19 true) 4 false 24 0 8200 (by decide +kernel) (by decide +kernel) h_1
  exact arms g8388600 19 30 27 26 lo h_0 (by decide)
private theorem a8388600_20 : ∀ k, Pays (ev g8388600) 20 k → 30 ≤ k := by
  have lo : Bound (pin g8388600 20 false) 27 := (rel (pin g8388600 20 false) g7338493 p68 27 (by decide +kernel) (v7338493_27 K))
  let f_0 := pin (pin g8388600 20 true) 5 false
  let f_1 := pin f_0 9 false
  let f_2 := pin f_1 10 false
  let f_3 := pin f_2 12 false
  have z : Bound f_3 22 := (rel f_3 g7334136 p68 22 (by decide +kernel) (v7334136_22 K))
  have h_3 : Bound f_2 23 := one f_2 12 false 21 0 8200 (by decide +kernel) (by decide +kernel) z
  have h_2 : Bound f_1 24 := one f_1 10 false 22 0 8200 (by decide +kernel) (by decide +kernel) h_3
  have h_1 : Bound f_0 25 := one f_0 9 false 23 0 8200 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g8388600 20 true) 26 := one (pin g8388600 20 true) 5 false 24 0 8200 (by decide +kernel) (by decide +kernel) h_1
  exact arms g8388600 20 30 27 26 lo h_0 (by decide)
private theorem a8388600_21 : ∀ k, Pays (ev g8388600) 21 k → 30 ≤ k := by
  have lo : Bound (pin g8388600 21 false) 27 := (rel (pin g8388600 21 false) g6290428 p16 27 (by decide +kernel) (v6290428_27 K))
  let f_0 := pin (pin g8388600 21 true) 6 false
  let f_1 := pin f_0 10 false
  let f_2 := pin f_1 11 false
  have z : Bound f_2 23 := (rel f_2 g6286072 p16 23 (by decide +kernel) (v6286072_23 K))
  have h_2 : Bound f_1 24 := one f_1 11 false 22 0 8200 (by decide +kernel) (by decide +kernel) z
  have h_1 : Bound f_0 25 := one f_0 10 false 23 0 8200 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g8388600 21 true) 26 := one (pin g8388600 21 true) 6 false 24 0 8200 (by decide +kernel) (by decide +kernel) h_1
  exact arms g8388600 21 30 27 26 lo h_0 (by decide)
private theorem a8388600_22 : ∀ k, Pays (ev g8388600) 22 k → 30 ≤ k := by
  have lo : Bound (pin g8388600 22 false) 27 := (rel (pin g8388600 22 false) g4194296 p0 27 (by decide +kernel) (v4194296_27 K))
  let f_0 := pin (pin g8388600 22 true) 7 false
  let f_1 := pin f_0 11 false
  let f_2 := pin f_1 12 false
  have z : Bound f_2 23 := (rel f_2 g4188024 p0 23 (by decide +kernel) (v4188024_23 K))
  have h_2 : Bound f_1 24 := one f_1 12 false 22 0 8200 (by decide +kernel) (by decide +kernel) z
  have h_1 : Bound f_0 25 := one f_0 11 false 23 0 8200 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g8388600 22 true) 26 := one (pin g8388600 22 true) 7 false 24 0 8200 (by decide +kernel) (by decide +kernel) h_1
  exact arms g8388600 22 30 27 26 lo h_0 (by decide)
private theorem v8388600_30 : Bound g8388600 30 := by
  refine fan _ _ ⟨3,depOf _ 3 8192 (by decide +kernel)⟩ ?_ (K.n8388600) ?_
  · intro p dep b
    fin_cases p
    · exact False.elim ((by decide +kernel : (0 : V) ∉ raw g8388600) (active _ _ dep))
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g8388600) (active _ _ dep))
    · exact False.elim ((by decide +kernel : (2 : V) ∉ raw g8388600) (active _ _ dep))
    · exact ncOf _ 3 b 16400 (by cases b <;> decide +kernel)
    · exact ncOf _ 4 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 5 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 6 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 7 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 8 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 9 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 10 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 11 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 12 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 13 b 16392 (by cases b <;> decide +kernel)
    · exact ncOf _ 14 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 15 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 16 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 17 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 18 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 19 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 20 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 21 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 22 b 8200 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (23 : V) ∉ raw g8388600) (active _ _ dep))
  · intro p mem
    fin_cases p
    · exact False.elim ((by decide +kernel : (0 : V) ∉ raw g8388600) mem)
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g8388600) mem)
    · exact False.elim ((by decide +kernel : (2 : V) ∉ raw g8388600) mem)
    · exact a8388600_3 K
    · exact a8388600_4 K
    · exact a8388600_5 K
    · exact a8388600_6 K
    · exact a8388600_7 K
    · exact a8388600_8 K
    · exact a8388600_9 K
    · exact a8388600_10 K
    · exact a8388600_11 K
    · exact a8388600_12 K
    · exact a8388600_13 K
    · exact a8388600_14 K
    · exact a8388600_15 K
    · exact a8388600_16 K
    · exact a8388600_17 K
    · exact a8388600_18 K
    · exact a8388600_19 K
    · exact a8388600_20 K
    · exact a8388600_21 K
    · exact a8388600_22 K
    · exact False.elim ((by decide +kernel : (23 : V) ∉ raw g8388600) mem)
private theorem a12517373t29_0 : ∀ k, Pays (ev g12517373) 0 k → 29 ≤ k := by
  have lo : Bound (pin g12517373 0 false) 27 := (rel (pin g12517373 0 false) g12516349 p17 27 (by decide +kernel) (v12516349_27 K))
  have hi : Bound (pin g12517373 0 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 0 29 27 0 lo hi (by decide)
private theorem a12517373t29_2 : ∀ k, Pays (ev g12517373) 2 k → 29 ≤ k := by
  have lo : Bound (pin g12517373 2 false) 27 := (rel (pin g12517373 2 false) g12516349 p16 27 (by decide +kernel) (v12516349_27 K))
  have hi : Bound (pin g12517373 2 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 2 29 27 0 lo hi (by decide)
private theorem a12517373t29_3 : ∀ k, Pays (ev g12517373) 3 k → 29 ≤ k := by
  have lo : Bound (pin g12517373 3 false) 27 := (rel (pin g12517373 3 false) g12516349 p3 27 (by decide +kernel) (v12516349_27 K))
  have hi : Bound (pin g12517373 3 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 3 29 27 0 lo hi (by decide)
private theorem a12517373t29_4 : ∀ k, Pays (ev g12517373) 4 k → 29 ≤ k := by
  have lo : Bound (pin g12517373 4 false) 27 := (rel (pin g12517373 4 false) g12516349 p2 27 (by decide +kernel) (v12516349_27 K))
  have hi : Bound (pin g12517373 4 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 4 29 27 0 lo hi (by decide)
private theorem a12517373t29_5 : ∀ k, Pays (ev g12517373) 5 k → 29 ≤ k := by
  have lo : Bound (pin g12517373 5 false) 27 := (rel (pin g12517373 5 false) g12513277 p14 27 (by decide +kernel) (v12513277_27 K))
  have hi : Bound (pin g12517373 5 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 5 29 27 0 lo hi (by decide)
private theorem a12517373t29_6 : ∀ k, Pays (ev g12517373) 6 k → 29 ≤ k := by
  have lo : Bound (pin g12517373 6 false) 27 := (rel (pin g12517373 6 false) g12513277 p12 27 (by decide +kernel) (v12513277_27 K))
  have hi : Bound (pin g12517373 6 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 6 29 27 0 lo hi (by decide)
private theorem a12517373t29_7 : ∀ k, Pays (ev g12517373) 7 k → 29 ≤ k := by
  have lo : Bound (pin g12517373 7 false) 27 := (rel (pin g12517373 7 false) g12513277 p9 27 (by decide +kernel) (v12513277_27 K))
  have hi : Bound (pin g12517373 7 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 7 29 27 0 lo hi (by decide)
private theorem a12517373t29_8 : ∀ k, Pays (ev g12517373) 8 k → 29 ≤ k := by
  have lo : Bound (pin g12517373 8 false) 27 := (rel (pin g12517373 8 false) g12513277 p4 27 (by decide +kernel) (v12513277_27 K))
  have hi : Bound (pin g12517373 8 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 8 29 27 0 lo hi (by decide)
private theorem a12517373t29_9 : ∀ k, Pays (ev g12517373) 9 k → 29 ≤ k := by
  have lo : Bound (pin g12517373 9 false) 27 := (rel (pin g12517373 9 false) g12516349 p1 27 (by decide +kernel) (v12516349_27 K))
  have hi : Bound (pin g12517373 9 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 9 29 27 0 lo hi (by decide)
private theorem a12517373t29_10 : ∀ k, Pays (ev g12517373) 10 k → 29 ≤ k := by
  have lo : Bound (pin g12517373 10 false) 27 := (rel (pin g12517373 10 false) g12516349 p0 27 (by decide +kernel) (v12516349_27 K))
  have hi : Bound (pin g12517373 10 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 10 29 27 0 lo hi (by decide)
private theorem a12517373t29_11 : ∀ k, Pays (ev g12517373) 11 k → 29 ≤ k := by
  have lo : Bound (pin g12517373 11 false) 27 := (rel (pin g12517373 11 false) g12513277 p8 27 (by decide +kernel) (v12513277_27 K))
  have hi : Bound (pin g12517373 11 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 11 29 27 0 lo hi (by decide)
private theorem a12517373t29_12 : ∀ k, Pays (ev g12517373) 12 k → 29 ≤ k := by
  have lo : Bound (pin g12517373 12 false) 27 := (rel (pin g12517373 12 false) g12513277 p0 27 (by decide +kernel) (v12513277_27 K))
  have hi : Bound (pin g12517373 12 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 12 29 27 0 lo hi (by decide)
private theorem a12517373t29_13 : ∀ k, Pays (ev g12517373) 13 k → 29 ≤ k := by
  have lo : Bound (pin g12517373 13 false) 27 := (rel (pin g12517373 13 false) g4128765 p11 27 (by decide +kernel) (v4128765_27 K))
  have hi : Bound (pin g12517373 13 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 13 29 27 0 lo hi (by decide)
private theorem a12517373t29_14 : ∀ k, Pays (ev g12517373) 14 k → 29 ≤ k := by
  have lo : Bound (pin g12517373 14 false) 27 := (rel (pin g12517373 14 false) g4128765 p40 27 (by decide +kernel) (v4128765_27 K))
  have hi : Bound (pin g12517373 14 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 14 29 27 0 lo hi (by decide)
private theorem a12517373t29_15 : ∀ k, Pays (ev g12517373) 15 k → 29 ≤ k := by
  have lo : Bound (pin g12517373 15 false) 27 := (rel (pin g12517373 15 false) g4128765 p10 27 (by decide +kernel) (v4128765_27 K))
  have hi : Bound (pin g12517373 15 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 15 29 27 0 lo hi (by decide)
private theorem a12517373t29_17 : ∀ k, Pays (ev g12517373) 17 k → 29 ≤ k := by
  have lo : Bound (pin g12517373 17 false) 27 := (rel (pin g12517373 17 false) g4128765 p9 27 (by decide +kernel) (v4128765_27 K))
  have hi : Bound (pin g12517373 17 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 17 29 27 0 lo hi (by decide)
private theorem a12517373t29_18 : ∀ k, Pays (ev g12517373) 18 k → 29 ≤ k := by
  have lo : Bound (pin g12517373 18 false) 27 := (rel (pin g12517373 18 false) g4128765 p42 27 (by decide +kernel) (v4128765_27 K))
  have hi : Bound (pin g12517373 18 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 18 29 27 0 lo hi (by decide)
private theorem a12517373t29_19 : ∀ k, Pays (ev g12517373) 19 k → 29 ≤ k := by
  have lo : Bound (pin g12517373 19 false) 27 := (rel (pin g12517373 19 false) g4128765 p43 27 (by decide +kernel) (v4128765_27 K))
  have hi : Bound (pin g12517373 19 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 19 29 27 0 lo hi (by decide)
private theorem a12517373t29_20 : ∀ k, Pays (ev g12517373) 20 k → 29 ≤ k := by
  have lo : Bound (pin g12517373 20 false) 27 := (rel (pin g12517373 20 false) g4128765 p44 27 (by decide +kernel) (v4128765_27 K))
  have hi : Bound (pin g12517373 20 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 20 29 27 0 lo hi (by decide)
private theorem a12517373t29_21 : ∀ k, Pays (ev g12517373) 21 k → 29 ≤ k := by
  have lo : Bound (pin g12517373 21 false) 27 := (rel (pin g12517373 21 false) g4128765 p8 27 (by decide +kernel) (v4128765_27 K))
  have hi : Bound (pin g12517373 21 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 21 29 27 0 lo hi (by decide)
private theorem a12517373t29_23 : ∀ k, Pays (ev g12517373) 23 k → 29 ≤ k := by
  have lo : Bound (pin g12517373 23 false) 27 := (rel (pin g12517373 23 false) g4128765 p0 27 (by decide +kernel) (v4128765_27 K))
  have hi : Bound (pin g12517373 23 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 23 29 27 0 lo hi (by decide)
private theorem v12517373_29 : Bound g12517373 29 := by
  refine fan _ _ ⟨0,depOf _ 0 32768 (by decide +kernel)⟩ ?_ (K.n12517373) ?_
  · intro p dep b
    fin_cases p
    · exact ncOf _ 0 b 8196 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g12517373) (active _ _ dep))
    · exact ncOf _ 2 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 3 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 4 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 5 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 6 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 7 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 8 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 9 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 10 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 11 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 12 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 13 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 14 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 15 b 2097153 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (16 : V) ∉ raw g12517373) (active _ _ dep))
    · exact ncOf _ 17 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 18 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 19 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 20 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 21 b 32769 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (22 : V) ∉ raw g12517373) (active _ _ dep))
    · exact ncOf _ 23 b 32769 (by cases b <;> decide +kernel)
  · intro p mem
    fin_cases p
    · exact a12517373t29_0 K
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g12517373) mem)
    · exact a12517373t29_2 K
    · exact a12517373t29_3 K
    · exact a12517373t29_4 K
    · exact a12517373t29_5 K
    · exact a12517373t29_6 K
    · exact a12517373t29_7 K
    · exact a12517373t29_8 K
    · exact a12517373t29_9 K
    · exact a12517373t29_10 K
    · exact a12517373t29_11 K
    · exact a12517373t29_12 K
    · exact a12517373t29_13 K
    · exact a12517373t29_14 K
    · exact a12517373t29_15 K
    · exact False.elim ((by decide +kernel : (16 : V) ∉ raw g12517373) mem)
    · exact a12517373t29_17 K
    · exact a12517373t29_18 K
    · exact a12517373t29_19 K
    · exact a12517373t29_20 K
    · exact a12517373t29_21 K
    · exact False.elim ((by decide +kernel : (22 : V) ∉ raw g12517373) mem)
    · exact a12517373t29_23 K
private theorem v16772087_29 : Bound g16772087 29 := by
  have lo : Bound (pin g16772087 0 false) 28 := (rel (pin g16772087 0 false) g16772078 p45 28 (by decide +kernel) (v16772078_28 K))
  exact one g16772087 0 false 27 32768 65538 (by decide +kernel) (by decide +kernel) lo
private theorem v16772093_29 : Bound g16772093 29 := by
  have lo : Bound (pin g16772093 0 false) 28 := (rel (pin g16772093 0 false) g16772085 p40 28 (by decide +kernel) (v16772085_28 K))
  exact one g16772093 0 false 27 32768 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v16772861_29 : Bound g16772861 29 := by
  have lo : Bound (pin g16772861 3 false) 28 := (rel (pin g16772861 3 false) g16771837 p3 28 (by decide +kernel) (v16771837_28 K))
  exact one g16772861 3 false 27 8192 32769 (by decide +kernel) (by decide +kernel) lo
private theorem v16770047_29 : Bound g16770047 29 := by
  have lo : Bound (pin g16770047 0 false) 28 := (rel (pin g16770047 0 false) g16769535 p21 28 (by decide +kernel) (v16769535_28 K))
  exact one g16770047 0 false 27 32768 65538 (by decide +kernel) (by decide +kernel) lo
private theorem v8386555_29 : Bound g8386555 29 := by
  have lo : Bound (pin g8386555 0 false) 28 := (rel (pin g8386555 0 false) g8386554 p0 28 (by decide +kernel) (v8386554_28 K))
  exact one g8386555 0 false 27 32768 65538 (by decide +kernel) (by decide +kernel) lo
private theorem v8384507_29 : Bound g8384507 29 := by
  have lo : Bound (pin g8384507 0 false) 28 := (rel (pin g8384507 0 false) g8384506 p0 28 (by decide +kernel) (v8384506_28 K))
  exact one g8384507 0 false 27 32768 65538 (by decide +kernel) (by decide +kernel) lo
private theorem v12577791_29 : Bound g12577791 29 := by
  have lo : Bound (pin g12577791 0 false) 28 := (rel (pin g12577791 0 false) g12577783 p40 28 (by decide +kernel) (v12577783_28 K))
  exact one g12577791 0 false 27 32768 65538 (by decide +kernel) (by decide +kernel) lo
private theorem v12581885_29 : Bound g12581885 29 := by
  have lo : Bound (pin g12581885 0 false) 28 := (rel (pin g12581885 0 false) g12581373 p21 28 (by decide +kernel) (v12581373_28 K))
  exact one g12581885 0 false 27 32768 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v12582653_29 : Bound g12582653 29 := by
  have lo : Bound (pin g12582653 0 false) 28 := (rel (pin g12582653 0 false) g12581629 p49 28 (by decide +kernel) (v12581629_28 K))
  exact one g12582653 0 false 27 32768 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v12578813_29 : Bound g12578813 29 := by
  have lo : Bound (pin g12578813 0 false) 28 := (rel (pin g12578813 0 false) g12577789 p65 28 (by decide +kernel) (v12577789_28 K))
  exact one g12578813 0 false 27 32768 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v4194301_29 : Bound g4194301 29 := by
  have lo : Bound (pin g4194301 0 false) 28 := (rel (pin g4194301 0 false) g4194297 p1 28 (by decide +kernel) (v4194297_28 K))
  exact one g4194301 0 false 27 32768 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v16775677_30 : Bound g16775677 30 := by
  have lo : Bound (pin g16775677 5 false) 29 := (rel (pin g16775677 5 false) g16771581 p14 29 (by decide +kernel) (v16771581_29 K))
  exact one g16775677 5 false 28 8192 32769 (by decide +kernel) (by decide +kernel) lo
private theorem v12578559_30 : Bound g12578559 30 := by
  have lo : Bound (pin g12578559 1 false) 28 := (rel (pin g12578559 1 false) g12578557 p0 28 (by decide +kernel) (v12578557_28 K))
  let f_0 := pin (pin g12578559 1 true) 16 false
  have z : Bound f_0 27 := (rel f_0 g12513021 p0 27 (by decide +kernel) (v12513021_27 K))
  have h_0 : Bound (pin g12578559 1 true) 28 := one (pin g12578559 1 true) 16 false 26 0 32769 (by decide +kernel) (by decide +kernel) z
  apply two g12578559 1 28 65536 32769 (by decide +kernel) (by decide +kernel)
  intro b
  cases b
  · exact lo
  · exact h_0
private theorem v8388602_30 : Bound g8388602 30 := by
  have lo : Bound (pin g8388602 1 false) 28 := (rel (pin g8388602 1 false) g8388600 p0 28 (by decide +kernel) (v8388600_28 K))
  let f_0 := pin (pin g8388602 1 true) 16 false
  let f_1 := pin f_0 22 false
  have z : Bound f_1 26 := (rel f_1 g4128760 p0 26 (by decide +kernel) (v4128760_26 K))
  have h_1 : Bound f_0 27 := one f_0 22 false 25 0 8200 (by decide +kernel) (by decide +kernel) z
  have h_0 : Bound (pin g8388602 1 true) 28 := one (pin g8388602 1 true) 16 false 26 0 8200 (by decide +kernel) (by decide +kernel) h_1
  apply two g8388602 1 28 65536 8200 (by decide +kernel) (by decide +kernel)
  intro b
  cases b
  · exact lo
  · exact h_0
private theorem a12517373t30_0 : ∀ k, Pays (ev g12517373) 0 k → 30 ≤ k := by
  have lo : Bound (pin g12517373 0 false) 28 := (rel (pin g12517373 0 false) g12516349 p17 28 (by decide +kernel) (v12516349_28 K))
  have hi : Bound (pin g12517373 0 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 0 30 28 0 lo hi (by decide)
private theorem a12517373t30_2 : ∀ k, Pays (ev g12517373) 2 k → 30 ≤ k := by
  have lo : Bound (pin g12517373 2 false) 28 := (rel (pin g12517373 2 false) g12516349 p16 28 (by decide +kernel) (v12516349_28 K))
  have hi : Bound (pin g12517373 2 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 2 30 28 0 lo hi (by decide)
private theorem a12517373t30_3 : ∀ k, Pays (ev g12517373) 3 k → 30 ≤ k := by
  have lo : Bound (pin g12517373 3 false) 28 := (rel (pin g12517373 3 false) g12516349 p3 28 (by decide +kernel) (v12516349_28 K))
  have hi : Bound (pin g12517373 3 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 3 30 28 0 lo hi (by decide)
private theorem a12517373t30_4 : ∀ k, Pays (ev g12517373) 4 k → 30 ≤ k := by
  have lo : Bound (pin g12517373 4 false) 28 := (rel (pin g12517373 4 false) g12516349 p2 28 (by decide +kernel) (v12516349_28 K))
  have hi : Bound (pin g12517373 4 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 4 30 28 0 lo hi (by decide)
private theorem a12517373t30_5 : ∀ k, Pays (ev g12517373) 5 k → 30 ≤ k := by
  have lo : Bound (pin g12517373 5 false) 28 := (rel (pin g12517373 5 false) g12513277 p14 28 (by decide +kernel) (v12513277_28 K))
  have hi : Bound (pin g12517373 5 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 5 30 28 0 lo hi (by decide)
private theorem a12517373t30_6 : ∀ k, Pays (ev g12517373) 6 k → 30 ≤ k := by
  have lo : Bound (pin g12517373 6 false) 28 := (rel (pin g12517373 6 false) g12513277 p12 28 (by decide +kernel) (v12513277_28 K))
  have hi : Bound (pin g12517373 6 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 6 30 28 0 lo hi (by decide)
private theorem a12517373t30_7 : ∀ k, Pays (ev g12517373) 7 k → 30 ≤ k := by
  have lo : Bound (pin g12517373 7 false) 28 := (rel (pin g12517373 7 false) g12513277 p9 28 (by decide +kernel) (v12513277_28 K))
  have hi : Bound (pin g12517373 7 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 7 30 28 0 lo hi (by decide)
private theorem a12517373t30_8 : ∀ k, Pays (ev g12517373) 8 k → 30 ≤ k := by
  have lo : Bound (pin g12517373 8 false) 28 := (rel (pin g12517373 8 false) g12513277 p4 28 (by decide +kernel) (v12513277_28 K))
  have hi : Bound (pin g12517373 8 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 8 30 28 0 lo hi (by decide)
private theorem a12517373t30_9 : ∀ k, Pays (ev g12517373) 9 k → 30 ≤ k := by
  have lo : Bound (pin g12517373 9 false) 28 := (rel (pin g12517373 9 false) g12516349 p1 28 (by decide +kernel) (v12516349_28 K))
  have hi : Bound (pin g12517373 9 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 9 30 28 0 lo hi (by decide)
private theorem a12517373t30_10 : ∀ k, Pays (ev g12517373) 10 k → 30 ≤ k := by
  have lo : Bound (pin g12517373 10 false) 28 := (rel (pin g12517373 10 false) g12516349 p0 28 (by decide +kernel) (v12516349_28 K))
  have hi : Bound (pin g12517373 10 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 10 30 28 0 lo hi (by decide)
private theorem a12517373t30_11 : ∀ k, Pays (ev g12517373) 11 k → 30 ≤ k := by
  have lo : Bound (pin g12517373 11 false) 28 := (rel (pin g12517373 11 false) g12513277 p8 28 (by decide +kernel) (v12513277_28 K))
  have hi : Bound (pin g12517373 11 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 11 30 28 0 lo hi (by decide)
private theorem a12517373t30_12 : ∀ k, Pays (ev g12517373) 12 k → 30 ≤ k := by
  have lo : Bound (pin g12517373 12 false) 28 := (rel (pin g12517373 12 false) g12513277 p0 28 (by decide +kernel) (v12513277_28 K))
  have hi : Bound (pin g12517373 12 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 12 30 28 0 lo hi (by decide)
private theorem a12517373t30_13 : ∀ k, Pays (ev g12517373) 13 k → 30 ≤ k := by
  have lo : Bound (pin g12517373 13 false) 28 := (rel (pin g12517373 13 false) g4128765 p11 28 (by decide +kernel) (v4128765_28 K))
  have hi : Bound (pin g12517373 13 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 13 30 28 0 lo hi (by decide)
private theorem a12517373t30_14 : ∀ k, Pays (ev g12517373) 14 k → 30 ≤ k := by
  have lo : Bound (pin g12517373 14 false) 28 := (rel (pin g12517373 14 false) g4128765 p40 28 (by decide +kernel) (v4128765_28 K))
  have hi : Bound (pin g12517373 14 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 14 30 28 0 lo hi (by decide)
private theorem a12517373t30_15 : ∀ k, Pays (ev g12517373) 15 k → 30 ≤ k := by
  have lo : Bound (pin g12517373 15 false) 28 := (rel (pin g12517373 15 false) g4128765 p10 28 (by decide +kernel) (v4128765_28 K))
  have hi : Bound (pin g12517373 15 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 15 30 28 0 lo hi (by decide)
private theorem a12517373t30_17 : ∀ k, Pays (ev g12517373) 17 k → 30 ≤ k := by
  have lo : Bound (pin g12517373 17 false) 28 := (rel (pin g12517373 17 false) g4128765 p9 28 (by decide +kernel) (v4128765_28 K))
  have hi : Bound (pin g12517373 17 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 17 30 28 0 lo hi (by decide)
private theorem a12517373t30_18 : ∀ k, Pays (ev g12517373) 18 k → 30 ≤ k := by
  have lo : Bound (pin g12517373 18 false) 28 := (rel (pin g12517373 18 false) g4128765 p42 28 (by decide +kernel) (v4128765_28 K))
  have hi : Bound (pin g12517373 18 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 18 30 28 0 lo hi (by decide)
private theorem a12517373t30_19 : ∀ k, Pays (ev g12517373) 19 k → 30 ≤ k := by
  have lo : Bound (pin g12517373 19 false) 28 := (rel (pin g12517373 19 false) g4128765 p43 28 (by decide +kernel) (v4128765_28 K))
  have hi : Bound (pin g12517373 19 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 19 30 28 0 lo hi (by decide)
private theorem a12517373t30_20 : ∀ k, Pays (ev g12517373) 20 k → 30 ≤ k := by
  have lo : Bound (pin g12517373 20 false) 28 := (rel (pin g12517373 20 false) g4128765 p44 28 (by decide +kernel) (v4128765_28 K))
  have hi : Bound (pin g12517373 20 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 20 30 28 0 lo hi (by decide)
private theorem a12517373t30_21 : ∀ k, Pays (ev g12517373) 21 k → 30 ≤ k := by
  have lo : Bound (pin g12517373 21 false) 28 := (rel (pin g12517373 21 false) g4128765 p8 28 (by decide +kernel) (v4128765_28 K))
  have hi : Bound (pin g12517373 21 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 21 30 28 0 lo hi (by decide)
private theorem a12517373t30_23 : ∀ k, Pays (ev g12517373) 23 k → 30 ≤ k := by
  have lo : Bound (pin g12517373 23 false) 28 := (rel (pin g12517373 23 false) g4128765 p0 28 (by decide +kernel) (v4128765_28 K))
  have hi : Bound (pin g12517373 23 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12517373 23 30 28 0 lo hi (by decide)
private theorem v12517373_30 : Bound g12517373 30 := by
  refine fan _ _ ⟨0,depOf _ 0 32768 (by decide +kernel)⟩ ?_ (K.n12517373) ?_
  · intro p dep b
    fin_cases p
    · exact ncOf _ 0 b 8196 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g12517373) (active _ _ dep))
    · exact ncOf _ 2 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 3 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 4 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 5 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 6 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 7 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 8 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 9 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 10 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 11 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 12 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 13 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 14 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 15 b 2097153 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (16 : V) ∉ raw g12517373) (active _ _ dep))
    · exact ncOf _ 17 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 18 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 19 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 20 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 21 b 32769 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (22 : V) ∉ raw g12517373) (active _ _ dep))
    · exact ncOf _ 23 b 32769 (by cases b <;> decide +kernel)
  · intro p mem
    fin_cases p
    · exact a12517373t30_0 K
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g12517373) mem)
    · exact a12517373t30_2 K
    · exact a12517373t30_3 K
    · exact a12517373t30_4 K
    · exact a12517373t30_5 K
    · exact a12517373t30_6 K
    · exact a12517373t30_7 K
    · exact a12517373t30_8 K
    · exact a12517373t30_9 K
    · exact a12517373t30_10 K
    · exact a12517373t30_11 K
    · exact a12517373t30_12 K
    · exact a12517373t30_13 K
    · exact a12517373t30_14 K
    · exact a12517373t30_15 K
    · exact False.elim ((by decide +kernel : (16 : V) ∉ raw g12517373) mem)
    · exact a12517373t30_17 K
    · exact a12517373t30_18 K
    · exact a12517373t30_19 K
    · exact a12517373t30_20 K
    · exact a12517373t30_21 K
    · exact False.elim ((by decide +kernel : (22 : V) ∉ raw g12517373) mem)
    · exact a12517373t30_23 K
private theorem v16775677_31 : Bound g16775677 31 := by
  have lo : Bound (pin g16775677 20 false) 30 := (rel (pin g16775677 20 false) g8388600 p44 30 (by decide +kernel) (v8388600_30 K))
  exact one g16775677 20 false 29 32 32769 (by decide +kernel) (by decide +kernel) lo
private theorem v16772095_30 : Bound g16772095 30 := by
  have lo : Bound (pin g16772095 0 false) 29 := (rel (pin g16772095 0 false) g16772087 p40 29 (by decide +kernel) (v16772087_29 K))
  exact one g16772095 0 false 28 32768 65538 (by decide +kernel) (by decide +kernel) lo
private theorem v16773117_30 : Bound g16773117 30 := by
  have lo : Bound (pin g16773117 0 false) 29 := (rel (pin g16773117 0 false) g16772093 p65 29 (by decide +kernel) (v16772093_29 K))
  exact one g16773117 0 false 28 32768 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v16772863_30 : Bound g16772863 30 := by
  have lo : Bound (pin g16772863 1 false) 29 := (rel (pin g16772863 1 false) g16772861 p0 29 (by decide +kernel) (v16772861_29 K))
  exact one g16772863 1 false 28 65536 32769 (by decide +kernel) (by decide +kernel) lo
private theorem v16771071_30 : Bound g16771071 30 := by
  have lo : Bound (pin g16771071 0 false) 29 := (rel (pin g16771071 0 false) g16770047 p21 29 (by decide +kernel) (v16770047_29 K))
  exact one g16771071 0 false 28 32768 65538 (by decide +kernel) (by decide +kernel) lo
private theorem v8386559_30 : Bound g8386559 30 := by
  have lo : Bound (pin g8386559 0 false) 29 := (rel (pin g8386559 0 false) g8386555 p3 29 (by decide +kernel) (v8386555_29 K))
  exact one g8386559 0 false 28 32768 65538 (by decide +kernel) (by decide +kernel) lo
private theorem v8384511_30 : Bound g8384511 30 := by
  have lo : Bound (pin g8384511 0 false) 29 := (rel (pin g8384511 0 false) g8384507 p1 29 (by decide +kernel) (v8384507_29 K))
  exact one g8384511 0 false 28 32768 65538 (by decide +kernel) (by decide +kernel) lo
private theorem v12578815_30 : Bound g12578815 30 := by
  have lo : Bound (pin g12578815 0 false) 29 := (rel (pin g12578815 0 false) g12577791 p65 29 (by decide +kernel) (v12577791_29 K))
  exact one g12578815 0 false 28 32768 65538 (by decide +kernel) (by decide +kernel) lo
private theorem v16776189_31 : Bound g16776189 31 := by
  have lo : Bound (pin g16776189 0 false) 30 := (rel (pin g16776189 0 false) g16775677 p19 30 (by decide +kernel) (v16775677_30 K))
  exact one g16776189 0 false 29 32768 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v12582655_31 : Bound g12582655 31 := by
  have lo : Bound (pin g12582655 7 false) 30 := (rel (pin g12582655 7 false) g12578559 p49 30 (by decide +kernel) (v12578559_30 K))
  exact one g12582655 7 false 29 32768 32769 (by decide +kernel) (by decide +kernel) lo
private theorem v8388603_31 : Bound g8388603 31 := by
  have lo : Bound (pin g8388603 0 false) 30 := (rel (pin g8388603 0 false) g8388602 p0 30 (by decide +kernel) (v8388602_30 K))
  exact one g8388603 0 false 29 32768 65538 (by decide +kernel) (by decide +kernel) lo
private theorem a12582909_0 : ∀ k, Pays (ev g12582909) 0 k → 31 ≤ k := by
  have lo : Bound (pin g12582909 0 false) 29 := (rel (pin g12582909 0 false) g12581885 p17 29 (by decide +kernel) (v12581885_29 K))
  have hi : Bound (pin g12582909 0 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12582909 0 31 29 0 lo hi (by decide)
private theorem a12582909_2 : ∀ k, Pays (ev g12582909) 2 k → 31 ≤ k := by
  have lo : Bound (pin g12582909 2 false) 29 := (rel (pin g12582909 2 false) g12581885 p16 29 (by decide +kernel) (v12581885_29 K))
  have hi : Bound (pin g12582909 2 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12582909 2 31 29 0 lo hi (by decide)
private theorem a12582909_3 : ∀ k, Pays (ev g12582909) 3 k → 31 ≤ k := by
  have lo : Bound (pin g12582909 3 false) 29 := (rel (pin g12582909 3 false) g12581885 p3 29 (by decide +kernel) (v12581885_29 K))
  have hi : Bound (pin g12582909 3 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12582909 3 31 29 0 lo hi (by decide)
private theorem a12582909_4 : ∀ k, Pays (ev g12582909) 4 k → 31 ≤ k := by
  have lo : Bound (pin g12582909 4 false) 29 := (rel (pin g12582909 4 false) g12581885 p2 29 (by decide +kernel) (v12581885_29 K))
  have hi : Bound (pin g12582909 4 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12582909 4 31 29 0 lo hi (by decide)
private theorem a12582909_5 : ∀ k, Pays (ev g12582909) 5 k → 31 ≤ k := by
  have lo : Bound (pin g12582909 5 false) 29 := (rel (pin g12582909 5 false) g12582653 p10 29 (by decide +kernel) (v12582653_29 K))
  have hi : Bound (pin g12582909 5 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12582909 5 31 29 0 lo hi (by decide)
private theorem a12582909_6 : ∀ k, Pays (ev g12582909) 6 k → 31 ≤ k := by
  have lo : Bound (pin g12582909 6 false) 29 := (rel (pin g12582909 6 false) g12582653 p8 29 (by decide +kernel) (v12582653_29 K))
  have hi : Bound (pin g12582909 6 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12582909 6 31 29 0 lo hi (by decide)
private theorem a12582909_7 : ∀ k, Pays (ev g12582909) 7 k → 31 ≤ k := by
  have lo : Bound (pin g12582909 7 false) 29 := (rel (pin g12582909 7 false) g12578813 p9 29 (by decide +kernel) (v12578813_29 K))
  have hi : Bound (pin g12582909 7 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12582909 7 31 29 0 lo hi (by decide)
private theorem a12582909_8 : ∀ k, Pays (ev g12582909) 8 k → 31 ≤ k := by
  have lo : Bound (pin g12582909 8 false) 29 := (rel (pin g12582909 8 false) g12582653 p0 29 (by decide +kernel) (v12582653_29 K))
  have hi : Bound (pin g12582909 8 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12582909 8 31 29 0 lo hi (by decide)
private theorem a12582909_9 : ∀ k, Pays (ev g12582909) 9 k → 31 ≤ k := by
  have lo : Bound (pin g12582909 9 false) 29 := (rel (pin g12582909 9 false) g12581885 p1 29 (by decide +kernel) (v12581885_29 K))
  have hi : Bound (pin g12582909 9 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12582909 9 31 29 0 lo hi (by decide)
private theorem a12582909_10 : ∀ k, Pays (ev g12582909) 10 k → 31 ≤ k := by
  have lo : Bound (pin g12582909 10 false) 29 := (rel (pin g12582909 10 false) g12581885 p0 29 (by decide +kernel) (v12581885_29 K))
  have hi : Bound (pin g12582909 10 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12582909 10 31 29 0 lo hi (by decide)
private theorem a12582909_11 : ∀ k, Pays (ev g12582909) 11 k → 31 ≤ k := by
  have lo : Bound (pin g12582909 11 false) 29 := (rel (pin g12582909 11 false) g12578813 p8 29 (by decide +kernel) (v12578813_29 K))
  have hi : Bound (pin g12582909 11 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12582909 11 31 29 0 lo hi (by decide)
private theorem a12582909_12 : ∀ k, Pays (ev g12582909) 12 k → 31 ≤ k := by
  have lo : Bound (pin g12582909 12 false) 29 := (rel (pin g12582909 12 false) g12578813 p0 29 (by decide +kernel) (v12578813_29 K))
  have hi : Bound (pin g12582909 12 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12582909 12 31 29 0 lo hi (by decide)
private theorem a12582909_13 : ∀ k, Pays (ev g12582909) 13 k → 31 ≤ k := by
  have lo : Bound (pin g12582909 13 false) 29 := (rel (pin g12582909 13 false) g4194301 p11 29 (by decide +kernel) (v4194301_29 K))
  have hi : Bound (pin g12582909 13 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12582909 13 31 29 0 lo hi (by decide)
private theorem a12582909_14 : ∀ k, Pays (ev g12582909) 14 k → 31 ≤ k := by
  have lo : Bound (pin g12582909 14 false) 29 := (rel (pin g12582909 14 false) g4194301 p40 29 (by decide +kernel) (v4194301_29 K))
  have hi : Bound (pin g12582909 14 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12582909 14 31 29 0 lo hi (by decide)
private theorem a12582909_15 : ∀ k, Pays (ev g12582909) 15 k → 31 ≤ k := by
  have lo : Bound (pin g12582909 15 false) 29 := (rel (pin g12582909 15 false) g4194301 p10 29 (by decide +kernel) (v4194301_29 K))
  have hi : Bound (pin g12582909 15 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12582909 15 31 29 0 lo hi (by decide)
private theorem a12582909_16 : ∀ k, Pays (ev g12582909) 16 k → 31 ≤ k := by
  have lo : Bound (pin g12582909 16 false) 29 := (rel (pin g12582909 16 false) g12517373 p0 29 (by decide +kernel) (v12517373_29 K))
  have hi : Bound (pin g12582909 16 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12582909 16 31 29 0 lo hi (by decide)
private theorem a12582909_17 : ∀ k, Pays (ev g12582909) 17 k → 31 ≤ k := by
  have lo : Bound (pin g12582909 17 false) 29 := (rel (pin g12582909 17 false) g4194301 p9 29 (by decide +kernel) (v4194301_29 K))
  have hi : Bound (pin g12582909 17 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12582909 17 31 29 0 lo hi (by decide)
private theorem a12582909_18 : ∀ k, Pays (ev g12582909) 18 k → 31 ≤ k := by
  have lo : Bound (pin g12582909 18 false) 29 := (rel (pin g12582909 18 false) g4194301 p49 29 (by decide +kernel) (v4194301_29 K))
  have hi : Bound (pin g12582909 18 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12582909 18 31 29 0 lo hi (by decide)
private theorem a12582909_19 : ∀ k, Pays (ev g12582909) 19 k → 31 ≤ k := by
  have lo : Bound (pin g12582909 19 false) 29 := (rel (pin g12582909 19 false) g4194301 p48 29 (by decide +kernel) (v4194301_29 K))
  have hi : Bound (pin g12582909 19 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12582909 19 31 29 0 lo hi (by decide)
private theorem a12582909_20 : ∀ k, Pays (ev g12582909) 20 k → 31 ≤ k := by
  have lo : Bound (pin g12582909 20 false) 29 := (rel (pin g12582909 20 false) g4194301 p44 29 (by decide +kernel) (v4194301_29 K))
  have hi : Bound (pin g12582909 20 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12582909 20 31 29 0 lo hi (by decide)
private theorem a12582909_21 : ∀ k, Pays (ev g12582909) 21 k → 31 ≤ k := by
  have lo : Bound (pin g12582909 21 false) 29 := (rel (pin g12582909 21 false) g4194301 p8 29 (by decide +kernel) (v4194301_29 K))
  have hi : Bound (pin g12582909 21 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12582909 21 31 29 0 lo hi (by decide)
private theorem a12582909_23 : ∀ k, Pays (ev g12582909) 23 k → 31 ≤ k := by
  have lo : Bound (pin g12582909 23 false) 29 := (rel (pin g12582909 23 false) g4194301 p0 29 (by decide +kernel) (v4194301_29 K))
  have hi : Bound (pin g12582909 23 true) 0 := fun k _ => Nat.zero_le k
  exact arms g12582909 23 31 29 0 lo hi (by decide)
private theorem v12582909_31 : Bound g12582909 31 := by
  refine fan _ _ ⟨0,depOf _ 0 32768 (by decide +kernel)⟩ ?_ (K.n12582909) ?_
  · intro p dep b
    fin_cases p
    · exact ncOf _ 0 b 8196 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g12582909) (active _ _ dep))
    · exact ncOf _ 2 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 3 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 4 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 5 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 6 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 7 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 8 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 9 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 10 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 11 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 12 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 13 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 14 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 15 b 2097153 (by cases b <;> decide +kernel)
    · exact ncOf _ 16 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 17 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 18 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 19 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 20 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 21 b 32769 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (22 : V) ∉ raw g12582909) (active _ _ dep))
    · exact ncOf _ 23 b 32769 (by cases b <;> decide +kernel)
  · intro p mem
    fin_cases p
    · exact a12582909_0 K
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g12582909) mem)
    · exact a12582909_2 K
    · exact a12582909_3 K
    · exact a12582909_4 K
    · exact a12582909_5 K
    · exact a12582909_6 K
    · exact a12582909_7 K
    · exact a12582909_8 K
    · exact a12582909_9 K
    · exact a12582909_10 K
    · exact a12582909_11 K
    · exact a12582909_12 K
    · exact a12582909_13 K
    · exact a12582909_14 K
    · exact a12582909_15 K
    · exact a12582909_16 K
    · exact a12582909_17 K
    · exact a12582909_18 K
    · exact a12582909_19 K
    · exact a12582909_20 K
    · exact a12582909_21 K
    · exact False.elim ((by decide +kernel : (22 : V) ∉ raw g12582909) mem)
    · exact a12582909_23 K
private theorem v16775679_32 : Bound g16775679 32 := by
  have lo : Bound (pin g16775679 1 false) 31 := (rel (pin g16775679 1 false) g16775677 p0 31 (by decide +kernel) (v16775677_31 K))
  exact one g16775679 1 false 30 65536 32769 (by decide +kernel) (by decide +kernel) lo
private theorem v16777213_32 : Bound g16777213 32 := by
  have lo : Bound (pin g16777213 0 false) 31 := (rel (pin g16777213 0 false) g16776189 p17 31 (by decide +kernel) (v16776189_31 K))
  exact one g16777213 0 false 30 32768 8196 (by decide +kernel) (by decide +kernel) lo
private theorem v8388607_32 : Bound g8388607 32 := by
  have lo : Bound (pin g8388607 0 false) 31 := (rel (pin g8388607 0 false) g8388603 p1 31 (by decide +kernel) (v8388603_31 K))
  exact one g8388607 0 false 30 32768 65538 (by decide +kernel) (by decide +kernel) lo
private theorem v16776191_33 : Bound g16776191 33 := by
  have lo : Bound (pin g16776191 0 false) 32 := (rel (pin g16776191 0 false) g16775679 p19 32 (by decide +kernel) (v16775679_32 K))
  exact one g16776191 0 false 31 32768 65538 (by decide +kernel) (by decide +kernel) lo
private theorem a16773119_0 : ∀ k, Pays (ev g16773119) 0 k → 33 ≤ k := by
  have lo : Bound (pin g16773119 0 false) 30 := (rel (pin g16773119 0 false) g16772095 p65 30 (by decide +kernel) (v16772095_30 K))
  let f_0 := pin (pin g16773119 0 true) 15 false
  let f_1 := pin f_0 21 false
  let f_2 := pin f_1 23 false
  have z : Bound f_2 26 := (rel f_2 g6254590 p0 26 (by decide +kernel) (v6254590_26 K))
  have h_2 : Bound f_1 27 := one f_1 23 false 25 0 65538 (by decide +kernel) (by decide +kernel) z
  have h_1 : Bound f_0 28 := one f_0 21 false 26 0 65538 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g16773119 0 true) 29 := one (pin g16773119 0 true) 15 false 27 0 65538 (by decide +kernel) (by decide +kernel) h_1
  exact arms g16773119 0 33 30 29 lo h_0 (by decide)
private theorem a16773119_1 : ∀ k, Pays (ev g16773119) 1 k → 33 ≤ k := by
  have lo : Bound (pin g16773119 1 false) 30 := (rel (pin g16773119 1 false) g16773117 p0 30 (by decide +kernel) (v16773117_30 K))
  let f_0 := pin (pin g16773119 1 true) 16 false
  let f_1 := pin f_0 22 false
  have z : Bound f_1 27 := (rel f_1 g12513277 p0 27 (by decide +kernel) (v12513277_27 K))
  have h_1 : Bound f_0 28 := one f_0 22 false 26 0 32769 (by decide +kernel) (by decide +kernel) z
  have h_0 : Bound (pin g16773119 1 true) 29 := one (pin g16773119 1 true) 16 false 27 0 32769 (by decide +kernel) (by decide +kernel) h_1
  exact arms g16773119 1 33 30 29 lo h_0 (by decide)
private theorem a16773119_2 : ∀ k, Pays (ev g16773119) 2 k → 33 ≤ k := by
  have lo : Bound (pin g16773119 2 false) 30 := (rel (pin g16773119 2 false) g16772095 p64 30 (by decide +kernel) (v16772095_30 K))
  let f_0 := pin (pin g16773119 2 true) 13 false
  let f_1 := pin f_0 17 false
  let f_2 := pin f_1 23 false
  have z : Bound f_2 26 := (rel f_2 g6254590 p1 26 (by decide +kernel) (v6254590_26 K))
  have h_2 : Bound f_1 27 := one f_1 23 false 25 0 32769 (by decide +kernel) (by decide +kernel) z
  have h_1 : Bound f_0 28 := one f_0 17 false 26 0 32769 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g16773119 2 true) 29 := one (pin g16773119 2 true) 13 false 27 0 32769 (by decide +kernel) (by decide +kernel) h_1
  exact arms g16773119 2 33 30 29 lo h_0 (by decide)
private theorem a16773119_3 : ∀ k, Pays (ev g16773119) 3 k → 33 ≤ k := by
  have lo : Bound (pin g16773119 3 false) 30 := (rel (pin g16773119 3 false) g16772095 p3 30 (by decide +kernel) (v16772095_30 K))
  let f_0 := pin (pin g16773119 3 true) 13 false
  let f_1 := pin f_0 14 false
  let f_2 := pin f_1 18 false
  have z : Bound f_2 26 := (rel f_2 g6254590 p40 26 (by decide +kernel) (v6254590_26 K))
  have h_2 : Bound f_1 27 := one f_1 18 false 25 0 32769 (by decide +kernel) (by decide +kernel) z
  have h_1 : Bound f_0 28 := one f_0 14 false 26 0 32769 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g16773119 3 true) 29 := one (pin g16773119 3 true) 13 false 27 0 32769 (by decide +kernel) (by decide +kernel) h_1
  exact arms g16773119 3 33 30 29 lo h_0 (by decide)
private theorem a16773119_4 : ∀ k, Pays (ev g16773119) 4 k → 33 ≤ k := by
  have lo : Bound (pin g16773119 4 false) 30 := (rel (pin g16773119 4 false) g16772095 p2 30 (by decide +kernel) (v16772095_30 K))
  let f_0 := pin (pin g16773119 4 true) 14 false
  let f_1 := pin f_0 15 false
  let f_2 := pin f_1 19 false
  have z : Bound f_2 26 := (rel f_2 g6254590 p41 26 (by decide +kernel) (v6254590_26 K))
  have h_2 : Bound f_1 27 := one f_1 19 false 25 0 2097153 (by decide +kernel) (by decide +kernel) z
  have h_1 : Bound f_0 28 := one f_0 15 false 26 0 2097153 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g16773119 4 true) 29 := one (pin g16773119 4 true) 14 false 27 0 2097153 (by decide +kernel) (by decide +kernel) h_1
  exact arms g16773119 4 33 30 29 lo h_0 (by decide)
private theorem a16773119_5 : ∀ k, Pays (ev g16773119) 5 k → 33 ≤ k := by
  have lo : Bound (pin g16773119 5 false) 30 := (rel (pin g16773119 5 false) g16772863 p44 30 (by decide +kernel) (v16772863_30 K))
  let f_0 := pin (pin g16773119 5 true) 13 false
  let f_1 := pin f_0 15 false
  let f_2 := pin f_1 16 false
  let f_3 := pin f_2 20 false
  have z : Bound f_3 25 := (rel f_3 g3124991 p54 25 (by decide +kernel) (v3124991_25 K))
  have h_3 : Bound f_2 26 := one f_2 20 false 24 0 2097153 (by decide +kernel) (by decide +kernel) z
  have h_2 : Bound f_1 27 := one f_1 16 false 25 0 2097153 (by decide +kernel) (by decide +kernel) h_3
  have h_1 : Bound f_0 28 := one f_0 15 false 26 0 2097153 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g16773119 5 true) 29 := one (pin g16773119 5 true) 13 false 27 0 2097153 (by decide +kernel) (by decide +kernel) h_1
  exact arms g16773119 5 33 30 29 lo h_0 (by decide)
private theorem a16773119_6 : ∀ k, Pays (ev g16773119) 6 k → 33 ≤ k := by
  have lo : Bound (pin g16773119 6 false) 30 := (rel (pin g16773119 6 false) g16772863 p40 30 (by decide +kernel) (v16772863_30 K))
  let f_0 := pin (pin g16773119 6 true) 14 false
  let f_1 := pin f_0 16 false
  let f_2 := pin f_1 17 false
  let f_3 := pin f_2 21 false
  have z : Bound f_3 25 := (rel f_3 g3124991 p52 25 (by decide +kernel) (v3124991_25 K))
  have h_3 : Bound f_2 26 := one f_2 21 false 24 0 32769 (by decide +kernel) (by decide +kernel) z
  have h_2 : Bound f_1 27 := one f_1 17 false 25 0 32769 (by decide +kernel) (by decide +kernel) h_3
  have h_1 : Bound f_0 28 := one f_0 16 false 26 0 32769 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g16773119 6 true) 29 := one (pin g16773119 6 true) 14 false 27 0 32769 (by decide +kernel) (by decide +kernel) h_1
  exact arms g16773119 6 33 30 29 lo h_0 (by decide)
private theorem a16773119_7 : ∀ k, Pays (ev g16773119) 7 k → 33 ≤ k := by
  have lo : Bound (pin g16773119 7 false) 30 := (rel (pin g16773119 7 false) g16771071 p1 30 (by decide +kernel) (v16771071_30 K))
  let f_0 := pin (pin g16773119 7 true) 15 false
  let f_1 := pin f_0 17 false
  let f_2 := pin f_1 18 false
  let f_3 := pin f_2 22 false
  have z : Bound f_3 25 := (rel f_3 g3123199 p17 25 (by decide +kernel) (v3123199_25 K))
  have h_3 : Bound f_2 26 := one f_2 22 false 24 0 2097153 (by decide +kernel) (by decide +kernel) z
  have h_2 : Bound f_1 27 := one f_1 18 false 25 0 2097153 (by decide +kernel) (by decide +kernel) h_3
  have h_1 : Bound f_0 28 := one f_0 17 false 26 0 2097153 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g16773119 7 true) 29 := one (pin g16773119 7 true) 15 false 27 0 2097153 (by decide +kernel) (by decide +kernel) h_1
  exact arms g16773119 7 33 30 29 lo h_0 (by decide)
private theorem a16773119_8 : ∀ k, Pays (ev g16773119) 8 k → 33 ≤ k := by
  have lo : Bound (pin g16773119 8 false) 30 := (rel (pin g16773119 8 false) g16772863 p0 30 (by decide +kernel) (v16772863_30 K))
  let f_0 := pin (pin g16773119 8 true) 16 false
  let f_1 := pin f_0 18 false
  let f_2 := pin f_1 19 false
  let f_3 := pin f_2 23 false
  have z : Bound f_3 25 := (rel f_3 g3124991 p4 25 (by decide +kernel) (v3124991_25 K))
  have h_3 : Bound f_2 26 := one f_2 23 false 24 0 32769 (by decide +kernel) (by decide +kernel) z
  have h_2 : Bound f_1 27 := one f_1 19 false 25 0 32769 (by decide +kernel) (by decide +kernel) h_3
  have h_1 : Bound f_0 28 := one f_0 18 false 26 0 32769 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g16773119 8 true) 29 := one (pin g16773119 8 true) 16 false 27 0 32769 (by decide +kernel) (by decide +kernel) h_1
  exact arms g16773119 8 33 30 29 lo h_0 (by decide)
private theorem a16773119_9 : ∀ k, Pays (ev g16773119) 9 k → 33 ≤ k := by
  have lo : Bound (pin g16773119 9 false) 30 := (rel (pin g16773119 9 false) g16772095 p1 30 (by decide +kernel) (v16772095_30 K))
  let f_0 := pin (pin g16773119 9 true) 17 false
  let f_1 := pin f_0 19 false
  let f_2 := pin f_1 20 false
  have z : Bound f_2 26 := (rel f_2 g6254590 p44 26 (by decide +kernel) (v6254590_26 K))
  have h_2 : Bound f_1 27 := one f_1 20 false 25 0 32769 (by decide +kernel) (by decide +kernel) z
  have h_1 : Bound f_0 28 := one f_0 19 false 26 0 32769 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g16773119 9 true) 29 := one (pin g16773119 9 true) 17 false 27 0 32769 (by decide +kernel) (by decide +kernel) h_1
  exact arms g16773119 9 33 30 29 lo h_0 (by decide)
private theorem a16773119_10 : ∀ k, Pays (ev g16773119) 10 k → 33 ≤ k := by
  have lo : Bound (pin g16773119 10 false) 30 := (rel (pin g16773119 10 false) g16772095 p0 30 (by decide +kernel) (v16772095_30 K))
  let f_0 := pin (pin g16773119 10 true) 18 false
  let f_1 := pin f_0 20 false
  let f_2 := pin f_1 21 false
  have z : Bound f_2 26 := (rel f_2 g6254590 p45 26 (by decide +kernel) (v6254590_26 K))
  have h_2 : Bound f_1 27 := one f_1 21 false 25 0 32769 (by decide +kernel) (by decide +kernel) z
  have h_1 : Bound f_0 28 := one f_0 20 false 26 0 32769 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g16773119 10 true) 29 := one (pin g16773119 10 true) 18 false 27 0 32769 (by decide +kernel) (by decide +kernel) h_1
  exact arms g16773119 10 33 30 29 lo h_0 (by decide)
private theorem a16773119_11 : ∀ k, Pays (ev g16773119) 11 k → 33 ≤ k := by
  have lo : Bound (pin g16773119 11 false) 30 := (rel (pin g16773119 11 false) g16771071 p0 30 (by decide +kernel) (v16771071_30 K))
  let f_0 := pin (pin g16773119 11 true) 13 false
  let f_1 := pin f_0 19 false
  let f_2 := pin f_1 21 false
  let f_3 := pin f_2 22 false
  have z : Bound f_3 25 := (rel f_3 g3123199 p16 25 (by decide +kernel) (v3123199_25 K))
  have h_3 : Bound f_2 26 := one f_2 22 false 24 0 32769 (by decide +kernel) (by decide +kernel) z
  have h_2 : Bound f_1 27 := one f_1 21 false 25 0 32769 (by decide +kernel) (by decide +kernel) h_3
  have h_1 : Bound f_0 28 := one f_0 19 false 26 0 32769 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g16773119 11 true) 29 := one (pin g16773119 11 true) 13 false 27 0 32769 (by decide +kernel) (by decide +kernel) h_1
  exact arms g16773119 11 33 30 29 lo h_0 (by decide)
private theorem a16773119_13 : ∀ k, Pays (ev g16773119) 13 k → 33 ≤ k := by
  have lo : Bound (pin g16773119 13 false) 30 := (rel (pin g16773119 13 false) g8386559 p21 30 (by decide +kernel) (v8386559_30 K))
  let f_0 := pin (pin g16773119 13 true) 2 false
  let f_1 := pin f_0 3 false
  let f_2 := pin f_1 5 false
  let f_3 := pin f_2 11 false
  have z : Bound f_3 25 := (rel f_3 g8382202 p21 25 (by decide +kernel) (v8382202_25 K))
  have h_3 : Bound f_2 26 := one f_2 11 false 24 0 32769 (by decide +kernel) (by decide +kernel) z
  have h_2 : Bound f_1 27 := one f_1 5 false 25 0 32769 (by decide +kernel) (by decide +kernel) h_3
  have h_1 : Bound f_0 28 := one f_0 3 false 26 0 32769 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g16773119 13 true) 29 := one (pin g16773119 13 true) 2 false 27 0 32769 (by decide +kernel) (by decide +kernel) h_1
  exact arms g16773119 13 33 30 29 lo h_0 (by decide)
private theorem a16773119_14 : ∀ k, Pays (ev g16773119) 14 k → 33 ≤ k := by
  have lo : Bound (pin g16773119 14 false) 30 := (rel (pin g16773119 14 false) g8384511 p40 30 (by decide +kernel) (v8384511_30 K))
  let f_0 := pin (pin g16773119 14 true) 3 false
  let f_1 := pin f_0 4 false
  let f_2 := pin f_1 6 false
  have z : Bound f_2 26 := (rel f_2 g8384250 p40 26 (by decide +kernel) (v8384250_26 K))
  have h_2 : Bound f_1 27 := one f_1 6 false 25 0 32769 (by decide +kernel) (by decide +kernel) z
  have h_1 : Bound f_0 28 := one f_0 4 false 26 0 32769 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g16773119 14 true) 29 := one (pin g16773119 14 true) 3 false 27 0 32769 (by decide +kernel) (by decide +kernel) h_1
  exact arms g16773119 14 33 30 29 lo h_0 (by decide)
private theorem a16773119_15 : ∀ k, Pays (ev g16773119) 15 k → 33 ≤ k := by
  have lo : Bound (pin g16773119 15 false) 30 := (rel (pin g16773119 15 false) g8386559 p20 30 (by decide +kernel) (v8386559_30 K))
  let f_0 := pin (pin g16773119 15 true) 0 false
  let f_1 := pin f_0 4 false
  let f_2 := pin f_1 5 false
  let f_3 := pin f_2 7 false
  have z : Bound f_3 25 := (rel f_3 g8382202 p20 25 (by decide +kernel) (v8382202_25 K))
  have h_3 : Bound f_2 26 := one f_2 7 false 24 0 65538 (by decide +kernel) (by decide +kernel) z
  have h_2 : Bound f_1 27 := one f_1 5 false 25 0 65538 (by decide +kernel) (by decide +kernel) h_3
  have h_1 : Bound f_0 28 := one f_0 4 false 26 0 65538 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g16773119 15 true) 29 := one (pin g16773119 15 true) 0 false 27 0 65538 (by decide +kernel) (by decide +kernel) h_1
  exact arms g16773119 15 33 30 29 lo h_0 (by decide)
private theorem a16773119_16 : ∀ k, Pays (ev g16773119) 16 k → 33 ≤ k := by
  have lo : Bound (pin g16773119 16 false) 31 := (rel (pin g16773119 16 false) g12582655 p4 31 (by decide +kernel) (v12582655_31 K))
  have hi : Bound (pin g16773119 16 true) 0 := fun k _ => Nat.zero_le k
  exact arms g16773119 16 33 31 0 lo hi (by decide)
private theorem a16773119_17 : ∀ k, Pays (ev g16773119) 17 k → 33 ≤ k := by
  have lo : Bound (pin g16773119 17 false) 30 := (rel (pin g16773119 17 false) g8386559 p17 30 (by decide +kernel) (v8386559_30 K))
  let f_0 := pin (pin g16773119 17 true) 2 false
  let f_1 := pin f_0 6 false
  let f_2 := pin f_1 7 false
  let f_3 := pin f_2 9 false
  have z : Bound f_3 25 := (rel f_3 g8382202 p17 25 (by decide +kernel) (v8382202_25 K))
  have h_3 : Bound f_2 26 := one f_2 9 false 24 0 32769 (by decide +kernel) (by decide +kernel) z
  have h_2 : Bound f_1 27 := one f_1 7 false 25 0 32769 (by decide +kernel) (by decide +kernel) h_3
  have h_1 : Bound f_0 28 := one f_0 6 false 26 0 32769 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g16773119 17 true) 29 := one (pin g16773119 17 true) 2 false 27 0 32769 (by decide +kernel) (by decide +kernel) h_1
  exact arms g16773119 17 33 30 29 lo h_0 (by decide)
private theorem a16773119_18 : ∀ k, Pays (ev g16773119) 18 k → 33 ≤ k := by
  have lo : Bound (pin g16773119 18 false) 30 := (rel (pin g16773119 18 false) g8386559 p57 30 (by decide +kernel) (v8386559_30 K))
  let f_0 := pin (pin g16773119 18 true) 3 false
  let f_1 := pin f_0 7 false
  let f_2 := pin f_1 8 false
  let f_3 := pin f_2 10 false
  have z : Bound f_3 25 := (rel f_3 g8382202 p57 25 (by decide +kernel) (v8382202_25 K))
  have h_3 : Bound f_2 26 := one f_2 10 false 24 0 32769 (by decide +kernel) (by decide +kernel) z
  have h_2 : Bound f_1 27 := one f_1 8 false 25 0 32769 (by decide +kernel) (by decide +kernel) h_3
  have h_1 : Bound f_0 28 := one f_0 7 false 26 0 32769 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g16773119 18 true) 29 := one (pin g16773119 18 true) 3 false 27 0 32769 (by decide +kernel) (by decide +kernel) h_1
  exact arms g16773119 18 33 30 29 lo h_0 (by decide)
private theorem a16773119_19 : ∀ k, Pays (ev g16773119) 19 k → 33 ≤ k := by
  have lo : Bound (pin g16773119 19 false) 30 := (rel (pin g16773119 19 false) g8386559 p56 30 (by decide +kernel) (v8386559_30 K))
  let f_0 := pin (pin g16773119 19 true) 4 false
  let f_1 := pin f_0 8 false
  let f_2 := pin f_1 9 false
  let f_3 := pin f_2 11 false
  have z : Bound f_3 25 := (rel f_3 g8382202 p56 25 (by decide +kernel) (v8382202_25 K))
  have h_3 : Bound f_2 26 := one f_2 11 false 24 0 32769 (by decide +kernel) (by decide +kernel) z
  have h_2 : Bound f_1 27 := one f_1 9 false 25 0 32769 (by decide +kernel) (by decide +kernel) h_3
  have h_1 : Bound f_0 28 := one f_0 8 false 26 0 32769 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g16773119 19 true) 29 := one (pin g16773119 19 true) 4 false 27 0 32769 (by decide +kernel) (by decide +kernel) h_1
  exact arms g16773119 19 33 30 29 lo h_0 (by decide)
private theorem a16773119_20 : ∀ k, Pays (ev g16773119) 20 k → 33 ≤ k := by
  have lo : Bound (pin g16773119 20 false) 30 := (rel (pin g16773119 20 false) g8384511 p44 30 (by decide +kernel) (v8384511_30 K))
  let f_0 := pin (pin g16773119 20 true) 5 false
  let f_1 := pin f_0 9 false
  let f_2 := pin f_1 10 false
  have z : Bound f_2 26 := (rel f_2 g8384250 p44 26 (by decide +kernel) (v8384250_26 K))
  have h_2 : Bound f_1 27 := one f_1 10 false 25 0 32769 (by decide +kernel) (by decide +kernel) z
  have h_1 : Bound f_0 28 := one f_0 9 false 26 0 32769 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g16773119 20 true) 29 := one (pin g16773119 20 true) 5 false 27 0 32769 (by decide +kernel) (by decide +kernel) h_1
  exact arms g16773119 20 33 30 29 lo h_0 (by decide)
private theorem a16773119_21 : ∀ k, Pays (ev g16773119) 21 k → 33 ≤ k := by
  have lo : Bound (pin g16773119 21 false) 30 := (rel (pin g16773119 21 false) g8386559 p16 30 (by decide +kernel) (v8386559_30 K))
  let f_0 := pin (pin g16773119 21 true) 0 false
  let f_1 := pin f_0 6 false
  let f_2 := pin f_1 10 false
  let f_3 := pin f_2 11 false
  have z : Bound f_3 25 := (rel f_3 g8382202 p16 25 (by decide +kernel) (v8382202_25 K))
  have h_3 : Bound f_2 26 := one f_2 11 false 24 0 65538 (by decide +kernel) (by decide +kernel) z
  have h_2 : Bound f_1 27 := one f_1 10 false 25 0 65538 (by decide +kernel) (by decide +kernel) h_3
  have h_1 : Bound f_0 28 := one f_0 6 false 26 0 65538 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g16773119 21 true) 29 := one (pin g16773119 21 true) 0 false 27 0 65538 (by decide +kernel) (by decide +kernel) h_1
  exact arms g16773119 21 33 30 29 lo h_0 (by decide)
private theorem a16773119_22 : ∀ k, Pays (ev g16773119) 22 k → 33 ≤ k := by
  have lo : Bound (pin g16773119 22 false) 30 := (rel (pin g16773119 22 false) g12578815 p0 30 (by decide +kernel) (v12578815_30 K))
  let f_0 := pin (pin g16773119 22 true) 1 false
  let f_1 := pin f_0 7 false
  let f_2 := pin f_1 11 false
  have z : Bound f_2 26 := (rel f_2 g12576637 p0 26 (by decide +kernel) (v12576637_26 K))
  have h_2 : Bound f_1 27 := one f_1 11 false 25 0 32769 (by decide +kernel) (by decide +kernel) z
  have h_1 : Bound f_0 28 := one f_0 7 false 26 0 32769 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g16773119 22 true) 29 := one (pin g16773119 22 true) 1 false 27 0 32769 (by decide +kernel) (by decide +kernel) h_1
  exact arms g16773119 22 33 30 29 lo h_0 (by decide)
private theorem a16773119_23 : ∀ k, Pays (ev g16773119) 23 k → 33 ≤ k := by
  have lo : Bound (pin g16773119 23 false) 30 := (rel (pin g16773119 23 false) g8384511 p0 30 (by decide +kernel) (v8384511_30 K))
  let f_0 := pin (pin g16773119 23 true) 0 false
  let f_1 := pin f_0 2 false
  let f_2 := pin f_1 8 false
  have z : Bound f_2 26 := (rel f_2 g8384250 p0 26 (by decide +kernel) (v8384250_26 K))
  have h_2 : Bound f_1 27 := one f_1 8 false 25 0 65538 (by decide +kernel) (by decide +kernel) z
  have h_1 : Bound f_0 28 := one f_0 2 false 26 0 65538 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g16773119 23 true) 29 := one (pin g16773119 23 true) 0 false 27 0 65538 (by decide +kernel) (by decide +kernel) h_1
  exact arms g16773119 23 33 30 29 lo h_0 (by decide)
private theorem v16773119_33 : Bound g16773119 33 := by
  refine fan _ _ ⟨0,depOf _ 0 32768 (by decide +kernel)⟩ ?_ (K.n16773119) ?_
  · intro p dep b
    fin_cases p
    · exact ncOf _ 0 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 1 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 2 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 3 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 4 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 5 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 6 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 7 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 8 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 9 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 10 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 11 b 32769 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (12 : V) ∉ raw g16773119) (active _ _ dep))
    · exact ncOf _ 13 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 14 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 15 b 2097153 (by cases b <;> decide +kernel)
    · exact ncOf _ 16 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 17 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 18 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 19 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 20 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 21 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 22 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 23 b 32769 (by cases b <;> decide +kernel)
  · intro p mem
    fin_cases p
    · exact a16773119_0 K
    · exact a16773119_1 K
    · exact a16773119_2 K
    · exact a16773119_3 K
    · exact a16773119_4 K
    · exact a16773119_5 K
    · exact a16773119_6 K
    · exact a16773119_7 K
    · exact a16773119_8 K
    · exact a16773119_9 K
    · exact a16773119_10 K
    · exact a16773119_11 K
    · exact False.elim ((by decide +kernel : (12 : V) ∉ raw g16773119) mem)
    · exact a16773119_13 K
    · exact a16773119_14 K
    · exact a16773119_15 K
    · exact a16773119_16 K
    · exact a16773119_17 K
    · exact a16773119_18 K
    · exact a16773119_19 K
    · exact a16773119_20 K
    · exact a16773119_21 K
    · exact a16773119_22 K
    · exact a16773119_23 K
private theorem v12582911_33 : Bound g12582911 33 := by
  have lo : Bound (pin g12582911 1 false) 31 := (rel (pin g12582911 1 false) g12582909 p0 31 (by decide +kernel) (v12582909_31 K))
  let f_0 := pin (pin g12582911 1 true) 16 false
  have z : Bound f_0 30 := (rel f_0 g12517373 p0 30 (by decide +kernel) (v12517373_30 K))
  have h_0 : Bound (pin g12582911 1 true) 31 := one (pin g12582911 1 true) 16 false 29 0 32769 (by decide +kernel) (by decide +kernel) z
  apply two g12582911 1 31 65536 32769 (by decide +kernel) (by decide +kernel)
  intro b
  cases b
  · exact lo
  · exact h_0
private theorem a16777215_0 : ∀ k, Pays (ev g16777215) 0 k → 35 ≤ k := by
  have lo : Bound (pin g16777215 0 false) 33 := (rel (pin g16777215 0 false) g16776191 p17 33 (by decide +kernel) (v16776191_33 K))
  have hi : Bound (pin g16777215 0 true) 0 := fun k _ => Nat.zero_le k
  exact arms g16777215 0 35 33 0 lo hi (by decide)
private theorem a16777215_1 : ∀ k, Pays (ev g16777215) 1 k → 35 ≤ k := by
  have lo : Bound (pin g16777215 1 false) 32 := (rel (pin g16777215 1 false) g16777213 p0 32 (by decide +kernel) (v16777213_32 K))
  let f_0 := pin (pin g16777215 1 true) 16 false
  let f_1 := pin f_0 22 false
  have z : Bound f_1 29 := (rel f_1 g12517373 p0 29 (by decide +kernel) (v12517373_29 K))
  have h_1 : Bound f_0 30 := one f_0 22 false 28 0 32769 (by decide +kernel) (by decide +kernel) z
  have h_0 : Bound (pin g16777215 1 true) 31 := one (pin g16777215 1 true) 16 false 29 0 32769 (by decide +kernel) (by decide +kernel) h_1
  exact arms g16777215 1 35 32 31 lo h_0 (by decide)
private theorem a16777215_2 : ∀ k, Pays (ev g16777215) 2 k → 35 ≤ k := by
  have lo : Bound (pin g16777215 2 false) 33 := (rel (pin g16777215 2 false) g16776191 p16 33 (by decide +kernel) (v16776191_33 K))
  have hi : Bound (pin g16777215 2 true) 0 := fun k _ => Nat.zero_le k
  exact arms g16777215 2 35 33 0 lo hi (by decide)
private theorem a16777215_3 : ∀ k, Pays (ev g16777215) 3 k → 35 ≤ k := by
  have lo : Bound (pin g16777215 3 false) 33 := (rel (pin g16777215 3 false) g16776191 p3 33 (by decide +kernel) (v16776191_33 K))
  have hi : Bound (pin g16777215 3 true) 0 := fun k _ => Nat.zero_le k
  exact arms g16777215 3 35 33 0 lo hi (by decide)
private theorem a16777215_4 : ∀ k, Pays (ev g16777215) 4 k → 35 ≤ k := by
  have lo : Bound (pin g16777215 4 false) 33 := (rel (pin g16777215 4 false) g16776191 p2 33 (by decide +kernel) (v16776191_33 K))
  have hi : Bound (pin g16777215 4 true) 0 := fun k _ => Nat.zero_le k
  exact arms g16777215 4 35 33 0 lo hi (by decide)
private theorem a16777215_5 : ∀ k, Pays (ev g16777215) 5 k → 35 ≤ k := by
  have lo : Bound (pin g16777215 5 false) 33 := (rel (pin g16777215 5 false) g16773119 p14 33 (by decide +kernel) (v16773119_33 K))
  have hi : Bound (pin g16777215 5 true) 0 := fun k _ => Nat.zero_le k
  exact arms g16777215 5 35 33 0 lo hi (by decide)
private theorem a16777215_6 : ∀ k, Pays (ev g16777215) 6 k → 35 ≤ k := by
  have lo : Bound (pin g16777215 6 false) 33 := (rel (pin g16777215 6 false) g16773119 p12 33 (by decide +kernel) (v16773119_33 K))
  have hi : Bound (pin g16777215 6 true) 0 := fun k _ => Nat.zero_le k
  exact arms g16777215 6 35 33 0 lo hi (by decide)
private theorem a16777215_7 : ∀ k, Pays (ev g16777215) 7 k → 35 ≤ k := by
  have lo : Bound (pin g16777215 7 false) 33 := (rel (pin g16777215 7 false) g16773119 p9 33 (by decide +kernel) (v16773119_33 K))
  have hi : Bound (pin g16777215 7 true) 0 := fun k _ => Nat.zero_le k
  exact arms g16777215 7 35 33 0 lo hi (by decide)
private theorem a16777215_8 : ∀ k, Pays (ev g16777215) 8 k → 35 ≤ k := by
  have lo : Bound (pin g16777215 8 false) 33 := (rel (pin g16777215 8 false) g16773119 p4 33 (by decide +kernel) (v16773119_33 K))
  have hi : Bound (pin g16777215 8 true) 0 := fun k _ => Nat.zero_le k
  exact arms g16777215 8 35 33 0 lo hi (by decide)
private theorem a16777215_9 : ∀ k, Pays (ev g16777215) 9 k → 35 ≤ k := by
  have lo : Bound (pin g16777215 9 false) 33 := (rel (pin g16777215 9 false) g16776191 p1 33 (by decide +kernel) (v16776191_33 K))
  have hi : Bound (pin g16777215 9 true) 0 := fun k _ => Nat.zero_le k
  exact arms g16777215 9 35 33 0 lo hi (by decide)
private theorem a16777215_10 : ∀ k, Pays (ev g16777215) 10 k → 35 ≤ k := by
  have lo : Bound (pin g16777215 10 false) 33 := (rel (pin g16777215 10 false) g16776191 p0 33 (by decide +kernel) (v16776191_33 K))
  have hi : Bound (pin g16777215 10 true) 0 := fun k _ => Nat.zero_le k
  exact arms g16777215 10 35 33 0 lo hi (by decide)
private theorem a16777215_11 : ∀ k, Pays (ev g16777215) 11 k → 35 ≤ k := by
  have lo : Bound (pin g16777215 11 false) 33 := (rel (pin g16777215 11 false) g16773119 p8 33 (by decide +kernel) (v16773119_33 K))
  have hi : Bound (pin g16777215 11 true) 0 := fun k _ => Nat.zero_le k
  exact arms g16777215 11 35 33 0 lo hi (by decide)
private theorem a16777215_12 : ∀ k, Pays (ev g16777215) 12 k → 35 ≤ k := by
  have lo : Bound (pin g16777215 12 false) 33 := (rel (pin g16777215 12 false) g16773119 p0 33 (by decide +kernel) (v16773119_33 K))
  have hi : Bound (pin g16777215 12 true) 0 := fun k _ => Nat.zero_le k
  exact arms g16777215 12 35 33 0 lo hi (by decide)
private theorem a16777215_13 : ∀ k, Pays (ev g16777215) 13 k → 35 ≤ k := by
  have lo : Bound (pin g16777215 13 false) 32 := (rel (pin g16777215 13 false) g8388607 p11 32 (by decide +kernel) (v8388607_32 K))
  let f_0 := pin (pin g16777215 13 true) 2 false
  let f_1 := pin f_0 3 false
  let f_2 := pin f_1 5 false
  let f_3 := pin f_2 11 false
  have z : Bound f_3 27 := (rel f_3 g8384250 p11 27 (by decide +kernel) (v8384250_27 K))
  have h_3 : Bound f_2 28 := one f_2 11 false 26 0 32769 (by decide +kernel) (by decide +kernel) z
  have h_2 : Bound f_1 29 := one f_1 5 false 27 0 32769 (by decide +kernel) (by decide +kernel) h_3
  have h_1 : Bound f_0 30 := one f_0 3 false 28 0 32769 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g16777215 13 true) 31 := one (pin g16777215 13 true) 2 false 29 0 32769 (by decide +kernel) (by decide +kernel) h_1
  exact arms g16777215 13 35 32 31 lo h_0 (by decide)
private theorem a16777215_14 : ∀ k, Pays (ev g16777215) 14 k → 35 ≤ k := by
  have lo : Bound (pin g16777215 14 false) 32 := (rel (pin g16777215 14 false) g8388607 p40 32 (by decide +kernel) (v8388607_32 K))
  let f_0 := pin (pin g16777215 14 true) 3 false
  let f_1 := pin f_0 4 false
  let f_2 := pin f_1 6 false
  let f_3 := pin f_2 12 false
  have z : Bound f_3 27 := (rel f_3 g8384250 p40 27 (by decide +kernel) (v8384250_27 K))
  have h_3 : Bound f_2 28 := one f_2 12 false 26 0 32769 (by decide +kernel) (by decide +kernel) z
  have h_2 : Bound f_1 29 := one f_1 6 false 27 0 32769 (by decide +kernel) (by decide +kernel) h_3
  have h_1 : Bound f_0 30 := one f_0 4 false 28 0 32769 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g16777215 14 true) 31 := one (pin g16777215 14 true) 3 false 29 0 32769 (by decide +kernel) (by decide +kernel) h_1
  exact arms g16777215 14 35 32 31 lo h_0 (by decide)
private theorem a16777215_15 : ∀ k, Pays (ev g16777215) 15 k → 35 ≤ k := by
  have lo : Bound (pin g16777215 15 false) 32 := (rel (pin g16777215 15 false) g8388607 p10 32 (by decide +kernel) (v8388607_32 K))
  let f_0 := pin (pin g16777215 15 true) 0 false
  let f_1 := pin f_0 4 false
  let f_2 := pin f_1 5 false
  let f_3 := pin f_2 7 false
  have z : Bound f_3 27 := (rel f_3 g8384250 p10 27 (by decide +kernel) (v8384250_27 K))
  have h_3 : Bound f_2 28 := one f_2 7 false 26 0 65538 (by decide +kernel) (by decide +kernel) z
  have h_2 : Bound f_1 29 := one f_1 5 false 27 0 65538 (by decide +kernel) (by decide +kernel) h_3
  have h_1 : Bound f_0 30 := one f_0 4 false 28 0 65538 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g16777215 15 true) 31 := one (pin g16777215 15 true) 0 false 29 0 65538 (by decide +kernel) (by decide +kernel) h_1
  exact arms g16777215 15 35 32 31 lo h_0 (by decide)
private theorem a16777215_16 : ∀ k, Pays (ev g16777215) 16 k → 35 ≤ k := by
  have lo : Bound (pin g16777215 16 false) 33 := (rel (pin g16777215 16 false) g12582911 p4 33 (by decide +kernel) (v12582911_33 K))
  have hi : Bound (pin g16777215 16 true) 0 := fun k _ => Nat.zero_le k
  exact arms g16777215 16 35 33 0 lo hi (by decide)
private theorem a16777215_17 : ∀ k, Pays (ev g16777215) 17 k → 35 ≤ k := by
  have lo : Bound (pin g16777215 17 false) 32 := (rel (pin g16777215 17 false) g8388607 p9 32 (by decide +kernel) (v8388607_32 K))
  let f_0 := pin (pin g16777215 17 true) 2 false
  let f_1 := pin f_0 6 false
  let f_2 := pin f_1 7 false
  let f_3 := pin f_2 9 false
  have z : Bound f_3 27 := (rel f_3 g8384250 p9 27 (by decide +kernel) (v8384250_27 K))
  have h_3 : Bound f_2 28 := one f_2 9 false 26 0 32769 (by decide +kernel) (by decide +kernel) z
  have h_2 : Bound f_1 29 := one f_1 7 false 27 0 32769 (by decide +kernel) (by decide +kernel) h_3
  have h_1 : Bound f_0 30 := one f_0 6 false 28 0 32769 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g16777215 17 true) 31 := one (pin g16777215 17 true) 2 false 29 0 32769 (by decide +kernel) (by decide +kernel) h_1
  exact arms g16777215 17 35 32 31 lo h_0 (by decide)
private theorem a16777215_18 : ∀ k, Pays (ev g16777215) 18 k → 35 ≤ k := by
  have lo : Bound (pin g16777215 18 false) 32 := (rel (pin g16777215 18 false) g8388607 p42 32 (by decide +kernel) (v8388607_32 K))
  let f_0 := pin (pin g16777215 18 true) 3 false
  let f_1 := pin f_0 7 false
  let f_2 := pin f_1 8 false
  let f_3 := pin f_2 10 false
  have z : Bound f_3 27 := (rel f_3 g8384250 p42 27 (by decide +kernel) (v8384250_27 K))
  have h_3 : Bound f_2 28 := one f_2 10 false 26 0 32769 (by decide +kernel) (by decide +kernel) z
  have h_2 : Bound f_1 29 := one f_1 8 false 27 0 32769 (by decide +kernel) (by decide +kernel) h_3
  have h_1 : Bound f_0 30 := one f_0 7 false 28 0 32769 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g16777215 18 true) 31 := one (pin g16777215 18 true) 3 false 29 0 32769 (by decide +kernel) (by decide +kernel) h_1
  exact arms g16777215 18 35 32 31 lo h_0 (by decide)
private theorem a16777215_19 : ∀ k, Pays (ev g16777215) 19 k → 35 ≤ k := by
  have lo : Bound (pin g16777215 19 false) 32 := (rel (pin g16777215 19 false) g8388607 p43 32 (by decide +kernel) (v8388607_32 K))
  let f_0 := pin (pin g16777215 19 true) 4 false
  let f_1 := pin f_0 8 false
  let f_2 := pin f_1 9 false
  let f_3 := pin f_2 11 false
  have z : Bound f_3 27 := (rel f_3 g8384250 p43 27 (by decide +kernel) (v8384250_27 K))
  have h_3 : Bound f_2 28 := one f_2 11 false 26 0 32769 (by decide +kernel) (by decide +kernel) z
  have h_2 : Bound f_1 29 := one f_1 9 false 27 0 32769 (by decide +kernel) (by decide +kernel) h_3
  have h_1 : Bound f_0 30 := one f_0 8 false 28 0 32769 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g16777215 19 true) 31 := one (pin g16777215 19 true) 4 false 29 0 32769 (by decide +kernel) (by decide +kernel) h_1
  exact arms g16777215 19 35 32 31 lo h_0 (by decide)
private theorem a16777215_20 : ∀ k, Pays (ev g16777215) 20 k → 35 ≤ k := by
  have lo : Bound (pin g16777215 20 false) 32 := (rel (pin g16777215 20 false) g8388607 p44 32 (by decide +kernel) (v8388607_32 K))
  let f_0 := pin (pin g16777215 20 true) 5 false
  let f_1 := pin f_0 9 false
  let f_2 := pin f_1 10 false
  let f_3 := pin f_2 12 false
  have z : Bound f_3 27 := (rel f_3 g8384250 p44 27 (by decide +kernel) (v8384250_27 K))
  have h_3 : Bound f_2 28 := one f_2 12 false 26 0 32769 (by decide +kernel) (by decide +kernel) z
  have h_2 : Bound f_1 29 := one f_1 10 false 27 0 32769 (by decide +kernel) (by decide +kernel) h_3
  have h_1 : Bound f_0 30 := one f_0 9 false 28 0 32769 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g16777215 20 true) 31 := one (pin g16777215 20 true) 5 false 29 0 32769 (by decide +kernel) (by decide +kernel) h_1
  exact arms g16777215 20 35 32 31 lo h_0 (by decide)
private theorem a16777215_21 : ∀ k, Pays (ev g16777215) 21 k → 35 ≤ k := by
  have lo : Bound (pin g16777215 21 false) 32 := (rel (pin g16777215 21 false) g8388607 p8 32 (by decide +kernel) (v8388607_32 K))
  let f_0 := pin (pin g16777215 21 true) 0 false
  let f_1 := pin f_0 6 false
  let f_2 := pin f_1 10 false
  let f_3 := pin f_2 11 false
  have z : Bound f_3 27 := (rel f_3 g8384250 p8 27 (by decide +kernel) (v8384250_27 K))
  have h_3 : Bound f_2 28 := one f_2 11 false 26 0 65538 (by decide +kernel) (by decide +kernel) z
  have h_2 : Bound f_1 29 := one f_1 10 false 27 0 65538 (by decide +kernel) (by decide +kernel) h_3
  have h_1 : Bound f_0 30 := one f_0 6 false 28 0 65538 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g16777215 21 true) 31 := one (pin g16777215 21 true) 0 false 29 0 65538 (by decide +kernel) (by decide +kernel) h_1
  exact arms g16777215 21 35 32 31 lo h_0 (by decide)
private theorem a16777215_22 : ∀ k, Pays (ev g16777215) 22 k → 35 ≤ k := by
  have lo : Bound (pin g16777215 22 false) 33 := (rel (pin g16777215 22 false) g12582911 p0 33 (by decide +kernel) (v12582911_33 K))
  have hi : Bound (pin g16777215 22 true) 0 := fun k _ => Nat.zero_le k
  exact arms g16777215 22 35 33 0 lo hi (by decide)
private theorem a16777215_23 : ∀ k, Pays (ev g16777215) 23 k → 35 ≤ k := by
  have lo : Bound (pin g16777215 23 false) 32 := (rel (pin g16777215 23 false) g8388607 p0 32 (by decide +kernel) (v8388607_32 K))
  let f_0 := pin (pin g16777215 23 true) 0 false
  let f_1 := pin f_0 2 false
  let f_2 := pin f_1 8 false
  let f_3 := pin f_2 12 false
  have z : Bound f_3 27 := (rel f_3 g8384250 p0 27 (by decide +kernel) (v8384250_27 K))
  have h_3 : Bound f_2 28 := one f_2 12 false 26 0 65538 (by decide +kernel) (by decide +kernel) z
  have h_2 : Bound f_1 29 := one f_1 8 false 27 0 65538 (by decide +kernel) (by decide +kernel) h_3
  have h_1 : Bound f_0 30 := one f_0 2 false 28 0 65538 (by decide +kernel) (by decide +kernel) h_2
  have h_0 : Bound (pin g16777215 23 true) 31 := one (pin g16777215 23 true) 0 false 29 0 65538 (by decide +kernel) (by decide +kernel) h_1
  exact arms g16777215 23 35 32 31 lo h_0 (by decide)
private theorem v16777215_35 : Bound g16777215 35 := by
  refine fan _ _ ⟨0,depOf _ 0 32768 (by decide +kernel)⟩ ?_ (K.n16777215) ?_
  · intro p dep b
    fin_cases p
    · exact ncOf _ 0 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 1 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 2 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 3 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 4 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 5 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 6 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 7 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 8 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 9 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 10 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 11 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 12 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 13 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 14 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 15 b 2097153 (by cases b <;> decide +kernel)
    · exact ncOf _ 16 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 17 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 18 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 19 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 20 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 21 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 22 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 23 b 32769 (by cases b <;> decide +kernel)
  · intro p mem
    fin_cases p
    · exact a16777215_0 K
    · exact a16777215_1 K
    · exact a16777215_2 K
    · exact a16777215_3 K
    · exact a16777215_4 K
    · exact a16777215_5 K
    · exact a16777215_6 K
    · exact a16777215_7 K
    · exact a16777215_8 K
    · exact a16777215_9 K
    · exact a16777215_10 K
    · exact a16777215_11 K
    · exact a16777215_12 K
    · exact a16777215_13 K
    · exact a16777215_14 K
    · exact a16777215_15 K
    · exact a16777215_16 K
    · exact a16777215_17 K
    · exact a16777215_18 K
    · exact a16777215_19 K
    · exact a16777215_20 K
    · exact a16777215_21 K
    · exact a16777215_22 K
    · exact a16777215_23 K
end
def target (x : Fin 24 → Bool) : Bool := (x 0 && x 15) || (x 0 && x 21) || (x 0 && x 23) || (x 1 && x 16) || (x 1 && x 22) || (x 2 && x 13) || (x 2 && x 17) || (x 2 && x 23) || (x 3 && x 13) || (x 3 && x 14) || (x 3 && x 18) || (x 4 && x 14) || (x 4 && x 15) || (x 4 && x 19) || (x 5 && x 13) || (x 5 && x 15) || (x 5 && x 16) || (x 5 && x 20) || (x 6 && x 14) || (x 6 && x 16) || (x 6 && x 17) || (x 6 && x 21) || (x 7 && x 15) || (x 7 && x 17) || (x 7 && x 18) || (x 7 && x 22) || (x 8 && x 16) || (x 8 && x 18) || (x 8 && x 19) || (x 8 && x 23) || (x 9 && x 17) || (x 9 && x 19) || (x 9 && x 20) || (x 10 && x 18) || (x 10 && x 20) || (x 10 && x 21) || (x 11 && x 13) || (x 11 && x 19) || (x 11 && x 21) || (x 11 && x 22) || (x 12 && x 14) || (x 12 && x 20) || (x 12 && x 22) || (x 12 && x 23)
theorem lower35 (k : Nat) (h : HasCircuitSize 24 target k) : 35 ≤ k := by
  have x : ev g16777215 = target := by
    funext x
    change ev (form _) _ = target _
    rw [formEval]
    simp [List.any,target] <;> ac_rfl
  rw [←x] at h
  exact v16777215_35 ⟨checked8384248,checked4124413,checked4128760,checked8388600,checked12517373,checked12582909,checked16773119,checked16777215⟩ k h
end PEqualNP.Outside.FormReplay9829
