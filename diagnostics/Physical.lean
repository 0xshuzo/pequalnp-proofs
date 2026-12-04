import PEqualNP.Defs

set_option Elab.async false

namespace PEqualNP.Outside.SixInput139094
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [0, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [10, 1]⟩, ⟨.and, [11, 7]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [13, 0]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 14]⟩, ⟨.or, [17, 12]⟩], 18⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g h
  simp only [witness,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.SixInput139094

open PEqualNP.Outside.SixInput139094 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.control13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15300079014303681194 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  refine ⟨witness, fan, by decide +kernel, ?_⟩
  decide +kernel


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


end PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.Pin139094
open PEqualNP.MetaComplexity
def goal6 (x : Fin 6 → Bool) := (15300079014303681194 : Nat).testBit (tableIndex x)
def goal5 (x : Fin 5 → Bool) := (3570195146 : Nat).testBit (tableIndex x)
def move : Fin 6 → Fin 6 := ![0,1,2,5,3,4]
def permuted (x : Fin 6 → Bool) := goal6 (x ∘ move)
def board {n : Nat} (a : Nat) (i : Fin n) : Bool := a.testBit i.val
theorem pin (s : Nat) (h : HasCircuitSize 6 goal6 (s+1)) : HasCircuitSize 5 goal5 s := by
  have renamed : HasCircuitSize 6 permuted (s+1) :=
    PEqualNP.MetaComplexity.Helpers.PermInputs.relabel_size move goal6 (s+1) h
  have hd : ∃ x : Fin 6 → Bool, permuted (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permuted x :=
    ⟨board 5, by decide +kernel⟩
  have hn : ∃ y y' : Fin 5 → Bool, permuted (Fin.snoc y true) ≠ permuted (Fin.snoc y' true) :=
    ⟨board 0,board 1, by decide +kernel⟩
  have el := PEqualNP.MetaComplexity.Helpers.gate_elim 5 permuted true s hd hn renamed
  have eq : (fun y : Fin 5 → Bool => permuted (Fin.snoc y true)) = goal5 := by
    funext y
    exact (by decide +kernel : ∀ a : Fin 5 → Bool, permuted (Fin.snoc a true) = goal5 a) y
  rwa [eq] at el

theorem refutation_of_five (no : ¬ HasCircuitSize 5 goal5 11) : ¬ HasCircuitSize 6 goal6 12 :=
  fun h => no (pin 11 h)
end PEqualNP.Outside.Pin139094

theorem PEqualNP.Outside.face11 :
  PEqualNP.MetaComplexity.HasCircuitSize 5 PEqualNP.Outside.Pin139094.goal5 12 :=
  PEqualNP.Outside.Pin139094.pin 12 PEqualNP.Outside.control13

namespace PEqualNP.Outside.Core139094
variable {R : ℕ → ℕ}
def bigNat_0 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff00000000)
def bigNat_1 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x800080008000 64) 0x8000800080008000) 64) 0x8000800080008000) 64) 0x8000800080008000) 64) 0x8000800000000000)
def bigNat_2 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2000080002000080 64) 0x20000800020000) 64) 0x8000200008000200) 64) 0x80002000080002) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0)
def bigNat_3 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fffdffff7fffc0 64) 0x7fffc00007fff) 64) 0xc00007fffc000000) 64) 0x1ffff000000000) 64) 0x1d521d521d52) 64) 0x1d521d521d521d52) 64) 0x1d521d521d521d52) 64) 0x1d521d521d521d52) 64) 0x1d521d5200000000) 64) 0x1153b454ed153b45) 64) 0x4ed153b454ed153b) 64) 0x454ed153b454ed15) 64) 0x3b454ed153b454ed) 64) 0x153b7fff00000000) 64) 0x7fff00007fff) 64) 0x7fff00000000) 64) 0x7fff7fff7fff0000) 64) 0x7fff7fffaaaaaaaa)
def bigNat_4 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff000000 64) 0x0) 64) 0x1ffff00) 64) 0x1ffff) 64) 0x80888088808) 64) 0x8808880888088808) 64) 0x8808880888088808) 64) 0x8808880888088808) 64) 0x8808880880000000) 64) 0x1bfae6feb9bfae6f) 64) 0xeb9bfae6feb9bfae) 64) 0x6feb9bfae6feb9bf) 64) 0xae6feb9bfae6feb9) 64) 0xbfae7fff7fff0000) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff0000) 64) 0x7fff00007fff7fff) 64) 0x7fff0000cccccccc)
def bigNat_5 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fffc0000000000 64) 0x7fffdffff0000) 64) 0x7fffc000000) 64) 0x1ffff7fffc0000) 64) 0x119311931193) 64) 0x1193119311931193) 64) 0x1193119311931193) 64) 0x1193119311931193) 64) 0x1193119300000000) 64) 0x1d9cc76731d9cc76) 64) 0x731d9cc76731d9cc) 64) 0x76731d9cc76731d9) 64) 0xcc76731d9cc76731) 64) 0xd9cc7fff7fff7fff) 64) 0x7fff7fff0000) 64) 0x7fff7fff7fff) 64) 0x7fff7fff) 64) 0xf0f0f0f0)
def bigNat_6 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fffdffff7fffdf 64) 0xfff0000000000000) 64) 0x7fffdffff7f) 64) 0xffc0000000000000) 64) 0x1e1c1e1c1e1c) 64) 0x1e1c1e1c1e1c1e1c) 64) 0x1e1c1e1c1e1c1e1c) 64) 0x1e1c1e1c1e1c1e1c) 64) 0x1e1c1e1c00000000) 64) 0x1e1f0787c1e1f078) 64) 0x7c1e1f0787c1e1f0) 64) 0x787c1e1f0787c1e1) 64) 0xf0787c1e1f0787c1) 64) 0xe1f07fff7fff7fff) 64) 0x7fff000000000000) 64) 0x7fff7fff7fff) 64) 0x7fff7fff00000000) 64) 0xff00ff00)
def bigNat_7 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fffdffff7fffdf 64) 0xfff7fffdffff7fff) 64) 0xdffff00000000000) 64) 0x0) 64) 0x1fe01fe01fe0) 64) 0x1fe01fe01fe01fe0) 64) 0x1fe01fe01fe01fe0) 64) 0x1fe01fe01fe01fe0) 64) 0x1fe01fe000000000) 64) 0x1fe007f801fe007f) 64) 0x801fe007f801fe00) 64) 0x7f801fe007f801fe) 64) 0x7f801fe007f801) 64) 0xfe007fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff000000000000) 64) 0x0) 64) 0xffff0000)
def bigNat_8 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fffd4ccdaca)
def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b
lemma op_comm (d : Bool) (a b : ℕ) : op d a b = op d b a := by
  cases d <;> simp [op, Nat.and_comm, Nat.or_comm]
lemma op_bit (d : Bool) (a b i : ℕ) : (op d a b).testBit i =
    bif d then a.testBit i || b.testBit i else a.testBit i && b.testBit i := by
  cases d <;> simp [op]
lemma op_self (d : Bool) (a : ℕ) : op d a a = a := by cases d <;> simp [op]
def Al (R : ℕ → ℕ) (d : Bool) (a b : ℕ) : Prop := (R a &&& R b) ≤ (bif d then 1 else 0)
lemma Al.symm {d : Bool} {a b : ℕ} (h : Al R d a b) : Al R d b a := by unfold Al at *; rwa [Nat.and_comm]
def Z0 : ℕ → ℕ := fun _ => 0
lemma al0 (d : Bool) (a b : ℕ) : Al Z0 d a b := by simp [Al, Z0]
inductive Sol (m T : ℕ) : ℕ → Set ℕ → Prop
  | done {q : ℕ} {S : Set ℕ} : T ∈ S → Sol m T q S
  | un {q : ℕ} {S : Set ℕ} {a : ℕ} : a ∈ S → Sol m T q (insert (a ^^^ m) S) → Sol m T (q + 1) S
  | bi {q : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S →
      Sol m T q (insert (op d a b) S) → Sol m T (q + 1) S
lemma Sol.mono {m T q : ℕ} {S : Set ℕ} (h : Sol m T q S) :
    ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → Sol m T q' S' := by
  induction h with
  | done h => intro q' S' _ hs; exact .done (hs h)
  | un h _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .un (hs h) (ih (by omega) (Set.insert_subset_insert hs))
  | bi h1 h2 _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .bi (hs h1) (hs h2) (ih (by omega) (Set.insert_subset_insert hs))
inductive Live (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : Live R m T 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : Live R m T k t (insert (a ^^^ m) U) →
      Live R m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → Al R d a b → Live R m T k t (insert (op d a b) U) →
      Live R m T (k + 1) t (insert a (insert b U))
lemma Live.sol {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Sol m T k (S : Set ℕ) := by
  induction h with
  | stop => exact .done (Finset.mem_coe.2 (Finset.mem_singleton_self T))
  | @un k t a U _ ih =>
    refine .un (a := a) (Finset.mem_coe.2 (Finset.mem_insert_self a U)) (ih.mono le_rfl ?_)
    intro x hx
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hx) with rfl | hx
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Finset.mem_coe.2 (Finset.mem_insert_of_mem hx))
  | @bi k t d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (Finset.mem_coe.2 (Finset.mem_insert_self a _))
      (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_insert_self b U))) (ih.mono le_rfl ?_)
    intro x hx
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hx) with rfl | hx
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)))
lemma Sol.live {m T q : ℕ} {S : Set ℕ} (h : Sol m T q S) :
    ∃ k ≤ q, ∃ t, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live Z0 m T k t S0 := by
  induction h with
  | @done q S h => exact ⟨0, Nat.zero_le q, 0, {T}, by simpa only [Finset.coe_singleton, Set.singleton_subset_iff] using h, .stop⟩
  | @un q S a ha _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k + 1, Nat.succ_le_succ hk, t + 1, insert a (S1.erase (a ^^^ m)), ?_, .un (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hx
      rcases hx with rfl | ⟨h1, h2⟩
      · exact ha
      · exact (hs h2).resolve_left h1
    · exact ⟨k, Nat.le_succ_of_le hk, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
  | @bi q S d a b ha hb _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k, Nat.le_succ_of_le hk, t, S1, fun x hx => (hs hx).elim (fun e => e ▸ ha) id, hl⟩
      refine ⟨k + 1, Nat.succ_le_succ hk, t, insert a (insert b (S1.erase (op d a b))), ?_, .bi hab (al0 _ _ _) (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hx
      rcases hx with rfl | rfl | ⟨h1, h2⟩
      · exact ha
      · exact hb
      · exact (hs h2).resolve_left h1
    · exact ⟨k, Nat.le_succ_of_le hk, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
def C (m : ℕ) (S : Set ℕ) : Set ℕ := S ∪ {0, m}
lemma C_mono {m : ℕ} {S S' : Set ℕ} (h : S ⊆ S') : C m S ⊆ C m S' := Set.union_subset_union_left _ h
lemma sub_C (m : ℕ) (S : Set ℕ) : S ⊆ C m S := Set.subset_union_left
def Un (m a : ℕ) (S S' : Finset ℕ) : Prop := ∃ U, S = insert a U ∧ S' = insert (a ^^^ m) U
def Bi (R : ℕ → ℕ) (d : Bool) (a b : ℕ) (S S' : Finset ℕ) : Prop :=
  a ≠ b ∧ ∃ U, S = insert a (insert b U) ∧ S' = insert (op d a b) U ∧ Al R d a b
lemma Un.live {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) (t + 1) S := by obtain ⟨U, rfl, rfl⟩ := h; exact .un hl
lemma Bi.live {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) t S := by obtain ⟨hab, U, rfl, rfl, hal⟩ := h; exact .bi hab hal hl
lemma Bi.symm {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') : Bi R d b a S S' := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  exact ⟨hab.symm, U, Finset.insert_comm _ _ _, by rw [op_comm], hal.symm⟩
lemma Un.sub {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') : a ∈ S ∧ S' ⊆ insert (a ^^^ m) S := by
  obtain ⟨U, rfl, rfl⟩ := h
  exact ⟨by simp, Finset.insert_subset_insert _ (Finset.subset_insert _ _)⟩
lemma Bi.sub {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') :
    a ∈ S ∧ b ∈ S ∧ S' ⊆ insert (op d a b) S := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  refine ⟨by simp, by simp, Finset.insert_subset_insert _ ?_⟩
  intro x hx; simp [hx]
def Min (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) : Prop := Live R m T k t S ∧ ∀ q < k, ¬ Sol m T q (C m S)
lemma Un.sol {m T a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol m T q (C m S')) :
    Sol m T (q + 1) (C m S) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (a := a) (sub_C _ _ (by simpa using ha)) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Bi.sol {m T a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol m T q (C m S')) :
    Sol m T (q + 1) (C m S) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (a := a) (b := b) (sub_C _ _ (by simpa using ha)) (sub_C _ _ (by simpa using hb)) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Un.min {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Bi.min {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Un.fresh {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol m T q (C m S)) : a ^^^ m ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Bi.fresh {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol m T q (C m S)) : op d a b ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Min.size {m T : ℕ} : ∀ {k t : ℕ} {S : Finset ℕ}, Min R m T k t S → S.card + t ≤ k + 1 ∧ t ≤ k := by
  intro k t S ⟨hl, hm⟩
  induction hl with
  | stop => simp
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have ih := ih (hu.min hl hm).2
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have ih := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
def phi (a n : ℕ) (X : Finset ℕ) : Finset ℕ := insert a (X.erase n)
lemma phi_un {m a n c : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (h1 : c ≠ n) (h2 : c ^^^ m ≠ n) :
    Un m c (phi a n X) (phi a n X') := by
  obtain ⟨U, rfl, rfl⟩ := h
  refine ⟨insert a (U.erase n), ?_, ?_⟩ <;> ext x <;>
    simp only [phi, Finset.mem_insert, Finset.mem_erase, ne_eq]
  · constructor
    · rintro (rfl | ⟨hne, rfl | hx⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hne, hx⟩)
    · rintro (rfl | rfl | ⟨hne, hx⟩)
      · exact Or.inr ⟨h1, Or.inl rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hne, Or.inr hx⟩
  · constructor
    · rintro (rfl | ⟨hne, rfl | hx⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hne, hx⟩)
    · rintro (rfl | rfl | ⟨hne, hx⟩)
      · exact Or.inr ⟨h2, Or.inl rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hne, Or.inr hx⟩
lemma phi_bi {a n b c : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (h1 : b ≠ n) (h2 : c ≠ n)
    (h3 : op d b c ≠ n) : Bi R d b c (phi a n X) (phi a n X') := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  refine ⟨hab, insert a (U.erase n), ?_, ?_, hal⟩ <;> ext x <;>
    simp only [phi, Finset.mem_insert, Finset.mem_erase, ne_eq]
  · constructor
    · rintro (rfl | ⟨hne, rfl | rfl | hx⟩)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨hne, hx⟩))
    · rintro (rfl | rfl | rfl | ⟨hne, hx⟩)
      · exact Or.inr ⟨h1, Or.inl rfl⟩
      · exact Or.inr ⟨h2, Or.inr (Or.inl rfl)⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hne, Or.inr (Or.inr hx)⟩
  · constructor
    · rintro (rfl | ⟨hne, rfl | hx⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hne, hx⟩)
    · rintro (rfl | rfl | ⟨hne, hx⟩)
      · exact Or.inr ⟨h3, Or.inl rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hne, Or.inr hx⟩
lemma phi_back {m a : ℕ} {X : Finset ℕ} (h : a ^^^ m ∈ X) : Un m a (phi a (a ^^^ m) X) X :=
  ⟨X.erase (a ^^^ m), rfl, by rw [Finset.insert_erase h]⟩
lemma phi_start {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hn : a ^^^ m ∉ S) : phi a (a ^^^ m) S' = S := by
  obtain ⟨U, rfl, rfl⟩ := h
  simp at hn
  simp [phi, hn.2]
lemma un_keep {m c n : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (hn : n ∈ X) (h1 : c ≠ n) : n ∈ X' := by
  obtain ⟨U, rfl, rfl⟩ := h
  simp at hn ⊢; exact Or.inr (hn.resolve_left (Ne.symm h1))
lemma bi_keep {b c n : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (hn : n ∈ X) (h1 : b ≠ n)
    (h2 : c ≠ n) : n ∈ X' := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  simp at hn ⊢; rcases hn with h | h | h
  · exact absurd h.symm h1
  · exact absurd h.symm h2
  · exact Or.inr h
lemma first_move {m T : ℕ} : ∀ (k t : ℕ) (S : Finset ℕ), Min R m T k t S → 2 ≤ S.card →
    (∃ k0 d a b S1, k = k0 + 1 ∧ Bi R d a b S S1 ∧ Live R m T k0 t S1) ∨
    (∃ k0 t0 a d c S1 S2, k = k0 + 2 ∧ t = t0 + 1 ∧ Un m a S S1 ∧ Bi R d (a ^^^ m) c S1 S2 ∧ Live R m T k0 t0 S2) ∨
    (∃ k0 t0 a a' d S1 S2 S3, k = k0 + 3 ∧ t = t0 + 2 ∧ Un m a S S1 ∧ a' ≠ a ^^^ m ∧ Un m a' S1 S2 ∧
      Bi R d (a ^^^ m) (a' ^^^ m) S2 S3 ∧ Live R m T k0 t0 S3) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro t S hS hc
  obtain ⟨hl, hm⟩ := hS
  cases hl with
  | stop => simp at hc
  | @bi k t d a b U hab hal hl => exact Or.inl ⟨k, d, a, b, _, rfl, ⟨hab, U, rfl, rfl, hal⟩, hl⟩
  | @un k t a U hl =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have hf := hu.fresh hl hm
    have hn : a ^^^ m ∉ insert a U := fun h => hf (sub_C _ _ (by simpa using h))
    have hmin := hu.min hl hm
    have hxx : ∀ c : ℕ, c ^^^ m ^^^ m = c := fun c => by simp
    have hc' : 2 ≤ (insert (a ^^^ m) U).card := by
      have h1 := Finset.card_insert_le a U
      rw [Finset.card_insert_of_notMem (fun h => hn (by simp [h]))]; omega
    generalize hS1 : insert (a ^^^ m) U = S1 at *
    have hnS1 : a ^^^ m ∈ S1 := by rw [← hS1]; simp
    have hst := phi_start hu hn
    have dbl : ∀ {c k2 t2 S2}, Un m c S1 S2 → Live R m T k2 t2 S2 → k = k2 + 1 → c ≠ a ^^^ m ∧ c ^^^ m ≠ a ^^^ m := by
      intro c k2 t2 S2 h2 hl2 hk
      constructor
      · rintro rfl
        have hsub := h2.sub.2
        rw [hxx] at hsub
        apply hm (k2 + 1) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (hl2.sol.mono le_rfl fun x hx => ?_)
        have h3 := hsub hx
        have h4 : x ∈ insert a (insert (a ^^^ m) U) := by rw [hS1]; exact h3
        simp at h4
        rcases h4 with rfl | rfl | h4
        · exact Or.inr (sub_C _ _ (by simp))
        · exact Or.inl rfl
        · exact Or.inr (sub_C _ _ (by simp [h4]))
      · intro e
        exact h2.fresh hl2 (by rw [← hk]; exact hmin.2) (sub_C _ _ (by rw [e]; simpa using hnS1))
    rcases ih k (by omega) t S1 hmin hc' with
      ⟨k0, d, x, y, S2, rfl, hb, hl2⟩ | ⟨k0, t0, c, d, y, S2, S3, rfl, rfl, h1, hb, hl2⟩ |
      ⟨k0, t0, c, c', d, S2, S3, S4, rfl, rfl, h1, hne, h2, hb, hl2⟩
    · by_cases hx : x = a ^^^ m
      · subst hx; exact Or.inr (Or.inl ⟨k0, t, a, d, y, S1, S2, rfl, rfl, hu, hb, hl2⟩)
      by_cases hy : y = a ^^^ m
      · subst hy; exact Or.inr (Or.inl ⟨k0, t, a, d, x, S1, S2, rfl, rfl, hu, hb.symm, hl2⟩)
      have hg : op d x y ≠ a ^^^ m := fun e => hb.fresh hl2 hmin.2 (sub_C _ _ (by rw [e]; simpa using hnS1))
      refine Or.inl ⟨k0 + 1, d, x, y, phi a (a ^^^ m) S2, rfl, ?_, ?_⟩
      · rw [← hst]; exact phi_bi hb hx hy hg
      · exact (phi_back (bi_keep hb hnS1 hx hy)).live hl2
    · have hb1 := hb.live hl2
      obtain ⟨n1, n2⟩ := dbl h1 hb1 rfl
      have hm2 := h1.min hb1 hmin.2
      by_cases hy : y = a ^^^ m
      · subst hy
        exact Or.inr (Or.inr ⟨k0, t0, a, c, d, S1, S2, S3, rfl, rfl, hu, n1, h1, hb.symm, hl2⟩)
      have hk2 := un_keep h1 hnS1 n1
      have hg : op d (c ^^^ m) y ≠ a ^^^ m := fun e => hb.fresh hl2 hm2.2 (sub_C _ _ (by rw [e]; simpa using hk2))
      refine Or.inr (Or.inl ⟨k0 + 1, t0 + 1, c, d, y, phi a (a ^^^ m) S2, phi a (a ^^^ m) S3, rfl, rfl, ?_, phi_bi hb n2 hy hg, ?_⟩)
      · rw [← hst]; exact phi_un h1 n1 n2
      · exact (phi_back (bi_keep hb hk2 n2 hy)).live hl2
    · have hb1 := hb.live hl2
      have hb2 := h2.live hb1
      obtain ⟨n1, n2⟩ := dbl h1 hb2 rfl
      have hm2 := h1.min hb2 hmin.2
      have hk2 := un_keep h1 hnS1 n1
      have hm3 := h2.min hb1 hm2.2
      have n3 : c' ≠ a ^^^ m := by
        rintro rfl
        have hsub := h2.sub.2
        rw [hxx] at hsub
        obtain ⟨hcS, hsub1⟩ := h1.sub
        have hcS' : c ∈ insert a U := by
          have : c ∈ insert (a ^^^ m) U := by rw [hS1]; exact hcS
          simp at this ⊢; exact Or.inr (this.resolve_left n1)
        apply hm (k0 + 1 + 1 + 1) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (.un (a := c) (Or.inr (sub_C _ _ (by simpa using hcS'))) (hb1.sol.mono le_rfl fun x hx => ?_))
        have h3 : x = a ∨ x = c ^^^ m ∨ x ∈ S1 := by
          have := hsub hx; simp at this
          rcases this with h | h
          · exact Or.inl h
          · have := hsub1 h; simp at this; exact Or.inr this
        rcases h3 with rfl | rfl | h3
        · exact Or.inr (Or.inr (sub_C _ _ (by simp)))
        · exact Or.inl rfl
        · rw [← hS1] at h3; simp at h3
          rcases h3 with rfl | h3
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (sub_C _ _ (by simp [h3])))
      have n4 : c' ^^^ m ≠ a ^^^ m := fun e => h2.fresh hb1 hm2.2 (sub_C _ _ (by rw [e]; simpa using hk2))
      have hk3 := un_keep h2 hk2 n3
      have hg : op d (c ^^^ m) (c' ^^^ m) ≠ a ^^^ m := fun e => hb.fresh hl2 hm3.2 (sub_C _ _ (by rw [e]; simpa using hk3))
      refine Or.inr (Or.inr ⟨k0 + 1, t0 + 1, c, c', d, phi a (a ^^^ m) S2, phi a (a ^^^ m) S3, phi a (a ^^^ m) S4, rfl, rfl, ?_, hne,
        phi_un h2 n3 n4, phi_bi hb n2 n4 hg, ?_⟩)
      · rw [← hst]; exact phi_un h1 n1 n2
      · exact (phi_back (bi_keep hb hk3 n2 n4)).live hl2
lemma and_op (d : Bool) (a b n : ℕ) : op d a b &&& n = op d (a &&& n) (b &&& n) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases d <;> simp only [Nat.testBit_and, op_bit, Bool.cond_true, Bool.cond_false] <;>
    cases a.testBit i <;> cases b.testBit i <;> cases n.testBit i <;> rfl
lemma and_neg {m n : ℕ} (hn : n &&& m = n) (a : ℕ) : (a ^^^ m) &&& n = (a &&& n) ^^^ n := by
  apply Nat.eq_of_testBit_eq; intro i
  have h := congrArg (fun x => x.testBit i) hn
  simp only [Nat.testBit_and] at h ⊢
  rw [Nat.testBit_xor, Nat.testBit_xor]
  cases ha : a.testBit i <;> cases hm : m.testBit i <;> cases hn' : n.testBit i <;> simp_all
abbrev Cst (n x : ℕ) : Prop := x &&& n = 0 ∨ x &&& n = n
def Im (n : ℕ) (S : Finset ℕ) : Set ℕ := (fun x => x &&& n) '' (S : Set ℕ)
lemma Im_mem {n x : ℕ} {S : Finset ℕ} (h : x ∈ S) : x &&& n ∈ C n (Im n S) := Or.inl ⟨x, by simpa using h, rfl⟩
lemma Cst_mem {n x : ℕ} {S : Set ℕ} (h : Cst n x) : x &&& n ∈ C n S := by
  rcases h with h | h <;> simp [C, h]
lemma Cst_neg {m n a : ℕ} (hn : n &&& m = n) : Cst n (a ^^^ m) ↔ Cst n a := by
  unfold Cst; rw [and_neg hn]
  constructor
  · rintro (h | h)
    · right; have := congrArg (· ^^^ n) h; simpa using this
    · left; have := congrArg (· ^^^ n) h; simpa using this
  · rintro (h | h) <;> simp [h]
lemma op_cst {n a b : ℕ} (d : Bool) (ha : Cst n a) :
    op d a b &&& n = 0 ∨ op d a b &&& n = n ∨ op d a b &&& n = b &&& n := by
  rw [and_op]
  rcases ha with h | h <;> rw [h] <;> cases d
  · left; simp [op]
  · right; right; simp [op]
  · right; right; apply Nat.eq_of_testBit_eq; intro i; simp [op]
  · right; left; apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma op_cst2 {n a b : ℕ} (d : Bool) (ha : Cst n a) (hb : Cst n b) : Cst n (op d a b) := by
  rcases op_cst (b := b) d ha with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · unfold Cst at hb ⊢; rw [h]; exact hb
lemma op_cst_mem {n a b : ℕ} {S : Finset ℕ} (d : Bool) (h : Cst n a ∨ Cst n b) (ha : a ∈ S) (hb : b ∈ S) :
    op d a b &&& n ∈ C n (Im n S) := by
  rcases h with h | h
  · rcases op_cst (b := b) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem hb
  · rw [op_comm]
    rcases op_cst (b := a) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem ha
lemma C_Im_sub {n g : ℕ} {S S' : Finset ℕ} {Q : Set ℕ} (h : S' ⊆ insert g S) (hg : g &&& n ∈ Q)
    (hQ : C n (Im n S) ⊆ Q) : C n (Im n S') ⊆ Q := by
  rintro x (⟨y, hy, rfl⟩ | hx)
  · have := h hy; simp at this
    rcases this with rfl | h'
    · exact hg
    · exact hQ (Im_mem h')
  · exact hQ (Or.inr hx)
section proj
variable {m T n : ℕ} (hn : n &&& m = n)
include hn
lemma Un.im {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol n (T &&& n) q (C n (Im n S'))) :
    Sol n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (Im_mem ha) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_neg hn]; exact Or.inl rfl
omit hn in
lemma Bi.im {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol n (T &&& n) q (C n (Im n S'))) :
    Sol n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl
lemma Un.kill {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hc : Cst n a) (hs : Sol n (T &&& n) q (C n (Im n S'))) :
    Sol n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.kill {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : Sol n (T &&& n) q (C n (Im n S'))) : Sol n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.const (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) {k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) :
    ∃ q, q + (S.filter (Cst n)).card ≤ k ∧ Sol n (T &&& n) q (C n (Im n S)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop =>
    refine ⟨0, ?_, .done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]; · simp
    intro x hx; simp only [Finset.mem_singleton] at hx; subst hx
    rintro (h | h); exacts [hT0 h, hT1 h]
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have h1 : (U.filter (Cst n)).card ≤ ((insert (a ^^^ m) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    by_cases hc : Cst n a
    · refine ⟨q, ?_, hu.kill hn hc hs⟩
      rw [Finset.filter_insert, ite_eq_left hc]
      have := Finset.card_insert_le a (U.filter (Cst n)); omega
    · refine ⟨q + 1, ?_, hu.im hn hs⟩
      rw [Finset.filter_insert, ite_eq_right hc]; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    have ca := Finset.card_insert_le a (U.filter (Cst n))
    have cb := Finset.card_insert_le b (U.filter (Cst n))
    by_cases hca : Cst n a
    · refine ⟨q, ?_, hu.kill (Or.inl hca) hs⟩
      rw [Finset.filter_insert, ite_eq_left hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · rw [ite_eq_left hcb]
        rw [Finset.filter_insert, ite_eq_left (op_cst2 d hca hcb), Finset.card_insert_of_notMem (by simp [hf])] at hq
        have := Finset.card_insert_le a (insert b (U.filter (Cst n))); omega
      · rw [ite_eq_right hcb]; omega
    · rw [Finset.filter_insert, ite_eq_right hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · refine ⟨q, ?_, hu.kill (Or.inr hcb) hs⟩
        rw [ite_eq_left hcb]; omega
      · refine ⟨q + 1, ?_, hu.im hs⟩
        rw [ite_eq_right hcb]; omega
end proj
lemma Min.proper {m T k t : ℕ} (hT : T &&& m = T) (hT0 : T ≠ 0) (hT1 : T ≠ m) {S : Finset ℕ} (hS : ∀ x ∈ S, x &&& m = x)
    (h : Min R m T k t S) : 0 ∉ S ∧ m ∉ S := by
  obtain ⟨q, hq, hs⟩ := h.const (n := m) (by simp) (by rwa [hT]) (by rwa [hT])
  have hi : Im m S = (S : Set ℕ) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; have := hS y hy; simp only; rw [this]; exact hy
    · intro hx; exact ⟨x, hx, hS x hx⟩
  rw [hi, hT] at hs
  have key : ∀ x ∈ S, ¬ Cst m x := by
    intro x hx hc
    have : 0 < (S.filter (Cst m)).card := Finset.card_pos.2 ⟨x, by simp [hx, hc]⟩
    exact h.2 q (by omega) hs
  exact ⟨fun h0 => key 0 h0 (Or.inl (by simp)), fun h1 => key m h1 (Or.inr (by simp))⟩
def sepb (N : ℕ) (d : Bool) (w i : ℕ) : Bool :=
  bif d then xor (w.testBit i) (w.testBit (N + i)) else w.testBit i && !w.testBit (N + i)
def pos' (t : ℕ) : Bool := decide (0 < t)
section cov
variable {N m T i : ℕ} (m1 : m.testBit i = true) (m2 : m.testBit (N + i) = true)
  (t1 : T.testBit i = true) (t2 : T.testBit (N + i) = false)
include t1 t2 m1 m2
lemma Live.cov {k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : ∃ w ∈ S, sepb N (pos' t) w i = true := by
  induction h with
  | stop => exact ⟨T, by simp, by simp [sepb, pos', t1, t2]⟩
  | @un k t a U _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    have weak : sepb N true w i = true := by
      revert hs; cases pos' t <;> simp only [sepb, Bool.cond_true, Bool.cond_false] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨a, Finset.mem_insert_self a U, ?_⟩
      revert weak; simp [sepb, pos', m1, m2]
    · exact ⟨w, by simp [hw], by simpa [pos'] using weak⟩
  | @bi k t d a b U _ _ _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    simp at hw
    rcases hw with rfl | hw
    · by_cases ha : sepb N (pos' t) a i = true
      · exact ⟨a, by simp, ha⟩
      · refine ⟨b, by simp, ?_⟩
        revert hs ha
        unfold sepb; simp only [op_bit]
        cases pos' t <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact ⟨w, by simp [hw], hs⟩
end cov
def Uq (N : ℕ) (e : Bool) (S : Finset ℕ) (a i : ℕ) : Prop :=
  sepb N e a i = true ∧ ∀ c ∈ S, c ≠ a → sepb N e c i = false
lemma sepb_weak {N w i : ℕ} (e : Bool) (h : sepb N e w i = true) : sepb N true w i = true := by
  revert h; cases e <;> simp only [sepb, Bool.cond_true, Bool.cond_false] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
section rect
variable {N m T : ℕ}
def Lg (N m T i : ℕ) : Prop := m.testBit i = true ∧ m.testBit (N + i) = true ∧ T.testBit i = true ∧ T.testBit (N + i) = false
lemma bi_uq {a b k t c i : ℕ} {d e : Bool} {U : Finset ℕ} (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (ha : a ∉ U) (hb : b ∉ U) (hi : Lg N m T i)
    (hc : c ∈ insert a (insert b U)) (h : Uq N e (insert a (insert b U)) c i) :
    Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i := by
  obtain ⟨w, hw, hs⟩ := hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hs : sepb N e w i = true := by
    rcases he with rfl | rfl
    · exact sepb_weak _ hs
    · exact hs
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc]
    have hU : ∀ x ∈ U, sepb N e x i = false := by
      intro x hx
      refine h.2 x (by simp [hx]) ?_
      rintro rfl
      rcases hcc with rfl | rfl; exacts [ha hx, hb hx]
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp at hx; exact hU x (hx.resolve_left hne)
    · rw [hU w hw] at hs; simp at hs
  · rw [ite_eq_right hcc]
    push Not at hcc
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · have h1 := h.2 a (by simp) (Ne.symm hcc.1)
      have h2 := h.2 b (by simp) (Ne.symm hcc.2)
      revert h1 h2; unfold sepb; simp only [op_bit]
      cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact h.2 x (by simp [hx]) hne
lemma un_uq {a c i : ℕ} {U : Finset ℕ} (hi : Lg N m T i) (ha : a ∉ U)
    (hc : c ∈ insert a U) (h : Uq N true (insert a U) c i) :
    Uq N true (insert (a ^^^ m) U) (if c = a then a ^^^ m else c) i := by
  have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
  by_cases hcc : c = a
  · rw [ite_eq_left hcc]; subst hcc
    refine ⟨by rw [hn]; exact h.1, fun x hx hne => ?_⟩
    simp at hx
    exact h.2 x (by simp [hx.resolve_left hne]) (fun e => ha (e ▸ hx.resolve_left hne))
  · rw [ite_eq_right hcc]
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · rw [hn]; exact h.2 a (by simp) (Ne.symm hcc)
    · exact h.2 x (by simp [hx]) hne
lemma phi_mem {x y g c : ℕ} {U : Finset ℕ} (hc : c ∈ insert x (insert y U)) :
    (if c = x ∨ c = y then g else c) ∈ insert g U := by
  split_ifs with h
  · exact Finset.mem_insert_self g U
  · simp only [Finset.mem_insert] at hc ⊢
    rcases hc with rfl | rfl | hc
    · exact absurd (Or.inl rfl) h
    · exact absurd (Or.inr rfl) h
    · exact Or.inr hc
lemma phi_ne {x y g a b : ℕ} {U : Finset ℕ} (hg : g ∉ U) (ha : a ∈ insert x (insert y U)) (hb : b ∈ insert x (insert y U))
    (hab : a ≠ b) (h : ¬ ((a = x ∨ a = y) ∧ (b = x ∨ b = y))) :
    (if a = x ∨ a = y then g else a) ≠ (if b = x ∨ b = y then g else b) := by
  simp only [Finset.mem_insert] at ha hb
  split_ifs with p q q
  · exact absurd ⟨p, q⟩ h
  · rintro rfl; rcases hb with h' | h' | h'; exact q (Or.inl h'); exact q (Or.inr h'); exact hg h'
  · rintro rfl; rcases ha with h' | h' | h'; exact p (Or.inl h'); exact p (Or.inr h'); exact hg h'
  · exact hab
lemma bi_tight {a b k t : ℕ} {d : Bool} {U : Finset ℕ} (hab : a ≠ b) (hal : Al R d a b) (hl : Live R m T k t (insert (op d a b) U))
    (hm : ∀ q < k + 1, ¬ Sol m T q (C m ((insert a (insert b U) : Finset ℕ) : Set ℕ)))
    (hc : (insert a (insert b U)).card + t = k + 2) :
    a ∉ U ∧ b ∉ U ∧ op d a b ∉ U ∧ (insert (op d a b) U).card + t = k + 1 ∧ Min R m T k t (insert (op d a b) U) := by
  have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
  have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have hmin := hu.min hl hm
  have hs := hmin.size.1
  rw [Finset.card_insert_of_notMem hf] at hs ⊢
  have h1 := Finset.card_insert_le a (insert b U)
  have h2 := Finset.card_insert_le b U
  have ha : a ∉ insert b U := fun h => by rw [Finset.insert_eq_of_mem h] at hc; omega
  have hb : b ∉ U := fun h => by rw [Finset.insert_eq_of_mem h] at hc h1; omega
  exact ⟨fun h => ha (by simp [h]), hb, hf, by omega, hmin⟩
lemma un_tight {a k t : ℕ} {U : Finset ℕ} (hl : Live R m T k t (insert (a ^^^ m) U))
    (hm : ∀ q < k + 1, ¬ Sol m T q (C m ((insert a U : Finset ℕ) : Set ℕ)))
    (hc : (insert a U).card + (t + 1) = k + 2) :
    a ∉ U ∧ a ^^^ m ∉ U ∧ (insert (a ^^^ m) U).card + t = k + 1 ∧ Min R m T k t (insert (a ^^^ m) U) := by
  have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
  have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have hmin := hu.min hl hm
  have hs := hmin.size.1
  rw [Finset.card_insert_of_notMem hf] at hs ⊢
  have h1 := Finset.card_insert_le a U
  have ha : a ∉ U := fun h => by rw [Finset.insert_eq_of_mem h] at hc; omega
  exact ⟨ha, hf, by omega, hmin⟩
lemma rect0 {k : ℕ} {S : Finset ℕ} (hl : Live R m T k 0 S) (hm : ∀ q < k, ¬ Sol m T q (C m (S : Set ℕ)))
    (hc : S.card = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N false S a i1 → Uq N false S b i2 → Uq N false S a j1 → Uq N false S b j2 → False := by
  generalize ht : 0 = t at hl
  induction hl with
  | stop => intro a b ha hb hab; simp only [Finset.mem_singleton] at ha hb; exact absurd (ha.trans hb.symm) hab
  | un => omega
  | @bi k t d x y U hxy hal hl ih =>
    subst ht
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by simpa using hc)
    have tr : ∀ {c i}, Lg N m T i → c ∈ insert x (insert y U) → Uq N false (insert x (insert y U)) c i →
        Uq N false (insert (op d x y) U) (if c = x ∨ c = y then op d x y else c) i :=
      fun hi hc h => bi_uq (Or.inr (by simp [pos'])) hl hx hy hi hc h
    by_cases hab' : (a = x ∨ a = y) ∧ (b = x ∨ b = y)
    · have v1 := tr h1 ha u1; have v2 := tr h2 hb u2; have v3 := tr h3 ha u3; have v4 := tr h4 hb u4
      rw [ite_eq_left hab'.1] at v1 v3; rw [ite_eq_left hab'.2] at v2 v4
      have hop : op d x y = op d a b := by
        rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd rfl hab
        · rfl
        · exact op_comm _ _ _
        · exact absurd rfl hab
      rw [hop] at v1 v2 v3 v4
      have e1 := r1 b hb; have e2 := r2 b hb
      have n1 := u1.2 b hb (Ne.symm hab); have n3 := u3.2 b hb (Ne.symm hab)
      have s1 := v1.1; have s3 := v3.1; have s2 := u2.1; have s4 := u4.1
      revert e1 e2 n1 n3 s1 s3 s2 s4
      unfold sepb; simp only [op_bit]
      cases d <;> simp only [Bool.cond_true, Bool.cond_false] at * <;> grind
    · refine ih hmin.2 (by simpa using hc') rfl ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
      · exact phi_mem ha
      · exact phi_mem hb
      · exact phi_ne hg ha hb hab hab'
      · intro w hw; simp only [Finset.mem_insert] at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
        · exact r1 w (by simp [hw])
      · intro w hw; simp only [Finset.mem_insert] at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
        · exact r2 w (by simp [hw])
lemma polar {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol m T q (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i j : ℕ} (h1 : Lg N m T i) (h2 : Lg N m T j) :
    ∀ {a : ℕ}, a ∈ S → Uq N true S a i → Uq N true S a j → a.testBit i = a.testBit j := by
  induction hl with
  | stop => intro a ha _ _; simp only [Finset.mem_singleton] at ha; subst ha; rw [h1.2.2.1, h2.2.2.1]
  | @un k t x U hl ih =>
    intro a ha u1 u2
    obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
    have := ih hmin.2 hc' (a := if a = x then x ^^^ m else a) (by split_ifs with h; exact Finset.mem_insert_self _ _; exact Finset.mem_insert_of_mem ((Finset.mem_insert.1 ha).resolve_left h))
      (un_uq h1 hx ha u1) (un_uq h2 hx ha u2)
    split_ifs at this with h
    · subst h; simpa [h1.1, h2.1] using this
    · exact this
  | @bi k t d x y U hxy hal hl ih =>
    intro a ha u1 u2
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by omega)
    have v1 := bi_uq (Or.inl rfl) hl hx hy h1 ha u1
    have v2 := bi_uq (Or.inl rfl) hl hx hy h2 ha u2
    have := ih hmin.2 hc' (phi_mem ha) v1 v2
    split_ifs at this v1 v2 with h
    · obtain ⟨b, hb, hab, hop⟩ : ∃ b ∈ insert x (insert y U), b ≠ a ∧ op d x y = op d a b := by
        rcases h with rfl | rfl
        · exact ⟨y, by simp, Ne.symm hxy, rfl⟩
        · exact ⟨x, by simp, hxy, op_comm _ _ _⟩
      rw [hop] at this v1 v2
      have n1 := u1.2 b hb hab; have n2 := u2.2 b hb hab
      have s1 := v1.1; have s2 := v2.1; have p1 := u1.1; have p2 := u2.1
      revert this n1 n2 s1 s2 p1 p2
      unfold sepb; simp only [op_bit]
      cases d <;> simp only [Bool.cond_true, Bool.cond_false] at * <;> grind
    · exact this
lemma rect1 {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol m T q (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N true S a i1 → Uq N true S b i2 → Uq N true S a j1 → Uq N true S b j2 → False := by
  induction hl with
  | stop => intro a b ha hb hab; simp only [Finset.mem_singleton] at ha hb; exact absurd (ha.trans hb.symm) hab
  | @un k t x U hl ih =>
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
    refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (un_uq h1 hx ha u1) (un_uq h2 hx hb u2) (un_uq h3 hx ha u3) (un_uq h4 hx hb u4)
    · split_ifs with h; exact Finset.mem_insert_self _ _; exact Finset.mem_insert_of_mem ((Finset.mem_insert.1 ha).resolve_left h)
    · split_ifs with h; exact Finset.mem_insert_self _ _; exact Finset.mem_insert_of_mem ((Finset.mem_insert.1 hb).resolve_left h)
    · split_ifs with p q q
      · exact absurd (p.trans q.symm) hab
      · intro e; simp at hb; rw [← e] at hb; rcases hb with h | h
        · exact q (by rw [← e, h])
        · exact hg h
      · intro e; simp at ha; rw [e] at ha; rcases ha with h | h
        · exact p (by rw [e, h])
        · exact hg h
      · exact hab
    · intro w hw; simp only [Finset.mem_insert] at hw
      rcases hw with rfl | hw
      · simp [r1 x (by simp), h1.1, h2.1]
      · exact r1 w (by simp [hw])
    · intro w hw; simp only [Finset.mem_insert] at hw
      rcases hw with rfl | hw
      · simp [r2 x (by simp), h3.2.1, h4.2.1]
      · exact r2 w (by simp [hw])
  | @bi k t d x y U hxy hal hl ih =>
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by omega)
    have tr : ∀ {c i}, Lg N m T i → c ∈ insert x (insert y U) → Uq N true (insert x (insert y U)) c i →
        Uq N true (insert (op d x y) U) (if c = x ∨ c = y then op d x y else c) i :=
      fun hi hc h => bi_uq (Or.inl rfl) hl hx hy hi hc h
    by_cases hab' : (a = x ∨ a = y) ∧ (b = x ∨ b = y)
    · have v1 := tr h1 ha u1; have v2 := tr h2 hb u2; have v3 := tr h3 ha u3; have v4 := tr h4 hb u4
      rw [ite_eq_left hab'.1] at v1 v3; rw [ite_eq_left hab'.2] at v2 v4
      have hpol := polar hl hmin.2 hc' h1 h3 (by simp) v1 v3
      have hop : op d x y = op d a b := by
        rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd rfl hab
        · rfl
        · exact op_comm _ _ _
        · exact absurd rfl hab
      rw [hop] at v1 v2 v3 v4 hpol
      have e1 := r1 a ha; have e2 := r2 a ha; have e1b := r1 b hb; have e2b := r2 b hb
      have n1 := u1.2 b hb (Ne.symm hab); have n3 := u3.2 b hb (Ne.symm hab)
      have n2 := u2.2 a ha hab; have n4 := u4.2 a ha hab
      have s1 := v1.1; have s3 := v3.1; have s2 := v2.1; have s4 := v4.1
      have p1 := u1.1; have p2 := u2.1; have p3 := u3.1; have p4 := u4.1
      revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 p1 p2 p3 p4 hpol
      unfold sepb; simp only [op_bit]
      cases d <;> simp only [Bool.cond_true, Bool.cond_false] at * <;> grind
    · refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
      · exact phi_mem ha
      · exact phi_mem hb
      · exact phi_ne hg ha hb hab hab'
      · intro w hw; simp only [Finset.mem_insert] at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
        · exact r1 w (by simp [hw])
      · intro w hw; simp only [Finset.mem_insert] at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
        · exact r2 w (by simp [hw])
end rect
section chrom
variable {N m T : ℕ}
def Ht (N m T : ℕ) (e : Bool) (S : Finset ℕ) (a b : ℕ) : Prop := ∃ i1 i2 j1 j2, Lg N m T i1 ∧ Lg N m T i2 ∧ Lg N m T j1 ∧ Lg N m T j2 ∧
  (∀ w ∈ S, w.testBit i1 = w.testBit i2) ∧ (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) ∧
  Uq N e S a i1 ∧ Uq N e S b i2 ∧ Uq N e S a j1 ∧ Uq N e S b j2 ∧ a.testBit i1 = a.testBit j1 ∧ b.testBit i2 = b.testBit j2
lemma Ht.symm {e : Bool} {S : Finset ℕ} {a b : ℕ} (h : Ht N m T e S a b) : Ht N m T e S b a := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  exact ⟨i2, i1, j2, j1, l2, l1, l4, l3, fun w hw => (r1 w hw).symm, fun w hw => (r2 w hw).symm, u2, u1, u4, u3, p2, p1⟩
lemma bi_uq2 {a b k t c i : ℕ} {d e : Bool} {U : Finset ℕ} (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (hi : Lg N m T i) (hc : c ∈ insert a (insert b U)) (h1 : c = a → a ∉ U) (h2 : c = b → b ∉ U)
    (h : Uq N e (insert a (insert b U)) c i) :
    Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i := by
  obtain ⟨w, hw, hs⟩ := hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hs : sepb N e w i = true := by
    rcases he with rfl | rfl
    · exact sepb_weak _ hs
    · exact hs
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc]
    have hcU : c ∉ U := by
      rcases hcc with rfl | rfl; exacts [h1 rfl, h2 rfl]
    have hU : ∀ x ∈ U, sepb N e x i = false := by
      intro x hx
      refine h.2 x (by simp [hx]) ?_
      rintro rfl; exact hcU hx
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp at hx; exact hU x (hx.resolve_left hne)
    · rw [hU w hw] at hs; simp at hs
  · rw [ite_eq_right hcc]
    push Not at hcc
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · have h1 := h.2 a (by simp) (Ne.symm hcc.1)
      have h2 := h.2 b (by simp) (Ne.symm hcc.2)
      revert h1 h2; unfold sepb; simp only [op_bit]
      cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact h.2 x (by simp [hx]) hne
lemma pol_op {a b i : ℕ} {d e : Bool} (ha : sepb N e a i = true) (hb : sepb N e b i = false) (ho : sepb N e (op d a b) i = true) :
    (op d a b).testBit i = a.testBit i := by
  revert ha hb ho; unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
    cases b.testBit (N + i) <;> simp
lemma pol_phi {a b c i : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (h : Uq N e (insert a (insert b U)) c i)
    (hu : Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i) :
    (if c = a ∨ c = b then op d a b else c).testBit i = c.testBit i := by
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc] at hu ⊢
    rcases hcc with rfl | rfl
    · exact pol_op h.1 (h.2 b (by simp) (Ne.symm hab)) hu.1
    · rw [op_comm] at hu ⊢
      exact pol_op h.1 (h.2 a (by simp) hab) hu.1
  · rw [ite_eq_right hcc]
lemma ht_bi {a b k t c1 c2 : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (hc1 : c1 ∈ insert a (insert b U)) (hc2 : c2 ∈ insert a (insert b U))
    (h1 : c1 = a → a ∉ U) (h1' : c1 = b → b ∉ U) (h2 : c2 = a → a ∉ U) (h2' : c2 = b → b ∉ U)
    (h : Ht N m T e (insert a (insert b U)) c1 c2) :
    Ht N m T e (insert (op d a b) U) (if c1 = a ∨ c1 = b then op d a b else c1) (if c2 = a ∨ c2 = b then op d a b else c2) := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have v1 := bi_uq2 he hl l1 hc1 h1 h1' u1
  have v2 := bi_uq2 he hl l2 hc2 h2 h2' u2
  have v3 := bi_uq2 he hl l3 hc1 h1 h1' u3
  have v4 := bi_uq2 he hl l4 hc2 h2 h2' u4
  refine ⟨i1, i2, j1, j2, l1, l2, l3, l4, ?_, ?_, v1, v2, v3, v4, ?_, ?_⟩
  · intro w hw; simp only [Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r1 a (by simp), r1 b (by simp)]
    · exact r1 w (by simp [hw])
  · intro w hw; simp only [Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r2 a (by simp), r2 b (by simp)]
    · exact r2 w (by simp [hw])
  · rw [pol_phi hab u1 v1, pol_phi hab u3 v3, p1]
  · rw [pol_phi hab u2 v2, pol_phi hab u4 v4, p2]
lemma ht_merge {a b k t : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (ha : a ∉ U) (hb : b ∉ U) (h : Ht N m T e (insert a (insert b U)) a b) : False := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have v1 := (bi_uq2 he hl l1 (by simp) (fun _ => ha) (fun _ => hb) u1).1
  have v2 := (bi_uq2 he hl l2 (by simp) (fun _ => ha) (fun _ => hb) u2).1
  have v3 := (bi_uq2 he hl l3 (by simp) (fun _ => ha) (fun _ => hb) u3).1
  have v4 := (bi_uq2 he hl l4 (by simp) (fun _ => ha) (fun _ => hb) u4).1
  simp only [true_or, or_true, ite_true] at v1 v2 v3 v4
  have e1 := r1 a (by simp); have e2 := r2 a (by simp); have e1b := r1 b (by simp); have e2b := r2 b (by simp)
  have n1 := u1.2 b (by simp) (Ne.symm hab); have n3 := u3.2 b (by simp) (Ne.symm hab)
  have n2 := u2.2 a (by simp) hab; have n4 := u4.2 a (by simp) hab
  have s1 := u1.1; have s2 := u2.1; have s3 := u3.1; have s4 := u4.1
  revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2
  unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> simp <;> grind
lemma un_uq2 {a c i : ℕ} {U : Finset ℕ} (hi : Lg N m T i) (h1 : c = a → a ∉ U) (hc : c ∈ insert a U) (h : Uq N true (insert a U) c i) :
    Uq N true (insert (a ^^^ m) U) (if c = a then a ^^^ m else c) i := by
  by_cases hca : c = a
  · exact un_uq hi (h1 hca) hc h
  · rw [ite_eq_right hca]
    have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · rw [hn]; exact h.2 a (by simp) (Ne.symm hca)
    · exact h.2 x (by simp [hx]) hne
lemma ht_un {a c1 c2 : ℕ} {U : Finset ℕ} (hc1 : c1 ∈ insert a U) (hc2 : c2 ∈ insert a U) (h1 : c1 = a → a ∉ U) (h2 : c2 = a → a ∉ U)
    (h : Ht N m T true (insert a U) c1 c2) :
    Ht N m T true (insert (a ^^^ m) U) (if c1 = a then a ^^^ m else c1) (if c2 = a then a ^^^ m else c2) := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have pp : ∀ {c i j : ℕ}, m.testBit i = true → m.testBit j = true → c.testBit i = c.testBit j →
      (if c = a then a ^^^ m else c).testBit i = (if c = a then a ^^^ m else c).testBit j := by
    intro c i j m1 m2 p
    split_ifs with h
    · subst h; simp [m1, m2, p]
    · exact p
  refine ⟨i1, i2, j1, j2, l1, l2, l3, l4, ?_, ?_, un_uq2 l1 h1 hc1 u1, un_uq2 l2 h2 hc2 u2, un_uq2 l3 h1 hc1 u3, un_uq2 l4 h2 hc2 u4,
    pp l1.1 l3.1 p1, pp l2.1 l4.1 p2⟩
  · intro w hw; simp only [Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · simp [r1 a (by simp), l1.1, l2.1]
    · exact r1 w (by simp [hw])
  · intro w hw; simp only [Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · simp [r2 a (by simp), l3.2.1, l4.2.1]
    · exact r2 w (by simp [hw])
lemma chrom {e : Bool} {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol m T q (C m (S : Set ℕ)))
    (he : e = true ∨ t = 0) :
    ∃ (x : ℕ) (f : ℕ → ℕ), S.card + t + x = k + 1 ∧ (∀ a ∈ S, f a ≤ x) ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Ht N m T e S a b → f a ≠ f b := by
  induction hl with
  | stop =>
    refine ⟨0, fun _ => 0, by simp, by simp, ?_⟩
    intro a ha b hb hab; simp only [Finset.mem_singleton] at ha hb; exact absurd (ha.trans hb.symm) hab
  | @un k t a U hl ih =>
    have he1 : e = true := he.resolve_right (by omega)
    subst he1
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have hmin := hu.min hl hm
    obtain ⟨x, f, hx, hfx, hc⟩ := ih hmin.2 (Or.inl rfl)
    rw [Finset.card_insert_of_notMem hf] at hx
    have sm : ∀ {i1 i2 : ℕ}, m.testBit i1 = true → m.testBit i2 = true → (∀ w ∈ insert a U, w.testBit i1 = w.testBit i2) →
        ∀ w ∈ insert (a ^^^ m) U, w.testBit i1 = w.testBit i2 := by
      intro i1 i2 m1 m2 r w hw
      simp at hw
      rcases hw with rfl | hw
      · simp [r a (by simp), m1, m2]
      · exact r w (by simp [hw])
    by_cases ha : a ∈ U
    · have eS : insert a U = U := Finset.insert_eq_of_mem ha
      refine ⟨x + 1, fun c => if c = a then x + 1 else f c, by rw [eS]; omega, ?_, ?_⟩
      · intro c hcS
        rw [eS] at hcS
        by_cases hca : c = a
        · simp [hca]
        · simp only [hca, ite_false]
          have := hfx c (by simp [hcS]); omega
      · intro c1 h1 c2 h2 h12 hh
        rw [eS] at h1 h2
        by_cases q1 : c1 = a
        · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
          have := hfx c2 (by simp [h2])
          simp only [q1, q2, ite_true, ite_false]; omega
        · by_cases q2 : c2 = a
          · have := hfx c1 (by simp [h1])
            simp only [q1, q2, ite_true, ite_false]; omega
          · simp only [q1, q2, ite_false]
            refine hc c1 (by simp [h1]) c2 (by simp [h2]) h12 ?_
            obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := hh
            have tr : ∀ {c i : ℕ}, c ≠ a → Lg N m T i → Uq N true (insert a U) c i → Uq N true (insert (a ^^^ m) U) c i := by
              intro c i hca hi h
              refine ⟨h.1, fun y hy hne => ?_⟩
              simp at hy
              rcases hy with rfl | hy
              · have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
                rw [hn]; exact h.2 a (by simp) (Ne.symm hca)
              · exact h.2 y (by simp [hy]) hne
            exact ⟨i1, i2, j1, j2, l1, l2, l3, l4, sm l1.1 l2.1 r1, sm l3.2.1 l4.2.1 r2, tr q1 l1 u1, tr q2 l2 u2, tr q1 l3 u3, tr q2 l4 u4, p1, p2⟩
    · rw [Finset.card_insert_of_notMem ha]
      have mem : ∀ {c : ℕ}, c ∈ insert a U → (if c = a then a ^^^ m else c) ∈ insert (a ^^^ m) U := by
        intro c hcS; split_ifs with h; exact Finset.mem_insert_self _ _; exact Finset.mem_insert_of_mem ((Finset.mem_insert.1 hcS).resolve_left h)
      refine ⟨x, fun c => f (if c = a then a ^^^ m else c), by omega, fun c hcS => hfx _ (mem hcS), ?_⟩
      intro c1 h1 c2 h2 h12 hh
      refine hc _ (mem h1) _ (mem h2) ?_ ?_
      · split_ifs with p q q
        · exact absurd (p.trans q.symm) h12
        · intro e; simp at h2; rw [← e] at h2; rcases h2 with h | h
          · exact q (by rw [← e, h])
          · exact hf h
        · intro e; simp at h1; rw [e] at h1; rcases h1 with h | h
          · exact p (by rw [e, h])
          · exact hf h
        · exact h12
      · obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := hh
        have pp : ∀ {c i j : ℕ}, m.testBit i = true → m.testBit j = true → c.testBit i = c.testBit j →
            (if c = a then a ^^^ m else c).testBit i = (if c = a then a ^^^ m else c).testBit j := by
          intro c i j m1 m2 p
          split_ifs with h
          · subst h; simp [m1, m2, p]
          · exact p
        exact ⟨i1, i2, j1, j2, l1, l2, l3, l4, sm l1.1 l2.1 r1, sm l3.2.1 l4.2.1 r2, un_uq l1 ha h1 u1, un_uq l2 ha h2 u2, un_uq l3 ha h1 u3, un_uq l4 ha h2 u4,
          pp l1.1 l3.1 p1, pp l2.1 l4.1 p2⟩
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hu.fresh hl hm (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have hmin := hu.min hl hm
    have he2 : e = true ∨ e = pos' t := by
      rcases he with h | h
      · exact Or.inl h
      · subst h; cases e <;> simp [pos']
    obtain ⟨x, f, hx, hfx, hc⟩ := ih hmin.2 he
    rw [Finset.card_insert_of_notMem hf] at hx
    have mem : ∀ {c : ℕ}, c ∈ insert a (insert b U) → (if c = a ∨ c = b then op d a b else c) ∈ insert (op d a b) U := fun h => phi_mem h
    by_cases ha : a ∈ U
    · by_cases hb : b ∈ U
      · have eS : insert a (insert b U) = U := by rw [Finset.insert_eq_of_mem hb, Finset.insert_eq_of_mem ha]
        refine ⟨x + 2, fun c => if c = a then x + 2 else if c = b then x + 1 else f c, by rw [eS]; omega, ?_, ?_⟩
        · intro c hcS
          rw [eS] at hcS
          have := hfx c (by simp [hcS])
          dsimp only; split_ifs <;> omega
        · intro c1 h1 c2 h2 h12 hh
          have k1 := h1; have k2 := h2
          rw [eS] at h1 h2
          have f1 := hfx c1 (by simp [h1]); have f2 := hfx c2 (by simp [h2])
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, ite_true, ite_false]; split_ifs <;> omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, ite_true, ite_false]; split_ifs <;> omega
            · by_cases q3 : c1 = b
              · have q4 : c2 ≠ b := fun e => h12 (q3.trans e.symm)
                simp only [q2, q3, q4, ite_true, ite_false]; rw [ite_eq_right (Ne.symm hab)]; omega
              · by_cases q4 : c2 = b
                · simp only [q1, q3, q4, ite_true, ite_false]; rw [ite_eq_right (Ne.symm hab)]; omega
                · simp only [q1, q2, q3, q4, ite_false]
                  have := ht_bi hab he2 hl k1 k2 (fun e => absurd e q1) (fun e => absurd e q3) (fun e => absurd e q2) (fun e => absurd e q4) hh
                  simp only [q1, q2, q3, q4, or_self, ite_false] at this
                  exact hc c1 (by simp [h1]) c2 (by simp [h2]) h12 this
      · have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
        refine ⟨x + 1, fun c => if c = a then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
        · rw [eS, Finset.card_insert_of_notMem hb]; omega
        · intro c hcS
          have := hfx _ (mem hcS)
          dsimp only; by_cases hca : c = a
          · simp [hca]
          · simp only [hca, ite_false, false_or] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, ite_true, ite_false, false_or] at f2 ⊢; omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, ite_true, ite_false, false_or] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun e => absurd e q1) (fun _ => hb) (fun e => absurd e q2) (fun _ => hb) hh
              simp only [q1, q2, ite_false, false_or] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = b ∨ c1 ∈ U := Finset.mem_insert.1 ((Finset.mem_insert.1 h1).resolve_left q1)
              have h2' : c2 = b ∨ c2 ∈ U := Finset.mem_insert.1 ((Finset.mem_insert.1 h2).resolve_left q2)
              split_ifs with p q q
              · exact absurd (p.trans q.symm) h12
              · intro e; exact hf (e ▸ h2'.resolve_left q)
              · intro e; exact hf (e ▸ h1'.resolve_left p)
              · exact h12
    · by_cases hb : b ∈ U
      · have eS : insert a (insert b U) = insert a U := by rw [Finset.insert_eq_of_mem hb]
        refine ⟨x + 1, fun c => if c = b then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
        · rw [eS, Finset.card_insert_of_notMem ha]; omega
        · intro c hcS
          have := hfx _ (mem hcS)
          dsimp only; by_cases hca : c = b
          · simp [hca]
          · simp only [hca, ite_false, or_false] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = b
          · have q2 : c2 ≠ b := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, ite_true, ite_false, or_false] at f2 ⊢; omega
          · by_cases q2 : c2 = b
            · simp only [q1, q2, ite_true, ite_false, or_false] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun e => absurd e q1) (fun _ => ha) (fun e => absurd e q2) hh
              simp only [q1, q2, ite_false, or_false] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = a ∨ c1 ∈ U := Finset.mem_insert.1 (by rwa [Finset.insert_comm, Finset.mem_insert, or_iff_right q1] at h1)
              have h2' : c2 = a ∨ c2 ∈ U := Finset.mem_insert.1 (by rwa [Finset.insert_comm, Finset.mem_insert, or_iff_right q2] at h2)
              split_ifs with p q q
              · exact absurd (p.trans q.symm) h12
              · intro e; exact hf (e ▸ h2'.resolve_left q)
              · intro e; exact hf (e ▸ h1'.resolve_left p)
              · exact h12
      · refine ⟨x, fun c => f (if c = a ∨ c = b then op d a b else c), ?_, fun c hcS => hfx _ (mem hcS), ?_⟩
        · rw [Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hb]; omega
        · intro c1 h1 c2 h2 h12 hh
          by_cases hab' : (c1 = a ∨ c1 = b) ∧ (c2 = a ∨ c2 = b)
          · exfalso
            have : Ht N m T e (insert a (insert b U)) a b := by
              rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
              · exact absurd rfl h12
              · exact hh
              · exact hh.symm
              · exact absurd rfl h12
            exact ht_merge hab he2 hl ha hb this
          · exact hc _ (mem h1) _ (mem h2) (phi_ne hf h1 h2 h12 hab')
              (ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun _ => hb) (fun _ => ha) (fun _ => hb) hh)
end chrom
structure W where
  s : Nat
  a : Nat
  b : Nat
  c : Nat
  r : Nat
structure X where
  w : W
  s : Nat
  q : Nat
  u : Nat
structure Cm where
  a : List Nat
  b : List Nat
def NN : Nat := 574
def AA : Nat := bigNat_0
def HX : Nat := bigNat_1
def HY : Nat := bigNat_2
noncomputable section core
def st (n : Nat) (f : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f m) (Nat.succ n)
def stA {α : Type} (n : Nat) (f : Nat → α) : α := Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f m) (Nat.succ n)
def sp (d : Bool) (l s : Nat) : Nat :=
  Nat.land (Nat.xor s (Nat.land (Nat.shiftRight s NN) l)) (Bool.rec (motive := fun _ => Nat) (Nat.land s l) l d)
def cov (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Nat.lor (sp d l w.s) ih) v
def twice (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w t ih => Nat.lor (Nat.land (sp d l w.s) (cov d l t)) ih) v
def hit (f e : Nat) : Bool := (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (true) (false) (Nat.beq (Nat.land (Nat.land f e) HY) 0))) (false) (Nat.beq (Nat.land (Nat.land f e) HX) 0))
def hits (f : Nat) (m : List Nat) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun e _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (hit f e))) (m))
def flag (d : Bool) (l o : Nat) (w : W) : Nat := Nat.add (Nat.land (sp d l w.s) o) AA
def rect (d : Bool) (l o : Nat) (v : List W) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => false)
    (fun w _ ih m => (Bool.rec (motive := fun _ => Bool) (ih (flag d l o w :: m)) (true) (hits (flag d l o w) m))) v
def app (x y : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) y (fun e _ ih => e :: ih) x
def join (k : List Cm → Bool) (f : Nat) (cs : List Cm) : List Nat → List Nat → List Cm → Bool :=
  List.rec (motive := fun _ => List Nat → List Nat → List Cm → Bool) (fun S O R => k (⟨S, O⟩ :: R))
    (fun c _ ih S O R => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (ih S O (c :: R)) (ih (app c.a S) (app c.b O) R) (hits f c.b))
      (Bool.rec (motive := fun _ => Bool) (ih (app c.b S) (app c.a O) R) true (hits f c.b)) (hits f c.a)) cs
def bip (l o : Nat) (v : List W) : List Cm → Bool :=
  List.rec (motive := fun _ => List Cm → Bool) (fun _ => false)
    (fun w _ ih cs => (fun f => join ih f cs [f] [] []) (flag false l o w)) v
def anyE (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) false (fun f t ih => Bool.rec (motive := fun _ => Bool) ih true (hits f t)) m
def rmF (f : Nat) (m : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun e t ih => Bool.rec (motive := fun _ => List Nat) (e :: ih) t (hit f e)) m
def star (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun f t ih => Bool.rec (motive := fun _ => Bool) ih
  (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF f t))) false (hits f (rmF f t))) (anyE t)) (hits f t)) m
def flk (l o : Nat) (v : List W) : (List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k []) (fun w _ ih k => (fun f => ih (fun r => k (f :: r))) (flag false l o w)) v
def mkX (d : Bool) (l o : Nat) (v : List W) : List X :=
  List.rec (motive := fun _ => List X) [] (fun w _ ih => ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩ :: ih) v
def rm (x y : Nat) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h []) (fun w _ ih h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (ih h) (Nat.beq w.s y)) (ih h) (Nat.beq w.s x)) v
def ins (o : W) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [o]) (fun w t ih h => Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (Bool.rec (motive := fun _ => Bool) (h (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def childC (f : Nat → List W → Bool) (d : Bool) (l g : Nat) (mk : (List W → Bool) → Bool) (z : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (st z (fun z => mk (fun r => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false (f z r) (Nat.beq (cov d l r) l)) (f z r) (Nat.beq l 0))))
    (Nat.beq (Nat.land z g) g)
def put (m s x y : Nat) (v : List W) (h : List W → Bool) : Bool :=
  (st (s) (fun s => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((st (x) (fun x1 => (st (y) (fun y1 => (st (Nat.lor x y) (fun w => ins ⟨s, x1, y1, w, 0⟩ v h))))))) (false) (Nat.beq s m))) (false) (Nat.beq s 0))))
def kids (c : ((List W → Bool) → Bool) → Nat → Bool) (e n z x y a c' : Nat) (oa oc : Bool) (mk : (List W → Bool) → Bool) : Bool :=
  (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c mk (Nat.sub (Nat.sub z x) y)) (Nat.ble (Nat.succ (Nat.succ n)) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a a r h)) (Nat.sub z y)) (oa))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm c' c' r h)) (Nat.sub z x)) (oc))))) (Nat.ble (Nat.succ n) e))))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a c' r h)) z) (oc))) (oa))))
def hasDup (pj s : Nat) (v : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun w _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq (Nat.land (Nat.xor w.s s) pj) 0)) v
def dedLoop (ud : Bool) (P : List Nat) (skip xy s : Nat) (v : List W) (bt : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 0
    (List.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun _ _ _ => 0)
      (fun pj _ ih sk x b =>
        stA (ih (Nat.shiftRight sk 5) (Nat.shiftRight x 5) (Nat.shiftLeft b 5)) fun rest =>
          Bool.rec (motive := fun _ => Nat)
            (Bool.rec (motive := fun _ => Nat) rest (Nat.add b rest)
              (Bool.rec (motive := fun _ => Bool) (hasDup pj s v) true (Nat.beq (Nat.land x 1) 1)))
            rest (Nat.beq (Nat.land sk 1) 1))
      P skip xy bt)
    ud
def mid (ud : Bool) (P : List Nat) (f : Nat → List W → List (Nat × Nat × Nat) → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (hist : List (Nat × Nat × Nat)) (a c : W) (da dc s x y : Nat) : Bool :=
  st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) fun z1 =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Nat.sub z1 (dedLoop ud P (Nat.lor a.c c.c) (Nat.lor x y) s v 1)) fun z2 =>
        Bool.rec (motive := fun _ => Bool) false
          (kids (childC (fun z' r' => f z' r' ((s, a.s, c.s) :: hist)) d l g) e n z2 a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0) (put m s x y v))
          (Nat.beq (Nat.land z2 g) g))
      (Nat.beq (Nat.land z1 g) g)
def f0 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.lor da dc) 0))
def f1 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.mul da dc) 0))
def f2 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool := h a c da dc s x y
def pair (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s q u => X.rec (motive := fun _ => Bool) (fun c s' q' u' => (Bool.rec (motive := fun _ => Bool) (h a c (Nat.land u q') (Nat.land u' q) (Nat.lor s s') (Nat.land a.a c.a) (Nat.lor a.b c.b)) (true) (h a c (Nat.xor (Nat.land u s') u) (Nat.xor (Nat.land u' s) u') (Nat.land s s') (Nat.lor a.a c.a) (Nat.land a.b c.b)))) c) a
def scan (p : X → Bool) (xs : List X) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun c _ jh => (Bool.rec (motive := fun _ => Bool) (jh) (true) (p c))) (xs))
def pairs (h : X → X → Bool) (xs : List X) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a r ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (scan (h a) r))) (xs))
def pairsP (q : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (h a c) (false) (Nat.beq c.s q))) xs) (Nat.beq a.s q))) xs
def pairsQ (q q' : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (false) (h a c) (Nat.beq c.s q'))) xs) (Nat.beq a.s q))) xs
def fr (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) ih (a :: ih) (Nat.beq a.w.r 0)) xs
def fs (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) (a :: ih) ih (Nat.beq a.w.r 0)) xs
def pairsN (h : X → X → Bool) (xs : List X) : Bool :=
  Bool.rec (motive := fun _ => Bool) (scan (fun a => scan (h a) (fs xs)) (fr xs)) true (pairs h (fr xs))
def pairsS (h : X → X → Bool) (xs : List X) : Bool := pairs h (fs xs)
def nots (ud : Bool) (P : List Nat) (f : Nat → Nat → List W → List (Nat × Nat × Nat) → Bool) (m g e n z q : Nat) (v r : List W) (hist : List (Nat × Nat × Nat)) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true)
    ((Bool.rec (motive := fun _ => Bool)
      ((st (Nat.xor a.s m) (fun s =>
        (st (Nat.sub (Nat.sub z a.c) (dedLoop ud P a.c 0 s v 1)) (fun z1 =>
          Bool.rec (motive := fun _ => Bool) false
            (ins ⟨s, a.b, a.a, a.c, 0⟩ v (fun v' =>
              (Bool.rec (motive := fun _ => Bool)
                ((Bool.rec (motive := fun _ => Bool) (false) (childC (fun zz rr => f s zz rr ((s, a.s, 0) :: hist)) false 0 g (fun h => h v') (Nat.sub z1 a.c)) (Nat.ble (Nat.succ n) e)))
                (true)
                ((Bool.rec (motive := fun _ => Bool) (false) (childC (fun zz rr => f s zz rr ((s, a.s, 0) :: hist)) false 0 g (rm a.s a.s v') z1) (Nat.ble n e))))))
            (Nat.beq (Nat.land z1 g) g))))))
      (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def pos (t : Nat) : Bool := Nat.rec (motive := fun _ => Bool) false (fun _ _ => true) t
def wst (d : Bool) (l : Nat) (v : List W) : Nat := Nat.xor l (twice d l v)
def node (ud : Bool) (P : List Nat) (f : Nat → List W → List (Nat × Nat × Nat) → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (hist : List (Nat × Nat × Nat)) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pair (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wst d l v) v))
  (mid ud P f d l m g e (Nat.pred n) z v hist)
def prd (t : Nat) (h : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) false (fun s _ => h s) t
def cv (d : Bool) (l : Nat) (v : List W) (b : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) false b (Nat.beq (cov d l v) l)
def tst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst d l v) v star)) false (bip l (wst d l v) v []))
      (Nat.beq (Nat.succ n) e))
    (Bool.rec (motive := fun _ => Bool) (F 0) false (rect d l (wst d l v) v [])) (Nat.beq n e)) v.length
def canonC (cut x : Nat) : Nat :=
  stA (Nat.land x cut) (fun xc => Bool.rec (motive := fun _ => Nat) xc 0 (Nat.beq xc cut))
def memN (x : Nat) (l : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun y _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq x y)) l
def availC (stock : List Nat) (x : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (memN x stock) true (Nat.beq x 0)
def flatCount (cut : Nat) (ws : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w _ cnt => Bool.rec (motive := fun _ => Nat) cnt (Nat.add cnt 1) (Nat.beq (canonC cut w.s) 0)) ws
def addUniqC (w : Nat) (l : List Nat) : List Nat :=
  Bool.rec (motive := fun _ => List Nat) (w :: l) l (memN w l)
def recipeStartC (cut : Nat) (stock : List Nat) (ws : List W) : List Nat :=
  List.rec (motive := fun _ => List Nat) []
    (fun w _ acc => stA (canonC cut w.s) fun v => Bool.rec (motive := fun _ => List Nat) (addUniqC v acc) acc (availC stock v)) ws
def recipeCloseC (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
    (fun rec _ next acc =>
      stA (canonC cut rec.1) fun v =>
        Bool.rec (motive := fun _ => List Nat) (next acc)
          (stA (canonC cut rec.2.1) fun va =>
            stA (canonC cut rec.2.2) fun vb =>
              let acc1 := Bool.rec (motive := fun _ => List Nat) (addUniqC va acc) acc (availC stock va)
              let acc2 := Bool.rec (motive := fun _ => List Nat) (addUniqC vb acc1) acc1 (availC stock vb)
              next acc2)
          (memN v acc)) hist needed
def recipeGateC (cut : Nat) (bank : List Nat) (vc a b : Nat) : Bool :=
  stA (canonC cut a) fun ac =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool)
        (stA (canonC cut b) fun bc =>
          Bool.rec (motive := fun _ => Bool) false
            (Bool.rec (motive := fun _ => Bool) (Nat.beq vc (Nat.lor ac bc)) true (Nat.beq vc (Nat.land ac bc)))
            (availC bank bc))
        (Nat.beq vc (Nat.xor ac cut))
        (Nat.beq b 0))
      (availC bank ac)
def revHist (h : List (Nat × Nat × Nat)) (acc : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) :=
  List.rec (motive := fun _ => List (Nat × Nat × Nat) → List (Nat × Nat × Nat)) (fun acc => acc)
    (fun x _ ih acc => ih (x :: acc)) h acc
def replayRecC (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun rec _ next bank =>
      stA (canonC cut rec.1) fun v =>
        Bool.rec (motive := fun _ => List Nat) (next bank)
          (Bool.rec (motive := fun _ => List Nat)
            (Bool.rec (motive := fun _ => List Nat) (next bank) (v :: next (v :: bank))
              (recipeGateC cut bank v rec.2.1 rec.2.2))
            (next bank) (availC bank v))
          (memN v needed)) hist bank
def lenN {α : Type} (l : List α) : Nat := List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.add ih 1) l
def allW (p : W → Bool) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun w _ ih => Bool.rec (motive := fun _ => Bool) false ih (p w)) ws
def forceLs (l : List Nat) (k : List Nat → Bool) : Bool :=
  List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun x _ ih k => st x fun v => ih fun r => k (v :: r)) l k
def boundClosesC (k : Nat) (v : List W) (hist : List (Nat × Nat × Nat)) (bound : Nat × Nat × List Nat) : Bool :=
  let (cut, lower, stock) := bound
  Bool.rec (motive := fun _ => Bool) false
    (st (Nat.sub k (flatCount cut v)) fun rem =>
      Bool.rec (motive := fun _ => Bool) false
        (forceLs (recipeStartC cut stock v) fun start =>
          Bool.rec (motive := fun _ => Bool) false
            (forceLs (recipeCloseC cut stock hist start) fun needed =>
              Bool.rec (motive := fun _ => Bool) false
                (forceLs (replayRecC cut needed (revHist hist []) stock) fun replay =>
                  Bool.rec (motive := fun _ => Bool) false
                    (allW (fun w => availC (app replay stock) (canonC cut w.s)) v)
                    (Nat.blt (Nat.add (lenN replay) rem) lower))
                (Nat.blt (Nat.add (lenN needed) rem) lower))
            (Nat.blt (Nat.add (lenN start) rem) lower))
        (Nat.blt rem lower))
    (Nat.blt k (Nat.add lower (lenN v)))
def knownClosesLoop (bc : List (Nat × Nat × List Nat)) (k : Nat) (v : List W) (hist : List (Nat × Nat × Nat)) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun b _ rest => Bool.rec (motive := fun _ => Bool) rest true (boundClosesC k v hist b)) bc
def knownClosesC (bc : List (Nat × Nat × List Nat)) (k : Nat) (v : List W) (hist : List (Nat × Nat × Nat)) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (knownClosesLoop bc k v hist) (Nat.ble k 8)
def mv (ud : Bool) (bc : List (Nat × Nat × List Nat)) (P : List Nat) (F : Nat → Nat → Nat → List W → List (Nat × Nat × Nat) → Bool) (l m g k t z : Nat) (v : List W) (hist : List (Nat × Nat × Nat)) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots ud P (fun q z v hist1 =>
      Bool.rec (motive := fun _ => Bool)
        (cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
          Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots ud P (fun q' z v hist2 =>
            Bool.rec (motive := fun _ => Bool)
              (cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
                node ud P (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v hist2 (pairsQ q q'))))
              false (knownClosesC bc (Nat.sub k 2) v hist2))
            m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v hist1)) true
            (node ud P (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v hist1 (pairsP q)))))
        false (knownClosesC bc (Nat.sub k 1) v hist1))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v hist)) true
    (node ud P (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v hist pairsN)) v.length
def look (ud : Bool) (bc : List (Nat × Nat × List Nat)) (P : List Nat) (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → List (Nat × Nat × Nat) → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → List (Nat × Nat × Nat) → Bool) (fun _ _ _ _ _ => true)
    (fun _ ih k t z v hist => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ud bc P ih l m g k t z v hist y))
        false (knownClosesC bc k v hist))
      true (Nat.ble v.length 1)) fuel
def look1 (ud : Bool) (bc : List (Nat × Nat × List Nat)) (P : List Nat) (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → List (Nat × Nat × Nat) → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → List (Nat × Nat × Nat) → Bool) (fun _ _ _ _ _ => true)
    (fun _ ih k t z v hist => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
          Bool.rec (motive := fun _ => Bool) (mv ud bc P (look ud bc P l m g K) l m g k t z v hist y) true
            (node ud P (fun z' r' h' => ih (Nat.sub k 1) t z' r' h') (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v hist pairsS)))
        false (knownClosesC bc k v hist))
      true (Nat.ble v.length 1)) fuel
end core
lemma bR (c e t : Bool) : (Bool.rec (motive := fun _ => Bool) e t c : Bool) = bif c then t else e := by cases c <;> rfl
lemma st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
lemma stA_eq {α : Type} (n : ℕ) (f : ℕ → α) : stA n f = f n := by cases n <;> rfl
lemma nl (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma no (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma nx (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma nsr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma sp_bit (d : Bool) (l s i : ℕ) : (sp d l s).testBit i = (l.testBit i && sepb NN d s i) := by
  cases d <;> simp [sp, sepb, Nat.testBit_shiftRight] <;>
    cases l.testBit i <;> cases s.testBit i <;> cases s.testBit (NN + i) <;> rfl
lemma cov_bit (d : Bool) (l i : ℕ) (v : List W) : (cov d l v).testBit i = true ↔ ∃ w ∈ v, (sp d l w.s).testBit i = true := by
  induction v with
  | nil => simp [cov]
  | cons w v ih =>
    change (Nat.lor (sp d l w.s) (cov d l v)).testBit i = true ↔ _
    simp [ih]
lemma twice_bit (d : Bool) (l i : ℕ) (v : List W) (h : (twice d l v).testBit i = false) :
    v.Pairwise (fun w w' => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) := by
  induction v with
  | nil => simp
  | cons w v ih =>
    change (Nat.lor (Nat.land (sp d l w.s) (cov d l v)) (twice d l v)).testBit i = false at h
    simp only [no, nl, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_false_iff] at h
    refine List.pairwise_cons.2 ⟨fun w' hw' ⟨h1, h2⟩ => ?_, ih h.2⟩
    have := (cov_bit d l i v).2 ⟨w', hw', h2⟩
    simp [h1, this] at h
def Rep (v : List W) (S : Finset ℕ) : Prop := (v.map W.s).Nodup ∧ (v.map W.s).toFinset = S
lemma Rep.mem {v : List W} {S : Finset ℕ} (h : Rep v S) {x : ℕ} : x ∈ S ↔ ∃ w ∈ v, w.s = x := by
  rw [← h.2]; simp
lemma Rep.inj {v : List W} {S : Finset ℕ} (h : Rep v S) {w w' : W} (hw : w ∈ v) (hw' : w' ∈ v) (e : w.s = w'.s) : w = w' :=
  List.inj_on_of_nodup_map h.1 hw hw' e
lemma Rep.card {v : List W} {S : Finset ℕ} (h : Rep v S) : S.card = v.length := by
  rw [← h.2, List.toFinset_card_of_nodup h.1, List.length_map]
lemma uq_of {d : Bool} {l i : ℕ} {v : List W} {S : Finset ℕ} (h : Rep v S) {w : W} (hw : w ∈ v)
    (hu : (Nat.land (sp d l w.s) (wst d l v)).testBit i = true) : l.testBit i = true ∧ Uq NN d S w.s i := by
  simp only [nl, wst, nx, Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true, sp_bit] at hu
  obtain ⟨⟨hl, hs⟩, ht⟩ := hu
  have ht : (twice d l v).testBit i = false := by simpa [hl] using ht
  refine ⟨hl, hs, fun c hc hne => ?_⟩
  obtain ⟨w', hw', rfl⟩ := h.mem.1 hc
  have hp := twice_bit d l i v ht
  have : Std.Symm (fun w w' : W => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) :=
    ⟨fun a b h h' => h h'.symm⟩
  have := hp.forall hw hw' (fun e => hne (by rw [e]))
  simp only [sp_bit, hl, hs, Bool.true_and, true_and] at this
  simpa using this
def segsX : List (ℕ × ℕ) := [(31, 47), (47, 63), (63, 79), (79, 95), (95, 111), (111, 127), (127, 143), (143, 159), (159, 175), (175, 191), (191, 207), (207, 223), (223, 239), (239, 255), (255, 271), (271, 287), (287, 303)]
def segsY : List (ℕ × ℕ) := [(303, 321), (321, 339), (339, 357), (357, 375), (375, 393), (393, 411), (411, 429), (429, 447), (447, 465), (465, 483), (483, 501), (501, 519), (519, 537), (537, 555), (555, 573)]
def segOk (s : ℕ × ℕ) : Bool := decide (s.1 < s.2) && decide (AA % 2 ^ s.2 + 2 ^ (s.1 + 1) = 2 ^ s.2 + AA % 2 ^ s.1) &&
  !AA.testBit s.1 && !AA.testBit s.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segX_ok : segsX.all segOk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segY_ok : segsY.all segOk = true := by decide +kernel
def bitsOf (L : List (ℕ × ℕ)) : ℕ := L.foldr (fun s x => 2 ^ s.2 ||| x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HX_eq : HX = bitsOf segsX := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HY_eq : HY = bitsOf segsY := by decide +kernel
lemma bitsOf_bit {L : List (ℕ × ℕ)} {h : ℕ} (hh : (bitsOf L).testBit h = true) : ∃ s ∈ L, s.2 = h := by
  induction L with
  | nil => simp [bitsOf] at hh
  | cons s L ih =>
    change (2 ^ s.2 ||| bitsOf L).testBit h = true at hh
    rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at hh
    rcases hh with hh | hh
    · exact ⟨s, by simp, by simpa using hh⟩
    · obtain ⟨s', hs', e⟩ := ih hh; exact ⟨s', by simp [hs'], e⟩
lemma carry {u A p h : ℕ} (hp : p < h) (hA : A % 2 ^ h + 2 ^ (p + 1) = 2 ^ h + A % 2 ^ p) (hAh : A.testBit h = false)
    (huh : u.testBit h = false) (hup : u.testBit p = false) (hs : (u + A).testBit h = true) :
    ∃ i, p < i ∧ i < h ∧ u.testBit i = true := by
  by_contra hno
  push Not at hno
  have e1 : u % 2 ^ h = u % 2 ^ p := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_mod_two_pow]
    by_cases h1 : i < p
    · simp [h1, show i < h by omega]
    · by_cases h2 : i < h
      · rcases Nat.lt_or_ge p i with h3 | h3
        · simp [h1, hno i h3 h2]
        · obtain rfl : i = p := by omega
          simp [hup]
      · simp [h1, h2]
  have l1 := Nat.mod_lt u (Nat.two_pow_pos p)
  have l2 := Nat.mod_lt A (Nat.two_pow_pos p)
  have hlt : u % 2 ^ h + A % 2 ^ h < 2 ^ h := by rw [e1]; have := Nat.pow_succ 2 p; omega
  have e2 : (u + A).testBit h = (u / 2 ^ h + A / 2 ^ h).testBit 0 := by
    have : u + A = 2 ^ h * (u / 2 ^ h + A / 2 ^ h) + (u % 2 ^ h + A % 2 ^ h) := by
      have a1 := Nat.div_add_mod u (2 ^ h); have a2 := Nat.div_add_mod A (2 ^ h)
      rw [Nat.mul_add]; omega
    rw [this, Nat.testBit_two_pow_mul_add _ hlt]; simp
  have b1 : (u / 2 ^ h).testBit 0 = false := by rw [← huh, Nat.testBit_div_two_pow]; simp
  have b2 : (A / 2 ^ h).testBit 0 = false := by rw [← hAh, Nat.testBit_div_two_pow]; simp
  rw [e2] at hs
  simp [Nat.testBit_zero] at hs b1 b2
  omega
def Same (L : List (ℕ × ℕ)) (i j : ℕ) : Prop := ∃ s ∈ L, s.1 < i ∧ i < s.2 ∧ s.1 < j ∧ j < s.2
def Good (l s : ℕ) : Prop := (∀ i j, Same segsX i j → l.testBit i = true → l.testBit j = true → s.testBit i = s.testBit j) ∧
  (∀ i j, Same segsY i j → l.testBit i = true → l.testBit j = true → s.testBit (NN + i) = s.testBit (NN + j))
lemma flag_seg {L : List (ℕ × ℕ)} (hL : L.all segOk = true) {u : ℕ} (hu : ∀ i, u.testBit i = true → AA.testBit i = true)
    {s : ℕ × ℕ} (hs : s ∈ L) (hb : (u + AA).testBit s.2 = true) : ∃ i, s.1 < i ∧ i < s.2 ∧ u.testBit i = true := by
  have h := List.all_eq_true.1 hL s hs
  simp only [segOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  refine carry h.1.1.1 h.1.1.2 h.2 ?_ ?_ hb
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.2] at this; simp at this
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.1.2] at this; simp at this
lemma hit_spec {f e : ℕ} (h : hit f e = true) :
    (∃ s ∈ segsX, f.testBit s.2 = true ∧ e.testBit s.2 = true) ∧ (∃ s ∈ segsY, f.testBit s.2 = true ∧ e.testBit s.2 = true) := by
  have aux : ∀ H, Nat.beq (Nat.land (Nat.land f e) H) 0 = false → ∃ i, f.testBit i = true ∧ e.testBit i = true ∧ H.testBit i = true := by
    intro H hH
    have hne : (f &&& e &&& H) ≠ 0 := fun h0 => by rw [nl, nl, h0] at hH; simp at hH
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hne
    simp at hi; exact ⟨i, hi.1.1, hi.1.2, hi.2⟩
  simp only [hit, bR] at h
  cases h1 : Nat.beq (Nat.land (Nat.land f e) HX) 0 with
  | true => rw [h1] at h; simp only [Bool.cond_true, Bool.false_eq_true] at h
  | false =>
    cases h2 : Nat.beq (Nat.land (Nat.land f e) HY) 0 with
    | true => rw [h1, h2] at h; simp only [Bool.cond_true, Bool.cond_false, Bool.false_eq_true] at h
    | false =>
      obtain ⟨i, a1, a2, a3⟩ := aux _ h1
      obtain ⟨j, b1, b2, b3⟩ := aux _ h2
      rw [HX_eq] at a3; rw [HY_eq] at b3
      obtain ⟨s, hs, rfl⟩ := bitsOf_bit a3
      obtain ⟨s', hs', rfl⟩ := bitsOf_bit b3
      exact ⟨⟨s, hs, a1, a2⟩, ⟨s', hs', b1, b2⟩⟩
lemma hits_false {f : ℕ} {m : List ℕ} (h : ∀ e ∈ m, hit f e = false) : hits f m = false := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    change (Bool.rec (motive := fun _ => Bool) (hits f m) true (hit f e) : Bool) = false
    rw [bR, h e (by simp), ih (fun x hx => h x (by simp [hx]))]; rfl
lemma rect_false {d : Bool} {l o : ℕ} {v : List W} : ∀ {m : List ℕ}, v.Pairwise (fun a b => hit (flag d l o b) (flag d l o a) = false) →
    (∀ w ∈ v, ∀ e ∈ m, hit (flag d l o w) e = false) → rect d l o v m = false := by
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro m hp hm
    change (Bool.rec (motive := fun _ => Bool) (rect d l o v (flag d l o w :: m)) true (hits (flag d l o w) m) : Bool) = false
    rw [List.pairwise_cons] at hp
    rw [bR, hits_false (hm w (by simp)), ih hp.2]; · rfl
    intro w' hw' e he
    simp at he
    rcases he with rfl | he
    · exact hp.1 w' hw'
    · exact hm w' (by simp [hw']) e he
lemma Live.pos {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : 0 < S.card := by
  cases h with
  | stop => simp
  | un => exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
  | bi => exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
def pk (n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ j ∈ Finset.range n, f j * 2 ^ (5 * j)
lemma pk_succ (n : ℕ) (f : ℕ → ℕ) : pk (n + 1) f = 2 ^ (5 * n) * f n + pk n f := by
  rw [pk, Finset.sum_range_succ, ← pk]; ring
lemma pk_lt {n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, f j < 32) : pk n f < 2 ^ (5 * n) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have := ih (fun j hj => h j (by omega))
    have h2 := h n (by omega)
    rw [pk_succ, show 5 * (n + 1) = 5 * n + 5 by ring, pow_add]
    have : 2 ^ (5 * n) * f n ≤ 2 ^ (5 * n) * 31 := Nat.mul_le_mul_left _ (by omega)
    omega
lemma pk_add (n : ℕ) (f g : ℕ → ℕ) : pk n f + pk n g = pk n (fun j => f j + g j) := by
  simp [pk, ← Finset.sum_add_distrib, add_mul]
lemma pk_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, f j = g j) : pk n f = pk n g :=
  Finset.sum_congr rfl fun j hj => by rw [h j (by simpa using hj)]
lemma pk_sub {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, g j ≤ f j) : pk n f - pk n g = pk n (fun j => f j - g j) := by
  have : pk n (fun j => f j - g j) + pk n g = pk n f := by
    rw [pk_add]; exact pk_congr fun j hj => Nat.sub_add_cancel (h j hj)
  omega
lemma pk_guard {n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, 16 ≤ f j ∧ f j < 32) :
    pk n f &&& pk n (fun _ => 16) = pk n (fun _ => 16) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have ih := ih (fun j hj => h j (by omega))
    have h1 : pk n f < 2 ^ (5 * n) := pk_lt fun j hj => (h j (by omega)).2
    have h2 : pk n (fun _ => 16) < 2 ^ (5 * n) := pk_lt fun _ _ => by omega
    have h3 : f n &&& 16 = 16 := by
      obtain ⟨a, b⟩ := h n (by omega)
      generalize f n = x at *
      interval_cases x <;> rfl
    rw [pk_succ, pk_succ]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2]
    split_ifs with hi
    · rw [← Nat.testBit_and, ih]
    · rw [← Nat.testBit_and, h3]
def isPk (n x : ℕ) : Prop := ∀ i, x.testBit i = true → i % 5 = 0 ∧ i / 5 < n
lemma pk_of {n : ℕ} : ∀ {x : ℕ}, isPk n x → x = pk n (fun j => (x.testBit (5 * j)).toNat) := by
  induction n with
  | zero =>
    intro x h
    simp only [pk, Finset.range_zero, Finset.sum_empty]
    apply Nat.eq_of_testBit_eq; intro i
    by_contra hc
    have := h i (by simpa using hc); omega
  | succ n ih =>
    intro x h
    have hm : isPk n (x % 2 ^ (5 * n)) := by
      intro i hi
      simp only [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hi
      exact ⟨(h i hi.2).1, by omega⟩
    have e := ih hm
    have hd : x / 2 ^ (5 * n) = (x.testBit (5 * n)).toNat := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_div_two_pow]
      cases i with
      | zero => cases hb : x.testBit (5 * n) <;> simp [hb]
      | succ i =>
        have e1 : x.testBit (i + 1 + 5 * n) = false := by
          by_contra hc
          have := h _ (by simpa using hc); omega
        rw [e1]
        cases x.testBit (5 * n) <;> simp [Nat.testBit_succ]
    rw [pk_succ, ← hd]
    have e2 : pk n (fun j => (x.testBit (5 * j)).toNat) = x % 2 ^ (5 * n) := by
      conv_rhs => rw [e]
      refine pk_congr fun j hj => ?_
      rw [Nat.testBit_mod_two_pow]; simp [show 5 * j < 5 * n by omega]
    rw [e2]; exact (Nat.div_add_mod x _).symm
lemma isPk_and {n x y : ℕ} (hx : isPk n x) : isPk n (x &&& y) := fun i hi => hx i (by simp at hi; exact hi.1)
lemma isPk_or {n x y : ℕ} (hx : isPk n x) (hy : isPk n y) : isPk n (x ||| y) := fun i hi => by
  simp at hi; exact hi.elim (hx i) (hy i)
def fl (w : W) (j : ℕ) : ℕ := (w.c.testBit (5 * j)).toNat
lemma fl_le (w : W) (j : ℕ) : fl w j ≤ 1 := by unfold fl; cases w.c.testBit (5 * j) <;> simp
def cnt (v : List W) (j : ℕ) : ℕ := (v.map (fun w => fl w j)).sum
lemma cnt_cons (w : W) (v : List W) (j : ℕ) : cnt (w :: v) j = fl w j + cnt v j := by simp [cnt]
lemma cnt_perm {v v' : List W} (h : v.Perm v') (j : ℕ) : cnt v j = cnt v' j := (h.map _).sum_eq
structure WOk (P : List ℕ) (w : W) : Prop where
  pa : isPk P.length w.a
  pb : isPk P.length w.b
  ec : w.c = w.a ||| w.b
  ca : ∀ j < P.length, w.a.testBit (5 * j) = true → w.s &&& P.getD j 0 = 0
  cb : ∀ j < P.length, w.b.testBit (5 * j) = true → w.s &&& P.getD j 0 = P.getD j 0
lemma WOk.pc {P : List ℕ} {w : W} (h : WOk P w) : isPk P.length w.c := by rw [h.ec]; exact isPk_or h.pa h.pb
lemma WOk.cst {P : List ℕ} {w : W} (h : WOk P w) {j : ℕ} (hj : j < P.length) (hf : w.c.testBit (5 * j) = true) :
    Cst (P.getD j 0) w.s := by
  rw [h.ec, Nat.testBit_or, Bool.or_eq_true] at hf
  exact hf.elim (fun h1 => Or.inl (h.ca j hj h1)) (fun h1 => Or.inr (h.cb j hj h1))
def Cl (P : List ℕ) (T k : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) : Prop := ∀ j < P.length, ∀ q, q + b j < k →
  ¬ Sol (P.getD j 0) (T &&& P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (P : List ℕ) (T l k z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
  rep : Rep v S
  wok : ∀ w ∈ v, WOk P w
  good : ∀ w ∈ v, Good l w.s
  bud : ∃ b : ℕ → ℕ, (∀ j < P.length, b j ≤ 15) ∧ Cl P T k b S ∧ z = pk P.length (fun j => 16 + b j - cnt v j)
structure Ctx (P : List ℕ) (l m g T : ℕ) : Prop where
  lg : ∀ i, l.testBit i = true → Lg NN m T i ∧ AA.testBit i = true
  hP : ∀ j < P.length, P.getD j 0 &&& m = P.getD j 0 ∧ T &&& P.getD j 0 ≠ 0 ∧ T &&& P.getD j 0 ≠ P.getD j 0
  hg : g = pk P.length (fun _ => 16)
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma cnt_le {k k' t : ℕ} {v : List W} {S : Finset ℕ} {b : ℕ → ℕ} (hr : Rep v S) (hw : ∀ w ∈ v, WOk P w)
    (hc : Cl P T k b S) (hm : Min R m T k' t S) (hk : k' ≤ k) : ∀ j < P.length, cnt v j ≤ b j := by
  intro j hj
  obtain ⟨p1, p2, p3⟩ := X.hP j hj
  obtain ⟨q, hq, hs⟩ := hm.const p1 p2 p3
  have hqb : ¬ q + b j < k := fun h => hc j hj q h hs
  have : cnt v j ≤ (S.filter (Cst (P.getD j 0))).card := by
    have e : cnt v j = (v.filter (fun w => w.c.testBit (5 * j))).length := by
      clear hr hw
      induction v with
      | nil => rfl
      | cons w v ih =>
        rw [cnt_cons, ih, List.filter_cons, fl]
        cases w.c.testBit (5 * j) <;> simp; omega
    rw [e, ← List.length_map W.s, ← List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))]
    apply Finset.card_le_card
    intro x hx
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hx
    obtain ⟨w, ⟨h1, h2⟩, rfl⟩ := hx
    rw [Finset.mem_filter]
    exact ⟨hr.mem.2 ⟨w, h1, rfl⟩, (hw w h1).cst hj h2⟩
  omega
lemma guard_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hr : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    Nat.beq (Nat.land z g) g = true := by
  obtain ⟨b, hb, hc, hz⟩ := hr.bud
  have hle := cnt_le X hr.rep hr.wok hc hm hk
  rw [nl, hz, X.hg, pk_guard]; · simp
  intro j hj
  have := hb j hj; have := hle j hj; omega
lemma cov_all_ok {t k k' z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hl : Live R m T k' t S) :
    Nat.beq (cov (pos' t) l v) l = true := by
  rw [Nat.beq_eq]
  apply Nat.eq_of_testBit_eq; intro i
  cases hli : l.testBit i with
  | false =>
    by_contra hc
    obtain ⟨w, _, hw⟩ := (cov_bit _ _ _ _).1 (by simpa using hc)
    rw [sp_bit, hli] at hw; simp at hw
  | true =>
    rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
    obtain ⟨w, hw, hs1⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hs.rep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, hs1]; rfl⟩
lemma childC_sound {f : ℕ → List W → Bool} {d : Bool} {l' z t k k' : ℕ} {r : List W} {S : Finset ℕ}
    {mk : (List W → Bool) → Bool} (hmk : ∀ h, mk h = h r)
    (hr : StOk P T l k z r S) (hm : Min R m T k' t S) (hk : k' ≤ k)
    (hd : l' = 0 ∨ (d = pos' t ∧ l' = l))
    (h : childC f d l' g mk z = false) : f z r = false := by
  simp only [childC, st_eq, guard_ok X hr hm hk, hmk, bR] at h
  rcases hd with rfl | ⟨rfl, rfl⟩
  · simpa using h
  · have hc := cov_all_ok X hr hm.1
    cases hz : Nat.beq l 0 <;> simpa [hc, hz] using h
end sound
lemma rm_eq (x y : ℕ) (v : List W) : ∀ h, rm x y v h = h (v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y))) := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (rm x y v (fun r => h (w :: r)))
      (rm x y v h) (Nat.beq w.s y)) (rm x y v h) (Nat.beq w.s x) : Bool) = _
    rw [bR, bR, ih, ih, List.filter_cons]
    cases Nat.beq w.s x <;> cases Nat.beq w.s y <;> simp
lemma ins_spec (o : W) (v : List W) (hv : ∀ w ∈ v, w.s ≠ o.s) : ∃ r : List W, r.Perm (o :: v) ∧ ∀ h, ins o v h = h r := by
  induction v with
  | nil => exact ⟨[o], List.Perm.refl _, fun h => rfl⟩
  | cons w v ih =>
    obtain ⟨r, hp, hr⟩ := ih fun w' hw' => hv w' (by simp [hw'])
    have e : ∀ h, ins o (w :: v) h = bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then false else h (o :: w :: v)) else ins o v (fun r => h (w :: r)) := by
      intro h
      change (Bool.rec (motive := fun _ => Bool) (ins o v (fun r => h (w :: r)))
        (Bool.rec (motive := fun _ => Bool) (h (o :: w :: v)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s) : Bool) = _
      rw [bR, bR]
    cases hb : Nat.ble w.s o.s with
    | true =>
      refine ⟨o :: w :: v, List.Perm.refl _, fun h => ?_⟩
      have : Nat.beq o.s w.s = false := Bool.eq_false_iff.2 fun h => hv w (by simp) (Nat.eq_of_beq_eq_true h).symm
      rw [e, hb, this]; rfl
    | false =>
      refine ⟨w :: r, (List.Perm.cons w hp).trans (List.Perm.swap _ _ _), fun h => ?_⟩
      rw [e, hb, hr]; rfl
lemma filter_perm {v : List W} (hv : (v.map W.s).Nodup) {a : W} (ha : a ∈ v) :
    (a :: v.filter (fun w => !Nat.beq w.s a.s)).Perm v := by
  induction v with
  | nil => simp at ha
  | cons w v ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hv
    have hne : ∀ x y : ℕ, x ≠ y → Nat.beq x y = false := fun x y h => Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · have : v.filter (fun w => !Nat.beq w.s a.s) = v := by
        rw [List.filter_eq_self]
        intro w' hw'
        rw [hne _ _ (hv.1 w' hw')]; rfl
      rw [List.filter_cons, this]; simp
    · rw [List.filter_cons, hne w.s a.s (fun e => hv.1 a ha e.symm)]
      simp only [Bool.not_false, ite_true]
      exact (List.Perm.swap _ _ _).trans ((ih hv.2 ha).cons w)
lemma filter2 {v : List W} {x y : ℕ} : v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y)) =
    (v.filter (fun w => !Nat.beq w.s x)).filter (fun w => !Nat.beq w.s y) := by
  rw [List.filter_filter]; congr 1; funext w; cases Nat.beq w.s x <;> cases Nat.beq w.s y <;> rfl
lemma filter1 {v : List W} {x : ℕ} : v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s x)) = v.filter (fun w => !Nat.beq w.s x) := by
  congr 1; funext w; cases Nat.beq w.s x <;> rfl
inductive Shape (o a c : W) (v : List W) : Bool → Bool → List W → Prop
  | ff {r} : (a :: c :: r).Perm (o :: v) → Shape o a c v false false r
  | tf {r} : (c :: r).Perm (o :: v) → Shape o a c v true false r
  | ft {r} : (a :: r).Perm (o :: v) → Shape o a c v false true r
  | tt {r} : r.Perm (o :: v) → Shape o a c v true true r
lemma Shape.cnt {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) (j : ℕ) :
    cnt r j + (bif ka then 0 else fl a j) + (bif kc then 0 else fl c j) = fl o j + cnt v j := by
  cases h with
  | ff h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tf h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | ft h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tt h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
lemma Shape.mem {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {w : W} (hw : w ∈ r) : w = o ∨ w ∈ v := by
  have : w ∈ o :: v := by
    cases h with
    | ff h => exact h.subset (by simp [hw])
    | tf h => exact h.subset (by simp [hw])
    | ft h => exact h.subset (by simp [hw])
    | tt h => exact h.subset (by simp [hw])
  simpa using this
lemma Shape.len {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) :
    r.length + (bif ka then 0 else 1) + (bif kc then 0 else 1) = v.length + 1 := by
  cases h with
  | ff h => have := h.length_eq; simp at this ⊢; omega
  | tf h => have := h.length_eq; simp at this ⊢; omega
  | ft h => have := h.length_eq; simp at this ⊢; omega
  | tt h => have := h.length_eq; simp at this ⊢; omega
lemma Shape.rep {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {S S' : Finset ℕ} (hr : Rep v S)
    (ha : a ∈ v) (hc : c ∈ v) (_hac : a.s ≠ c.s) (ho : o.s ∉ S)
    (hS : ∀ x, x ∈ S' ↔ x = o.s ∨ (x ∈ S ∧ (x = a.s → ka = true) ∧ (x = c.s → kc = true))) : Rep r S' := by
  have hov : ((o :: v).map W.s).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ho ?_, hr.1⟩
    rw [← hr.2, List.mem_toFinset]; exact hm
  have hvS : ∀ x, x ∈ v.map W.s ↔ x ∈ S := fun x => by rw [← hr.2, List.mem_toFinset]
  have hm : ∀ x, x ∈ (o :: v).map W.s ↔ x = o.s ∨ x ∈ S := fun x => by simp only [List.map_cons, List.mem_cons, hvS]
  have haS := (hvS a.s).1 (List.mem_map_of_mem ha)
  have hcS := (hvS c.s).1 (List.mem_map_of_mem hc)
  have hao : a.s ≠ o.s := fun e => ho (e ▸ haS)
  have hco : c.s ≠ o.s := fun e => ho (e ▸ hcS)
  cases h with
  | ff h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hn
    refine ⟨hn.2.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n1 : x ≠ a.s := fun e => hn.1.2 (e ▸ h1)
      have n2 : x ≠ c.s := fun e => hn.2.1 (e ▸ h1)
      rcases hx.1 (Or.inr (Or.inr h1)) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun e => absurd e n1, fun e => absurd e n2⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · rcases hx.2 (Or.inl e) with e' | e' | e'
        · exact absurd (e'.symm.trans e) hao
        · exact absurd (e'.symm.trans e) hco
        · exact e'
      · rcases hx.2 (Or.inr e) with e' | e' | e'
        · exact absurd (f1 e') Bool.false_ne_true
        · exact absurd (f2 e') Bool.false_ne_true
        · exact e'
  | tf h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ c.s := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (Or.inr h1) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun _ => rfl, fun e => absurd e n2⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · exact (hx.2 (Or.inl e)).resolve_left fun e' => hco (e'.symm.trans e)
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => Bool.false_ne_true (f2 e')
  | ft h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ a.s := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (Or.inr h1) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun e => absurd e n2, fun _ => rfl⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · exact (hx.2 (Or.inl e)).resolve_left fun e' => hao (e'.symm.trans e)
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => Bool.false_ne_true (f1 e')
  | tt h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    refine ⟨hn, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx
    rw [List.mem_toFinset, hS, hx]; simp
lemma shape_all {o a c : W} {v r : List W} (ho : ∀ w ∈ v, w.s ≠ o.s) (hp : r.Perm (o :: v)) (hv : (v.map W.s).Nodup)
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.s ≠ c.s) :
    Shape o a c v false false (r.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s c.s))) ∧
    Shape o a c v true false (r.filter (fun w => !(Nat.beq w.s c.s || Nat.beq w.s c.s))) ∧
    Shape o a c v false true (r.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))) ∧ Shape o a c v true true r := by
  have hnd : (r.map W.s).Nodup := by
    refine (hp.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => ho w hw, hv⟩
  have har : a ∈ r := hp.symm.subset (by simp [ha])
  have hcr : c ∈ r := hp.symm.subset (by simp [hc])
  refine ⟨.ff ?_, .tf ?_, .ft ?_, .tt hp⟩
  · rw [filter2]
    have h1 := filter_perm hnd har
    have h2 : c ∈ r.filter (fun w => !Nat.beq w.s a.s) := by
      rw [List.mem_filter]; refine ⟨hcr, ?_⟩
      rw [Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm]; rfl
    exact ((filter_perm (hnd.sublist (List.filter_sublist.map _)) h2).cons a).trans (h1.trans hp)
  · rw [filter1]; exact (filter_perm hnd hcr).trans hp
  · rw [filter1]; exact (filter_perm hnd har).trans hp
lemma cnt_two {v : List W} {a c : W} (ha : a ∈ v) (hc : c ∈ v) (hv : (v.map W.s).Nodup) (hac : a.s ≠ c.s) (j : ℕ) :
    fl a j + fl c j ≤ cnt v j := by
  have h1 := cnt_perm (filter_perm hv ha) j
  have h2 : c ∈ v.filter (fun w => !Nat.beq w.s a.s) := by
    rw [List.mem_filter]; refine ⟨hc, ?_⟩
    rw [Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm]; rfl
  have h3 := cnt_perm (filter_perm (hv.sublist (List.filter_sublist.map _)) h2) j
  simp only [cnt_cons] at h1 h3; omega
lemma cnt_one {v : List W} {a : W} (ha : a ∈ v) (hv : (v.map W.s).Nodup) (j : ℕ) : fl a j ≤ cnt v j := by
  have h1 := cnt_perm (filter_perm hv ha) j
  simp only [cnt_cons] at h1; omega
def opW (d : Bool) (a c : W) : W := bif d then ⟨a.s ||| c.s, a.a &&& c.a, a.b ||| c.b, (a.a &&& c.a) ||| (a.b ||| c.b), 0⟩
  else ⟨a.s &&& c.s, a.a ||| c.a, a.b &&& c.b, (a.a ||| c.a) ||| (a.b &&& c.b), 0⟩
lemma opW_s (d : Bool) (a c : W) : (opW d a c).s = op d a.s c.s := by cases d <;> rfl
lemma opW_ok {P : List ℕ} {a c : W} (d : Bool) (ha : WOk P a) (hc : WOk P c) : WOk P (opW d a c) := by
  cases d
  · refine ⟨isPk_or ha.pa hc.pa, isPk_and ha.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · have h : (a.a ||| c.a).testBit (5 * j) = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rw [opW_s, and_op]
      rcases h with h | h
      · rw [ha.ca j hj h]; simp [op]
      · rw [hc.ca j hj h]; simp [op]
    · have h : (a.b &&& c.b).testBit (5 * j) = true := h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      rw [opW_s, and_op, ha.cb j hj h.1, hc.cb j hj h.2, op_self]
  · refine ⟨isPk_and ha.pa, isPk_or ha.pb hc.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · have h : (a.a &&& c.a).testBit (5 * j) = true := h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      rw [opW_s, and_op, ha.ca j hj h.1, hc.ca j hj h.2, op_self]
    · have h : (a.b ||| c.b).testBit (5 * j) = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rw [opW_s, and_op]
      rcases h with h | h
      · rw [ha.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
      · rw [hc.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma op_good {l x y : ℕ} (d : Bool) (hx : Good l x) (hy : Good l y) : Good l (op d x y) := by
  refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
  · rw [op_bit, op_bit, hx.1 i j h h1 h2, hy.1 i j h h1 h2]
  · rw [op_bit, op_bit, hx.2 i j h h1 h2, hy.2 i j h h1 h2]
lemma fl_and {P : List ℕ} {a c : W} (ha : WOk P a) : a.c &&& c.c = pk P.length (fun j => fl a j * fl c j) := by
  rw [pk_of (isPk_and (y := c.c) ha.pc)]
  refine pk_congr fun j _ => ?_
  rw [Nat.testBit_and]; unfold fl; cases a.c.testBit (5 * j) <;> cases c.c.testBit (5 * j) <;> rfl
lemma fl_pk {P : List ℕ} {a : W} (ha : WOk P a) : a.c = pk P.length (fl a) := pk_of ha.pc
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
end sound
lemma pk_guard_rev : ∀ {n : ℕ} {f : ℕ → ℕ}, (∀ j < n, f j < 32) →
    Nat.beq (Nat.land (pk n f) (pk n (fun _ => 16))) (pk n (fun _ => 16)) = true → ∀ j < n, 16 ≤ f j := by
  intro n
  induction n with
  | zero => intro _ _ _ _ hj; omega
  | succ n ih =>
    intro f hf h j hj
    have h1 : pk n f < 2 ^ (5 * n) := pk_lt fun i hi => hf i (by omega)
    have h2 : pk n (fun _ => 16) < 2 ^ (5 * n) := pk_lt fun _ _ => by omega
    have he := Nat.eq_of_beq_eq_true h
    change pk (n + 1) f &&& pk (n + 1) (fun _ => 16) = pk (n + 1) (fun _ => 16) at he
    have hn16 : 16 ≤ f n := by
      have e4 := congrArg (fun x => x.testBit (5 * n + 4)) he
      rw [Nat.testBit_and, pk_succ, pk_succ, Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2] at e4
      have hge : ¬ 5 * n + 4 < 5 * n := by omega
      simp only [hge, ite_false, show 5 * n + 4 - 5 * n = 4 by omega] at e4
      have h16 : (16 : ℕ).testBit 4 = true := by decide
      rw [h16, Bool.and_true] at e4
      have hlt := hf n (by omega)
      by_contra hc
      have hno : (f n).testBit 4 = false := Nat.testBit_lt_two_pow (by omega)
      rw [hno] at e4; exact Bool.noConfusion e4
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hjn | rfl
    · refine ih (fun i hi => hf i (by omega)) (Nat.beq_eq.mpr (Nat.eq_of_testBit_eq fun i => ?_)) j hjn
      change ((pk n f) &&& (pk n (fun _ => 16))).testBit i = (pk n (fun _ => 16)).testBit i
      by_cases hi : i < 5 * n
      · have ei := congrArg (fun x => x.testBit i) he
        rw [Nat.testBit_and, pk_succ, pk_succ, Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2] at ei
        simpa [hi, Nat.testBit_and] using ei
      · rw [Nat.testBit_and, Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) (by omega)))]
        simp [show 5 * n ≤ i by omega]
    · exact hn16
def dupFlag (sk x s : ℕ) (v : List W) (pj : ℕ) : ℕ :=
  if sk.testBit 0 then 0 else if (x.testBit 0 || hasDup pj s v) then 1 else 0
lemma dupFlag_le (sk x s : ℕ) (v : List W) (pj : ℕ) : dupFlag sk x s v pj ≤ 1 := by
  unfold dupFlag; split_ifs <;> omega
lemma dedLoop_eq (ud : Bool) (P : List ℕ) : ∀ (k skip xy s : ℕ) (v : List W),
    dedLoop ud P skip xy s v (2 ^ (5 * k)) =
      2 ^ (5 * k) * pk P.length (fun j => bif ud then dupFlag (skip >>> (5 * j)) (xy >>> (5 * j)) s v (P.getD j 0) else 0) := by
  cases ud
  · intro k skip xy s v; simp [dedLoop, pk]
  induction P with
  | nil => intro k skip xy s v; simp [dedLoop, pk]
  | cons pj Ps ih =>
    intro k skip xy s v
    have e1 : Nat.shiftLeft (2 ^ (5 * k)) 5 = 2 ^ (5 * (k + 1)) := by
      change (2 ^ (5 * k)) <<< 5 = _
      rw [Nat.shiftLeft_eq, show 5 * (k + 1) = 5 * k + 5 by ring, pow_add]
    have land1 : ∀ n : ℕ, Nat.beq (Nat.land n 1) 1 = n.testBit 0 := fun n => by
      have hm : Nat.land n 1 = n % 2 := by
        change n &&& 1 = n % 2
        apply Nat.eq_of_testBit_eq; intro i; cases i <;> simp [Nat.testBit_mod_two_pow]
      rw [hm, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> decide
    have e2 := land1 skip
    have e3 := land1 xy
    have es : ∀ (m j : ℕ), Nat.shiftRight m 5 >>> (5 * j) = m >>> (5 * (j + 1)) := by
      intro m j; change (m >>> 5) >>> (5 * j) = _; rw [← Nat.shiftRight_add]; congr 1; ring
    change stA (dedLoop true Ps (Nat.shiftRight skip 5) (Nat.shiftRight xy 5) s v (Nat.shiftLeft (2 ^ (5 * k)) 5))
      (fun rest => Bool.rec (motive := fun _ => Nat)
        (Bool.rec (motive := fun _ => Nat) rest (Nat.add (2 ^ (5 * k)) rest)
          (Bool.rec (motive := fun _ => Bool) (hasDup pj s v) true (Nat.beq (Nat.land xy 1) 1)))
        rest (Nat.beq (Nat.land skip 1) 1)) = _
    rw [stA_eq, e1, ih (k + 1), e2, e3]
    conv_rhs => rw [List.length_cons]; unfold pk; rw [Finset.sum_range_succ']
    simp only [Nat.mul_zero, pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ, Nat.shiftRight_zero, Bool.cond_true]
    have hpk : pk Ps.length (fun j => dupFlag (Nat.shiftRight skip 5 >>> (5 * j)) (Nat.shiftRight xy 5 >>> (5 * j)) s v (Ps.getD j 0)) =
        pk Ps.length (fun j => dupFlag (skip >>> (5 * (j + 1))) (xy >>> (5 * (j + 1))) s v (Ps.getD j 0)) := by
      exact pk_congr fun j _ => by rw [es, es]
    rw [hpk]
    have hpow : 2 ^ (5 * (k + 1)) = 2 ^ (5 * k) * 2 ^ 5 := by rw [show 5 * (k + 1) = 5 * k + 5 by ring, pow_add]
    have hsum : (∑ x ∈ Finset.range Ps.length, dupFlag (skip >>> (5 * (x + 1))) (xy >>> (5 * (x + 1))) s v (Ps.getD x 0) * 2 ^ (5 * (x + 1))) =
        2 ^ 5 * pk Ps.length (fun j => dupFlag (skip >>> (5 * (j + 1))) (xy >>> (5 * (j + 1))) s v (Ps.getD j 0)) := by
      unfold pk; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show 5 * (j + 1) = 5 * j + 5 by ring, pow_add]; ring
    rw [hsum]
    cases hsk : skip.testBit 0 <;> cases hxy : xy.testBit 0 <;> cases hd : hasDup pj s v <;>
      simp [dupFlag, hsk, hxy, hd, hpow] <;> ring
lemma dedLoop_pk (ud : Bool) (P : List ℕ) (skip xy s : ℕ) (v : List W) :
    dedLoop ud P skip xy s v 1 = pk P.length (fun j => bif ud then dupFlag (skip >>> (5 * j)) (xy >>> (5 * j)) s v (P.getD j 0) else 0) := by
  simpa [Nat.mul_zero, pow_zero, one_mul] using dedLoop_eq ud P 0 skip xy s v
lemma hasDup_mem {n s : ℕ} {v : List W} (h : hasDup n s v = true) :
    ∃ w ∈ v, s &&& n = w.s &&& n := by
  induction v with
  | nil => simp [hasDup] at h
  | cons w v ih =>
    change Bool.rec (hasDup n s v) true (Nat.beq (Nat.land (Nat.xor w.s s) n) 0) = true at h
    rw [bR] at h
    cases h1 : Nat.beq (Nat.land (Nat.xor w.s s) n) 0 with
    | true =>
      have e : (w.s ^^^ s) &&& n = 0 := Nat.eq_of_beq_eq_true h1
      refine ⟨w, by simp, ?_⟩
      apply Nat.eq_of_testBit_eq; intro i
      have ei := congrArg (fun x => x.testBit i) e
      simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at ei ⊢
      cases hn : n.testBit i <;> cases hw : w.s.testBit i <;> cases hs : s.testBit i <;> simp_all
    | false =>
      rw [h1, Bool.cond_false] at h
      obtain ⟨w', hw', he⟩ := ih h
      exact ⟨w', by simp [hw'], he⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma bi_st {ud : Bool} {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {ka kc : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hb : Bi R d' a.s c.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v) (hka : ka = decide (a.s ∈ S')) (hkc : kc = decide (c.s ∈ S'))
    (hsh : Shape (opW d' a c) a c v ka kc r) :
    StOk P T l k (z + (a.c &&& c.c) - (opW d' a c).c - dedLoop ud P (Nat.lor a.c c.c) (opW d' a c).c (opW d' a c).s v 1 - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
    Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true ∧
    Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c - dedLoop ud P (Nat.lor a.c c.c) (opW d' a c).c (opW d' a c).s v 1) g) g = true := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hab : a.s ≠ c.s := hb.1
  have hfr := hb.fresh hl hm.2
  have hfS : (opW d' a c).s ∉ S := by rw [opW_s]; exact fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha; have wc := hs.wok c hc
  have wo := opW_ok d' wa wc
  have hrep : Rep r S' := by
    refine hsh.rep hs.rep ha hc hab hfS fun x => ?_
    obtain ⟨_, U, e1, e2, _⟩ := hb
    rw [opW_s] at hfS ⊢
    rw [e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_, ?_⟩
        · rintro rfl; rw [hka, e2]; simp [h]
        · rintro rfl; rw [hkc, e2]; simp [h]
    · rintro (h | ⟨h, f1, f2⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · have := f2 h; rw [hkc, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hsh.mem hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hsh.mem hw with rfl | h
    · rw [opW_s]; exact op_good _ (hs.good a ha) (hs.good c hc)
    · exact hs.good w h
  let dj : ℕ → ℕ := fun j => bif ud then dupFlag ((Nat.lor a.c c.c) >>> (5 * j)) ((opW d' a c).c >>> (5 * j)) (opW d' a c).s v (P.getD j 0) else 0
  have hdj_le : ∀ j, dj j ≤ 1 := fun j => by cases ud <;> simp [dj, dupFlag_le]
  have hdj_spec : ∀ j < P.length, dj j = 1 → fl a j = 0 ∧ fl c j = 0 ∧ (opW d' a c).s &&& P.getD j 0 ∈ C (P.getD j 0) (Im (P.getD j 0) S) := by
    intro j hj h1
    cases ud
    · simp [dj] at h1
    dsimp only [dj] at h1
    unfold dupFlag at h1
    rw [no, Nat.testBit_shiftRight, Nat.testBit_or, Nat.add_zero] at h1
    cases hsk : a.c.testBit (5 * j) || c.c.testBit (5 * j)
    · rw [hsk] at h1; simp only [Bool.false_eq_true, ite_false] at h1
      have hfac : fl a j = 0 ∧ fl c j = 0 := by
        simp only [Bool.or_eq_false_iff] at hsk; simp [fl, hsk.1, hsk.2]
      refine ⟨hfac.1, hfac.2, ?_⟩
      cases hxy : (((opW d' a c).c >>> (5 * j)).testBit 0 || hasDup (P.getD j 0) (opW d' a c).s v)
      · rw [hxy] at h1; simp at h1
      · rw [Nat.testBit_shiftRight, Nat.add_zero, Bool.or_eq_true] at hxy
        rcases hxy with ho1 | hdup
        · exact Cst_mem (wo.cst hj ho1)
        · obtain ⟨w, hw, he⟩ := hasDup_mem hdup
          rw [he]; exact Im_mem (hs.rep.mem.2 ⟨w, hw, rfl⟩)
    · rw [hsk] at h1; simp at h1
  let b' : ℕ → ℕ := fun j => b j - max (max (fl a j) (fl c j)) (dj j)
  have hcl' : Cl P T k b' S' := by
    intro j hj q hq hsol
    have hl1 := hle j hj
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true ∨ c.c.testBit (5 * j) = true
    · refine hcl j hj q ?_ (hb.kill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
      have : 1 ≤ max (fl a j) (fl c j) := by rcases hkill with h | h <;> simp [fl, h]
      have := fl_le a j; have := fl_le c j; have := hdj_le j; omega
    · push Not at hkill
      have e1a : fl a j = 0 := by simp [fl, hkill.1]
      have e2c : fl c j = 0 := by simp [fl, hkill.2]
      by_cases hd1 : dj j = 1
      · obtain ⟨_, _, hmem⟩ := hdj_spec j hj hd1
        have hsol' : Sol (P.getD j 0) (T &&& P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S)) :=
          hsol.mono le_rfl (C_Im_sub hb.sub.2.2 (by rw [← opW_s]; exact hmem) subset_rfl)
        refine hcl j hj q ?_ hsol'
        rw [hd1] at hq; omega
      · have hd0 : dj j = 0 := by have := hdj_le j; omega
        refine hcl j hj (q + 1) ?_ (hb.im hsol)
        rw [e1a, e2c, hd0] at hq; simp only [Nat.max_self, Nat.sub_zero] at hq; omega
  have hmin := hb.min hl hm.2
  have hle' := cnt_le X hrep hwok hcl' hmin hk
  have hm00 : max 0 0 = 0 := rfl
  have hm01 : max 0 1 = 1 := rfl
  have hm10 : max 1 0 = 1 := rfl
  have hm11 : max 1 1 = 1 := rfl
  have h_bounds : ∀ j < P.length,
      16 ≤ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j - dj j ∧
      16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j < 32 ∧
      fl (opW d' a c) j ≤ 16 + b j - cnt v j + fl a j * fl c j := by
    intro j hj
    have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_two ha hc hs.rep.1 hab j; have q4 := hb15 j hj
    have q5 := hsh.cnt j; have q6 := fl_le a j; have q7 := fl_le c j; have q8 := fl_le (opW d' a c) j
    have q10 := hdj_le j
    have hd_fa : dj j = 1 → fl a j = 0 ∧ fl c j = 0 := fun h =>
      let ⟨x1, x2, _⟩ := hdj_spec j hj h; ⟨x1, x2⟩
    simp only [b'] at q2
    rcases Nat.eq_zero_or_pos (dj j) with hd0 | hd1
    · rw [hd0] at q2 ⊢
      generalize fl a j = fa at *; generalize fl c j = fc at *; generalize fl (opW d' a c) j = fo at *
      interval_cases fa <;> interval_cases fc <;> cases ka <;> cases kc <;>
        simp only [hm00, hm01, hm10, hm11, Bool.cond_true, Bool.cond_false, Nat.add_zero, Nat.sub_zero] at q2 q3 q5 ⊢ <;> omega
    · have hd_eq : dj j = 1 := by omega
      obtain ⟨e1a, e2c⟩ := hd_fa hd_eq
      have hb_pos : 1 ≤ b j := by
        by_contra hb0
        have hbz : b j = 0 := by omega
        obtain ⟨q, hqk, hsol⟩ := hmin.const (n := P.getD j 0) (X.hP j hj).1 (X.hP j hj).2.1 (X.hP j hj).2.2
        have hmem := (hdj_spec j hj hd_eq).2.2
        have hsol' := hsol.mono le_rfl (C_Im_sub hb.sub.2.2 (by rw [← opW_s]; exact hmem) subset_rfl)
        exact hcl j hj q (by omega) hsol'
      rw [hd_eq] at q2 ⊢
      rw [e1a, e2c] at q2 q5 ⊢
      generalize fl (opW d' a c) j = fo at *
      cases ka <;> cases kc <;>
        simp only [hm00, hm01, hm10, hm11, Bool.cond_true, Bool.cond_false, Nat.add_zero, Nat.sub_zero, Nat.zero_mul] at q2 q5 ⊢ <;> omega
  have e1 : z + (a.c &&& c.c) - (opW d' a c).c = pk P.length (fun j => 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j) := by
    rw [hz, fl_and wa, fl_pk wo, pk_add, pk_sub]
    intro j hj; exact (h_bounds j hj).2.2
  have e2 : z + (a.c &&& c.c) - (opW d' a c).c - dedLoop ud P (Nat.lor a.c c.c) (opW d' a c).c (opW d' a c).s v 1 =
      pk P.length (fun j => 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j - dj j) := by
    rw [e1, dedLoop_pk, pk_sub]
    intro j hj
    have h1 := (h_bounds j hj).1; have h2 := hdj_le j
    have : (bif ud then dupFlag ((Nat.lor a.c c.c) >>> (5 * j)) ((opW d' a c).c >>> (5 * j)) (opW d' a c).s v (P.getD j 0) else 0) = dj j := rfl
    rw [this]; omega
  have hg1 : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
    rw [e1, nl, X.hg, pk_guard]; · simp
    intro j hj; have := (h_bounds j hj).1; have := (h_bounds j hj).2.1; omega
  have hg2 : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c - dedLoop ud P (Nat.lor a.c c.c) (opW d' a c).c (opW d' a c).s v 1) g) g = true := by
    rw [e2, nl, X.hg, pk_guard]; · simp
    intro j hj; have := (h_bounds j hj).1; have := (h_bounds j hj).2.1; omega
  have num : ∀ j < P.length, 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j - dj j -
      (bif ka then fl a j else 0) - (bif kc then fl c j else 0) = 16 + b' j - cnt r j := by
    intro j hj
    have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_two ha hc hs.rep.1 hab j; have q4 := hb15 j hj
    have q5 := hsh.cnt j; have q6 := fl_le a j; have q7 := fl_le c j; have q8 := fl_le (opW d' a c) j
    have q9 := (h_bounds j hj).1; have q10 := hdj_le j
    have hd_fa : dj j = 1 → fl a j = 0 ∧ fl c j = 0 := fun h =>
      let ⟨x1, x2, _⟩ := hdj_spec j hj h; ⟨x1, x2⟩
    simp only [b'] at q2 ⊢
    rcases Nat.eq_zero_or_pos (dj j) with hd0 | hd1
    · rw [hd0] at q9 q2 ⊢
      generalize fl a j = fa at *; generalize fl c j = fc at *; generalize fl (opW d' a c) j = fo at *
      interval_cases fa <;> interval_cases fc <;> cases ka <;> cases kc <;>
        simp only [hm00, hm01, hm10, hm11, Bool.cond_true, Bool.cond_false, Nat.add_zero, Nat.sub_zero] at q2 q3 q5 q9 ⊢ <;> omega
    · have hd_eq : dj j = 1 := by omega
      obtain ⟨e1a, e2c⟩ := hd_fa hd_eq
      rw [hd_eq] at q2 q9 ⊢
      rw [e1a, e2c] at q2 q5 q9 ⊢
      generalize fl (opW d' a c) j = fo at *
      cases ka <;> cases kc <;>
        simp only [hm00, hm01, hm10, hm11, Bool.cond_true, Bool.cond_false, Nat.add_zero, Nat.sub_zero, Nat.zero_mul] at q2 q5 q9 ⊢ <;> omega
  refine ⟨⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩, hg1, hg2⟩
  · have := hb15 j hj; simp only [b']; omega
  · rw [e2]
    have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have ec : (bif kc then c.c else 0) = pk P.length (fun j => bif kc then fl c j else 0) := by
      cases kc
      · simp [pk]
      · exact fl_pk wc
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    have le2 : ∀ j, (bif kc then fl c j else 0) ≤ 1 := fun j => by cases kc <;> simp [fl_le]
    rw [ea, ec, pk_sub, pk_sub]
    · exact pk_congr fun j hj => num j hj
    · intro j hj; have := (h_bounds j hj).1; have := le1 j; have := le2 j; omega
    · intro j hj; have := (h_bounds j hj).1; have := le1 j; omega
lemma drop_ok {k' t : ℕ} {v : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {i : ℕ} (hr : Rep v S)
    (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S')
    (ha : a ∈ v) (hk : a.s ∉ S')
    (hu : (Nat.land (sp (pos' t) l a.s) (wst (pos' t) l v)).testBit i = true) :
    bif d' then c.s.testBit (NN + i) = false else c.s.testBit i = true := by
  obtain ⟨hli, u1, u2⟩ := uq_of hr ha hu
  obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
  obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
  have hac : c.s ≠ a.s := hb.1.symm
  have hsub := hb.sub.2.2 hw
  rw [Finset.mem_insert] at hsub
  have hg : sepb NN (pos' t) (op d' a.s c.s) i = true := by
    rcases hsub with rfl | h
    · exact hs
    · have := u2 w h (fun e => hk (e ▸ hw))
      rw [this] at hs; simp at hs
  have hcn := u2 c.s hb.sub.2.1 hac
  revert hg hcn u1
  unfold sepb; simp only [op_bit]
  cases pos' t <;> cases d' <;> cases a.s.testBit i <;> cases a.s.testBit (NN + i) <;> cases c.s.testBit i <;>
    cases c.s.testBit (NN + i) <;> simp
end sound
def mkx (d : Bool) (l o : ℕ) (w : W) : X := ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩
lemma mkX_eq (d : Bool) (l o : ℕ) (v : List W) : mkX d l o v = v.map (mkx d l o) := by
  induction v with
  | nil => rfl
  | cons w v ih => change _ :: mkX d l o v = _; rw [ih]; rfl
def modeF (n e : ℕ) : (W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) → W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then f2 else f1) else f0
lemma node_eq (ud : Bool) (Q : List ℕ) (f : ℕ → List W → List (Nat × Nat × Nat) → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (hist : List (Nat × Nat × Nat)) (go : (X → X → Bool) → List X → Bool) :
    node ud Q f d l m g e n z v hist go = go (pair (modeF n e (mid ud Q f d l m g e (Nat.pred n) z v hist))) (v.map (mkx d l (wst d l v))) := by
  rw [← mkX_eq]; unfold node modeF
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
lemma modeF_false {n e : ℕ} {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {a c : W} {da dc : ℕ} {s x y : ℕ}
    (hf : modeF n e h a c da dc s x y = false) (h0 : ¬ n ≤ e → da = 0 ∧ dc = 0) (h1 : ¬ n + 1 ≤ e → da = 0 ∨ dc = 0) :
    h a c da dc s x y = false := by
  unfold modeF at hf
  cases b1 : Nat.ble n e with
  | false =>
    have := h0 (fun h => by rw [Nat.ble_eq_true_of_le h] at b1; simp at b1)
    rw [b1, this.1, this.2] at hf; rw [this.1, this.2]; exact hf
  | true =>
    cases b2 : Nat.ble (Nat.succ n) e with
    | false =>
      have := h1 (fun h => by rw [Nat.ble_eq_true_of_le h] at b2; simp at b2)
      have h3 : Nat.beq (Nat.mul da dc) 0 = true := by
        change Nat.beq (da * dc) 0 = true
        rcases this with h | h <;> simp [h]
      rw [b1, b2] at hf
      simp only [Bool.cond_true, Bool.cond_false, f1, h3] at hf
      exact hf
    | true => rw [b1, b2] at hf; exact hf
def dfc (d d' : Bool) (l o : ℕ) (a c : W) : ℕ := bif d' then Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN)
  else Nat.xor (Nat.land (Nat.land (sp d l a.s) o) c.s) (Nat.land (sp d l a.s) o)
lemma pair_false {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {d : Bool} {l o : ℕ} {a c : W}
    (hp : pair h (mkx d l o a) (mkx d l o c) = false) (d' : Bool) :
    h a c (dfc d d' l o a c) (dfc d d' l o c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false := by
  simp only [pair, mkx, bR] at hp
  rw [Bool.cond_eq_ite] at hp
  split_ifs at hp with h1
  · cases d'
    · rw [Bool.not_eq_true] at h1; exact h1
    · exact hp
lemma put_eq {m : ℕ} {o : W} {v : List W} (ho : Nat.lor o.a o.b = o.c) (hr : o.r = 0) (h0 : o.s ≠ 0) (h1 : o.s ≠ m) (h : List W → Bool) :
    put m o.s o.a o.b v h = ins o v h := by
  have hb0 : Nat.beq o.s 0 = false := Bool.eq_false_iff.2 fun h => h0 (Nat.eq_of_beq_eq_true h)
  have hb1 : Nat.beq o.s m = false := Bool.eq_false_iff.2 fun h => h1 (Nat.eq_of_beq_eq_true h)
  simp only [put, st_eq, hb0, hb1, ho]
  rw [← hr]
lemma mid_false {ud : Bool} {Q : List ℕ} {f : ℕ → List W → List (Nat × Nat × Nat) → Bool} {d : Bool} {l m g e n z : ℕ} {v : List W} {hist : List (Nat × Nat × Nat)} {a c : W} {da dc : ℕ} {d' : Bool}
    (hg1 : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true)
    (hg2 : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c - dedLoop ud Q (Nat.lor a.c c.c) (opW d' a c).c (opW d' a c).s v 1) g) g = true)
    (h : mid ud Q f d l m g e n z v hist a c da dc (opW d' a c).s (opW d' a c).a (opW d' a c).b = false) :
    kids (childC (fun z' r' => f z' r' (((opW d' a c).s, a.s, c.s) :: hist)) d l g) e n
      (z + (a.c &&& c.c) - (opW d' a c).c - dedLoop ud Q (Nat.lor a.c c.c) (opW d' a c).c (opW d' a c).s v 1)
      a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0)
      (put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v) = false := by
  have ec : Nat.lor (opW d' a c).a (opW d' a c).b = (opW d' a c).c := by cases d' <;> rfl
  simp only [mid, st_eq, ec, bR] at h
  change (bif Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g then
    bif Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c - dedLoop ud Q (Nat.lor a.c c.c) (opW d' a c).c (opW d' a c).s v 1) g) g then
      kids (childC (fun z' r' => f z' r' (((opW d' a c).s, a.s, c.s) :: hist)) d l g) e n
        (z + (a.c &&& c.c) - (opW d' a c).c - dedLoop ud Q (Nat.lor a.c c.c) (opW d' a c).c (opW d' a c).s v 1)
        a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0)
        (put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v)
    else false
    else false) = false at h
  rw [hg1, hg2] at h
  exact h
lemma kids_false {ch : ((List W → Bool) → Bool) → ℕ → Bool} {e n z x y a c : ℕ} {oa oc : Bool} {mk : (List W → Bool) → Bool}
    (h : kids ch e n z x y a c oa oc mk = false) :
    (oa = true → oc = true → ch (fun h => mk (fun r => rm a c r h)) z = false) ∧
    (oc = true → n + 1 ≤ e → ch (fun h => mk (fun r => rm c c r h)) (z - x) = false) ∧
    (oa = true → n + 1 ≤ e → ch (fun h => mk (fun r => rm a a r h)) (z - y) = false) ∧
    (n + 2 ≤ e → ch mk (z - x - y) = false) := by
  simp only [kids, bR] at h
  have b1 : n + 1 ≤ e → Nat.ble (Nat.succ n) e = true := fun h => Nat.ble_eq_true_of_le h
  have b2 : n + 2 ≤ e → Nat.ble (Nat.succ (Nat.succ n)) e = true := fun h => Nat.ble_eq_true_of_le h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h1 h2; subst h1 h2
    revert h; simp only [Bool.cond_true]; cases ch (fun h => mk (fun r => rm a c r h)) z <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch (fun h => mk (fun r => rm c c r h)) (Nat.sub z x) = false
    cases ch (fun h => mk (fun r => rm c c r h)) (Nat.sub z x) <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch (fun h => mk (fun r => rm a a r h)) (Nat.sub z y) = false
    cases ch (fun h => mk (fun r => rm a a r h)) (Nat.sub z y) <;> simp
  · intro h2; rw [b2 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch mk (Nat.sub (Nat.sub z x) y) = false
    cases ch mk (Nat.sub (Nat.sub z x) y) <;> simp
lemma Live.rel {R' : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Live R' m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab hal _ ih => exact .bi hab (hR _ _ _ hal) ih
lemma Bi.rel {R' : ℕ → ℕ} {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hR : ∀ d a b, Al R d a b → Al R' d a b) : Bi R' d a b S S' := by
  obtain ⟨hab, U, e1, e2, hal⟩ := h; exact ⟨hab, U, e1, e2, hR _ _ _ hal⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma rect_ok {t k k' z : ℕ} {r : List W} {S : Finset ℕ} (hr : StOk P T l k z r S) (hm : Min R m T k' t S) (hk : k' ≤ k)
    (hn : r.length + t = k + 1) : rect (pos' t) l (wst (pos' t) l r) r [] = false := by
  cases hrect : rect (pos' t) l (wst (pos' t) l r) r [] with
  | false => rfl
  | true =>
      exfalso
      have hs := hm.size
      have hcard := hr.rep.card
      have hpos : 0 < S.card := hm.1.pos
      have htight : S.card + t = k' + 1 := by omega
      rw [rect_false (o := wst (pos' t) l r)] at hrect; · exact Bool.false_ne_true hrect
      · have hnd : r.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hr.rep.1
        refine hnd.imp_of_mem fun {a b} ha hb' hab => ?_
        by_contra hhit
        rw [Bool.not_eq_false] at hhit
        obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec hhit
        have hu : ∀ w, ∀ i, (Nat.land (sp (pos' t) l w) (wst (pos' t) l r)).testBit i = true → AA.testBit i = true := by
          intro w i hi
          simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
          exact (X.lg i hi.1.1).2
        obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x1
        obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x2
        obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y1
        obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y2
        obtain ⟨l1, u1⟩ := uq_of hr.rep ha a3
        obtain ⟨l2, u2⟩ := uq_of hr.rep hb' b3
        obtain ⟨l3, u3⟩ := uq_of hr.rep ha c3
        obtain ⟨l4, u4⟩ := uq_of hr.rep hb' d3
        have g1 : ∀ w ∈ S, w.testBit i1 = w.testBit i2 := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
        have g2 : ∀ w ∈ S, w.testBit (NN + j1) = w.testBit (NN + j2) := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
        have ma := hr.rep.mem.2 ⟨a, ha, rfl⟩
        have mb := hr.rep.mem.2 ⟨b, hb', rfl⟩
        rcases Nat.eq_zero_or_pos t with rfl | htp
        · have hd' : pos' 0 = false := by simp [pos']
          rw [hd'] at u1 u2 u3 u4
          exact rect0 hm.1 hm.2 (by simpa using htight) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
        · have hd' : pos' t = true := by simp [pos', htp]
          rw [hd'] at u1 u2 u3 u4
          exact rect1 hm.1 hm.2 htight (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
      · simp
lemma hit_ht {k z : ℕ} {r : List W} {S : Finset ℕ} {d : Bool} (hr : StOk P T l k z r S) {a b : W} (ha : a ∈ r) (hb : b ∈ r)
    (h : hit (flag false l (wst d l r) a) (flag false l (wst d l r) b) = true) : Ht NN m T d S a.s b.s := by
  obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec h
  have hu : ∀ w, ∀ i, (Nat.land (sp false l w) (wst d l r)).testBit i = true → AA.testBit i = true := by
    intro w i hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
    exact (X.lg i hi.1.1).2
  have uq : ∀ {w : W} {i : ℕ}, w ∈ r → (Nat.land (sp false l w.s) (wst d l r)).testBit i = true →
      l.testBit i = true ∧ Uq NN d S w.s i ∧ w.s.testBit i = true := by
    intro w i hw hi
    have hi2 := hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi2
    obtain ⟨⟨hl, hs⟩, ho⟩ := hi2
    have hsd : sepb NN d w.s i = true := by
      cases d
      · exact hs
      · exact sepb_weak _ hs
    obtain ⟨q1, q2⟩ := uq_of hr.rep hw (d := d) (l := l) (i := i) (by
      simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true]; exact ⟨⟨hl, hsd⟩, ho⟩)
    refine ⟨q1, q2, ?_⟩
    revert hs; simp only [sepb, Bool.cond_false]; cases w.s.testBit i <;> simp
  obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x1
  obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x2
  obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y1
  obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y2
  obtain ⟨l1, u1, p1⟩ := uq ha a3
  obtain ⟨l2, u2, p2⟩ := uq hb b3
  obtain ⟨l3, u3, p3⟩ := uq ha c3
  obtain ⟨l4, u4, p4⟩ := uq hb d3
  refine ⟨i1, i2, j1, j2, (X.lg _ l1).1, (X.lg _ l2).1, (X.lg _ l3).1, (X.lg _ l4).1, ?_, ?_, u1, u2, u3, u4, by rw [p1, p3], by rw [p2, p4]⟩
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
end sound
lemma hits_true {f : ℕ} {m : List ℕ} (h : hits f m = true) : ∃ e ∈ m, hit f e = true := by
  by_contra hc
  push Not at hc
  rw [hits_false fun e he => Bool.eq_false_iff.2 (hc e he)] at h; exact Bool.false_ne_true h
lemma app_mem {x y : List ℕ} {e : ℕ} : e ∈ app x y ↔ e ∈ x ∨ e ∈ y := by
  induction x with
  | nil => simp [app]
  | cons a x ih =>
    change e ∈ a :: app x y ↔ _
    simp only [List.mem_cons, ih, or_assoc]
def CmOk (F : W → ℕ) (r : List W) (col : ℕ → ℕ) (c : Cm) : Prop := ∃ κ ≤ 1, (∀ e ∈ c.a, ∃ w ∈ r, F w = e ∧ col w.s = κ) ∧
  ∀ e ∈ c.b, ∃ w ∈ r, F w = e ∧ col w.s = 1 - κ
lemma join_false {F : W → ℕ} {r : List W} {col : ℕ → ℕ} {k : List Cm → Bool} {w : W} (hw1 : col w.s ≤ 1)
    (hh : ∀ w' ∈ r, hit (F w) (F w') = true → col w.s ≠ col w'.s)
    (hk : ∀ cs, (∀ c ∈ cs, CmOk F (w :: r) col c) → k cs = false) : ∀ (cs : List Cm) (S O : List ℕ) (Q : List Cm),
    (∀ c ∈ cs, CmOk F r col c) → (∀ c ∈ Q, CmOk F (w :: r) col c) → (∀ e ∈ S, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = col w.s) →
    (∀ e ∈ O, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = 1 - col w.s) → join k (F w) cs S O Q = false := by
  intro cs
  induction cs with
  | nil =>
    intro S O Q _ hQ hS hO
    refine hk _ fun c hc => ?_
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact ⟨col w.s, hw1, hS, hO⟩
    · exact hQ c hc
  | cons c cs ih =>
    intro S O Q hcs hQ hS hO
    have hc := hcs c (by simp)
    have hcs' : ∀ c ∈ cs, CmOk F r col c := fun c' h => hcs c' (by simp [h])
    obtain ⟨κ, hκ, ha, hb⟩ := hc
    have e : join k (F w) (c :: cs) S O Q = bif hits (F w) c.a then (bif hits (F w) c.b then true else join k (F w) cs (app c.b S) (app c.a O) Q)
        else (bif hits (F w) c.b then join k (F w) cs (app c.a S) (app c.b O) Q else join k (F w) cs S O (c :: Q)) := by
      change (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (join k (F w) cs S O (c :: Q)) (join k (F w) cs (app c.a S) (app c.b O) Q) (hits (F w) c.b))
        (Bool.rec (motive := fun _ => Bool) (join k (F w) cs (app c.b S) (app c.a O) Q) true (hits (F w) c.b)) (hits (F w) c.a) : Bool) = _
      rw [bR, bR, bR]
    rw [e]
    have hA : hits (F w) c.a = true → κ = 1 - col w.s := by
      intro h
      obtain ⟨x, hx, hhx⟩ := hits_true h
      obtain ⟨w', hw', e1, e2⟩ := ha x hx
      have := hh w' hw' (by rw [e1]; exact hhx)
      omega
    have hB : hits (F w) c.b = true → κ = col w.s := by
      intro h
      obtain ⟨x, hx, hhx⟩ := hits_true h
      obtain ⟨w', hw', e1, e2⟩ := hb x hx
      have := hh w' hw' (by rw [e1]; exact hhx)
      omega
    have up : ∀ {κ' : ℕ} {L : List ℕ}, (∀ e ∈ L, ∃ w' ∈ r, F w' = e ∧ col w'.s = κ') → ∀ e ∈ L, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = κ' := by
      intro κ' L h e he
      obtain ⟨w', h1, h2⟩ := h e he
      exact ⟨w', by simp [h1], h2⟩
    cases h1 : hits (F w) c.a with
    | true =>
      have k1 := hA h1
      cases h2 : hits (F w) c.b with
      | true => have k2 := hB h2; omega
      | false =>
        simp only [Bool.cond_true, Bool.cond_false]
        refine ih _ _ _ hcs' hQ ?_ ?_
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up hb e h; exact ⟨w', q1, q2, by omega⟩
          · exact hS e h
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up ha e h; exact ⟨w', q1, q2, by omega⟩
          · exact hO e h
    | false =>
      cases h2 : hits (F w) c.b with
      | true =>
        have k2 := hB h2
        simp only [Bool.cond_true, Bool.cond_false]
        refine ih _ _ _ hcs' hQ ?_ ?_
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up ha e h; exact ⟨w', q1, q2, by omega⟩
          · exact hS e h
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up hb e h; exact ⟨w', q1, q2, by omega⟩
          · exact hO e h
      | false =>
        simp only [Bool.cond_false]
        refine ih _ _ _ hcs' ?_ hS hO
        intro c' hc'
        simp only [List.mem_cons] at hc'
        rcases hc' with rfl | hc'
        · exact ⟨κ, hκ, up ha, up hb⟩
        · exact hQ c' hc'
lemma bip_aux {l o : ℕ} {col : ℕ → ℕ} : ∀ (v r : List W) (cs : List Cm), (∀ w ∈ v, col w.s ≤ 1) → (∀ c ∈ cs, CmOk (flag false l o) r col c) →
    (∀ w ∈ v, ∀ w' ∈ r, hit (flag false l o w) (flag false l o w') = true → col w.s ≠ col w'.s) →
    v.Pairwise (fun a b => hit (flag false l o b) (flag false l o a) = true → col b.s ≠ col a.s) → bip l o v cs = false := by
  intro v
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro r cs h1 h2 h3 h4
    rw [List.pairwise_cons] at h4
    change join (bip l o v) (flag false l o w) cs [flag false l o w] [] [] = false
    refine join_false (F := flag false l o) (h1 w (by simp)) (h3 w (by simp)) ?_ cs _ _ _ h2 (by simp) ?_ (by simp)
    · intro cs' hcs'
      refine ih (w :: r) cs' (fun x hx => h1 x (by simp [hx])) hcs' ?_ h4.2
      intro x hx w' hw'
      simp only [List.mem_cons] at hw'
      rcases hw' with rfl | hw'
      · exact h4.1 x hx
      · exact h3 x (by simp [hx]) w' hw'
    · intro e he
      simp only [List.mem_singleton] at he
      exact ⟨w, by simp, he.symm, rfl⟩
lemma anyE_false : ∀ {m : List ℕ}, m.Pairwise (fun p q => hit p q = false) → anyE m = false := by
  intro m
  induction m with
  | nil => intro _; rfl
  | cons f t ih =>
    intro h
    rw [List.pairwise_cons] at h
    change (Bool.rec (motive := fun _ => Bool) (anyE t) true (hits f t) : Bool) = false
    rw [bR, hits_false h.1, ih h.2]; rfl
lemma rmF_eq (F : W → ℕ) (f : ℕ) (t : List W) : rmF f (t.map F) = (t.eraseP (fun q => hit f (F q))).map F := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    change (Bool.rec (motive := fun _ => List ℕ) (F x :: rmF f (t.map F)) (t.map F) (hit f (F x)) : List ℕ) = _
    rw [List.eraseP_cons]
    cases h : hit f (F x)
    · simp [ih]
    · simp
lemma eraseP_not {α : Type} {p : α → Bool} {a : α} : ∀ {t : List α}, t.Nodup → a ∈ t → p a = true → (∀ x ∈ t, p x = true → x = a) → a ∉ t.eraseP p := by
  intro t
  induction t with
  | nil => intro _ h; simp at h
  | cons x t ih =>
    intro hn ha hp hx
    rw [List.nodup_cons] at hn
    rw [List.eraseP_cons]
    cases h : p x
    · have hax : a ≠ x := fun e => by rw [← e, hp] at h; simp at h
      simp only [Bool.false_eq_true, ite_false, List.mem_cons, not_or]
      simp only [List.mem_cons] at ha
      exact ⟨hax, ih hn.2 (ha.resolve_left hax) hp fun y hy => hx y (by simp [hy])⟩
    · have := hx x (by simp) h
      subst this
      simpa using hn.1
lemma star_false {F : W → ℕ} {a : W} : ∀ {v : List W}, v.Nodup → star (v.map F) = false →
    ∃ p q : W, [p, q].Sublist v ∧ hit (F p) (F q) = true ∧ p ≠ a ∧ q ≠ a := by
  intro v hn hst
  by_contra hno
  push Not at hno
  have bad : ∀ p q : W, [p, q].Sublist v → hit (F p) (F q) = true → p = a ∨ q = a := by
    intro p q h1 h2
    by_cases h : p = a
    · exact Or.inl h
    · exact Or.inr (hno p q h1 h2 h)
  clear hno
  have key : star (v.map F) = true := by
    clear hst
    induction v with
    | nil => rfl
    | cons w t ih =>
      rw [List.nodup_cons] at hn
      have bt : ∀ p q : W, [p, q].Sublist t → hit (F p) (F q) = true → p = a ∨ q = a := fun p q h => bad p q (h.cons w)
      have e : star ((w :: t).map F) = bif hits (F w) (t.map F) then (bif anyE (t.map F) then (bif hits (F w) (rmF (F w) (t.map F)) then false else
          (bif anyE (rmF (F w) (t.map F)) then false else true)) else true) else star (t.map F) := by
        change (Bool.rec (motive := fun _ => Bool) (star (t.map F)) (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF (F w) (t.map F)))) false (hits (F w) (rmF (F w) (t.map F)))) (anyE (t.map F))) (hits (F w) (t.map F)) : Bool) = _
        rw [bR, bR, bR, bR]
      rw [e]
      have edge : ∀ u : List W, u.Sublist t → a ∉ u → anyE (u.map F) = false := by
        intro u hu ha
        refine anyE_false ?_
        rw [List.pairwise_map, List.pairwise_iff_forall_sublist]
        intro p q hpq
        by_contra hc
        rw [Bool.not_eq_false] at hc
        have hm : ∀ x ∈ [p, q], x ∈ u := fun x hx => hpq.subset hx
        rcases bt p q (hpq.trans hu) hc with rfl | rfl
        · exact ha (hm p (by simp))
        · exact ha (hm q (by simp))
      cases h1 : hits (F w) (t.map F) with
      | false => rw [Bool.cond_false]; exact ih hn.2 bt
      | true =>
        rw [Bool.cond_true]
        have part : ∀ q ∈ t, hit (F w) (F q) = true → w = a ∨ q = a := fun q hq h => bad w q ((List.singleton_sublist.2 hq).cons_cons w) h
        by_cases hwa : w = a
        · subst hwa
          rw [edge t (List.Sublist.refl t) hn.1]; rfl
        · have pa : ∀ q ∈ t, hit (F w) (F q) = true → q = a := fun q hq h => (part q hq h).resolve_left hwa
          obtain ⟨x, hx, hhx⟩ := hits_true h1
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
          have hqa := pa q hq hhx
          subst hqa
          have hna : q ∉ t.eraseP (fun q => hit (F w) (F q)) := eraseP_not hn.2 hq hhx pa
          rw [rmF_eq, edge _ List.eraseP_sublist hna]
          have : hits (F w) ((t.eraseP (fun q => hit (F w) (F q))).map F) = false := by
            refine hits_false fun e he => ?_
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
            by_contra hc
            rw [Bool.not_eq_false] at hc
            have hyt : y ∈ t := List.eraseP_sublist.subset hy
            exact hna (pa y hyt hc ▸ hy)
          rw [this]
          cases anyE (t.map F) <;> rfl
  rw [key] at hst; exact Bool.noConfusion hst
lemma flk_eq (l o : ℕ) (v : List W) : ∀ k, flk l o v k = k (v.map (flag false l o)) := by
  induction v with
  | nil => intro k; rfl
  | cons w v ih =>
    intro k
    change flk l o v (fun r => k (flag false l o w :: r)) = _
    rw [ih]; rfl
def NK (R : ℕ → ℕ) (m T k' t : ℕ) (S : Finset ℕ) : Prop :=
  (∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → S1.card < S.card) ∧
  ∀ a S1 k0 t0, k' = k0 + 1 → t = t0 + 1 → Un m a S S1 → Live R m T k0 t0 S1 → S1.card ≤ S.card
lemma Rep.nodup {v : List W} {S : Finset ℕ} (h : Rep v S) : v.Nodup := List.Nodup.of_map _ h.1
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nk_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S)
    (hx : k' ≤ S.card + t) (hst : flk l (wst (pos' t) l v) v star = false) : NK R m T k' t S := by
  rw [flk_eq] at hst
  have hsz := hm.size
  have av : ∀ a : ℕ, a ∈ S → ∃ p q : ℕ, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ p ≠ a ∧ q ≠ a ∧ Ht NN m T (pos' t) S p q := by
    intro a ha
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 ha
    obtain ⟨p, q, hpq, hh, h1, h2⟩ := star_false (F := flag false l (wst (pos' t) l v)) (a := wa) hs.rep.nodup hst
    have hp : p ∈ v := hpq.subset (by simp)
    have hq : q ∈ v := hpq.subset (by simp)
    have hne : p ≠ q := by
      have := hs.rep.nodup.sublist hpq
      simpa using this
    refine ⟨p.s, q.s, hs.rep.mem.2 ⟨p, hp, rfl⟩, hs.rep.mem.2 ⟨q, hq, rfl⟩, fun e => hne (hs.rep.inj hp hq e), fun e => h1 (hs.rep.inj hp hwa e),
      fun e => h2 (hs.rep.inj hq hwa e), hit_ht X hs hp hq hh⟩
  have he : ∀ t', pos' t = true ∨ t = t' → pos' t = true ∨ t' = 0 := by
    intro t' h
    rcases h with h | h
    · exact Or.inl h
    · subst h
      rcases Nat.eq_zero_or_pos t with h | h
      · exact Or.inr h
      · exact Or.inl (by simp [pos', h])
  have kb : ∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → ∀ U, S = insert a (insert b U) → S1 = insert (op d a b) U → a ∈ U → b ∉ U → False := by
    rintro d a b S1 k0 rfl hb hl U rfl rfl ha hbU
    have hab := hb.1
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hb.fresh hl hm.2 (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := pos' t) hl (hb.min hl hm.2).2 (he t (Or.inr rfl))
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS, Finset.card_insert_of_notMem hbU] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have := ht_bi hab (Or.inr rfl) hl hp hq (fun e => absurd e hpa) (fun _ => hbU) (fun e => absurd e hqa) (fun _ => hbU) hh
    have m1 := phi_mem (g := op d a b) hp
    have m2 := phi_mem (g := op d a b) hq
    have hne : (if p = a ∨ p = b then op d a b else p) ≠ (if q = a ∨ q = b then op d a b else q) := by
      simp only [hpa, hqa, false_or]
      have h1' : p = b ∨ p ∈ U := Finset.mem_insert.1 ((Finset.mem_insert.1 hp).resolve_left hpa)
      have h2' : q = b ∨ q ∈ U := Finset.mem_insert.1 ((Finset.mem_insert.1 hq).resolve_left hqa)
      split_ifs with r s s
      · exact absurd (r.trans s.symm) hpq
      · intro e; exact hf (e ▸ h2'.resolve_left s)
      · intro e; exact hf (e ▸ h1'.resolve_left r)
      · exact hpq
    have k1 := h3 _ m1 _ m2 hne this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
  constructor
  · intro d a b S1 k0 hk' hb hl
    by_contra hc
    obtain ⟨hab, U, e1, e2, hal⟩ := id hb
    have hfS : op d a b ∉ S := fun h => hb.fresh hl (by rw [← hk']; exact hm.2) (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by rw [e1]; simp [h])
    have hs1 := (hb.min hl (by rw [← hk']; exact hm.2)).size.1
    have hcS1 : S1.card = U.card + 1 := by rw [e2, Finset.card_insert_of_notMem hf]
    by_cases ha : a ∈ U
    · by_cases hbU : b ∈ U
      · have : S = U := by rw [e1, Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem ha]
        rw [this] at hx; omega
      · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha hbU
    · by_cases hbU : b ∈ U
      · exact kb d b a S1 k0 hk' hb.symm hl U (by rw [e1, Finset.insert_comm]) (by rw [e2, op_comm]) hbU ha
      · have : S.card = U.card + 2 := by
          rw [e1, Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hbU]
        omega
  · rintro a S1 k0 t0 rfl rfl hu hl
    by_contra hc
    obtain ⟨U, rfl, rfl⟩ := id hu
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm.2 (sub_C _ _ (by simp [h]))
    have ha : a ∈ U := by
      by_contra ha
      rw [Finset.card_insert_of_notMem hf, Finset.card_insert_of_notMem ha] at hc; omega
    have eS : insert a U = U := Finset.insert_eq_of_mem ha
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := true) hl (hu.min hl hm.2).2 (Or.inl rfl)
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have hpos : pos' (t0 + 1) = true := by simp [pos']
    rw [hpos] at hh
    have := ht_un hp hq (fun e => absurd e hpa) (fun e => absurd e hqa) hh
    simp only [hpa, hqa, ite_false] at this
    have m1 : p ∈ insert (a ^^^ m) U := by rw [eS] at hp; simp [hp]
    have m2 : q ∈ insert (a ^^^ m) U := by rw [eS] at hq; simp [hq]
    have k1 := h3 _ m1 _ m2 hpq this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hsz := hm.size
  have hcard := hs.rep.card
  have e : ∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = bif Nat.beq v.length (k + 1 - t) then (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0) else
      (bif Nat.beq (v.length + 1) (k + 1 - t) then (bif bip l (wst (pos' t) l v) v [] then false else
        (bif flk l (wst (pos' t) l v) v star then F 0 else F 1)) else F 0) := by
    intro F
    change (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst (pos' t) l v) v star)) false
        (bip l (wst (pos' t) l v) v [])) (Nat.beq (v.length + 1) (k + 1 - t)))
      (Bool.rec (motive := fun _ => Bool) (F 0) false (rect (pos' t) l (wst (pos' t) l v) v [])) (Nat.beq v.length (k + 1 - t)) : Bool) = _
    rw [bR, bR, bR, bR, bR]
  cases h1 : Nat.beq v.length (k + 1 - t) with
  | true =>
    have h1' := Nat.eq_of_beq_eq_true h1
    have hr := rect_ok X hs hm hk (by omega)
    exact ⟨0, fun F => by rw [e, h1, hr]; rfl, Or.inl rfl⟩
  | false =>
    cases h2 : Nat.beq (v.length + 1) (k + 1 - t) with
    | false => exact ⟨0, fun F => by rw [e, h1, h2]; rfl, Or.inl rfl⟩
    | true =>
      have h2' := Nat.eq_of_beq_eq_true h2
      have hbip : bip l (wst (pos' t) l v) v [] = false := by
        obtain ⟨x, f, q1, q2, q3⟩ := chrom (N := NN) (e := pos' t) hm.1 hm.2 (by
          rcases Nat.eq_zero_or_pos t with h | h
          · exact Or.inr h
          · exact Or.inl (by simp [pos', h]))
        refine bip_aux (col := f) v [] [] ?_ (by simp) (by simp) ?_
        · intro w hw
          have := q2 w.s (hs.rep.mem.2 ⟨w, hw, rfl⟩); omega
        · have hnd : v.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hs.rep.1
          refine hnd.imp_of_mem fun {a b} ha hb hab hh => ?_
          exact q3 b.s (hs.rep.mem.2 ⟨b, hb, rfl⟩) a.s (hs.rep.mem.2 ⟨a, ha, rfl⟩) (Ne.symm hab) (hit_ht X hs hb ha hh)
      cases h3 : flk l (wst (pos' t) l v) v star with
      | true => exact ⟨0, fun F => by rw [e, h1, h2, hbip, h3]; rfl, Or.inl rfl⟩
      | false => exact ⟨1, fun F => by rw [e, h1, h2, hbip, h3]; rfl, Or.inr ⟨rfl, by omega, nk_ok X hs hm (by omega) h3⟩⟩
lemma cv_ok {t k k' z : ℕ} {v : List W} {S : Finset ℕ} {b : Bool} (hs : StOk P T l k z v S) (hl : Live R m T k' t S)
    (h : cv (pos' t) l v b = false) : b = false := by
  have hcov := cov_all_ok X hs hl
  simp only [cv, bR, hcov] at h
  simpa using h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma gate_sound {ud : Bool} {f : ℕ → List W → List (Nat × Nat × Nat) → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {hist : List (Nat × Nat × Nat)} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : pair (modeF n e (mid ud P f d l m g e (Nat.pred n) z v hist)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false) :
    ∃ z' r, f z' r (((opW d' a c).s, a.s, c.s) :: hist) = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
  subst hd hn
  have hmin := hb.min hl hm.2
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (opW d' a c).s := fun w hw e => hfr (by
    rw [← opW_s, ← e]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  have ho0 : (opW d' a c).s ≠ 0 := fun e => hfr (by rw [← opW_s, e]; simp [C])
  have ho1 : (opW d' a c).s ≠ m := fun e => hfr (by rw [← opW_s, e]; simp [C])
  obtain ⟨r0, hr0, hins⟩ := ins_spec (opW d' a c) v hosS
  obtain ⟨s1, s2, s3, s4⟩ := shape_all hosS hr0 hs.rep.1 ha hc hb.1
  have hp := pair_false hp d'
  generalize hoa : dfc (pos' t) d' l (wst (pos' t) l v) a c = da at hp
  generalize hoc : dfc (pos' t) d' l (wst (pos' t) l v) c a = dc at hp
  have filt : ∀ {x y : W}, (∀ i, (Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)).testBit i = true → bif d' then y.s.testBit (NN + i) = false else y.s.testBit i = true) →
      dfc (pos' t) d' l (wst (pos' t) l v) x y = 0 := by
    intro x y hu
    unfold dfc
    generalize Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v) = u at *
    cases d'
    · simp only [Bool.cond_false, nl, nx] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_xor, Nat.testBit_and]; cases h1 : u.testBit i <;> simp_all
    · simp only [Bool.cond_true, nl, nsr] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_and, Nat.testBit_shiftRight]; cases h1 : u.testBit i <;> simp_all
  have fa : a.s ∉ S' → da = 0 := fun h => by
    rw [← hoa]; exact filt fun i hi => drop_ok X hs.rep hb hl ha h hi
  have fc : c.s ∉ S' → dc = 0 := fun h => by
    rw [← hoc]; exact filt fun i hi => drop_ok X hs.rep hb.symm hl hc h hi
  have b0 : ∀ {q : ℕ}, q = 0 → Nat.beq q 0 = true := fun h => by rw [h]; rfl
  have hput : ∀ h, put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v h = h r0 := fun h => by
    rw [put_eq (by cases d' <;> rfl) (by cases d' <;> rfl) ho0 ho1, hins]
  have hv2 : 2 ≤ v.length := by
    rw [← hs.rep.card]
    have : ({a.s, c.s} : Finset ℕ) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl; exacts [hb.sub.1, hb.sub.2.1]
    have h2 := Finset.card_le_card this
    rwa [Finset.card_pair hb.1] at h2
  have hpr : Nat.pred v.length + 1 = v.length := by simp [Nat.pred_eq_sub_one]; omega
  have main : ∀ {ka kc : Bool} {r : List W}, ka = decide (a.s ∈ S') → kc = decide (c.s ∈ S') → Shape (opW d' a c) a c v ka kc r →
      r.length = S'.card ∧ StOk P T l k (z + (a.c &&& c.c) - (opW d' a c).c - dedLoop ud P (Nat.lor a.c c.c) (opW d' a c).c (opW d' a c).s v 1 - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
      (∀ w ∈ r, w = opW d' a c ∨ w ∈ v) ∧
      Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true ∧
      Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c - dedLoop ud P (Nat.lor a.c c.c) (opW d' a c).c (opW d' a c).s v 1) g) g = true := by
    intro ka kc r h1 h2 h3
    obtain ⟨hst, hg1, hg2⟩ := bi_st X hs hm hk hb hl ha hc h1 h2 h3
    exact ⟨hst.rep.card.symm, hst, (fun w hw => h3.mem hw), hg1, hg2⟩
  have fin : ∀ {z' : ℕ} {r : List W} {mk : (List W → Bool) → Bool}, (∀ h, mk h = h r) → StOk P T l k z' r S' → (∀ w ∈ r, w = opW d' a c ∨ w ∈ v) →
      childC (fun z' r' => f z' r' (((opW d' a c).s, a.s, c.s) :: hist)) (pos' t) l g mk z' = false →
      ∃ z' r, f z' r (((opW d' a c).s, a.s, c.s) :: hist) = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v :=
    fun {z' r mk} h1 h2 h3 h4 => ⟨z', r, childC_sound X h1 h2 hmin hk (Or.inr ⟨rfl, rfl⟩) h4, h2, h3⟩
  by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
  · obtain ⟨c1, c3, c4, hg1, hg2⟩ := main (by simp only [q1, decide_true]) (by simp only [q2, decide_true]) s4
    have hlen := s4.len; simp only [Bool.cond_true] at hlen
    have hmid := mid_false hg1 hg2 (modeF_false hp (fun h => by omega) (fun h => by omega))
    exact fin hput c3 c4 ((kids_false hmid).2.2.2 (by omega))
  · obtain ⟨c1, c3, c4, hg1, hg2⟩ := main (by simp only [q1, decide_true]) (by simp only [q2, decide_false]) s2
    have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false hg1 hg2 (modeF_false hp (fun h => by omega) (fun h => Or.inr (fc q2)))
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.1 (b0 (fc q2)) (by omega))
  · obtain ⟨c1, c3, c4, hg1, hg2⟩ := main (by simp only [q1, decide_false]) (by simp only [q2, decide_true]) s3
    have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false hg1 hg2 (modeF_false hp (fun h => by omega) (fun h => Or.inl (fa q1)))
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.2.1 (b0 (fa q1)) (by omega))
  · obtain ⟨c1, c3, c4, hg1, hg2⟩ := main (by simp only [q1, decide_false]) (by simp only [q2, decide_false]) s1
    have hlen := s1.len; simp only [Bool.cond_false] at hlen
    have hmid := mid_false hg1 hg2 (modeF_false hp (fun h => ⟨fa q1, fc q2⟩) (fun h => Or.inl (fa q1)))
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).1 (b0 (fa q1)) (b0 (fc q2)))
end sound
def notW (m : ℕ) (a : W) : W := ⟨a.s ^^^ m, a.b, a.a, a.c, 0⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma un_st {ud : Bool} {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {a : W} {ka : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hb : Un m a.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hka : ka = decide (a.s ∈ S'))
    (hsh : bif ka then r.Perm (notW m a :: v) else (a :: r).Perm (notW m a :: v)) :
    StOk P T l k (z - a.c - dedLoop ud P a.c 0 (a.s ^^^ m) v 1 - (bif ka then a.c else 0)) r S' ∧
    Nat.beq (Nat.land (z - a.c - dedLoop ud P a.c 0 (a.s ^^^ m) v 1) g) g = true := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hfr := hb.fresh hl hm.2
  have hfS : a.s ^^^ m ∉ S := fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha
  have haS : a.s ∈ S := hb.sub.1
  have wo : WOk P (notW m a) := by
    refine ⟨wa.pb, wa.pa, by rw [Nat.or_comm]; exact wa.ec, fun j hj h => ?_, fun j hj h => ?_⟩
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.cb j hj h]; simp
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.ca j hj h]; simp
  have hov : ((notW m a :: v).map W.s).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => hfS ?_, hs.rep.1⟩
    rw [← hs.rep.2]; simpa [notW] using hm
  have hov2 : ∀ x, x ∈ (notW m a :: v).map W.s ↔ x = a.s ^^^ m ∨ x ∈ S := fun x => by
    rw [← hs.rep.2]; simp [notW]
  have hS' : ∀ x, x ∈ S' ↔ x = a.s ^^^ m ∨ (x ∈ S ∧ (x = a.s → ka = true)) := by
    intro x
    obtain ⟨U, e1, e2⟩ := hb
    rw [e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_⟩
        rintro rfl; rw [hka, e2]; simp [h]
    · rintro (h | ⟨h, f1⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hne : a.s ≠ a.s ^^^ m := fun e => hfS (e ▸ haS)
  have hrep : Rep r S' := by
    cases hkk : ka with
    | true =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      refine ⟨hn, Finset.ext fun x => ?_⟩
      rw [List.mem_toFinset, (hsh.map W.s).mem_iff, hov2, hS']; simp
    | false =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      simp only [List.map_cons, List.nodup_cons] at hn
      refine ⟨hn.2, Finset.ext fun x => ?_⟩
      have hx := (hsh.map W.s).mem_iff (a := x)
      rw [hov2] at hx; simp only [List.map_cons, List.mem_cons] at hx
      rw [List.mem_toFinset, hS']
      constructor
      · intro h1
        rcases hx.1 (Or.inr h1) with e | e
        · exact Or.inl e
        · exact Or.inr ⟨e, fun e => absurd (e ▸ h1) hn.1⟩
      · rintro (e | ⟨e, f1⟩)
        · exact (hx.2 (Or.inl e)).resolve_left fun e' => hne (e'.symm.trans e)
        · exact (hx.2 (Or.inr e)).resolve_left fun e' => Bool.false_ne_true (f1 e')
  have hmem : ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
    intro w hw
    have : w ∈ notW m a :: v := by
      cases hkk : ka <;> rw [hkk] at hsh
      · exact List.Perm.subset hsh (by simp [hw])
      · exact List.Perm.subset hsh hw
    simpa using this
  have hcnt : ∀ j, cnt r j + (bif ka then 0 else fl a j) = fl a j + cnt v j := by
    intro j
    have ef : fl (notW m a) j = fl a j := rfl
    cases hkk : ka <;> rw [hkk] at hsh
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hmem w hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hmem w hw with rfl | h
    · have hg := hs.good a ha
      refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
      · change (a.s ^^^ m).testBit i = (a.s ^^^ m).testBit j
        rw [Nat.testBit_xor, Nat.testBit_xor, hg.1 i j h h1 h2, (X.lg i h1).1.1, (X.lg j h2).1.1]
      · change (a.s ^^^ m).testBit (NN + i) = (a.s ^^^ m).testBit (NN + j)
        rw [Nat.testBit_xor, Nat.testBit_xor, hg.2 i j h h1 h2, (X.lg i h1).1.2.1, (X.lg j h2).1.2.1]
    · exact hs.good w h
  let dj : ℕ → ℕ := fun j => bif ud then dupFlag (a.c >>> (5 * j)) ((0 : ℕ) >>> (5 * j)) (a.s ^^^ m) v (P.getD j 0) else 0
  have hdj_le : ∀ j, dj j ≤ 1 := fun j => by cases ud <;> simp [dj, dupFlag_le]
  have hdj_spec : ∀ j < P.length, dj j = 1 → fl a j = 0 ∧ (a.s ^^^ m) &&& P.getD j 0 ∈ C (P.getD j 0) (Im (P.getD j 0) S) := by
    intro j hj h1
    cases ud
    · simp [dj] at h1
    dsimp only [dj] at h1
    unfold dupFlag at h1
    rw [Nat.testBit_shiftRight, Nat.add_zero] at h1
    cases hsk : a.c.testBit (5 * j)
    · rw [hsk] at h1; simp only [Bool.false_eq_true, ite_false, Nat.zero_shiftRight, Nat.zero_testBit, Bool.false_or] at h1
      cases hd : hasDup (P.getD j 0) (a.s ^^^ m) v
      · rw [hd] at h1; simp at h1
      · obtain ⟨w, hw, he⟩ := hasDup_mem hd
        refine ⟨by simp [fl, hsk], ?_⟩
        rw [he]; exact Im_mem (hs.rep.mem.2 ⟨w, hw, rfl⟩)
    · rw [hsk] at h1; simp at h1
  let b' : ℕ → ℕ := fun j => b j - max (fl a j) (dj j)
  have hcl' : Cl P T k b' S' := by
    intro j hj q hq hsol
    have hl1 := hle j hj
    have h2 := cnt_one ha hs.rep.1 j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true
    · refine hcl j hj q ?_ (hb.kill (X.hP j hj).1 (wa.cst hj hkill) hsol)
      have : fl a j = 1 := by simp [fl, hkill]
      have := hdj_le j; omega
    · have e1a : fl a j = 0 := by simp [fl, hkill]
      by_cases hd1 : dj j = 1
      · obtain ⟨_, hmem⟩ := hdj_spec j hj hd1
        have hsol' : Sol (P.getD j 0) (T &&& P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S)) :=
          hsol.mono le_rfl (C_Im_sub hb.sub.2 hmem subset_rfl)
        refine hcl j hj q ?_ hsol'
        rw [hd1] at hq; omega
      · have hd0 : dj j = 0 := by have := hdj_le j; omega
        refine hcl j hj (q + 1) ?_ (hb.im (X.hP j hj).1 hsol)
        rw [e1a, hd0] at hq; simp only [Nat.max_self, Nat.sub_zero] at hq; omega
  have hmin := hb.min hl hm.2
  have hle' := cnt_le X hrep hwok hcl' hmin hk
  have hm00 : max 0 0 = 0 := rfl
  have hm01 : max 0 1 = 1 := rfl
  have hm10 : max 1 0 = 1 := rfl
  have hm11 : max 1 1 = 1 := rfl
  have h_bounds : ∀ j < P.length,
      16 ≤ 16 + b j - cnt v j - fl a j - dj j ∧
      16 + b j - cnt v j - fl a j < 32 ∧
      fl a j ≤ 16 + b j - cnt v j := by
    intro j hj
    have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_one ha hs.rep.1 j; have q4 := hb15 j hj
    have q5 := hcnt j; have q6 := fl_le a j; have q10 := hdj_le j
    have hd_fa : dj j = 1 → fl a j = 0 := fun h => (hdj_spec j hj h).1
    simp only [b'] at q2
    rcases Nat.eq_zero_or_pos (dj j) with hd0 | hd1
    · rw [hd0] at q2 ⊢
      generalize fl a j = fa at *
      interval_cases fa <;> cases ka <;>
        simp only [hm00, hm01, hm10, hm11, Bool.cond_true, Bool.cond_false, Nat.add_zero, Nat.sub_zero] at q2 q3 q5 ⊢ <;> omega
    · have hd_eq : dj j = 1 := by omega
      have hb_pos : 1 ≤ b j := by
        by_contra hb0
        have hbz : b j = 0 := by omega
        obtain ⟨q, hqk, hsol⟩ := hmin.const (n := P.getD j 0) (X.hP j hj).1 (X.hP j hj).2.1 (X.hP j hj).2.2
        have hmem := (hdj_spec j hj hd_eq).2
        have hsol' := hsol.mono le_rfl (C_Im_sub hb.sub.2 hmem subset_rfl)
        exact hcl j hj q (by omega) hsol'
      rw [hd_eq] at q2 ⊢
      rw [hd_fa hd_eq] at q2 q5 ⊢
      cases ka <;>
        simp only [hm00, hm01, hm10, hm11, Bool.cond_true, Bool.cond_false, Nat.add_zero, Nat.sub_zero] at q2 q5 ⊢ <;> omega
  have e1 : z - a.c = pk P.length (fun j => 16 + b j - cnt v j - fl a j) := by
    rw [hz, fl_pk wa, pk_sub]
    intro j hj; exact (h_bounds j hj).2.2
  have e2 : z - a.c - dedLoop ud P a.c 0 (a.s ^^^ m) v 1 = pk P.length (fun j => 16 + b j - cnt v j - fl a j - dj j) := by
    rw [e1, dedLoop_pk, pk_sub]
    intro j hj
    have h1 := (h_bounds j hj).1; have h2 := hdj_le j
    have : (bif ud then dupFlag (a.c >>> (5 * j)) ((0 : ℕ) >>> (5 * j)) (a.s ^^^ m) v (P.getD j 0) else 0) = dj j := rfl
    rw [this]; omega
  have hg1 : Nat.beq (Nat.land (z - a.c - dedLoop ud P a.c 0 (a.s ^^^ m) v 1) g) g = true := by
    rw [e2, nl, X.hg, pk_guard]; · simp
    intro j hj; have := (h_bounds j hj).1; have := (h_bounds j hj).2.1; omega
  refine ⟨⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩, hg1⟩
  · have := hb15 j hj; simp only [b']; omega
  · have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    rw [e2, ea, pk_sub]
    · refine pk_congr fun j hj => ?_
      have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_one ha hs.rep.1 j; have q4 := hb15 j hj
      have q5 := hcnt j; have q6 := fl_le a j; have q9 := (h_bounds j hj).1; have q10 := hdj_le j
      have : fl a j = 1 → dj j = 0 := fun h => by
        by_contra hc
        have : dj j = 1 := by omega
        have := (hdj_spec j hj this).1; omega
      simp only [b'] at q2 ⊢
      rcases Nat.eq_zero_or_pos (fl a j) with ha0 | ha1
      · rw [ha0] at q2 q5 ⊢
        rcases Nat.eq_zero_or_pos (dj j) with hd0 | hd1
        · rw [hd0] at q9 ⊢; cases ka <;>
            simp only [hm00, hm01, hm10, hm11, Bool.cond_true, Bool.cond_false, Nat.add_zero, Nat.sub_zero] at q2 q5 q9 ⊢ <;> omega
        · have hd_eq : dj j = 1 := by omega
          rw [hd_eq] at q2 q9 ⊢; cases ka <;>
            simp only [hm00, hm01, hm10, hm11, Bool.cond_true, Bool.cond_false, Nat.add_zero, Nat.sub_zero] at q2 q5 q9 ⊢ <;> omega
      · have ha_eq : fl a j = 1 := by omega
        rw [this ha_eq] at q2 q9 ⊢
        rw [ha_eq] at q2 q5 q9 ⊢
        cases ka <;>
          simp only [hm00, hm01, hm10, hm11, Bool.cond_true, Bool.cond_false, Nat.add_zero, Nat.sub_zero] at q2 q5 q9 ⊢ <;> omega
    · intro j hj; have := (h_bounds j hj).1; have := le1 j; omega
end sound
lemma nots_false {ud : Bool} {Q : List ℕ} {f : ℕ → ℕ → List W → List (Nat × Nat × Nat) → Bool} {m g e n z q : ℕ} {v r : List W} {hist : List (Nat × Nat × Nat)}
    (h : nots ud Q f m g e n z q v r hist = false) {a : W} (ha : a ∈ r) (hq : a.s + 1 ≠ q)
    (hg1 : Nat.beq (Nat.land (z - a.c - dedLoop ud Q a.c 0 (a.s ^^^ m) v 1) g) g = true) :
    ins (notW m a) v (fun v' =>
      (bif (bif Nat.ble n e then childC (fun zz rr => f (a.s ^^^ m) zz rr ((a.s ^^^ m, a.s, 0) :: hist)) false 0 g (rm a.s a.s v') (z - a.c - dedLoop ud Q a.c 0 (a.s ^^^ m) v 1) else false) then true else
      (bif Nat.ble (n + 1) e then childC (fun zz rr => f (a.s ^^^ m) zz rr ((a.s ^^^ m, a.s, 0) :: hist)) false 0 g (fun h => h v') (z - a.c - dedLoop ud Q a.c 0 (a.s ^^^ m) v 1 - a.c) else false))) = false := by
  induction r with
  | nil => simp at ha
  | cons w r ih =>
    change (Bool.rec (motive := fun _ => Bool) (nots ud Q f m g e n z q v r hist) true (Bool.rec (motive := fun _ => Bool)
      (st (Nat.xor w.s m) (fun s => st (Nat.sub (Nat.sub z w.c) (dedLoop ud Q w.c 0 s v 1)) (fun z1 =>
        Bool.rec false (ins ⟨s, w.b, w.a, w.c, 0⟩ v (fun v' =>
          Bool.rec (Bool.rec false (childC (fun zz rr => f s zz rr ((s, w.s, 0) :: hist)) false 0 g (fun h => h v') (Nat.sub z1 w.c)) (Nat.ble (Nat.succ n) e)) true
            (Bool.rec false (childC (fun zz rr => f s zz rr ((s, w.s, 0) :: hist)) false 0 g (rm w.s w.s v') z1) (Nat.ble n e))))
          (Nat.beq (Nat.land z1 g) g)))) false (Nat.beq (Nat.succ w.s) q)) : Bool) = false at h
    rw [bR, bR] at h
    simp only [st_eq, bR] at h
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [Bool.eq_false_iff.2 fun h => hq (Nat.eq_of_beq_eq_true h), Bool.cond_false] at h
      have hh1 : Nat.beq (Nat.land (Nat.sub (Nat.sub z a.c) (dedLoop ud Q a.c 0 (Nat.xor a.s m) v 1)) g) g = true := hg1
      rw [hh1, Bool.cond_true] at h
      cases hh : ins (notW m a) v (fun v' =>
        (bif (bif Nat.ble n e then childC (fun zz rr => f (a.s ^^^ m) zz rr ((a.s ^^^ m, a.s, 0) :: hist)) false 0 g (rm a.s a.s v') (z - a.c - dedLoop ud Q a.c 0 (a.s ^^^ m) v 1) else false) then true else
        (bif Nat.ble (n + 1) e then childC (fun zz rr => f (a.s ^^^ m) zz rr ((a.s ^^^ m, a.s, 0) :: hist)) false 0 g (fun h => h v') (z - a.c - dedLoop ud Q a.c 0 (a.s ^^^ m) v 1 - a.c) else false))) with
      | false => rfl
      | true =>
        have h' : (bif ins (notW m a) v (fun v' =>
          (bif (bif Nat.ble n e then childC (fun zz rr => f (a.s ^^^ m) zz rr ((a.s ^^^ m, a.s, 0) :: hist)) false 0 g (rm a.s a.s v') (z - a.c - dedLoop ud Q a.c 0 (a.s ^^^ m) v 1) else false) then true else
          (bif Nat.ble (n + 1) e then childC (fun zz rr => f (a.s ^^^ m) zz rr ((a.s ^^^ m, a.s, 0) :: hist)) false 0 g (fun h => h v') (z - a.c - dedLoop ud Q a.c 0 (a.s ^^^ m) v 1 - a.c) else false))) then true
          else nots ud Q f m g e n z q v r hist) = false := h
        rw [hh] at h'; simp at h'
    · refine ih ?_ ha
      revert h
      cases nots ud Q f m g e n z q v r hist <;> simp
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nots_sound {ud : Bool} {f : ℕ → ℕ → List W → List (Nat × Nat × Nat) → Bool} {e n z q t k k' : ℕ} {v : List W} {hist : List (Nat × Nat × Nat)} {S S' : Finset ℕ} {a : W}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Un m a.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hq : a.s + 1 ≠ q) {rr : List W} (har' : a ∈ rr)
    (hp : nots ud P f m g e n z q v rr hist = false) :
    ∃ z' r, f (a.s ^^^ m) z' r ((a.s ^^^ m, a.s, 0) :: hist) = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
  subst hn
  have hmin := hb.min hl hm.2
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (notW m a).s := fun w hw e => hfr (by
    have : w.s = a.s ^^^ m := e
    rw [← this]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  obtain ⟨r0, hr0, hins⟩ := ins_spec (notW m a) v hosS
  have hl0 : r0.length = v.length + 1 := by rw [hr0.length_eq]; simp
  have hnd : (r0.map W.s).Nodup := by
    refine (hr0.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => hosS w hw, hs.rep.1⟩
  have har : a ∈ r0 := hr0.symm.subset (by simp [ha])
  have hmem : ∀ w ∈ r0, w = notW m a ∨ w ∈ v := fun w hw => by simpa using hr0.subset hw
  by_cases q1 : a.s ∈ S'
  · obtain ⟨hst, hg1⟩ := un_st X hs hm hk hb hl ha (ka := true) (by simp [q1]) hr0
    have h := nots_false hp har' hq hg1
    rw [hins] at h
    have hc := hst.rep.card
    have hb1 : Nat.ble (v.length + 1) e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : childC (fun zz rr => f (a.s ^^^ m) zz rr ((a.s ^^^ m, a.s, 0) :: hist)) false 0 g (fun h => h r0) (z - a.c - dedLoop ud P a.c 0 (a.s ^^^ m) v 1 - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases childC (fun zz rr => f (a.s ^^^ m) zz rr ((a.s ^^^ m, a.s, 0) :: hist)) false 0 g (fun h => h r0) (z - a.c - dedLoop ud P a.c 0 (a.s ^^^ m) v 1 - a.c) <;> simp
    exact ⟨_, _, childC_sound X (fun h => rfl) hst hmin hk (Or.inl rfl) h, hst, hmem⟩
  · have hperm : (a :: r0.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))).Perm (notW m a :: v) := by
      rw [filter1]; exact (filter_perm hnd har).trans hr0
    obtain ⟨hst, hg1⟩ := un_st X hs hm hk hb hl ha (ka := false) (by simp [q1]) hperm
    have h := nots_false hp har' hq hg1
    rw [hins] at h
    simp only [Bool.cond_false, Nat.sub_zero] at hst
    have hc := hst.rep.card
    have hlen := hperm.length_eq
    simp only [List.length_cons] at hlen
    have hb1 : Nat.ble v.length e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : childC (fun zz rr => f (a.s ^^^ m) zz rr ((a.s ^^^ m, a.s, 0) :: hist)) false 0 g (rm a.s a.s r0) (z - a.c - dedLoop ud P a.c 0 (a.s ^^^ m) v 1) = false := by
      revert h; simp only [Bool.cond_true]
      cases childC (fun zz rr => f (a.s ^^^ m) zz rr ((a.s ^^^ m, a.s, 0) :: hist)) false 0 g (rm a.s a.s r0) (z - a.c - dedLoop ud P a.c 0 (a.s ^^^ m) v 1) <;> simp
    exact ⟨_, _, childC_sound X (rm_eq _ _ _) hst hmin hk (Or.inl rfl) h, hst, fun w hw => hmem w (List.mem_of_mem_filter hw)⟩
end sound
lemma scan_false {p : X → Bool} {xs : List X} (h : scan p xs = false) : ∀ c ∈ xs, p c = false := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (scan p r) true (p a) : Bool) = false at h
    rw [bR] at h
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · revert h; cases p c <;> simp
    · refine ih ?_ c hc
      revert h; cases scan p r <;> simp
lemma pairs_false {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) : xs.Pairwise (fun a c => h a c = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairs h r) true (scan (h a) r) : Bool) = false at hp
    rw [bR] at hp
    rw [List.pairwise_cons]
    constructor
    · apply scan_false; revert hp; cases scan (h a) r <;> simp
    · apply ih; revert hp; cases pairs h r <;> simp
lemma beq_f {x y : ℕ} (h : x ≠ y) : Nat.beq x y = false := Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
lemma pairsP_false {h : X → X → Bool} {xs : List X} {q : ℕ} {a c : X} (hp : pairsP q h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s ≠ q) : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [beq_f hcq, Bool.cond_false] at h2
lemma pairsQ_false {h : X → X → Bool} {xs : List X} {q q' : ℕ} {a c : X} (hp : pairsQ q q' h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s = q') : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [hcq, Nat.beq_refl, Bool.cond_true] at h2
lemma pos_eq (t : ℕ) : pos t = pos' t := by cases t <;> simp [pos, pos']
lemma fr_mem {xs : List X} {a : X} (ha : a ∈ xs) (h : a.w.r = 0) : a ∈ fr xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change a ∈ Bool.rec (motive := fun _ => List X) (fr xs) (x :: fr xs) (Nat.beq x.w.r 0)
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [h]; simp
    · cases Nat.beq x.w.r 0
      · exact ih ha
      · exact List.mem_cons_of_mem _ (ih ha)
lemma fs_mem {xs : List X} {a : X} (ha : a ∈ xs) (h : a.w.r ≠ 0) : a ∈ fs xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change a ∈ Bool.rec (motive := fun _ => List X) (x :: fs xs) (fs xs) (Nat.beq x.w.r 0)
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [beq_f h]; simp
    · cases Nat.beq x.w.r 0
      · exact List.mem_cons_of_mem _ (ih ha)
      · exact ih ha
lemma pairs_any {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c) :
    h a c = false ∨ h c a = false := by
  have hpw := pairs_false hp
  have : Std.Symm (fun a c : Core139094.X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
  exact (hpw.imp (S := fun a c => h a c = false ∨ h c a = false) fun h => Or.inl h).forall ha hc hne
lemma pairsN_false {h : X → X → Bool} {xs : List X} (hp : pairsN h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c)
    (hr : a.w.r = 0 ∨ c.w.r = 0) : h a c = false ∨ h c a = false := by
  simp only [pairsN, bR] at hp
  cases h1 : pairs h (fr xs) with
  | true => rw [h1] at hp; exact Bool.noConfusion hp
  | false =>
    rw [h1, Bool.cond_false] at hp
    by_cases hra : a.w.r = 0
    · by_cases hrc : c.w.r = 0
      · exact pairs_any h1 (fr_mem ha hra) (fr_mem hc hrc) hne
      · exact Or.inl (scan_false (scan_false hp a (fr_mem ha hra)) c (fs_mem hc hrc))
    · have hrc := hr.resolve_left hra
      exact Or.inr (scan_false (scan_false hp c (fr_mem hc hrc)) a (fs_mem ha hra))
def Cod (R : ℕ → ℕ) (v : List W) : Prop := ∀ w ∈ v, w.r = 0 ∨ w.r = R w.s
def RR (R : ℕ → ℕ) : Prop := ∀ d a b, R a ≠ 0 → R b ≠ 0 → ¬ Al R d a b
lemma opW_r (d : Bool) (a c : W) : (opW d a c).r = 0 := by cases d <;> rfl
lemma canonC_eq_zero (cut x : ℕ) : canonC cut x = 0 ↔ Cst cut x := by
  unfold canonC; rw [stA_eq]
  cases h : Nat.beq (Nat.land x cut) cut <;> dsimp only
  · rw [nl] at h; unfold Cst
    have hne : x &&& cut ≠ cut := fun e => by rw [e, Nat.beq_refl] at h; simp at h
    simp [hne]
  · have he : x &&& cut = cut := Nat.eq_of_beq_eq_true h
    simp [Cst, he]
lemma canonC_ne_cut (cut x : ℕ) (hcut : cut ≠ 0) : canonC cut x ≠ cut := by
  unfold canonC; rw [stA_eq]
  cases h : Nat.beq (Nat.land x cut) cut <;> dsimp only
  · intro e; rw [e, Nat.beq_refl] at h; simp at h
  · exact fun e => hcut e.symm
lemma canonC_mem (cut x : ℕ) : canonC cut x = 0 ∨ (canonC cut x = x &&& cut ∧ x &&& cut ≠ 0 ∧ x &&& cut ≠ cut) := by
  unfold canonC; rw [stA_eq]
  cases h : Nat.beq (Nat.land x cut) cut <;> dsimp only
  · rw [nl] at h
    have hne : x &&& cut ≠ cut := fun e => by rw [e, Nat.beq_refl] at h; simp at h
    by_cases h0 : x &&& cut = 0
    · exact Or.inl h0
    · exact Or.inr ⟨rfl, h0, hne⟩
  · exact Or.inl rfl
lemma memN_eq (x : ℕ) (l : List Nat) : memN x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [memN]
  | cons y ys ih =>
    change Bool.rec (memN x ys) true (Nat.beq x y) = true ↔ _
    rw [bR]
    cases h : Nat.beq x y
    · have hne : x ≠ y := fun e => by rw [e, Nat.beq_refl] at h; simp at h
      simp [ih, hne]
    · simp [Nat.eq_of_beq_eq_true h]
lemma availC_eq (stock : List ℕ) (x : ℕ) : availC stock x = true ↔ x = 0 ∨ x ∈ stock := by
  unfold availC; rw [bR]
  cases h : Nat.beq x 0
  · have hne : x ≠ 0 := fun e => by rw [e, Nat.beq_refl] at h; simp at h
    simp [memN_eq, hne]
  · simp [Nat.eq_of_beq_eq_true h]
lemma allW_eq {p : W → Bool} {ws : List W} : allW p ws = true ↔ ∀ w ∈ ws, p w = true := by
  induction ws with
  | nil => simp [allW]
  | cons w ws ih =>
    change Bool.rec false (allW p ws) (p w) = true ↔ _
    rw [bR]; cases hp : p w <;> simp [ih, hp]
lemma lenN_eq {α : Type} (l : List α) : lenN l = l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih => change lenN _ + 1 = _; rw [ih]; rfl
lemma forceLs_eq (l : List ℕ) (k : List ℕ → Bool) : forceLs l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => change st x (fun v => forceLs l (fun r => k (v :: r))) = _; rw [st_eq, ih]
lemma flatCount_le {cut : ℕ} {v : List W} {S : Finset ℕ} (hr : Rep v S) :
    flatCount cut v ≤ (S.filter (Cst cut)).card := by
  have ef : flatCount cut v = (v.filter (fun w => Nat.beq (canonC cut w.s) 0)).length := by
    clear hr
    induction v with
    | nil => rfl
    | cons w v ih =>
      change Bool.rec (motive := fun _ => Nat) (flatCount cut v) (flatCount cut v + 1) (Nat.beq (canonC cut w.s) 0) = _
      rw [List.filter_cons, ih]
      cases Nat.beq (canonC cut w.s) 0 <;> simp
  rw [ef, ← List.length_map W.s, ← List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))]
  apply Finset.card_le_card
  intro x hx
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hx
  obtain ⟨w, ⟨h1, h2⟩, rfl⟩ := hx
  rw [Finset.mem_filter]
  exact ⟨hr.mem.2 ⟨w, h1, rfl⟩, (canonC_eq_zero cut w.s).1 (Nat.eq_of_beq_eq_true h2)⟩
def GateStep (cut : ℕ) (bank : List ℕ) (v : ℕ) : Prop :=
  (∃ a ∈ bank, v = a ^^^ cut) ∨ (∃ d : Bool, ∃ a ∈ bank, ∃ b ∈ bank, v = op d a b)
def Builds (cut : ℕ) : List ℕ → List ℕ → Prop
  | _, [] => True
  | bank, v :: vs => GateStep cut bank v ∧ Builds cut (v :: bank) vs
lemma recipeGateC_sound {cut : ℕ} {bank : List ℕ} {vc a b : ℕ}
    (hv0 : availC bank vc = false) (hvc : vc ≠ cut) (h : recipeGateC cut bank vc a b = true) :
    GateStep cut bank vc := by
  have hv_ne0 : vc ≠ 0 := fun e => by rw [e] at hv0; simp [availC] at hv0
  have hv_nb : vc ∉ bank := fun hm => by
    have : availC bank vc = true := (availC_eq bank vc).2 (Or.inr hm)
    rw [this] at hv0; exact Bool.noConfusion hv0
  unfold recipeGateC at h
  rw [stA_eq, bR] at h
  cases ha : availC bank (canonC cut a) with
  | false => rw [ha] at h; exact Bool.noConfusion h
  | true =>
    rw [ha, Bool.cond_true, bR] at h
    have ha' := (availC_eq bank _).1 ha
    cases hb0 : Nat.beq b 0 with
    | true =>
      rw [hb0, Bool.cond_true] at h
      have he : vc = canonC cut a ^^^ cut := Nat.eq_of_beq_eq_true h
      rcases ha' with ha0 | ham
      · rw [ha0] at he; simp at he; exact absurd he hvc
      · exact Or.inl ⟨canonC cut a, ham, he⟩
    | false =>
      rw [hb0, Bool.cond_false, stA_eq, bR] at h
      cases hbc : availC bank (canonC cut b) with
      | false => rw [hbc] at h; exact Bool.noConfusion h
      | true =>
        rw [hbc, Bool.cond_true, bR] at h
        have hbc' := (availC_eq bank _).1 hbc
        cases hand : Nat.beq vc (Nat.land (canonC cut a) (canonC cut b)) with
        | true =>
          have he : vc = canonC cut a &&& canonC cut b := Nat.eq_of_beq_eq_true hand
          rcases ha' with ha0 | ham
          · rw [ha0] at he; simp at he; exact absurd he hv_ne0
          · rcases hbc' with hbz | hbm
            · rw [hbz] at he; simp at he; exact absurd he hv_ne0
            · exact Or.inr ⟨false, canonC cut a, ham, canonC cut b, hbm, he⟩
        | false =>
          rw [hand, Bool.cond_false] at h
          have he : vc = canonC cut a ||| canonC cut b := Nat.eq_of_beq_eq_true h
          rcases ha' with ha0 | ham
          · rw [ha0] at he; simp only [Nat.zero_or] at he
            rcases hbc' with hbz | hbm
            · rw [hbz] at he; exact absurd he hv_ne0
            · rw [he] at hv_nb; exact absurd hbm hv_nb
          · rcases hbc' with hbz | hbm
            · rw [hbz] at he; simp only [Nat.or_zero] at he
              rw [he] at hv_nb; exact absurd ham hv_nb
            · exact Or.inr ⟨true, canonC cut a, ham, canonC cut b, hbm, he⟩
lemma replayRecC_builds (cut : ℕ) (hcut : cut ≠ 0) (needed : List ℕ) (hist : List (ℕ × Nat × Nat)) :
    ∀ bank, Builds cut bank (replayRecC cut needed hist bank) := by
  induction hist with
  | nil => intro bank; trivial
  | cons rec hist ih =>
    intro bank
    change Builds cut bank (stA (canonC cut rec.1) fun v =>
      Bool.rec (motive := fun _ => List ℕ) (replayRecC cut needed hist bank)
        (Bool.rec (motive := fun _ => List ℕ)
          (Bool.rec (motive := fun _ => List ℕ) (replayRecC cut needed hist bank) (v :: replayRecC cut needed hist (v :: bank))
            (recipeGateC cut bank v rec.2.1 rec.2.2)) (replayRecC cut needed hist bank) (availC bank v))
        (memN v needed))
    rw [stA_eq]
    cases hm : memN (canonC cut rec.1) needed <;> dsimp only
    · exact ih bank
    · cases hav : availC bank (canonC cut rec.1) <;> dsimp only
      · cases hg : recipeGateC cut bank (canonC cut rec.1) rec.2.1 rec.2.2 <;> dsimp only
        · exact ih bank
        · exact ⟨recipeGateC_sound hav (canonC_ne_cut cut rec.1 hcut) hg, ih _⟩
      · exact ih bank
lemma Builds_sol {cut goal : ℕ} : ∀ {bank vs : List ℕ} {q : ℕ},
    Builds cut bank vs → Sol cut goal q (C cut ((vs ++ bank).toFinset)) →
    Sol cut goal (vs.length + q) (C cut (bank.toFinset)) := by
  intro bank vs
  induction vs generalizing bank with
  | nil => intro q _ h; simpa using h
  | cons v vs ih =>
    intro q ⟨hg, hb⟩ h
    have h1 := ih hb (by
      refine h.mono le_rfl ?_
      intro x hx
      rcases hx with hx | hx
      · refine Or.inl ?_
        simp only [List.mem_toFinset, Finset.mem_coe, List.cons_append, List.mem_cons, List.mem_append] at hx ⊢
        tauto
      · exact Or.inr hx)
    have hsub : ∀ {u : ℕ}, u ∈ bank → u ∈ C cut (bank.toFinset) := fun hu =>
      sub_C _ _ (Finset.mem_coe.2 (List.mem_toFinset.2 hu))
    have hins : C cut ((v :: bank).toFinset) ⊆ insert v (C cut (bank.toFinset)) := by
      intro x hx
      rcases hx with hx | hx
      · simp only [List.toFinset_cons, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, List.mem_toFinset] at hx
        rcases hx with rfl | hx
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (sub_C _ _ (Finset.mem_coe.2 (List.mem_toFinset.2 hx)))
      · exact Set.mem_insert_of_mem _ (Or.inr hx)
    have hsol' : Sol cut goal (vs.length + q + 1) (C cut (bank.toFinset)) := by
      rcases hg with ⟨a, ha, rfl⟩ | ⟨d, a, ha, b, hb', rfl⟩
      · exact .un (hsub ha) (h1.mono le_rfl hins)
      · exact .bi (hsub ha) (hsub hb') (h1.mono le_rfl hins)
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 q] using hsol'
def BcOk (m T : ℕ) (b : ℕ × ℕ × List ℕ) : Prop :=
  b.1 &&& m = b.1 ∧ (T &&& b.1) ≠ 0 ∧ (T &&& b.1) ≠ b.1 ∧
    ∀ q < b.2.1, ¬ Sol b.1 (T &&& b.1) q (C b.1 (b.2.2.toFinset : Set ℕ))
lemma boundClosesC_sound {R' : ℕ → ℕ} {m T k k' t : ℕ} {v : List W} {hist : List (Nat × Nat × Nat)} {S : Finset ℕ}
    {b : ℕ × ℕ × List ℕ} (hb : BcOk m T b) (hr : Rep v S) (hm : Min R' m T k' t S) (hk : k' ≤ k) :
    boundClosesC k v hist b = false := by
  obtain ⟨hsub, hT0, hT1, hImp⟩ := hb
  obtain ⟨cut, lower, stock⟩ := b
  dsimp only at hsub hT0 hT1 hImp
  apply Bool.eq_false_iff.2
  intro hc
  unfold boundClosesC at hc
  have na : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  have ns : ∀ a b : ℕ, Nat.sub a b = a - b := fun _ _ => rfl
  simp only [na, ns, bR, st_eq, forceLs_eq, lenN_eq, allW_eq] at hc
  cases hklt : Nat.blt k (lower + v.length) with
  | false => rw [hklt, Bool.cond_false] at hc; exact Bool.noConfusion hc
  | true =>
    rw [hklt, Bool.cond_true] at hc
    cases hrem : Nat.blt (k - flatCount cut v) lower with
    | false => rw [hrem, Bool.cond_false] at hc; exact Bool.noConfusion hc
    | true =>
      rw [hrem, Bool.cond_true] at hc
      cases hs1 : Nat.blt ((recipeStartC cut stock v).length + (k - flatCount cut v)) lower with
      | false => rw [hs1, Bool.cond_false] at hc; exact Bool.noConfusion hc
      | true =>
        rw [hs1, Bool.cond_true] at hc
        cases hs2 : Nat.blt ((recipeCloseC cut stock hist (recipeStartC cut stock v)).length + (k - flatCount cut v)) lower with
        | false => rw [hs2, Bool.cond_false] at hc; exact Bool.noConfusion hc
        | true =>
          rw [hs2, Bool.cond_true] at hc
          set replay := replayRecC cut (recipeCloseC cut stock hist (recipeStartC cut stock v)) (revHist hist []) stock
          cases hs3 : Nat.blt (replay.length + (k - flatCount cut v)) lower with
          | false => rw [hs3, Bool.cond_false] at hc; exact Bool.noConfusion hc
          | true =>
            rw [hs3, Bool.cond_true] at hc
            have hlt : replay.length + (k - flatCount cut v) < lower := by simpa [Nat.blt_eq] using hs3
            have hAll : ∀ w ∈ v, availC (app replay stock) (canonC cut w.s) = true := allW_eq.1 hc
            obtain ⟨q, hq, hsol⟩ := hm.const (n := cut) hsub hT0 hT1
            have hfc := flatCount_le (cut := cut) hr
            have hqle : q ≤ k - flatCount cut v := by omega
            have hApp : app replay stock = replay ++ stock := by
              clear hAll hc hs3 hlt; induction replay with | nil => rfl | cons x xs ih => change x :: app xs stock = _; rw [ih]; rfl
            have him : C cut (Im cut S) ⊆ C cut ((replay ++ stock).toFinset) := by
              rintro x (⟨y, hy, rfl⟩ | hx)
              · dsimp only
                obtain ⟨w, hw, rfl⟩ := hr.mem.1 (by simpa using hy)
                have haw := (availC_eq _ _).1 (hAll w hw)
                rw [hApp] at haw
                rcases canonC_mem cut w.s with h0 | ⟨heq, _, _⟩
                · rcases (canonC_eq_zero cut w.s).1 h0 with hc0 | hcm
                  · rw [hc0]; exact Or.inr (Set.mem_insert _ _)
                  · rw [hcm]; exact Or.inr (Or.inr rfl)
                · rcases haw with h0 | hm'
                  · rw [h0] at heq; rw [← heq]; exact Or.inr (Set.mem_insert _ _)
                  · rw [← heq]; exact sub_C _ _ (Finset.mem_coe.2 (List.mem_toFinset.2 hm'))
              · exact Or.inr hx
            have hsol1 : Sol cut (T &&& cut) q (C cut ((replay ++ stock).toFinset)) := hsol.mono le_rfl him
            have hcut0 : cut ≠ 0 := fun e => by rw [e, Nat.and_zero] at hT0; exact hT0 rfl
            have hsol2 := Builds_sol (replayRecC_builds cut hcut0 _ (revHist hist []) stock) hsol1
            exact hImp (replay.length + q) (by omega) hsol2
lemma knownClosesLoop_sound {R' : ℕ → ℕ} {m T k k' t : ℕ} {v : List W} {hist : List (Nat × Nat × Nat)} {S : Finset ℕ}
    {bc : List (ℕ × ℕ × List ℕ)} (hbc : ∀ b ∈ bc, BcOk m T b) (hr : Rep v S) (hm : Min R' m T k' t S) (hk : k' ≤ k) :
    knownClosesLoop bc k v hist = false := by
  induction bc with
  | nil => rfl
  | cons b bc ih =>
    change Bool.rec (knownClosesLoop bc k v hist) true (boundClosesC k v hist b) = false
    rw [bR, boundClosesC_sound (hbc b (by simp)) hr hm hk, Bool.cond_false]
    exact ih (fun x hx => hbc x (by simp [hx]))
lemma knownClosesC_sound {R' : ℕ → ℕ} {m T k k' t : ℕ} {v : List W} {hist : List (Nat × Nat × Nat)} {S : Finset ℕ}
    {bc : List (ℕ × ℕ × List ℕ)} (hbc : ∀ b ∈ bc, BcOk m T b) (hr : Rep v S) (hm : Min R' m T k' t S) (hk : k' ≤ k) :
    knownClosesC bc k v hist = false := by
  change (Bool.rec (motive := fun _ => Bool) false (knownClosesLoop bc k v hist) (Nat.ble k 8) : Bool) = false
  rw [bR, knownClosesLoop_sound hbc hr hm hk]; cases Nat.ble k 8 <;> rfl
lemma mv_false (ud : Bool) (bc : List (ℕ × ℕ × List ℕ)) (Q : List ℕ) (F : ℕ → ℕ → ℕ → List W → List (Nat × Nat × Nat) → Bool) (l m g k t z : ℕ) (v : List W) (hist : List (Nat × Nat × Nat)) (y : ℕ)
    (h : mv ud bc Q F l m g k t z v hist y = false) :
    node ud Q (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v hist pairsN = false ∧
    ∀ s, t = s + 1 → nots ud Q (fun q z v hist1 =>
      bif knownClosesC bc (k - 1) v hist1 then false
      else cv (pos' s) l v (tst (pos' s) l (k - s) v (fun y =>
        bif node ud Q (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v hist1 (pairsP q) then true
        else prd s (fun s => nots ud Q (fun q' z v hist2 =>
          bif knownClosesC bc (k - 2) v hist2 then false
          else cv (pos' s) l v (tst (pos' s) l (k - 1 - s) v (fun y =>
            node ud Q (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v hist2 (pairsQ q q'))))
          m g (k - 1 - s - y) v.length z (q + 1) v v hist1))))
      m g (k - s - y) v.length z 0 v v hist = false := by
  change (Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots ud Q (fun q z v hist1 =>
      Bool.rec (motive := fun _ => Bool) (cv (pos s) l v (tst (pos s) l (k - s) v (fun y =>
        (Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots ud Q (fun q' z v hist2 =>
          Bool.rec (motive := fun _ => Bool) (cv (pos s) l v (tst (pos s) l (k - 1 - s) v (fun y =>
            node ud Q (F (k - 3) s) (pos s) l m g (k - 2 - s - y) v.length z v hist2 (pairsQ q q'))))
            false (knownClosesC bc (k - 2) v hist2))
          m g (k - 1 - s - y) v.length z (q + 1) v v hist1)) true
          (node ud Q (F (k - 2) s) (pos s) l m g (k - 1 - s - y) v.length z v hist1 (pairsP q)) : Bool))))
        false (knownClosesC bc (k - 1) v hist1))
      m g (k - s - y) v.length z 0 v v hist)) true
      (node ud Q (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v hist pairsN) : Bool) = false at h
  simp only [bR, pos_eq] at h
  cases h1 : node ud Q (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v hist pairsN with
  | true => rw [h1] at h; exact Bool.noConfusion h
  | false =>
    rw [h1, Bool.cond_false] at h
    refine ⟨rfl, ?_⟩
    rintro s rfl
    exact h
lemma NK.sizeB {m T k k' t : ℕ} {S S1 : Finset ℕ} {d : Bool} {a b n y : ℕ} (hn : S.card = n) (hm : Min R m T (k' + 1) t S) (hk : k' + 1 ≤ k)
    (hb : Bi R d a b S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + t = k ∧ NK R m T (k' + 1) t S)) : S1.card ≤ k - t - y := by
  have hs := (hb.min hl hm.2).size.1
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2.1 d a b S1 k' rfl hb hl; omega
lemma NK.sizeU {m T k k' t : ℕ} {S S1 : Finset ℕ} {a n y : ℕ} (hn : S.card = n) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' + 1 ≤ k)
    (hb : Un m a S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + (t + 1) = k ∧ NK R m T (k' + 1) (t + 1) S)) : S1.card ≤ k - t - y := by
  have hs := (hb.min hl hm.2).size.1
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2.2 a S1 k' t rfl rfl hb hl; omega
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma node_bi {ud : Bool} {f : ℕ → List W → List (Nat × Nat × Nat) → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {hist : List (Nat × Nat × Nat)} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (Core139094.X → Core139094.X → Bool) → List Core139094.X → Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : node ud P f d l m g e n z v hist go = false) :
    ∃ z' r nh, f z' r nh = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [node_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb hl ha hc h
    exact ⟨z', r, _, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb.symm hl hc ha h
    exact ⟨z', r, _, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma mv_sound (hR : RR R) {ud : Bool} {bc : List (ℕ × ℕ × List ℕ)} (hbc : ∀ b ∈ bc, BcOk m T b) {F : ℕ → ℕ → ℕ → List W → List (Nat × Nat × Nat) → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (hist : List (Nat × Nat × Nat)) (S : Finset ℕ), F k t z v hist = false → StOk P T l k z v S → Cod R v → ∀ k' ≤ k, ¬ Min R m T k' t S)
    {k t z y : ℕ} {v : List W} {hist : List (Nat × Nat × Nat)} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : Cod R v) (hlen : 2 ≤ v.length)
    (h : mv ud bc P F l m g k t z v hist y = false) : ∀ k' ≤ k, Min R m T k' t S → (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) → False := by
  intro k' hk hm hy
  obtain ⟨hA, hN⟩ := mv_false ud bc P F l m g k t z v hist y h
  have hcard := hs.rep.card
  have codB : ∀ {v r : List W} {o : ℕ}, Cod R v → (∀ w ∈ r, (w.s = o ∧ w.r = 0) ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with ⟨_, h⟩ | h
    · exact Or.inl h
    · exact hv w h
  have codU : ∀ {v r : List W} {a : W}, Cod R v → (∀ w ∈ r, w = notW m a ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with h | h
    · exact Or.inl (by rw [h]; rfl)
    · exact hv w h
  rcases first_move k' t S hm (by omega) with
    ⟨k0, d, a, b, S1, rfl, hb, hl⟩ | ⟨k0, t0, a, d, c, S1, S2, rfl, rfl, hu, hb, hl⟩ |
    ⟨k0, t0, a, a', d, S1, S2, S3, rfl, rfl, hu, hne, hu', hb, hl⟩
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨z', r, nh, hf, hst, hmem⟩ := node_bi X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      refine pairsN_false hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_
      · intro e
        have : a.s = c.s := congrArg Core139094.X.s e
        exact hb.1 (by rw [← hax, ← hcy, this])
      · by_contra hc'
        push Not at hc'
        obtain ⟨_, U, _, _, hal⟩ := hb
        have h1 : a.r = R a.s := (hcod a ha).resolve_left hc'.1
        have h2 : c.r = R c.s := (hcod c hc).resolve_left hc'.2
        have g1 : a.r ≠ 0 := hc'.1
        have g2 : c.r ≠ 0 := hc'.2
        rw [← hax, ← hcy] at hal
        exact hR _ _ _ (by rw [← h1]; exact g1) (by rw [← h2]; exact g2) hal) hA
    exact hF _ _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) (hb.min hl hm.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hl1 := hb.live hl
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN t0 rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 1) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) hwa h2
    have hm1 := hu.min hl1 hm.2
    rw [knownClosesC_sound hbc hst1.rep hm1 (by omega), Bool.cond_false] at hf1
    have hf1 := cv_ok X hst1 hl1 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    rw [Bool.not_eq_true] at hf2
    obtain ⟨z', r, nh, hf, hst, hmem⟩ := node_bi X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb hl hy1) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsP_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e => hb.1 (by rw [← hcy, ← e]; rfl)))) hf2
    exact hF _ _ _ _ _ _ hf hst (codB (codU hcod hmem1) hmem) k0 (by simpa using hk) (hb.min hl hm1.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have hl1 := hb.live hl
    have hl2 := hu'.live hl1
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN (t0 + 1) rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 2) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) hwa h2
    have hm1 := hu.min hl2 hm.2
    rw [knownClosesC_sound hbc hst1.rep hm1 (by omega), Bool.cond_false] at hf1
    have hf1 := cv_ok X hst1 hl2 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    dsimp only [prd] at hf1
    obtain ⟨wa', hwa', rfl⟩ := hst1.rep.mem.1 hu'.sub.1
    obtain ⟨z2, r2, hf3, hst2, hmem2⟩ := nots_sound X (k := k + 1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' hl1 hy1) hu' hl1 hwa' (by omega) hwa' hf1
    have hm2 := hu'.min hl1 hm1.2
    rw [knownClosesC_sound hbc hst2.rep hm2 (by omega), Bool.cond_false] at hf3
    have hf3 := cv_ok X hst2 hl1 hf3
    obtain ⟨y2, hF3, hy2⟩ := tst_sound X hst2 hm2 (by omega)
    have hf3 := (hF3 _).symm.trans hf3
    beta_reduce at hf3
    obtain ⟨z', r, nh, hf, hst, hmem⟩ := node_bi X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb hl hy2) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsQ_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
    exact hF _ _ _ _ _ _ hf hst (codB (codU (codU hcod hmem1) hmem2) hmem) k0 (by simpa using hk) (hb.min hl hm2.2)
theorem look_sound (hR : RR R) {ud : Bool} {bc : List (ℕ × ℕ × List ℕ)} (hbc : ∀ b ∈ bc, BcOk m T b) :
    ∀ (fuel k t z : ℕ) (v : List W) (hist : List (Nat × Nat × Nat)) (S : Finset ℕ),
      look ud bc P l m g fuel k t z v hist = false → StOk P T l k z v S → Cod R v → ∀ k' ≤ k, ¬ Min R m T k' t S := by
  intro fuel
  induction fuel with
  | zero => intro k t z v hist S h; simp [look] at h
  | succ fuel ih =>
    intro k t z v hist S h hs hcod k' hk hm
    change (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => mv ud bc P (look ud bc P l m g fuel) l m g k t z v hist y))
        false (knownClosesC bc k v hist)) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; exact Bool.noConfusion h
    | false =>
      rw [h0, Bool.cond_false, knownClosesC_sound hbc hs.rep hm hk, Bool.cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; exact Bool.noConfusion h0
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hm hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      exact mv_sound X hR hbc ih hs hcod hlen hy k' hk hm hyk
end sound
lemma Live.W {m T k t : ℕ} {S : Finset ℕ} {Q : Set ℕ} (hl : Live R m T k t S) (hQ : (S : Set ℕ) ⊆ Q) : Sol m T k Q := hl.sol.mono le_rfl hQ
lemma front {m T : ℕ} (hR : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {k t : ℕ} {S : Finset ℕ} (hl : Live Z0 m T k t S)
    (hm : ∀ q < k, ¬ Sol m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) :
    Live R m T k t S ∨ ∃ k0 d a b S1, k = k0 + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ Bi Z0 d a b S S1 ∧ Live Z0 m T k0 t S1 := by
  induction hl with
  | stop => exact Or.inl .stop
  | @un k t a U hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hfr : a ^^^ m ∉ C m (Q ∪ ((insert a U : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.sol.mono le_rfl fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : a ^^^ m ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (a ^^^ m) = 0 := by
      by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol m T q (C m (Q ∪ ((insert (a ^^^ m) U : Finset ℕ) : Set ℕ))) := by
      intro q hq hs
      refine hm (q + 1) (by omega) (.un (a := a) (Or.inl (Or.inr (by simp))) (hs.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, ⟨hxy, V, e1, rfl, hal⟩, hl1⟩
    · exact Or.inl (.un h)
    · have nx : x ≠ a ^^^ m := fun e => hx (e ▸ hfR)
      have ny : y ≠ a ^^^ m := fun e => hy (e ▸ hfR)
      have hmV : a ^^^ m ∈ V := by
        have : a ^^^ m ∈ insert x (insert y V) := by rw [← e1]; exact Finset.mem_insert_self _ _
        simp only [Finset.mem_insert] at this
        rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase (a ^^^ m))) := by
        ext z
        by_cases hz : z = a ^^^ m
        · subst hz
          simp [hfU, Ne.symm nx, Ne.symm ny]
        · have : z ∈ insert (a ^^^ m) U ↔ z ∈ insert x (insert y V) := by rw [e1]
          simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
          exact this
      refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert (op d x y) (V.erase (a ^^^ m))), rfl, hx, hy,
        ⟨hxy, insert a (V.erase (a ^^^ m)), ?_, ?_, hal⟩, ?_⟩
      · rw [eU]; ext z; simp only [Finset.mem_insert]
        exact ⟨by rintro (rfl | rfl | rfl | h); exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inr h)),
               by rintro (rfl | rfl | rfl | h); exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inl rfl; exact Or.inr (Or.inr (Or.inr h))⟩
      · rw [Finset.insert_comm]
      · refine .un ?_
        have : insert (a ^^^ m) (insert (op d x y) (V.erase (a ^^^ m))) = insert (op d x y) V := by
          rw [Finset.insert_comm, Finset.insert_erase hmV]
        rw [this]; exact hl1
  | @bi k t d0 a b U hab hal0 hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hb0 : Bi Z0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U) := ⟨hab, U, rfl, rfl, hal0⟩
    by_cases hW : R a ≠ 0 ∧ R b ≠ 0
    · exact Or.inr ⟨k, d0, a, b, _, rfl, hW.1, hW.2, hb0, hl⟩
    have hal : Al R d0 a b := hR _ _ _ (by
      by_contra hc; push Not at hc; exact hW hc)
    have hfr : op d0 a b ∉ C m (Q ∪ ((insert a (insert b U) : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.sol.mono le_rfl fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : op d0 a b ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfa : op d0 a b ≠ a := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfb : op d0 a b ≠ b := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (op d0 a b) = 0 := by
      by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol m T q (C m (Q ∪ ((insert (op d0 a b) U : Finset ℕ) : Set ℕ))) := by
      intro q hq hs
      refine hm (q + 1) (by omega) (.bi (d := d0) (a := a) (b := b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (hs.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, ⟨hxy, V, e1, rfl, hal'⟩, hl1⟩
    · exact Or.inl (.bi hab hal h)
    · set o := op d0 a b with ho
      have nx : x ≠ o := fun e => hx (e ▸ hfR)
      have ny : y ≠ o := fun e => hy (e ▸ hfR)
      have hmV : o ∈ V := by
        have : o ∈ insert x (insert y V) := by rw [← e1]; exact Finset.mem_insert_self _ _
        simp only [Finset.mem_insert] at this
        rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase o)) := by
        ext z
        by_cases hz : z = o
        · subst hz
          simp [hfU, Ne.symm nx, Ne.symm ny]
        · have : z ∈ insert o U ↔ z ∈ insert x (insert y V) := by rw [e1]
          simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
          exact this
      refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert b (insert (op d x y) (V.erase o))), rfl, hx, hy,
        ⟨hxy, insert a (insert b (V.erase o)), ?_, ?_, hal'⟩, ?_⟩
      · rw [eU]; ext z; simp only [Finset.mem_insert]
        constructor <;> (rintro (h | h | h | h | h) <;> simp only [h, true_or, or_true])
      · ext z; simp only [Finset.mem_insert]
        constructor <;> (rintro (h | h | h | h) <;> simp only [h, true_or, or_true])
      · refine .bi hab hal0 ?_
        have : insert (op d0 a b) (insert (op d x y) (V.erase o)) = insert (op d x y) V := by
          rw [Finset.insert_comm, ← ho, Finset.insert_erase hmV]
        rw [this]; exact hl1
lemma Min.Z {m T k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) : Min Z0 m T k t S := ⟨h.1.rel fun d a b _ => al0 d a b, h.2⟩
lemma NK.toR {m T k t : ℕ} {S : Finset ℕ} (h : NK Z0 m T k t S) : NK R m T k t S :=
  ⟨fun d a b S1 k0 e hb hl => h.1 d a b S1 k0 e (hb.rel fun d a b _ => al0 d a b) (hl.rel fun d a b _ => al0 d a b),
    fun a S1 k0 t0 e e' hu hl => h.2 a S1 k0 t0 e e' hu (hl.rel fun d a b _ => al0 d a b)⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma one_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {ud : Bool} {bc : List (ℕ × ℕ × List ℕ)} (hbc : ∀ b ∈ bc, BcOk m T b) {K : ℕ} {f : ℕ → ℕ → ℕ → List W → List (Nat × Nat × Nat) → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (hist : List (Nat × Nat × Nat)) (S : Finset ℕ), f k t z v hist = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False)
    {k t z y : ℕ} {v : List W} {hist : List (Nat × Nat × Nat)} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv ud bc P (look ud bc P l m g K) l m g k t z v hist y = false)
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (Core139094.X → Core139094.X → Bool) → List Core139094.X → Bool,
      node ud P (fun z' r' nh => f (k - 1) t z' r' nh) (pos' t) l m g (k - t - y) v.length z v hist go = false ∧
      ∀ h, go h (v.map (mkx (pos' t) l (wst (pos' t) l v))) = false →
        h (mkx (pos' t) l (wst (pos' t) l v) a) (mkx (pos' t) l (wst (pos' t) l v) c) = false ∨
        h (mkx (pos' t) l (wst (pos' t) l v) c) (mkx (pos' t) l (wst (pos' t) l v) a) = false) : False := by
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  have hcard := hs.rep.card
  rcases front hR2 hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hb, hl1⟩
  · exact mv_sound X hR hbc (look_sound X hR hbc K) hs (fun w hw => Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR, hmin.2⟩ (hy.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hb.sub.1
    obtain ⟨wb, hwb, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
    obtain ⟨go, hg1, hg2⟩ := h1 wa hwa wb hwb hb.1 (by rw [hcod wa hwa]; exact ha) (by rw [hcod wb hwb]; exact hb')
    obtain ⟨z', r, nh, hf, hst, hmem⟩ := node_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1 hy) hb hl1 (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      rw [hs.rep.inj ha hwa hax, hs.rep.inj hc hwb hcy]
      exact hg2 h hp) hg1
    have hfr : R (op d wa.s wb.s) = 0 := by
      by_contra hne
      refine hmW k0 (by omega) (hl1.sol.mono le_rfl fun x hx => ?_)
      have hx' := hb.sub.2.2 hx
      simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact Or.inl (Or.inl hne)
      · exact Or.inl (Or.inr hx')
    refine hF _ _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) hl1 ?_
    · intro w hw
      rcases hmem w hw with ⟨e1, e2⟩ | h
      · rw [e1, e2, hfr]
      · exact hcod w h
    · intro q hq hs'
      refine hmW (q + 1) (by omega) (.bi (d := d) (a := wa.s) (b := wb.s) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (hs'.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · have hx' := hb.sub.2.2 hx
        simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr hx'))
      · exact Or.inr (Or.inr hx)
omit X in
lemma or_false' {a b : Bool} (h : (Bool.rec (motive := fun _ => Bool) b true a : Bool) = false) : a = false ∧ b = false := by
  cases a <;> simp_all
theorem look1_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {ud : Bool} {bc : List (ℕ × ℕ × List ℕ)} (hbc : ∀ b ∈ bc, BcOk m T b) {K : ℕ} :
    ∀ (fuel k t z : ℕ) (v : List W) (hist : List (Nat × Nat × Nat)) (S : Finset ℕ),
      look1 ud bc P l m g K fuel k t z v hist = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro fuel
  induction fuel with
  | zero => intro k t z v hist S h; simp [look1] at h
  | succ fuel ih =>
    intro k t z v hist S h hs hcod k' hk hl hmW
    change (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv ud bc P (look ud bc P l m g K) l m g k t z v hist y) true
          (node ud P (fun z' r' h' => look1 ud bc P l m g K fuel (k - 1) t z' r' h') (pos t) l m g (k - t - y) v.length z v hist pairsS)))
        false (knownClosesC bc k v hist))
      true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, bR, pos_eq] at h
    have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; exact Bool.noConfusion h
    | false =>
      rw [h0, Bool.cond_false, knownClosesC_sound hbc hs.rep hmin hk, Bool.cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; exact Bool.noConfusion h0
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_false' hy
      refine one_sound X hR hR2 hbc ih hs hcod hlen hk hl hmW hyk hy2 fun a ha c hc hne har hcr => ⟨pairsS, hy1, fun h hp => ?_⟩
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg Core139094.X.s e))
end sound
def rawP : List ℕ := [bigNat_3, bigNat_4, bigNat_5, bigNat_6, bigNat_7]

def FPM : ℕ := 2 ^ 32 - 1
def FULL : ℕ := 2 ^ NN - 1
def TG : ℕ := bigNat_8
def kz (Z : ℕ) := Z
def lz (Z : ℕ) : ℕ := Nat.land AA (Nat.xor (kz Z) FULL)
def fz (Z : ℕ) : ℕ := Nat.land FPM (Nat.xor (kz Z) FULL)
def mz (Z : ℕ) : ℕ := Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
def tz (Z : ℕ) : ℕ := Nat.land TG (mz Z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_TG : AA &&& TG = AA := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma TG_lt : TG < 2 ^ NN := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_lt : AA < 2 ^ NN := by decide +kernel
lemma lz_lg (Z i : ℕ) (h : (lz Z).testBit i = true) : Lg NN (mz Z) (tz Z) i ∧ AA.testBit i = true := by
  have hA : AA.testBit i = true := by
    simp only [lz, nl, Nat.testBit_and, Bool.and_eq_true] at h; exact h.1
  have hT : TG.testBit i = true := by
    have := congrArg (fun x => x.testBit i) AA_TG
    simp [hA] at this; exact this
  have m1 : (mz Z).testBit i = true := by simp [mz, h]
  have m2 : (mz Z).testBit (NN + i) = true := by
    simp only [mz, no, Nat.testBit_or, Bool.or_eq_true]
    right
    change (lz Z <<< NN).testBit (NN + i) = true
    rw [Nat.testBit_shiftLeft]; simp [h]
  refine ⟨⟨m1, m2, ?_, ?_⟩, hA⟩
  · simp only [tz, nl, Nat.testBit_and, hT, m1]; rfl
  · simp only [tz, nl, Nat.testBit_and]
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le TG_lt (Nat.pow_le_pow_right (by omega) (by omega)))]; rfl
def segGood (w o : ℕ) (s : ℕ × ℕ) : Bool :=
  Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) 0 || Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) (2 ^ (s.2 - s.1 - 1) - 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma raw_good : rawP.all (fun w => segsX.all (segGood w 0) && segsY.all (segGood w NN)) = true := by decide +kernel
lemma segGood_eq {w o : ℕ} {s : ℕ × ℕ} (h : segGood w o s = true) {i j : ℕ} (h1 : s.1 < i) (h2 : i < s.2) (h3 : s.1 < j) (h4 : j < s.2) :
    w.testBit (o + i) = w.testBit (o + j) := by
  have key : ∀ i, s.1 < i → i < s.2 → w.testBit (o + i) = ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)).testBit (i - s.1 - 1) := by
    intro i h1 h2
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, show o + s.1 + 1 + (i - s.1 - 1) = o + i by omega]
    simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega]
  rw [key i h1 h2, key j h3 h4]
  simp only [segGood, Bool.or_eq_true, Nat.beq_eq] at h
  rcases h with h | h <;> rw [h]
  · simp
  · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
    simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega, show j - s.1 - 1 < s.2 - s.1 - 1 by omega]
lemma wire_good {w : ℕ} (hw : w ∈ rawP) (Z : ℕ) : Good (lz Z) (w &&& mz Z) := by
  have h := List.all_eq_true.1 raw_good w hw
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun i j hij h1 h2 => ?_, fun i j hij h1 h2 => ?_⟩ <;> obtain ⟨s, hs, a1, a2, a3, a4⟩ := hij
  · have := segGood_eq (h.1 s hs) a1 a2 a3 a4
    simp only [Nat.zero_add] at this
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.1, (lz_lg Z j h2).1.1]
  · have := segGood_eq (h.2 s hs) a1 a2 a3 a4
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.2.1, (lz_lg Z j h2).1.2.1]
noncomputable section
def pL (L : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => Nat.add (Nat.shiftLeft ih 5) d) L
end
lemma pL_cons (d : ℕ) (L : List ℕ) : pL (d :: L) = 2 ^ 5 * pL L + d := by
  change (pL L <<< 5) + d = _; rw [Nat.shiftLeft_eq]; ring
lemma pL_pk (L : List ℕ) : pL L = pk L.length (fun j => L.getD j 0) := by
  induction L with
  | nil => simp [pL, pk]
  | cons d L ih =>
    rw [pL_cons, ih, pk, pk, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.mul_zero, pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 5 * (j + 1) = 5 * j + 5 by ring, pow_add]; ring
lemma pL_bit {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : ∀ i, (pL L).testBit i = true ↔ (i % 5 = 0 ∧ i / 5 < L.length ∧ L.getD (i / 5) 0 = 1) := by
  induction L with
  | nil => intro i; simp [pL]
  | cons d L ih =>
    intro i
    have hd := h d (by simp)
    have ih := ih fun x hx => h x (by simp [hx])
    rw [pL_cons, Nat.testBit_two_pow_mul_add _ (by omega)]
    split_ifs with hi
    · have : i / 5 = 0 := by omega
      rw [this]
      rcases Nat.eq_zero_or_pos i with rfl | hp
      · interval_cases d <;> simp
      · constructor
        · intro hb
          have : d.testBit i = false := Nat.testBit_lt_two_pow (lt_of_le_of_lt hd (Nat.one_lt_two_pow (by omega)))
          rw [this] at hb; simp at hb
        · intro hb; omega
    · rw [ih, show i / 5 = (i - 5) / 5 + 1 by omega]
      simp only [List.length_cons, List.getD_cons_succ]
      constructor
      · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
      · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
lemma pL_isPk {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : isPk L.length (pL L) := fun i hi => by
  have := (pL_bit h i).1 hi; exact ⟨this.1, this.2.1⟩
def bit01 (b : Bool) : ℕ := bif b then 1 else 0
def mkW (P : List ℕ) (s : ℕ) : W := ⟨s, pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0)), pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n)),
  Nat.lor (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0))) (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n))), 3⟩
lemma mkW_ok (P : List ℕ) (s : ℕ) : WOk P (mkW P s) := by
  have h01 : ∀ f : ℕ → Bool, ∀ d ∈ P.map (fun n => bit01 (f n)), d ≤ 1 := by
    intro f d hd; simp only [List.mem_map] at hd
    obtain ⟨n, _, rfl⟩ := hd; cases f n <;> simp [bit01]
  have bt : ∀ f : ℕ → Bool, ∀ j < P.length, (pL (P.map fun n => bit01 (f n))).testBit (5 * j) = true → f (P.getD j 0) = true := by
    intro f j hj h
    have h := ((pL_bit (h01 f) _).1 h).2.2
    rw [show 5 * j / 5 = j by omega, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj] at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    simp at h ⊢
    cases hf : f P[j] <;> simp [bit01, hf] at h ⊢
  refine ⟨?_, ?_, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) 0); rwa [List.length_map] at this
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) n); rwa [List.length_map] at this
  · exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) 0) j hj h)
  · exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) n) j hj h)
noncomputable section
def addS (o : W) (v : List W) : List W := List.rec (motive := fun _ => List W) [o]
  (fun w t ih => Bool.rec (motive := fun _ => List W) (w :: ih) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def avl (P : List ℕ) (m : ℕ) (L : List ℕ) : List W := List.rec (motive := fun _ => List W) []
  (fun w _ ih => Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P (Nat.land w m)) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
def frc (v : List W) : (List W → Bool) → Bool := List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [])
  (fun w _ ih h => st w.s fun s => st w.a fun a => st w.b fun b => st w.c fun c => ih fun r => h (⟨s, a, b, c, w.r⟩ :: r)) v
def anySub (d : Bool) (l : ℕ) (v : List W) : ℕ → (List W → Bool) → Bool := List.rec (motive := fun _ => ℕ → (List W → Bool) → Bool) (fun _ h => h [])
  (fun w t ih c h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true
    (st (Nat.lor c (sp d l w.s)) fun c => ih c fun r => h (w :: r))) v
def sumc (v : List W) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.add w.c ih) v
def MM : ℕ := 53
def hb (H x : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def pairsC (H : ℕ) (h : X → X → Bool) (xs : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a r ih => Bool.rec (motive := fun _ => Bool) ih true
    (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def topC (ud : Bool) (bc : List (Nat × Nat × List Nat)) (P : List Nat) (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv ud bc P (look ud bc P l m g K) l m g k t z v [] y) (Nat.beq ph 1)) true
      (node ud P (fun z' r' h' => look1 ud bc P l m g K K (Nat.sub k 1) t z' r' h') (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v [] (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def startv (ud : Bool) (bc : List (Nat × Nat × List Nat)) (P : List Nat) (l m g B K t H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (childC (fun z r => topC ud bc P l m g K H ph K t z r) (pos t) l g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))
end
lemma frc_eq (v : List W) : ∀ h, frc v h = h v := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change st w.s (fun s => st w.a fun a => st w.b fun b => st w.c fun c => frc v fun r => h (⟨s, a, b, c, w.r⟩ :: r)) = _
    simp only [st_eq]; rw [ih]
lemma anySub_false {d : Bool} {l : ℕ} {v : List W} : ∀ {c : ℕ} {h : List W → Bool}, (∀ i, c.testBit i = true → l.testBit i = true) → anySub d l v c h = false →
    ∀ r, r.Sublist v → (∀ i, l.testBit i = true → c.testBit i = true ∨ (cov d l r).testBit i = true) → h r = false := by
  induction v with
  | nil => intro c h _ hh r hr _; rw [List.sublist_nil.1 hr]; exact hh
  | cons w v ih =>
    intro c h hcl hh r hr hcov
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (anySub d l v c h) (Nat.beq (Nat.lor c (cov d l v)) l)) true
      (st (Nat.lor c (sp d l w.s)) fun c => anySub d l v c fun r => h (w :: r)) : Bool) = false at hh
    rw [bR, bR, st_eq] at hh
    cases h1 : anySub d l v (Nat.lor c (sp d l w.s)) (fun r => h (w :: r)) with
    | true => rw [h1] at hh; simp at hh
    | false =>
      rw [h1, Bool.cond_false] at hh
      have hc2 : ∀ i, (cov d l v).testBit i = true → l.testBit i = true := by
        intro i hi
        obtain ⟨w', _, hw'⟩ := (cov_bit _ _ _ _).1 hi
        rw [sp_bit, Bool.and_eq_true] at hw'; exact hw'.1
      cases hr with
      | cons _ hr =>
        have : Nat.beq (Nat.lor c (cov d l v)) l = true := by
          rw [Nat.beq_eq]
          apply Nat.eq_of_testBit_eq; intro i
          rw [no, Nat.testBit_or]
          cases hli : l.testBit i with
          | false =>
            by_contra hc
            rw [Bool.not_eq_false, Bool.or_eq_true] at hc
            rcases hc with h | h
            · rw [hcl i h] at hli; simp at hli
            · rw [hc2 i h] at hli; simp at hli
          | true =>
            rcases hcov i hli with h | h
            · rw [h]; rfl
            · obtain ⟨w', hw', h2⟩ := (cov_bit _ _ _ _).1 h
              rw [(cov_bit d l i v).2 ⟨w', hr.subset hw', h2⟩]; simp
        rw [this, Bool.cond_true] at hh
        exact ih hcl hh r hr hcov
      | cons_cons _ hr =>
        rename_i r'
        refine ih (c := Nat.lor c (sp d l w.s)) ?_ h1 r' hr ?_
        · intro i hi
          rw [no, Nat.testBit_or, Bool.or_eq_true] at hi
          rcases hi with h | h
          · exact hcl i h
          · rw [sp_bit, Bool.and_eq_true] at h; exact h.1
        · intro i hi
          rw [no, Nat.testBit_or, Bool.or_eq_true]
          rcases hcov i hi with h | h
          · exact Or.inl (Or.inl h)
          · change (Nat.lor (sp d l w.s) (cov d l r')).testBit i = true at h
            rw [no, Nat.testBit_or, Bool.or_eq_true] at h
            rcases h with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
lemma addS_cons (o w : W) (t : List W) : addS o (w :: t) = bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then w :: t else o :: w :: t) else w :: addS o t := by
  change Bool.rec (motive := fun _ => List W) (w :: addS o t) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s) = _
  cases Nat.ble w.s o.s <;> cases Nat.beq o.s w.s <;> rfl
def Srt (v : List W) : Prop := v.Pairwise (fun a b => b.s < a.s)
lemma addS_spec {o : W} {v : List W} (hv : Srt v) : Srt (addS o v) ∧ (∀ w ∈ addS o v, w = o ∨ w ∈ v) ∧
    (∃ w ∈ addS o v, w.s = o.s) ∧ ∀ w ∈ v, w ∈ addS o v := by
  induction v with
  | nil => exact ⟨List.pairwise_singleton _ _, by simp [addS], ⟨o, by simp [addS], rfl⟩, by simp⟩
  | cons x t ih =>
    have hp := List.pairwise_cons.1 hv
    obtain ⟨i1, i2, i3, i4⟩ := ih hp.2
    rw [addS_cons]
    cases h1 : Nat.ble x.s o.s with
    | true =>
      have hle := Nat.le_of_ble_eq_true h1
      cases h2 : Nat.beq o.s x.s with
      | true => exact ⟨hv, fun w hw => Or.inr hw, ⟨x, by simp, (Nat.eq_of_beq_eq_true h2).symm⟩, fun w hw => hw⟩
      | false =>
        have hne : o.s ≠ x.s := fun e => by rw [e, Nat.beq_refl] at h2; simp at h2
        refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, hv⟩, fun w hw => List.mem_cons.1 hw, ⟨o, List.mem_cons_self, rfl⟩, fun w hw => List.mem_cons_of_mem o hw⟩
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · omega
        · have := hp.1 w hw; omega
    | false =>
      have hlt : o.s < x.s := by
        by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
      refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, i1⟩, fun w hw => ?_, ?_, fun w hw => ?_⟩
      · rcases i2 w hw with rfl | h
        · exact hlt
        · exact hp.1 w h
      · simp only [Bool.cond_false, List.mem_cons] at hw ⊢
        rcases hw with rfl | hw
        · simp
        · rcases i2 w hw with h | h <;> simp [h]
      · obtain ⟨w, hw, e⟩ := i3; exact ⟨w, by simp [hw], e⟩
      · simp only [Bool.cond_false, List.mem_cons] at hw ⊢
        rcases hw with rfl | hw
        · simp
        · exact Or.inr (i4 w hw)
lemma avl_spec (P : List ℕ) (m : ℕ) (L : List ℕ) : Srt (avl P m L) ∧ (∀ w ∈ avl P m L, ∃ x ∈ L, w = mkW P (x &&& m)) ∧
    ∀ x ∈ L, x &&& m ≠ 0 → x &&& m ≠ m → ∃ w ∈ avl P m L, w.s = x &&& m := by
  induction L with
  | nil => exact ⟨List.Pairwise.nil, by simp [avl], by simp⟩
  | cons y L ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have e : avl P m (y :: L) = bif Nat.beq (Nat.land y m) 0 then avl P m L else bif Nat.beq (Nat.land y m) m then avl P m L else addS (mkW P (Nat.land y m)) (avl P m L) := by
      change Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P (Nat.land y m)) (avl P m L)) (avl P m L) (Nat.beq (Nat.land y m) m)) (avl P m L) (Nat.beq (Nat.land y m) 0) = _
      cases Nat.beq (Nat.land y m) 0 <;> cases Nat.beq (Nat.land y m) m <;> rfl
    have old : ∀ w ∈ avl P m L, ∃ x ∈ y :: L, w = mkW P (x &&& m) := fun w hw => by
      obtain ⟨x, hx, e⟩ := i2 w hw; exact ⟨x, by simp [hx], e⟩
    rw [e]
    cases h1 : Nat.beq (Nat.land y m) 0 with
    | true =>
      refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact absurd (Nat.eq_of_beq_eq_true h1) h2
      · exact i3 x hx h2 h3
    | false =>
      cases h1' : Nat.beq (Nat.land y m) m with
      | true =>
        refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact absurd (Nat.eq_of_beq_eq_true h1') h3
        · exact i3 x hx h2 h3
      | false =>
        obtain ⟨j1, j2, j3, j4⟩ := addS_spec (o := mkW P (Nat.land y m)) i1
        refine ⟨j1, fun w hw => ?_, fun x hx h2 h3 => ?_⟩
        · rcases j2 w hw with rfl | h
          · exact ⟨y, by simp, rfl⟩
          · exact old w h
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact j3
          · obtain ⟨w, hw, e⟩ := i3 x hx h2 h3; exact ⟨w, j4 w hw, e⟩
lemma pairsC_false {H : ℕ} {h : X → X → Bool} {xs : List X} (hp : pairsC H h xs = false) :
    xs.Pairwise (fun a b => hb H (a.s + b.s) = true → h a b = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairsC H h r) true
      (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r) : Bool) = false at hp
    rw [bR] at hp
    rw [List.pairwise_cons]
    constructor
    · intro b hbm hi
      have h1 : scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r = false := by
        revert hp
        cases scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r <;> simp
      have h2 := scan_false h1 b hbm
      beta_reduce at h2
      rw [bR] at h2
      have h3 : hb H (Nat.add a.s b.s) = true := hi
      rwa [h3, Bool.cond_true] at h2
    · apply ih; revert hp; cases pairsC H h r <;> simp
def mFull (M : List (ℕ × ℕ)) : Bool := (List.range MM).all (fun r => M.any (fun p => hb p.1 r)) && M.any (fun p => Nat.beq p.2 1)
lemma hb_mod (H x : ℕ) : hb H x = hb H (x % MM) := by
  unfold hb
  change Nat.beq ((H >>> (x % MM)) &&& 1) 1 = Nat.beq ((H >>> (x % MM % MM)) &&& 1) 1
  rw [Nat.mod_mod]
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma topC_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {ud : Bool} {bc : List (ℕ × ℕ × List ℕ)} (hbc : ∀ b ∈ bc, BcOk m T b)
    {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topC ud bc P l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  simp only [mFull, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  obtain ⟨hM1, p0, hp0, hp1⟩ := hM
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv ud bc P (look ud bc P l m g K) l m g k t z v [] y) (Nat.beq p.2 1)) true
      (node ud P (fun z' r' h' => look1 ud bc P l m g K K (k - 1) t z' r' h') (pos' t) l m g (k - t - y) v.length z v [] (fun h xs => pairsC p.1 h (fs xs)))) = false := by
    intro p hp
    have h := h p hp
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv ud bc P (look ud bc P l m g K) l m g k t z v [] y) (Nat.beq p.2 1)) true
      (node ud P (fun z' r' h' => look1 ud bc P l m g K K (k - 1) t z' r' h') (pos t) l m g (k - t - y) v.length z v [] (fun h xs => pairsC p.1 h (fs xs))))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; exact Bool.noConfusion h
    | false =>
      rw [h0, Bool.cond_false] at h
      refine ⟨?_, h⟩
      by_contra hc
      rw [Nat.ble_eq_true_of_le (by omega)] at h0; exact Bool.noConfusion h0
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
  have un2 := fun p hp => (hFy _).symm.trans (un p hp).2
  refine one_sound X hR hR2 (ud := ud) hbc (K := K) (f := look1 ud bc P l m g K K) (look1_sound X hR hR2 hbc (K := K) K) hs hcod (un p0 hp0).1 hk hl hmW hyk (hist := []) ?_ ?_
  · have := (or_false' (un2 p0 hp0)).2
    rw [bR, hp1, Bool.cond_true] at this; exact this
  · intro a ha c hc hne har hcr
    obtain ⟨p, hpM, hpb⟩ := hM1 ((a.s + c.s) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hpb
    refine ⟨_, (or_false' (un2 p hpM)).1, fun h hp => ?_⟩
    have hpw := pairsC_false hp
    have : Std.Symm (fun a b : Core139094.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg Core139094.X.s e)) hpb
end sound
def WZ (Z : ℕ) : Set ℕ := {x | ∃ w ∈ rawP, x = w &&& mz Z}
def Imp (Z L : ℕ) : Prop := ∀ q < L, ¬ Sol (mz Z) (tz Z) q (C (mz Z) (WZ Z))
def PZ (Q : List (ℕ × ℕ)) : List ℕ := Q.map (fun e => mz e.1)
def pOk (Z : ℕ) (Q : List (ℕ × ℕ)) : Bool := !Nat.beq (tz Z) 0 && !Nat.beq (tz Z) (mz Z) && Q.all (fun e => Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) &&
  !Nat.beq (tz e.1) 0 && !Nat.beq (tz e.1) (mz e.1))
def forceBcs (bcs : List (ℕ × ℕ × List ℕ)) (k : List (ℕ × ℕ × List ℕ) → Bool) : Bool :=
  List.rec (motive := fun _ => (List (ℕ × ℕ × List ℕ) → Bool) → Bool) (fun k => k [])
    (fun b _ ih k => st b.1 fun c => forceLs b.2.2 fun s => ih fun r => k ((c, b.2.1, s) :: r)) bcs k
lemma forceBcs_eq (bcs : List (ℕ × ℕ × List ℕ)) (k : List (ℕ × ℕ × List ℕ) → Bool) : forceBcs bcs k = k bcs := by
  induction bcs generalizing k with
  | nil => rfl
  | cons b bcs ih =>
    change st b.1 (fun c => forceLs b.2.2 (fun s => forceBcs bcs (fun r => k ((c, b.2.1, s) :: r)))) = _
    rw [st_eq, forceLs_eq, ih]
def mkBcs (bc : List (ℕ × ℕ)) : List (ℕ × ℕ × List ℕ) :=
  bc.map (fun e => (mz e.1, e.2, rawP.map (fun w => canonC (mz e.1) w)))
noncomputable def chkD (ud : Bool) (bc Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B =>
    frc (avl P m rawP) (fun v => st l fun l => st m fun m => st g fun g => st B fun B =>
      forceLs P fun P => forceBcs (mkBcs bc) fun bcs =>
        anySub (pos t) l v 0 (fun r => startv ud bcs P l m g B K t H ph r)))
    (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
noncomputable def chk (bc Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool := chkD false bc Q Z K t H ph
noncomputable def chk2 (bc Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool := chkD true bc Q Z K t H ph
lemma tz_sub {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') : tz Z &&& mz Z' = tz Z' := by
  simp only [tz, nl, Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]
lemma Im_WZ {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') {S : Finset ℕ} (hS : (S : Set ℕ) ⊆ WZ Z) : Im (mz Z') S ⊆ WZ Z' := by
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hS hy
  exact ⟨w, hw, by simp only [Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]⟩
lemma sumc_eq {P : List ℕ} {v : List W} (hw : ∀ w ∈ v, WOk P w) : sumc v = pk P.length (cnt v) := by
  induction v with
  | nil => simp [sumc, pk, cnt]
  | cons w v ih =>
    change w.c + sumc v = _
    rw [ih fun x hx => hw x (List.mem_cons_of_mem w hx), fl_pk (hw w List.mem_cons_self), pk_add]
    exact pk_congr fun j _ => by rw [cnt_cons]
lemma pk16 (Q : List (ℕ × ℕ)) (K : ℕ) : pL (Q.map fun e => 16 + (K - e.2)) = pk (PZ Q).length (fun j => 16 + (K - (Q.getD j (0, K)).2)) := by
  rw [pL_pk, PZ, List.length_map, List.length_map]
  refine pk_congr fun j hj => ?_
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
open Classical in
noncomputable def RZ (Z : ℕ) : ℕ → ℕ := fun s => if s ∈ WZ Z then 3 else 0
lemma RZ_set (Z : ℕ) : {x | RZ Z x ≠ 0} = WZ Z := by
  ext x; simp only [RZ, Set.mem_ofPred_eq]; split_ifs with h <;> simp [h]
lemma RZ_R (Z : ℕ) : RR (RZ Z) := by
  intro d a b ha hb h
  have h3 : ∀ x, RZ Z x ≠ 0 → RZ Z x = 3 := by
    intro x hx; unfold RZ at hx ⊢; split_ifs at hx ⊢ with h
    · rfl
    · simp at hx
  unfold Al at h
  rw [h3 a ha, h3 b hb] at h
  cases d <;> simp at h
lemma RZ_R2 (Z : ℕ) : ∀ d a b, (RZ Z a = 0 ∨ RZ Z b = 0) → Al (RZ Z) d a b := by
  intro d a b h
  unfold Al
  rcases h with h | h <;> rw [h] <;> simp
theorem imp_of_live {ud : Bool} {bc Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
    (hbcOk : pOk Z bc = true) (hbcI : ∀ b ∈ bc, Imp b.1 b.2)
    (hp : pOk Z Q = true) (hL : L ≤ 15) (hI : ∀ e ∈ Q, Imp e.1 e.2)
    (hk : k < L) (hS : (S : Set ℕ) ⊆ C (mz Z) (WZ Z)) (hl : Live Z0 (mz Z) (tz Z) k t S)
    (hmin : ∀ q < k, ¬ Sol (mz Z) (tz Z) q (C (mz Z) (WZ Z)))
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chkD ud bc Q Z (L - 1) t p.1 p.2 = false) : False := by
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  classical
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, fun q' hq' hs => hmin q' hq' (hs.mono le_rfl hCS)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    rcases hS hx with ⟨w, _, rfl⟩ | h
    · rw [Nat.and_assoc, Nat.and_self]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with rfl | rfl <;> simp
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hSW : (S : Set ℕ) ⊆ WZ Z := by
    intro x hx
    rcases hS hx with h | h
    · exact h
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q < e.2, ¬ Sol (mz e.1) (tz Z &&& mz e.1) q (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q hq (hs.mono le_rfl (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  rcases hb with ⟨e, he, hle⟩ | hb
  · have h3 := hproj e he
    obtain ⟨q', hq', hs'⟩ := hm.const h3.1 (by rw [tz_sub h3.1]; exact h3.2.1) (by rw [tz_sub h3.1]; exact h3.2.2)
    exact hno e he q' (by omega) hs'
  obtain ⟨M, hMf, hchk⟩ := hb
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) rawP
  set v := (avl (PZ Q) (mz Z) rawP).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) rawP) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hv, List.mem_filter] at hw; simpa only [decide_eq_true_eq] using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa only [e, decide_eq_true_eq] using hx⟩, e⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _
  have hcod : ∀ w ∈ v, w.r = RZ Z w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw)
    have : x &&& mz Z ∈ WZ Z := ⟨x, hx, rfl⟩
    change 3 = RZ Z (x &&& mz Z)
    rw [RZ, ite_eq_left this]
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good hx Z
  have hPlen : (PZ Q).length = Q.length := by simp only [PZ, List.length_map]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp only [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
      Option.map_some, Option.getD_some, List.getElem_mem, and_self]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj
      have h3 := hproj _ e2
      rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) (fun j => L - 1 - (Q.getD j (0, L - 1)).2) S := by
    intro j hj q hq
    obtain ⟨e1, e2⟩ := hPget j hj
    have hq' : q + (L - 1 - (Q.getD j (0, L - 1)).2) < L - 1 := hq
    rw [e1]; exact hno _ e2 q (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v S := by
    refine ⟨hrep, hwok, hgood, _, fun j _ => by omega, hcl, ?_⟩
    rw [sumc_eq hwok, pk16, pk_sub]
    intro j hj; have := hle j hj; omega
  have hcov : ∀ i, (lz Z).testBit i = true → (0 : ℕ).testBit i = true ∨ (cov (pos t) (lz Z) v).testBit i = true := by
    intro i hli
    right
    rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z i hli
    obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, pos_eq, hs]; rfl⟩
  have hsz := hm.size.1
  have hcard := hrep.card
  have hble : Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t) = true := Nat.ble_eq_true_of_le (by
    change v.length ≤ L - 1 + 1 - t; omega)
  have hbcValid : ∀ b ∈ mkBcs bc, BcOk (mz Z) (tz Z) b := by
    intro b hb'
    simp only [mkBcs, List.mem_map] at hb'
    obtain ⟨e, he, rfl⟩ := hb'
    simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hbcOk
    obtain ⟨⟨_, _⟩, hbcP⟩ := hbcOk
    obtain ⟨⟨ba, bb⟩, bcc⟩ := hbcP e he
    have he1 := Nat.eq_of_beq_eq_true ba
    refine ⟨he1, by rw [tz_sub he1]; exact nb bb, by rw [tz_sub he1]; exact nb bcc, fun q hq hs => ?_⟩
    rw [tz_sub he1] at hs
    refine hbcI e he q hq (hs.mono le_rfl ?_)
    intro x hx
    rcases hx with hx | hx
    · simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hx
      obtain ⟨w, hw, rfl⟩ := hx
      rcases canonC_mem (mz e.1) w with h0 | ⟨heq, _, _⟩
      · rcases (canonC_eq_zero (mz e.1) w).1 h0 with hc0 | hcm
        · rw [h0]; exact Or.inr (Set.mem_insert _ _)
        · rw [h0]; exact Or.inr (Set.mem_insert _ _)
      · rw [heq]; exact Or.inl ⟨w, hw, rfl⟩
    · exact Or.inr hx
  have all : ∀ p ∈ M, topC ud (mkBcs bc) (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chkD, frc_eq, st_eq, forceLs_eq, forceBcs_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startv, hble] at h3
    exact childC_sound X (f := fun z r => topC ud (mkBcs bc) (PZ Q) (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) (Or.inr ⟨pos_eq t, rfl⟩) h3
  refine topC_sound X (RZ_R Z) (RZ_R2 Z) hbcValid hMf all hst hcod (by omega) hl ?_
  intro q hq hs
  rw [RZ_set] at hs
  refine hmin q hq (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx
theorem imp_of {ud : Bool} {bc Q : List (ℕ × ℕ)} {Z L : ℕ}
    (hbcOk : pOk Z bc = true) (hbcI : ∀ b ∈ bc, Imp b.1 b.2)
    (hp : pOk Z Q = true) (hL : L ≤ 15) (hI : ∀ e ∈ Q, Imp e.1 e.2)
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∀ t < L, ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chkD ud bc Q Z (L - 1) t p.1 p.2 = false) : Imp Z L := by
  intro q hq hsol
  classical
  have hex : ∃ q, Sol (mz Z) (tz Z) q (C (mz Z) (WZ Z)) := ⟨q, hsol⟩
  have hqL : Nat.find hex < L := lt_of_le_of_lt (Nat.find_min' hex hsol) hq
  obtain ⟨k, hk, t, S, hS, hl⟩ := (Nat.find_spec hex).live
  have hm : ∀ q' < k, ¬ Sol (mz Z) (tz Z) q' (C (mz Z) (WZ Z)) := fun q' hq' hs => Nat.find_min hex (by omega) hs
  have htk : t < L := by
    have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ Z) := by
      rintro x (hx | hx); exact hS hx; exact Or.inr hx
    have hmin : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, fun q' hq' hs => hm q' hq' (hs.mono le_rfl hCS)⟩
    have := hmin.size.2; omega
  exact imp_of_live hbcOk hbcI hp hL hI (lt_of_le_of_lt hk hqL) hS hl hm (hb.imp id (fun h => h t htk))
def FF : ℕ := 2 ^ MM - 1
lemma ffull : mFull [(FF, 1)] = true := by decide +kernel
noncomputable def okT (Q : List (ℕ × ℕ)) (Z L : ℕ) (ts : List ℕ) : Bool := ts.all (fun t => !chk2 Q Q Z (L - 1) t FF 1)
noncomputable def okE (Q : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool := pOk e.1 Q && Nat.ble e.2 15 && (Q.any (fun x => Nat.ble e.2 x.2) || okT Q e.1 e.2 (List.range e.2))
lemma imp_okE {Q : List (ℕ × ℕ)} {e : ℕ × ℕ} (h : okE Q e = true) (hI : ∀ e' ∈ Q, Imp e'.1 e'.2) : Imp e.1 e.2 := by
  simp only [okE, okT, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  refine imp_of (ud := true) h.1.1 hI h.1.1 (Nat.le_of_ble_eq_true h.1.2) hI
    (h.2.imp (fun ⟨x, hx, hx2⟩ => ⟨x, hx, Nat.le_of_ble_eq_true hx2⟩) fun h t ht =>
      ⟨[(FF, 1)], ffull, fun p hp => ?_⟩)
  simp only [List.mem_singleton] at hp; subst hp; exact h t ht
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section circuit
variable (m : ℕ)
def gv (w : List ℕ) (g : Gate) : ℕ := match g.op, g.inputs with
  | .and, [] => m
  | .and, [i] => w.getD i 0
  | .and, i :: j :: _ => w.getD i 0 &&& w.getD j 0
  | .or, [] => 0
  | .or, [i] => w.getD i 0
  | .or, i :: j :: _ => w.getD i 0 ||| w.getD j 0
  | .not, [] => m
  | .not, i :: _ => w.getD i 0 ^^^ m
  | _, _ => 0
def ex (gs : List Gate) (w : List ℕ) : List ℕ := gs.foldl (fun w g => w ++ [gv m w g]) w
lemma getD_mem {S : Set ℕ} {w : List ℕ} (hw : ∀ x ∈ w, x ∈ S) (h0 : 0 ∈ S) (i : ℕ) : w.getD i 0 ∈ S := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < w.length
  · rw [List.getElem?_eq_getElem h]; exact hw _ (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega)]; exact h0
lemma ex_sol {T : ℕ} (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ), (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ i, (ex m gs w).getD i 0 = T) → Sol m T gs.length S := by
  induction gs with
  | nil =>
    rintro w S hw h0 _ _ ⟨i, rfl⟩
    exact .done (getD_mem hw h0 i)
  | cons g gs ih =>
    intro w S hw h0 hm hg hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    have stay : gv m w g ∈ S → Sol m T (g :: gs).length S := fun h =>
      (ih (w ++ [gv m w g]) S (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hw x hx
        · exact h) h0 hm hgs hT).mono (Nat.le_succ _) subset_rfl
    have go : Sol m T gs.length (insert (gv m w g) S) := ih (w ++ [gv m w g]) _ (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inr (hw x hx)
        · exact Or.inl rfl) (Or.inr h0) (Or.inr hm) hgs hT
    obtain ⟨hop, hlen⟩ := hg g List.mem_cons_self
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · match l with
      | [] => exact stay hm
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := false) (rd i) (rd j) go
    · match l with
      | [] => exact stay h0
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := true) (rd i) (rd j) go
    · match l with
      | [] => exact stay hm
      | i :: _ => exact .un (rd i) go
lemma gv_sub {w : List ℕ} (hw : ∀ x ∈ w, x &&& m = x) (g : Gate) : gv m w g &&& m = gv m w g := by
  have rd : ∀ i, w.getD i 0 &&& m = w.getD i 0 := fun i => getD_mem (S := {x | x &&& m = x}) hw (by simp) i
  unfold gv
  split
  · simp
  · exact rd _
  · rw [Nat.and_assoc, rd]
  · simp
  · exact rd _
  · rw [Nat.and_or_distrib_right, rd, rd]
  · simp
  · rw [and_neg (Nat.and_self m), rd]
  · simp
lemma ex_sub {gs : List Gate} : ∀ {w : List ℕ}, (∀ x ∈ w, x &&& m = x) → ∀ x ∈ ex m gs w, x &&& m = x := by
  induction gs with
  | nil => intro w hw; exact hw
  | cons g gs ih =>
    intro w hw
    refine ih (w := w ++ [gv m w g]) fun x hx => ?_
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hw x hx
    · exact gv_sub m hw g
lemma getD_map (w : List ℕ) (b i : ℕ) : (w.map (fun x => x.testBit b)).getD i false = (w.getD i 0).testBit b := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp
lemma gv_bit {b : ℕ} (hb : m.testBit b = true) (w : List ℕ) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (gv m w g).testBit b = g.op.eval (g.inputs.map fun i => (w.map (fun x => x.testBit b)).getD i false) := by
  have e1 : ∀ l, GateOp.and.eval l = l.all id := fun _ => rfl
  have e2 : ∀ l, GateOp.or.eval l = l.any id := fun _ => rfl
  have e3 : ∀ l, GateOp.not.eval l = !(l.headD false) := fun _ => rfl
  obtain ⟨o, l⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [getD_map]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  rcases hop with rfl | rfl | rfl
  · match l, hlen with
    | [], _ => simp [gv, e1, hb]
    | [i], _ => simp [gv, e1]
    | [i, j], _ => simp [gv, e1]
  · match l, hlen with
    | [], _ => simp [gv, e2]
    | [i], _ => simp [gv, e2]
    | [i, j], _ => simp [gv, e2]
  · match l, hlen with
    | [], _ => simp [gv, e3, hb]
    | [i], _ => simp [gv, e3, hb]
    | [i, j], _ => simp [gv, e3, hb]
lemma ex_bit {b : ℕ} (hb : m.testBit b = true) (gs : List Gate) : ∀ (w : List ℕ),
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (ex m gs w).map (fun x => x.testBit b) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (w.map (fun x => x.testBit b)) := by
  induction gs with
  | nil => intro w _; rfl
  | cons g gs ih =>
    intro w hg
    rw [List.foldl_cons, ← gv_bit m hb w g (hg g List.mem_cons_self)]
    have := ih (w ++ [gv m w g]) (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    rw [List.map_append] at this
    exact this
end circuit
def board (a : Fin 32) (i : Fin 5) : Bool := a.val.testBit i.val
def twoRow (a : Fin 32) : List Bool := List.ofFn (board a)
def actualGoal (x : Fin 5 → Bool) : Bool :=
 (3570195146 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def twoGoal (a : Fin 32) : Bool := actualGoal (board a)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mz_lt : mz 0 < 2 ^ (2 * NN) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rows_match :
    (List.range (2 * NN)).all (fun k => !(mz 0).testBit k ||
      (List.finRange 32).any fun i =>
        (rawP.map (fun x => x.testBit k) == twoRow i) &&
        (TG.testBit k == twoGoal i)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
lemma ex_getD_eq (gates : List Gate) (o : ℕ) (hD : FanInTwo ⟨gates, o⟩)
    (hf : ∀ i : Fin 32, Circuit.eval ⟨gates, o⟩ (twoRow i) = twoGoal i) :
    (ex (mz 0) gates (rawP.map (· &&& mz 0))).getD o 0 = tz 0 := by
  let init : List ℕ := rawP.map (· &&& mz 0)
  have hinit_sub : ∀ x ∈ init, x &&& mz 0 = x := by
    intro x hx
    simp only [init, List.mem_map] at hx
    obtain ⟨w, _, rfl⟩ := hx
    rw [Nat.and_assoc, Nat.and_self]
  have hsub : ∀ x ∈ ex (mz 0) gates init, x &&& mz 0 = x := ex_sub (mz 0) hinit_sub
  have hsub' := getD_mem (S := {x | x &&& mz 0 = x}) hsub (by simp only [Set.mem_ofPred_eq, Nat.zero_and]) o
  apply Nat.eq_of_testBit_eq; intro k
  have e1 := congrArg (fun x => x.testBit k) hsub'
  simp only [Nat.testBit_and] at e1
  rw [← e1]
  change (((ex (mz 0) gates init).getD o 0).testBit k && (mz 0).testBit k) = (TG &&& mz 0).testBit k
  rw [Nat.testBit_and]
  cases hk : (mz 0).testBit k with
  | false => simp only [Bool.and_false]
  | true =>
    simp only [Bool.and_true]
    have hk_lt : k < 2 * NN := by
      by_contra hge
      have hle : 2 * NN ≤ k := Nat.le_of_not_lt hge
      have hf0 : (mz 0).testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le mz_lt (Nat.pow_le_pow_right (by omega) hle))
      rw [hf0] at hk
      exact Bool.noConfusion hk
    have hm := List.all_eq_true.1 rows_match k (List.mem_range.2 hk_lt)
    simp only [hk, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨i, _, hrow, htg⟩ := hm
    have hinit_bits : init.map (fun x => x.testBit k) = twoRow i := by
      rw [← hrow]
      simp only [init, List.map_map, Function.comp_def, Nat.testBit_and, hk, Bool.and_true]
    rw [← getD_map, ex_bit (mz 0) hk gates init hD, hinit_bits]
    have h := hf i
    change (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (twoRow i)).getD o false = twoGoal i at h
    rw [h, ← htg]
lemma init_mem_WZ : ∀ x ∈ rawP.map (· &&& mz 0), x ∈ C (mz 0) (WZ 0) := by
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨w, hw, rfl⟩ := hx
  exact Or.inl ⟨w, hw, rfl⟩
theorem bridge (D : PEqualNP.CircuitLowerBounds.Circuit) (hD : PEqualNP.MetaComplexity.FanInTwo D)
    (hf : ∀ x : Fin 5 → Bool, D.eval (List.ofFn x) = actualGoal x) :
    Sol (mz 0) (tz 0) D.size (C (mz 0) (WZ 0)) := by
  obtain ⟨gates, o⟩ := D
  exact ex_sol (mz 0) gates _ (C (mz 0) (WZ 0))
    init_mem_WZ (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl))
    hD ⟨o, ex_getD_eq gates o hD (fun i => hf (board i))⟩
theorem fromFloor {k : Nat} (hk : 0 < k) (lb : Imp 0 k) :
    ¬ PEqualNP.MetaComplexity.HasCircuitSize 6 PEqualNP.Outside.Pin139094.goal6 k := by
  intro h
  have hh : PEqualNP.MetaComplexity.HasCircuitSize 6 PEqualNP.Outside.Pin139094.goal6 ((k-1)+1) := by
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  obtain ⟨D, fan, cap, rep⟩ := PEqualNP.Outside.Pin139094.pin (k-1) hh
  exact lb _ (by omega) (bridge D fan rep)

def newValues (m : Nat) (w : List Nat) : List Nat :=
  ((w.map (fun x => x ^^^ m)) ++
    (w.flatMap fun x => w.flatMap fun y => [x &&& y, x ||| y])).eraseDups

def reachWord (m t : Nat) : Nat → List Nat → Bool
  | 0,w => w.contains t
  | k+1,w => w.contains t || (reachWord m t k w ||
      (newValues m w).any fun x => !(w.contains x) && reachWord m t k (x :: w))

theorem newNegative {m a : Nat} {w : List Nat} (ha : a ∈ w) : a ^^^ m ∈ newValues m w := by
  simp only [newValues,List.mem_eraseDups,List.mem_append]
  exact Or.inl (List.mem_map.mpr ⟨a,ha,rfl⟩)

theorem newBinary {m a b : Nat} {w : List Nat} (d : Bool) (ha : a ∈ w) (hb : b ∈ w) :
    op d a b ∈ newValues m w := by
  simp only [newValues,List.mem_eraseDups,List.mem_append,List.mem_flatMap]
  right
  refine ⟨a,ha,b,hb,?_⟩
  cases d <;> simp [op]

theorem reachStep {m t k v : Nat} {w : List Nat} (hv : v ∈ newValues m w)
    (old : v ∈ w → reachWord m t k w = true)
    (fresh : v ∉ w → reachWord m t k (v :: w) = true) :
    reachWord m t (k+1) w = true := by
  simp only [reachWord, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
  right
  by_cases h : v ∈ w
  · exact Or.inl (old h)
  · exact Or.inr ⟨v,hv,by simp [h],fresh h⟩

theorem reachSound {m t k : Nat} {S : Set Nat} (h : Sol m t k S) :
    ∀ w : List Nat, (∀ a ∈ S, a ∈ w) → reachWord m t k w = true := by
  induction h with
  | @done q S present =>
    intro w cover
    have mem := cover _ present
    cases q <;> simp [reachWord,mem]
  | @un q S a ha _ ih =>
    intro w cover
    apply reachStep (newNegative (cover _ ha))
    · intro present
      exact ih w (fun z hz => by rcases hz with rfl | h; exact present; exact cover _ h)
    · intro _
      exact ih _ (fun z hz => by rcases hz with rfl | h; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (cover _ h))
  | @bi q S d a b ha hb _ ih =>
    intro w cover
    apply reachStep (newBinary d (cover _ ha) (cover _ hb))
    · intro present
      exact ih w (fun z hz => by rcases hz with rfl | h; exact present; exact cover _ h)
    · intro _
      exact ih _ (fun z hz => by rcases hz with rfl | h; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (cover _ h))

def seedWord (z : Nat) : List Nat := (0 :: mz z :: rawP.map (fun a => a &&& mz z)).eraseDups
theorem seedWordCover {z a : Nat} (h : a ∈ C (mz z) (WZ z)) : a ∈ seedWord z := by
  simp only [seedWord,List.mem_eraseDups,List.mem_cons]
  rcases h with hw|hc
  · obtain ⟨b,hb,rfl⟩ := hw
    exact Or.inr (Or.inr (List.mem_map.mpr ⟨b,hb,rfl⟩))
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hc
    exact hc.elim Or.inl (fun eq => Or.inr (Or.inl eq))

theorem imp_direct {z L : Nat} (good : reachWord (mz z) (tz z) (L-1) (seedWord z) = false) :
    Imp z L := by
  intro q hq h
  have bigger : Sol (mz z) (tz z) (L-1) (C (mz z) (WZ z)) := h.mono (by omega) subset_rfl
  have answer := reachSound bigger (seedWord z) (fun _ hx => seedWordCover hx)
  rw [good] at answer
  contradiction


def e0 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdffff7fffdfbfc) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff7fff7fff7fff) 64) 0x7fff7fff7fff7eff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7eff7efffff5fff5),2)
def q0 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim0 : Imp e0.1 e0.2 := imp_direct (by decide +kernel)

def e1 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdffff7fff9fffe) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdfffe7fffd) 64) 0xffff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7cfbffedffed),2)
def q1 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim1 : Imp e1.1 e1.2 := imp_direct (by decide +kernel)

def e2 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdeffc7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff7fff7fff7fff) 64) 0x7fff7bff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7bff7bffff5ffff5),2)
def q2 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim2 : Imp e2.1 e2.2 := imp_direct (by decide +kernel)

def e3 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdfbed7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff7fff7fff7fff) 64) 0x7fff7fff7fff6fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff6fff7fff7fff) 64) 0x6fff7ffffdf7fdf7),2)
def q3 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim3 : Imp e3.1 e3.2 := imp_direct (by decide +kernel)

def e4 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7effdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7effdff) 64) 0xff7fffdffff7effd) 64) 0xffff7fff7fff7fff) 64) 0x7fff7fff7fff5fdd) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7ffff7f7fbfb),2)
def q4 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim4 : Imp e4.1 e4.2 := imp_direct (by decide +kernel)

def e5 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7ef75ffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff7fff7fff7fff) 64) 0x7fff7fff7fff5fff) 64) 0x7fff7fff7fff7fff) 64) 0x5fff7fff7fff7fff) 64) 0x5fff7ffff7f7f7f7),2)
def q5 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim5 : Imp e5.1 e5.2 := imp_direct (by decide +kernel)

def e6 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7ebddffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff7fff7fff7fff) 64) 0x7fff7fff7fff5fff) 64) 0x7fff5fff7fff7fff) 64) 0x7fff7fff5fff7fff) 64) 0x7fff7ffff7f77f7f),2)
def q6 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim6 : Imp e6.1 e6.2 := imp_direct (by decide +kernel)

def e7 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7bf5dffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff7fff7fff7fff) 64) 0x7fff5fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x5fff7fff5fff7fff) 64) 0x7fff7ffff77ff77f),2)
def q7 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim7 : Imp e7.1 e7.2 := imp_direct (by decide +kernel)

def e8 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7effdfbff7f 64) 0xffdffff7fffdfbff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff7fff7fff7fff) 64) 0x7fff7fff7fff4eff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7ffff5f5ffff),2)
def q8 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim8 : Imp e8.1 e8.2 := imp_direct (by decide +kernel)

def e9 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff767fdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff7fff7fff7fff) 64) 0x5fff7fff7fff5fff) 64) 0x5fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7ffff3f3ffff),2)
def q9 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim9 : Imp e9.1 e9.2 := imp_direct (by decide +kernel)

def e10 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff71ffdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff7fff7fff7fff) 64) 0x5fff5fff5fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7ffff33fffff),2)
def q10 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim10 : Imp e10.1 e10.2 := imp_direct (by decide +kernel)

def e11 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffbf7fffdffff7f 64) 0xffdffbf7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffbf7fffd) 64) 0xffff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff3bfb) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fffdfdfefef),2)
def q11 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim11 : Imp e11.1 e11.2 := imp_direct (by decide +kernel)

def e12 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffbf7fffdffbf7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xbf7fffdffff7fffd) 64) 0xffff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff2fef) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fffddffeeff),2)
def q12 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim12 : Imp e12.1 e12.2 := imp_direct (by decide +kernel)

def e13 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fbff7effdffff7f 64) 0xffdfbff7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff7fff7fff7fff) 64) 0x7fff7fff7fff1bff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fffd7d7ffff),2)
def q13 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim13 : Imp e13.1 e13.2 := imp_direct (by decide +kernel)

def e14 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1bfff7fffdffff7f 64) 0xffdbfff6fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff7fff7fff39ff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fffcfcfffff),2)
def q14 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim14 : Imp e14.1 e14.2 := imp_direct (by decide +kernel)

def e15 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a7ff7fffdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff7fff7fff3fff) 64) 0x7fff3fff3fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fffcf3fffff),2)
def q15 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim15 : Imp e15.1 e15.2 := imp_direct (by decide +kernel)

def e16 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff5cffdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff7fff5fff7fff) 64) 0x7fff7fff5fff5fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fffb7b7ffff),2)
def q16 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim16 : Imp e16.1 e16.2 := imp_direct (by decide +kernel)

def e17 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff3ffd5ffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff5fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff5fff7fff) 64) 0x5fff7fff77ffff77),2)
def q17 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim17 : Imp e17.1 e17.2 := imp_direct (by decide +kernel)

def e18 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff3fb7dffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff5fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff5fff7fff7fff) 64) 0x5fff7fff7fff7fff) 64) 0x7fff7fff77ff77ff),2)
def q18 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim18 : Imp e18.1 e18.2 := imp_direct (by decide +kernel)

def e19 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff3d7fdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff5fff7fff7fff) 64) 0x7fff7fff5fff7fff) 64) 0x5fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff77bbffff),2)
def q19 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim19 : Imp e19.1 e19.2 := imp_direct (by decide +kernel)

def e20 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff3affdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff5fff7fff7fff) 64) 0x7fff5fff7fff5fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7777ffff),2)
def q20 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim20 : Imp e20.1 e20.2 := imp_direct (by decide +kernel)

def e21 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffcf7fffdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff3fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x3fff3fff7fff7fff) 64) 0x7fff7fff5ffff5ff),2)
def q21 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim21 : Imp e21.1 e21.2 := imp_direct (by decide +kernel)

def e22 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xff3f7fffdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff3fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff3fff3fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff5fffafff),2)
def q22 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim22 : Imp e22.1 e22.2 := imp_direct (by decide +kernel)

def e23 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffc7fbf7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff7fbf7fbf7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fbf) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff3fffcfff),2)
def q23 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim23 : Imp e23.1 e23.2 := imp_direct (by decide +kernel)

def e24 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff17ffdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff5fff5fff7fff) 64) 0x5fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff33ffffff),2)
def q24 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim24 : Imp e24.1 e24.2 := imp_direct (by decide +kernel)

def e25 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3fff7fffdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff3fff3fff3fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff0fffffff),2)
def q25 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim25 : Imp e25.1 e25.2 := imp_direct (by decide +kernel)

def e26 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff7ffe9ffff7ffe9) 64) 0xffff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7ff5) 64) 0x7fff7ff5ffffff99),4)
def q26 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim26 : Imp e26.1 e26.2 := imp_direct (by decide +kernel)

def e27 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xbe7fef9ffff7fffd) 64) 0xffff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fe7) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fe7ffffeedd),4)
def q27 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim27 : Imp e27.1 e27.2 := imp_direct (by decide +kernel)

def e28 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffbe7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffbe7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fbe) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fbeffffcffc),4)
def q28 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim28 : Imp e28.1 e28.2 := imp_direct (by decide +kernel)

def e29 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffaf7fffdff) 64) 0xaf7fffdffff7fffd) 64) 0xffff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7faf) 64) 0x7fff7faf7fff7fff) 64) 0x7fff7fffffffccff),4)
def q29 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim29 : Imp e29.1 e29.2 := imp_direct (by decide +kernel)

def e30 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdff9f7fe7dff) 64) 0xff7fffdffff7fffd) 64) 0xffff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7f9f) 64) 0x7f9f7fff7fff7fff) 64) 0x7fff7fffffffc3ff),4)
def q30 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim30 : Imp e30.1 e30.2 := imp_direct (by decide +kernel)

def e31 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdff6f7fdbdff) 64) 0xff7fffdffff7fffd) 64) 0xffff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7f9f7fff) 64) 0x7fff7f9f7fff7fff) 64) 0x7fff7fffffff99ff),4)
def q31 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim31 : Imp e31.1 e31.2 := imp_direct (by decide +kernel)

def e32 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdffff7fffdfdfe) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff7f7f9) 64) 0xffff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7efd7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7efdfff9fff9),4)
def q32 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim32 : Imp e32.1 e32.2 := imp_direct (by decide +kernel)

def e33 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffddfef7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff77fbdff) 64) 0xff7fffdffff7fffd) 64) 0xffff7fff7fff7fff) 64) 0x6fdf7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff6fdf7fff7fff) 64) 0x7fff7ffff9fff9ff),4)
def q33 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim33 : Imp e33.1 e33.2 := imp_direct (by decide +kernel)

def e34 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7f77dffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff7f77d) 64) 0xffff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x5ffd7fff7fff7fff) 64) 0x5ffd7fff7fff7fff) 64) 0x7fff7ffff7fbf7fb),4)
def q34 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim34 : Imp e34.1 e34.2 := imp_direct (by decide +kernel)

def e35 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff77ff5ffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff77ff5) 64) 0xffff7fff7fff7fff) 64) 0x5ffd7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x5ffd7ffff3fffff3),4)
def q35 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim35 : Imp e35.1 e35.2 := imp_direct (by decide +kernel)

def e36 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff77fbdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffddf) 64) 0xef7fffdffff7fffd) 64) 0xffff7fff7fff7fff) 64) 0x5fef7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff5fef7fff7fff) 64) 0x7fff7ffff3fffcff),4)
def q36 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim36 : Imp e36.1 e36.2 := imp_direct (by decide +kernel)

def e37 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff77f7dffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff77f7dff) 64) 0xff7fffdffff7fffd) 64) 0xffff7fff7fff7fff) 64) 0x5fdf7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x5fdf7fff7fff7fff) 64) 0x7fff7ffff3fff3ff),4)
def q37 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim37 : Imp e37.1 e37.2 := imp_direct (by decide +kernel)

def e38 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff6f 64) 0xfbdffff7fffdffff) 64) 0x7fffdbfef7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff7fff7fff77bf) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff77bf7fff7fff) 64) 0x7fff7fffeeffddff),4)
def q38 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim38 : Imp e38.1 e38.2 := imp_direct (by decide +kernel)

def e39 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1bfef7fffdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffdbf) 64) 0xef7fffdffff7fffd) 64) 0xffff7fff7fff3fef) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff3fef7fff7fff) 64) 0x7fff7fffcffffcff),4)
def q39 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim39 : Imp e39.1 e39.2 := imp_direct (by decide +kernel)

def e40 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff3ffbdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffcffef7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff5fbf7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff5fbf7fff7fff) 64) 0x7fff7fff77ffddff),4)
def q40 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim40 : Imp e40.1 e40.2 := imp_direct (by decide +kernel)

def e41 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fcedff) 64) 0x3b7fffdff3b7fced) 64) 0xff3b7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fc87fc8) 64) 0x7fff7fff7fff7fc8) 64) 0x7fff7fffffffaaaa),2)
def q41 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim41 : Imp e41.1 e41.2 := imp_direct (by decide +kernel)

def e42 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffdfe) 64) 0x957fffdfe957fffd) 64) 0xfe957fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fea7fff7fea) 64) 0x7fea7fff7fea7fff) 64) 0x7fea7fffffff6666),2)
def q42 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim42 : Imp e42.1 e42.2 := imp_direct (by decide +kernel)

def e43 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdebfb7fffdebfb) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdebfb7afed) 64) 0xebfb7fff7fff7fff) 64) 0x7fff7af87fff7af8) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7af8) 64) 0x7fff7fffff55ffaa),2)
def q43 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim43 : Imp e43.1 e43.2 := imp_direct (by decide +kernel)

def e44 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffd55) 64) 0xbf7fffd55bf7fffd) 64) 0x55bf7fff7fea7fff) 64) 0x7fea7fff7fea7fff) 64) 0x7fea7fff7fff7fea) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fffbbbbeeee),2)
def q44 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim44 : Imp e44.1 e44.2 := imp_direct (by decide +kernel)

def e45 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdffff4dffdffff) 64) 0x7fffdffff4dffd37) 64) 0xff7fffdffff4dffd) 64) 0x37ff7fff7dcc7dcc) 64) 0x7fff7fff7dcc7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fffafaffafa),2)
def q45 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim45 : Imp e45.1 e45.2 := imp_direct (by decide +kernel)

def e46 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdfe337fffdff) 64) 0xff7f8cdfe337fffd) 64) 0xffff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fb37fb37fb3) 64) 0x7fff7fff7fb37fb3) 64) 0x7fff7fffffff0f0f),3)
def q46 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim46 : Imp e46.1 e46.2 := imp_direct (by decide +kernel)

def e47 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdfffe7fff9fffe) 64) 0x7fff9ffff7fffdff) 64) 0xff7fff9fffe7fffd) 64) 0xfffe7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7872ffccffcc),3)
def q47 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim47 : Imp e47.1 e47.2 := imp_direct (by decide +kernel)

def e48 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdffff7d7d1ffff) 64) 0x7d7d1ffff7fffdff) 64) 0xff7d7d1ffff7fffd) 64) 0xffff7fff7fff7fff) 64) 0x7fff7fff7d777fff) 64) 0x7d777fff7fff7fff) 64) 0x7fff7fff7d777fff) 64) 0x7d777d77ffaaff55),3)
def q48 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim48 : Imp e48.1 e48.2 := imp_direct (by decide +kernel)

def e49 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdffff7cfe1f3f8) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdf3f87fffd) 64) 0xffff7fff7fff7fff) 64) 0x7fff7fff7cfb7cfb) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7cfb) 64) 0x7cfb7cfbffa5ffa5),3)
def q49 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim49 : Imp e49.1 e49.2 := imp_direct (by decide +kernel)

def e50 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdebf47fffdebf4) 64) 0x7fffdffff7fffdff) 64) 0xff7afd1ffff7fffd) 64) 0xffff7fff7fff7fff) 64) 0x7fff7af77fff7af7) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7af77fff) 64) 0x7af77af7ff55ff55),3)
def q50 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim50 : Imp e50.1 e50.2 := imp_direct (by decide +kernel)

def e51 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdeacf7fffdeacf) 64) 0x7fffdeacf7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff7fff7fff7fff) 64) 0x7fff7abf7fff7abf) 64) 0x7fff7abf7fff7fff) 64) 0x7abf7abf7fff7fff) 64) 0x7fff7fffff5555ff),3)
def q51 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim51 : Imp e51.1 e51.2 := imp_direct (by decide +kernel)

def e52 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff787f9e1fe7fffd) 64) 0xe1fe7fff7fff7fff) 64) 0x7fff7ff27ff27ff2) 64) 0x7ff27fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7ff2ff33ffcc),3)
def q52 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim52 : Imp e52.1 e52.2 := imp_direct (by decide +kernel)

def e53 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7effdfbff7f 64) 0xffdffff7fffdfbff) 64) 0x7fffdffff7effdfb) 64) 0xff7fffdffff7effd) 64) 0xfbff7fff7fff7fff) 64) 0x7fff7fff7fff4ecc) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7ffff5f5fafa),3)
def q53 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim53 : Imp e53.1 e53.2 := imp_direct (by decide +kernel)

def e54 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdffff676fdffff) 64) 0x7fffdffff676fdff) 64) 0xff7fffd9dbf676fd) 64) 0xffff7fff7fff7dd9) 64) 0x7dd97fff7fff7fff) 64) 0x7dd97fff7fff7dd9) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fffebebebeb),3)
def q54 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim54 : Imp e54.1 e54.2 := imp_direct (by decide +kernel)

def e55 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffef7fffdffef7f 64) 0xffdffff7ffbdffff) 64) 0x7ffbdffef7fffdff) 64) 0xff7fffdffef7fffd) 64) 0xffef7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff2d3a7fff7fff) 64) 0x7fff7fffddeeddee),3)
def q55 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim55 : Imp e55.1 e55.2 := imp_direct (by decide +kernel)

def e56 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffbf7fffdffbf7f 64) 0xffdffbf7fffdffbf) 64) 0x7fffdffff7fffdff) 64) 0xbf7fffdffbf7fffd) 64) 0xffbf7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff2aea) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fffddddeeee),3)
def q56 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim56 : Imp e56.1 e56.2 := imp_direct (by decide +kernel)

def e57 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fbdd7ef75ffff7f 64) 0xffdfbdd7fffdffff) 64) 0x7fffdfbdd7fffdff) 64) 0xff7ef75ffff7fffd) 64) 0xffff7fff7fff7fff) 64) 0x7fff7fff7fff1bb7) 64) 0x7fff7fff7fff7fff) 64) 0x1bb77fff7fff7fff) 64) 0x1bb77fffd7d7d7d7),3)
def q57 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim57 : Imp e57.1 e57.2 := imp_direct (by decide +kernel)

def e58 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff5cd65ffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff7fff5fff7fff) 64) 0x7fff7fff5fff5fff) 64) 0x7fff7fff5fff7fff) 64) 0x5fff7fff7fff5fff) 64) 0x5fff7fffb7b7b7b7),3)
def q58 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim58 : Imp e58.1 e58.2 := imp_direct (by decide +kernel)

def e59 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff3adedffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff3adedff) 64) 0xff7fffdffff3aded) 64) 0xffff5fdd7fff7fff) 64) 0x7fff5fdd7fff5fdd) 64) 0x7fff7fff5fdd7fff) 64) 0x7fff7fff7fff5fdd) 64) 0x7fff7fff7777bbbb),3)
def q59 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim59 : Imp e59.1 e59.2 := imp_direct (by decide +kernel)

def e60 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff3ab55ffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff5fff7fff7fff) 64) 0x7fff5fff7fff5fff) 64) 0x7fff5fff7fff7fff) 64) 0x5fff7fff5fff7fff) 64) 0x5fff7fff77777777),3)
def q60 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim60 : Imp e60.1 e60.2 := imp_direct (by decide +kernel)

def e61 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfafc7fffdffff7f 64) 0xffdffff7fffcfafc) 64) 0x7fffcfafc7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff3ebf7fff7fff) 64) 0x7fff7fff7fff3ebf) 64) 0x7fff3ebf7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x3ebf3ebf5ff55ff5),3)
def q61 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim61 : Imp e61.1 e61.2 := imp_direct (by decide +kernel)

def e62 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xef3b7fffdffff7f 64) 0xffcef3b7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffcef3b7fffd) 64) 0xffff3bfb7fff7fff) 64) 0x7fff3bfb7fff7fff) 64) 0x7fff7fff3bfb3bfb) 64) 0x7fff7fff7fff3bfb) 64) 0x7fff7fff5f5fafaf),3)
def q62 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim62 : Imp e62.1 e62.2 := imp_direct (by decide +kernel)

def e63 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xff3f3fcfcff3f7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff3fcfcff) 64) 0x3f7fffdffff7fffd) 64) 0xffff0fcf7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff0fcf0fcf) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff55ffaaff),3)
def q63 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim63 : Imp e63.1 e63.2 := imp_direct (by decide +kernel)

def e64 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf5ff3d7fcf5ff7f 64) 0xffdffff3d7fdffff) 64) 0x3d7fdffff7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff0d7f7fff7fff) 64) 0x7fff7fff0d7f7fff) 64) 0xd7f7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff55aaffff),3)
def q64 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim64 : Imp e64.1 e64.2 := imp_direct (by decide +kernel)

def e65 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xebff3affcebff7f 64) 0xffcebff7fffcebff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff0aff7fff7fff) 64) 0x7fff0aff7fff0aff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff5555ffff),3)
def q65 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim65 : Imp e65.1 e65.2 := imp_direct (by decide +kernel)

def e66 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff17ffdffff7f 64) 0xffc5fff17ffc5fff) 64) 0x17ffdffff7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff587f587f7fff) 64) 0x587f7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff33ccffff),3)
def q66 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim66 : Imp e66.1 e66.2 := imp_direct (by decide +kernel)

def e67 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff107fdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff5fff5fff7fff) 64) 0x5fff5fff5fff5fff) 64) 0x5fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff3333ffff),3)
def q67 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim67 : Imp e67.1 e67.2 := imp_direct (by decide +kernel)

def e68 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x27ff7fffdffff7f 64) 0xffc27ff09ffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff39ff39ff39ff) 64) 0x7fff39ff39ff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff0f0fffff),3)
def q68 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem claim68 : Imp e68.1 e68.2 := imp_direct (by decide +kernel)

def e69 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff7ffc1fff07ffc1) 64) 0xfff07fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7ff07ff0) 64) 0x7ff07ff0ffffff00),4)
def q69 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n69 : okE q69 e69 = true := by decide +kernel
theorem claim69 : Imp e69.1 e69.2 := by
  apply imp_okE (e := e69) n69
  intro x hx
  simp [q69] at hx

def e70 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdfecb7fffdff) 64) 0xff7fffdfecb7fb2d) 64) 0xfecb7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fb87fff7fff) 64) 0x7fb87fb87fff7fb8) 64) 0x7fff7fffffff55aa),4)
def q70 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n70 : okE q70 e70 = true := by decide +kernel
theorem claim70 : Imp e70.1 e70.2 := by
  apply imp_okE (e := e70) n70
  intro x hx
  simp [q70] at hx

def e71 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7f979ff) 64) 0xff7f979fe5e7fffd) 64) 0xfe5e7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fd27fd27fff) 64) 0x7fd27fff7fff7fff) 64) 0x7fff7fd2ffff33cc),4)
def q71 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n71 : okE q71 e71 = true := by decide +kernel
theorem claim71 : Imp e71.1 e71.2 := by
  apply imp_okE (e := e71) n71
  intro x hx
  simp [q71] at hx

def e72 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdffff7fffdf9fc) 64) 0x7e7f1ffff7fffdff) 64) 0xff7fffdffff7e7f1) 64) 0xf9fc7fff7fff7fff) 64) 0x7fff7fff7fff7e7c) 64) 0x7e7c7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7e7c7e7cfff0fff0),4)
def q72 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n72 : okE q72 e72 = true := by decide +kernel
theorem claim72 : Imp e72.1 e72.2 := by
  apply imp_okE (e := e72) n72
  intro x hx
  simp [q72] at hx

def e73 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffde7fc79ff1ffff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff79ff1) 64) 0xe7fc7fff7fff7fff) 64) 0x7fff79fc79fc7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x79fc79fcff0ffff0),4)
def q73 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n73 : okE q73 e73 = true := by decide +kernel
theorem claim73 : Imp e73.1 e73.2 := by
  apply imp_okE (e := e73) n73
  intro x hx
  simp [q73] at hx

def e74 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff76 64) 0xff1ffff7fffddbfc) 64) 0x7fffdffff76ff1db) 64) 0xfc7fffdffff7fffd) 64) 0xffff7fff7fff7fff) 64) 0x76cf7fff7fff76cf) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x76cf76cffaf5faf5),4)
def q74 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n74 : okE q74 e74 = true := by decide +kernel
theorem claim74 : Imp e74.1 e74.2 := by
  apply imp_okE (e := e74) n74
  intro x hx
  simp [q74] at hx

def e75 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7ef31fbcc7f 64) 0xffdffff7fffdfbcc) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff7fff7fff7fff) 64) 0x7fff7fff7fff4eff) 64) 0x7fff7fff7fff7fff) 64) 0x4eff4eff7fff7fff) 64) 0x4eff4efff5f5f5f5),4)
def q75 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n75 : okE q75 e75 = true := by decide +kernel
theorem claim75 : Imp e75.1 e75.2 := by
  apply imp_okE (e := e75) n75
  intro x hx
  simp [q75] at hx

def e76 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7bf1defc77f 64) 0xffdefc77fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff7bf1dffff7fffd) 64) 0xffff7fff7fff7fff) 64) 0x7fff4bf77fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x4bf74bf74bf77fff) 64) 0x7fff7ffff55ff55f),4)
def q76 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n76 : okE q76 e76 = true := by decide +kernel
theorem claim76 : Imp e76.1 e76.2 := by
  apply imp_okE (e := e76) n76
  intro x hx
  simp [q76] at hx

def e77 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdbfae7f 64) 0xffdffff6feb9bfae) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdbfae7fffd) 64) 0xffff7fff7fff6cfb) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff6cfb) 64) 0x7fff6cfb7fff7fff) 64) 0x7fff6cfbedededed),4)
def q77 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n77 : okE q77 e77 = true := by decide +kernel
theorem claim77 : Imp e77.1 e77.2 := by
  apply imp_okE (e := e77) n77
  intro x hx
  simp [q77] at hx

def e78 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1be5f7fffdbe5f6f 64) 0x97dffff7fffdffff) 64) 0x7fffdffff6f97dff) 64) 0xff7fffdffff7fffd) 64) 0xffff7fff7fff27df) 64) 0x7fff7fff7fff7fff) 64) 0x7fff27df27df7fff) 64) 0x27df7fff7fff7fff) 64) 0x7fff7fffccff33ff),4)
def q78 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n78 : okE q78 e78 = true := by decide +kernel
theorem claim78 : Imp e78.1 e78.2 := by
  apply imp_okE (e := e78) n78
  intro x hx
  simp [q78] at hx

def e79 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x199ff667fdffff7f 64) 0xffd99ff667fdffff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff7fff7fff19ff) 64) 0x19ff7fff7fff19ff) 64) 0x19ff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fffc3c3ffff),4)
def q79 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n79 : okE q79 e79 = true := by decide +kernel
theorem claim79 : Imp e79.1 e79.2 := by
  apply imp_okE (e := e79) n79
  intro x hx
  simp [q79] at hx

def e80 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff47 64) 0xfedffff7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffd1ffb47fed) 64) 0x1ffb7fff77f877f8) 64) 0x77f87fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff77f8) 64) 0x7fff7fffaaffffaa),4)
def q80 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n80 : okE q80 e80 = true := by decide +kernel
theorem claim80 : Imp e80.1 e80.2 := by
  apply imp_okE (e := e80) n80
  intro x hx
  simp [q80] at hx

def e81 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff4cffd33ff7f 64) 0xffdffff4cffd33ff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff7fff4cff4cff) 64) 0x7fff7fff4cff4cff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fffa5a5ffff),4)
def q81 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n81 : okE q81 e81 = true := by decide +kernel
theorem claim81 : Imp e81.1 e81.2 := by
  apply imp_okE (e := e81) n81
  intro x hx
  simp [q81] at hx

def e82 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff3fb79ffff7f 64) 0xffcfede7fffcfede) 64) 0x7fffdffff7fffdff) 64) 0xff3fb79ffff7fffd) 64) 0xffff5af77fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff5af77fff7fff) 64) 0x5af77fff7fff7fff) 64) 0x7fff5af777dd77dd),4)
def q82 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n82 : okE q82 e82 = true := by decide +kernel
theorem claim82 : Imp e82.1 e82.2 := by
  apply imp_okE (e := e82) n82
  intro x hx
  simp [q82] at hx

def e83 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff2affdffff2a 64) 0xffdffff2affdffff) 64) 0x2affdffff7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff557f7fff557f) 64) 0x7fff557f7fff557f) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff6666ffff),4)
def q83 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n83 : okE q83 e83 = true := by decide +kernel
theorem claim83 : Imp e83.1 e83.2 := by
  apply imp_okE (e := e83) n83
  intro x hx
  simp [q83] at hx

def e84 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff43ffd0fff47f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff3ffd1ffff7fffd) 64) 0xffff0ff77fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff0ff77fff) 64) 0xff70ff755ffff55),4)
def q84 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n84 : okE q84 e84 = true := by decide +kernel
theorem claim84 : Imp e84.1 e84.2 := by
  apply imp_okE (e := e84) n84
  intro x hx
  simp [q84] at hx

def e85 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfecf3fb3cfecf7f 64) 0xffdffff7fffdffff) 64) 0x7fffcfecf7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff0fbf7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff0fbf7fff7fff) 64) 0xfbf0fbf7fff7fff) 64) 0x7fff7fff55ff55ff),4)
def q85 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n85 : okE q85 e85 = true := by decide +kernel
theorem claim85 : Imp e85.1 e85.2 := by
  apply imp_okE (e := e85) n85
  intro x hx
  simp [q85] at hx

def e86 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffae7fffdff) 64) 0xae7feb9ffae7fffd) 64) 0xffae7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fa2) 64) 0x7fff7fa27fff7fff) 64) 0x7fff7fa2ffffcccc),5)
def q86 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n86 : okE q86 e86 = true := by decide +kernel
theorem claim86 : Imp e86.1 e86.2 := by
  apply imp_okE (e := e86) n86
  intro x hx
  simp [q86] at hx

def e87 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffa17fffdff) 64) 0xa17fffdffff7fe85) 64) 0xffff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fad) 64) 0x7fff7fad7fad7fad) 64) 0x7fad7fffffffcc33),5)
def q87 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n87 : okE q87 e87 = true := by decide +kernel
theorem claim87 : Imp e87.1 e87.2 := by
  apply imp_okE (e := e87) n87
  intro x hx
  simp [q87] at hx

def e88 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdff9d7fe75ff) 64) 0xff7fe75ff9d7fe75) 64) 0xffff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7f91) 64) 0x7f917fff7fff7fff) 64) 0x7f917fffffffc3c3),5)
def q88 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n88 : okE q88 e88 = true := by decide +kernel
theorem claim88 : Imp e88.1 e88.2 := by
  apply imp_okE (e := e88) n88
  intro x hx
  simp [q88] at hx

def e89 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fcd1ff) 64) 0x347fcd1ffff7fffd) 64) 0xffff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fc77fc7) 64) 0x7fff7fff7fc77fff) 64) 0x7fc77fc7ffffaa55),5)
def q89 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n89 : okE q89 e89 = true := by decide +kernel
theorem claim89 : Imp e89.1 e89.2 := by
  apply imp_okE (e := e89) n89
  intro x hx
  simp [q89] at hx

def e90 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdfe3c7fffdff) 64) 0xff7fffdffff7f8f1) 64) 0xfe3c7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fbc7fbc7fbc) 64) 0x7fff7fff7fff7fff) 64) 0x7fbc7fbcffff0ff0),5)
def q90 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n90 : okE q90 e90 = true := by decide +kernel
theorem claim90 : Imp e90.1 e90.2 := by
  apply imp_okE (e := e90) n90
  intro x hx
  simp [q90] at hx

def e91 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdfe0f7f83dfe) 64) 0xf7fffdffff7fffd) 64) 0xffff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7f8f7f8f7f8f) 64) 0x7f8f7f8f7fff7fff) 64) 0x7fff7fffffff00ff),5)
def q91 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n91 : okE q91 e91 = true := by decide +kernel
theorem claim91 : Imp e91.1 e91.2 := by
  apply imp_okE (e := e91) n91
  intro x hx
  simp [q91] at hx

def e92 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdffaf7febdffaf) 64) 0x7febdffaf7fffdff) 64) 0xaf7fffdffff7fffd) 64) 0xffff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff782f) 64) 0x7fff782f7fff7fff) 64) 0x7fff7fffffccccff),5)
def q92 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n92 : okE q92 e92 = true := by decide +kernel
theorem claim92 : Imp e92.1 e92.2 := by
  apply imp_okE (e := e92) n92
  intro x hx
  simp [q92] at hx

def e93 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdf5fa7fffdf5fa) 64) 0x7fffdffff7fffdff) 64) 0xff7d7e9ffff7d7e9) 64) 0xffff7fff7fff7fff) 64) 0x7fff7fff7af57fff) 64) 0x7af57fff7fff7fff) 64) 0x7fff7fff7fff7af5) 64) 0x7fff7af5ff99ff99),5)
def q93 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n93 : okE q93 e93 = true := by decide +kernel
theorem claim93 : Imp e93.1 e93.2 := by
  apply imp_okE (e := e93) n93
  intro x hx
  simp [q93] at hx

def e94 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7f73dfdcf7f 64) 0xffdffff7fffdffff) 64) 0x7f73dffff7fffdff) 64) 0xff7fffdffff7f73d) 64) 0xfdcf7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x4f7c7fff7fff7fff) 64) 0x4f7c4f7c7fff7fff) 64) 0x7fff7ffff5faf5fa),5)
def q94 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n94 : okE q94 e94 = true := by decide +kernel
theorem claim94 : Imp e94.1 e94.2 := by
  apply imp_okE (e := e94) n94
  intro x hx
  simp [q94] at hx

def e95 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff77f79ffff7f 64) 0xffdffff7fffddfde) 64) 0x77f79ffff77f79ff) 64) 0xff7fffdffff7fffd) 64) 0xdfde7fff7fff7fff) 64) 0x5e5e7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x5e5e7fff7fff7fff) 64) 0x7fff5e5ef3fcf3fc),5)
def q95 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n95 : okE q95 e95 = true := by decide +kernel
theorem claim95 : Imp e95.1 e95.2 := by
  apply imp_okE (e := e95) n95
  intro x hx
  simp [q95] at hx

def e96 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff767b9ffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffdd9) 64) 0xee7fffdffff7fffd) 64) 0xd9ee7fff7fff7fff) 64) 0x5fee7fff7fff5fee) 64) 0x5fee7fff7fff7fff) 64) 0x7fff5fee7fff7fff) 64) 0x7fff5feef3f3fcfc),5)
def q96 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n96 : okE q96 e96 = true := by decide +kernel
theorem claim96 : Imp e96.1 e96.2 := by
  apply imp_okE (e := e96) n96
  intro x hx
  simp [q96] at hx

def e97 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff76775ffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff76775ff) 64) 0xff7fffdffff76775) 64) 0xffff7fff7fff7fff) 64) 0x5fdd7fff7fff5fdd) 64) 0x5fdd7fff7fff7fff) 64) 0x5fdd7fff7fff7fff) 64) 0x5fdd7ffff3f3f3f3),5)
def q97 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n97 : okE q97 e97 = true := by decide +kernel
theorem claim97 : Imp e97.1 e97.2 := by
  apply imp_okE (e := e97) n97
  intro x hx
  simp [q97] at hx

def e98 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff71f4dffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff71f4dff) 64) 0xff7fffdffff7fffd) 64) 0xffff7fff7fff7fff) 64) 0x5fdf5fdf5fdf7fff) 64) 0x7fff7fff7fff7fff) 64) 0x5fdf7fff5fdf5fdf) 64) 0x7fff7ffff33ff33f),5)
def q98 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n98 : okE q98 e98 = true := by decide +kernel
theorem claim98 : Imp e98.1 e98.2 := by
  apply imp_okE (e := e98) n98
  intro x hx
  simp [q98] at hx

def e99 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff77ff1dffc77 64) 0xff1ffff7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff77ff1) 64) 0xdffc7fff7fff7fff) 64) 0x47fc7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x47fc47fcf0fffff0),5)
def q99 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n99 : okE q99 e99 = true := by decide +kernel
theorem claim99 : Imp e99.1 e99.2 := by
  apply imp_okE (e := e99) n99
  intro x hx
  simp [q99] at hx

def e100 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff77f3ddfcf77 64) 0xf3dffff7fffdffff) 64) 0x7fffdffff77f3ddf) 64) 0xcf7fffdffff7fffd) 64) 0xffff7fff7fff7fff) 64) 0x47cf7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x47cf47cf7fff7fff) 64) 0x7fff7ffff0fff0ff),5)
def q100 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n100 : okE q100 e100 = true := by decide +kernel
theorem claim100 : Imp e100.1 e100.2 := by
  apply imp_okE (e := e100) n100
  intro x hx
  simp [q100] at hx

def e101 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff778fdde3f77 64) 0x8fdffff7fffdffff) 64) 0x7fffdde3f7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff7fff7fff7fff) 64) 0x47bf7fff7fff7fff) 64) 0x7fff47bf47bf47bf) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7ffff0ff0fff),5)
def q101 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n101 : okE q101 e101 = true := by decide +kernel
theorem claim101 : Imp e101.1 e101.2 := by
  apply imp_okE (e := e101) n101
  intro x hx
  simp [q101] at hx

def e102 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff6f 64) 0xfb9ffff6ffb9ffff) 64) 0x6ffb9bfee7fffdff) 64) 0xff6ffb9ffff7fffd) 64) 0xffff7fff7fff7537) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff75377fff7fff) 64) 0x7fff7537eeeedddd),5)
def q102 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n102 : okE q102 e102 = true := by decide +kernel
theorem claim102 : Imp e102.1 e102.2 := by
  apply imp_okE (e := e102) n102
  intro x hx
  simp [q102] at hx

def e103 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff6f 64) 0xef9bfbe7fffdbfbe) 64) 0x7fffdffff7fffdbf) 64) 0xbe6fef9ffff7fffd) 64) 0xffff7fff7fff72e7) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff72e7) 64) 0x7fff7fff7fff7fff) 64) 0x7fff72e7eeddeedd),5)
def q103 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n103 : okE q103 e103 = true := by decide +kernel
theorem claim103 : Imp e103.1 e103.2 := by
  apply imp_okE (e := e103) n103
  intro x hx
  simp [q103] at hx

def e104 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1bfbe7fffdffff7f 64) 0xffdffff7fffdbfbe) 64) 0x6fef9bfbe7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xbfbe7fff7fff3e3e) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff3e3e) 64) 0x7fff7fff7fff7fff) 64) 0x7fff3e3ecffccffc),5)
def q104 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n104 : okE q104 e104 = true := by decide +kernel
theorem claim104 : Imp e104.1 e104.2 := by
  apply imp_okE (e := e104) n104
  intro x hx
  simp [q104] at hx

def e105 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1bfee7fffdffff7f 64) 0xffdbfee6ffb9ffff) 64) 0x7fffdffff7fffdbf) 64) 0xee7fffdffff7fffd) 64) 0xbfee7fff7fff39ee) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff39ee7fff7fff) 64) 0x7fff39eecfcffcfc),5)
def q105 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n105 : okE q105 e105 = true := by decide +kernel
theorem claim105 : Imp e105.1 e105.2 := by
  apply imp_okE (e := e105) n105
  intro x hx
  simp [q105] at hx

def e106 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1bfaf7fffdbfaf6f 64) 0xebdffff7fffdffff) 64) 0x7fffdbfaf7fffdbf) 64) 0xaf7fffdffff7fffd) 64) 0xffff7fff7fff27af) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff27af) 64) 0x7fff27af7fff7fff) 64) 0x7fff7fffccffccff),5)
def q106 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n106 : okE q106 e106 = true := by decide +kernel
theorem claim106 : Imp e106.1 e106.2 := by
  apply imp_okE (e := e106) n106
  intro x hx
  simp [q106] at hx

def e107 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x19f9f67e7dffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffd9f9f67e7dff) 64) 0xff7fffdffff7fffd) 64) 0xffff7fff7fff1f9f) 64) 0x1f9f7fff7fff7fff) 64) 0x7fff7fff7fff1f9f) 64) 0x1f9f7fff7fff7fff) 64) 0x7fff7fffc3ffc3ff),5)
def q107 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n107 : okE q107 e107 = true := by decide +kernel
theorem claim107 : Imp e107.1 e107.2 := by
  apply imp_okE (e := e107) n107
  intro x hx
  simp [q107] at hx

def e108 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff47 64) 0xb3dffff7fffdffff) 64) 0x7fffd1ecf7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff7fff77bf77bf) 64) 0x77bf7fff7fff7fff) 64) 0x7fff77bf7fff7fff) 64) 0x77bf77bf7fff7fff) 64) 0x7fff7fffaaff55ff),5)
def q108 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n108 : okE q108 e108 = true := by decide +kernel
theorem claim108 : Imp e108.1 e108.2 := by
  apply imp_okE (e := e108) n108
  intro x hx
  simp [q108] at hx

def e109 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x15f6f7fffd5f6f7f 64) 0xffdffff7fffdffff) 64) 0x7fffd5f6f57dbdff) 64) 0xff7fffdffff7fffd) 64) 0xffff7fff2f9f7fff) 64) 0x2f9f7fff7fff7fff) 64) 0x7fff7fff2f9f7fff) 64) 0x7fff2f9f7fff7fff) 64) 0x7fff7fff99ff99ff),5)
def q109 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n109 : okE q109 e109 = true := by decide +kernel
theorem claim109 : Imp e109.1 e109.2 := by
  apply imp_okE (e := e109) n109
  intro x hx
  simp [q109] at hx

def e110 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff3d36dffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff3d36d) 64) 0xffff5ffd7fff7fff) 64) 0x7fff7fff5ffd7fff) 64) 0x5ffd5ffd7fff7fff) 64) 0x5ffd7fff7fff5ffd) 64) 0x7fff7fff77bb77bb),5)
def q110 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n110 : okE q110 e110 = true := by decide +kernel
theorem claim110 : Imp e110.1 e110.2 := by
  apply imp_okE (e := e110) n110
  intro x hx
  simp [q110] at hx

def e111 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff3afb9ffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffcebee7fffdff) 64) 0xff3afb9ffff7fffd) 64) 0xffff5fb77fff7fff) 64) 0x7fff5fb77fff5fb7) 64) 0x7fff7fff7fff7fff) 64) 0x7fff5fb77fff7fff) 64) 0x7fff5fb77777dddd),5)
def q111 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n111 : okE q111 e111 = true := by decide +kernel
theorem claim111 : Imp e111.1 e111.2 := by
  apply imp_okE (e := e111) n111
  intro x hx
  simp [q111] at hx

def e112 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff17fc5ffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff17fc5) 64) 0xffff5ffd5ffd7fff) 64) 0x5ffd7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff5ffd5ffd) 64) 0x5ffd7fff33ffff33),5)
def q112 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n112 : okE q112 e112 = true := by decide +kernel
theorem claim112 : Imp e112.1 e112.2 := by
  apply imp_okE (e := e112) n112
  intro x hx
  simp [q112] at hx

def e113 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff1797dffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff1797dff) 64) 0xff7fffdffff7fffd) 64) 0xffff5fdf5fdf7fff) 64) 0x5fdf7fff7fff7fff) 64) 0x7fff5fdf5fdf7fff) 64) 0x5fdf7fff7fff7fff) 64) 0x7fff7fff33ff33ff),5)
def q113 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n113 : okE q113 e113 = true := by decide +kernel
theorem claim113 : Imp e113.1 e113.2 := by
  apply imp_okE (e := e113) n113
  intro x hx
  simp [q113] at hx

def e114 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3fcf7fffdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff0ff3c3f) 64) 0xcf7fffdffff7fffd) 64) 0xffff3fcf3fcf3fcf) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x3fcf3fcf7fff7fff) 64) 0x7fff7fff0ffff0ff),5)
def q114 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n114 : okE q114 e114 = true := by decide +kernel
theorem claim114 : Imp e114.1 e114.2 := by
  apply imp_okE (e := e114) n114
  intro x hx
  simp [q114] at hx

def e115 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fff07ffc1fff07 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff07ff07ff07ff) 64) 0x7ff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff00ffffff),5)
def q115 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n115 : okE q115 e115 = true := by decide +kernel
theorem claim115 : Imp e115.1 e115.2 := by
  apply imp_okE (e := e115) n115
  intro x hx
  simp [q115] at hx

def e116 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1bffe7fffdbffe6f 64) 0xff9ffff7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff6fff9bffe7fffd) 64) 0xbffe7fff7fff27f2) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff27f2ccffffcc),6)
def q116 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n116 : okE q116 e116 = true := by decide +kernel
theorem claim116 : Imp e116.1 e116.2 := by
  apply imp_okE (e := e116) n116
  intro x hx
  simp [q116] at hx

def e117 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff17ebdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffc5faf7fffc5f) 64) 0xaf7fffdffff7fffd) 64) 0xffff5faf5faf7fff) 64) 0x5faf7fff7fff7fff) 64) 0x7fff7fff7fff5faf) 64) 0x7fff5faf7fff7fff) 64) 0x7fff7fff33ffccff),7)
def q117 : List (Nat × Nat) := [e29, e36, e40, e23]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n117 : okE q117 e117 = true := by decide +kernel
theorem claim117 : Imp e117.1 e117.2 := by
  apply imp_okE (e := e117) n117
  intro x hx
  simp only [q117, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact claim29
  · exact claim36
  · exact claim40
  · exact claim23

def e118 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffde1f0787c1e1f0) 64) 0x787c1ffff7fffdff) 64) 0xff787c1e1f0787c1) 64) 0xe1f07fff7fff7fff) 64) 0x7fff787078707870) 64) 0x78707fff7fff7fff) 64) 0x7fff7fff78707870) 64) 0x78707870ff00ff00),5)
def q118 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n118 : okE q118 e118 = true := by decide +kernel
theorem claim118 : Imp e118.1 e118.2 := by
  apply imp_okE (e := e118) n118
  intro x hx
  simp [q118] at hx

def e119 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1be517fffdbe516f 64) 0x945be516f945be51) 64) 0x6f945ffff6f945ff) 64) 0xff7fffdffff6f945) 64) 0xffff7fff7fff205d) 64) 0x7fff7fff7fff7fff) 64) 0x7fff205d205d7fff) 64) 0x205d7fff205d205d) 64) 0x205d7fffcccc3333),5)
def q119 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n119 : okE q119 e119 = true := by decide +kernel
theorem claim119 : Imp e119.1 e119.2 := by
  apply imp_okE (e := e119) n119
  intro x hx
  simp [q119] at hx

def e120 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1556a7fffd556a7f 64) 0xffd556a7fffd556a) 64) 0x7fffd556a555a9ff) 64) 0xff555a9ffff555a9) 64) 0xffff7fff2a957fff) 64) 0x2a957fff2a957fff) 64) 0x2a957fff2a957fff) 64) 0x7fff2a957fff2a95) 64) 0x7fff2a9599999999),5)
def q120 : List (Nat × Nat) := [e93]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n120 : okE q120 e120 = true := by decide +kernel
theorem claim120 : Imp e120.1 e120.2 := by
  apply imp_okE (e := e120) n120
  intro x hx
  simp only [q120, List.mem_cons, List.mem_nil_iff, or_false] at hx
  subst x
  exact claim93

def e121 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffcaea62b 64) 0xa99ffff2ba98aea6) 64) 0x2ba99ffff7fffcae) 64) 0xa67fffcaea67fffc) 64) 0xaea6646a7fff646a) 64) 0x7fff646a7fff7fff) 64) 0x7fff646a7fff646a) 64) 0x7fff646a646a7fff) 64) 0x7fff646a6c6c6c6c),5)
def q121 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n121 : okE q121 e121 = true := by decide +kernel
theorem claim121 : Imp e121.1 e121.2 := by
  apply imp_okE (e := e121) n121
  intro x hx
  simp [q121] at hx

def e122 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff2fa79ffff2f 64) 0xa78be9e2fa78be9e) 64) 0x2fa79ffff7fffcbe) 64) 0x9e2fa78be9e7fffc) 64) 0xbe9e50627fff5062) 64) 0x7fff7fff7fff7fff) 64) 0x7fff50627fff5062) 64) 0x50627fff7fff7fff) 64) 0x7fff506266cc66cc),5)
def q122 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n122 : okE q122 e122 = true := by decide +kernel
theorem claim122 : Imp e122.1 e122.2 := by
  apply imp_okE (e := e122) n122
  intro x hx
  simp [q122] at hx

def e123 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff2acedffff2a 64) 0xcedffff2acedffff) 64) 0x2acedffff2acecab) 64) 0x3b7fffcab3b2acec) 64) 0xab3b55487fff5548) 64) 0x7fff55487fff5548) 64) 0x7fff7fff55485548) 64) 0x7fff7fff7fff5548) 64) 0x7fff7fff6666aaaa),5)
def q123 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n123 : okE q123 e123 = true := by decide +kernel
theorem claim123 : Imp e123.1 e123.2 := by
  apply imp_okE (e := e123) n123
  intro x hx
  simp [q123] at hx

def e124 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff2aa55ffff2a 64) 0xa55ffff2aa55ffff) 64) 0x2aa55ffff7fffcaa) 64) 0x957fffcaa957fffc) 64) 0xaa95556a7fff556a) 64) 0x7fff556a7fff556a) 64) 0x7fff556a7fff556a) 64) 0x556a7fff556a7fff) 64) 0x556a7fff66666666),5)
def q124 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n124 : okE q124 e124 = true := by decide +kernel
theorem claim124 : Imp e124.1 e124.2 := by
  apply imp_okE (e := e124) n124
  intro x hx
  simp [q124] at hx

def e125 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd8fc7fffdffff36 64) 0x3f1ffff7fffcd8fc) 64) 0x363f0d8fc363f0d8) 64) 0xfc7fffdffff363f0) 64) 0xd8fc360c7fff7fff) 64) 0x360c7fff7fff360c) 64) 0x360c360c7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x360c360c5af05af0),5)
def q125 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n125 : okE q125 e125 = true := by decide +kernel
theorem claim125 : Imp e125.1 e125.2 := by
  apply imp_okE (e := e125) n125
  intro x hx
  simp [q125] at hx

def e126 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffc787c1e1f0787c) 64) 0x1e1f1ffff7fffdff) 64) 0xff1e1f0787c1e1f0) 64) 0x787c787078707fff) 64) 0x7fff7fff7fff7870) 64) 0x7870787078707fff) 64) 0x7fff7fff7fff7fff) 64) 0x787078703fc03fc0),5)
def q126 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n126 : okE q126 e126 = true := by decide +kernel
theorem claim126 : Imp e126.1 e126.2 := by
  apply imp_okE (e := e126) n126
  intro x hx
  simp [q126] at hx

def e127 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1bfae7fffdbfae6f 64) 0xeb9bfae6feb9bfae) 64) 0x6feb9bfae7fffdbf) 64) 0xae6feb9bfae7fffd) 64) 0xbfae7fff7fff2022) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff2022) 64) 0x7fff20227fff7fff) 64) 0x7fff2022cccccccc),6)
def q127 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n127 : okE q127 e127 = true := by decide +kernel
theorem claim127 : Imp e127.1 e127.2 := by
  apply imp_okE (e := e127) n127
  intro x hx
  simp [q127] at hx

def e128 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff45 64) 0x311ffff45311ffff) 64) 0x4531114c47fffdff) 64) 0xff45311ffff7fffd) 64) 0xffff7fff75377537) 64) 0x75377fff75377fff) 64) 0x753775377fff7fff) 64) 0x7537753775377fff) 64) 0x75377537aaaa5555),6)
def q128 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n128 : okE q128 e128 = true := by decide +kernel
theorem claim128 : Imp e128.1 e128.2 := by
  apply imp_okE (e := e128) n128
  intro x hx
  simp [q128] at hx

def e129 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xef087fffdffff7f 64) 0xffcef087fffdffff) 64) 0x7fffdffff3bc20ef) 64) 0x87fffcef083bc20) 64) 0xef083bc87fff7fff) 64) 0x7fff3bc87fff7fff) 64) 0x7fff7fff3bc83bc8) 64) 0x3bc83bc87fff3bc8) 64) 0x3bc83bc85f5fa0a0),6)
def q129 : List (Nat × Nat) := [e62, e2, e11, e21]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n129 : okE q129 e129 = true := by decide +kernel
theorem claim129 : Imp e129.1 e129.2 := by
  apply imp_okE (e := e129) n129
  intro x hx
  simp only [q129, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact claim62
  · exact claim2
  · exact claim11
  · exact claim21

def e130 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xeac53ab14eac57f 64) 0xffdffff3ab15ffff) 64) 0x3ab14eac57fffdff) 64) 0xff7fffceac57fffc) 64) 0xeac50d3a7fff7fff) 64) 0x7fff0d3a7fff0d3a) 64) 0x7fff0d3a7fff7fff) 64) 0xd3a0d3a0d3a7fff) 64) 0xd3a7fff55665566),6)
def q130 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n130 : okE q130 e130 = true := by decide +kernel
theorem claim130 : Imp e130.1 e130.2 := by
  apply imp_okE (e := e130) n130
  intro x hx
  simp [q130] at hx

def e131 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xeac43ab10eac47f 64) 0xffceac47fffceac4) 64) 0x7fffceac47fffdff) 64) 0xff3ab11ffff7fffd) 64) 0xffff0ab77fff7fff) 64) 0x7fff0ab77fff0ab7) 64) 0x7fff0ab77fff7fff) 64) 0xab70ab70ab77fff) 64) 0xab70ab755555555),6)
def q131 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n131 : okE q131 e131 = true := by decide +kernel
theorem claim131 : Imp e131.1 e131.2 := by
  apply imp_okE (e := e131) n131
  intro x hx
  simp [q131] at hx

def e132 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffc678c19e3067) 64) 0x8c19e30678c19e30) 64) 0x678c7f807f807fff) 64) 0x7fff7f807f807fff) 64) 0x7fff7fff7fff7f80) 64) 0x7f807f807fff7fff) 64) 0x7f807f803f3fc0c0),6)
def q132 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n132 : okE q132 e132 = true := by decide +kernel
theorem claim132 : Imp e132.1 e132.2 := by
  apply imp_okE (e := e132) n132
  intro x hx
  simp [q132] at hx

def e133 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff11949ffff7f 64) 0xffdffff7fffc4652) 64) 0x11949ffff11949ff) 64) 0xff7fffdffff7fffc) 64) 0x46525e5e5e5e7fff) 64) 0x5e5e5e5e5e5e7fff) 64) 0x7fff5e5e5e5e7fff) 64) 0x5e5e7fff5e5e5e5e) 64) 0x7fff5e5e333c333c),6)
def q133 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n133 : okE q133 e133 = true := by decide +kernel
theorem claim133 : Imp e133.1 e133.2 := by
  apply imp_okE (e := e133) n133
  intro x hx
  simp [q133] at hx

def e134 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff10255ffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffc40) 64) 0x957fffc40957fffc) 64) 0x40955fea5fea7fff) 64) 0x5fea5fea5fea5fea) 64) 0x5fea5fea7fff5fea) 64) 0x5fea7fff5fea7fff) 64) 0x5fea7fff33336666),6)
def q134 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n134 : okE q134 e134 = true := by decide +kernel
theorem claim134 : Imp e134.1 e134.2 := by
  apply imp_okE (e := e134) n134
  intro x hx
  simp [q134] at hx

def e135 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff10189ffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff7fffc40) 64) 0x627fffdffff7fffc) 64) 0x40625fee5fee7fff) 64) 0x5fee5fee5fee5fee) 64) 0x5fee5fee5fee7fff) 64) 0x7fff5fee5fee5fee) 64) 0x7fff5fee33333c3c),6)
def q135 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n135 : okE q135 e135 = true := by decide +kernel
theorem claim135 : Imp e135.1 e135.2 := by
  apply imp_okE (e := e135) n135
  intro x hx
  simp [q135] at hx

def e136 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff10145ffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff10145ff) 64) 0xff7fffdffff10145) 64) 0xffff5fdd5fdd7fff) 64) 0x5fdd5fdd5fdd5fdd) 64) 0x5fdd5fdd5fdd7fff) 64) 0x5fdd7fff5fdd5fdd) 64) 0x5fdd7fff33333333),6)
def q136 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n136 : okE q136 e136 = true := by decide +kernel
theorem claim136 : Imp e136.1 e136.2 := by
  apply imp_okE (e := e136) n136
  intro x hx
  simp [q136] at hx

def e137 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x39cc7fffdffff7f 64) 0xffdffff7fffc39cc) 64) 0xe731ffff0e73039) 64) 0xcc7fffdffff0e730) 64) 0x39cc3e4c3e4c3e4c) 64) 0x7fff7fff7fff3e4c) 64) 0x3e4c7fff7fff7fff) 64) 0x3e4c3e4c7fff7fff) 64) 0x3e4c3e4c0ff0f0f0),6)
def q137 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n137 : okE q137 e137 = true := by decide +kernel
theorem claim137 : Imp e137.1 e137.2 := by
  apply imp_okE (e := e137) n137
  intro x hx
  simp [q137] at hx

def e138 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdfe007f801fe) 64) 0x7f801fe007f801) 64) 0xfe007fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7f807f807f80) 64) 0x7f807f807f807f80) 64) 0x7f807f80ffff0000),7)
def q138 : List (Nat × Nat) := [e86]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n138 : okE q138 e138 = true := by decide +kernel
theorem claim138 : Imp e138.1 e138.2 := by
  apply imp_okE (e := e138) n138
  intro x hx
  simp only [q138, List.mem_cons, List.mem_nil_iff, or_false] at hx
  subst x
  exact claim86

def e139 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffde00f7803de00f) 64) 0x7803de00f7803de0) 64) 0xf7fffdffff7fffd) 64) 0xffff7fff7fff7fff) 64) 0x7fff780f780f780f) 64) 0x780f780f780f780f) 64) 0x780f780f7fff7fff) 64) 0x7fff7fffff0000ff),7)
def q139 : List (Nat × Nat) := [e91, e92]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n139 : okE q139 e139 = true := by decide +kernel
theorem claim139 : Imp e139.1 e139.2 := by
  apply imp_okE (e := e139) n139
  intro x hx
  simp only [q139, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact claim91
  · exact claim92

def e140 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff76731d9cc76 64) 0x731ffff7fffdd9cc) 64) 0x76731ffff76731d9) 64) 0xcc7fffdffff76731) 64) 0xd9cc7fff7fff7fff) 64) 0x464c7fff7fff464c) 64) 0x464c7fff7fff7fff) 64) 0x464c464c7fff7fff) 64) 0x464c464cf0f0f0f0),7)
def q140 : List (Nat × Nat) := [e94, e95, e96, e97]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n140 : okE q140 e140 = true := by decide +kernel
theorem claim140 : Imp e140.1 e140.2 := by
  apply imp_okE (e := e140) n140
  intro x hx
  simp only [q140, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact claim94
  · exact claim95
  · exact claim96
  · exact claim97

def e141 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff760cdd83376 64) 0xcdffff7fffdd833) 64) 0x760cdd8337fffdff) 64) 0xff760cdd8337fffd) 64) 0xffff7fff7fff7fff) 64) 0x46337fff7fff4633) 64) 0x4633463346334633) 64) 0x7fff7fff46334633) 64) 0x7fff7ffff0f00f0f),7)
def q141 : List (Nat × Nat) := [e101, e46]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n141 : okE q141 e141 = true := by decide +kernel
theorem claim141 : Imp e141.1 e141.2 := by
  apply imp_okE (e := e141) n141
  intro x hx
  simp only [q141, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact claim101
  · exact claim46

def e142 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff42 64) 0xcd10b347fffd0b34) 64) 0x7fffdffff42cd10b) 64) 0x3442cd1ffff7fffd) 64) 0xffff7fff72c772c7) 64) 0x72c772c77fff72c7) 64) 0x7fff7fff72c772c7) 64) 0x7fff7fff72c77fff) 64) 0x72c772c7aa55aa55),7)
def q142 : List (Nat × Nat) := [e89, e103, e74, e50]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n142 : okE q142 e142 = true := by decide +kernel
theorem claim142 : Imp e142.1 e142.2 := by
  apply imp_okE (e := e142) n142
  intro x hx
  simp only [q142, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact claim89
  · exact claim103
  · exact claim74
  · exact claim50

def e143 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff4cc2133087f 64) 0xffdffff4cc213308) 64) 0x7fffdffff7fffdff) 64) 0xff7fffd33087fffd) 64) 0xffff7fff4cfb4cfb) 64) 0x7fff7fff4cfb4cfb) 64) 0x7fff7fff4cfb4cfb) 64) 0x4cfb4cfb7fff4cfb) 64) 0x4cfb4cfba5a5a5a5),7)
def q143 : List (Nat × Nat) := [e75, e77, e81, e49, e58, e0, e1, e3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n143 : okE q143 e143 = true := by decide +kernel
theorem claim143 : Imp e143.1 e143.2 := by
  apply imp_okE (e := e143) n143
  intro x hx
  simp only [q143, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact claim75
  · exact claim77
  · exact claim81
  · exact claim49
  · exact claim58
  · exact claim0
  · exact claim1
  · exact claim3

def e144 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff2d26dffff2d 64) 0x26dffff2d26dffff) 64) 0x2d26dffff7fffcb4) 64) 0x9b7fffcb49b2d26c) 64) 0xb49b55687fff5568) 64) 0x7fff7fff55687fff) 64) 0x556855687fff5568) 64) 0x55687fff7fff5568) 64) 0x7fff7fff66aa66aa),7)
def q144 : List (Nat × Nat) := [e110, e34]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n144 : okE q144 e144 = true := by decide +kernel
theorem claim144 : Imp e144.1 e144.2 := by
  apply imp_okE (e := e144) n144
  intro x hx
  simp only [q144, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact claim110
  · exact claim34

def e145 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf5f03d7c0f5f07f 64) 0xffdffff3d7c1ffff) 64) 0x3d7c1ffff7fffdff) 64) 0xff3d7c0f5f03d7c0) 64) 0xf5f00d707fff7fff) 64) 0x7fff7fff0d707fff) 64) 0xd707fff7fff7fff) 64) 0x7fff7fff0d700d70) 64) 0xd700d7055aaff00),7)
def q145 : List (Nat × Nat) := [e26, e69, e84, e48]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n145 : okE q145 e145 = true := by decide +kernel
theorem claim145 : Imp e145.1 e145.2 := by
  apply imp_okE (e := e145) n145
  intro x hx
  simp only [q145, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact claim26
  · exact claim69
  · exact claim84
  · exact claim48

def e146 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xeb3b3aceceb3b7f 64) 0xffceb3b7fffceb3b) 64) 0x7fffdffff3aceceb) 64) 0x3b7fffceb3b3acec) 64) 0xeb3b0ac87fff7fff) 64) 0x7fff0ac87fff0ac8) 64) 0x7fff7fff0ac80ac8) 64) 0x7fff7fff7fff0ac8) 64) 0x7fff7fff5555aaaa),7)
def q146 : List (Nat × Nat) := [e53, e56, e59, e62, e63, e65, e41, e43, e4, e8, e11, e12, e13, e20, e22]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n146 : okE q146 e146 = true := by decide +kernel
theorem claim146 : Imp e146.1 e146.2 := by
  apply imp_okE (e := e146) n146
  intro x hx
  simp only [q146, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact claim53
  · exact claim56
  · exact claim59
  · exact claim62
  · exact claim63
  · exact claim65
  · exact claim41
  · exact claim43
  · exact claim4
  · exact claim8
  · exact claim11
  · exact claim12
  · exact claim13
  · exact claim20
  · exact claim22

def e147 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xea953aa54ea957f 64) 0xffcea957fffcea95) 64) 0x7fffdffff7fffcea) 64) 0x957fffcea957fffc) 64) 0xea950aea7fff7fff) 64) 0x7fff0aea7fff0aea) 64) 0x7fff0aea7fff0aea) 64) 0xaea7fff0aea7fff) 64) 0xaea7fff55556666),7)
def q147 : List (Nat × Nat) := [e56, e60, e65, e42, e5, e6, e7, e8, e11, e12, e13, e17, e18, e20]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n147 : okE q147 e147 = true := by decide +kernel
theorem claim147 : Imp e147.1 e147.2 := by
  apply imp_okE (e := e147) n147
  intro x hx
  simp only [q147, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact claim56
  · exact claim60
  · exact claim65
  · exact claim42
  · exact claim5
  · exact claim6
  · exact claim7
  · exact claim8
  · exact claim11
  · exact claim12
  · exact claim13
  · exact claim17
  · exact claim18
  · exact claim20

def e148 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffc67ae19 64) 0xeb9ffff7fffc67ae) 64) 0x19eb867ae7fffc67) 64) 0xae19eb867ae7fffc) 64) 0x67ae662266227fff) 64) 0x7fff662266227fff) 64) 0x7fff7fff7fff6622) 64) 0x7fff66227fff7fff) 64) 0x7fff66223c3ccccc),7)
def q148 : List (Nat × Nat) := [e86, e27, e28, e29]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n148 : okE q148 e148 = true := by decide +kernel
theorem claim148 : Imp e148.1 e148.2 := by
  apply imp_okE (e := e148) n148
  intro x hx
  simp only [q148, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact claim86
  · exact claim27
  · exact claim28
  · exact claim29

def e149 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff17fc1ffff7f 64) 0xffc5ff017fc05ff0) 64) 0x17fc1ffff7fffdff) 64) 0xff17fc05ff017fc0) 64) 0x5ff0587058707fff) 64) 0x58707fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff58705870) 64) 0x5870587033ccff00),7)
def q149 : List (Nat × Nat) := [e112, e26, e35, e69]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n149 : okE q149 e149 = true := by decide +kernel
theorem claim149 : Imp e149.1 e149.2 := by
  apply imp_okE (e := e149) n149
  intro x hx
  simp only [q149, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact claim112
  · exact claim26
  · exact claim35
  · exact claim69

def e150 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff12955ffff7f 64) 0xffdffff12955ffff) 64) 0x12955ffff12955ff) 64) 0xff7fffc4a557fffc) 64) 0x4a555d5a5d5a7fff) 64) 0x5d5a5d5a7fff5d5a) 64) 0x7fff5d5a5d5a7fff) 64) 0x5d5a7fff5d5a7fff) 64) 0x5d5a7fff33663366),7)
def q150 : List (Nat × Nat) := [e113, e37]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n150 : okE q150 e150 = true := by decide +kernel
theorem claim150 : Imp e150.1 e150.2 := by
  apply imp_okE (e := e150) n150
  intro x hx
  simp only [q150, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact claim113
  · exact claim37

def e151 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x41bf106fc41bf7f 64) 0xffc41bf7fffc41bf) 64) 0x7fffdffff7fffc41) 64) 0xbf7fffc41bf7fffc) 64) 0x41bf0aea0aea7fff) 64) 0xaea0aea0aea0aea) 64) 0xaea7fff7fff0aea) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff1111eeee),7)
def q151 : List (Nat × Nat) := [e56, e65, e67, e8, e9, e10, e11, e12, e13, e16, e19, e20, e24, e44]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n151 : okE q151 e151 = true := by decide +kernel
theorem claim151 : Imp e151.1 e151.2 := by
  apply imp_okE (e := e151) n151
  intro x hx
  simp only [q151, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact claim56
  · exact claim65
  · exact claim67
  · exact claim8
  · exact claim9
  · exact claim10
  · exact claim11
  · exact claim12
  · exact claim13
  · exact claim16
  · exact claim19
  · exact claim20
  · exact claim24
  · exact claim44

def e152 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x39f07fffdffff7f 64) 0xffdffff7fffc39f0) 64) 0xe7c1ffff7fffdff) 64) 0xff0e7c039f00e7c0) 64) 0x39f03e703e703e70) 64) 0x7fff7fff7fff3e70) 64) 0x3e707fff7fff7fff) 64) 0x7fff7fff3e703e70) 64) 0x3e703e700ff0ff00),7)
def q152 : List (Nat × Nat) := [e26, e32]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n152 : okE q152 e152 = true := by decide +kernel
theorem claim152 : Imp e152.1 e152.2 := by
  apply imp_okE (e := e152) n152
  intro x hx
  simp only [q152, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact claim26
  · exact claim32

def e153 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x383c7fffdffff7f 64) 0xffdffff7fffc383c) 64) 0xe0f0383c7fffdff) 64) 0xff7fffdffff0e0f0) 64) 0x383c3e3c3e3c3e3c) 64) 0x7fff7fff7fff3e3c) 64) 0x3e3c3e3c3e3c3e3c) 64) 0x7fff7fff7fff7fff) 64) 0x3e3c3e3c0ff00ff0),7)
def q153 : List (Nat × Nat) := [e90, e104, e72, e61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n153 : okE q153 e153 = true := by decide +kernel
theorem claim153 : Imp e153.1 e153.2 := by
  apply imp_okE (e := e153) n153
  intro x hx
  simp only [q153, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact claim90
  · exact claim104
  · exact claim72
  · exact claim61

def e154 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x27cc7fffdffff7f 64) 0xffc27cc09f31ffff) 64) 0x7fffdffff09f3027) 64) 0xcc7fffdffff09f30) 64) 0x27cc39cc39cc39cc) 64) 0x7fff39cc39cc7fff) 64) 0x7fff7fff7fff7fff) 64) 0x39cc39cc7fff7fff) 64) 0x39cc39cc0f0ff0f0),7)
def q154 : List (Nat × Nat) := [e105, e114, e73, e68]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n154 : okE q154 e154 = true := by decide +kernel
theorem claim154 : Imp e154.1 e154.2 := by
  apply imp_okE (e := e154) n154
  intro x hx
  simp only [q154, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact claim105
  · exact claim114
  · exact claim73
  · exact claim68

def e155 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x23ff08ffc23ff7f 64) 0xffc23ff08ffc23ff) 64) 0x7fffdffff08ffc23) 64) 0xff7fffdffff08ffc) 64) 0x23ff08cc08cc08cc) 64) 0x7fff08cc08cc08cc) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff0505fafa),7)
def q155 : List (Nat × Nat) := [e81, e53, e65, e68, e4, e8, e13, e14, e15, e16, e20, e25, e45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n155 : okE q155 e155 = true := by decide +kernel
theorem claim155 : Imp e155.1 e155.2 := by
  apply imp_okE (e := e155) n155
  intro x hx
  simp only [q155, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact claim81
  · exact claim53
  · exact claim65
  · exact claim68
  · exact claim4
  · exact claim8
  · exact claim13
  · exact claim14
  · exact claim15
  · exact claim16
  · exact claim20
  · exact claim25
  · exact claim45

def e156 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ff007fc01ff00 64) 0x7fc01ff007fc01ff) 64) 0x7fdffff7fffdff) 64) 0xff7fffdffff7fffd) 64) 0xffff007f007f007f) 64) 0x7f007f007f007f) 64) 0x7f7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff0000ffff),7)
def q156 : List (Nat × Nat) := [e115]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n156 : okE q156 e156 = true := by decide +kernel
theorem claim156 : Imp e156.1 e156.2 := by
  apply imp_okE (e := e156) n156
  intro x hx
  simp only [q156, List.mem_cons, List.mem_nil_iff, or_false] at hx
  subst x
  exact claim115

def e157 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1999d66675ffff7f 64) 0xffd999d66675ffff) 64) 0x7fffd999d66675ff) 64) 0xff66675999d66675) 64) 0xffff7fff7fff1991) 64) 0x19917fff7fff1991) 64) 0x19917fff7fff1991) 64) 0x19917fff7fff7fff) 64) 0x19917fffc3c3c3c3),8)
def q157 : List (Nat × Nat) := [e88, e97, e107, e30, e34, e35, e37, e79, e54, e57]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n157 : okE q157 e157 = true := by decide +kernel
theorem claim157 : Imp e157.1 e157.2 := by
  apply imp_okE (e := e157) n157
  intro x hx
  simp only [q157, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact claim88
  · exact claim97
  · exact claim107
  · exact claim30
  · exact claim34
  · exact claim35
  · exact claim37
  · exact claim79
  · exact claim54
  · exact claim57

def e158 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff3d369ffff7f 64) 0xffcf4da3d368f4da) 64) 0x3d369ffff7fffdff) 64) 0xff3d368f4da3d368) 64) 0xf4da58707fff7fff) 64) 0x7fff7fff58707fff) 64) 0x587058707fff7fff) 64) 0x58707fff7fff5870) 64) 0x7fff587077887788),8)
def q158 : List (Nat × Nat) := [e93, e110, e26, e32, e34, e82, e47]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n158 : okE q158 e158 = true := by decide +kernel
theorem claim158 : Imp e158.1 e158.2 := by
  apply imp_okE (e := e158) n158
  intro x hx
  simp only [q158, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact claim93
  · exact claim110
  · exact claim26
  · exact claim32
  · exact claim34
  · exact claim82
  · exact claim47

def e159 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xff303fcc0ff307f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff3fcc0ff) 64) 0x303fcc0ff303fcc0) 64) 0xff300fc07fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff0fc00fc0) 64) 0x7fff7fff0fc00fc0) 64) 0xfc00fc055ffaa00),8)
def q159 : List (Nat × Nat) := [e89, e26, e27, e69, e84, e63]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n159 : okE q159 e159 = true := by decide +kernel
theorem claim159 : Imp e159.1 e159.2 := by
  apply imp_okE (e := e159) n159
  intro x hx
  simp only [q159, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact claim89
  · exact claim26
  · exact claim27
  · exact claim69
  · exact claim84
  · exact claim63

def e160 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf4cb3d32cf4cb7f 64) 0xffdffff3d32dffff) 64) 0x3d32cf4cb7fffdff) 64) 0xff7fffcf4cb3d32c) 64) 0xf4cb0d387fff7fff) 64) 0x7fff7fff0d387fff) 64) 0xd380d387fff7fff) 64) 0xd380d387fff0d38) 64) 0x7fff7fff55aa55aa),8)
def q160 : List (Nat × Nat) := [e94, e110, e70, e85, e34, e40, e55, e64]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n160 : okE q160 e160 = true := by decide +kernel
theorem claim160 : Imp e160.1 e160.2 := by
  apply imp_okE (e := e160) n160
  intro x hx
  simp only [q160, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact claim94
  · exact claim110
  · exact claim70
  · exact claim85
  · exact claim34
  · exact claim40
  · exact claim55
  · exact claim64

def e161 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xecc73b31cecc77f 64) 0xffcecc77fffdffff) 64) 0x3b31cecc77fffdff) 64) 0xff3b31dffff3b31c) 64) 0xecc70b347fff7fff) 64) 0x7fff0b347fff7fff) 64) 0xb340b347fff7fff) 64) 0xb340b340b347fff) 64) 0x7fff7fff555a555a),8)
def q161 : List (Nat × Nat) := [e94, e34, e40, e76]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n161 : okE q161 e161 = true := by decide +kernel
theorem claim161 : Imp e161.1 e161.2 := by
  apply imp_okE (e := e161) n161
  intro x hx
  simp only [q161, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact claim94
  · exact claim34
  · exact claim40
  · exact claim76

def e162 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xeacb3ab2ceacb7f 64) 0xffceacb7fffceacb) 64) 0x7fffceacb7fffdff) 64) 0xff7fffceacb3ab2c) 64) 0xeacb0ab87fff7fff) 64) 0x7fff0ab87fff0ab8) 64) 0x7fff0ab87fff7fff) 64) 0xab80ab87fff0ab8) 64) 0x7fff7fff555555aa),8)
def q162 : List (Nat × Nat) := [e70, e85, e51, e65, e40]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n162 : okE q162 e162 = true := by decide +kernel
theorem claim162 : Imp e162.1 e162.2 := by
  apply imp_okE (e := e162) n162
  intro x hx
  simp only [q162, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact claim70
  · exact claim85
  · exact claim51
  · exact claim65
  · exact claim40

def e163 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff17e81ffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffc5fa07fffc5f) 64) 0xa017e805fa017e80) 64) 0x5fa05fa05fa07fff) 64) 0x5fa07fff7fff7fff) 64) 0x7fff7fff7fff5fa0) 64) 0x7fff5fa05fa05fa0) 64) 0x5fa05fa033ffcc00),8)
def q163 : List (Nat × Nat) := [e117]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n163 : okE q163 e163 = true := by decide +kernel
theorem claim163 : Imp e163.1 e163.2 := by
  apply imp_okE (e := e163) n163
  intro x hx
  simp only [q163, List.mem_cons, List.mem_nil_iff, or_false] at hx
  subst x
  exact claim117

def e164 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff17eb9ffff7f 64) 0xffc5fae17eb85fae) 64) 0x17eb85fae7fffc5f) 64) 0xae17eb85fae7fffc) 64) 0x5fae582258227fff) 64) 0x58227fff7fff7fff) 64) 0x7fff7fff7fff5822) 64) 0x7fff58227fff7fff) 64) 0x7fff582233cccccc),8)
def q164 : List (Nat × Nat) := [e117]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n164 : okE q164 e164 = true := by decide +kernel
theorem claim164 : Imp e164.1 e164.2 := by
  apply imp_okE (e := e164) n164
  intro x hx
  simp only [q164, List.mem_cons, List.mem_nil_iff, or_false] at hx
  subst x
  exact claim117

def e165 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff17979ffff7f 64) 0xffc5e5e179785e5e) 64) 0x17979ffff17979ff) 64) 0xff179785e5e7fffc) 64) 0x5e5e585258527fff) 64) 0x58527fff7fff7fff) 64) 0x7fff585258527fff) 64) 0x58527fff7fff7fff) 64) 0x7fff585233cc33cc),8)
def q165 : List (Nat × Nat) := [e95, e113, e71, e82, e47, e66, e37]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n165 : okE q165 e165 = true := by decide +kernel
theorem claim165 : Imp e165.1 e165.2 := by
  apply imp_okE (e := e165) n165
  intro x hx
  simp only [q165, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact claim95
  · exact claim113
  · exact claim71
  · exact claim82
  · exact claim47
  · exact claim66
  · exact claim37

def e166 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff10179ffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffdffff10179ff) 64) 0xff10178405e7fffc) 64) 0x405e5fd25fd27fff) 64) 0x5fd25fd25fd25fd2) 64) 0x5fd25fd25fd27fff) 64) 0x5fd27fff7fff7fff) 64) 0x7fff5fd2333333cc),8)
def q166 : List (Nat × Nat) := [e113, e71, e52, e67, e37]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n166 : okE q166 e166 = true := by decide +kernel
theorem claim166 : Imp e166.1 e166.2 := by
  apply imp_okE (e := e166) n166
  intro x hx
  simp only [q166, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact claim113
  · exact claim71
  · exact claim52
  · exact claim67
  · exact claim37

def e167 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3c0f0f03c3c0f7f 64) 0xffdffff7fffdffff) 64) 0xf03c3c0f7fffdff) 64) 0xff7fffdffff0f03c) 64) 0x3c0f0f3c0f3c0f3c) 64) 0x7fff7fff7fff7fff) 64) 0xf3c0f3c0f3c0f3c) 64) 0xf3c0f3c7fff7fff) 64) 0x7fff7fff05fa05fa),8)
def q167 : List (Nat × Nat) := [e94, e34, e40, e85]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n167 : okE q167 e167 = true := by decide +kernel
theorem claim167 : Imp e167.1 e167.2 := by
  apply imp_okE (e := e167) n167
  intro x hx
  simp only [q167, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact claim94
  · exact claim34
  · exact claim40
  · exact claim85

def e168 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1e1e07879ffff7f 64) 0xffdffff7fffc1e1e) 64) 0x78781e1e07879ff) 64) 0xff7fffdffff7fffc) 64) 0x1e1e1e1e1e1e1e1e) 64) 0x1e1e7fff7fff7fff) 64) 0x7fff1e1e1e1e1e1e) 64) 0x1e1e7fff7fff7fff) 64) 0x7fff1e1e03fc03fc),8)
def q168 : List (Nat × Nat) := [e95, e104, e107, e113, e28, e30, e37]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n168 : okE q168 e168 = true := by decide +kernel
theorem claim168 : Imp e168.1 e168.2 := by
  apply imp_okE (e := e168) n168
  intro x hx
  simp only [q168, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact claim95
  · exact claim104
  · exact claim107
  · exact claim113
  · exact claim28
  · exact claim30
  · exact claim37

def e169 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1e3c078f01e3c07 64) 0x8f1ffff7fffdffff) 64) 0x7fffc1e3c7fffdff) 64) 0xff7fffdffff078f0) 64) 0x1e3c07bc07bc07bc) 64) 0x7bc7fff7fff7fff) 64) 0x7fff07bc07bc07bc) 64) 0x7fff7fff7fff7fff) 64) 0x7bc07bc00ff0ff0),8)
def q169 : List (Nat × Nat) := [e90, e99, e101, e115, e28, e35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n169 : okE q169 e169 = true := by decide +kernel
theorem claim169 : Imp e169.1 e169.2 := by
  apply imp_okE (e := e169) n169
  intro x hx
  simp only [q169, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact claim90
  · exact claim99
  · exact claim101
  · exact claim115
  · exact claim28
  · exact claim35

def e170 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbfb02fec0bfb02 64) 0xfec0bfb7fffc0bfb) 64) 0x7fffdffff7fffdff) 64) 0xff7fffc0bfb02fec) 64) 0xbfb02f802f802f8) 64) 0x2f802f87fff02f8) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff02f8) 64) 0x7fff7fff0055ffaa),8)
def q170 : List (Nat × Nat) := [e115, e80, e65]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n170 : okE q170 e170 = true := by decide +kernel
theorem claim170 : Imp e170.1 e170.2 := by
  apply imp_okE (e := e170) n170
  intro x hx
  simp only [q170, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact claim115
  · exact claim80
  · exact claim65

def e171 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fc01ff007fc01 64) 0xff007fc01ff1ffff) 64) 0x7fffdffff7fffdff) 64) 0xff7fffdffff01ff0) 64) 0x7fc01fc01fc01fc) 64) 0x1fc01fc01fc7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x1fc01fc000ffff0),8)
def q171 : List (Nat × Nat) := [e99, e115, e73, e35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n171 : okE q171 e171 = true := by decide +kernel
theorem claim171 : Imp e171.1 e171.2 := by
  apply imp_okE (e := e171) n171
  intro x hx
  simp only [q171, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact claim99
  · exact claim115
  · exact claim73
  · exact claim35

def e172 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff3aca9ffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffceb2a3aca8eb) 64) 0x2a3aca8eb2a3aca8) 64) 0xeb2a5f807fff7fff) 64) 0x7fff5f807fff5f80) 64) 0x7fff7fff5f805f80) 64) 0x7fff5f807fff5f80) 64) 0x7fff5f8077778888),9)
def q172 : List (Nat × Nat) := [e86, e111, e26, e27, e28, e29, e31, e40]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n172 : okE q172 e172 = true := by decide +kernel
theorem claim172 : Imp e172.1 e172.2 := by
  apply imp_okE (e := e172) n172
  intro x hx
  simp only [q172, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact claim86
  · exact claim111
  · exact claim26
  · exact claim27
  · exact claim28
  · exact claim29
  · exact claim31
  · exact claim40

def e173 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff2aeb9ffff2a 64) 0xeb9ffff2aeb9ffff) 64) 0x2aeb8abae7fffcab) 64) 0xae2aeb8abae7fffc) 64) 0xabae55227fff5522) 64) 0x7fff55227fff5522) 64) 0x7fff7fff7fff5522) 64) 0x7fff55227fff7fff) 64) 0x7fff55226666cccc),9)
def q173 : List (Nat × Nat) := [e86, e102, e111, e27, e28, e29, e38, e40, e83]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n173 : okE q173 e173 = true := by decide +kernel
theorem claim173 : Imp e173.1 e173.2 := by
  apply imp_okE (e := e173) n173
  intro x hx
  simp only [q173, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact claim86
  · exact claim102
  · exact claim111
  · exact claim27
  · exact claim28
  · exact claim29
  · exact claim38
  · exact claim40
  · exact claim83

def e174 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff106b9ffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffc41ae7fffc41) 64) 0xae106b841ae7fffc) 64) 0x41ae5fa25fa27fff) 64) 0x5fa25fa25fa25fa2) 64) 0x5fa27fff7fff5fa2) 64) 0x7fff5fa27fff7fff) 64) 0x7fff5fa23333cccc),9)
def q174 : List (Nat × Nat) := [e117, e86, e96, e111]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n174 : okE q174 e174 = true := by decide +kernel
theorem claim174 : Imp e174.1 e174.2 := by
  apply imp_okE (e := e174) n174
  intro x hx
  simp only [q174, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact claim117
  · exact claim86
  · exact claim96
  · exact claim111

def e175 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ee007b9ffff7f 64) 0xffc01ee007b9ffff) 64) 0x7fffdffff7fffc01) 64) 0xee7fffdffff7fffc) 64) 0x1ee19ee19ee19ee) 64) 0x19ee19ee19ee19ee) 64) 0x19ee7fff7fff7fff) 64) 0x7fff19ee7fff7fff) 64) 0x7fff19ee0303fcfc),9)
def q175 : List (Nat × Nat) := [e96, e105, e36, e39, e79]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n175 : okE q175 e175 = true := by decide +kernel
theorem claim175 : Imp e175.1 e175.2 := by
  apply imp_okE (e := e175) n175
  intro x hx
  simp only [q175, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact claim96
  · exact claim105
  · exact claim36
  · exact claim39
  · exact claim79

def e176 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ff007fc01ff007 64) 0xfc1ffff7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff07fc01ff007fc0) 64) 0x1ff007f007f007f0) 64) 0x7f07fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff7fff07f007f0) 64) 0x7f007f000ffff00),9)
def q176 : List (Nat × Nat) := [e116, e99, e112, e115, e26, e35, e69, e80, e84]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n176 : okE q176 e176 = true := by decide +kernel
theorem claim176 : Imp e176.1 e176.2 := by
  apply imp_okE (e := e176) n176
  intro x hx
  simp only [q176, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact claim116
  · exact claim99
  · exact claim112
  · exact claim115
  · exact claim26
  · exact claim35
  · exact claim69
  · exact claim80
  · exact claim84

def e177 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ecb07b2c1ecb07 64) 0xb2dffff7fffdffff) 64) 0x7fffc1ecb7fffdff) 64) 0xff7fffc1ecb07b2c) 64) 0x1ecb07b807b807b8) 64) 0x7b87fff7fff7fff) 64) 0x7fff07b87fff7fff) 64) 0x7b807b87fff07b8) 64) 0x7fff7fff00ff55aa),9)
def q177 : List (Nat × Nat) := [e108, e115, e70, e80, e85, e38, e40]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n177 : okE q177 e177 = true := by decide +kernel
theorem claim177 : Imp e177.1 e177.2 := by
  apply imp_okE (e := e177) n177
  intro x hx
  simp only [q177, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact claim108
  · exact claim115
  · exact claim70
  · exact claim80
  · exact claim85
  · exact claim38
  · exact claim40

def e178 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1e5e079781e5e07 64) 0x979ffff7fffdffff) 64) 0x7fffdffff07979ff) 64) 0xff079781e5e7fffc) 64) 0x1e5e07d207d207d2) 64) 0x7d27fff7fff7fff) 64) 0x7fff07d207d27fff) 64) 0x7d27fff7fff7fff) 64) 0x7fff07d200ff33cc),9)
def q178 : List (Nat × Nat) := [e116, e113, e115, e71, e78, e37]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n178 : okE q178 e178 = true := by decide +kernel
theorem claim178 : Imp e178.1 e178.2 := by
  apply imp_okE (e := e178) n178
  intro x hx
  simp only [q178, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact claim116
  · exact claim113
  · exact claim115
  · exact claim71
  · exact claim78
  · exact claim37

def e179 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1e0f0783c1e0f07 64) 0x83dffff7fffdffff) 64) 0x7fffc1e0f0783c1e) 64) 0xf7fffdffff7fffd) 64) 0xffff078f078f078f) 64) 0x78f7fff7fff7fff) 64) 0x7fff078f078f078f) 64) 0x78f078f7fff7fff) 64) 0x7fff7fff00ff00ff),9)
def q179 : List (Nat × Nat) := [e117, e91, e100, e101, e106, e107, e108, e109, e113, e114, e115, e29, e30, e31, e33, e36, e37, e38, e39, e40, e78, e85]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n179 : okE q179 e179 = true := by decide +kernel
theorem claim179 : Imp e179.1 e179.2 := by
  apply imp_okE (e := e179) n179
  intro x hx
  simp only [q179, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact claim117
  · exact claim91
  · exact claim100
  · exact claim101
  · exact claim106
  · exact claim107
  · exact claim108
  · exact claim109
  · exact claim113
  · exact claim114
  · exact claim115
  · exact claim29
  · exact claim30
  · exact claim31
  · exact claim33
  · exact claim36
  · exact claim37
  · exact claim38
  · exact claim39
  · exact claim40
  · exact claim78
  · exact claim85

def e180 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fe007f801fe00 64) 0x7f9ffff7fffdffff) 64) 0x7fffdffff7fffdff) 64) 0xff007f801fe7fffc) 64) 0x1fe07f207f207f2) 64) 0x7f207f207f207f2) 64) 0x7f27fff7fff7fff) 64) 0x7fff7fff7fff7fff) 64) 0x7fff07f20033ffcc),9)
def q180 : List (Nat × Nat) := [e116, e115]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n180 : okE q180 e180 = true := by decide +kernel
theorem claim180 : Imp e180.1 e180.2 := by
  apply imp_okE (e := e180) n180
  intro x hx
  simp only [q180, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact claim116
  · exact claim115

def e181 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff106b9ffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffc41ae7fffc41) 64) 0xae106b841ae7fffc) 64) 0x41ae5fa25fa27fff) 64) 0x5fa25fa25fa25fa2) 64) 0x5fa27fff7fff5fa2) 64) 0x7fff5fa27fff7fff) 64) 0x7fff5fa23333cccc),10)
def q181 : List (Nat × Nat) := [e117, e86, e96, e111]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n181 : okE q181 e181 = true := by decide +kernel
theorem claim181 : Imp e181.1 e181.2 := by
  apply imp_okE (e := e181) n181
  intro x hx
  simp only [q181, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact claim117
  · exact claim86
  · exact claim96
  · exact claim111

def e182 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7f 64) 0xffde00078001e000) 64) 0x78001e00078001e0) 64) 0x78001e00078001) 64) 0xe0007fff7fff7fff) 64) 0x7fff780078007800) 64) 0x7800780078007800) 64) 0x7800780078007800) 64) 0x78007800ff000000),8)
def q182 : List (Nat × Nat) := [e138]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n182 : okE q182 e182 = true := by decide +kernel
theorem claim182 : Imp e182.1 e182.2 := by
  apply imp_okE (e := e182) n182
  intro x hx
  simp only [q182, List.mem_cons, List.mem_nil_iff, or_false] at hx
  subst x
  exact claim138

def e183 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff70701c1c070 64) 0x701c1c070701c1c0) 64) 0x70701ffff70701c1) 64) 0xc070701c1c070701) 64) 0xc1c07fff7fff7fff) 64) 0x4040404040404040) 64) 0x40407fff7fff7fff) 64) 0x4040404040404040) 64) 0x40404040f000f000),8)
def q183 : List (Nat × Nat) := [e140]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n183 : okE q183 e183 = true := by decide +kernel
theorem claim183 : Imp e183.1 e183.2 := by
  apply imp_okE (e := e183) n183
  intro x hx
  simp only [q183, List.mem_cons, List.mem_nil_iff, or_false] at hx
  subst x
  exact claim140

def e184 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1be007fffdbe006f 64) 0x801be006f801be00) 64) 0x6f801be006f801be) 64) 0x6f801be006f801) 64) 0xbe007fff7fff2000) 64) 0x7fff7fff7fff7fff) 64) 0x7fff200020002000) 64) 0x2000200020002000) 64) 0x20002000cccc0000),8)
def q184 : List (Nat × Nat) := [e138]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n184 : okE q184 e184 = true := by decide +kernel
theorem claim184 : Imp e184.1 e184.2 := by
  apply imp_okE (e := e184) n184
  intro x hx
  simp only [q184, List.mem_cons, List.mem_nil_iff, or_false] at hx
  subst x
  exact claim138

def e185 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a1a07fffda1a068 64) 0x681a1a068681a1a0) 64) 0x68681a1a07fffda1) 64) 0xa068681a1a068681) 64) 0xa1a07fff7fff2020) 64) 0x7fff202020202020) 64) 0x20207fff7fff2020) 64) 0x7fff202020202020) 64) 0x20202020cc00cc00),8)
def q185 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n185 : okE q185 e185 = true := by decide +kernel
theorem claim185 : Imp e185.1 e185.2 := by
  apply imp_okE (e := e185) n185
  intro x hx
  simp [q185] at hx

def e186 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff45 64) 0x1ffff45001ffff) 64) 0x4500114004500114) 64) 0x45001140045001) 64) 0x14007fff75007500) 64) 0x75007fff75007fff) 64) 0x7500750075007500) 64) 0x7500750075007500) 64) 0x75007500aaaa0000),8)
def q186 : List (Nat × Nat) := [e138]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n186 : okE q186 e186 = true := by decide +kernel
theorem claim186 : Imp e186.1 e186.2 := by
  apply imp_okE (e := e186) n186
  intro x hx
  simp only [q186, List.mem_cons, List.mem_nil_iff, or_false] at hx
  subst x
  exact claim138

def e187 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1152a7fffd152a45 64) 0x4a9152a454a9152a) 64) 0x454a9152a454a915) 64) 0x2a454a9152a454a9) 64) 0x152a7fff20002000) 64) 0x20007fff20007fff) 64) 0x20007fff20002000) 64) 0x7fff20007fff2000) 64) 0x7fff200088888888),8)
def q187 : List (Nat × Nat) := [e116]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n187 : okE q187 e187 = true := by decide +kernel
theorem claim187 : Imp e187.1 e187.2 := by
  apply imp_okE (e := e187) n187
  intro x hx
  simp only [q187, List.mem_cons, List.mem_nil_iff, or_false] at hx
  subst x
  exact claim116

def e188 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe0c038300e0c07f 64) 0xffce0c038300e0c0) 64) 0x38300e0c07fffdff) 64) 0xff38300e0c038300) 64) 0xe0c008307fff7fff) 64) 0x7fff083008300830) 64) 0x83008307fff7fff) 64) 0x830083008300830) 64) 0x830083055005500),8)
def q188 : List (Nat × Nat) := [e160]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n188 : okE q188 e188 = true := by decide +kernel
theorem claim188 : Imp e188.1 e188.2 := by
  apply imp_okE (e := e188) n188
  intro x hx
  simp only [q188, List.mem_cons, List.mem_nil_iff, or_false] at hx
  subst x
  exact claim160

def e189 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff10100404010 64) 0x101ffff7fffc4040) 64) 0x10101ffff1010040) 64) 0x407fffdffff10100) 64) 0x4040464c464c7fff) 64) 0x464c464c464c464c) 64) 0x464c464c464c7fff) 64) 0x464c464c464c464c) 64) 0x464c464c30303030),8)
def q189 : List (Nat × Nat) := [e140]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n189 : okE q189 e189 = true := by decide +kernel
theorem claim189 : Imp e189.1 e189.2 := by
  apply imp_okE (e := e189) n189
  intro x hx
  simp only [q189, List.mem_cons, List.mem_nil_iff, or_false] at hx
  subst x
  exact claim140

def e190 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc8c432310c8c432 64) 0x310c8c47fffcc8c4) 64) 0x32310c8c432310c8) 64) 0xc432311ffff32310) 64) 0xc8c402047fff7fff) 64) 0x20402047fff0204) 64) 0x20402047fff7fff) 64) 0x204020402047fff) 64) 0x204020450505050),9)
def q190 : List (Nat × Nat) := [e161, e140, e131, e94, e95, e96, e97, e99, e100, e111, e125, e32, e33, e34, e35, e36]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n190 : okE q190 e190 = true := by decide +kernel
theorem claim190 : Imp e190.1 e190.2 := by
  apply imp_okE (e := e190) n190
  intro x hx
  simp only [q190, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact claim161
  · exact claim140
  · exact claim131
  · exact claim94
  · exact claim95
  · exact claim96
  · exact claim97
  · exact claim99
  · exact claim100
  · exact claim111
  · exact claim125
  · exact claim32
  · exact claim33
  · exact claim34
  · exact claim35
  · exact claim36

def e191 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff10141ffff7f 64) 0xffc4050101404050) 64) 0x10141ffff10141ff) 64) 0xff10140405010140) 64) 0x4050585058507fff) 64) 0x5850585058505850) 64) 0x5850585058507fff) 64) 0x58507fff58505850) 64) 0x5850585033003300),9)
def q191 : List (Nat × Nat) := [e158, e165, e166, e149, e150, e133, e136, e93, e95, e97, e98, e110, e112, e113, e118, e126, e26, e32, e34, e35, e37, e69, e71, e72, e73, e82]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n191 : okE q191 e191 = true := by decide +kernel
theorem claim191 : Imp e191.1 e191.2 := by
  apply imp_okE (e := e191) n191
  intro x hx
  simp only [q191, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact claim158
  · exact claim165
  · exact claim166
  · exact claim149
  · exact claim150
  · exact claim133
  · exact claim136
  · exact claim93
  · exact claim95
  · exact claim97
  · exact claim98
  · exact claim110
  · exact claim112
  · exact claim113
  · exact claim118
  · exact claim126
  · exact claim26
  · exact claim32
  · exact claim34
  · exact claim35
  · exact claim37
  · exact claim69
  · exact claim71
  · exact claim72
  · exact claim73
  · exact claim82

def e192 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff00045ffff00 64) 0x45ffff00045ffff) 64) 0x45ffff0004400) 64) 0x117fffc001100044) 64) 0x11554855485548) 64) 0x5548554855485548) 64) 0x5548554855485548) 64) 0x55487fff55485548) 64) 0x55487fff22222222),9)
def q192 : List (Nat × Nat) := [e144, e150, e134, e136, e97, e98, e110, e112, e113, e123, e124, e34, e35, e37, e80, e83]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n192 : okE q192 e192 = true := by decide +kernel
theorem claim192 : Imp e192.1 e192.2 := by
  apply imp_okE (e := e192) n192
  intro x hx
  simp only [q192, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact claim144
  · exact claim150
  · exact claim134
  · exact claim136
  · exact claim97
  · exact claim98
  · exact claim110
  · exact claim112
  · exact claim113
  · exact claim123
  · exact claim124
  · exact claim34
  · exact claim35
  · exact claim37
  · exact claim80
  · exact claim83

def e193 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40401010040407f 64) 0xffc40407fffc4040) 64) 0x7fffc404010101ff) 64) 0xff10101ffff10101) 64) 0xffff0a950a957fff) 64) 0xa950a950a950a95) 64) 0xa950a950a957fff) 64) 0xa950a950a950a95) 64) 0xa950a9511111111),9)
def q193 : List (Nat × Nat) := [e131, e136, e93, e97, e98, e109, e110, e111, e112, e113, e120, e26, e31, e32, e33, e34]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n193 : okE q193 e193 = true := by decide +kernel
theorem claim193 : Imp e193.1 e193.2 := by
  apply imp_okE (e := e193) n193
  intro x hx
  simp only [q193, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact claim131
  · exact claim136
  · exact claim93
  · exact claim97
  · exact claim98
  · exact claim109
  · exact claim110
  · exact claim111
  · exact claim112
  · exact claim113
  · exact claim120
  · exact claim26
  · exact claim31
  · exact claim32
  · exact claim33
  · exact claim34

def e194 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1998c66631998c66 64) 0x631998c66631998c) 64) 0x66631998c6663199) 64) 0x8c66631998c66631) 64) 0x998c7fff7fff0000) 64) 0x7fff7fff0000) 64) 0x7fff7fff0000) 64) 0x7fff7fff) 64) 0xc0c0c0c0),10)
def q194 : List (Nat × Nat) := [e157, e140, e116, e127, e86, e88, e92, e94, e95, e96, e97, e99, e100, e102, e103, e104, e105, e106, e107]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n194 : okE q194 e194 = true := by decide +kernel
theorem claim194 : Imp e194.1 e194.2 := by
  apply imp_okE (e := e194) n194
  intro x hx
  simp only [q194, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact claim157
  · exact claim140
  · exact claim116
  · exact claim127
  · exact claim86
  · exact claim88
  · exact claim92
  · exact claim94
  · exact claim95
  · exact claim96
  · exact claim97
  · exact claim99
  · exact claim100
  · exact claim102
  · exact claim103
  · exact claim104
  · exact claim105
  · exact claim106
  · exact claim107

def e195 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff44421110844 64) 0x421ffff444211108) 64) 0x44421ffff4442111) 64) 0x87fffd110844421) 64) 0x11087fff44484448) 64) 0x44487fff44484448) 64) 0x44487fff44484448) 64) 0x444844487fff4448) 64) 0x44484448a0a0a0a0),10)
def q195 : List (Nat × Nat) := [e140, e143, e94, e95, e96, e97, e99, e100]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n195 : okE q195 e195 = true := by decide +kernel
theorem claim195 : Imp e195.1 e195.2 := by
  apply imp_okE (e := e195) n195
  intro x hx
  simp only [q195, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact claim140
  · exact claim143
  · exact claim94
  · exact claim95
  · exact claim96
  · exact claim97
  · exact claim99
  · exact claim100

def e196 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xea003a800ea007f 64) 0xffcea007fffcea00) 64) 0x7fffcea003a800ea) 64) 0x3a800ea003a800) 64) 0xea000a807fff7fff) 64) 0x7fff0a807fff0a80) 64) 0x7fff0a800a800a80) 64) 0xa800a800a800a80) 64) 0xa800a8055550000),10)
def q196 : List (Nat × Nat) := [e172, e159, e162, e138, e146, e147, e129, e131, e86, e87, e88, e89, e90, e91, e111]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n196 : okE q196 e196 = true := by decide +kernel
theorem claim196 : Imp e196.1 e196.2 := by
  apply imp_okE (e := e196) n196
  intro x hx
  simp only [q196, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact claim172
  · exact claim159
  · exact claim162
  · exact claim138
  · exact claim146
  · exact claim147
  · exact claim129
  · exact claim131
  · exact claim86
  · exact claim87
  · exact claim88
  · exact claim89
  · exact claim90
  · exact claim91
  · exact claim111

def e197 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xaa842aa10aa842a 64) 0xa10aa842aa10aa84) 64) 0x2aa10aa847fffcaa) 64) 0x842aa10aa847fffc) 64) 0xaa8400227fff0022) 64) 0x7fff00227fff0022) 64) 0x7fff00227fff0022) 64) 0x22002200227fff) 64) 0x22002244444444),10)
def q197 : List (Nat × Nat) := [e173, e147, e127, e130, e131, e116, e121, e122, e124, e86, e92, e102, e103, e104, e105, e106]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n197 : okE q197 e197 = true := by decide +kernel
theorem claim197 : Imp e197.1 e197.2 := by
  apply imp_okE (e := e197) n197
  intro x hx
  simp only [q197, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact claim173
  · exact claim147
  · exact claim127
  · exact claim130
  · exact claim131
  · exact claim116
  · exact claim121
  · exact claim122
  · exact claim124
  · exact claim86
  · exact claim92
  · exact claim102
  · exact claim103
  · exact claim104
  · exact claim105
  · exact claim106

def e198 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff10001ffff7f 64) 0xffdffff7fffdffff) 64) 0x7fffc40001000040) 64) 0x10000400010000) 64) 0x40005f805f807fff) 64) 0x5f805f805f805f80) 64) 0x5f805f805f805f80) 64) 0x5f805f805f805f80) 64) 0x5f805f8033330000),10)
def q198 : List (Nat × Nat) := [e172, e174, e163, e166, e138, e132, e134, e135, e136, e117, e86, e87, e88, e89, e90, e91, e96, e97, e98, e110, e111, e112, e113]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n198 : okE q198 e198 = true := by decide +kernel
theorem claim198 : Imp e198.1 e198.2 := by
  apply imp_okE (e := e198) n198
  intro x hx
  simp only [q198, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact claim172
  · exact claim174
  · exact claim163
  · exact claim166
  · exact claim138
  · exact claim132
  · exact claim134
  · exact claim135
  · exact claim136
  · exact claim117
  · exact claim86
  · exact claim87
  · exact claim88
  · exact claim89
  · exact claim90
  · exact claim91
  · exact claim96
  · exact claim97
  · exact claim98
  · exact claim110
  · exact claim111
  · exact claim112
  · exact claim113

def e199 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1100045ffff7f 64) 0xffc001100045ffff) 64) 0x7fffc001100045ff) 64) 0xff00044001100045) 64) 0xffff199119911991) 64) 0x1991199119911991) 64) 0x1991199119911991) 64) 0x19917fff19911991) 64) 0x19917fff03030303),10)
def q199 : List (Nat × Nat) := [e157, e136, e88, e97, e98, e107, e110, e112, e113]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n199 : okE q199 e199 = true := by decide +kernel
theorem claim199 : Imp e199.1 e199.2 := by
  apply imp_okE (e := e199) n199
  intro x hx
  simp only [q199, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact claim157
  · exact claim136
  · exact claim88
  · exact claim97
  · exact claim98
  · exact claim107
  · exact claim110
  · exact claim112
  · exact claim113

def e200 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1e00078001e0007 64) 0x801ffff7fffdffff) 64) 0x7fffc1e00078001e) 64) 0x78001e0007800) 64) 0x1e00078007800780) 64) 0x7807fff7fff7fff) 64) 0x7fff078007800780) 64) 0x780078007800780) 64) 0x780078000ff0000),10)
def q200 : List (Nat × Nat) := [e176, e177, e178, e179]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n200 : okE q200 e200 = true := by decide +kernel
theorem claim200 : Imp e200.1 e200.2 := by
  apply imp_okE (e := e200) n200
  intro x hx
  simp only [q200, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact claim176
  · exact claim177
  · exact claim178
  · exact claim179

def e201 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1e0e078381e0e07 64) 0x8381e0e078381e0e) 64) 0x78381e0e078381e) 64) 0xe078381e0e7fffc) 64) 0x1e0e000200020002) 64) 0x27fff7fff7fff) 64) 0x7fff000200020002) 64) 0x200027fff7fff) 64) 0x7fff000200cc00cc),10)
def q201 : List (Nat × Nat) := [e178, e179]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n201 : okE q201 e201 = true := by decide +kernel
theorem claim201 : Imp e201.1 e201.2 := by
  apply imp_okE (e := e201) n201
  intro x hx
  simp only [q201, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact claim178
  · exact claim179

def e202 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x140b0502c140b05 64) 0x2dffff0502dffff) 64) 0x502c140b0502c14) 64) 0xb7fffc140b0502c) 64) 0x140b050805080508) 64) 0x5087fff05087fff) 64) 0x508050805080508) 64) 0x50805087fff0508) 64) 0x7fff7fff00aa00aa),10)
def q202 : List (Nat × Nat) := [e177, e179]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n202 : okE q202 e202 = true := by decide +kernel
theorem claim202 : Imp e202.1 e202.2 := by
  apply imp_okE (e := e202) n202
  intro x hx
  simp only [q202, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact claim177
  · exact claim179

def e203 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x100004000100 64) 0x5ffff7fffdffff) 64) 0x7fffc00010000400) 64) 0x17fffdffff00005) 64) 0xffff078d078d078d) 64) 0x78d078d078d078d) 64) 0x78d078d078d078d) 64) 0x78d078d078d078d) 64) 0x78d7fff00330033),10)
def q203 : List (Nat × Nat) := [e179]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n203 : okE q203 e203 = true := by decide +kernel
theorem claim203 : Imp e203.1 e203.2 := by
  apply imp_okE (e := e203) n203
  intro x hx
  simp only [q203, List.mem_cons, List.mem_nil_iff, or_false] at hx
  subst x
  exact claim179

def e204 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6030180c060301 64) 0x80c06030180dffff) 64) 0x7fffc06030180c06) 64) 0x30180c06037fffd) 64) 0xffff018301830183) 64) 0x183018301837fff) 64) 0x7fff018301830183) 64) 0x183018301830183) 64) 0x7fff7fff000f000f),10)
def q204 : List (Nat × Nat) := [e179]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n204 : okE q204 e204 = true := by decide +kernel
theorem claim204 : Imp e204.1 e204.2 := by
  apply imp_okE (e := e204) n204
  intro x hx
  simp only [q204, List.mem_cons, List.mem_nil_iff, or_false] at hx
  subst x
  exact claim179

def e205 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc40031000c400 64) 0x31000c40031000c4) 64) 0x31000c47fffdff) 64) 0xff00311ffff7fffd) 64) 0xffff003700370037) 64) 0x37003700370037) 64) 0x3700377fff7fff) 64) 0x37003700377fff) 64) 0x37003700005555),10)
def q205 : List (Nat × Nat) := [e156, e128, e131, e102, e108, e111, e115]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n205 : okE q205 e205 = true := by decide +kernel
theorem claim205 : Imp e205.1 e205.2 := by
  apply imp_okE (e := e205) n205
  intro x hx
  simp only [q205, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact claim156
  · exact claim128
  · exact claim131
  · exact claim102
  · exact claim108
  · exact claim111
  · exact claim115

def e206 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5100144005100 64) 0x1440051001440051) 64) 0x145ffff00145ff) 64) 0xff7fffdffff00145) 64) 0xffff005d005d005d) 64) 0x5d005d005d005d) 64) 0x5d005d005d7fff) 64) 0x5d7fff005d005d) 64) 0x5d7fff00003333),10)
def q206 : List (Nat × Nat) := [e156, e136, e97, e98, e110, e112, e113, e115, e119]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n206 : okE q206 e206 = true := by decide +kernel
theorem claim206 : Imp e206.1 e206.2 := by
  apply imp_okE (e := e206) n206
  intro x hx
  simp only [q206, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact claim156
  · exact claim136
  · exact claim97
  · exact claim98
  · exact claim110
  · exact claim112
  · exact claim113
  · exact claim115
  · exact claim119

def e207 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff76001d80076 64) 0x1ffff7fffdd800) 64) 0x76001d80076001d8) 64) 0x76001d80076001) 64) 0xd8007fff7fff7fff) 64) 0x46007fff7fff4600) 64) 0x4600460046004600) 64) 0x4600460046004600) 64) 0x46004600f0f00000),11)
def q207 : List (Nat × Nat) := [e138, e140, e141]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n207 : okE q207 e207 = true := by decide +kernel
theorem claim207 : Imp e207.1 e207.2 := by
  apply imp_okE (e := e207) n207
  intro x hx
  simp only [q207, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact claim138
  · exact claim140
  · exact claim141

def e208 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x180c06030180c06 64) 0x31ffff7fffc180c) 64) 0x6030180c0603018) 64) 0xc7fffdffff06030) 64) 0x180c060c060c060c) 64) 0x60c7fff7fff060c) 64) 0x60c060c060c060c) 64) 0x60c060c7fff7fff) 64) 0x60c060c00f000f0),11)
def q208 : List (Nat × Nat) := [e179, e167, e168, e169, e140, e153, e117, e137]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n208 : okE q208 e208 = true := by decide +kernel
theorem claim208 : Imp e208.1 e208.2 := by
  apply imp_okE (e := e208) n208
  intro x hx
  simp only [q208, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact claim179
  · exact claim167
  · exact claim168
  · exact claim169
  · exact claim140
  · exact claim153
  · exact claim117
  · exact claim137

def e209 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa04028100a0402 64) 0x8100a047fffc0a04) 64) 0x7fffc0a04028100a) 64) 0x402811ffff7fffd) 64) 0xffff028702870287) 64) 0x28702877fff0287) 64) 0x7fff028702870287) 64) 0x287028702877fff) 64) 0x287028700550055),11)
def q209 : List (Nat × Nat) := [e179, e142, e131, e117]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n209 : okE q209 e209 = true := by decide +kernel
theorem claim209 : Imp e209.1 e209.2 := by
  apply imp_okE (e := e209) n209
  intro x hx
  simp only [q209, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact claim179
  · exact claim142
  · exact claim131
  · exact claim117

def e210 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1f0007c001f000 64) 0x7c001f0007c001f0) 64) 0x7c1ffff7fffdff) 64) 0xff007c001f0007c0) 64) 0x1f0007000700070) 64) 0x70007000700070) 64) 0x707fff7fff7fff) 64) 0x7fff7fff00700070) 64) 0x7000700000ff00),11)
def q210 : List (Nat × Nat) := [e176, e180, e170, e171, e145, e149, e152, e156, e116]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n210 : okE q210 e210 = true := by decide +kernel
theorem claim210 : Imp e210.1 e210.2 := by
  apply imp_okE (e := e210) n210
  intro x hx
  simp only [q210, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact claim176
  · exact claim180
  · exact claim170
  · exact claim171
  · exact claim145
  · exact claim149
  · exact claim152
  · exact claim156
  · exact claim116

def e211 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1cc0073001cc00 64) 0x73001cc0073001cc) 64) 0x731ffff0073001) 64) 0xcc7fffdffff00730) 64) 0x1cc004c004c004c) 64) 0x4c004c004c004c) 64) 0x4c7fff7fff7fff) 64) 0x4c004c7fff7fff) 64) 0x4c004c0000f0f0),11)
def q211 : List (Nat × Nat) := [e175, e171, e140, e154, e155, e156, e137]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n211 : okE q211 e211 = true := by decide +kernel
theorem claim211 : Imp e211.1 e211.2 := by
  apply imp_okE (e := e211) n211
  intro x hx
  simp only [q211, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact claim175
  · exact claim171
  · exact claim140
  · exact claim154
  · exact claim155
  · exact claim156
  · exact claim137

def e212 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ae006b801ae00 64) 0x6b801ae006b801ae) 64) 0x6b801ae7fffc01) 64) 0xae006b801ae7fffc) 64) 0x1ae002200220022) 64) 0x22002200220022) 64) 0x227fff7fff0022) 64) 0x7fff00227fff7fff) 64) 0x7fff00220000cccc),11)
def q212 : List (Nat × Nat) := [e181, e173, e175, e180, e164, e148, e151, e156, e127, e117, e116]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n212 : okE q212 e212 = true := by decide +kernel
theorem claim212 : Imp e212.1 e212.2 := by
  apply imp_okE (e := e212) n212
  intro x hx
  simp only [q212, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact claim181
  · exact claim173
  · exact claim175
  · exact claim180
  · exact claim164
  · exact claim148
  · exact claim151
  · exact claim156
  · exact claim127
  · exact claim117
  · exact claim116

def e213 : Nat × Nat := ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf0003c000f00 64) 0x3c000f0003c000f) 64) 0x3c000f0003c00) 64) 0xf7fffdffff7fffd) 64) 0xffff000f000f000f) 64) 0xf000f000f000f) 64) 0xf000f000f000f) 64) 0xf000f7fff7fff) 64) 0x7fff7fff000000ff),11)
def q213 : List (Nat × Nat) := [e179, e139, e156, e117]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n213 : okE q213 e213 = true := by decide +kernel
theorem claim213 : Imp e213.1 e213.2 := by
  apply imp_okE (e := e213) n213
  intro x hx
  simp only [q213, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact claim179
  · exact claim139
  · exact claim156
  · exact claim117

def e214 : Nat × Nat := (0x0,12)
def q214 : List (Nat × Nat) := [e207, e208, e209, e210, e211, e212, e213, e194, e195, e196, e197, e198, e199, e200, e201, e202, e203, e204, e205, e206, e190, e191, e192, e193, e182, e183, e184, e185, e186, e187, e188, e189]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem n214 : okE q214 e214 = true := by decide +kernel
theorem claim214 : Imp e214.1 e214.2 := by
  apply imp_okE (e := e214) n214
  intro x hx
  simp only [q214, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact claim207
  · exact claim208
  · exact claim209
  · exact claim210
  · exact claim211
  · exact claim212
  · exact claim213
  · exact claim194
  · exact claim195
  · exact claim196
  · exact claim197
  · exact claim198
  · exact claim199
  · exact claim200
  · exact claim201
  · exact claim202
  · exact claim203
  · exact claim204
  · exact claim205
  · exact claim206
  · exact claim190
  · exact claim191
  · exact claim192
  · exact claim193
  · exact claim182
  · exact claim183
  · exact claim184
  · exact claim185
  · exact claim186
  · exact claim187
  · exact claim188
  · exact claim189
theorem refutation : ¬ PEqualNP.MetaComplexity.HasCircuitSize 6 PEqualNP.Outside.Pin139094.goal6 12 := fromFloor (by decide) claim214
end PEqualNP.Outside.Core139094
