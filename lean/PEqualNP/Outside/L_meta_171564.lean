import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171564_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

-- Absorb each NOT into a signed reference and fold constant or duplicate operands.
abbrev Port := Nat × Bool
abbrev Bin := Port × Port

inductive Ref where
  | bit (b : Bool)
  | ptr (p : Port)

def Ref.neg : Ref → Ref
  | .bit b => .bit (!b)
  | .ptr (i, b) => .ptr (i, !b)

def portVal (w : List Bool) (p : Port) : Bool := w.getD p.1 false ^^ p.2

def refVal (w : List Bool) : Ref → Bool
  | .bit b => b
  | .ptr p => portVal w p

lemma refVal_neg (w : List Bool) (p : Ref) : refVal w p.neg = !(refVal w p) := by
  cases p with
  | bit b => rfl
  | ptr p =>
    rcases p with ⟨i, b⟩
    cases b <;> simp [Ref.neg, refVal, portVal]

def binStep (w : List Bool) (g : Bin) : List Bool :=
  w ++ [portVal w g.1 && portVal w g.2]

def trace (gs : List Bin) (w : List Bool) : List Bool := gs.foldl binStep w

lemma trace_length (gs : List Bin) (w : List Bool) : (trace gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => rfl
  | cons a gs ih =>
    change (trace gs (binStep w a)).length = _
    rw [ih]
    simp [binStep]
    omega

lemma trace_append (a b : List Bin) (w : List Bool) : trace (a ++ b) w = trace b (trace a w) := by
  simp [trace, List.foldl_append]

lemma trace_prefix (gs : List Bin) (w : List Bool) : ∃ t, trace gs w = w ++ t := by
  induction gs generalizing w with
  | nil => exact ⟨[], by simp [trace]⟩
  | cons a gs ih =>
    obtain ⟨t, ht⟩ := ih (binStep w a)
    refine ⟨(portVal w a.1 && portVal w a.2) :: t, ?_⟩
    change trace gs (binStep w a) = _
    rw [ht]
    simp [binStep]

def validRef (n : Nat) : Ref → Prop
  | .bit _ => True
  | .ptr p => p.1 < n

lemma validRef_neg {n : Nat} (p : Ref) (h : validRef n p) : validRef n p.neg := by
  cases p with
  | bit _ => trivial
  | ptr p => rcases p; exact h

def ordered (n : Nat) : List Bin → Prop
  | [] => True
  | g :: gs => g.1.1 < n ∧ g.2.1 < n ∧ g.1.1 ≠ g.2.1 ∧ ordered (n + 1) gs

lemma ordered_append (n : Nat) (a b : List Bin) :
    ordered n (a ++ b) ↔ ordered n a ∧ ordered (n + a.length) b := by
  induction a generalizing n with
  | nil => simp [ordered]
  | cons x a ih =>
    simp only [List.cons_append, ordered, ih, List.length_cons]
    have e : n + 1 + a.length = n + (a.length + 1) := by omega
    rw [e]
    tauto

lemma ref_append (w t : List Bool) (p : Ref) (hp : validRef w.length p) :
    refVal (w ++ t) p = refVal w p := by
  cases p with
  | bit b => rfl
  | ptr q =>
    change q.1 < w.length at hp
    change ((w ++ t).getD q.1 false ^^ q.2) = (w.getD q.1 false ^^ q.2)
    rw [List.getD_append _ _ _ _ hp]

lemma ref_le {n m : Nat} (h : n ≤ m) {p : Ref} (hp : validRef n p) : validRef m p := by
  cases p with
  | bit _ => trivial
  | ptr _ => exact lt_of_lt_of_le hp h

structure Packet where
  extra : List Bin
  output : Ref

def pair (k : Nat) (p q : Ref) : Packet :=
  match p, q with
  | .bit b, r => ⟨[], if b then r else .bit false⟩
  | .ptr u, .bit b => ⟨[], if b then .ptr u else .bit false⟩
  | .ptr u, .ptr v =>
    if u.1 = v.1 then ⟨[], if u.2 = v.2 then .ptr u else .bit false⟩
    else ⟨[(u, v)], .ptr (k, false)⟩

lemma pair_form (k : Nat) (p q : Ref) (hp : validRef k p) (hq : validRef k q) :
    let u := pair k p q
    ordered k u.extra ∧ u.extra.length ≤ 1 ∧ validRef (k + u.extra.length) u.output := by
  cases p with
  | bit b => cases b <;> simp_all [pair, ordered, validRef]
  | ptr p =>
    cases q with
    | bit b => cases b <;> simp_all [pair, ordered, validRef]
    | ptr q =>
      by_cases e : p.1 = q.1
      · by_cases f : p.2 = q.2 <;> simp_all [pair, ordered, validRef]
      · simp_all [pair, ordered, validRef]

lemma pair_sound (w : List Bool) (p q : Ref) :
    let u := pair w.length p q
    refVal (trace u.extra w) u.output = (refVal w p && refVal w q) := by
  cases p with
  | bit b => cases b <;> simp [pair, trace, refVal]
  | ptr p =>
    cases q with
    | bit b => cases b <;> simp [pair, trace, refVal]
    | ptr q =>
      rcases p with ⟨i, a⟩
      rcases q with ⟨j, b⟩
      by_cases e : i = j
      · subst j
        cases a <;> cases b <;> simp [pair, trace, refVal, portVal]
      · simp [pair, e, trace, refVal, binStep, portVal]

def negPacket (u : Packet) : Packet := ⟨u.extra, u.output.neg⟩

def mkPacket (n : Nat) (op : GateOp) (rs : List Ref) : Packet :=
  match op, rs with
  | .and, [] => ⟨[], .bit true⟩
  | .or, [] => ⟨[], .bit false⟩
  | .and, [r] => ⟨[], r⟩
  | .or, [r] => ⟨[], r⟩
  | .and, r :: s :: _ => pair n r s
  | .or, r :: s :: _ => negPacket (pair n r.neg s.neg)
  | .not, [] => ⟨[], .bit true⟩
  | .not, r :: _ => ⟨[], r.neg⟩
  | _, _ => ⟨[], .bit false⟩

lemma mkPacket_form (n : Nat) (op : GateOp) (rs : List Ref)
    (h : ∀ p ∈ rs, validRef n p) :
    let u := mkPacket n op rs
    ordered n u.extra ∧ u.extra.length ≤ 1 ∧ validRef (n + u.extra.length) u.output := by
  cases rs with
  | nil => cases op <;> simp [mkPacket, ordered, validRef]
  | cons u rs =>
    have hu := h u (by simp)
    cases rs with
    | nil =>
      cases op <;> simp [mkPacket, ordered]
      · exact hu
      · exact hu
      · exact validRef_neg _ hu
      · trivial
      · trivial
    | cons v rs =>
      have hv := h v (by simp)
      cases op
      · exact pair_form n u v hu hv
      · obtain ⟨ha, hl, hr⟩ := pair_form n u.neg v.neg (validRef_neg _ hu) (validRef_neg _ hv)
        exact ⟨ha, hl, validRef_neg _ hr⟩
      · exact ⟨trivial, by simp [mkPacket], by simpa [mkPacket] using validRef_neg u hu⟩
      · simp [mkPacket, ordered, validRef]
      · simp [mkPacket, ordered, validRef]

lemma mkPacket_sound (w : List Bool) (op : GateOp) (rs : List Ref)
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : rs.length ≤ 2) :
    let u := mkPacket w.length op rs
    refVal (trace u.extra w) u.output = op.eval (rs.map (refVal w)) := by
  cases rs with
  | nil => cases op <;> simp_all [mkPacket, refVal, GateOp.eval]
  | cons a rs =>
    cases rs with
    | nil => cases op <;> simp_all [mkPacket, trace, refVal_neg, GateOp.eval]
    | cons b rs =>
      cases rs with
      | nil =>
        cases op with
        | and => simpa [mkPacket, GateOp.eval] using pair_sound w a b
        | or =>
          have h := pair_sound w a.neg b.neg
          change refVal (trace (pair w.length a.neg b.neg).extra w)
            ((pair w.length a.neg b.neg).output.neg) = _
          rw [refVal_neg, h, refVal_neg, refVal_neg]
          simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false]
          cases refVal w a <;> cases refVal w b <;> rfl
        | not => simp [mkPacket, trace, refVal_neg, GateOp.eval]
        | mod _ => simp at hop
        | maj => simp at hop
      | cons c rs => simp at hlen

structure Build where
  bin : List Bin
  refs : List Ref

def Build.good (n : Nat) (b : Build) : Prop :=
  ordered n b.bin ∧ ∀ r ∈ b.refs, validRef (n + b.bin.length) r

def slot (refs : List Ref) (i : Nat) : Ref := refs.getD i (.bit false)

lemma slot_valid (refs : List Ref) (n i : Nat) (h : ∀ r ∈ refs, validRef n r) :
    validRef n (slot refs i) := by
  unfold slot
  by_cases hi : i < refs.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem ..)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]
    trivial

lemma map_slot (refs : List Ref) (w : List Bool) (i : Nat) :
    (refs.map (refVal w)).getD i false = refVal w (slot refs i) := by
  simp only [slot, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases refs[i]? <;> rfl

def Build.packet (n : Nat) (b : Build) (g : Gate) : Packet :=
  mkPacket (n + b.bin.length) g.op (g.inputs.map (slot b.refs))

def Build.next (n : Nat) (b : Build) (g : Gate) : Build :=
  ⟨b.bin ++ (b.packet n g).extra, b.refs ++ [(b.packet n g).output]⟩

lemma Build.packet_form {n : Nat} {b : Build} (hb : b.good n) (g : Gate) :
    let p := b.packet n g
    ordered (n + b.bin.length) p.extra ∧ p.extra.length ≤ 1 ∧
      validRef (n + b.bin.length + p.extra.length) p.output := by
  apply mkPacket_form
  intro r hr
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
  exact slot_valid _ _ _ hb.2

lemma Build.next_good {n : Nat} {b : Build} (hb : b.good n) (g : Gate) :
    (b.next n g).good n := by
  obtain ⟨hord, _, href⟩ := Build.packet_form hb g
  constructor
  · exact (ordered_append n b.bin (b.packet n g).extra).2 ⟨hb.1, hord⟩
  · intro r hr
    have he : n + (b.next n g).bin.length = n + b.bin.length + (b.packet n g).extra.length := by
      simp [Build.next, Nat.add_assoc]
    rw [he]
    change r ∈ b.refs ++ [(b.packet n g).output] at hr
    rcases List.mem_append.mp hr with h | h
    · exact ref_le (Nat.le_add_right _ _) (hb.2 _ h)
    · obtain rfl := List.mem_singleton.mp h
      exact href

lemma Build.next_size {n : Nat} {b : Build} (hb : b.good n) (g : Gate) :
    (b.next n g).bin.length ≤ b.bin.length + 1 := by
  have hp := (Build.packet_form hb g).2.1
  simpa [Build.next] using Nat.add_le_add_left hp b.bin.length

def Build.values (b : Build) (xs : List Bool) : List Bool :=
  b.refs.map (refVal (trace b.bin xs))

lemma Build.next_vals {n : Nat} {b : Build} (hb : b.good n) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (xs : List Bool) (hn : xs.length = n) :
    (b.next n g).values xs =
      b.values xs ++ [g.op.eval (g.inputs.map (fun i => (b.values xs).getD i false))] := by
  let w := trace b.bin xs
  let p := b.packet n g
  have hw : w.length = n + b.bin.length := by simp [w, trace_length, hn]
  have hp : p = mkPacket w.length g.op (g.inputs.map (slot b.refs)) := by
    simp [p, Build.packet, hw]
  have hsound := mkPacket_sound w g.op (g.inputs.map (slot b.refs)) hg.1
    (by simpa using hg.2)
  have hm : g.inputs.map (fun i => (b.values xs).getD i false) =
      (g.inputs.map (slot b.refs)).map (refVal w) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    exact map_slot b.refs w i
  have hr : b.refs.map (refVal (trace p.extra w)) = b.refs.map (refVal w) := by
    obtain ⟨tail, ht⟩ := trace_prefix p.extra w
    rw [ht]
    apply List.map_congr_left
    intro r h
    exact ref_append w tail r (hw.symm ▸ hb.2 _ h)
  unfold Build.next Build.values
  rw [trace_append, List.map_append]
  change b.refs.map (refVal (trace p.extra w)) ++ [refVal (trace p.extra w) p.output] =
    b.refs.map (refVal w) ++ [g.op.eval (g.inputs.map (fun i => (b.values xs).getD i false))]
  rw [hr, hm, hp, hsound]

def Build.start (n : Nat) : Build :=
  ⟨[], List.ofFn (fun i : Fin n => .ptr (i.val, false))⟩

lemma Build.start_good (n : Nat) : (Build.start n).good n := by
  refine ⟨trivial, ?_⟩
  intro r hr
  change r ∈ List.ofFn (fun i : Fin n => Ref.ptr (i.val, false)) at hr
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  exact i.isLt

lemma Build.start_vals {n : Nat} (x : Fin n → Bool) :
    (Build.start n).values (List.ofFn x) = List.ofFn x := by
  simp only [Build.start, Build.values, trace, List.foldl_nil, List.map_ofFn]
  apply congrArg (fun f : Fin n → Bool => List.ofFn f)
  funext i
  simp [refVal, portVal]

lemma Build.run {n : Nat} (gs : List Gate) (b : Build) (hb : b.good n)
    (hf : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    let u := gs.foldl (Build.next n) b
    u.good n ∧ u.bin.length ≤ b.bin.length + gs.length ∧
      ∀ (xs : List Bool), xs.length = n →
        u.values xs = (⟨gs, 0⟩ : Circuit).wires (b.values xs) := by
  induction gs generalizing b with
  | nil => exact ⟨hb, by simp, fun _ _ => rfl⟩
  | cons g gs ih =>
    have hg := hf g (by simp)
    have hgs : ∀ z ∈ gs, z.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ z.inputs.length ≤ 2 :=
      fun z hz => hf z (by simp [hz])
    obtain ⟨hu, hsize, hval⟩ := ih (b.next n g) (Build.next_good hb g) hgs
    have hs := Build.next_size hb g
    refine ⟨hu, Nat.le_trans hsize (by simp only [List.length_cons]; omega), ?_⟩
    intro xs hn
    change (gs.foldl (Build.next n) (b.next n g)).values xs = _
    rw [hval xs hn, Build.next_vals hb g hg xs hn]
    rfl

lemma normalize (n : Nat) (C : Circuit) (hC : FanInTwo C) :
    ∃ (gs : List Bin) (o : Ref), ordered n gs ∧ gs.length ≤ C.size ∧ validRef (n + gs.length) o ∧
      ∀ x : Fin n → Bool, refVal (trace gs (List.ofFn x)) o = C.eval (List.ofFn x) := by
  let b := C.gates.foldl (Build.next n) (Build.start n)
  obtain ⟨hb, hs, hv⟩ := Build.run C.gates (Build.start n) (Build.start_good n) hC
  refine ⟨b.bin, slot b.refs C.output, hb.1, ?_, slot_valid _ _ _ hb.2, ?_⟩
  · simpa [b, Build.start, Circuit.size] using hs
  · intro x
    have h := hv (List.ofFn x) (by simp)
    rw [Build.start_vals x] at h
    rw [← map_slot]
    exact congrArg (fun y : List Bool => y.getD C.output false) h

open Relation

lemma ordered_get {n i : Nat} {gs : List Bin} {g : Bin}
    (ho : ordered n gs) (hg : gs[i]? = some g) :
    g.1.1 < n + i ∧ g.2.1 < n + i ∧ g.1.1 ≠ g.2.1 := by
  induction gs generalizing n i with
  | nil => simp at hg
  | cons q gs ih =>
    rcases ho with ⟨h1, h2, h3, htail⟩
    cases i with
    | zero =>
      have e : q = g := by simpa using hg
      subst g
      exact ⟨by simpa using h1, by simpa using h2, h3⟩
    | succ i =>
      have h := ih htail (by simpa using hg)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using h

def node (n : Nat) (gs : List Bin) (w : Nat) : Option Bin :=
  if n ≤ w then gs[w - n]? else none

lemma node_some {n w : Nat} {gs : List Bin} (hl : n ≤ w) (hr : w < n + gs.length) :
    ∃ p, node n gs w = some p := by
  simp [node, hl, List.getElem?_eq_getElem (by omega : w - n < gs.length)]

lemma node_at {n w : Nat} {gs : List Bin} {p : Bin} (hp : node n gs w = some p) :
    n ≤ w ∧ gs[w - n]? = some p := by
  by_cases h : n ≤ w <;> simp_all [node]

lemma node_before {n w : Nat} {gs : List Bin} {p : Bin} (h : ordered n gs)
    (hp : node n gs w = some p) : p.1.1 < w ∧ p.2.1 < w ∧ p.1.1 ≠ p.2.1 := by
  obtain ⟨hl, hg⟩ := node_at hp
  have h := ordered_get h hg
  simpa only [Nat.add_sub_of_le hl] using h

def value {n : Nat} (gs : List Bin) (x : Fin n → Bool) (w : Nat) : Bool :=
  (trace gs (List.ofFn x)).getD w false

lemma value_input {n : Nat} (gs : List Bin) (x : Fin n → Bool) (i : Fin n) :
    value gs x i.val = x i := by
  obtain ⟨t, ht⟩ := trace_prefix gs (List.ofFn x)
  unfold value
  rw [ht, List.getD_append _ _ _ _ (by simp)]
  simp

lemma value_node {n w : Nat} {gs : List Bin} {p : Bin} (ho : ordered n gs)
    (hp : node n gs w = some p) (x : Fin n → Bool) :
    value gs x w = ((value gs x p.1.1 ^^ p.1.2) && (value gs x p.2.1 ^^ p.2.2)) := by
  obtain ⟨hn, hg⟩ := node_at hp
  obtain ⟨hj, hget⟩ := List.getElem?_eq_some_iff.1 hg
  have hsplit : gs = (gs.take (w - n) ++ [p]) ++ gs.drop (w - n + 1) := by
    conv_lhs => rw [← List.take_append_drop (w - n + 1) gs]
    rw [List.take_succ_eq_append_getElem hj, hget]
  let old := trace (gs.take (w - n)) (List.ofFn x)
  have hlen : old.length = w := by
    simp [old, trace_length, List.length_take, Nat.min_eq_left hj.le, hn]
  obtain ⟨h1, h2, _⟩ := node_before ho hp
  have hpref : ∃ t, trace gs (List.ofFn x) = old ++
      [portVal old p.1 && portVal old p.2] ++ t := by
    have hh : trace gs (List.ofFn x) = trace (gs.drop (w - n + 1)) (binStep old p) := by
      conv_lhs => rw [hsplit]
      rw [trace_append, trace_append]
      rfl
    obtain ⟨t, ht⟩ := trace_prefix (gs.drop (w - n + 1)) (binStep old p)
    exact ⟨t, hh.trans ht⟩
  obtain ⟨t, ht⟩ := hpref
  have hv (i : Nat) (hi : i < w) : value gs x i = old.getD i false := by
    unfold value
    rw [ht, List.append_assoc, List.getD_append _ _ _ _ (hlen.symm ▸ hi)]
  rw [hv _ h1, hv _ h2]
  unfold value
  rw [ht, List.append_assoc, ← hlen]
  simp [portVal]

def parents (n : Nat) (gs : List Bin) (w : Nat) : Finset Nat :=
  match node n gs w with
  | none => ∅
  | some p => {p.1.1, p.2.1}

lemma parents_some {n w : Nat} {gs : List Bin} {p : Bin} (hp : node n gs w = some p) :
    parents n gs w = {p.1.1, p.2.1} := by simp [parents, hp]

def arcs (n : Nat) (gs : List Bin) (u v : Nat) : Prop := u ∈ parents n gs v

def live (n : Nat) (gs : List Bin) (root v : Nat) : Prop :=
  ReflTransGen (arcs n gs) v root

lemma arcs_before {n u v : Nat} {gs : List Bin} (h : ordered n gs) (ha : arcs n gs u v) :
    u < v ∧ n ≤ v := by
  cases hp : node n gs v with
  | none => simp [arcs, parents, hp] at ha
  | some p =>
    have h0 := (node_at hp).1
    obtain ⟨h1, h2, _⟩ := node_before h hp
    simp only [arcs, parents, hp, Finset.mem_insert, Finset.mem_singleton] at ha
    exact ⟨ha.elim (fun e => e ▸ h1) (fun e => e ▸ h2), h0⟩

lemma live_le {n root v : Nat} {gs : List Bin}
    (h : ordered n gs) (hl : live n gs root v) : v ≤ root := by
  induction hl with
  | refl => exact le_rfl
  | tail _ a ih => exact ih.trans (arcs_before h a).1.le

lemma live_child {n root u v : Nat} {gs : List Bin}
    (hv : live n gs root v) (hav : arcs n gs u v) : live n gs root u :=
  (ReflTransGen.single hav).trans hv

lemma agree_live {n root : Nat} {gs : List Bin} (h : ordered n gs) (hr : root < n + gs.length)
    (x y : Fin n → Bool)
    (ha : ∀ i : Fin n, live n gs root i.val → x i = y i) :
    ∀ v, live n gs root v → value gs x v = value gs y v := by
  intro v
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    intro hv
    by_cases hn : v < n
    · simpa only [value_input gs x ⟨v, hn⟩, value_input gs y ⟨v, hn⟩] using ha ⟨v, hn⟩ hv
    · obtain ⟨p, hp⟩ := node_some (Nat.le_of_not_gt hn) ((live_le h hv).trans_lt hr)
      obtain ⟨h1, h2, _⟩ := node_before h hp
      have e1 := ih _ h1 (live_child hv (show arcs n gs p.1.1 v by simp [arcs, parents_some hp]))
      have e2 := ih _ h2 (live_child hv (show arcs n gs p.2.1 v by simp [arcs, parents_some hp]))
      rw [value_node h hp x, value_node h hp y, e1, e2]

noncomputable def active (n : Nat) (gs : List Bin) (root : Nat) : Finset Nat := by
  classical
  exact (Finset.Ico n (n + gs.length)).filter fun w => live n gs root w

lemma mem_active {n root w : Nat} {gs : List Bin} :
    w ∈ active n gs root ↔ n ≤ w ∧ w < n + gs.length ∧ live n gs root w := by
  classical
  simp [active, and_assoc]

def reads (n : Nat) (gs : List Bin) (A : Finset Nat) (w : Nat) : Nat :=
  (A.filter (fun v => w ∈ parents n gs v)).card

def allWires (n : Nat) (A : Finset Nat) : Finset Nat := Finset.range n ∪ A

lemma parent_in_universe {n root u v : Nat} {gs : List Bin} (h : ordered n gs)
    (hv : v ∈ active n gs root) (hu : u ∈ parents n gs v) :
    u ∈ allWires n (active n gs root) := by
  rw [allWires, Finset.mem_union, Finset.mem_range]
  by_cases hn : u < n
  · exact Or.inl hn
  · obtain ⟨_, hvb, hvl⟩ := mem_active.mp hv
    have ha : arcs n gs u v := hu
    exact Or.inr (mem_active.mpr ⟨Nat.le_of_not_gt hn, ((arcs_before h ha).1.trans hvb), live_child hvl ha⟩)

lemma active_card_le (n root : Nat) (gs : List Bin) :
    (active n gs root).card ≤ gs.length := by
  classical
  calc
    _ ≤ (Finset.Ico n (n + gs.length)).card := Finset.card_le_card (Finset.filter_subset ..)
    _ = _ := by simp

lemma reads_root {n root : Nat} {gs : List Bin} (h : ordered n gs) :
    reads n gs (active n gs root) root = 0 := by
  rw [reads, Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨hv, ha⟩ := Finset.mem_filter.mp hv
  exact ((arcs_before h ha).1.not_ge) (live_le h (mem_active.mp hv).2.2)

lemma reads_pos {n root w : Nat} {gs : List Bin} (h : ordered n gs)
    (hr : root < n + gs.length) (hw : live n gs root w) (hne : w ≠ root) :
    0 < reads n gs (active n gs root) w := by
  rcases hw.cases_head with e | ⟨v, ha, hv⟩
  · exact (hne e).elim
  · apply Finset.card_pos.mpr
    have hm := mem_active.mpr ⟨(arcs_before h ha).2, (live_le h hv).trans_lt hr, hv⟩
    exact ⟨v, Finset.mem_filter.mpr ⟨hm, ha⟩⟩

lemma weighted_reads {n root : Nat} {gs : List Bin} (h : ordered n gs) (f : Nat → Nat) :
    ∑ w ∈ allWires n (active n gs root), reads n gs (active n gs root) w * f w =
      ∑ v ∈ active n gs root, ∑ w ∈ parents n gs v, f w := by
  let A := active n gs root
  let V := allWires n A
  have h1 (w : Nat) : reads n gs A w * f w =
      ∑ v ∈ A, if w ∈ parents n gs v then f w else 0 := by
    rw [← Finset.sum_filter]
    simp [reads]
  calc
    _ = ∑ w ∈ V, ∑ v ∈ A, if w ∈ parents n gs v then f w else 0 := by
      apply Finset.sum_congr rfl
      intro w _
      exact h1 w
    _ = ∑ v ∈ A, ∑ w ∈ V, if w ∈ parents n gs v then f w else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v hv
      have hsub : parents n gs v ⊆ V := fun _ hw => parent_in_universe h hv hw
      have eq : V.filter (fun w => w ∈ parents n gs v) = parents n gs v := by
        ext w
        exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨hsub h, h⟩⟩
      rw [← Finset.sum_filter, eq]

lemma sum_reads {n root : Nat} {gs : List Bin} (h : ordered n gs) :
    ∑ w ∈ allWires n (active n gs root), reads n gs (active n gs root) w =
      2 * (active n gs root).card := by
  rw [← Finset.sum_congr (rfl : allWires n (active n gs root) = _) (fun _ _ => Nat.mul_one _)]
  rw [weighted_reads h]
  have hc (v : Nat) (hv : v ∈ active n gs root) : (parents n gs v).card = 2 := by
    have h' := mem_active.mp hv
    obtain ⟨p, hp⟩ := node_some h'.1 h'.2.1
    rw [parents_some hp]
    simp [(node_before h hp).2.2]
  calc
    _ = ∑ v ∈ active n gs root, (2 : Nat) := by
      apply Finset.sum_congr rfl
      intro v hv
      simpa using hc v hv
    _ = _ := by simp [Nat.mul_comm]

noncomputable def repeated (n : Nat) (gs : List Bin) (root : Nat) : Finset Nat :=
  (Finset.range n).filter (fun w => 2 ≤ reads n gs (active n gs root) w)

noncomputable def shared (n : Nat) (gs : List Bin) (root : Nat) : Finset Nat :=
  (active n gs root).filter (fun w => 2 ≤ reads n gs (active n gs root) w)

lemma active_disjoint_range (n : Nat) (gs : List Bin) (root : Nat) :
    Disjoint (Finset.range n) (active n gs root) := by
  apply Finset.disjoint_left.mpr
  intro w h1 h2
  exact (Finset.mem_range.mp h1).not_ge (mem_active.mp h2).1

lemma repeated_shared_disjoint (n : Nat) (gs : List Bin) (root : Nat) :
    Disjoint (repeated n gs root) (shared n gs root) :=
  (active_disjoint_range n gs root).mono (Finset.filter_subset ..) (Finset.filter_subset ..)

lemma fanout_budget {n root : Nat} {gs : List Bin} (ho : ordered n gs) (hn : n ≤ root)
    (hr : root < n + gs.length) (hprim : ∀ w < n, live n gs root w) :
    n + ((repeated n gs root).card + (shared n gs root).card) ≤ gs.length + 1 := by
  -- Every live non-output wire uses one edge before any repeated reader is charged.
  let A := active n gs root
  let V := allWires n A
  let E := V.erase root
  let R := repeated n gs root
  let H := shared n gs root
  let occ := reads n gs A
  have hrA : root ∈ A := mem_active.mpr ⟨hn, hr, ReflTransGen.refl⟩
  have hrV : root ∈ V := Finset.mem_union_right _ hrA
  have hrc : E.card + 1 = n + A.card := by
    rw [show E = V.erase root from rfl, Finset.card_erase_add_one hrV]
    have h := Finset.card_union_of_disjoint (active_disjoint_range n gs root)
    change V.card = (Finset.range n).card + A.card at h
    simpa only [Finset.card_range] using h
  have hrs : ∑ w ∈ E, occ w = 2 * A.card := by
    have h := Finset.sum_erase_add V occ hrV
    change (∑ w ∈ E, occ w) + occ root = ∑ w ∈ V, occ w at h
    have e0 : occ root = 0 := reads_root ho
    rw [e0, add_zero, sum_reads ho] at h
    exact h
  have hz : E.filter (fun w => 2 ≤ occ w) = R ∪ H := by
    ext w
    by_cases h : w = root
    · subst w
      simp [E, R, H, repeated, shared, occ, A, reads_root ho]
    · simp only [E, V, allWires, occ, R, H, repeated, shared, Finset.mem_filter,
        Finset.mem_erase, Finset.mem_union, A]
      tauto
  have hsum : E.card + (R ∪ H).card ≤ ∑ w ∈ E, occ w := by
    rw [← hz]
    have hs : (∑ w ∈ E, (1 + if 2 ≤ occ w then 1 else 0)) =
        E.card + (E.filter (fun w => 2 ≤ occ w)).card := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp
    rw [← hs]
    apply Finset.sum_le_sum
    intro w hw
    by_cases h : 2 ≤ occ w
    · simp [h]
    · simp only [h, ite_false, add_zero]
      have he := Finset.mem_erase.mp hw
      have hv : live n gs root w := by
        rcases Finset.mem_union.mp he.2 with h | h
        · exact hprim w (Finset.mem_range.mp h)
        · exact (mem_active.mp h).2.2
      exact reads_pos ho hr hv he.1
  rw [Finset.card_union_of_disjoint (repeated_shared_disjoint n gs root), hrs] at hsum
  have ha : A.card ≤ gs.length := active_card_le n root gs
  omega

def target (x : Fin 9 → Bool) : Bool :=
  (x 0 && x 4 && x 8) || (x 0 && x 5 && x 7) || (x 1 && x 3 && x 8) ||
    (x 1 && x 5 && x 6) || (x 2 && x 3 && x 7) || (x 2 && x 4 && x 6)

def point (t : Nat) (i : Fin 9) : Bool := t.testBit i.val

def toggled (x : Fin 9 → Bool) (a : Fin 9) (v : Bool) : Fin 9 → Bool :=
  Function.update x a v

set_option maxRecDepth 8192 in
lemma sensitive (a : Fin 9) :
    ∃ x : Fin 9 → Bool, target (toggled x a false) ≠ target (toggled x a true) := by
  have h : ∃ t : Fin 512,
      target (toggled (point t.val) a false) ≠ target (toggled (point t.val) a true) := by
    revert a
    decide +kernel
  obtain ⟨t, ht⟩ := h
  exact ⟨point t.val, ht⟩

lemma diff_off (x : Fin 9 → Bool) (a i : Fin 9) (he : i.val ≠ a.val) :
    toggled x a false i = toggled x a true i := by
  have h : i ≠ a := fun e => he (congrArg Fin.val e)
  simp [toggled, Function.update_of_ne h]

def computes (gs : List Bin) (r : Nat) (p : Bool) : Prop :=
  ∀ x : Fin 9 → Bool, (value gs x r ^^ p) = target x

lemma root_ge {gs : List Bin} {r : Nat} {p : Bool} (hg : computes gs r p) : 9 ≤ r := by
  by_contra! hr
  let a : Fin 9 := ⟨r, hr⟩
  let b : Fin 9 := if a = 0 then 1 else 0
  have h : a.val ≠ b.val := by
    intro e
    have eq : a = b := Fin.ext e
    unfold b at eq
    split at eq <;> simp_all
  obtain ⟨x, hx⟩ := sensitive b
  apply hx
  rw [← hg (toggled x b false), ← hg (toggled x b true)]
  change (value gs (toggled x b false) a.val ^^ p) = (value gs (toggled x b true) a.val ^^ p)
  rw [value_input, value_input, diff_off x b a h]

lemma inputs_live {gs : List Bin} {r : Nat} {p : Bool} (ho : ordered 9 gs)
    (hr : r < 9 + gs.length) (hg : computes gs r p) :
    ∀ i < 9, live 9 gs r i := by
  intro i hi
  by_contra hno
  obtain ⟨x, hx⟩ := sensitive ⟨i, hi⟩
  have h := agree_live ho hr (toggled x ⟨i, hi⟩ false) (toggled x ⟨i, hi⟩ true) (by
    intro j hj
    apply diff_off
    intro e
    have e' : j.val = i := e
    exact hno (e' ▸ hj)) r ReflTransGen.refl
  apply hx
  rw [← hg _, ← hg _, h]

inductive Form where
  | var (w : Nat)
  | neg (p : Form)
  | conj (p q : Form)

def Form.phase (b : Bool) (p : Form) : Form := if b then .neg p else p

def Form.eval (x : Nat → Bool) : Form → Bool
  | .var w => x w
  | .neg p => !(p.eval x)
  | .conj p q => p.eval x && q.eval x

def Form.uses (u : Nat) : Form → Nat
  | .var w => if u = w then 1 else 0
  | .neg p => p.uses u
  | .conj p q => p.uses u + q.uses u

lemma Form.uses_phase (u : Nat) (b : Bool) (f : Form) : (f.phase b).uses u = f.uses u := by
  cases b <;> rfl

lemma Form.eval_phase (x : Nat → Bool) (b : Bool) (f : Form) :
    (f.phase b).eval x = (f.eval x ^^ b) := by cases b <;> simp [Form.phase, Form.eval]

lemma Form.eval_congr (f : Form) {x y : Nat → Bool}
    (e : ∀ u, 0 < f.uses u → x u = y u) : f.eval x = f.eval y := by
  induction f with
  | var u => exact e u (by simp [Form.uses])
  | neg f ih =>
    have h := ih (by simpa only [Form.uses] using e)
    simp only [Form.eval, h]
  | conj f g ih jf =>
    have h1 := ih (fun u h => e u (show 0 < f.uses u + g.uses u by omega))
    have h2 := jf (fun u h => e u (show 0 < f.uses u + g.uses u by omega))
    simp only [Form.eval, h1, h2]

def expand (n : Nat) (gs : List Bin) (H : Finset Nat) (w : Nat) : Form :=
  if w < n ∨ w ∈ H then .var w
  else match node n gs w with
    | none => .var w
    | some p =>
      if _h : p.1.1 < w ∧ p.2.1 < w then
        .conj ((expand n gs H p.1.1).phase p.1.2) ((expand n gs H p.2.1).phase p.2.2)
      else .var w
termination_by w
decreasing_by exact _h.1; exact _h.2

def block (n : Nat) (gs : List Bin) (H : Finset Nat) (w : Nat) : Form :=
  match node n gs w with
  | none => .var w
  | some p => .conj ((expand n gs H p.1.1).phase p.1.2) ((expand n gs H p.2.1).phase p.2.2)

lemma expand_leaf {n u : Nat} {gs : List Bin} {H : Finset Nat} (h : u < n ∨ u ∈ H) :
    expand n gs H u = Form.var u := by rw [expand, ite_eq_left h]

lemma expand_block {n u : Nat} {gs : List Bin} {H : Finset Nat} (ho : ordered n gs)
    (h : n ≤ u) (hH : u ∉ H) (hb : u < n + gs.length) :
    expand n gs H u = block n gs H u := by
  obtain ⟨p, hp⟩ := node_some h hb
  obtain ⟨h1, h2, _⟩ := node_before ho hp
  have hsmall : p.1.1 < u ∧ p.2.1 < u := ⟨h1, h2⟩
  rw [expand, block]
  simp only [not_lt_of_ge h, hH, or_self, ite_false, hp, dite_eq_left hsmall]

lemma block_uses {n u w : Nat} {gs : List Bin} {H : Finset Nat} {p : Bin}
    (hp : node n gs w = some p) :
    (block n gs H w).uses u = (expand n gs H p.1.1).uses u + (expand n gs H p.2.1).uses u := by
  simp only [block, hp, Form.uses, Form.uses_phase]

lemma expand_sound {n : Nat} {gs : List Bin} (ho : ordered n gs) (H : Finset Nat) (x : Fin n → Bool) :
    ∀ w, w < n + gs.length → (expand n gs H w).eval (value gs x) = value gs x w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hb
    by_cases hh : w < n ∨ w ∈ H
    · rw [expand_leaf hh]
      rfl
    · obtain ⟨hn, hH⟩ := not_or.mp hh
      obtain ⟨p, hp⟩ := node_some (Nat.le_of_not_gt hn) hb
      obtain ⟨h1, h2, _⟩ := node_before ho hp
      rw [expand_block ho (Nat.le_of_not_gt hn) hH hb, block, hp, value_node ho hp x]
      simp only [Form.eval, Form.eval_phase, ih _ h1 (h1.trans hb), ih _ h2 (h2.trans hb)]

lemma block_sound {n w : Nat} {gs : List Bin} {p : Bin} (ho : ordered n gs)
    (hb : w < n + gs.length) (hp : node n gs w = some p) (H : Finset Nat) (x : Fin n → Bool) :
    (block n gs H w).eval (value gs x) = value gs x w := by
  obtain ⟨h1, h2, _⟩ := node_before ho hp
  rw [block, hp, value_node ho hp x]
  simp only [Form.eval, Form.eval_phase, expand_sound ho H x _ (h1.trans hb),
    expand_sound ho H x _ (h2.trans hb)]

lemma expand_labels {n : Nat} {gs : List Bin} (ho : ordered n gs) (H : Finset Nat) (u : Nat) :
    ∀ w, w < n + gs.length → 0 < (expand n gs H w).uses u → u ≤ w ∧ (u < n ∨ u ∈ H) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hb hu
    by_cases hh : w < n ∨ w ∈ H
    · rw [expand_leaf hh] at hu
      have h : u = w := by
        by_contra e
        simp [Form.uses, e] at hu
      exact ⟨h.le, h.symm ▸ hh⟩
    · obtain ⟨hn, hH⟩ := not_or.mp hh
      obtain ⟨p, hp⟩ := node_some (Nat.le_of_not_gt hn) hb
      obtain ⟨h1, h2, _⟩ := node_before ho hp
      rw [expand_block ho (Nat.le_of_not_gt hn) hH hb, block_uses hp] at hu
      by_cases h : 0 < (expand n gs H p.1.1).uses u
      · obtain ⟨ha, hs⟩ := ih _ h1 (h1.trans hb) h
        exact ⟨ha.trans h1.le, hs⟩
      · obtain ⟨ha, hs⟩ := ih _ h2 (h2.trans hb) (by omega)
        exact ⟨ha.trans h2.le, hs⟩

lemma block_labels {n u w : Nat} {gs : List Bin} (ho : ordered n gs) (H : Finset Nat)
    (hw : n ≤ w) (hb : w < n + gs.length) (hu : 0 < (block n gs H w).uses u) :
    u < w ∧ (u < n ∨ u ∈ H) := by
  obtain ⟨p, hp⟩ := node_some hw hb
  obtain ⟨h1, h2, _⟩ := node_before ho hp
  rw [block_uses hp] at hu
  by_cases h : 0 < (expand n gs H p.1.1).uses u
  · obtain ⟨ha, hs⟩ := expand_labels ho H u _ (h1.trans hb) h
    exact ⟨ha.trans_lt h1, hs⟩
  · obtain ⟨ha, hs⟩ := expand_labels ho H u _ (h2.trans hb) (by omega)
    exact ⟨ha.trans_lt h2, hs⟩

noncomputable def blocks (n : Nat) (gs : List Bin) (r : Nat) : Finset Nat :=
  insert r (shared n gs r)

lemma blocks_subset {n r : Nat} {gs : List Bin} (hn : n ≤ r) (hr : r < n + gs.length) :
    blocks n gs r ⊆ active n gs r := by
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | h
  · exact mem_active.mpr ⟨hn, hr, ReflTransGen.refl⟩
  · exact (Finset.mem_filter.mp h).1

lemma copy_uses {n r u : Nat} {gs : List Bin} (ho : ordered n gs) (hn : n ≤ r) (hr : r < n + gs.length)
    (hprim : ∀ w < n, live n gs r w) (hu : u < n) (huR : u ∉ repeated n gs r) :
    ∑ w ∈ blocks n gs r, (block n gs (shared n gs r) w).uses u = 1 := by
  -- Unfold below each shared wire only once: internal one-reader terms cancel from the two sums.
  let A := active n gs r
  let H := shared n gs r
  let B := blocks n gs r
  let f := fun w => (expand n gs H w).uses u
  let g := fun w => (block n gs H w).uses u
  let occ := reads n gs A
  have hsub : B ⊆ A := blocks_subset hn hr
  have hcount : occ u = 1 := by
    have h1 : 0 < occ u := reads_pos ho hr (hprim u hu) (by omega : u ≠ r)
    have h2 : ¬ 2 ≤ occ u := fun h => huR (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, h⟩)
    omega
  have hfirst : ∑ w ∈ Finset.range n, occ w * f w = 1 := by
    rw [Finset.sum_eq_single u]
    · simp [f, expand_leaf (H := H) (gs := gs) (Or.inl hu), Form.uses, hcount]
    · intro v hv hne
      simp [f, expand_leaf (H := H) (gs := gs) (Or.inl (Finset.mem_range.mp hv)),
        Form.uses, hne.symm]
    · intro hf
      exact (hf (Finset.mem_range.mpr hu)).elim
  have hsecond : ∑ w ∈ A, occ w * f w = ∑ w ∈ A \ B, g w := by
    rw [Finset.sdiff_eq_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w hw
    obtain ⟨hw0, hw1, hwl⟩ := mem_active.mp hw
    by_cases hwB : w ∈ B
    · rcases Finset.mem_insert.mp hwB with hw | hwH
      · have e : occ w = 0 := by rw [hw]; exact reads_root ho
        simp [e, hwB]
      · have e : expand n gs H w = Form.var w := expand_leaf (Or.inr hwH)
        simp [f, e, Form.uses, show u ≠ w by omega, hwB]
    · have hwr : w ≠ r := fun e => hwB (e.symm ▸ Finset.mem_insert_self _ _)
      have hwH : w ∉ H := fun h => hwB (Finset.mem_insert_of_mem h)
      have hp : 0 < occ w := reads_pos ho hr hwl hwr
      have hl : ¬ 2 ≤ occ w := fun h => hwH (Finset.mem_filter.mpr ⟨hw, h⟩)
      have e : occ w = 1 := by omega
      simp [e, hwB, f, g, expand_block ho hw0 hwH hw1]
  have hright : ∑ w ∈ A, ∑ v ∈ parents n gs w, f v = ∑ w ∈ A, g w := by
    apply Finset.sum_congr rfl
    intro w hw
    have h := mem_active.mp hw
    obtain ⟨p, hp⟩ := node_some h.1 h.2.1
    obtain ⟨_, _, hne⟩ := node_before ho hp
    rw [parents_some hp]
    simp [hne, f, g, block_uses hp]
  have ht := weighted_reads (root := r) ho f
  change (∑ w ∈ Finset.range n ∪ A, occ w * f w) = _ at ht
  rw [Finset.sum_union (active_disjoint_range n gs r), hfirst, hsecond, hright] at ht
  have hc := Finset.sum_sdiff (f := g) hsub
  change (∑ w ∈ B, g w) = 1
  omega

lemma block_read_once {n r u w : Nat} {gs : List Bin} (ho : ordered n gs) (hn : n ≤ r)
    (hr : r < n + gs.length) (hprim : ∀ w < n, live n gs r w)
    (hu : u < n) (huR : u ∉ repeated n gs r) (hw : w ∈ blocks n gs r) :
    (block n gs (shared n gs r) w).uses u ≤ 1 := by
  rw [← copy_uses ho hn hr hprim hu huR]
  exact Finset.single_le_sum
    (f := fun i => (block n gs (shared n gs r) i).uses u) (fun _ _ => Nat.zero_le _) hw

lemma block_disjoint {n r u a b : Nat} {gs : List Bin} (ho : ordered n gs) (hn : n ≤ r)
    (hr : r < n + gs.length) (hprim : ∀ w < n, live n gs r w)
    (hu : u < n) (huR : u ∉ repeated n gs r) (ha : a ∈ blocks n gs r) (hb : b ∈ blocks n gs r)
    (hne : a ≠ b) (hpos : 0 < (block n gs (shared n gs r) a).uses u) :
    (block n gs (shared n gs r) b).uses u = 0 := by
  let g w := (block n gs (shared n gs r) w).uses u
  have hsub : ({a, b} : Finset Nat) ⊆ blocks n gs r := by
    intro w h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    exact h.elim (fun e => e ▸ ha) (fun e => e ▸ hb)
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := g) hsub (by intros; exact Nat.zero_le _)
  rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton, copy_uses ho hn hr hprim hu huR] at h
  dsimp [g] at h
  omega

def agreeOn (R : Finset Nat) (x y : Fin 9 → Bool) : Prop :=
  ∀ i : Fin 9, i.val ∈ R → x i = y i

def dependsOn (gs : List Bin) (R : Finset Nat) (w : Nat) : Prop :=
  ∀ x y, agreeOn R x y → value gs x w = value gs y w

lemma dependsOn_mono {gs : List Bin} {R S : Finset Nat} {w : Nat}
    (h : dependsOn gs R w) (hsub : R ⊆ S) : dependsOn gs S w :=
  fun x y ea => h x y (fun i hi => ea i (hsub hi))

def freeScope (gs : List Bin) (H R : Finset Nat) (w : Nat) : Finset Nat :=
  (Finset.range 9).filter (fun u => u ∉ R ∧ 0 < (block 9 gs H w).uses u)

lemma freeScope_disjoint (gs : List Bin) (H R : Finset Nat) (w : Nat) :
    Disjoint R (freeScope gs H R w) := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  exact (Finset.mem_filter.mp hv).2.1 hu

lemma block_dependsOn {gs : List Bin} {r w : Nat} {R : Finset Nat}
    (ho : ordered 9 gs) (hn : 9 ≤ r) (hr : r < 9 + gs.length) (hw : w ∈ blocks 9 gs r)
    (hp : ∀ u ∈ shared 9 gs r, u < w → dependsOn gs R u) :
    dependsOn gs (R ∪ freeScope gs (shared 9 gs r) R w) w := by
  let H := shared 9 gs r
  intro x y hxy
  obtain ⟨h1, h2, _⟩ := mem_active.mp (blocks_subset hn hr hw)
  obtain ⟨p, hn'⟩ := node_some h1 h2
  rw [← block_sound ho h2 hn' H x, ← block_sound ho h2 hn' H y]
  apply Form.eval_congr
  intro u hu
  obtain ⟨hlt, hh⟩ := block_labels ho H h1 h2 hu
  rcases hh with hu' | hu'
  · rw [value_input gs x ⟨u, hu'⟩, value_input gs y ⟨u, hu'⟩]
    apply hxy
    by_cases t : u ∈ R
    · exact Finset.mem_union_left _ t
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu', t, hu⟩)
  · exact hp u hu' hlt x y (fun a ha => hxy a (Finset.mem_union_left _ ha))

lemma factor_at_block {gs : List Bin} {r w : Nat} {R : Finset Nat}
    (ho : ordered 9 gs) (hn : 9 ≤ r) (hr : r < 9 + gs.length)
    (hprim : ∀ u < 9, live 9 gs r u) (hrep : repeated 9 gs r ⊆ R)
    (hw : w ∈ blocks 9 gs r) (x y : Fin 9 → Bool)
    (hxy : ∀ i : Fin 9, i.val ∉ freeScope gs (shared 9 gs r) R w → x i = y i)
    (he : value gs x w = value gs y w) : value gs x r = value gs y r := by
  let H := shared 9 gs r
  let B := blocks 9 gs r
  let S := freeScope gs H R w
  suffices hh : ∀ v ∈ B, value gs x v = value gs y v from hh r (Finset.mem_insert_self _ _)
  intro v
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    intro hv
    by_cases hh : v = w
    · exact hh.symm ▸ he
    · obtain ⟨h1, h2, _⟩ := mem_active.mp (blocks_subset hn hr hv)
      obtain ⟨p, hp⟩ := node_some h1 h2
      rw [← block_sound ho h2 hp H x, ← block_sound ho h2 hp H y]
      apply Form.eval_congr
      intro u hu
      obtain ⟨hlt, hu'⟩ := block_labels ho H h1 h2 hu
      rcases hu' with hsmall | huH
      · have hnot : u ∉ S := by
          intro hs
          obtain ⟨_, hR, hpos⟩ := Finset.mem_filter.mp hs
          have hz := block_disjoint ho hn hr hprim hsmall (fun t => hR (hrep t)) hw hv
            (Ne.symm hh) hpos
          exact (Nat.ne_of_gt hu) hz
        rw [value_input gs x ⟨u, hsmall⟩, value_input gs y ⟨u, hsmall⟩]
        exact hxy ⟨u, hsmall⟩ hnot
      · exact ih u hlt (Finset.mem_insert_of_mem huH)

abbrev Quad := Bool × Bool × Bool × Bool

def quad (f : Bool → Bool → Bool) : Quad := (f false false, f false true, f true false, f true true)

def qget (q : Quad) (a b : Bool) : Bool :=
  if a then (if b then q.2.2.2 else q.2.2.1) else (if b then q.2.1 else q.1)

def qconst (p : Bool) : Quad := (p, p, p, p)

def qleft (a b : Bool) : Quad := (a, a, b, b)

def qright (a b : Bool) : Quad := (a, b, a, b)

def qneg (q : Quad) : Quad := (!(q.1), !(q.2.1), !(q.2.2.1), !(q.2.2.2))

def qand (p q : Quad) : Quad :=
  (p.1 && q.1, p.2.1 && q.2.1, p.2.2.1 && q.2.2.1, p.2.2.2 && q.2.2.2)

def depX (q : Quad) : Bool := (q.1 ^^ q.2.2.1) || (q.2.1 ^^ q.2.2.2)

def depY (q : Quad) : Bool := (q.1 ^^ q.2.1) || (q.2.2.1 ^^ q.2.2.2)

def consistent (x y : Bool) (p q : Quad) : Prop :=
  -- Two restrictions that keep all designated leaves essential cannot change the read-once function.
  (depX p = true → x = true) ∧ (depY p = true → y = true) ∧
  (depX q = true → x = true) ∧ (depY q = true → y = true) ∧
  ((x || y) = true → depX p = x → depY p = y → depX q = x → depY q = y → p = q)

instance (x y : Bool) (p q : Quad) : Decidable (consistent x y p q) := by
  unfold consistent
  infer_instance

lemma quad_const_of_none (p : Quad) (hx : depX p = false) (hy : depY p = false) :
    p = qconst p.1 := by
  revert p hx hy
  decide +kernel

lemma quad_left_of_no_y (p : Quad) (h : depY p = false) : p = qleft p.1 p.2.2.1 := by
  revert p h
  decide +kernel

lemma quad_right_of_no_x (p : Quad) (h : depX p = false) : p = qright p.1 p.2.1 := by
  revert p h
  decide +kernel

lemma consistent_const (u v : Bool) : consistent false false (qconst u) (qconst v) := by
  cases u <;> cases v <;> decide

lemma consistent_neg (x y : Bool) (p q : Quad) (h : consistent x y p q) :
    consistent x y (qneg p) (qneg q) := by
  revert x y p q h
  decide +kernel

lemma consistent_const_and (x y : Bool) (p q : Quad) (u v : Bool) (h : consistent x y p q) :
    consistent x y (qand p (qconst u)) (qand q (qconst v)) := by
  cases x <;> cases y <;> cases u <;> cases v <;>
    revert p q h <;> decide +kernel

lemma consistent_cross_small (a b c d e f g h : Bool)
    (lp : consistent true false (qleft a b) (qleft c d))
    (rp : consistent false true (qright e f) (qright g h)) :
    consistent true true (qand (qleft a b) (qright e f)) (qand (qleft c d) (qright g h)) := by
  revert a b c d e f g h lp rp
  decide +kernel

lemma consistent_cross (p p' q q' : Quad)
    (hp : consistent true false p p') (hq : consistent false true q q') :
    consistent true true (qand p q) (qand p' q') := by
  have hy : depY p = false := Bool.eq_false_iff.mpr (fun h => by have := hp.2.1 h; contradiction)
  have hy' : depY p' = false := Bool.eq_false_iff.mpr (fun h => by have := hp.2.2.2.1 h; contradiction)
  have hx : depX q = false := Bool.eq_false_iff.mpr (fun h => by have := hq.1 h; contradiction)
  have hx' : depX q' = false := Bool.eq_false_iff.mpr (fun h => by have := hq.2.2.1 h; contradiction)
  have a := quad_left_of_no_y p hy
  have b := quad_left_of_no_y p' hy'
  have c := quad_right_of_no_x q hx
  have d := quad_right_of_no_x q' hx'
  nth_rw 1 [a, c, b, d]
  exact consistent_cross_small _ _ _ _ _ _ _ _ (by nth_rw 1 [← a, ← b]; exact hp)
    (by nth_rw 1 [← c, ← d]; exact hq)

lemma qand_comm (p q : Quad) : qand p q = qand q p := by
  simp [qand, Bool.and_comm]

lemma consistent_none_const (p q : Quad) (h : consistent false false p q) :
    p = qconst p.1 ∧ q = qconst q.1 := by
  exact ⟨quad_const_of_none _ (Bool.eq_false_iff.mpr (fun e => by have := h.1 e; contradiction))
    (Bool.eq_false_iff.mpr (fun e => by have := h.2.1 e; contradiction)),
    quad_const_of_none _ (Bool.eq_false_iff.mpr (fun e => by have := h.2.2.1 e; contradiction))
    (Bool.eq_false_iff.mpr (fun e => by have := h.2.2.2.1 e; contradiction))⟩

lemma consistent_empty_right (x y : Bool) {p p' q q' : Quad}
    (hp : consistent x y p p') (hq : consistent false false q q') :
    consistent x y (qand p q) (qand p' q') := by
  obtain ⟨a, b⟩ := consistent_none_const q q' hq
  nth_rw 1 [a, b]
  exact consistent_const_and x y _ _ _ _ hp

lemma consistent_empty_left (x y : Bool) {p p' q q' : Quad}
    (hp : consistent false false p p') (hq : consistent x y q q') :
    consistent x y (qand p q) (qand p' q') := by
  rw [qand_comm p q, qand_comm p' q']
  exact consistent_empty_right x y hq hp

lemma consistent_and (x y z t : Bool) (p p' q q' : Quad)
    (hx : (x && z) = false) (hy : (y && t) = false)
    (hp : consistent x y p p') (hq : consistent z t q q') :
    consistent (x || z) (y || t) (qand p q) (qand p' q') := by
  cases x <;> cases y <;> cases z <;> cases t <;> simp at hx hy ⊢ <;>
    first
      | exact consistent_empty_left _ _ hp hq
      | exact consistent_empty_right _ _ hp hq
      | exact consistent_cross p p' q q' hp hq
      | rw [qand_comm p q, qand_comm p' q']; exact consistent_cross q q' p p' hq hp

def Form.qeval (env : Nat → Quad) : Form → Quad
  | .var w => env w
  | .neg p => qneg (p.qeval env)
  | .conj p q => qand (p.qeval env) (q.qeval env)

lemma Form.quad_eval (f : Form) (env : Bool → Bool → Nat → Bool) :
    f.qeval (fun w => quad (fun a b => env a b w)) =
      quad (fun a b => f.eval (env a b)) := by
  induction f with
  | var w => rfl
  | neg p ih => rw [Form.qeval, ih]; rfl
  | conj p q ip iq => rw [Form.qeval, ip, iq]; rfl

lemma Form.qeval_consistent (f : Form) (u v : Nat) (hu : f.uses u ≤ 1) (hv : f.uses v ≤ 1)
    (x y : Nat → Quad) (h : ∀ w, 0 < f.uses w → consistent (decide (w = u)) (decide (w = v)) (x w) (y w)) :
    consistent (decide (0 < f.uses u)) (decide (0 < f.uses v)) (f.qeval x) (f.qeval y) := by
  induction f with
  | var w =>
    have e (j : Nat) : (0 < (Form.var w).uses j) ↔ w = j := by
      by_cases h : w = j <;> simp [Form.uses, h, eq_comm]
    simpa only [e, Form.qeval] using h w (by simp [Form.uses])
  | neg p ih =>
    exact consistent_neg _ _ _ _ (ih hu hv h)
  | conj p q ih iq =>
    change p.uses u + q.uses u ≤ 1 at hu
    change p.uses v + q.uses v ≤ 1 at hv
    have r₁ := ih (by omega) (by omega) (fun w hw => h w (show 0 < p.uses w + q.uses w by omega))
    have r₂ := iq (by omega) (by omega) (fun w hw => h w (show 0 < p.uses w + q.uses w by omega))
    have a (j : Nat) : decide (0 < (Form.conj p q).uses j) =
        (decide (0 < p.uses j) || decide (0 < q.uses j)) := by
      apply Bool.eq_iff_iff.mpr
      simp [Form.uses]
    rw [a u, a v]
    refine consistent_and _ _ _ _ _ _ _ _ ?_ ?_ r₁ r₂
    · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega

def refines (out inner : Quad) : Prop :=
  ∀ a b c d : Bool, qget inner a b = qget inner c d → qget out a b = qget out c d

instance (out inner : Quad) : Decidable (refines out inner) := by
  unfold refines
  infer_instance

lemma quad_clash (x y : Bool) (p q : Quad)
    (hc : consistent x y p q)
    (ha : refines (false, false, false, true) p)
    (hb : refines (false, true, true, true) q) : False := by
  cases x <;> cases y <;> revert p q hc ha hb <;> decide +kernel

def pairPoint (x : Fin 9 → Bool) (a b : Fin 9) (u v : Bool) : Fin 9 → Bool :=
  toggled (toggled x a u) b v

lemma pairPoint_a (x : Fin 9 → Bool) {a b : Fin 9} (hne : a ≠ b) (u v : Bool) :
    pairPoint x a b u v a = u := by simp [pairPoint, toggled, Function.update_of_ne hne]

lemma pairPoint_b (x : Fin 9 → Bool) (a b : Fin 9) (u v : Bool) :
    pairPoint x a b u v b = v := by simp [pairPoint, toggled]

lemma pairPoint_off (x : Fin 9 → Bool) {a b i : Fin 9} (hne : i ≠ a) (hne' : i ≠ b) (u v : Bool) :
    pairPoint x a b u v i = x i := by
  simp [pairPoint, toggled, Function.update_of_ne hne, Function.update_of_ne hne']

def coord (row : Bool) (i : Nat) : Nat := if row then i / 3 else i % 3

def independentPair (a b : Nat) : Prop := coord true a ≠ coord true b ∧ coord false a ≠ coord false b

instance (a b : Nat) : Decidable (independentPair a b) := by
  unfold independentPair
  infer_instance

def pairTable {α : Type} (data : List (Nat × Nat × α)) (a b : Nat) (fallback : α) : α :=
  match data.find? (fun t => t.1 == min a b && t.2.1 == max a b) with
  | some t => t.2.2
  | none => fallback

def pairData : List (Nat × Nat × (Nat × Nat)) :=
  [(0, 4, (256, 228)), (0, 5, (128, 338)), (0, 7, (32, 284)), (0, 8, (16, 170)),
   (1, 3, (256, 228)), (1, 5, (64, 393)), (1, 6, (32, 284)), (1, 8, (8, 113)),
   (2, 3, (128, 338)), (2, 4, (64, 393)), (2, 6, (16, 170)), (2, 7, (8, 113)),
   (3, 7, (4, 291)), (3, 8, (2, 149)), (4, 6, (4, 291)), (4, 8, (1, 78)),
   (5, 6, (2, 149)), (5, 7, (1, 78))]

def pairTarget (a b : Fin 9) (x : Fin 9 → Bool) : Quad :=
  quad (fun u v => target (pairPoint x a b u v))

set_option maxRecDepth 8192 in
lemma pair_cert (a b : Fin 9) (h : independentPair a.val b.val) :
    let e := pairTable pairData a.val b.val (0, 0)
    pairTarget a b (point e.1) = (false, false, false, true) ∧
      pairTarget a b (point e.2) = (false, true, true, true) := by
  revert a b h
  decide +kernel

def lineData : List (Nat × Nat × Nat) :=
  -- Each entry packs a 9-bit background assignment for each sorted pair of outside-line wires.
  [(0, 1, 91248812352443904372823477460523087244197380672431727252112911933057046437703641916511736641483355360749449514778544248819328896827903559075240096166156004149957293523363460628580892397608632320),
   (0, 2, 54749287411466342623694074452705439516639026496393702397051659472184463686537606270884717149984639042542565147142169448146434258547613771604207254490883431251952649222528522112862693063800127488),
   (0, 3, 45624406176221952186411716057002913248932285072536330768317128720713866086066064671690636983595272184198503463820776212134797067523171004750653207731129400611894891442172439254484445053690314752),
   (0, 6, 45624406176221952186411716057002913248932285072492624764321420495493941995805610823122596047748861596596949639290797147042721275641195006784757548792989124979695482662903090704221770731116036096),
   (1, 2, 18249762470488780874564709140285917838616757014320860945663689612178745581843266048027379983949548505272913424174320168685046909613451182163927888987003492783083344240495745222479035054872854528),
   (1, 4, 11321887274464624056724689107177732253017073248374193415239071641242206670160612864929751360695901466676156120333390905892833871683902719747544652505560191433306114359296),
   (1, 7, 11321887274464624056724667254933414343949381368458049817599267501196139243042685716278912461924079882157808788917143746584603270594447284068113663819241825494964107214848),
   (2, 5, 18427550902448932383991965727481781693930279396585140803715513591935947215165709697205237664555349736324661886239651068668160147935138075887604568399472448565950849024),
   (2, 8, 18427550902448932383991965727481781693930279396567488089283182046585108513442695592293320541304677399615285772155037963656996326333881937720074911835440106230819889152),
   (3, 4, 11406101544055488046602934682565385905524672584050057599844030347702130301308196242246510326896906779842049629854790044879313379749130998820456027797066901831148871771706402487988937628228124672),
   (3, 5, 6843660926433292827961759306588179939579878312045309826492303251667690596972020585370436235038990334000638097519828589966161126888627970737281843365042169604774427803583532666814200462585169920),
   (3, 6, 45624406176221952186411716057002913248932285072486384315803357178992342260250393963673798207774948277432462853245008874395965910891644441073222004857105318791855304632643230796433704987383562240),
   (4, 5, 2281220308811097609320588642535739729827094626786198570232155293605692594216985239998029002585850859216167377795236412042014049944251038809631255099254036163319452365809309079231478748762638336),
   (4, 7, 11321887274464624056724664133190818290786579598508200085067180285743421608165027577288893031826810592246942784013374702005539511701158577095745743437571318317144155881472),
   (5, 8, 18427550902448932383991965727481781693930279396564967592199306437242998038722840390527506794842647001466178073016657594098944062452096827700584970330036989153163386880),
   (6, 7, 6012269011901013063397073315605459033253058399339771670709686799450779889645012462437541972718059176175797288960),
   (6, 8, 3607361407140607838038243197142901170299519918648118631288639613109954395230229388563460432865598201970529675264),
   (7, 8, 1202453802380202612679415562382522017940598608488519479199977069526444383151662929834482241034893842388408080384)]

def linePoint (a b c d : Fin 9) : Fin 9 → Bool :=
  point ((pairTable lineData a.val b.val 0 >>> (9 * (9 * min c.val d.val + max c.val d.val))) % 512)

def lineSection (a b c d : Fin 9) (s t : Bool) : Quad :=
  pairTarget c d (pairPoint (linePoint a b c d) a b s t)

set_option maxRecDepth 12288 in
set_option maxHeartbeats 12000000 in
lemma line_cert (row : Bool) (a b c d : Fin 9) (hab : a ≠ b) (hcd : c ≠ d)
    (hline : coord row a.val = coord row b.val)
    (hc : coord row c.val ≠ coord row a.val) (hd : coord row d.val ≠ coord row a.val) :
    lineSection a b c d false false ≠ lineSection a b c d true false ∧
      lineSection a b c d false false ≠ lineSection a b c d false true ∧
      lineSection a b c d true false ≠ lineSection a b c d false true := by
  revert row b c d hab hcd hline hc hd
  fin_cases a <;> decide +kernel

lemma qget_quad (f : Bool → Bool → Bool) (u v : Bool) : qget (quad f) u v = f u v := by
  cases u <;> cases v <;> rfl

def quadValue (gs : List Bin) (w : Nat) (a b : Fin 9) (x : Fin 9 → Bool) : Quad :=
  quad (fun u v => value gs (pairPoint x a b u v) w)

lemma no_override_on {R : Finset Nat} {a b : Fin 9} (ha : a.val ∉ R) (hb : b.val ∉ R)
    (x : Fin 9 → Bool) (u v : Bool) : agreeOn R (pairPoint x a b u v) x := by
  intro i hi
  apply pairPoint_off
  · intro e
    exact ha (e ▸ hi)
  · intro e
    exact hb (e ▸ hi)

lemma block_pair_consistent {gs : List Bin} {r w : Nat} {R : Finset Nat}
    (ho : ordered 9 gs) (hn : 9 ≤ r) (hr : r < 9 + gs.length)
    (hprim : ∀ i < 9, live 9 gs r i) (hrep : repeated 9 gs r ⊆ R)
    (hw : w ∈ blocks 9 gs r)
    (hprev : ∀ v ∈ shared 9 gs r, v < w → dependsOn gs R v)
    (a b : Fin 9) (hab : a ≠ b) (ha : a.val ∉ R) (hb : b.val ∉ R)
    (x y : Fin 9 → Bool) :
    let f := block 9 gs (shared 9 gs r) w
    consistent (decide (0 < f.uses a.val)) (decide (0 < f.uses b.val))
      (quadValue gs w a b x) (quadValue gs w a b y) := by
  let H := shared 9 gs r
  let f := block 9 gs H w
  change consistent (decide (0 < f.uses a.val)) (decide (0 < f.uses b.val)) _ _
  obtain ⟨h1, h2, _⟩ := mem_active.mp (blocks_subset hn hr hw)
  obtain ⟨p, hp⟩ := node_some h1 h2
  have he (z : Fin 9 → Bool) : f.qeval (fun v => quadValue gs v a b z) =
      quadValue gs w a b z := by
    unfold quadValue
    rw [Form.quad_eval]
    apply congrArg quad
    funext u v
    exact block_sound ho h2 hp H (pairPoint z a b u v)
  rw [← he x, ← he y]
  have hua := block_read_once ho hn hr hprim a.isLt (fun e => ha (hrep e)) hw
  have hub := block_read_once ho hn hr hprim b.isLt (fun e => hb (hrep e)) hw
  apply Form.qeval_consistent f a.val b.val hua hub
  intro j hj
  have hvne : a.val ≠ b.val := fun e => hab (Fin.ext e)
  by_cases ja : j = a.val
  · subst j
    have heq (z : Fin 9 → Bool) : quadValue gs a.val a b z = qleft false true := by
      unfold quadValue
      change quad _ = quad (fun u _ => u)
      apply congrArg quad
      funext u v
      rw [value_input, pairPoint_a z hab u v]
    rw [heq x, heq y, decide_eq_true (rfl : a.val = a.val), decide_eq_false hvne]
    decide
  · by_cases jb : j = b.val
    · subst j
      have heq (z : Fin 9 → Bool) : quadValue gs b.val a b z = qright false true := by
        unfold quadValue
        change quad _ = quad (fun _ v => v)
        apply congrArg quad
        funext u v
        rw [value_input, pairPoint_b z a b u v]
      rw [heq x, heq y, decide_eq_false ja, decide_eq_true (rfl : b.val = b.val)]
      decide
    · obtain ⟨hjl, hj'⟩ := block_labels ho H h1 h2 hj
      have heq (z : Fin 9 → Bool) : quadValue gs j a b z = qconst (value gs z j) := by
        unfold quadValue
        change quad _ = quad (fun _ _ => value gs z j)
        apply congrArg quad
        funext u v
        rcases hj' with hJ | hJ
        ·
          let i : Fin 9 := ⟨j, hJ⟩
          change value gs (pairPoint z a b u v) i.val = value gs z i.val
          rw [value_input, value_input, pairPoint_off z (fun e => ja (congrArg Fin.val e))
            (fun e => jb (congrArg Fin.val e)) u v]
        · exact hprev j hJ hjl _ _ (no_override_on ha hb z u v)
      rw [heq x, heq y, decide_eq_false ja, decide_eq_false jb]
      exact consistent_const _ _

lemma independent_block_no {gs : List Bin} {r w : Nat} {R : Finset Nat}
    (ho : ordered 9 gs) (hn : 9 ≤ r) (hr : r < 9 + gs.length)
    (hprim : ∀ i < 9, live 9 gs r i) (hrep : repeated 9 gs r ⊆ R)
    (hw : w ∈ blocks 9 gs r)
    (hprev : ∀ v ∈ shared 9 gs r, v < w → dependsOn gs R v)
    (a b : Fin 9) (ha : a.val ∉ R) (hb : b.val ∉ R) (hpair : independentPair a.val b.val)
    (hfactor : ∀ (z : Fin 9 → Bool) (u v u' v' : Bool),
      value gs (pairPoint z a b u v) w = value gs (pairPoint z a b u' v') w →
      target (pairPoint z a b u v) = target (pairPoint z a b u' v')) : False := by
  let e := pairTable pairData a.val b.val (0, 0)
  have hab : a ≠ b := fun e => hpair.1 (congrArg (fun i : Fin 9 => coord true i.val) e)
  have h := block_pair_consistent ho hn hr hprim hrep hw hprev a b hab ha hb (point e.1) (point e.2)
  have hq (z : Fin 9 → Bool) : refines (pairTarget a b z) (quadValue gs w a b z) := by
    intro u v u' v'
    simp only [pairTarget, quadValue, qget_quad]
    exact hfactor z u v u' v'
  obtain ⟨h1, h2⟩ := pair_cert a b hpair
  have z1 := hq (point e.1)
  have z2 := hq (point e.2)
  change pairTarget a b (point e.1) = _ at h1
  change pairTarget a b (point e.2) = _ at h2
  rw [h1] at z1
  rw [h2] at z2
  exact quad_clash _ _ _ _ h z1 z2

lemma all_on_line {S : Finset Nat} {a b : Nat} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hp : ∀ u ∈ S, ∀ v ∈ S, ¬ independentPair u v) :
    ∃ row : Bool, ∀ c ∈ S, coord row c = coord row a := by
  have inj' (u v : Nat) (h1 : coord true u = coord true v) (h2 : coord false u = coord false v) :
      u = v := by
    simp [coord] at h1 h2
    omega
  by_cases h : coord true a = coord true b
  · refine ⟨true, ?_⟩
    intro c hc
    by_contra e
    have h1 : coord false c = coord false a := by
      by_contra c1
      exact hp c hc a ha ⟨e, c1⟩
    have h2 : coord false c = coord false b := by
      by_contra c2
      exact hp c hc b hb ⟨fun eq => e (eq.trans h.symm), c2⟩
    exact hab (inj' a b h (h1.symm.trans h2))
  · have h' : coord false a = coord false b := by
      by_contra e
      exact hp a ha b hb ⟨h, e⟩
    refine ⟨false, ?_⟩
    intro c hc
    by_contra e
    have h1 : coord true c = coord true a := by
      by_contra c1
      exact hp c hc a ha ⟨c1, e⟩
    have h2 : coord true c = coord true b := by
      by_contra c2
      exact hp c hc b hb ⟨c2, fun eq => e (eq.trans h'.symm)⟩
    exact h (h1.symm.trans h2)

def lineScope (row : Bool) (a : Fin 9) : Finset Nat :=
  (Finset.range 9).filter (fun c => coord row c = coord row a.val)

def awayScope (row : Bool) (a : Fin 9) : Finset Nat :=
  (Finset.range 9).filter (fun c => coord row c ≠ coord row a.val)

lemma line_card (row : Bool) (a : Fin 9) : (lineScope row a).card = 3 := by
  revert row a
  decide +kernel

lemma away_card (row : Bool) (a : Fin 9) : (awayScope row a).card = 6 := by
  revert row a
  decide +kernel

lemma pair_of_four {S : Finset Nat} (hs : S ⊆ Finset.range 9) (hc : 4 ≤ S.card) :
    ∃ a b : Fin 9, a.val ∈ S ∧ b.val ∈ S ∧ independentPair a.val b.val := by
  by_contra! hn
  have h : ∀ a ∈ S, ∀ b ∈ S, ¬ independentPair a b := by
    intro a ha b hb
    exact hn ⟨a, Finset.mem_range.mp (hs ha)⟩ ⟨b, Finset.mem_range.mp (hs hb)⟩ ha hb
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  obtain ⟨row, hr⟩ := all_on_line ha hb hab h
  let i : Fin 9 := ⟨a, Finset.mem_range.mp (hs ha)⟩
  have hsub : S ⊆ lineScope row i := fun c hc => Finset.mem_filter.mpr ⟨hs hc, hr c hc⟩
  have k := Finset.card_le_card hsub
  rw [line_card] at k
  omega

lemma target_of_value {gs : List Bin} {r : Nat} {p : Bool} (hc : computes gs r p)
    {x y : Fin 9 → Bool} (h : value gs x r = value gs y r) :
    target x = target y := by rw [← hc x, ← hc y, h]

lemma bool_pigeonhole (a b c : Bool) : a = b ∨ a = c ∨ b = c := by
  cases a <;> cases b <;> cases c <;> decide

lemma line_block_no {gs : List Bin} {r w : Nat} {p : Bool} {R : Finset Nat}
    (ho : ordered 9 gs) (hn : 9 ≤ r) (hr : r < 9 + gs.length)
    (hprim : ∀ i < 9, live 9 gs r i) (hg : computes gs r p) (hrep : repeated 9 gs r ⊆ R)
    (hw : w ∈ blocks 9 gs r) (hR : R.card ≤ 4)
    (hprev : ∀ i ∈ shared 9 gs r, i < w → dependsOn gs R i)
    (row : Bool) (a b : Fin 9) (hab : a ≠ b)
    (ha : a.val ∈ freeScope gs (shared 9 gs r) R w)
    (hb : b.val ∈ freeScope gs (shared 9 gs r) R w)
    (hs : ∀ i ∈ freeScope gs (shared 9 gs r) R w, coord row i = coord row a.val) : False := by
  let S := freeScope gs (shared 9 gs r) R w
  let A := awayScope row a
  have hcap : 1 < (A \ R).card := by
    have h := Finset.card_sdiff_add_card_inter A R
    have hA : A.card = 6 := away_card row a
    have hr' : (A ∩ R).card ≤ R.card := Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨c0, hC, d0, hD, hne⟩ := Finset.one_lt_card.mp hcap
  obtain ⟨hCA, hCR⟩ := Finset.mem_sdiff.mp hC
  obtain ⟨hDA, hDR⟩ := Finset.mem_sdiff.mp hD
  obtain ⟨hc9, hcAway⟩ := Finset.mem_filter.mp hCA
  obtain ⟨hd9, hdAway⟩ := Finset.mem_filter.mp hDA
  let c : Fin 9 := ⟨c0, Finset.mem_range.mp hc9⟩
  let d : Fin 9 := ⟨d0, Finset.mem_range.mp hd9⟩
  have hcd : c ≠ d := fun e => hne (congrArg Fin.val e)
  have hc : c.val ∉ R ∪ S := by
    intro e
    rcases Finset.mem_union.mp e with e | e
    · exact hCR e
    · exact hcAway (hs _ e)
  have hd : d.val ∉ R ∪ S := by
    intro e
    rcases Finset.mem_union.mp e with e | e
    · exact hDR e
    · exact hdAway (hs _ e)
  have hdep := block_dependsOn ho hn hr hw hprev
  let scene (s t u v : Bool) := pairPoint (pairPoint (linePoint a b c d) a b s t) c d u v
  let z (s t : Bool) := value gs (scene s t false false) w
  have hz (s t u v : Bool) : value gs (scene s t u v) w = z s t := by
    have h1 := no_override_on hc hd (pairPoint (linePoint a b c d) a b s t) u v
    have h2 := no_override_on hc hd (pairPoint (linePoint a b c d) a b s t) false false
    exact hdep _ _ (fun i hi => (h1 i hi).trans (h2 i hi).symm)
  have heq (s t s' t' : Bool) (h : z s t = z s' t') :
      lineSection a b c d s t = lineSection a b c d s' t' := by
    change quad (fun u v => target (scene s t u v)) = quad (fun u v => target (scene s' t' u v))
    apply congrArg quad
    funext u v
    apply target_of_value hg
    apply factor_at_block ho hn hr hprim hrep hw (scene s t u v) (scene s' t' u v)
    · intro i hi
      by_cases hci : i = c
      · subst i
        unfold scene
        rw [pairPoint_a _ hcd, pairPoint_a _ hcd]
      · by_cases hdi : i = d
        · subst i
          unfold scene
          rw [pairPoint_b, pairPoint_b]
        · unfold scene
          have hia : i ≠ a := fun e => hi (by rw [e]; exact ha)
          have hib : i ≠ b := fun e => hi (by rw [e]; exact hb)
          rw [pairPoint_off _ hci hdi, pairPoint_off _ hci hdi,
            pairPoint_off _ hia hib, pairPoint_off _ hia hib]
    · exact (hz s t u v).trans (h.trans (hz s' t' u v).symm)
  obtain ⟨h1, h2, h3⟩ := line_cert row a b c d hab hcd (hs _ hb).symm hcAway hdAway
  rcases bool_pigeonhole (z false false) (z true false) (z false true) with h | h | h
  · exact h1 (heq _ _ _ _ h)
  · exact h2 (heq _ _ _ _ h)
  · exact h3 (heq _ _ _ _ h)

lemma small_scope {gs : List Bin} {r w : Nat} {p : Bool} {R : Finset Nat}
    (ho : ordered 9 gs) (hn : 9 ≤ r) (hr : r < 9 + gs.length)
    (hprim : ∀ i < 9, live 9 gs r i) (hg : computes gs r p) (hrep : repeated 9 gs r ⊆ R)
    (hw : w ∈ blocks 9 gs r) (hR : R.card ≤ 4)
    (hprev : ∀ i ∈ shared 9 gs r, i < w → dependsOn gs R i) :
    (freeScope gs (shared 9 gs r) R w).card ≤ 1 := by
  let S := freeScope gs (shared 9 gs r) R w
  have hsub : S ⊆ Finset.range 9 := Finset.filter_subset ..
  by_contra! hbig
  by_cases he : ∃ a b : Fin 9, a.val ∈ S ∧ b.val ∈ S ∧ independentPair a.val b.val
  · obtain ⟨a, b, ha, hb, hind⟩ := he
    have haR := (Finset.mem_filter.mp ha).2.1
    have hbR := (Finset.mem_filter.mp hb).2.1
    apply independent_block_no ho hn hr hprim hrep hw hprev a b haR hbR hind
    intro z u v u' v' hz
    apply target_of_value hg
    apply factor_at_block ho hn hr hprim hrep hw _ _ _ hz
    intro i hi
    have hia : i ≠ a := fun e => hi (e.symm ▸ ha)
    have hib : i ≠ b := fun e => hi (e.symm ▸ hb)
    rw [pairPoint_off z hia hib, pairPoint_off z hia hib]
  · have hnone : ∀ a ∈ S, ∀ b ∈ S, ¬ independentPair a b := by
      intro a ha b hb hp
      exact he ⟨⟨a, Finset.mem_range.mp (hsub ha)⟩, ⟨b, Finset.mem_range.mp (hsub hb)⟩, ha, hb, hp⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hbig
    obtain ⟨row, hline⟩ := all_on_line ha hb hab hnone
    exact line_block_no ho hn hr hprim hg hrep hw hR hprev row
      ⟨a, Finset.mem_range.mp (hsub ha)⟩ ⟨b, Finset.mem_range.mp (hsub hb)⟩
      (fun e => hab (congrArg Fin.val e)) ha hb hline

lemma process_shared {gs : List Bin} {r : Nat} {p : Bool}
    (ho : ordered 9 gs) (hn : 9 ≤ r) (hr : r < 9 + gs.length)
    (hprim : ∀ i < 9, live 9 gs r i) (hg : computes gs r p) :
    ∀ (todo : Finset Nat) (R : Finset Nat),
      todo ⊆ shared 9 gs r → repeated 9 gs r ⊆ R → R.card + todo.card ≤ 5 →
      (∀ i ∈ shared 9 gs r, i ∉ todo → dependsOn gs R i) →
      ∃ S : Finset Nat, repeated 9 gs r ⊆ S ∧ S.card ≤ 5 ∧
        ∀ i ∈ shared 9 gs r, dependsOn gs S i := by
  intro todo
  induction todo using Finset.strongInductionOn with
  | _ todo ih =>
    intro R ht hrep hcard hprev
    by_cases hnon : todo.Nonempty
    · let w := todo.min' hnon
      have hw : w ∈ todo := Finset.min'_mem _ _
      have hws : w ∈ shared 9 gs r := ht hw
      have hwB : w ∈ blocks 9 gs r := Finset.mem_insert_of_mem hws
      have hp : ∀ i ∈ shared 9 gs r, i < w → dependsOn gs R i := by
        intro i hi hlt
        exact hprev i hi (fun e => hlt.not_ge (Finset.min'_le todo i e))
      have hp0 : 0 < todo.card := Finset.card_pos.mpr hnon
      have hR : R.card ≤ 4 := by omega
      let F := freeScope gs (shared 9 gs r) R w
      have hF : F.card ≤ 1 := small_scope ho hn hr hprim hg hrep hwB hR hp
      have hnext := block_dependsOn ho hn hr hwB hp
      have hsmall : R ⊆ R ∪ F := Finset.subset_union_left
      have hnew : ∀ i ∈ shared 9 gs r, i ∉ todo.erase w → dependsOn gs (R ∪ F) i := by
        intro i hi hnot
        by_cases e : i = w
        · exact e.symm ▸ hnext
        · exact dependsOn_mono (hprev i hi (fun hin => hnot (Finset.mem_erase.mpr ⟨e, hin⟩))) hsmall
      have hb : (R ∪ F).card + (todo.erase w).card ≤ 5 := by
        have hdis := freeScope_disjoint gs (shared 9 gs r) R w
        change Disjoint R F at hdis
        rw [Finset.card_union_of_disjoint hdis]
        have ht' := Finset.card_erase_add_one hw
        omega
      exact ih (todo.erase w) (Finset.erase_ssubset hw) (R ∪ F)
        ((Finset.erase_subset _ _).trans ht) (hrep.trans hsmall) hb hnew
    · have h0 : todo = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnon
      subst todo
      exact ⟨R, hrep, by simpa using hcard, fun i hi => hprev i hi (by simp)⟩

lemma no_binary_thirteen (gs : List Bin) (r : Nat) (p : Bool) (ho : ordered 9 gs)
    (hsize : gs.length ≤ 13) (hr : r < 9 + gs.length) (hg : computes gs r p) : False := by
  have hn := root_ge hg
  have hprim := inputs_live ho hr hg
  have hbudget := fanout_budget ho hn hr hprim
  have h5 : (repeated 9 gs r).card + (shared 9 gs r).card ≤ 5 := by omega
  obtain ⟨R, hRep, hc, hdep⟩ := process_shared ho hn hr hprim hg (shared 9 gs r) (repeated 9 gs r)
    (Finset.Subset.rfl) (Finset.Subset.rfl) h5 (fun i hi hn => (hn hi).elim)
  let S := (Finset.range 9) \ R
  have hs : S ⊆ Finset.range 9 := Finset.sdiff_subset
  have hs4 : 4 ≤ S.card := by
    have h := Finset.card_sdiff_add_card_inter (Finset.range 9) R
    have hh : ((Finset.range 9) ∩ R).card ≤ R.card := Finset.card_le_card Finset.inter_subset_right
    simp only [Finset.card_range] at h
    change S.card + _ = _ at h
    omega
  obtain ⟨a, b, ha, hb, hab⟩ := pair_of_four hs hs4
  have hRoot : r ∈ blocks 9 gs r := Finset.mem_insert_self _ _
  apply independent_block_no ho hn hr hprim hRep hRoot (fun i hi _ => hdep i hi)
    a b (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).2 hab
  intro x u v u' v' h
  exact target_of_value hg h

lemma no_match : ¬ HasCircuitSize 9 target 13 := by
  rintro ⟨C, hC, hn, hf⟩
  obtain ⟨bs, o, hor, hz, hv, he⟩ := normalize 9 C hC
  have hz' : bs.length ≤ 13 := hz.trans hn
  cases o with
  | bit b =>
    have h0 := (he (fun _ => false)).trans (hf (fun _ => false))
    have h1 := (he (fun _ => true)).trans (hf (fun _ => true))
    simp_all [refVal, target]
  | ptr q =>
    exact no_binary_thirteen bs q.1 q.2 hor hz' hv (fun x => (he x).trans (hf x))

end PEqualNP.Outside.L_meta_171564_aux

theorem PEqualNP.Outside.L_meta_171564 :
    ¬ (PEqualNP.MetaComplexity.HasCircuitSize 9 (fun x : Fin 9 → Bool => (x 0 && x 4 && x 8) || (x 0 && x 5 && x 7) || (x 1 && x 3 && x 8) || (x 1 && x 5 && x 6) || (x 2 && x 3 && x 7) || (x 2 && x 4 && x 6)) 11) := by
  rintro ⟨C, hC, hsize, hf⟩
  exact PEqualNP.Outside.L_meta_171564_aux.no_match
    ⟨C, hC, Nat.le_trans hsize (by decide : 11 ≤ 13), hf⟩
