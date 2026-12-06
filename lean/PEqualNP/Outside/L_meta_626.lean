import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_626

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open scoped BigOperators

abbrev Pin := Option ℕ × Bool
abbrev SignedGate := Pin × Pin

def literal (a : ℕ) : Pin := (some a, false)
def constant (b : Bool) : Pin := (none, b)
def negate (p : Pin) : Pin := (p.1, !p.2)
def pinVal (w : List Bool) (p : Pin) : Bool :=
  Bool.xor p.2 (p.1.elim false (fun a => w.getD a false))

def fitsPin (d : ℕ) (p : Pin) : Prop := ∀ a, p.1 = some a → a < d

def ordered (d : ℕ) : List SignedGate → Prop
  | [] => True
  | g :: gs => fitsPin d g.1 ∧ fitsPin d g.2 ∧ ordered (d+1) gs

def signedWires : List SignedGate → List Bool → List Bool
  | [], w => w
  | g :: gs, w => signedWires gs (w ++ [pinVal w g.1 && pinVal w g.2])

def pinAt (ps : List Pin) (a : ℕ) : Pin := ps.getD a (constant false)

theorem val_constant (w : List Bool) (b : Bool) : pinVal w (constant b) = b := by
  cases b <;> rfl

theorem val_negate (w : List Bool) (p : Pin) : pinVal w (negate p) = !pinVal w p := by
  rcases p with ⟨p,s⟩
  cases s <;> simp [pinVal, negate]

theorem fits_const (d : ℕ) (b : Bool) : fitsPin d (constant b) := by
  simp [fitsPin, constant]

theorem valid_at {d : ℕ} {ps : List Pin} (h : ∀ p ∈ ps, fitsPin d p) (a : ℕ) :
    fitsPin d (pinAt ps a) := by
  by_cases ha : a < ps.length
  · simpa [pinAt, ha] using h ps[a] (List.getElem_mem ha)
  · simpa [pinAt, ha] using fits_const d false

theorem val_at (w : List Bool) (ps : List Pin) (a : ℕ) :
    pinVal w (pinAt ps a) = (ps.map (pinVal w)).getD a false := by
  by_cases ha : a < ps.length <;> simp [pinAt, ha, val_constant]

theorem val_append (w : List Bool) (p : Pin) (hp : fitsPin w.length p) (b : Bool) :
    pinVal (w ++ [b]) p = pinVal w p := by
  rcases p with ⟨_|a,s⟩
  · rfl
  · have ha := hp a rfl
    simp [pinVal, List.getElem?_append, ha]

def sourceWires (gs : List Gate) (w : List Bool) :=
  gs.foldl (fun v g => v ++ [g.op.eval (g.inputs.map (fun a => v.getD a false))]) w

def ordinaryGate (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true

theorem compile_suffix (gs : List Gate)
    (fan : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2)
    (d : ℕ) (ps : List Pin) (valid : ∀ p ∈ ps, fitsPin d p) :
    ∃ (net : List SignedGate) (outs : List Pin),
      ordered d net ∧ (∀ p ∈ outs, fitsPin (d + net.length) p) ∧
      net.length = (gs.filter ordinaryGate).length ∧
      ∀ w : List Bool, w.length = d →
        outs.map (pinVal (signedWires net w)) = sourceWires gs (ps.map (pinVal w)) := by
  induction gs generalizing d ps with
  | nil => exact ⟨[], ps, trivial, by simpa using valid, rfl, fun _ _ => rfl⟩
  | cons g gs ih =>
    obtain ⟨op, len⟩ := fan g (by simp)
    have rest := fun h (hh : h ∈ gs) => fan h (List.mem_cons_of_mem _ hh)
    let readPin (i : ℕ) (b : Bool) := (g.inputs[i]?).elim (constant b) (pinAt ps)
    have readValid (i : ℕ) (b : Bool) : fitsPin d (readPin i b) := by
      unfold readPin
      cases g.inputs[i]? with
      | none => exact fits_const _ _
      | some a => exact valid_at valid a
    have binary (s : Bool) (ho : g.op = if s then GateOp.or else GateOp.and) :
        ∃ (net : List SignedGate) (outs : List Pin),
          ordered d net ∧ (∀ p ∈ outs, fitsPin (d + net.length) p) ∧
          net.length = ((g :: gs).filter ordinaryGate).length ∧
          ∀ w : List Bool, w.length = d →
            outs.map (pinVal (signedWires net w)) = sourceWires (g :: gs) (ps.map (pinVal w)) := by
      let pin (i : ℕ) := if s then negate (readPin i (!s)) else readPin i (!s)
      let out : Pin := (some d, s)
      have ok (i : ℕ) : fitsPin d (pin i) := by
        cases s <;> exact readValid i _
      have okOut : ∀ p ∈ ps ++ [out], fitsPin (d+1) p := by
        intro p hp a eqn
        rcases List.mem_append.mp hp with h | h
        · exact Nat.lt_succ_of_lt (valid p h a eqn)
        · obtain rfl : p = out := by simpa using h
          have : d = a := Option.some.inj eqn
          omega
      obtain ⟨net, outs, ord, v, size, works⟩ := ih rest (d+1) (ps ++ [out]) okOut
      refine ⟨(pin 0, pin 1) :: net, outs, ⟨ok 0, ok 1, ord⟩, by simpa only [List.length_cons, Nat.add_right_comm d 1, Nat.add_assoc] using v, ?_, ?_⟩
      · cases s <;> simp [ordinaryGate, ho, size]
      · intro w hw
        let b := pinVal w (pin 0) && pinVal w (pin 1)
        change outs.map (pinVal (signedWires net (w ++ [b]))) = _
        rw [works _ (by simp [hw])]
        change sourceWires gs _ = sourceWires gs _
        congr 1
        rw [List.map_append]
        congr 1
        · apply List.map_congr_left
          intro p hp
          apply val_append
          simpa [hw] using valid p hp
        · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
          have last : pinVal (w ++ [b]) out = Bool.xor s b := by
            simp [pinVal, out, ← hw]
          rw [last]
          have parts : ∀ (l : List ℕ), l.length ≤ 2 → l = [] ∨ (∃ a, l = [a]) ∨ ∃ a c, l = [a,c] := by
            intro l hl
            rcases l with _ | ⟨a, _ | ⟨c, _ | ⟨e,t⟩⟩⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl ⟨_,rfl⟩)
            · exact Or.inr (Or.inr ⟨_,_,rfl⟩)
            · simp at hl
          rcases parts g.inputs len with h | ⟨a,h⟩ | ⟨a,c,h⟩ <;>
            cases s <;> simp [b, pin, readPin, h, ho, GateOp.eval, val_at, val_constant, val_negate]
    rcases op with h | h | h
    · exact binary false h
    · exact binary true h
    · let p := negate (readPin 0 false)
      have ok : ∀ a ∈ ps ++ [p], fitsPin d a := by
        intro a ha
        rcases List.mem_append.mp ha with mem | mem
        · exact valid a mem
        · obtain rfl : a = p := by simpa using mem
          exact readValid 0 false
      obtain ⟨net,outs,ord,v,size,works⟩ := ih rest d (ps ++ [p]) ok
      refine ⟨net,outs,ord,v,by simpa [List.filter_cons, ordinaryGate, h] using size, ?_⟩
      intro w hw
      rw [works w hw]
      change sourceWires gs _ = sourceWires gs _
      congr 1
      rw [List.map_append]
      congr 1
      cases eqn : g.inputs <;> simp [p, readPin, eqn, h, GateOp.eval, val_negate, val_constant, val_at]

theorem signed_bridge (d : ℕ) (C : Circuit) (fan : FanInTwo C) :
    ∃ (net : List SignedGate) (o : ℕ → Pin), ordered d net ∧
      net.length + PEqualNP.NotBracket.notCount C = C.size ∧
      (∀ a, fitsPin (d + net.length) (o a)) ∧
      ∀ (x : Fin d → Bool) (a : ℕ),
        pinVal (signedWires net (List.ofFn x)) (o a) = (C.wires (List.ofFn x)).getD a false := by
  let ps := (List.range d).map literal
  have valid : ∀ p ∈ ps, fitsPin d p := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    intro k eqn
    have : a = k := Option.some.inj eqn
    simpa [← this] using List.mem_range.mp ha
  obtain ⟨net, outs, ord, vo, size, works⟩ := compile_suffix C.gates (by
    intro g hg
    exact fan g hg) d ps valid
  refine ⟨net,pinAt outs,ord,?_,valid_at vo,?_⟩
  · rw [size]
    change (C.gates.filter ordinaryGate).length + (C.gates.filter _).length = C.gates.length
    induction C.gates with
    | nil => rfl
    | cons g gs ih =>
      cases h : g.op <;> simp [ordinaryGate, h] <;> omega
  · intro x a
    rw [val_at, works _ (by simp)]
    have start : ps.map (pinVal (List.ofFn x)) = List.ofFn x := by
      apply List.ext_getElem
      · simp [ps]
      · intro i hi hj
        have lt : i < d := by simpa using hj
        simp [ps, literal, pinVal, lt]
    rw [start]
    rfl

theorem signed_prefix (gs : List SignedGate) (w : List Bool) :
    ∃ t, signedWires gs w = w ++ t := by
  induction gs generalizing w with
  | nil => exact ⟨[], by simp [signedWires]⟩
  | cons g gs ih =>
    obtain ⟨t,ht⟩ := ih (w ++ [pinVal w g.1 && pinVal w g.2])
    exact ⟨_ :: t, by simpa [signedWires, List.append_assoc] using ht⟩


abbrev Ref (ι : Type) := Option (ι ⊕ ℕ)
abbrev Lit (ι : Type) := Ref ι × Bool
abbrev Term (ι : Type) := Bool × Lit ι × Lit ι
abbrev Signals (ι : Type) := ℕ → (ι → Bool) → Bool
def lit {ι} (x : ι → Bool) (v : ℕ → Bool) (p : Lit ι) : Bool :=
  Bool.xor p.2 (p.1.elim false (Sum.elim x v))

def termVal {ι} (x : ι → Bool) (v : ℕ → Bool) (t : Term ι) : Bool :=
  Bool.xor t.1 (lit x v t.2.1 && lit x v t.2.2)

def negBy {ι} (b : Bool) (p : Lit ι) : Lit ι := (p.1,Bool.xor b p.2)

def Prior {ι} (S : Finset ℕ) (t : ℕ) (p : Lit ι) : Prop :=
  ∀ j, p.1 = some (.inr j) → j ∈ S ∧ j < t

def Inside {ι} (S : Finset ℕ) (p : Lit ι) : Prop :=
  ∀ j, p.1 = some (.inr j) → j ∈ S

def TermOk {ι} (S : Finset ℕ) (k : ℕ) (t : Term ι) : Prop :=
  Prior S k t.2.1 ∧ Prior S k t.2.2

def Supports {ι κ : Type} (F : (ι → Bool) → κ → Bool) (S : Finset ℕ) : Prop :=
  ∃ (v : Signals ι) (g : ℕ → Term ι) (o : κ → Lit ι),
    (∀ k ∈ S, TermOk S k (g k)) ∧ (∀ j, Inside S (o j)) ∧
    (∀ k ∈ S, ∀ x, v k x = termVal x (fun t => v t x) (g k)) ∧
    ∀ x j, F x j = lit x (fun t => v t x) (o j)

theorem pin_extends {p : Pin} {w : List Bool} (h : fitsPin w.length p) (tail : List Bool) :
    pinVal (w ++ tail) p = pinVal w p := by
  rcases p with ⟨_|a,s⟩
  · rfl
  · have ha := h a rfl
    simp [pinVal,List.getElem?_append,ha]

theorem signed_gate_eq (gs : List SignedGate) (w : List Bool) (ord : ordered w.length gs)
    (k : ℕ) (hk : k < gs.length) :
    fitsPin (w.length+k) gs[k].1 ∧ fitsPin (w.length+k) gs[k].2 ∧
    (signedWires gs w).getD (w.length+k) false =
      (pinVal (signedWires gs w) gs[k].1 && pinVal (signedWires gs w) gs[k].2) := by
  induction gs generalizing w k with
  | nil => simp at hk
  | cons g gs ih =>
    let b := pinVal w g.1 && pinVal w g.2
    have len : (w ++ [b]).length = w.length+1 := by simp
    have next : ordered (w ++ [b]).length gs := len ▸ ord.2.2
    cases k with
    | zero =>
      obtain ⟨tail,ht⟩ := signed_prefix gs (w ++ [b])
      have h : signedWires (g :: gs) w = w ++ (b :: tail) := by
        simpa only [signedWires,b,List.append_assoc,List.singleton_append] using ht
      refine ⟨ord.1,ord.2.1,?_⟩
      rw [h]
      simp only [Nat.add_zero,List.getElem_cons_zero,pin_extends ord.1,pin_extends ord.2.1]
      simp [List.getD_eq_getElem?_getD,b]
    | succ k =>
      have h := ih (w ++ [b]) next k (by simpa using hk)
      simpa only [len,Nat.add_right_comm w.length 1,Nat.add_assoc,List.getElem_cons_succ,signedWires,b] using h

def sparsePin (d : ℕ) (p : Pin) : Lit (Fin d) :=
  (p.1.map (fun a => if h : a < d then .inl ⟨a,h⟩ else .inr (a-d)),p.2)

theorem sparsePin_prior {d k m : ℕ} {p : Pin} (hk : k ≤ m) (h : fitsPin (d+k) p) :
    Prior (Finset.range m) k (sparsePin d p) := by
  rcases p with ⟨_|a,s⟩
  · simp [sparsePin,Prior]
  · have lt := h a rfl
    by_cases ha : a < d
    · simp [sparsePin,Prior,ha]
    · intro j e
      have : a-d = j := by simpa [sparsePin,ha] using e
      exact ⟨Finset.mem_range.mpr (by omega),by omega⟩

theorem sparsePin_value (d : ℕ) (gs : List SignedGate) (x : Fin d → Bool) (p : Pin) :
    let w := signedWires gs (List.ofFn x)
    pinVal w p = lit x (fun k => w.getD (d+k) false) (sparsePin d p) := by
  dsimp only
  rcases p with ⟨_|a,s⟩
  · rfl
  · by_cases h : a < d
    · obtain ⟨tail,ht⟩ := signed_prefix gs (List.ofFn x)
      have hl : a < (List.ofFn x).length := by simpa using h
      simp only [pinVal,Option.elim_some,ht,List.getD_append _ _ _ _ hl,lit,sparsePin,Option.map_some,
        dite_eq_left h,Sum.elim_inl]
      simp [h]
    · simp [pinVal,lit,sparsePin,h,show d+(a-d)=a by omega]

theorem signed_support {d : ℕ} {κ : Type} (gs : List SignedGate) (ord : ordered d gs)
    (out : κ → Pin) (vo : ∀ j, fitsPin (d+gs.length) (out j)) :
    Supports (fun (x : Fin d → Bool) j => pinVal (signedWires gs (List.ofFn x)) (out j)) (Finset.range gs.length) := by
  let v (k : ℕ) (x : Fin d → Bool) := (signedWires gs (List.ofFn x)).getD (d+k) false
  let gate (k : ℕ) : Term (Fin d) :=
    if h : k < gs.length then (false,sparsePin d gs[k].1,sparsePin d gs[k].2) else (false,(none,false),(none,false))
  refine ⟨v,gate,fun j => sparsePin d (out j),?_,?_,?_,?_⟩
  · intro k hk
    have lt := Finset.mem_range.mp hk
    let w := List.replicate d false
    have len : w.length = d := by simp [w]
    have h := signed_gate_eq gs w (len ▸ ord) k lt
    rw [len] at h
    simpa only [gate,dite_eq_left lt,TermOk] using And.intro (sparsePin_prior lt.le h.1) (sparsePin_prior lt.le h.2.1)
  · intro j k h
    exact (sparsePin_prior (Nat.le_refl _) (vo j) k h).1
  · intro k hk x
    have lt := Finset.mem_range.mp hk
    have h := (signed_gate_eq gs (List.ofFn x) (by simpa using ord) k lt).2.2
    simp only [List.length_ofFn] at h
    simpa only [v,gate,dite_eq_left lt,termVal,Bool.false_xor,← sparsePin_value] using h
  · exact fun x j => sparsePin_value d gs x (out j)

abbrev Input (n : ℕ) := Fin n → Bool
abbrev Test (n : ℕ) := Input n → Prop

def hit {n} (s : Finset (Fin n)) (x : Input n) := ∃ a ∈ s, x a = true
def point {n} (a : Fin n) : Input n := fun b => decide (b = a)
def off {n} (s : Finset (Fin n)) : Input n := fun a => decide (a ∉ s)

theorem hit_point {n} (s : Finset (Fin n)) (a : Fin n) : hit s (point a) ↔ a ∈ s := by
  simp [hit, point]

theorem hit_zero {n} (s : Finset (Fin n)) : ¬ hit s (fun _ => false) := by simp [hit]

theorem hit_one {n} {s : Finset (Fin n)} (hs : 2 ≤ s.card) : hit s (fun _ => true) := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  exact ⟨a,ha,rfl⟩

theorem miss_self {n} (s : Finset (Fin n)) : ¬ hit s (off s) := by simp [hit,off]

theorem hit_except {n} {s : Finset (Fin n)} (hs : 2 ≤ s.card) (a : Fin n) :
    hit s (off {a}) := by
  obtain ⟨p,hp,q,hq,hpq⟩ := Finset.one_lt_card.mp hs
  by_cases h : p = a
  · exact ⟨q,hq,by simp [off,← h,Ne.symm hpq]⟩
  · exact ⟨p,hp,by simp [off,h]⟩

def sturdy {n} (P : Test n) : Prop :=
  (∃ x, P x) ∧ (∃ x, ¬ P x) ∧ (¬ P (fun _ => false) ∨ P (fun _ => true)) ∧
  ∀ a, ∃ x, P x ∧ x a = false

theorem sturdy_hit {n} {s : Finset (Fin n)} (hs : 2 ≤ s.card) : sturdy (hit s) :=
  ⟨⟨_,hit_one hs⟩,⟨_,hit_zero s⟩,Or.inl (hit_zero s),
    fun a => ⟨_,hit_except hs a,by simp [off]⟩⟩

def pinTrue {n} (v : Signals (Fin n)) (p : Lit (Fin n)) (x : Input n) : Prop :=
  lit x (fun t => v t x) p = true

theorem gate_source {n} {v : Signals (Fin n)} {p : Lit (Fin n)} {P : Test n}
    (spec : ∀ x, P x ↔ pinTrue v p x) (hp : sturdy P) : ∃ k, p.1 = some (.inr k) := by
  obtain ⟨⟨u,hu⟩,⟨w,hw⟩,orient,away⟩ := hp
  rcases p with ⟨_|(a|k),s⟩
  · exact (hw ((spec w).mpr ((spec u).mp hu))).elim
  · cases s with
    | false =>
      obtain ⟨x,hx,ha⟩ := away a
      have val := (spec x).mp hx
      simp [pinTrue,lit,ha] at val
    | true =>
      rcases orient with hz | ho
      · exact (hz ((spec _).mpr (by simp [pinTrue,lit]))).elim
      · have val := (spec _).mp ho
        simp [pinTrue,lit] at val
  · exact ⟨k,rfl⟩

def related {n} (P Q : Test n) : Prop :=
  (∀ x, P x ↔ Q x) ∨ (∀ x, P x ↔ ¬ Q x)

abbrev GatePin (n : ℕ) := Lit (Fin n)

def value {n} (v : Signals (Fin n)) (q : GatePin n) (x : Input n) :=
  lit x (fun k => v k x) q

def gpin {n : ℕ} (k : ℕ) : GatePin n := (some (.inr k), false)

def cpin {n : ℕ} (b : Bool) : GatePin n := (none, b)

theorem val_neg {n} (v : Signals (Fin n)) (q : GatePin n) (b : Bool) (x : Input n) :
    value v (negBy b q) x = Bool.xor b (value v q x) := by
  simp [value,lit,negBy]

theorem val_gate {n} (v : Signals (Fin n)) (k : ℕ) (x : Input n) :
    value v (gpin k) x = v k x := by simp [value,gpin,lit]

theorem val_const {n} (v : Signals (Fin n)) (b : Bool) (x : Input n) :
    value v (cpin b) x = b := by simp [value,cpin,lit]

def replacePin {n} (f : ℕ → GatePin n) (q : GatePin n) : GatePin n :=
  match q.1 with
  | some (.inr j) => negBy q.2 (f j)
  | _ => q

theorem replace_spec {n} {v : Signals (Fin n)} {f : ℕ → GatePin n} (q : GatePin n)
    (h : ∀ j, q.1 = some (.inr j) → ∀ x, value v (f j) x = v j x) :
    ∀ x, value v (replacePin f q) x = value v q x := by
  rcases q with ⟨_|(a|j),s⟩
  · exact fun _ => rfl
  · exact fun _ => rfl
  · intro x
    change value v (negBy s (f j)) x = Bool.xor s (v j x)
    rw [val_neg,h j rfl]

theorem replace_prior {n} {J : Finset ℕ} {d : ℕ} {f : ℕ → GatePin n} (q : GatePin n)
    (h : ∀ j, q.1 = some (.inr j) → Prior J d (f j)) :
    Prior J d (replacePin f q) := by
  rcases q with ⟨_|(a|j),s⟩
  · simp [Prior,replacePin]
  · simp [Prior,replacePin]
  · exact h j rfl

def Realizes {n m} (S : Fin m → Finset (Fin n)) (K : Finset ℕ) (v : Signals (Fin n)) :=
  ∃ (g : ℕ → Term (Fin n)) (o : Fin m → GatePin n),
    (∀ k ∈ K, TermOk K k (g k)) ∧ (∀ i, Inside K (o i)) ∧
    (∀ k ∈ K, ∀ x, v k x = termVal x (fun j => v j x) (g k)) ∧
    ∀ i x, hit (S i) x ↔ pinTrue v (o i) x

theorem thin {n m} {S : Fin m → Finset (Fin n)} {K J : Finset ℕ} {v : Signals (Fin n)}
    (net : Realizes S K v) (sub : J ⊆ K)
    (skip : ∀ k ∈ K, k ∉ J → ∃ q : GatePin n, Prior K k q ∧ ∀ x, v k x = value v q x) :
    Realizes S J v ∧ ∀ k ∈ K, ∃ q : GatePin n, Inside J q ∧ ∀ x, value v q x = v k x := by
  classical
  have reps (k : ℕ) (mem : k ∈ K) :
      ∃ q : GatePin n, Prior J (k+1) q ∧ ∀ x, value v q x = v k x := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases keep : k ∈ J
      · exact ⟨gpin k,by simpa [Prior,gpin] using keep,val_gate v k⟩
      obtain ⟨q,pq,eq⟩ := skip k mem keep
      rcases q with ⟨_|(a|j),s⟩
      · exact ⟨_,by simp [Prior],fun x => (eq x).symm⟩
      · exact ⟨_,by simp [Prior],fun x => (eq x).symm⟩
      · obtain ⟨mj,lt⟩ := pq j rfl
        obtain ⟨r,pr,er⟩ := ih j lt mj
        refine ⟨negBy s r,fun l hl => ⟨(pr l hl).1,by have := (pr l hl).2; omega⟩,?_⟩
        intro x
        rw [val_neg,er,eq]
        rfl
  choose r pr er using reps
  let f (j : ℕ) := if h : j ∈ K then r j h else cpin false
  have pv {j} (h : j ∈ K) : Prior J (j+1) (f j) := by simpa [f,h] using pr j h
  have ev {j} (h : j ∈ K) (x) : value v (f j) x = v j x := by simpa [f,h] using er j h x
  obtain ⟨g,o,ok,ends,node,spec⟩ := net
  let rp := replacePin f
  have evalq (q : GatePin n) (inq : Inside K q) := replace_spec (f := f) q (fun j hj => ev (inq j hj))
  have priorq {k} (q : GatePin n) (pq : Prior K k q) : Prior J k (rp q) := by
    apply replace_prior
    intro j hj l hl
    obtain ⟨mj,lt⟩ := pq j hj
    obtain ⟨ml,le⟩ := pv mj l hl
    exact ⟨ml,by omega⟩
  refine ⟨⟨fun k => ((g k).1,rp (g k).2.1,rp (g k).2.2),fun i => rp (o i),?_,?_,?_,?_⟩,?_⟩
  · intro k hk
    exact ⟨priorq _ (ok k (sub hk)).1,priorq _ (ok k (sub hk)).2⟩
  · intro i j hj
    rcases ho : o i with ⟨_|(a|l),s⟩
    · simp [rp,replacePin,ho] at hj
    · simp [rp,replacePin,ho] at hj
    · exact (pv (ends i l (by simp [ho])) j (by simpa [rp,replacePin,ho,negBy] using hj)).1
  · intro k hk x
    obtain ⟨l,r'⟩ := ok k (sub hk)
    rw [node k (sub hk)]
    change _ = Bool.xor _ (value v (rp _) x && value v (rp _) x)
    rw [evalq _ (fun j hj => (l j hj).1),evalq _ (fun j hj => (r' j hj).1)]
    rfl
  · intro i x
    exact (spec i x).trans (by change _ ↔ value v (rp _) x = true; rw [evalq _ (ends i)]; rfl)
  · exact fun k hk => ⟨f k,fun j hj => (pv hk j hj).1,ev hk⟩

def price {n m} (S : Fin m → Finset (Fin n)) := ∑ w, ((S w).card - 1)

def setBit {n} (p : Fin n) (b : Bool) (x : Input n) : Input n :=
  fun a => if a = p then b else x a

def fixPin {n} (p : Fin n) (q : GatePin n) : GatePin n :=
  if q.1 = some (.inl p) then cpin q.2 else q

theorem fix_val {n} (p : Fin n) (v : Signals (Fin n)) (q : GatePin n) (x : Input n) :
    value (fun k y => v k (setBit p false y)) (fixPin p q) x = value v q (setBit p false x) := by
  rcases q with ⟨_|(a|k),s⟩
  · simp [fixPin,value,lit]
  · by_cases e : a = p <;> simp [fixPin,value,lit,setBit,e,cpin]
  · simp [fixPin,value,lit]

def reader {n} (p : Fin n) (t : Term (Fin n)) :=
  t.2.1.1 = some (.inl p) ∨ t.2.2.1 = some (.inl p)

theorem fix_src {n} {p : Fin n} {q : GatePin n} {k : ℕ}
    (h : (fixPin p q).1 = some (.inr k)) : q.1 = some (.inr k) := by
  unfold fixPin at h
  split at h
  · contradiction
  · exact h

theorem fix_hit {n} (s : Finset (Fin n)) (p : Fin n) (x : Input n) :
    hit (s.erase p) x ↔ hit s (setBit p false x) := by
  constructor
  · rintro ⟨a,ha,e⟩
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp ha
    exact ⟨a,mem,by simp [setBit,ne,e]⟩
  · rintro ⟨a,ha,e⟩
    by_cases ne : a = p
    · simp [setBit,ne] at e
    · exact ⟨a,Finset.mem_erase.mpr ⟨ne,ha⟩,by simpa [setBit,ne] using e⟩

theorem fold_const {n} {v : Signals (Fin n)} {K : Finset ℕ} {k : ℕ} {l r : GatePin n}
    (s : Bool) (pl : Prior K k l) (pr : Prior K k r) (c : l.1 = none ∨ r.1 = none) :
    ∃ q : GatePin n, Prior K k q ∧ ∀ x, termVal x (fun j => v j x) (s,l,r) = value v q x := by
  have leftc (a b : GatePin n) (pb : Prior K k b) (h : a.1 = none) :
      ∃ q : GatePin n, Prior K k q ∧ ∀ x,
        Bool.xor s (value v a x && value v b x) = value v q x := by
    rcases a with ⟨_,t⟩
    cases h
    cases t with
    | false => exact ⟨cpin s,by simp [Prior,cpin],fun x => by simp [value,lit,cpin]⟩
    | true => exact ⟨negBy s b,pb,fun x => by rw [val_neg]; simp [value,lit]⟩
  rcases c with h | h
  · exact leftc l r pr h
  · obtain ⟨q,pq,eq⟩ := leftc r l pl h
    exact ⟨q,pq,fun x => by simpa only [termVal,value,Bool.and_comm] using eq x⟩

section

open scoped Classical

theorem restrict_net {n m} {S : Fin m → Finset (Fin n)} {K : Finset ℕ} {v : Signals (Fin n)}
    (g : ℕ → Term (Fin n)) (o : Fin m → GatePin n)
    (ok : ∀ k ∈ K, TermOk K k (g k)) (ends : ∀ i, Inside K (o i))
    (node : ∀ k ∈ K, ∀ x, v k x = termVal x (fun j => v j x) (g k))
    (spec : ∀ i x, hit (S i) x ↔ pinTrue v (o i) x) (p : Fin n) :
    let J := K.filter (fun k => ¬ reader p (g k))
    let v' := fun k x => v k (setBit p false x)
    Realizes (fun i => (S i).erase p) J v' ∧
      ∀ k ∈ K, ∃ q : GatePin n, Inside J q ∧ ∀ x, value v' q x = v' k x := by
  intro J v'
  let g' (k : ℕ) : Term (Fin n) := ((g k).1,fixPin p (g k).2.1,fixPin p (g k).2.2)
  have ok' (k) (hk : k ∈ K) : TermOk K k (g' k) :=
    ⟨fun j hj => (ok k hk).1 j (fix_src hj),fun j hj => (ok k hk).2 j (fix_src hj)⟩
  have nd (k) (hk : k ∈ K) (x) : v' k x = termVal x (fun j => v' j x) (g' k) := by
    rw [show v' k x = _ from node k hk (setBit p false x)]
    change _ = Bool.xor _ (value (fun j y => v j (setBit p false y)) (fixPin p _) x &&
      value (fun j y => v j (setBit p false y)) (fixPin p _) x)
    rw [fix_val,fix_val]
    rfl
  apply thin (K := K) (J := J) (v := v')
  · refine ⟨g',fun i => fixPin p (o i),ok',fun i j hj => ends i j (fix_src hj),nd,?_⟩
    intro i x
    apply (fix_hit _ _ _).trans
    apply (spec i _).trans
    change _ ↔ value (fun j y => v j (setBit p false y)) (fixPin p _) x = true
    rw [fix_val]
    rfl
  · exact Finset.filter_subset _ _
  · intro k hk no
    have rd : reader p (g k) := by simpa [J,hk] using no
    have c : (g' k).2.1.1 = none ∨ (g' k).2.2.1 = none := by
      rcases rd with h | h
      · exact Or.inl (by simp [g',fixPin,h,cpin])
      · exact Or.inr (by simp [g',fixPin,h,cpin])
    obtain ⟨q,hq,e⟩ := fold_const (v := v') (g' k).1 (ok' k hk).1 (ok' k hk).2 c
    exact ⟨q,hq,fun x => (nd k hk x).trans (e x)⟩

def liveRows {n m} (S : Fin m → Finset (Fin n)) (p : Fin n) :=
  Finset.univ.filter (fun w => p ∈ S w ∧ 2 ≤ (S w).card)

theorem price_erase {n m} (S : Fin m → Finset (Fin n)) (p : Fin n) :
    price (fun w => (S w).erase p) + (liveRows S p).card = price S := by
  unfold price liveRows
  rw [Finset.card_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : p ∈ S w
  · rw [Finset.card_erase_of_mem h]
    simp only [h,true_and]
    split <;> omega
  · simp [h]

end

theorem bit_hit {n} {s : Finset (Fin n)} {a : Fin n} (ha : a ∈ s) (x : Input n) :
    hit s (setBit a true x) := ⟨a,ha,by simp [setBit]⟩

def agreeAway {n} (p : Fin n) (x y : Input n) := ∀ a, a ≠ p → x a = y a

theorem val_agree {n} {v : Signals (Fin n)} {p : Fin n} {x y : Input n}
    (away : agreeAway p x y) (q : GatePin n) (raw : q.1 ≠ some (.inl p))
    (prev : ∀ j, q.1 = some (.inr j) → v j x = v j y) : value v q x = value v q y := by
  rcases q with ⟨_|(a|j),s⟩
  · rfl
  · have ne : a ≠ p := fun e => raw (by simp [e])
    simp [value,lit,away a ne]
  · simp [value,lit,prev j rfl]

theorem propagate {n} {v : Signals (Fin n)} {K : Finset ℕ} {g : ℕ → Term (Fin n)}
    (ok : ∀ k ∈ K, TermOk K k (g k))
    (node : ∀ k ∈ K, ∀ x, v k x = termVal x (fun j => v j x) (g k))
    {p : Fin n} {x y : Input n} (away : agreeAway p x y) {d : ℕ}
    (fixed : ∀ k ∈ K, k < d → reader p (g k) → v k x = v k y)
    (k : ℕ) (mem : k ∈ K) (lt : k < d) : v k x = v k y := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases rd : reader p (g k)
    · exact fixed k mem lt rd
    have same (q : GatePin n) (pq : Prior K k q) (no : q.1 ≠ some (.inl p)) :
        value v q x = value v q y := by
      apply val_agree away q no
      intro j hj
      obtain ⟨mj,le⟩ := pq j hj
      exact ih j le mj (le.trans lt)
    rw [node k mem x,node k mem y]
    change Bool.xor _ (value v _ x && value v _ x) = Bool.xor _ (value v _ y && value v _ y)
    rw [same _ (ok k mem).1 (fun h => rd (Or.inl h)),same _ (ok k mem).2 (fun h => rd (Or.inr h))]

theorem detect {n m} {v : Signals (Fin n)} {K : Finset ℕ} {g : ℕ → Term (Fin n)}
    {S : Fin m → Finset (Fin n)} {o : Fin m → GatePin n}
    (ok : ∀ k ∈ K, TermOk K k (g k)) (ends : ∀ i, Inside K (o i))
    (node : ∀ k ∈ K, ∀ x, v k x = termVal x (fun j => v j x) (g k))
    (spec : ∀ i x, hit (S i) x ↔ pinTrue v (o i) x)
    {p : Fin n} {w : Fin m} (live : w ∈ liveRows S p) (x : Input n)
    (miss : ¬ hit ((S w).erase p) x) :
    ∃ k ∈ K, reader p (g k) ∧ v k (setBit p false x) ≠ v k (setBit p true x) := by
  classical
  obtain ⟨mem,large⟩ := (Finset.mem_filter.mp live).2
  obtain ⟨j,src⟩ := gate_source (spec w) (sturdy_hit large)
  have on := (spec w _).mp (bit_hit mem x)
  have off := fun e => miss ((fix_hit _ _ _).mpr ((spec w _).mpr e))
  by_contra! fixed
  have eq := propagate ok node (p := p) (x := setBit p false x) (y := setBit p true x)
    (fun a ha => by simp [setBit,ha]) (d := j+1) (fun k hk _ => fixed k hk) j (ends w j src) (by omega)
  apply off
  simpa only [pinTrue,lit,src,Option.elim_some,Sum.elim_inr,eq] using on

def irredundant {n} (K : Finset ℕ) (v : Signals (Fin n)) :=
  ∀ k ∈ K, ∀ q : GatePin n, Prior K k q → ¬ ∀ x, v k x = value v q x

theorem minimize {n m} {S : Fin m → Finset (Fin n)} (K : Finset ℕ) (v : Signals (Fin n))
    (net : Realizes S K v) :
    ∃ J : Finset ℕ, J.card ≤ K.card ∧ Realizes S J v ∧ irredundant J v := by
  classical
  induction K using Finset.strongInduction with
  | H K ih =>
    by_cases clean : irredundant K v
    · exact ⟨K,le_rfl,net,clean⟩
    unfold irredundant at clean
    push Not at clean
    obtain ⟨k,hk,q,pq,eq⟩ := clean
    have sub := Finset.erase_ssubset hk
    have small := (thin net (Finset.erase_subset k K) (by
      intro j hj no
      obtain rfl : j = k := by simpa [hj] using no
      exact ⟨q,pq,eq⟩)).1
    obtain ⟨J,le,hnet,ir⟩ := ih (K.erase k) sub small
    exact ⟨J,le.trans (Finset.card_le_card sub.subset),hnet,ir⟩

theorem double_raw {n} {v : Signals (Fin n)} {K : Finset ℕ} {k : ℕ}
    (clean : irredundant K v) (hk : k ∈ K) (p : Fin n) (s a b : Bool)
    (nd : ∀ x, v k x = Bool.xor s (Bool.xor a (x p) && Bool.xor b (x p))) : False := by
  have raw (t : Bool) := clean k hk (some (.inl p),t) (by simp [Prior])
  have cst (t : Bool) := clean k hk (cpin t) (by simp [Prior,cpin])
  by_cases e : a = b
  · subst b
    apply raw (Bool.xor s a)
    intro x
    rw [nd]
    simp [value,lit]
  · apply cst s
    intro x
    rw [nd,val_const]
    cases a <;> cases b <;> simp_all

theorem other_pin {n} {v : Signals (Fin n)} {K : Finset ℕ} {k : ℕ} {p : Fin n}
    (clean : irredundant K v) (hk : k ∈ K) (t : Term (Fin n)) (ok : TermOk K k t)
    (nd : ∀ x, v k x = termVal x (fun j => v j x) t) (read : reader p t) :
    ∃ b : GatePin n, Prior K k b ∧ b.1 ≠ some (.inl p) ∧ (∃ x, value v b x = false) ∧
      ∀ x, value v b x = false → v k x = t.1 := by
  have pick (a b : GatePin n) (pa : Prior K k a) (pb : Prior K k b) (ra : a.1 = some (.inl p))
      (rule : ∀ x, v k x = Bool.xor t.1 (value v a x && value v b x)) :
      b.1 ≠ some (.inl p) ∧ (∃ x, value v b x = false) ∧
        ∀ x, value v b x = false → v k x = t.1 := by
    refine ⟨?_,?_,fun x h => by simp [rule,h]⟩
    · intro rb
      apply double_raw clean hk p t.1 a.2 b.2
      simpa only [value,lit,ra,rb,Option.elim_some,Sum.elim_inl] using rule
    · by_contra! always
      apply clean k hk (negBy t.1 a) pa
      intro x
      simp [rule,always,val_neg]
  rcases read with ra | rb
  · exact ⟨t.2.2,ok.2,pick _ _ ok.1 ok.2 ra nd⟩
  · exact ⟨t.2.1,ok.1,pick _ _ ok.2 ok.1 rb (fun x =>
      by simpa only [value,termVal,Bool.and_comm] using nd x)⟩

theorem erased_pair {n m} {S : Fin m → Finset (Fin n)}
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) (p : Fin n) (i j : Fin m) (ne : i ≠ j) :
    ((S i).erase p ∩ (S j).erase p).card ≤ 1 :=
  (Finset.card_le_card (Finset.inter_subset_inter (Finset.erase_subset ..) (Finset.erase_subset ..))).trans
    (pair i j ne)

theorem small_misses {n m} {S : Fin m → Finset (Fin n)} {p : Fin n}
    (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) (many : 1 < (liveRows S p).card)
    (z : Input n) (small : z = (fun _ => false) ∨ ∃ a, z = point a) :
    ∃ w ∈ liveRows S p, ¬ hit ((S w).erase p) z := by
  obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp many
  rcases small with rfl | ⟨a,rfl⟩
  · exact ⟨i,hi,hit_zero _⟩
  · by_contra! allHit
    obtain ⟨ap,ai⟩ := Finset.mem_erase.mp ((hit_point _ _).mp (allHit i hi))
    obtain ⟨_,aj⟩ := Finset.mem_erase.mp ((hit_point _ _).mp (allHit j hj))
    exact ap (Finset.card_le_one.mp (pair i j ne) a (Finset.mem_inter.mpr ⟨ai,aj⟩) p
      (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2.1,(Finset.mem_filter.mp hj).2.1⟩))

def orChain (start first : ℕ) (rest : List ℕ) : List Gate :=
  rest.foldl
    (fun gs v => gs ++ [⟨GateOp.or, [if gs.length = 0 then first else start + gs.length - 1, v]⟩])
    []

def chainOut (start first : ℕ) (rest : List ℕ) : ℕ :=
  if rest.length = 0 then first else start + rest.length - 1

def run (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = run C.gates x := rfl

theorem run_append (a b : List Gate) (w : List Bool) : run (a ++ b) w = run b (run a w) := by
  unfold run; rw [List.foldl_append]

theorem run_nil (w : List Bool) : run [] w = w := rfl

theorem run_singleton (g : Gate) (w : List Bool) :
    run [g] w = w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)] := rfl

theorem run_prefix (gs : List Gate) :
    ∀ w : List Bool, ∃ t, run gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [run]⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, ?_⟩
    · rw [show g :: gs = [g] ++ gs from rfl, run_append, run_singleton, ht]; simp
    · simp [hl]

theorem run_length (gs : List Gate) (w : List Bool) : (run gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := run_prefix gs w
  rw [ht, List.length_append, hl]

theorem getD_run (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (run gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := run_prefix gs w
  rw [ht]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem getD_snoc_length (l : List Bool) (a : Bool) : (l ++ [a]).getD l.length false = a := by
  simp

theorem eval_or2 (a b : Bool) : GateOp.eval GateOp.or [a, b] = (a || b) := by
  cases a <;> cases b <;> rfl

theorem orChain_snoc_aux (s f : ℕ) (r : List ℕ) (v : ℕ) :
    orChain s f (r ++ [v]) = orChain s f r ++
      [⟨GateOp.or, [if (orChain s f r).length = 0 then f else s + (orChain s f r).length - 1, v]⟩] := by
  unfold orChain; rw [List.foldl_append]; rfl

theorem orChain_length (s f : ℕ) (r : List ℕ) : (orChain s f r).length = r.length := by
  induction r using List.reverseRecOn with
  | nil => rfl
  | append_singleton r v ih => rw [orChain_snoc_aux]; simp [ih]

theorem orChain_snoc (s f : ℕ) (r : List ℕ) (v : ℕ) :
    orChain s f (r ++ [v]) = orChain s f r ++ [⟨GateOp.or, [chainOut s f r, v]⟩] := by
  rw [orChain_snoc_aux, orChain_length]; rfl

theorem orChain_ops (s f : ℕ) (r : List ℕ) :
    ∀ g ∈ orChain s f r, g.op = GateOp.or ∧ g.inputs.length = 2 := by
  induction r using List.reverseRecOn with
  | nil => intro g hg; simp [orChain] at hg
  | append_singleton r v ih =>
    intro g hg
    rw [orChain_snoc, List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact ih g hg
    · exact ⟨rfl, rfl⟩

theorem chainOut_lt (s f : ℕ) (r : List ℕ) (_hf : f < s) : chainOut s f r < s + r.length := by
  unfold chainOut; split <;> omega

theorem orChain_eval (s f : ℕ) (r : List ℕ) (w : List Bool) (hw : w.length = s) (hf : f < s)
    (hr : ∀ v ∈ r, v < s) :
    (run (orChain s f r) w).getD (chainOut s f r) false =
      (w.getD f false || r.any (fun v => w.getD v false)) := by
  induction r using List.reverseRecOn with
  | nil => simp [orChain, run_nil, chainOut]
  | append_singleton r v ih =>
    have hr' : ∀ u ∈ r, u < s := fun u hu => hr u (List.mem_append_left _ hu)
    have hv : v < s := hr v (by simp)
    rw [orChain_snoc, run_append, run_singleton]
    have hlen : (run (orChain s f r) w).length = s + r.length := by
      rw [run_length, orChain_length, hw]
    have hco : chainOut s f (r ++ [v]) = (run (orChain s f r) w).length := by
      rw [hlen]; simp [chainOut]
    rw [hco, getD_snoc_length]
    have hv' : (run (orChain s f r) w).getD v false = w.getD v false :=
      getD_run _ _ _ (by omega)
    simp only [List.map_cons, List.map_nil, eval_or2]
    rw [ih hr', hv', List.any_append]
    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc]

theorem net_bound {n m} (S : Fin m → Finset (Fin n)) (K : Finset ℕ) (v : Signals (Fin n))
    (net : Realizes S K v) (pair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    (degree : ∀ p, (Finset.univ.filter (fun i => p ∈ S i)).card ≤ 2) :
    price S ≤ K.card := by
  classical
  obtain ⟨H,le,run,clean⟩ := minimize K v net
  obtain ⟨g,o,ok,ends,node,spec⟩ := run
  by_cases ne : H.Nonempty
  · let k := H.min' ne
    have hk : k ∈ H := Finset.min'_mem _ _
    have raw (q : GatePin n) (pr : Prior H k q) (j : ℕ) : q.1 ≠ some (.inr j) := by
      intro eq
      obtain ⟨hj,lt⟩ := pr j eq
      exact (Nat.not_lt_of_ge (Finset.min'_le _ _ hj)) lt
    obtain ⟨pl,pr⟩ := ok k hk
    have nc : (g k).2.1.1 ≠ none := by
      intro e
      obtain ⟨q,pq,ev⟩ := fold_const (v := v) (g k).1 pl pr (Or.inl e)
      exact clean k hk q pq (fun x => (node k hk x).trans (ev x))
    obtain ⟨p,rp⟩ : ∃ p, (g k).2.1.1 = some (.inl p) := by
      cases e : (g k).2.1.1 with
      | none => exact (nc e).elim
      | some a => cases a with
        | inl p => exact ⟨p,rfl⟩
        | inr j => exact (raw _ pl j e).elim
    let A := H.filter (fun j => reader p (g j))
    let J := H.filter (fun j => ¬ reader p (g j))
    have rd : reader p (g k) := Or.inl rp
    have ka : k ∈ A := Finset.mem_filter.mpr ⟨hk,rd⟩
    have pos := Finset.card_pos.mpr ⟨k,ka⟩
    have part : A.card + J.card = H.card := Finset.card_filter_add_card_filter_not _
    let R (i : Fin m) := (S i).erase p
    have deg (q : Fin n) : (Finset.univ.filter (fun i => q ∈ R i)).card ≤ 2 := by
      apply le_trans (Finset.card_le_card _) (degree q)
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_of_mem_erase (Finset.mem_filter.mp hi).2⟩
    have ⟨cut,_⟩ := restrict_net g o ok ends node spec p
    have smaller := net_bound R J _ cut (erased_pair pair p) deg
    have cost : price R + (liveRows S p).card = price S := price_erase _ _
    have cap : (liveRows S p).card ≤ 2 := by
      apply le_trans (Finset.card_le_card _) (degree p)
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
    by_contra! short
    have many : 1 < (liveRows S p).card := by omega
    have one : A.card ≤ 1 := by omega
    obtain ⟨b,pb,bp,⟨x,bx⟩,force⟩ := other_pin clean hk _ (ok k hk) (node k hk) rd
    obtain ⟨z,small,zero⟩ : ∃ z : Input n,
        (z = (fun _ => false) ∨ ∃ a, z = point a) ∧
        ∀ t, value v b (setBit p t z) = false := by
      rcases b with ⟨_|(a|j),s⟩
      · exact ⟨_,Or.inl rfl,fun _ => bx⟩
      · have ap : a ≠ p := by rintro rfl; exact bp rfl
        cases s with
        | false => exact ⟨_,Or.inl rfl,fun _ => by simp [value,lit,setBit,ap]⟩
        | true => exact ⟨_,Or.inr ⟨a,rfl⟩,fun _ => by simp [value,lit,setBit,ap,point]⟩
      · exact (raw _ pb j rfl).elim
    obtain ⟨i,hi,miss⟩ := small_misses pair many z small
    obtain ⟨j,hj,read,diff⟩ := detect ok ends node spec hi z miss
    obtain rfl : j = k := Finset.card_le_one.mp one j (Finset.mem_filter.mpr ⟨hj,read⟩) k ka
    exact diff ((force _ (zero false)).trans (force _ (zero true)).symm)
  · have allSmall (i : Fin m) : (S i).card ≤ 1 := by
      by_contra! big
      obtain ⟨j,eq⟩ := gate_source (spec i) (sturdy_hit big)
      exact ne ⟨j,ends i j eq⟩
    simp [price,fun i => Nat.sub_eq_zero_of_le (allSmall i)]
termination_by K.card
decreasing_by change J.card < K.card; omega

theorem rowChain {n} (T : Finset (Fin n)) (big : 2 ≤ T.card) (base : ℕ) (hb : n ≤ base) :
    ∃ (gs : List Gate) (out : ℕ), FanInTwo ⟨gs,0⟩ ∧ gs.length = T.card - 1 ∧
      base ≤ out ∧ out < base + gs.length ∧
      ∀ (x : Input n) (w : List Bool), w.length = base → (∀ i : Fin n, w.getD i.val false = x i) →
        (run gs w).getD out false = decide (∃ i ∈ T, x i = true) := by
  classical
  cases e : T.toList with
  | nil => have := T.length_toList; simp [e] at this; omega
  | cons a t =>
    let r := t.map Fin.val
    have len : t.length + 1 = T.card := by simpa [e] using T.length_toList
    have rl : r.length = t.length := by simp [r]
    refine ⟨orChain base a.val r,chainOut base a.val r,?_,?_,?_,?_,?_⟩
    · intro g hg
      obtain ⟨op,sz⟩ := orChain_ops _ _ _ g hg
      simp [op,sz]
    · rw [orChain_length,rl]; omega
    · simp only [chainOut,rl]; split <;> omega
    · rw [orChain_length]; exact chainOut_lt _ _ _ (by omega)
    · intro x w hw eq
      rw [orChain_eval _ _ _ _ hw (by omega) (by
        intro u hu; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu; omega)]
      apply Bool.eq_iff_iff.mpr
      simp [r,List.any_eq_true,← Finset.mem_toList,e]
      simp only [List.getD_eq_getElem?_getD] at eq
      simp only [eq]

theorem build {n m} (S : Fin m → Finset (Fin n)) (big : ∀ i, 2 ≤ (S i).card) :
    ∃ (gs : List Gate) (o : Fin m → ℕ), FanInTwo ⟨gs,0⟩ ∧ gs.length = price S ∧
      (∀ i, n ≤ o i ∧ o i < n + gs.length) ∧
      ∀ (x : Input n) i, (run gs (List.ofFn x)).getD (o i) false = decide (∃ a ∈ S i, x a = true) := by
  induction m with
  | zero => exact ⟨[],Fin.elim0,by simp [FanInTwo],by simp [price],fun i => i.elim0,fun _ i => i.elim0⟩
  | succ m ih =>
    obtain ⟨gs,o,fan,len,bounds,eval⟩ := ih (fun i => S i.castSucc) (fun i => big _)
    obtain ⟨tail,last,ok,sz,lo,hi,ev⟩ := rowChain (S (Fin.last m)) (big _) (n+gs.length) (by omega)
    refine ⟨gs ++ tail,Fin.lastCases last o,?_,?_,?_,?_⟩
    · intro g hg
      rcases List.mem_append.mp hg with h | h
      · exact fan g h
      · exact ok g h
    · simp [price,Fin.sum_univ_castSucc,List.length_append,len,price,sz]
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [Nat.add_assoc] using And.intro (by omega : n ≤ last) hi
      · have := bounds j
        simp only [Fin.lastCases_castSucc,List.length_append]; omega
    · intro x i
      rw [run_append]
      have wl : (run gs (List.ofFn x)).length = n + gs.length := by simp [run_length]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.lastCases_last]
        apply ev x _ wl
        intro a; rw [getD_run]; all_goals simp
      · simp only [Fin.lastCases_castSucc]
        rw [getD_run _ _ _ (wl ▸ (bounds j).2)]
        exact eval x j

end PEqualNP.Outside.L_meta_626

open PEqualNP.Outside.L_meta_626

theorem PEqualNP.Outside.L_meta_626 : (∀ (n k s : ℕ) (S : Fin k → Finset (Fin n)), (∀ j, 2 ≤ (S j).card) → (∀ j j', j ≠ j' → (S j ∩ S j').card ≤ 1) → (∀ i : Fin n, (Finset.univ.filter (fun j => i ∈ S j)).card ≤ 2) → ((∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ s ∧ ∃ o : Fin k → ℕ, Function.Injective o ∧ (∀ j, n ≤ o j ∧ o j < n + C.size) ∧ ∀ (x : Fin n → Bool) (j : Fin k), (C.wires (List.ofFn x)).getD (o j) false = decide (∃ i ∈ S j, x i = true)) ↔ Finset.univ.sum (fun j => (S j).card) ≤ s + k)) := by
  classical
  intro n k s S big pair degree
  have total : price S + k = ∑ i, (S i).card := by
    calc
      price S + k = (∑ i, ((S i).card - 1)) + ∑ _i : Fin k, 1 := by simp [price]
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by have := big i; omega)
  constructor
  · rintro ⟨C,fan,size,o,_,_,ev⟩
    obtain ⟨gs,pins,ord,sz,bounds,valeq⟩ := signed_bridge n C fan
    obtain ⟨v,g,out,ok,ends,node,output⟩ := signed_support gs ord
      (fun i => pins (o i)) (fun i => bounds (o i))
    have net : Realizes S (Finset.range gs.length) v := by
      refine ⟨g,out,ok,ends,node,?_⟩
      intro i x
      unfold pinTrue
      rw [← output]
      change _ ↔ pinVal _ (pins (o i)) = true
      rw [valeq,ev]; simp [hit]
    have lb := net_bound S _ _ net pair degree
    rw [Finset.card_range] at lb
    omega
  · intro h
    obtain ⟨gs,o,fan,len,bounds,ev⟩ := build S big
    refine ⟨⟨gs,0⟩,fan,by change gs.length ≤ s; omega,o,?_,bounds,ev⟩
    intro i j same
    by_contra ne
    have sub : S i ⊆ S j := by
      intro a ha
      have e := (ev (point a) i).symm.trans (same ▸ ev (point a) j)
      exact (hit_point _ _).mp ((decide_eq_decide.mp e).mp ((hit_point _ _).mpr ha))
    have small := pair i j ne
    rw [Finset.inter_eq_left.mpr sub] at small
    have := big i
    omega
