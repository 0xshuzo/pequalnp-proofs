import PEqualNP.Defs

namespace SignedBoundary9737
abbrev Signal (X : Type) := X → Bool
def Improves {X : Type} (target : Signal X) (a b : Signal X) : Prop :=
  (∀ x, target x = true → a x = true → b x = true) ∧
  (∀ x, target x = false → b x = true → a x = true)

theorem refl {X : Type} (t a : Signal X) : Improves t a a :=
  ⟨fun _ _ => id,fun _ _ => id⟩
theorem trans {X : Type} {t a b c : Signal X} (ab : Improves t a b) (bc : Improves t b c) :
    Improves t a c := ⟨fun x hx ha => bc.1 x hx (ab.1 x hx ha),
                        fun x hx hc => ab.2 x hx (bc.2 x hx hc)⟩

def gate (op a b : Bool) := if op then a || b else a && b
theorem gate_mono (op a b c d : Bool)
    (ac : a = true → c = true) (bd : b = true → d = true)
    (yes : gate op a b = true) : gate op c d = true := by
  cases op <;> cases a <;> cases b <;> cases c <;> cases d <;> simp_all [gate]
theorem combine {X : Type} {t a b c d : Signal X} (op : Bool)
    (ac : Improves t a c) (bd : Improves t b d) :
    Improves t (fun x => gate op (a x) (b x)) (fun x => gate op (c x) (d x)) :=
  ⟨fun x hx => gate_mono _ _ _ _ _ (ac.1 x hx) (bd.1 x hx),
   fun x hx => gate_mono _ _ _ _ _ (ac.2 x hx) (bd.2 x hx)⟩

theorem result {X : Type} {t a : Signal X} (h : Improves t t a) : a = t := by
  funext x
  cases e : t x with
  | true => exact h.1 x e e
  | false =>
    cases z : a x with
    | false => rfl
    | true => have bad := h.2 x e z; simp [e] at bad
end SignedBoundary9737

namespace SignedBoundary9737
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def joint {X : Type} (t a b : Signal X) : Signal X :=
  fun x => if t x then a x || b x else a x && b x

theorem supplier {X : Type} (t a b z : Signal X) :
    Improves t (joint t a b) z ↔ Improves t a z ∧ Improves t b z := by
  constructor
  · intro h
    constructor
    · constructor
      · intro x hx ha; exact h.1 x hx (by simp [joint,hx,ha])
      · intro x hx hz
        have both := h.2 x hx hz
        have both' : a x = true ∧ b x = true := by simpa [joint,hx] using both
        exact both'.1
    · constructor
      · intro x hx hb; exact h.1 x hx (by simp [joint,hx,hb])
      · intro x hx hz
        have both := h.2 x hx hz
        have both' : a x = true ∧ b x = true := by simpa [joint,hx] using both
        exact both'.2
  · rintro ⟨ha,hb⟩
    constructor
    · intro x hx hh
      have e : a x = true ∨ b x = true := by simpa [joint,hx] using hh
      exact e.elim (ha.1 x hx) (hb.1 x hx)
    · intro x hx hz
      simp [joint,hx,ha.2 x hx hz,hb.2 x hx hz]

inductive Plan {X : Type} (t : Signal X) (raw : Set (Signal X)) : Nat → Set (Signal X) → Prop where
  | start : Plan t raw 0 raw
  | buy {k old} (p : Plan t raw k old) {a b : Signal X} (la : a∈old) (lb : b∈old)
      (op : Bool) (outputs : Set (Signal X))
      (guarded : ∀ r∈outputs, Improves t r (fun x => gate op (a x) (b x))) :
      Plan t raw (k+1) (old ∪ outputs)

def realGate (op : Bool) (a b : Nat) : Gate := ⟨if op then .or else .and,[a,b]⟩
def vwire {X : Type} (input : X → List Bool) (gs : List Gate) (i : Nat) : Signal X :=
  fun x => (⟨gs,i⟩ : Circuit).eval (input x)

theorem wlen (gs : List Gate) (input : List Bool) :
    ((⟨gs,0⟩ : Circuit).wires input).length = input.length + gs.length := by
  induction gs generalizing input with
  | nil => simp [Circuit.wires]
  | cons g gs ih =>
    change ((⟨gs,0⟩ : Circuit).wires (input ++ [_])).length = _
    rw [ih]; simp; omega

theorem appendPreserves (w : List Bool) (z : Bool) (i : Nat) (within : i < w.length) :
    (w ++ [z]).getD i false = w.getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left within]

theorem keep {X : Type} (input : X → List Bool) (n : Nat) (width : ∀ x, (input x).length=n)
    (gs : List Gate) (u : Gate) (i : Nat) (hi : i < n + gs.length) :
    vwire input (gs++[u]) i = vwire input gs i := by
  funext x
  have sz := wlen gs (input x)
  rw [width] at sz
  have bound : i < ((⟨gs,0⟩ : Circuit).wires (input x)).length := by omega
  simp only [vwire,Circuit.eval,Circuit.wires,List.foldl_append,List.foldl_cons,List.foldl_nil]
  let w := (⟨gs,0⟩ : Circuit).wires (input x)
  change (w ++ [_]).getD i false = w.getD i false
  exact appendPreserves w _ i bound

theorem fresh {X : Type} (input : X → List Bool) (n : Nat) (width : ∀ x, (input x).length=n)
    (gs : List Gate) (op : Bool) (a b : Nat) :
    vwire input (gs++[realGate op a b]) (n+gs.length) =
    fun x => gate op (vwire input gs a x) (vwire input gs b x) := by
  funext x
  let w := (⟨gs,0⟩ : Circuit).wires (input x)
  have sz : w.length = n+gs.length := (wlen gs (input x)).trans (by rw [width])
  simp only [vwire,Circuit.eval,Circuit.wires,List.foldl_append,List.foldl_cons,List.foldl_nil]
  change ((w ++ [(realGate op a b).op.eval ((realGate op a b).inputs.map fun j => w.getD j false)])).getD
    (n+gs.length) false = gate op (w.getD a false) (w.getD b false)
  rw [←sz]
  cases op <;> simp [realGate,gate,GateOp.eval,List.getD_eq_getElem?_getD]

theorem physical {X : Type} (input : X → List Bool) (n : Nat) (width : ∀ x, (input x).length=n)
    {t : Signal X} {raw bank : Set (Signal X)} {k : Nat} (p : Plan t raw k bank)
    (start : ∀ q∈raw, ∃ i<n, Improves t q (vwire input [] i)) :
    ∃ gs : List Gate, gs.length = k ∧ Monotone2 (⟨gs,0⟩ : Circuit) ∧
      ∀ q∈bank, ∃ i<n+k, Improves t q (vwire input gs i) := by
  induction p with
  | start => exact ⟨[],rfl,by simp [Monotone2],by simpa using start⟩
  | @buy k old p a b ha hb op outputs guarded ih =>
    obtain ⟨gs,len,legal,provided⟩ := ih
    obtain ⟨i,hi,ac⟩ := provided a ha
    obtain ⟨j,hj,bd⟩ := provided b hb
    let g := realGate op i j
    refine ⟨gs++[g],by simp [len],?_,?_⟩
    · intro u hu
      change u ∈ gs ++ [g] at hu
      rcases List.mem_append.mp hu with h|h
      · exact legal u h
      · have e : u=g := by simpa using h
        subst u
        cases op <;> simp [g,realGate]
    · intro q hq
      rcases hq with old|made
      · obtain ⟨l,hl,hw⟩ := provided q old
        refine ⟨l,by omega,?_⟩
        rw [keep input n width gs g l (by omega)]; exact hw
      · refine ⟨n+gs.length,by omega,?_⟩
        rw [show vwire input (gs++[g]) (n+gs.length) = _ from fresh input n width gs op i j]
        exact trans (guarded q made) (combine op ac bd)
end SignedBoundary9737
