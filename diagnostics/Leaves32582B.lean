import PEqualNP.Defs

namespace PEqualNP.Outside.Leaves32582
variable {E C P : Type*}

def uses (endpoint : E→C×C) (e : E) (c : C) : Prop :=
  (endpoint e).1=c ∨ (endpoint e).2=c

def hits (endpoint : E→C×C) : E ⊕ (C×P) → C → Prop
  | .inl e,c => uses endpoint e c
  | .inr q,c => q.1=c

def OpenEdges (endpoint : E→C×C) (allowed : C→P→Prop) (default : C→P) :=
  {s : Set (E ⊕ (C×P)) //
     (∀ x∈s,∀ y∈s,∀ c,hits endpoint x c → hits endpoint y c → x=y) ∧
      ∀ c p,Sum.inr (c,p)∈s → allowed c p ∧ p≠default c}

def PlainEdges (endpoint : E→C×C) :=
  {s : Set E // ∀x∈s,∀y∈s,∀c,uses endpoint x c → uses endpoint y c → x=y}

def Choices (endpoint : E→C×C) (allowed : C→P→Prop) (default : C→P)
    (s : PlainEdges endpoint) :=
  {v : C→Option P // ∀c p,v c=some p →
    (allowed c p ∧ p≠default c) ∧ ∀e∈s.val,¬uses endpoint e c}

variable (endpoint : E→C×C) (allowed : C→P→Prop) (default : C→P)
abbrev Expanded := OpenEdges endpoint allowed default
def Decoded :=
  {q : PlainEdges endpoint × (C→Option P) // ∀c p,q.2 c=some p →
    (allowed c p ∧ p≠default c) ∧ ∀e∈q.1.val,¬uses endpoint e c}

def base (s : Expanded endpoint allowed default) : PlainEdges endpoint :=
  ⟨{e | Sum.inl e∈s.val},by
    intro x hx y hy c xc yc
    exact Sum.inl.inj (s.property.1 (.inl x) hx (.inl y) hy c xc yc)⟩

noncomputable def pick (s : Expanded endpoint allowed default) (c : C) : Option P := by
  classical
  exact if h : ∃p,Sum.inr (c,p)∈s.val then some h.choose else none

theorem pick_iff (s : Expanded endpoint allowed default) (c : C) (p : P) :
    pick endpoint allowed default s c=some p ↔ Sum.inr (c,p)∈s.val := by
  classical
  by_cases h : ∃q,Sum.inr (c,q)∈s.val
  · rw [pick,dif_pos h]
    constructor
    · intro eq
      rw [←Option.some.inj eq]
      exact h.choose_spec
    · intro hp
      have same := s.property.1 (.inr (c,h.choose)) h.choose_spec (.inr (c,p)) hp c rfl rfl
      exact congrArg some (congrArg Prod.snd (Sum.inr.inj same))
  · simp only [pick,dif_neg h,reduceCtorEq,false_iff]
    exact fun hp => h ⟨p,hp⟩

noncomputable def decode (s : Expanded endpoint allowed default) : Decoded endpoint allowed default :=
  ⟨(base endpoint allowed default s,pick endpoint allowed default s),by
    intro c p hp
    have mem := (pick_iff endpoint allowed default s c p).1 hp
    refine ⟨s.property.2 c p mem,?_⟩
    intro e he use
    have bad := s.property.1 (.inl e) he (.inr (c,p)) mem c use rfl
    cases bad⟩

def selected (q : Decoded endpoint allowed default) : E ⊕ (C×P) → Prop
  | .inl e => e∈q.val.1.val
  | .inr (c,p) => q.val.2 c=some p

def encode (q : Decoded endpoint allowed default) : Expanded endpoint allowed default :=
  ⟨{x | selected endpoint allowed default q x},by
    constructor
    · intro x hx y hy c ux uy
      cases x with
      | inl e =>
        cases y with
        | inl j => exact congrArg Sum.inl (q.val.1.property e hx j hy c ux uy)
        | inr b =>
          obtain ⟨k,p⟩ := b
          change k=c at uy
          subst k
          exact False.elim ((q.property c p hy).2 e hx ux)
      | inr a =>
        obtain ⟨k,p⟩ := a
        change k=c at ux
        subst k
        cases y with
        | inl e => exact False.elim ((q.property c p hx).2 e hy uy)
        | inr b =>
          obtain ⟨j,r⟩ := b
          change j=c at uy
          subst j
          change q.val.2 c=some p at hx
          change q.val.2 c=some r at hy
          rw [Option.some.inj (hx.symm.trans hy)]
    · intro c p hp
      exact (q.property c p hp).1⟩

theorem encode_decode (s : Expanded endpoint allowed default) :
    encode endpoint allowed default (decode endpoint allowed default s)=s := by
  apply Subtype.ext
  ext x
  cases x with
  | inl e => rfl
  | inr q => exact pick_iff endpoint allowed default s q.1 q.2

theorem decode_encode (q : Decoded endpoint allowed default) :
    decode endpoint allowed default (encode endpoint allowed default q)=q := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    ext e
    rfl
  funext c
  let v := q.val.2
  change pick endpoint allowed default (encode endpoint allowed default q) c=v c
  have char (p : P) : pick endpoint allowed default (encode endpoint allowed default q) c=some p
      ↔ v c=some p := pick_iff endpoint allowed default _ c p
  cases h : v c with
  | some p => exact (char p).2 h
  | none =>
    cases k : pick endpoint allowed default (encode endpoint allowed default q) c with
    | none => rfl
    | some p => have bad := (char p).1 k; simp [h] at bad

noncomputable def freePortEquiv : Expanded endpoint allowed default ≃ Decoded endpoint allowed default where
  toFun := decode endpoint allowed default
  invFun := encode endpoint allowed default
  left_inv := encode_decode endpoint allowed default
  right_inv := decode_encode endpoint allowed default
end PEqualNP.Outside.Leaves32582
