import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_26063_aux
structure Network (I V : Type) where
  size : I → Nat
  var : (i : I) → Fin (size i) → V
  neg : (i : I) → Fin (size i) → Bool

abbrev Port {I V} (B : Network I V) := (i : I) × Fin (B.size i)

def NAE {P : Type} (b : P → Bool) := ∃ p q, b p ≠ b q

def works {I V} (B : Network I V) (A : V → Bool) (i : I) :=
  NAE (fun p => xor (A (B.var i p)) (B.neg i p))

def Bad {I V : Type} (sat : (V → Bool) → I → Prop) :=
  ¬ ∃ A, ∀ i, sat A i

def Minimal {I V : Type} (sat : (V → Bool) → I → Prop) :=
  ∀ i, ∃ A, ∀ j, j≠i → sat A j


abbrev Layer (k : Nat) := Fin (k+1)
abbrev X {I V} (B : Network I V) (k : Nat) := V ⊕ (Port B × Layer k)
abbrev E {I V} (B : Network I V) (k : Nat) := I ⊕ (Port B × Layer k)

def orig {I V} (B : Network I V) {k} : X B k → V
  | .inl v => v
  | .inr (p,_) => B.var p.1 p.2

def before {I V} (B : Network I V) {k : Nat} (p : Port B) (j : Layer k) : X B k :=
  if h : j.val=0 then .inl (B.var p.1 p.2) else .inr (p,⟨j.val-1,by omega⟩)

def stretched {I V} (B : Network I V) (k : Nat) (A : X B k → Bool) : E B k → Prop
  | .inl i => NAE (fun p => xor (A (.inr (⟨i,p⟩,Fin.last k))) (B.neg i p))
  | .inr (p,j) => A (.inr (p,j))=A (before B p j)

theorem orig_before {I V} (B : Network I V) {k} (p : Port B) (j : Layer k) :
    orig B (before B p j) = B.var p.1 p.2 := by
  unfold before
  split <;> rfl


def wireNet {I V} (B : Network I V) (k : Nat) : Network (E B k) (X B k) where
  size
    | .inl i => B.size i
    | .inr _ => 2
  var
    | .inl i,p => .inr (⟨i,p⟩,Fin.last k)
    | .inr (p,j),q => if q.val=0 then .inr (p,j) else before B p j
  neg
    | .inl i,p => B.neg i p
    | .inr _,q => decide (q.val≠0)

theorem works_wire {I V} (B : Network I V) (k : Nat) (A : X B k → Bool) (r : E B k) :
    works (wireNet B k) A r ↔ stretched B k A r := by
  cases r with
  | inl i => rfl
  | inr pj =>
    obtain ⟨p,j⟩ := pj
    simp only [works,NAE,wireNet,stretched,apply_ite]
    have h : ∀u v : Bool,
      (∃a b : Fin 2, xor (if a.val=0 then u else v) (decide (a.val≠0)) ≠
      xor (if b.val=0 then u else v) (decide (b.val≠0))) ↔ u=v := by decide
    exact h _ _

theorem wire_occ {I V} (B : Network I V) (k : Nat) (old : ∀ v, ∃ i p,B.var i p=v) :
    ∀ w, ∃ r p,(wireNet B k).var r p=w := by
  rintro (v|⟨pj,j⟩)
  · obtain ⟨i,p,rfl⟩ := old v
    refine ⟨Sum.inr (⟨i,p⟩,(0 : Layer k)),(1 : Fin 2),?_⟩
    simp [wireNet,before]
  · exact ⟨.inr (pj,j),(0 : Fin 2),rfl⟩

theorem wire_distinct {I V} (B : Network I V) (k : Nat) :
    ∀ r, Function.Injective ((wireNet B k).var r) := by
  intro r
  cases r with
  | inl i =>
    intro p q h
    have h' : (⟨i,p⟩ : Port B)=⟨i,q⟩ := congrArg Prod.fst (Sum.inr.inj h)
    exact Fin.ext (congrArg (fun t : Port B => t.2.val) h')
  | inr pj =>
    obtain ⟨p,j⟩ := pj
    have sep : (Sum.inr (p,j) : X B k)≠before B p j := by
      unfold before
      split
      · simp
      · intro h
        have x := congrArg (fun z : Port B × Layer k => z.2.val) (Sum.inr.inj h)
        simp only at x
        omega
    intro p' q'
    change Fin 2 at p' q'
    fin_cases p' <;> fin_cases q' <;> simp [wireNet,sep,Ne.symm sep]

def wire_kind {I V} (B : Network I V) (k : Nat) : E B k → Option I
  | .inl i => some i
  | .inr _ => none

def cutVar {I V} (B : Network I V) {k} (s : Layer k) : X B k → I ⊕ V
  | .inl v => .inr v
  | .inr (p,j) => if j.val≤s.val then .inr (B.var p.1 p.2) else .inl p.1

def cutRow {I V} (B : Network I V) {k} (s : Layer k) : E B k → I ⊕ V
  | .inl i => .inl i
  | .inr (p,j) => if j.val≤s.val then .inr (B.var p.1 p.2) else .inl p.1

theorem near_before {I V} (B : Network I V) {k} (s : Layer k) (p : Port B) (j : Layer k)
    (near : j.val≤s.val) : cutVar B s (before B p j)=Sum.inr (B.var p.1 p.2) := by
  by_cases z : j.val=0 <;> simp [before,z,cutVar,show j.val-1≤s.val by omega]

theorem bodyOwn {I V} (B : Network I V) {k} (s : Layer k) (c : E B k)
    (p : Fin ((wireNet B k).size c)) (i : I)
    (h : cutVar B s ((wireNet B k).var c p)=Sum.inl i) : cutRow B s c=Sum.inl i := by
  have owner (a : Port B) (j : Layer k) (t : cutVar B s (.inr (a,j))=.inl i) : a.1=i := by
    by_cases hn : j.val≤s.val
    · simp [cutVar,hn] at t
    · simpa [cutVar,hn] using t
  cases c with
  | inl j =>
    exact congrArg Sum.inl (owner ⟨j,p⟩ (Fin.last k) h)
  | inr pj =>
    obtain ⟨a,j⟩ := pj
    by_cases hn : j.val≤s.val
    · change cutVar B s (if p.val=0 then .inr (a,j) else before B a j)=Sum.inl i at h
      split at h
      · simp [cutVar,hn] at h
      · rw [near_before B s a j hn] at h
        contradiction
    · change (if j.val≤s.val then Sum.inr (B.var a.1 a.2) else Sum.inl a.1)=Sum.inl i
      rw [if_neg hn]
      change cutVar B s (if p.val=0 then .inr (a,j) else before B a j)=Sum.inl i at h
      have nz : j.val≠0 := by omega
      by_cases hp : p.val=0
      · rw [if_pos hp] at h
        exact congrArg Sum.inl (owner a j h)
      · rw [if_neg hp,before,dif_neg nz] at h
        exact congrArg Sum.inl (owner a ⟨j.val-1,by omega⟩ h)

theorem binaryOwn {I V} (B : Network I V) {k} (s : Layer k) (c : E B k)
    (p : Fin ((wireNet B k).size c)) (v : V) (h : cutRow B s c=.inr v) :
    cutVar B s ((wireNet B k).var c p)=.inr v := by
  cases c with
  | inl i => contradiction
  | inr pj =>
    obtain ⟨x,j⟩ := pj
    by_cases hn : j.val≤s.val
    · have eq : B.var x.1 x.2=v := by simpa [cutRow,hn] using h
      change cutVar B s (if p.val=0 then Sum.inr (x,j) else before B x j)=Sum.inr v
      split
      · simp [cutVar,hn,eq]
      · rw [near_before B s x j hn,eq]
    · simp [cutRow,hn] at h


end PEqualNP.Outside.L_lib_26063_aux
