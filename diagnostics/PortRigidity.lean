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

theorem signalConstant {R W} (C : Network R W) (bad : Bad (works C))
    (mini : Minimal (works C)) (occ : ∀ w, ∃ r p, C.var r p = w)
    (z : W → Bool) (mono : ∀ r p q, z (C.var r p)=z (C.var r q)) :
    ∀ u v, z u=z v := by
  intro u v
  by_contra diff
  obtain ⟨i,p,ep⟩ := occ u
  obtain ⟨j,q,eq⟩ := occ v
  obtain ⟨a,ha⟩ := mini i
  obtain ⟨b,hb⟩ := mini j
  let A (w : W) := if z w = z u then b w else a w
  apply bad
  refine ⟨A,fun r => ?_⟩
  by_cases side : ∀s,z (C.var r s)=z u
  · have rj : r≠j := by
      rintro rfl
      exact diff (by simpa [eq] using (side q).symm)
    obtain ⟨s,t,h⟩ := hb r rj
    exact ⟨s,t,by simpa [A,side] using h⟩
  · obtain ⟨t,ht⟩ := Classical.not_forall.mp side
    have all (s) : z (C.var r s)≠z u := fun h => ht ((mono r t s).trans h)
    have ri : r≠i := by
      rintro rfl
      exact all p (by rw [ep])
    obtain ⟨s,t',h⟩ := ha r ri
    exact ⟨s,t',by simpa [A,all] using h⟩

def Flipped {I V} [DecidableEq V] (B : Network I V) (v : V) (g : I → Bool) (A : V → Bool) (i : I) : Prop :=
  NAE fun p => xor (xor (A (B.var i p)) (B.neg i p))
    (g i && decide (B.var i p=v))

def NoSplit {I V} [DecidableEq V] (B : Network I V) := ∀ v (g : I → Bool),
    (∃ i p, B.var i p=v ∧ g i=true) → (∃ i p, B.var i p=v ∧ g i=false) →
    ∃ A : V → Bool, ∀ i, Flipped B v g A i

structure Fiber {I V : Type} (B : Network I V) (R W : Type) where
  net : Network R W
  labels : W → V
  kind : R → Option I
  align : ∀ r i, kind r=some i → net.size r=B.size i
  signed : ∀ r i (h : kind r=some i) p, net.neg r p=B.neg i (Fin.cast (align r i h) p)
  atRow : ∀ r i (h : kind r=some i) p, labels (net.var r p)=B.var i (Fin.cast (align r i h) p)
  atTie : ∀ r, kind r=none → ∀ p q, labels (net.var r p)=labels (net.var r q)
  tieBits : ∀ r, kind r=none → ∃ p q, net.neg r p≠net.neg r q

private theorem rexor (a b c : Bool) : xor (xor a b) c=xor (xor a c) b := by
  cases a <;> cases b <;> cases c <;> rfl

theorem rigidSignal {I V R W : Type} [DecidableEq V] (B : Network I V)
    (F : Fiber B R W) (bad : Bad (works F.net)) (mini : Minimal (works F.net))
    (occ : ∀ w, ∃ r p, F.net.var r p=w) (split : NoSplit B)
    (v : V) (z : W → Bool) (g : I → Bool)
    (edge : ∀ r, F.kind r=none → ∀ p q,z (F.net.var r p)=z (F.net.var r q))
    (body : ∀ r i (h : F.kind r=some i) p,
      z (F.net.var r p)=(g i && decide (F.labels (F.net.var r p)=v))) :
    ∀ u w, F.labels u=v → F.labels w=v → z u=z w := by
  classical
  have exclusive :
      ¬ ((∃ i p, B.var i p=v ∧ g i=true) ∧ (∃ i p, B.var i p=v ∧ g i=false)) := by
    rintro ⟨t,f⟩
    obtain ⟨A,good⟩ := split v g t f
    let a (w : W) := xor (A (F.labels w)) (z w)
    apply bad
    refine ⟨a,fun r => ?_⟩
    cases h : F.kind r with
    | none =>
      obtain ⟨p,q,ne⟩ := F.tieBits r h
      have same : a (F.net.var r p)=a (F.net.var r q) := by
        simp only [a,F.atTie r h p q,edge r h p q]
      refine ⟨p,q,?_⟩
      rw [same]
      cases a (F.net.var r q) <;> simpa [xor] using ne
    | some i =>
      obtain ⟨p,q,ne⟩ := good i
      let p' := Fin.cast (F.align r i h).symm p
      let q' := Fin.cast (F.align r i h).symm q
      refine ⟨p',q',?_⟩
      simpa only [a,rexor,body r i h,F.signed r i h,F.atRow r i h,Fin.cast_cast,
        Fin.cast_refl,p',q'] using ne
  have single : ∃ b : Bool, ∀ i p, B.var i p=v → g i=b := by
    by_cases t : ∃ i p, B.var i p=v ∧ g i=true
    · refine ⟨true,fun i p hv => ?_⟩
      cases h : g i with
      | true => rfl
      | false => exact (exclusive ⟨t,i,p,hv,h⟩).elim
    · refine ⟨false,fun i p hv => ?_⟩
      cases h : g i with
      | false => rfl
      | true => exact (t ⟨i,p,hv,h⟩).elim
  obtain ⟨b,hb⟩ := single
  let col (w : W) := xor (z w) (b && decide (F.labels w=v))
  have mono (r) (p q : Fin (F.net.size r)) : col (F.net.var r p)=col (F.net.var r q) := by
    cases h : F.kind r with
    | none => simp only [col,edge r h p q,F.atTie r h p q]
    | some i =>
      have zero (x : Fin (F.net.size r)) : col (F.net.var r x)=false := by
        simp only [col,body r i h,F.atRow r i h]
        by_cases hv : B.var i (Fin.cast (F.align r i h) x)=v
        · rw [hb i _ hv]
          cases b <;> simp [hv,xor]
        · simp [hv,xor]
      exact (zero p).trans (zero q).symm
  intro u w hu hw
  have eq := signalConstant F.net bad mini occ col mono u w
  cases b <;> simpa [col,hu,hw,xor] using eq

end PEqualNP.Outside.L_lib_26063_aux
