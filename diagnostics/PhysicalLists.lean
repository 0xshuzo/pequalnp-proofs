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


abbrev PosN (Cl : List (List Nat)) (c : Nat) := Fin ((Cl.getD c []).length)
def raw (Cl : List (List Nat)) (c p : Nat) := ((Cl.getD c []).getD p 0)
def phys (Cl : List (List Nat)) (A : Nat → Bool) (c : Nat) : Prop :=
  ∃ p < (Cl.getD c []).length, ∃ q < (Cl.getD c []).length,
    (A (raw Cl c p / 2) != (raw Cl c p % 2 == 1)) ≠
    (A (raw Cl c q / 2) != (raw Cl c q % 2 == 1))

noncomputable def code {V : Type} [Fintype V] (v : V) (s : Bool) :=
  2 * ((Fintype.equivFin V) v).val + s.toNat

noncomputable def emit {I V : Type} [Fintype I] [Fintype V] (B : Network I V) : List (List Nat) :=
  List.ofFn fun i : Fin (Fintype.card I) =>
    let c := (Fintype.equivFin I).symm i
    List.ofFn fun p : Fin (B.size c) => code (B.var c p) (B.neg c p)

theorem emit_len {I V : Type} [Fintype I] [Fintype V] (B : Network I V) :
    (emit B).length=Fintype.card I := by simp [emit]

theorem emit_row {I V : Type} [Fintype I] [Fintype V] (B : Network I V) (c : I) :
    (emit B).getD ((Fintype.equivFin I) c).val [] =
       List.ofFn fun p : Fin (B.size c) => code (B.var c p) (B.neg c p) := by
  rw [List.getD_eq_getElem _ _ (by simpa [emit_len] using ((Fintype.equivFin I) c).isLt)]
  simp [emit]

theorem emit_at {I V : Type} [Fintype I] [Fintype V] (B : Network I V) (c : I)
    (p : Fin (B.size c)) : raw (emit B) ((Fintype.equivFin I) c).val p.val =
      code (B.var c p) (B.neg c p) := by
  rw [raw,emit_row,List.getD_eq_getElem _ _ (by simpa using p.isLt)]
  simp

theorem code_parts {V : Type} [Fintype V] (v : V) (s : Bool) :
    code v s / 2=((Fintype.equivFin V) v).val ∧ (code v s % 2 == 1)=s := by
  cases s <;> simp [code,Bool.toNat] <;> omega

theorem bne_xor (a b : Bool) : (a != b)=xor a b := by cases a <;> cases b <;> rfl

theorem phys_iff {I V : Type} [Fintype I] [Fintype V] (B : Network I V) (c : I)
    (A : Nat → Bool) : phys (emit B) A ((Fintype.equivFin I) c).val ↔
    works B (fun v => A ((Fintype.equivFin V) v).val) c := by
  have len : ((emit B).getD ((Fintype.equivFin I) c).val []).length=B.size c := by simp [emit_row]
  have val (p : Fin (B.size c)) :
      (A (raw (emit B) ((Fintype.equivFin I) c).val p.val/2) !=
          (raw (emit B) ((Fintype.equivFin I) c).val p.val%2 == 1)) =
          xor (A ((Fintype.equivFin V) (B.var c p)).val) (B.neg c p) := by
    rw [emit_at, (code_parts _ _).1,(code_parts _ _).2,bne_xor]
  constructor
  · rintro ⟨p,hp,q,hq,ne⟩
    rw [len] at hp hq
    exact ⟨⟨p,hp⟩,⟨q,hq⟩,by simpa only [←val] using ne⟩
  · rintro ⟨p,q,ne⟩
    exact ⟨p.val,len.symm ▸ p.isLt,q.val,len.symm ▸ q.isLt,by simpa only [val] using ne⟩

def Square (Cl : List (List Nat)) : Prop :=
  (∀ c, c < Cl.length → ∀ p, p < (Cl.getD c []).length → raw Cl c p / 2 < Cl.length) ∧
  (∀ v, v < Cl.length → ∃ c < Cl.length, ∃ p < (Cl.getD c []).length, raw Cl c p / 2=v)

def img (f : Nat → Nat) (l : Nat) := 2*(f (l/2)/2)+(f (l/2)%2+l%2)%2

def On (Cp Cl : List (List Nat)) (f : Nat → Nat) : Prop :=
  ∀ c, c<Cp.length → ∃ d < Cl.length, (Cp.getD c []).map (img f) = Cl.getD d []

def normalNet (Cp : List (List Nat)) (hs : Square Cp) (f : Nat → Nat) :
    Network (Fin Cp.length) (Fin Cp.length) where
  size := fun r => (Cp.getD r.val []).length
  var := fun r p => ⟨raw Cp r.val p.val / 2,hs.1 r.val r.isLt p.val p.isLt⟩
  neg := fun r p => xor (raw Cp r.val p.val % 2 == 1) (f (raw Cp r.val p.val / 2) % 2 == 1)

theorem normal_occ (Cp : List (List Nat)) (hs : Square Cp) (f : Nat → Nat) :
    ∀ v, ∃ r p,(normalNet Cp hs f).var r p=v := by
  intro v
  obtain ⟨c,hc,p,hp,eq⟩ := hs.2 v.val v.isLt
  exact ⟨⟨c,hc⟩,⟨p,hp⟩,Fin.ext eq⟩

theorem normal_iff (Cp : List (List Nat)) (hs : Square Cp) (f : Nat → Nat)
    (a : Nat → Bool) (r : Fin Cp.length) : phys Cp a r.val ↔
    works (normalNet Cp hs f) (fun w => xor (a w.val) (f w.val%2==1)) r := by
  have cancel (x y z : Bool) : xor (xor x z) (xor y z) = (x != y) := by
    cases x <;> cases y <;> cases z <;> rfl
  constructor
  · rintro ⟨p,hp,q,hq,ne⟩
    exact ⟨⟨p,hp⟩,⟨q,hq⟩,by simpa [normalNet,cancel] using ne⟩
  · rintro ⟨p,q,ne⟩
    exact ⟨p.val,p.isLt,q.val,q.isLt,by simpa [normalNet,cancel] using ne⟩

theorem normal_bad (Cp : List (List Nat)) (hs : Square Cp) (f : Nat → Nat)
    (bad : ¬∃ A,∀ c<Cp.length,phys Cp A c) : Bad (works (normalNet Cp hs f)) := by
  classical
  rintro ⟨A,good⟩
  let a (w : Nat) := if h : w<Cp.length then xor (A ⟨w,h⟩) (f w%2==1) else false
  have eq : (fun w : Fin Cp.length => xor (a w.val) (f w.val%2==1))=A := by
    funext w
    simp only [a,dif_pos w.isLt]
    cases A w <;> cases (f w.val%2==1) <;> rfl
  apply bad
  exact ⟨a,fun c hc => (normal_iff Cp hs f a ⟨c,hc⟩).mpr (eq.symm ▸ good ⟨c,hc⟩)⟩

theorem normal_min (Cp : List (List Nat)) (hs : Square Cp) (f : Nat → Nat)
    (mini : ∀ c<Cp.length,∃ A,∀ d<Cp.length,d≠c → phys Cp A d) :
    Minimal (works (normalNet Cp hs f)) := by
  intro c
  obtain ⟨A,ha⟩ := mini c.val c.isLt
  exact ⟨_,fun d hd => (normal_iff Cp hs f A d).mp (ha d.val d.isLt (fun e => hd (Fin.ext e)))⟩


end PEqualNP.Outside.L_lib_26063_aux
