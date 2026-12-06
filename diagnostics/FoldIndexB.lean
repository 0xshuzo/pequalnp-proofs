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
  let one (i : I) : List Nat := List.ofFn (fun p : Fin (B.size i) => code (B.var i p) (B.neg i p))
  change (List.ofFn (fun t : Fin (Fintype.card I) => one ((Fintype.equivFin I).symm t)))[((Fintype.equivFin I) c).val]=one c
  rw [List.getElem_ofFn]
  exact congrArg one ((Fintype.equivFin I).symm_apply_apply c)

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
  have len : ((emit B).getD ((Fintype.equivFin I) c).val []).length=B.size c := by rw [emit_row,List.length_ofFn]
  have val (p : Fin (B.size c)) :
      (A (raw (emit B) ((Fintype.equivFin I) c).val p.val/2) !=
          (raw (emit B) ((Fintype.equivFin I) c).val p.val % 2 == 1)) =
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
    works (normalNet Cp hs f) (fun w => xor (a w.val) (f w.val % 2==1)) r := by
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
  have eq : (fun w : Fin Cp.length => xor (a w.val) (f w.val % 2==1))=A := by
    funext w
    simp only [a,dif_pos w.isLt]
    cases A w <;> cases (f w.val % 2==1) <;> rfl
  apply bad
  exact ⟨a,fun c hc => (normal_iff Cp hs f a ⟨c,hc⟩).mpr (eq.symm ▸ good ⟨c,hc⟩)⟩

theorem normal_min (Cp : List (List Nat)) (hs : Square Cp) (f : Nat → Nat)
    (mini : ∀ c<Cp.length,∃ A,∀ d<Cp.length,d≠c → phys Cp A d) :
    Minimal (works (normalNet Cp hs f)) := by
  intro c
  obtain ⟨A,ha⟩ := mini c.val c.isLt
  exact ⟨_,fun d hd => (normal_iff Cp hs f A d).mp (ha d.val d.isLt (fun e => hd (Fin.ext e)))⟩

structure Cover {I V : Type} (B : Network I V) {R W : Type} (C : Network R W) where
  row : R → I
  label : W → V
  shape : ∀ r,C.size r=B.size (row r)
  labels : ∀ r p,label (C.var r p)=B.var (row r) (Fin.cast (shape r) p)
  signs : ∀ r p,C.neg r p=B.neg (row r) (Fin.cast (shape r) p)

theorem image_parts (f : Nat → Nat) (l : Nat) : img f l/2=f (l/2)/2 ∧
    (img f l%2==1)=xor (l % 2 == 1) (f (l/2)%2 == 1) := by
  unfold img
  constructor
  · omega
  · have a := Nat.mod_lt l (by decide : 0<2)
    have b := Nat.mod_lt (f (l/2)) (by decide : 0<2)
    rcases (show l%2=0 ∨ l%2=1 by omega) with h|h <;>
      rcases (show f (l/2)%2=0 ∨ f (l/2)%2=1 by omega) with e|e <;>
      simp [h,e,xor] <;> omega

noncomputable def physicalCover {I V : Type} [Fintype I] [Fintype V] [Nonempty V]
    (B : Network I V) (Cp : List (List Nat)) (hs : Square Cp) (f : Nat → Nat)
    (mapping : On Cp (emit B) f) : Cover B (normalNet Cp hs f) := by
  classical
  choose d hd hm using (fun r : Fin Cp.length => mapping r.val r.isLt)
  let tgt (r : Fin Cp.length) := (Fintype.equivFin I).symm
    ⟨d r,by simpa [emit_len] using hd r⟩
  have rd (r : Fin Cp.length) : ((Fintype.equivFin I) (tgt r)).val=d r := by simp [tgt]
  have mapped (r : Fin Cp.length) :
      (Cp.getD r.val []).map (img f)=List.ofFn
         (fun p : Fin (B.size (tgt r)) => code (B.var (tgt r) p) (B.neg (tgt r) p)) :=
    (hm r).trans (by simpa only [rd] using emit_row B (tgt r))
  have shape (r : Fin Cp.length) : (normalNet Cp hs f).size r=B.size (tgt r) := by
    simpa [normalNet] using congrArg List.length (mapped r)
  have atpos (r : Fin Cp.length) (p : Fin ((normalNet Cp hs f).size r)) :
      img f (raw Cp r.val p.val) =
      code (B.var (tgt r) (Fin.cast (shape r) p)) (B.neg (tgt r) (Fin.cast (shape r) p)) := by
    have eq := congrArg (fun L : List Nat => L.getD p.val 0) (mapped r)
    let q := Fin.cast (shape r) p
    have h1 : p.val < (Cp.getD r.val []).length := p.isLt
    have h2 : p.val < B.size (tgt r) := q.isLt
    let lhs := (Cp.getD r.val []).map (img f)
    let rhs := List.ofFn (fun j : Fin (B.size (tgt r)) => code (B.var (tgt r) j) (B.neg (tgt r) j))
    have left : lhs.getD p.val 0=img f (raw Cp r.val p.val) := by
      rw [List.getD_eq_getElem _ _ (by simpa [lhs] using h1)]
      change ((Cp.getD r.val []).map (img f))[p.val]=img f (raw Cp r.val p.val)
      rw [List.getElem_map,raw,List.getD_eq_getElem _ _ h1]
    have right : rhs.getD p.val 0=code (B.var (tgt r) q) (B.neg (tgt r) q) := by
      rw [List.getD_eq_getElem _ _ (by simpa [rhs] using h2)]
      simp only [rhs,List.getElem_ofFn,q,Fin.cast_mk]
    exact left.symm.trans (eq.trans right)
  let var (w : Fin Cp.length) : V := if h : f w.val/2 < Fintype.card V then
    (Fintype.equivFin V).symm ⟨f w.val/2,h⟩ else Classical.choice ‹Nonempty V›
  refine ⟨tgt,var,shape,?_,?_⟩
  · intro r p
    let t := B.var (tgt r) (Fin.cast (shape r) p)
    have eq : f (raw Cp r.val p.val/2)/2=((Fintype.equivFin V) t).val :=
      (image_parts f _).1.symm.trans ((congrArg (fun n => n/2) (atpos r p)).trans (code_parts _ _).1)
    have lt : f (raw Cp r.val p.val/2)/2 < Fintype.card V := eq ▸ ((Fintype.equivFin V) t).isLt
    change var ⟨_,_⟩=t
    simp only [var,lt,dif_pos]
    apply (Fintype.equivFin V).injective
    exact Fin.ext (by simpa using eq)
  · intro r p
    exact (image_parts f _).2.symm.trans
      ((congrArg (fun n => n%2==1) (atpos r p)).trans (code_parts _ _).2)

theorem cover_works {I V R W} (B : Network I V) (C : Network R W) (L : Cover B C)
    (A : V → Bool) (r : R) (h : works B A (L.row r)) :
    works C (fun w => A (L.label w)) r := by
  obtain ⟨p,q,ne⟩ := h
  refine ⟨Fin.cast (L.shape r).symm p,Fin.cast (L.shape r).symm q,?_⟩
  simpa only [L.labels,L.signs,Fin.cast_cast,Fin.cast_refl,id_eq] using ne

theorem ontoRows {I V R W} (B : Network I V) (C : Network R W) (L : Cover B C)
    (mi : Minimal (works B)) (bad : Bad (works C)) : Function.Surjective L.row := by
  classical
  intro i
  by_contra! no
  obtain ⟨A,ha⟩ := mi i
  exact bad ⟨fun w => A (L.label w),fun r => cover_works B C L A r (ha _ (no r))⟩

theorem ontoVars {I V R W} (B : Network I V) (C : Network R W) (L : Cover B C)
    (rows : Function.Surjective L.row) (occ : ∀ v, ∃ r p,B.var r p=v) :
    Function.Surjective L.label := by
  intro v
  obtain ⟨i,p,hp⟩ := occ v
  obtain ⟨r,eq⟩ := rows i
  subst i
  exact ⟨C.var r (Fin.cast (L.shape r).symm p),by simpa only [L.labels,Fin.cast_cast,Fin.cast_refl,id_eq] using hp⟩


end PEqualNP.Outside.L_lib_26063_aux
