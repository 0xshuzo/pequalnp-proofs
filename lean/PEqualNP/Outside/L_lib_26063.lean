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


theorem propagate {I V} (B : Network I V) {k} (A : X B k → Bool)
    (h : ∀ p j, A (.inr (p,j))=A (before B p j)) (p : Port B) (j : Layer k) :
    A (.inr (p,j))=A (.inl (B.var p.1 p.2)) := by
  have aux (t : Nat) (ht : t<k+1) : A (.inr (p,⟨t,ht⟩))=A (.inl (B.var p.1 p.2)) := by
    induction t with
    | zero => simpa [before] using h p ⟨0,ht⟩
    | succ t ih =>
      rw [h p ⟨t+1,ht⟩]
      simpa [before] using ih (by omega)
  exact aux j.val j.isLt

theorem stretchBad {I V} (B : Network I V) (k : Nat) (bad : Bad (works B)) :
    Bad (stretched B k) := by
  rintro ⟨A,ha⟩
  apply bad
  refine ⟨fun v => A (.inl v),fun i => ?_⟩
  obtain ⟨p,q,h⟩ := ha (.inl i)
  have prop := propagate B A (fun p j => ha (.inr (p,j)))
  exact ⟨p,q,by simpa only [prop] using h⟩

def past {I V} [DecidableEq I] (B : Network I V) {k} (p : Port B) (cut : Layer k) : X B k → Bool
  | .inl _ => false
  | .inr (q,j) => decide (q=p ∧ cut.val≤j.val)

theorem past_tie {I V} [DecidableEq I] (B : Network I V) {k} (p q : Port B)
    (s j : Layer k) (hne : (q,j)≠(p,s)) :
    past B p s (.inr (q,j))=past B p s (before B q j) := by
  classical
  by_cases hq : q=p
  · subst q
    have hj : j.val≠s.val := fun e => hne (by rw [Fin.ext e])
    by_cases hz : j.val=0
    · have sn : s≠0 := by
        intro eq
        apply hj
        rw [eq,Fin.val_zero,hz]
      simp [before,hz,past,sn]
    · have rel : (s.val≤j.val) ↔ s.val≤j.val-1 := by omega
      unfold before
      rw [dif_neg hz]
      change decide (p=p ∧ s.val≤j.val)=decide (p=p ∧ s.val≤j.val-1)
      simp only [eq_self,true_and,rel]
  · by_cases hz : j.val=0 <;> simp [past,before,hq,hz]

theorem stretchMin {I V} [DecidableEq I] (B : Network I V) (k : Nat)
    (two : ∀ i (p : Fin (B.size i)), ∃ q : Fin (B.size i), q≠p)
    (bad : Bad (works B)) (mini : Minimal (works B)) : Minimal (stretched B k) := by
  classical
  intro deleted
  cases deleted with
  | inl i =>
    obtain ⟨a,h⟩ := mini i
    refine ⟨fun w => a (orig B w),?_⟩
    intro j ne
    cases j with
    | inl j => exact h j (fun e => ne (congrArg Sum.inl e))
    | inr pj => exact congrArg a (orig_before B pj.1 pj.2).symm
  | inr ps =>
    obtain ⟨⟨i,p⟩,s⟩ := ps
    obtain ⟨a,h⟩ := mini i
    have fail : ¬ works B a i := fun ok => bad ⟨a,fun j => by
      by_cases e : j=i
      · simpa [e] using ok
      · exact h j e⟩
    let A (w : X B k) := xor (a (orig B w)) (past B ⟨i,p⟩ s w)
    refine ⟨A,?_⟩
    intro c non
    cases c with
    | inr qj =>
      obtain ⟨q,j⟩ := qj
      change xor (a (orig B (.inr (q,j)))) _ = xor (a (orig B (before B q j))) _
      rw [orig_before,←past_tie B ⟨i,p⟩ q s j (fun e => non (congrArg Sum.inr e))]
      rfl
    | inl j =>
      by_cases e : j=i
      · subst j
        obtain ⟨q,hqp⟩ := two i p
        have eq : xor (a (B.var i p)) (B.neg i p)=xor (a (B.var i q)) (B.neg i q) :=
          Classical.not_not.mp (fun ne => fail ⟨p,q,ne⟩)
        have pne : (⟨i,q⟩ : Port B)≠⟨i,p⟩ := by simpa using hqp
        have hs : s.val≤(Fin.last k).val := by exact Nat.le_of_lt_succ s.isLt
        refine ⟨p,q,?_⟩
        simp only [A,orig,past,pne,hs,eq_self,true_and,and_true,decide_true,
          false_and,decide_false] 
        cases x : a (B.var i p) <;> cases y : a (B.var i q) <;>
          cases i1 : B.neg i p <;> cases i2 : B.neg i q <;> simp_all [xor]
      · obtain ⟨p',q',hq⟩ := h j e
        have ene (t : Fin (B.size j)) : (⟨j,t⟩ : Port B)≠⟨i,p⟩ :=
          fun eq => e (congrArg Sigma.fst eq)
        exact ⟨p',q',by simpa [A,orig,past,ene] using hq⟩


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
      change ((Cp.getD r.val []).map (img f))[p.val]'(by simpa only [List.length_map] using h1)=img f (raw Cp r.val p.val)
      rw [List.getElem_map,raw,List.getD_eq_getElem _ _ h1]
    have right : rhs.getD p.val 0=code (B.var (tgt r) q) (B.neg (tgt r) q) := by
      rw [List.getD_eq_getElem _ _ (by simpa [rhs] using h2)]
      have same : (⟨p.val,h2⟩ : Fin (B.size (tgt r)))=q := Fin.ext rfl
      simpa only [rhs,List.getElem_ofFn] using
        congrArg (fun j => code (B.var (tgt r) j) (B.neg (tgt r) j)) same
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
      change xor (a (F.net.var r p)) (F.net.neg r p) ≠ xor (a (F.net.var r q)) (F.net.neg r q)
      rw [same]
      cases a (F.net.var r q) <;> simpa [xor] using ne
    | some i =>
      obtain ⟨p,q,ne⟩ := good i
      let p' := Fin.cast (F.align r i h).symm p
      let q' := Fin.cast (F.align r i h).symm q
      refine ⟨p',q',?_⟩
      simpa only [a,rexor,body r i h,F.signed r i h,F.atRow r i h,Fin.cast_cast,
        Fin.cast_refl,id_eq,p',q'] using ne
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

def through {I V R W Z Y} (B : Network I V) (F : Fiber B R W) (C : Network Z Y)
    (L : Cover F.net C) : Fiber B Z Y where
  net := C
  labels y := F.labels (L.label y)
  kind z := F.kind (L.row z)
  align r i h := (L.shape r).trans (F.align _ i h)
  signed r i h p := (L.signs r p).trans (by simpa only [Fin.cast_cast] using F.signed _ i h (Fin.cast (L.shape r) p))
  atRow r i h p := (congrArg F.labels (L.labels r p)).trans (by simpa only [Fin.cast_cast] using F.atRow _ i h (Fin.cast (L.shape r) p))
  atTie r h p q := by simp only [L.labels,F.atTie _ h (Fin.cast (L.shape r) p) (Fin.cast (L.shape r) q)]
  tieBits r h := by
    obtain ⟨p,q,n⟩ := F.tieBits (L.row r) h
    refine ⟨Fin.cast (L.shape r).symm p,Fin.cast (L.shape r).symm q,?_⟩
    simpa only [L.signs,Fin.cast_cast,Fin.cast_refl,id_eq] using n

def wireFiber {I V} (B : Network I V) (k : Nat) : Fiber B (E B k) (X B k) where
  net := wireNet B k
  labels := orig B
  kind := wire_kind B k
  align := by
    rintro (i|x) j h
    · cases h;rfl
    · contradiction
  signed := by
    rintro (i|x) j h p
    · cases h;rfl
    · contradiction
  atRow := by
    rintro (i|x) j h p
    · cases h;rfl
    · contradiction
  atTie := by
    rintro (i|⟨a,j⟩) h p q
    · contradiction
    · change Fin 2 at p q
      fin_cases p <;> fin_cases q <;> first
        | rfl
        | exact orig_before B a j
        | exact (orig_before B a j).symm
  tieBits := by
    rintro (i|pj) h
    · contradiction
    · exact ⟨(0 : Fin 2),(1 : Fin 2),by change false≠true;decide⟩

def outerSignal {I V W} [DecidableEq V] (B : Network I V) {k} (s : Layer k)
    (pi : W → X B k) (pick : Port B → W) (z : W → Bool) (w : W) : Bool :=
  match pi w with
  | .inl _ => z w
  | .inr (p,j) => if j.val≤s.val then z w else z (pick p)

theorem signal_near {I V W} [DecidableEq V] (B : Network I V) {k} (s : Layer k)
    (pi : W → X B k) (pick : Port B → W) (z : W → Bool) (w : W) (v : V)
    (h : cutVar B s (pi w)=.inr v) : outerSignal B s pi pick z w=z w := by
  cases e : pi w with
  | inl u => simp [outerSignal,e]
  | inr pj =>
    obtain ⟨p,j⟩ := pj
    by_cases hn : j.val≤s.val
    · simp [outerSignal,e,hn]
    · simp [cutVar,e,hn] at h

theorem signal_far {I V W} [DecidableEq V] (B : Network I V) {k} (s : Layer k)
    (pi : W → X B k) (pick : Port B → W)
    (only : ∀ p w, pi w=.inr (p,s) → w=pick p)
    (z : W → Bool) (w : W) (p : Port B) (j : Layer k)
    (e : pi w=.inr (p,j)) (hj : s.val≤j.val) : outerSignal B s pi pick z w=z (pick p) := by
  by_cases hn : j.val≤s.val
  · have eq : j=s := Fin.ext (by omega)
    subst j
    simp only [outerSignal,e,le_refl,if_true]
    exact congrArg z (only p w e)
  · simp [outerSignal,e,hn]

theorem farSignalTie {I V R W} [DecidableEq V] (B : Network I V) {k}
    (C : Network R W) (L : Cover (wireNet B k) C) (s : Layer k) (pick : Port B → W)
    (only : ∀ p w, L.label w=.inr (p,s) → w=pick p) (z : W → Bool)
    (r : R) (p : Port B) (j : Layer k) (hr : L.row r=.inr (p,j)) (far : s.val<j.val)
    (t : Fin (C.size r)) : outerSignal B s L.label pick z (C.var r t)=z (pick p) := by
  suffices ∀ (r0 : E B k),r0=.inr (p,j) → ∀ a : Fin ((wireNet B k).size r0),
      L.label (C.var r t)=(wireNet B k).var r0 a →
      outerSignal B s L.label pick z (C.var r t)=z (pick p) from
    this _ hr _ (L.labels r t)
  rintro _ rfl a im
  change L.label (C.var r t) = (if a.val=0 then .inr (p,j) else before B p j) at im
  split at im
  · exact signal_far B s L.label pick only z _ p j im (by omega)
  · have nz : j.val≠0 := by omega
    simp only [before,nz,dif_neg] at im
    exact signal_far B s L.label pick only z _ p ⟨j.val-1,by omega⟩ im (by change s.val≤j.val-1;omega)

theorem finishNear {I V R W} [DecidableEq V] (B : Network I V) {k}
    (C : Network R W) (L : Cover (wireNet B k) C) (s : Layer k) (pick : Port B → W)
    (hits : ∀ p,L.label (pick p)=.inr (p,s)) (only : ∀ p w, L.label w=.inr (p,s) → w=pick p)
    (v : V) (z : W → Bool)
    (off : ∀ w, cutVar B s (L.label w)≠.inr v → z w=false)
    (ties : ∀ r,cutRow B s (L.row r)=.inr v → ∀ p q,z (C.var r p)=z (C.var r q))
    (uniqueVar : ∀ i,Function.Injective (B.var i))
    (split : NoSplit B) (bad : Bad (works C)) (mi : Minimal (works C))
    (occ : ∀ w,∃ r p,C.var r p=w) :
    ∀ w u,cutVar B s (L.label w)=.inr v → cutVar B s (L.label u)=.inr v → z w=z u := by
  classical
  let F := through B (wireFiber B k) C L
  let color := outerSignal B s L.label pick z
  let g (i : I) : Bool := decide (∃ p : Fin (B.size i), B.var i p=v ∧ z (pick ⟨i,p⟩)=true)
  have mark (i : I) (p : Fin (B.size i)) :
      z (pick ⟨i,p⟩)=(g i && decide (B.var i p=v)) := by
    by_cases h : B.var i p=v
    · have eq : (∃q : Fin (B.size i),B.var i q=v ∧ z (pick ⟨i,q⟩)=true) ↔ z (pick ⟨i,p⟩)=true := by
        constructor
        · rintro ⟨q,e,t⟩
          rwa [(uniqueVar i) (e.trans h.symm)] at t
        · exact fun t => ⟨p,h,t⟩
      simp [g,h,eq]
    · have o := off (pick ⟨i,p⟩) (by simp [hits,cutVar,h])
      simp [g,h,o]
  have edge (r : R) (hr : F.kind r=none) (a b : Fin (C.size r)) :
      color (C.var r a)=color (C.var r b) := by
    change wire_kind B k (L.row r)=none at hr
    cases e : L.row r with
    | inl _ => simp [wire_kind,e] at hr
    | inr pj =>
      obtain ⟨p,j⟩ := pj
      by_cases hn : j.val≤s.val
      · have row : cutRow B s (L.row r)=.inr (B.var p.1 p.2) := by simp [cutRow,e,hn]
        have near (q : Fin (C.size r)) :
            cutVar B s (L.label (C.var r q))=.inr (B.var p.1 p.2) := by
          rw [L.labels]
          exact binaryOwn B s _ _ _ row
        change outerSignal _ _ _ _ _ _ = outerSignal _ _ _ _ _ _
        rw [signal_near B s L.label pick z _ _ (near a),signal_near B s L.label pick z _ _ (near b)]
        by_cases h : B.var p.1 p.2=v
        · exact ties r (h ▸ row) a b
        · rw [off _ (by rw [near a]; simpa using h),off _ (by rw [near b];simpa using h)]
      · exact (farSignalTie B C L s pick only z r p j e (by omega) a).trans
          (farSignalTie B C L s pick only z r p j e (by omega) b).symm
  have body (r : R) (i : I) (h : F.kind r=some i) (t : Fin (C.size r)) :
      color (C.var r t)= (g i && decide (F.labels (C.var r t)=v)) := by
    change wire_kind B k (L.row r)=some i at h
    change color (C.var r t)=(g i && decide (orig B (L.label (C.var r t))=v))
    suffices ∀ (r0 : E B k),wire_kind B k r0=some i → ∀ q : Fin ((wireNet B k).size r0),
        L.label (C.var r t)=(wireNet B k).var r0 q →
        color (C.var r t)=(g i && decide (orig B (L.label (C.var r t))=v)) from
      this _ h _ (L.labels r t)
    rintro (j|pj) h' q im
    · have ji : j=i := Option.some.inj h'
      subst j
      change L.label (C.var r t)=.inr (⟨i,q⟩,Fin.last k) at im
      exact (signal_far B s L.label pick only z _ ⟨i,q⟩ (Fin.last k) im
        (Nat.le_of_lt_succ s.isLt)).trans (by simpa [im,orig] using mark i q)
    · contradiction
  have same := rigidSignal B F bad mi occ split v color g edge body
  have orig_near (x : X B k) (h : cutVar B s x=.inr v) : orig B x=v := by
    cases x with
    | inl u => exact Sum.inr.inj h
    | inr pj =>
      obtain ⟨p,j⟩ := pj
      by_cases hn : j.val≤s.val
      · simpa [cutVar,orig,hn] using h
      · simp [cutVar,hn] at h
  intro w u hw hu
  exact (signal_near B s L.label pick z w v hw).symm.trans
    ((same w u (orig_near _ hw) (orig_near _ hu)).trans (signal_near B s L.label pick z u v hu))

-- Strict expansion follows the pinned proof L_lib_25813.
namespace Expansion
def Good (len : ℕ → ℕ) (lit : ℕ → ℕ → ℕ) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p, p < len c ∧ ∃ q, q < len c ∧
    (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))

def sgn (l : ℕ) : ℚ := if l % 2 = 1 then -1 else 1

def mix (w : ℕ → ℚ) (A : ℕ → Bool) (v : ℕ) : Bool :=
  if w v = 0 then A v else decide (0 < w v)

def row (len : ℕ → ℕ) (lit : ℕ → ℕ → ℕ) (w : ℕ → ℚ) (c : ℕ) : ℚ :=
  ∑ p ∈ Finset.range (len c), sgn (lit c p) * w (lit c p / 2)

theorem bit_pos {w : ℕ → ℚ} (A : ℕ → Bool) {l : ℕ} (h : 0 < sgn l * w (l / 2)) :
    (mix w A (l / 2) != (l % 2 == 1)) = true := by
  by_cases e : l % 2 = 1
  · simp [sgn, e] at h
    simp [mix, e, ne_of_lt h, not_lt_of_gt h]
  · simp [sgn, e] at h
    simp [mix, e, ne_of_gt h, h]

theorem bit_neg {w : ℕ → ℚ} (A : ℕ → Bool) {l : ℕ} (h : sgn l * w (l / 2) < 0) :
    (mix w A (l / 2) != (l % 2 == 1)) = false := by
  by_cases e : l % 2 = 1
  · simp [sgn, e] at h
    simp [mix, e, ne_of_gt h, h]
  · simp [sgn, e] at h
    simp [mix, e, ne_of_lt h, not_lt_of_gt h]

theorem touched {len lit w c} (A : ℕ → Bool) (h : row len lit w c = 0)
    (hit : ∃ p, p < len c ∧ w (lit c p / 2) ≠ 0) : Good len lit (mix w A) c := by
  let f := fun p => sgn (lit c p) * w (lit c p / 2)
  change ∑ p ∈ Finset.range (len c), f p = 0 at h
  obtain ⟨i, hi, hn⟩ := hit
  have hne : f i ≠ 0 := mul_ne_zero (by simp [sgn]; split <;> norm_num) hn
  have hp : ∃ p ∈ Finset.range (len c), 0 < f p := by
    by_contra! hh
    exact hne ((Finset.sum_eq_zero_iff_of_nonpos hh).mp h i (Finset.mem_range.mpr hi))
  have hq : ∃ q ∈ Finset.range (len c), f q < 0 := by
    by_contra! hh
    exact hne ((Finset.sum_eq_zero_iff_of_nonneg hh).mp h i (Finset.mem_range.mpr hi))
  obtain ⟨p, pl, pp⟩ := hp
  obtain ⟨q, ql, qq⟩ := hq
  exact ⟨p, Finset.mem_range.mp pl, q, Finset.mem_range.mp ql, by
    rw [bit_pos A pp, bit_neg A qq]; decide⟩

theorem transfer {len lit A B c} (h : Good len lit A c)
    (e : ∀ p, p < len c → B (lit c p / 2) = A (lit c p / 2)) : Good len lit B c := by
  obtain ⟨p, hp, q, hq, hn⟩ := h
  exact ⟨p, hp, q, hq, by rw [e p hp, e q hq]; exact hn⟩

theorem combine {len lit w A c} (h : row len lit w c = 0)
    (g : Good len lit A c) : Good len lit (mix w A) c := by
  by_cases hit : ∃ p, p < len c ∧ w (lit c p / 2) ≠ 0
  · exact touched A h hit
  · push Not at hit
    exact transfer g fun p hp => by simp [mix, hit p hp]

def coord (X : Finset ℕ) (v : ℕ) : (X → ℚ) →ₗ[ℚ] ℚ :=
  if h : v ∈ X then LinearMap.proj (R := ℚ) ⟨v, h⟩ else 0

noncomputable def mat (len : ℕ → ℕ) (lit : ℕ → ℕ → ℕ) (X Y : Finset ℕ) :
    (X → ℚ) →ₗ[ℚ] (Y → ℚ) :=
  LinearMap.pi fun c => ∑ p ∈ Finset.range (len c), sgn (lit c p) • coord X (lit c p / 2)

theorem mat_apply {len lit} {X Y : Finset ℕ} (x : X → ℚ) (c : Y) :
    mat len lit X Y x c = row len lit (fun v => coord X v x) c := by
  simp [mat, row, LinearMap.sum_apply]

theorem row_add {len lit} (u w : ℕ → ℚ) (c : ℕ) :
    row len lit (fun v => u v + w v) c = row len lit u c + row len lit w c := by
  simp [row, mul_add, Finset.sum_add_distrib]

theorem bound (m n : ℕ) (len : ℕ → ℕ) (lit : ℕ → ℕ → ℕ) (S V : Finset ℕ)
    (cov : ∀ v, v < n → ∃ c, c < m ∧ ∃ p, p < len c ∧ lit c p / 2 = v)
    (bad : ¬ ∃ A, ∀ c, c < m → Good len lit A c)
    (minimal : ∀ c, c < m → ∃ A, ∀ d, d < m → d ≠ c → Good len lit A d)
    (sub : S ⊆ Finset.range m) (non : S.Nonempty) (proper : S ≠ Finset.range m)
    (mem : ∀ c ∈ S, ∀ p, p < len c → lit c p / 2 ∈ V) :
    S.card + n < V.card + m := by
  classical
  let X := Finset.range n \ V
  let Y := Finset.range m \ S
  let F := mat len lit X Y
  have outside (c) (hc : c ∈ S) (p) (hp : p < len c) : lit c p / 2 ∉ X :=
    fun h => (Finset.mem_sdiff.mp h).2 (mem c hc p hp)
  have ker (x : X → ℚ) (hx : F x = 0) : x = 0 := by
    funext v
    change x v = 0
    by_contra hv
    let w := fun i => coord X i x
    have zero (d) (hd : d < m) : row len lit w d = 0 := by
      by_cases ds : d ∈ S
      · apply Finset.sum_eq_zero
        intro p hp
        simp [w, coord, outside d ds p (Finset.mem_range.mp hp)]
      · let j : Y := ⟨d, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hd, ds⟩⟩
        exact (mat_apply x j).symm.trans (congrFun hx j)
    obtain ⟨c, hc, p, hp, he⟩ := cov v (Finset.mem_range.mp (Finset.mem_sdiff.mp v.property).1)
    obtain ⟨A, ha⟩ := minimal c hc
    apply bad
    refine ⟨mix w A, fun d hd => ?_⟩
    by_cases e : d = c
    · subst d
      apply touched A (zero c hc)
      exact ⟨p, hp, by simpa [he, w, coord, v.property, LinearMap.proj_apply] using hv⟩
    · exact combine (zero d hd) (ha d hd e)
  have inj : Function.Injective F := by
    intro x y h
    exact sub_eq_zero.mp (ker (x - y) (by rw [map_sub, h, sub_self]))
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  simp only [Module.finrank_pi, Fintype.card_coe] at dim
  by_contra! fail
  have xn := Finset.card_le_card_sdiff_add_card (s := Finset.range n) (t := V)
  have ym := Finset.card_sdiff_add_card_eq_card sub
  change X.card + V.card ≥ (Finset.range n).card at xn
  change Y.card + S.card = (Finset.range m).card at ym
  rw [Finset.card_range] at xn ym
  have eq : X.card = Y.card := by omega
  have onto : Function.Surjective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      simpa only [Module.finrank_pi, Fintype.card_coe] using eq)).mp inj
  obtain ⟨c, hc⟩ := (Finset.sdiff_nonempty.mpr (fun h => proper (Finset.Subset.antisymm sub h)) :
    Y.Nonempty)
  obtain ⟨A, ha⟩ := minimal c (Finset.mem_range.mp (Finset.mem_sdiff.mp hc).1)
  let b := fun v => if A v then (1 : ℚ) else -1
  obtain ⟨x, hx⟩ := onto (fun j => -row len lit b j)
  let w := fun v => coord X v x + b v
  obtain ⟨s, hs⟩ := non
  obtain ⟨B, hb⟩ := minimal s (Finset.mem_range.mp (sub hs))
  apply bad
  refine ⟨mix w B, fun d hd => ?_⟩
  by_cases ds : d ∈ S
  · apply transfer (ha d hd (fun h => (Finset.mem_sdiff.mp hc).2 (h ▸ ds)))
    intro p hp
    cases e : A (lit d p / 2) <;> simp [mix, w, coord, outside d ds p hp, b, e]
  · apply combine _ (hb d hd (fun h => ds (h ▸ hs)))
    let j : Y := ⟨d, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hd, ds⟩⟩
    have he := (mat_apply x j).symm.trans (congrFun hx j)
    exact (row_add (fun v => coord X v x) b d).trans (by rw [show row len lit (fun v => coord X v x) d = -row len lit b d from he, neg_add_cancel])

end Expansion

def partCard {A Z : Type} [Fintype A] [DecidableEq Z] (f : A → Z) (z : Z) :=
  Fintype.card {a // f a=z}

theorem groupSum {A I V : Type} [Fintype A] [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    (f : A → I ⊕ V) : Fintype.card A = (∑ i, partCard f (.inl i)) + ∑ v,partCard f (.inr v) := by
  classical
  let split : (Σ z, {x : A // f x=z}) ≃ A :=
    { toFun := fun s => s.2.val
      invFun := fun x => ⟨f x,⟨x,rfl⟩⟩
      left_inv := by rintro ⟨z,⟨x,rfl⟩⟩;rfl
      right_inv := fun _ => rfl }
  simpa [Fintype.card_sigma,Fintype.sum_sum_type,partCard] using (Fintype.card_congr split).symm

theorem physicalPrice {Z : Type} [DecidableEq Z] (Cp : List (List Nat))
    (hs : Square Cp) (f : Nat → Nat)
    (bad : ¬∃ A,∀ c<Cp.length,phys Cp A c)
    (mini : ∀ c<Cp.length,∃ A,∀ d<Cp.length,d≠c → phys Cp A d)
    (gr gw : Fin Cp.length → Z) (z : Z)
    (here : ∃ r,gr r=z) (other : ∃ r,gr r≠z)
    (owned : ∀ r p,gw ((normalNet Cp hs f).var r p)=z → gr r=z) :
    partCard gw z + 1 ≤ partCard gr z := by
  classical
  let m := Cp.length
  let R := Finset.univ.filter (fun r : Fin m => gr r=z)
  let W := Finset.univ.filter (fun w : Fin m => gw w=z)
  let rs := (Finset.univ \ R).map Fin.valEmbedding
  let ws := (Finset.univ \ W).map Fin.valEmbedding
  have sub : rs ⊆ Finset.range m := by
    intro x hx;obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hx;exact Finset.mem_range.mpr u.isLt
  obtain ⟨rh,hrh⟩ := here
  obtain ⟨ro,hro⟩ := other
  have memR : (rh : Fin m)∈R := by simp [R,hrh]
  have nmemR : (ro : Fin m)∉R := by simp [R,hro]
  have emem (x : Fin m) : x.val∈rs ↔ x∉R := by
    constructor
    · intro hx
      obtain ⟨a,ha,eq⟩ := Finset.mem_map.mp hx
      have ex : a=x := Fin.ext eq
      exact ex ▸ (Finset.mem_sdiff.mp ha).2
    · intro hn
      exact Finset.mem_map.mpr ⟨x,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩,rfl⟩
  have mem : rs.Nonempty := ⟨ro.val,(emem ro).mpr nmemR⟩
  have prop : rs≠Finset.range m := by
    intro e
    have := (emem rh).mp (e ▸ Finset.mem_range.mpr rh.isLt)
    exact this memR
  have ins (d : Nat) (hd : d∈rs) (p : Nat) (hp : p<(Cp.getD d []).length) :
      raw Cp d p/2∈ws := by
    let r : Fin m := ⟨d,Finset.mem_range.mp (sub hd)⟩
    let w : Fin m := (normalNet Cp hs f).var r ⟨p,hp⟩
    have out : w∉W := by
      intro hw
      apply (emem r).mp hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,owned r ⟨p,hp⟩ (Finset.mem_filter.mp hw).2⟩
    exact Finset.mem_map.mpr ⟨w,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,out⟩,rfl⟩
  have bound := PEqualNP.Outside.L_lib_26063_aux.Expansion.bound m m
    (fun c => (Cp.getD c []).length) (raw Cp) rs ws hs.2 bad mini sub mem prop ins
  have ar := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ R)
  have aw := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ W)
  simp only [Finset.card_map,rs,ws,Finset.card_univ,Fintype.card_fin] at bound ar aw
  have rcard : partCard gr z=R.card := by
    rw [partCard,Fintype.card_subtype]
  have wcard : partCard gw z=W.card := by
    rw [partCard,Fintype.card_subtype]
  omega

-- This seven-row seed is from L_lib_25819.
def baseSize (i : Fin 7) := if i=0 then 2 else 3
def baseLit (i : Fin 7) (j : Nat) := (![![0,6,0],![2,7,9],![6,9,11],![0,5,8],![2,6,11],
  ![0,3,5],![4,7,11]] : Fin 7 → Fin 3 → Nat) i ⟨j%3,Nat.mod_lt _ (by decide)⟩
def seedB : Network (Fin 7) (Fin 6) where
  size := baseSize
  var i j := ⟨(baseLit i j.val/2)%6,Nat.mod_lt _ (by decide)⟩
  neg i j := baseLit i j.val % 2==1

def readN {n : Nat} (k : Nat) (i : Fin n) := k.testBit i.val

theorem encodeBits (n : ℕ) (a : Fin n → Bool) :
    ∃ k : Fin (2^n),∀ i, readN k.val i=a i := by
  induction n with
  | zero => exact ⟨0,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih (fun i => a i.castSucc)
    have pos : 0<2^n := Nat.two_pow_pos n
    let t := if a (Fin.last n) then 2^n+k.val else k.val
    have low : k.val<2^n := k.isLt
    have lt : t<2^(n+1) := by unfold t;rw [pow_succ];split <;> omega
    refine ⟨⟨t,lt⟩,?_⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change t.testBit n=a (Fin.last n)
      cases h : a (Fin.last n) <;> simp [t,h,Nat.testBit_two_pow_add_eq,Nat.testBit_eq_false_of_lt low]
    · change t.testBit j.val=a j.castSucc
      cases h : a (Fin.last n) <;> simpa [t,h,Nat.testBit_two_pow_add_gt j.isLt,readN] using hk j

theorem oldShape : ∀ i,seedB.size i=2 ∨ seedB.size i=3 := by decide +kernel
theorem oldDistinct : ∀ i,Function.Injective (seedB.var i) := by
  unfold Function.Injective
  decide +kernel
theorem oldUsed : ∀ v,∃ i p,seedB.var i p=v := by decide +kernel
theorem oldTwo : ∀i (p : Fin (seedB.size i)), ∃q : Fin (seedB.size i), q≠p := by decide +kernel

theorem seedFail : ∀k : Fin 64,¬∀ i,works seedB (readN k.val) i := by
  unfold works NAE
  decide +kernel

theorem seedMini : ∀i : Fin 7,∃k : Fin 64,∀j,j≠i → works seedB (readN k.val) j := by
  unfold works NAE
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 14000000 in
theorem seedMask : ∀v : Fin 6,∀g : Fin 128,
    (∃i p,seedB.var i p=v ∧ readN g.val i=true) →
    (∃i p,seedB.var i p=v ∧ readN g.val i=false) →
    ∃a : Fin 64,∀i,Flipped seedB v (readN g.val) (readN a.val) i := by
  intro v
  unfold Flipped NAE
  fin_cases v <;> decide +kernel

theorem oldBad : Bad (works seedB) := by
  rintro ⟨a,h⟩
  obtain ⟨k,hk⟩ := encodeBits 6 a
  exact seedFail k ((funext hk).symm ▸ h)

theorem oldMin : Minimal (works seedB) := by
  intro i
  obtain ⟨k,h⟩ := seedMini i
  exact ⟨_,h⟩

theorem oldSplit : NoSplit seedB := by
  intro v g t f
  obtain ⟨k,hk⟩ := encodeBits 7 g
  have eq : readN k.val = g := funext hk
  rw [←eq] at t f ⊢
  obtain ⟨a,h⟩ := seedMask v k t f
  exact ⟨_,h⟩


theorem xor_recover {a b c d : Bool} (h : xor a b = xor c d) :
    xor a c = xor b d := by cases a <;> cases b <;> cases c <;> cases d <;> simp_all [xor]

theorem binaryCost {V E : Type} [Fintype V] [Fintype E] (lo hi : E → V) (root : V)
    (rigid : ∀ A : V → Bool, (∀ e, A (lo e) = A (hi e)) → ∀ v, A v = A root) :
    Fintype.card V ≤ Fintype.card E + 1 := by
  classical
  let code (A : V → Bool) : (E → Bool) × Bool := (fun e => xor (A (lo e)) (A (hi e)), A root)
  have inj : Function.Injective code := by
    intro a b eq
    have h : ∀ e, xor (a (lo e)) (b (lo e)) = xor (a (hi e)) (b (hi e)) := fun e =>
      xor_recover (congrArg (fun z : (E → Bool) × Bool => z.1 e) eq)
    have z : a root=b root := congrArg Prod.snd eq
    funext v
    have hv := rigid (fun x => xor (a x) (b x)) h v
    rw [z] at hv
    cases h1 : a v <;> cases h2 : b v <;> cases h3 : b root <;> simp_all [xor]
  have h := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_prod] at h
  by_contra! gt
  have bad : (2:Nat)^(Fintype.card E+1) < 2^Fintype.card V :=
    Nat.pow_lt_pow_right (by decide) gt
  rw [pow_succ] at bad
  omega

theorem privatePrice {m : ℕ} (R P : Finset ℕ) (hr : R ⊆ Finset.range m)
    (hp : P ⊆ Finset.range m)
    (strict : (Finset.range m \ R).card + m < (Finset.range m \ P).card + m) :
    P.card + 1 ≤ R.card := by
  have a := Finset.card_sdiff_add_card_eq_card hr
  have b := Finset.card_sdiff_add_card_eq_card hp
  rw [Finset.card_range] at a b
  omega

theorem priceSum {I J : Type} [Fintype I] [Fintype J]
    (mc ec : I → ℕ) (mv ev deg : J → ℕ) (m n : ℕ)
    (hc : ∀ i, ec i + 1 ≤ mc i) (hv : ∀ j, ev j + deg j ≤ mv j + 1)
    (rows : m = (∑ i, mc i) + ∑ j, mv j)
    (cols : n = (∑ i, ec i) + (∑ j, ev j) + ∑ j, deg j)
    (gap : Fintype.card J < Fintype.card I) : n < m := by
  classical
  have a := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hc i)
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hv j)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at a b
  omega



theorem separator {X W J P : Type} [Fintype X] [Fintype W] [Fintype J]
    (f : W → X) (sur : Function.Surjective f) (tag : P → J → X)
    (separate : ∀ p q j k, tag p j=tag q k → j=k)
    (bound : Fintype.card W < Fintype.card X + Fintype.card J) :
    ∃ j, ∀ p u v, f u=tag p j → f v=tag p j → u=v := by
  classical
  choose s hs using sur
  by_contra! no
  have extra (j : J) : ∃ p w, f w=tag p j ∧ w≠s (tag p j) := by
    obtain ⟨p,u,v,hu,hv,hne⟩ := no j
    by_cases h : u=s (tag p j)
    · exact ⟨p,v,hv,fun h' => hne (h.trans h'.symm)⟩
    · exact ⟨p,u,hu,h⟩
  choose p w hw hn using extra
  let both : X ⊕ J → W := Sum.elim s w
  have inj : Function.Injective both := by
    intro a b h
    cases a with
    | inl x =>
      cases b with
      | inl y => exact congrArg Sum.inl (by simpa only [both,Sum.elim_inl,hs] using congrArg f h)
      | inr j =>
        change s x=w j at h
        have e : x=tag (p j) j := by simpa only [hs,hw] using congrArg f h
        exact (hn j (h.symm.trans (congrArg s e))).elim
    | inr j =>
      cases b with
      | inl x =>
        change w j=s x at h
        have e : tag (p j) j=x := by simpa only [hs,hw] using congrArg f h
        exact (hn j (h.trans (congrArg s e.symm))).elim
      | inr k =>
        change w j=w k at h
        exact congrArg Sum.inr (separate _ _ _ _ (by simpa only [hw] using congrArg f h))
  have lower := Fintype.card_le_of_injective both inj
  rw [Fintype.card_sum] at lower
  omega


theorem nearPrice {I V R W : Type} [Fintype R] [Fintype W] [DecidableEq I] [DecidableEq V]
    (B : Network I V) {k : Nat} (C : Network R W) (L : Cover (wireNet B k) C)
    (s : Layer k) (v : V) (occ : ∀ w,∃ r p,C.var r p=w)
    (sur : Function.Surjective L.label)
    (rule : ∀ z : W → Bool,
      (∀ w,cutVar B s (L.label w)≠.inr v → z w=false) →
      (∀ r,cutRow B s (L.row r)=.inr v → ∀ p q,z (C.var r p)=z (C.var r q)) →
      ∀ w u,cutVar B s (L.label w)=.inr v → cutVar B s (L.label u)=.inr v → z w=z u) :
    partCard (fun w => cutVar B s (L.label w)) (.inr v) ≤
      partCard (fun r => cutRow B s (L.row r)) (.inr v) + 1 := by
  classical
  let U := {w : W // cutVar B s (L.label w)=.inr v}
  let J := {r : R // cutRow B s (L.row r)=.inr v}
  have num (r : J) : C.size r.val=2 := by
    rw [L.shape]
    have h := r.property
    cases e : L.row r.val with
    | inl i => simp [cutRow,e] at h
    | inr pj => rfl
  let spot (r : J) (p : Fin (C.size r.val)) : U :=
    ⟨C.var r.val p,by rw [L.labels];exact binaryOwn B s _ _ _ r.property⟩
  let left (r : J) := spot r (Fin.cast (num r).symm (0 : Fin 2))
  let right (r : J) := spot r (Fin.cast (num r).symm (1 : Fin 2))
  obtain ⟨w,hw⟩ := sur (Sum.inl v)
  let root : U := ⟨w,by simp [hw,cutVar]⟩
  apply binaryCost left right root
  intro a equal u
  let z (w : W) := if h : cutVar B s (L.label w)=.inr v then a ⟨w,h⟩ else false
  have val (w : U) : z w.val=a w := by simp [z,w.property]
  have tied (r : R) (hr : cutRow B s (L.row r)=.inr v) (p q : Fin (C.size r)) :
      z (C.var r p)=z (C.var r q) := by
    let j : J := ⟨r,hr⟩
    have bit (p : Fin (C.size r)) : a (spot j p)=a (left j) := by
      have lt : p.val<2 := (num j) ▸ p.isLt
      by_cases hz : p.val=0
      · have eq : p=Fin.cast (num j).symm (0 : Fin 2) := Fin.ext hz
        rw [eq]
      · have eq : p=Fin.cast (num j).symm (1 : Fin 2) := Fin.ext (by change p.val=1;omega)
        exact eq ▸ (equal j).symm
    exact (val (spot j p)).trans ((bit p).trans ((bit q).symm.trans (val (spot j q)).symm))
  exact (val u).symm.trans ((rule z (fun w h => by simp [z,h]) tied _ _ u.property root.property).trans (val root))

theorem bagContradiction {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    {M : Nat} (gr gw : Fin M → I ⊕ V)
    (body : ∀ i, partCard gw (.inl i)+1 ≤ partCard gr (.inl i))
    (near : ∀ v, partCard gw (.inr v) ≤ partCard gr (.inr v)+1)
    (gap : Fintype.card V < Fintype.card I) : False := by
  have a := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => body i)
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => near v)
  have m := groupSum gr
  have n := groupSum gw
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at a b
  omega

theorem emit_used {I V : Type} [Fintype I] [Fintype V] (B : Network I V)
    (occ : ∀v,∃i p,B.var i p=v) : ∀ v<Fintype.card V,∃ c<(emit B).length,
      ∃ p<((emit B).getD c []).length,raw (emit B) c p/2=v := by
  intro v hv
  obtain ⟨i,p,eq⟩ := occ ((Fintype.equivFin V).symm ⟨v,hv⟩)
  refine ⟨((Fintype.equivFin I) i).val,by simpa [emit_len] using ((Fintype.equivFin I) i).isLt,
    p.val,by rw [emit_row,List.length_ofFn];exact p.isLt,?_⟩
  rw [emit_at,(code_parts _ _).1,eq]
  simp

theorem emit_shape {I V : Type} [Fintype I] [Fintype V] (B : Network I V)
    (shape : ∀i,B.size i=2 ∨ B.size i=3) (inj : ∀ i,Function.Injective (B.var i)) :
    ∀ c<(emit B).length, ((((emit B).getD c []).length=2 ∨ ((emit B).getD c []).length=3) ∧
        ∀ p<((emit B).getD c []).length,raw (emit B) c p/2<Fintype.card V ∧
        ∀ q<p,raw (emit B) c q/2≠raw (emit B) c p/2) := by
  intro c hc
  let i := (Fintype.equivFin I).symm ⟨c,by simpa [emit_len] using hc⟩
  have eq : ((Fintype.equivFin I) i).val=c := by simp [i]
  rw [←eq]
  have len : ((emit B).getD ((Fintype.equivFin I) i).val []).length=B.size i := by rw [emit_row,List.length_ofFn]
  rw [len]
  refine ⟨shape i,?_⟩
  intro p hp
  have value (t : Fin (B.size i)) :
      raw (emit B) ((Fintype.equivFin I) i).val t.val /2=((Fintype.equivFin V) (B.var i t)).val := by
    rw [emit_at,(code_parts _ _).1]
  refine ⟨(value ⟨p,hp⟩).symm ▸ ((Fintype.equivFin V) (B.var i ⟨p,hp⟩)).isLt,?_⟩
  intro q hq same
  have fail := inj i ((Fintype.equivFin V).injective (Fin.ext ((value ⟨q,by omega⟩).symm.trans
    (same.trans (value ⟨p,hp⟩)))))
  exact (ne_of_lt hq) (congrArg Fin.val fail)

theorem emit_bad {I V : Type} [Fintype I] [Fintype V] (B : Network I V)
    (bad : Bad (works B)) : ¬∃ A,∀c<(emit B).length,phys (emit B) A c := by
  rintro ⟨A,h⟩
  exact bad ⟨_,fun i => (phys_iff B i A).mp (h _ (by simpa [emit_len] using ((Fintype.equivFin I) i).isLt))⟩

noncomputable def onNat {V : Type} [Fintype V] (A : V → Bool) (n : Nat) :=
  if h : n<Fintype.card V then A ((Fintype.equivFin V).symm ⟨n,h⟩) else false

theorem emit_min {I V : Type} [Fintype I] [Fintype V] (B : Network I V)
    (mi : Minimal (works B)) :
    ∀c<(emit B).length,∃ A,∀ d<(emit B).length,d≠c → phys (emit B) A d := by
  intro c hc
  let i := (Fintype.equivFin I).symm ⟨c,by simpa [emit_len] using hc⟩
  have ei : ((Fintype.equivFin I) i).val=c := by simp [i]
  obtain ⟨A,ha⟩ := mi i
  refine ⟨onNat A,?_⟩
  intro d hd neq
  let j := (Fintype.equivFin I).symm ⟨d,by simpa [emit_len] using hd⟩
  have ej : ((Fintype.equivFin I) j).val=d := by simp [j]
  rw [←ej,phys_iff]
  have eq : (fun v : V => onNat A ((Fintype.equivFin V) v).val)=A := by
    funext v
    simp [onNat]
  rw [eq]
  apply ha j
  intro e
  exact neq (ej.symm.trans ((congrArg (fun u => ((Fintype.equivFin I) u).val) e).trans ei))

theorem wireMin' (k : Nat) : Minimal (works (wireNet seedB k)) := by
  intro i
  obtain ⟨A,h⟩ := stretchMin seedB k oldTwo oldBad oldMin i
  exact ⟨A,fun j d => (works_wire _ _ _ _).mpr (h j d)⟩

theorem wireBad' (k : Nat) : Bad (works (wireNet seedB k)) := by
  rintro ⟨a,h⟩
  exact stretchBad seedB k oldBad ⟨a,fun j => (works_wire _ _ _ _).mp (h j)⟩

theorem wireShape' (k : Nat) : ∀i,(wireNet seedB k).size i=2 ∨ (wireNet seedB k).size i=3 := by
  rintro (i|pj)
  · exact oldShape i
  · exact Or.inl rfl

theorem noSmall (T : Nat) (Cp : List (List Nat)) (f : Nat → Nat)
    (hs : Square Cp) (hb : ¬∃ A,∀c<Cp.length,phys Cp A c)
    (hm : ∀c<Cp.length,∃ A,∀d<Cp.length,d≠c → phys Cp A d)
    (ho : On Cp (emit (wireNet seedB (T+1))) f)
    (small : Cp.length≤(emit (wireNet seedB (T+1))).length+T) : False := by
  classical
  let k := T+1
  let C := normalNet Cp hs f
  let L : Cover (wireNet seedB k) C := physicalCover _ Cp hs f ho
  have bad := normal_bad Cp hs f hb
  have mini := normal_min Cp hs f hm
  have occ := normal_occ Cp hs f
  have row := ontoRows _ _ L (wireMin' k) bad
  have sur := ontoVars _ _ L row (wire_occ seedB k oldUsed)
  have fit : Fintype.card (Fin Cp.length)<Fintype.card (X seedB k)+Fintype.card (Layer k) := by
    rw [emit_len] at small
    simp only [E,X,Fintype.card_sum,Fintype.card_prod,Layer,Fintype.card_fin,k] at small ⊢
    omega
  obtain ⟨s,only⟩ := separator L.label sur (fun (p : Port seedB) (j : Layer k) => Sum.inr (p,j))
    (fun p q j l eq => congrArg Prod.snd (Sum.inr.inj eq)) fit
  choose pick hits using (fun p : Port seedB => sur (Sum.inr (p,s)))
  have unique (p : Port seedB) (w) (h : L.label w=.inr (p,s)) : w=pick p :=
    only p w (pick p) h (hits p)
  let gr (r : Fin Cp.length) := cutRow seedB s (L.row r)
  let gw (w : Fin Cp.length) := cutVar seedB s (L.label w)
  apply bagContradiction gr gw _ _ (by decide)
  · intro i
    have has (j : Fin 7) : ∃r,gr r=.inl j := by
      obtain ⟨r,hr⟩ := row (.inl j)
      exact ⟨r,by simp [gr,hr,cutRow]⟩
    have another : ∀ i : Fin 7, ∃j : Fin 7,j≠i := by decide
    obtain ⟨j,ne⟩ := another i
    obtain ⟨r,hr⟩ := has j
    apply physicalPrice Cp hs f hb hm gr gw (.inl i) (has i) ⟨r,by simp [hr,ne]⟩
    intro r p hw
    apply bodyOwn seedB s (L.row r) (Fin.cast (L.shape r) p) i
    change cutVar seedB s (L.label (C.var r p))=.inl i at hw
    rwa [L.labels] at hw
  · intro v
    exact nearPrice seedB C L s v occ sur (fun z off ties =>
      finishNear seedB C L s pick hits unique v z off ties oldDistinct oldSplit bad mini occ)

end PEqualNP.Outside.L_lib_26063_aux

open PEqualNP.Outside.L_lib_26063_aux in
theorem PEqualNP.Outside.L_lib_26063 : ∀ T : ℕ, ∃ (Cl : List (List ℕ)) (n : ℕ),
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
  let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
    ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
  (∀ c : ℕ, c < Cl.length → (((Cl.getD c []).length = 2 ∨ (Cl.getD c []).length = 3) ∧
     (∀ p : ℕ, p < (Cl.getD c []).length → ((Cl.getD c []).getD p 0 / 2 < n ∧
        (∀ q : ℕ, q < p → (Cl.getD c []).getD q 0 / 2 ≠ (Cl.getD c []).getD p 0 / 2))))) ∧
  (∀ v : ℕ, v < n → ∃ c : ℕ, c < Cl.length ∧ ∃ p : ℕ, p < (Cl.getD c []).length ∧ (Cl.getD c []).getD p 0 / 2 = v) ∧
  bad Cl ∧ minl Cl ∧ Cl.length = n + 1 ∧
  ¬ ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ Cl.length + T := by
  intro T
  let k := T+1
  let B := wireNet seedB k
  refine ⟨emit B,Fintype.card (X seedB k),?_,?_,?_,?_,?_,?_⟩
  · exact emit_shape B (wireShape' k) (wire_distinct seedB k)
  · exact emit_used B (wire_occ seedB k oldUsed)
  · exact emit_bad B (wireBad' k)
  · exact emit_min B (wireMin' k)
  · rw [emit_len]
    change Fintype.card (E seedB k)=Fintype.card (X seedB k)+1
    simp only [E,X,Fintype.card_sum,Fintype.card_fin]
    omega
  · rintro ⟨Cp,f,⟨hs,hb,hm,ho⟩,small⟩
    exact noSmall T Cp f hs hb hm ho small

