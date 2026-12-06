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
    let x := A (.inr (p,j))
    let y := A (before B p j)
    change (∃a b : Fin 2, xor (if a.val=0 then x else y) (decide (a.val≠0)) ≠
      xor (if b.val=0 then x else y) (decide (b.val≠0))) ↔ x=y
    have h : ∀u v : Bool,
      (∃a b : Fin 2, xor (if a.val=0 then u else v) (decide (a.val≠0)) ≠
      xor (if b.val=0 then u else v) (decide (b.val≠0))) ↔ u=v := by decide
    exact h x y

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
    simpa using h'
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
  cases c with
  | inl j =>
    simpa [wireNet,cutVar,cutRow,apply_ite] using h
  | inr x =>
    obtain ⟨pj,j⟩ := x
    by_cases hn : j.val≤s.val
    · change cutVar B s (if p.val=0 then .inr (pj,j) else before B pj j)=Sum.inl i at h
      split at h
      · simp [cutVar,hn] at h
      · rw [near_before B s pj j hn] at h
        contradiction
    · change (if j.val≤s.val then Sum.inr (B.var pj.1 pj.2) else Sum.inl pj.1)=Sum.inl i
      rw [if_neg hn]
      change cutVar B s (if p.val=0 then .inr (pj,j) else before B pj j)=Sum.inl i at h
      have nz : j.val≠0 := by omega
      split at h
      · simpa [cutVar,hn] using h
      · unfold before at h
        simp only [nz,dif_neg] at h
        unfold cutVar at h
        split at h
        · contradiction
        · exact h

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

structure Cover {I V : Type} (B : Network I V) {R W : Type} (C : Network R W) where
  row : R → I
  label : W → V
  shape : ∀ r,C.size r=B.size (row r)
  labels : ∀ r p,label (C.var r p)=B.var (row r) (Fin.cast (shape r) p)
  signs : ∀ r p,C.neg r p=B.neg (row r) (Fin.cast (shape r) p)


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
    simpa only [L.signs,Fin.cast_cast,Fin.cast_refl] using n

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
      fin_cases p <;> fin_cases q <;> simp [wireNet,orig_before,orig]
  tieBits := by
    rintro (i|pj) h
    · contradiction
    · exact ⟨(0 : Fin 2),(1 : Fin 2),by decide⟩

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
    simp [outerSignal,e,only p w e]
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
    exact signal_far B s L.label pick only z _ p ⟨j.val-1,by omega⟩ im (by omega)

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
    · cases h'
      change L.label (C.var r t)=.inr (⟨j,q⟩,Fin.last k) at im
      exact (signal_far B s L.label pick only z _ ⟨j,q⟩ (Fin.last k) im
        (Nat.le_of_lt_succ s.isLt)).trans (by simpa [im,orig] using mark j q)
    · contradiction
  have same := rigidSignal B F bad mi occ split v color g edge body
  have orig_near (x : X B k) (h : cutVar B s x=.inr v) : orig B x=v := by
    cases x with
    | inl u => exact Sum.inr.inj h
    | inr pj =>
      obtain ⟨p,j⟩ := pj
      by_cases hn : j.val≤s.val <;> simp [cutVar,orig,hn] at *
  intro w u hw hu
  exact (signal_near B s L.label pick z w v hw).symm.trans
    ((same w u (orig_near _ hw) (orig_near _ hu)).trans (signal_near B s L.label pick z u v hu))


end PEqualNP.Outside.L_lib_26063_aux
