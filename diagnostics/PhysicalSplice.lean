import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9753.GuardErase
variable {L R : Type}
def Hit (E : L → R → Prop) (X : L → Prop) (Y : R → Prop) :=
  ∃ p q, X p ∧ Y q ∧ E p q
def single {T : Type} (a : T) (t : T) : Prop := t=a
def pair {T : Type} (a b : T) (t : T) : Prop := t=a ∨ t=b
theorem atCell (E : L → R → Prop) (p : L) (q : R) :
    Hit E (single p) (single q) ↔ E p q := by
  constructor
  · rintro ⟨x,y,rfl,rfl,h⟩
    exact h
  · intro h; exact ⟨p,q,rfl,rfl,h⟩

variable (E P Q : L → R → Prop) (D : (L → Prop) → (R → Prop) → Prop)
def Mon : Prop := ∀ X Z Y W, (∀ p, X p → Z p) → (∀ q, Y q → W q) → D X Y → D Z W
def Realizes := ∀ X Y, Hit E X Y ↔ Hit P X Y ∨ (Hit Q X Y ∧ ¬D X Y)
def BadRow (p : L) := ∃ q, Q p q ∧ ¬E p q
def BadCol (q : R) := ∃ p, Q p q ∧ ¬E p q

theorem pure (ok : Realizes E P Q D) (p : L) (q : R) (h : P p q) : E p q :=
  (atCell E p q).mp ((ok _ _).mpr (Or.inl ((atCell P p q).mpr h)))

theorem mustMask (ok : Realizes E P Q D) {p : L} {q : R} (extra : Q p q) (bad : ¬E p q) :
    D (single p) (single q) := by
  classical
  by_contra h
  exact bad ((atCell E p q).mp ((ok _ _).mpr (Or.inr ⟨(atCell Q p q).mpr extra,h⟩)))

theorem forcedRow (ok : Realizes E P Q D) (mon : Mon D) {p : L} {q : R}
    (ep : E p q) (bad : BadRow E Q p) : P p q := by
  obtain ⟨r,qr,er⟩ := bad
  have mask : D (single p) (pair q r) :=
    mon _ _ _ _ (fun _ h => h) (fun _ h => Or.inr h) (mustMask E P Q D ok qr er)
  have e : Hit E (single p) (pair q r) := ⟨p,q,rfl,Or.inl rfl,ep⟩
  obtain ⟨u,v,up,hv,pv⟩ := ((ok _ _).mp e).resolve_right (fun h => h.2 mask)
  change u=p at up
  subst u
  rcases hv with eq | eq
  · exact eq ▸ pv
  · exact False.elim (er (pure E P Q D ok p r (eq ▸ pv)))

theorem forcedCol (ok : Realizes E P Q D) (mon : Mon D) {p : L} {q : R}
    (ep : E p q) (bad : BadCol E Q q) : P p q := by
  obtain ⟨r,qr,er⟩ := bad
  have mask : D (pair p r) (single q) :=
    mon _ _ _ _ (fun _ h => Or.inr h) (fun _ h => h) (mustMask E P Q D ok qr er)
  have e : Hit E (pair p r) (single q) := ⟨p,q,Or.inl rfl,rfl,ep⟩
  obtain ⟨u,v,hu,vq,pu⟩ := ((ok _ _).mp e).resolve_right (fun h => h.2 mask)
  change v=q at vq
  subst v
  rcases hu with eq | eq
  · exact eq ▸ pu
  · exact False.elim (er (pure E P Q D ok r q (eq ▸ pu)))

theorem deleteEither (ok : Realizes E P Q D) (mon : Mon D) (p : L) (q : R) :
    (E p q ↔ P p q ∨ (Q p q ∧ ¬ BadRow E Q p)) ∧
    (E p q ↔ P p q ∨ (Q p q ∧ ¬ BadCol E Q q)) := by
  classical
  have split (h : E p q) : P p q ∨ Q p q := by
    rcases (ok _ _).mp ((atCell E p q).mpr h) with z | z
    · exact Or.inl ((atCell P p q).mp z)
    · exact Or.inr ((atCell Q p q).mp z.1)
  constructor
  · constructor
    · intro h; by_cases b : BadRow E Q p
      · exact Or.inl (forcedRow E P Q D ok mon h b)
      · exact (split h).imp_right (fun t => ⟨t,b⟩)
    · rintro (h | ⟨h,b⟩)
      · exact pure E P Q D ok p q h
      · by_contra n
        exact b ⟨q,h,n⟩
  · constructor
    · intro h; by_cases b : BadCol E Q q
      · exact Or.inl (forcedCol E P Q D ok mon h b)
      · exact (split h).imp_right (fun t => ⟨t,b⟩)
    · rintro (h | ⟨h,b⟩)
      · exact pure E P Q D ok p q h
      · by_contra n
        exact b ⟨p,h,n⟩
def NoSquare (E : L → R → Prop) := ∀ a b c d, a≠b → c≠d →
  E a c → E a d → E b c → E b d → False

theorem loneMissing (ok : Realizes E P Q D) (mon : Mon D) (sq : NoSquare E)
    (X : L → Prop) (Y : R → Prop) (sub : ∀ p q, X p → Y q → Q p q)
    {a p u : L} {b q v : R} (xa : X a) (yb : Y b) (bad : ¬E a b)
    (xp : X p) (yq : Y q) (ep : E p q) (mp : ¬P p q)
    (xu : X u) (yv : Y v) (eu : E u v) (mu : ¬P u v) : p=u ∧ q=v := by
  classical
  have goodR {i : L} {j : R} (e : E i j) (nom : ¬P i j) {k : R} (r : Q i k) : E i k := by
    by_contra n
    exact nom (forcedRow E P Q D ok mon e ⟨k,r,n⟩)
  have goodC {i : L} {j : R} (e : E i j) (nom : ¬P i j) {k : L} (r : Q k j) : E k j := by
    by_contra n
    exact nom (forcedCol E P Q D ok mon e ⟨k,r,n⟩)
  have pa : p≠a := by
    intro h
    subst p
    exact bad (goodR ep mp (sub _ _ xa yb))
  have qb : q≠b := by
    intro h
    subst q
    exact bad (goodC ep mp (sub _ _ xa yb))
  constructor
  · by_contra pu
    exact sq p u q b pu qb ep (goodR ep mp (sub _ _ xp yb))
      (goodR eu mu (sub _ _ xu yq)) (goodR eu mu (sub _ _ xu yb))
  · by_contra qv
    exact sq p a q v pa qv ep (goodC eu mu (sub _ _ xp yv))
      (goodC ep mp (sub _ _ xa yq)) (goodC eu mu (sub _ _ xa yv))

theorem rectangleReplacement (ok : Realizes E P Q D) (mon : Mon D) (sq : NoSquare E)
    (X : L → Prop) (Y : R → Prop) (sub : ∀ p q, X p → Y q → Q p q)
    (dirty : ∃ a b, X a ∧ Y b ∧ ¬E a b) :
    (∀ p q, X p → Y q → E p q → P p q) ∨
    ∃ p q, X p ∧ Y q ∧ E p q ∧ ¬P p q ∧
      ∀ u v, X u → Y v → E u v → ¬P u v → u=p ∧ v=q := by
  classical
  by_cases h : ∃ p q, X p ∧ Y q ∧ E p q ∧ ¬P p q
  · obtain ⟨p,q,xp,yq,ep,mp⟩ := h
    obtain ⟨a,b,xa,yb,bd⟩ := dirty
    exact Or.inr ⟨p,q,xp,yq,ep,mp,fun u v xu yv eu mu =>
      loneMissing E P Q D ok mon sq X Y sub xa yb bd xu yv eu mu xp yq ep mp⟩
  · left
    intro p q xp yq ep
    by_contra mp
    exact h ⟨p,q,xp,yq,ep,mp⟩
/-- Every shielded rectangle may keep its existing two suppliers or use two raw wires.
A fixed genuine edge fills terms that have no residual contribution. -/
theorem repairFamily {I : Type} (ok : Realizes E P Q D) (mon : Mon D) (sq : NoSquare E)
    (A : I → L → Prop) (B : I → R → Prop) (family : ∀ p q, Q p q ↔ ∃ i, A i p ∧ B i q)
    (nonempty : ∃ p q, E p q) :
    ∃ (A' : I → L → Prop) (B' : I → R → Prop),
      (∀ i, (A' i=A i ∧ B' i=B i) ∨ ∃ p q,A' i=single p ∧ B' i=single q) ∧
      (∀ p q, E p q ↔ P p q ∨ ∃ i, A' i p ∧ B' i q) := by
  classical
  obtain ⟨t,s,ets⟩ := nonempty
  have recipe (i : I) : ∃ (X : L → Prop) (Y : R → Prop),
      ((X=A i ∧ Y=B i) ∨ ∃ p q,X=single p ∧ Y=single q) ∧
      (∀ p q, X p → Y q → E p q) ∧
      (∀ p q, A i p → B i q → E p q → ¬P p q → X p ∧ Y q) := by
    by_cases dirty : ∃ p q, A i p ∧ B i q ∧ ¬E p q
    · have sub (p q) (ap : A i p) (bq : B i q) := (family p q).mpr ⟨i,ap,bq⟩
      rcases rectangleReplacement E P Q D ok mon sq (A i) (B i) sub dirty with none | one
      · refine ⟨single t,single s,Or.inr ⟨t,s,rfl,rfl⟩,?_,?_⟩
        · rintro p q (hp : p=t) (hq : q=s)
          subst p; subst q; exact ets
        · intro p q ap bq ep np
          exact False.elim (np (none p q ap bq ep))
      · obtain ⟨u,v,_,_,euv,_,only⟩ := one
        refine ⟨single u,single v,Or.inr ⟨u,v,rfl,rfl⟩,?_,?_⟩
        · rintro p q (hp : p=u) (hq : q=v)
          subst p; subst q; exact euv
        · exact only
    · refine ⟨A i,B i,Or.inl ⟨rfl,rfl⟩,?_,?_⟩
      · intro p q ap bq
        by_contra ep
        exact dirty ⟨p,q,ap,bq,ep⟩
      · intro p q ap bq _ _
        exact ⟨ap,bq⟩
  choose A' B' kind sound complete using recipe
  refine ⟨A',B',kind,?_⟩
  intro p q
  constructor
  · intro ep
    by_cases hp : P p q
    · exact Or.inl hp
    · have splits := ((deleteEither E P Q D ok mon p q).1.mp ep).resolve_left hp
      obtain ⟨i,ap,bq⟩ := (family p q).mp splits.1
      exact Or.inr ⟨i,complete i p q ap bq ep hp⟩
  · rintro (hp | ⟨i,ap,bq⟩)
    · exact pure E P Q D ok p q hp
    · exact sound i p q ap bq
end PEqualNP.Outside.L_meta_9753.GuardErase



namespace PEqualNP.Outside.L_meta_9753.PositiveProducts
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev T := Nat × Nat
def step (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def get (w : List Bool) (t : T) := w.getD t.1 false && w.getD t.2 false
def legal (g : Gate) := g.op ∈ ({GateOp.and,GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2
def good (n : Nat) (t : T) := t.1<n ∧ t.2<n
def andG (t : T) : Gate := ⟨.and,[t.1,t.2]⟩
def orG (a b : Nat) : Gate := ⟨.or,[a,b]⟩
def tailG (n acc : Nat) : List T → List Gate
  | [] => []
  | t::ts => andG t :: orG acc n :: tailG (n+2) (n+1) ts

theorem tailLength (n acc : Nat) (ts : List T) : (tailG n acc ts).length = 2*ts.length := by
  induction ts generalizing n acc with
  | nil => rfl
  | cons t ts ih => simp [tailG,ih] <;> omega

theorem tailLegal (n acc : Nat) (ts : List T) : ∀ g∈tailG n acc ts, legal g := by
  induction ts generalizing n acc with
  | nil => simp [tailG]
  | cons t ts ih =>
    intro g h
    simp only [tailG,List.mem_cons] at h
    rcases h with rfl | rfl | h
    · simp [legal,andG]
    · simp [legal,orG]
    · exact ih _ _ _ h

theorem getOld (w : List Bool) (x : Bool) {i : Nat} (lt : i<w.length) :
    (w++[x]).getD i false = w.getD i false := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_left lt]
theorem getNew (w : List Bool) (x : Bool) : (w++[x]).getD w.length false=x := by
  simp [List.getD_eq_getElem?_getD]

theorem evalTail (base w : List Bool) (n acc : Nat) (ts : List T)
    (len : w.length=n) (past : ∀ i, i<base.length → w.getD i false=base.getD i false)
    (le : base.length≤n) (ha : acc<n) (fits : ∀ t∈ts,good base.length t) :
    ((tailG n acc ts).foldl step w).getD
        (if ts.isEmpty then acc else n+2*ts.length-1) false =
      (w.getD acc false || ts.any (get base)) := by
  induction ts generalizing n acc w with
  | nil => simp [tailG]
  | cons t ts ih =>
    obtain ⟨la,lb⟩ := fits t (by simp)
    let u := get base t
    let z := w.getD acc false || u
    have s1 : step w (andG t) = w++[u] := by
      simp [step,andG,GateOp.eval,u,get]
      change (w.getD t.1 false && w.getD t.2 false) = (base.getD t.1 false && base.getD t.2 false)
      rw [past t.1 la,past t.2 lb]
    have s2 : step (w++[u]) (orG acc n) = (w++[u])++[z] := by
      have ga := getOld w u (i:=acc) (by omega)
      have gn : (w++[u]).getD n false=u := len ▸ getNew w u
      simp [step,orG,GateOp.eval,z]
      change ((w++[u]).getD acc false || (w++[u]).getD n false) = (w.getD acc false || u)
      rw [ga,gn]
    let ww := (w++[u])++[z]
    have wl : ww.length=n+2 := by simp [ww,len]
    have st : ∀ i, i<base.length → ww.getD i false=base.getD i false := by
      intro i lim
      change ((w++[u])++[z]).getD i false=_
      rw [getOld _ _ (by simp <;> omega),getOld _ _ (by omega),past i lim]
    have val : ww.getD (n+1) false=z := by
      have sz : (w++[u]).length=n+1 := by simp [len]
      exact sz ▸ getNew (w++[u]) z
    have ev := ih ww (n+2) (n+1) wl st (by omega) (by omega) (fun q h => fits q (by simp [h]))
    simp only [tailG,List.foldl_cons,s1,s2,List.isEmpty_cons,Bool.false_eq_true,if_false,List.length_cons,List.any_cons]
    have loc : (if ts.isEmpty then n+1 else n+2+2*ts.length-1) = n+2*(ts.length+1)-1 := by
      cases ts <;> simp <;> omega
    rw [loc,val] at ev
    simpa [ww,z,u,Bool.or_assoc] using ev

def compile {n : Nat} (B : Circuit) (t : T) (ts : List T) : Circuit :=
  let k := n+B.gates.length
  ⟨B.gates ++ [andG t] ++ tailG (k+1) k ts, if ts.isEmpty then k else k+1+2*ts.length-1⟩
theorem sizeCompile {n : Nat} (B : Circuit) (t : T) (ts : List T) :
    (compile (n:=n) B t ts).size = B.size+1+2*ts.length := by
  simp [compile,Circuit.size,tailLength] <;> omega
theorem monoCompile {n : Nat} (B : Circuit) (mb : Monotone2 B) (t : T) (ts : List T) :
    Monotone2 (compile (n:=n) B t ts) := by
  intro g hg
  simp only [compile,List.mem_append,List.mem_singleton] at hg
  rcases hg with (h|rfl)|h
  · exact mb g h
  · simp [andG]
  · exact tailLegal _ _ ts _ h
theorem bankLength (gs : List Gate) (w : List Bool) : (gs.foldl step w).length=w.length+gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons,ih]
    simp [step]
    omega

theorem evalCompile {n : Nat} (B : Circuit) (x : List Bool) (len : x.length=n)
    (t : T) (ts : List T) (fits : ∀ q∈ts, good (n+B.gates.length) q) :
    (compile (n:=n) B t ts).eval x =
      (get (B.wires x) t || ts.any (get (B.wires x))) := by
  let k := n+B.gates.length
  let base := B.gates.foldl step x
  let u := get base t
  have bl : base.length=k := by simp [base,k,bankLength,len]
  have first : step base (andG t)=base++[u] := by simp [step,andG,u,get,GateOp.eval]
  have past (i : Nat) (lt : i<base.length) := getOld base u lt
  have fit : ∀ q∈ts,good base.length q := by rw [bl]; exact fits
  have ev := evalTail base (base++[u]) (k+1) k ts (by simp [bl]) past (by omega) (by omega) fit
  have nv : (base++[u]).getD k false=u := bl ▸ getNew base u
  rw [nv] at ev
  change ((B.gates ++ [andG t] ++ tailG (k+1) k ts).foldl step x).getD
    (if ts.isEmpty then k else k+1+2*ts.length-1) false = (u || ts.any (get base))
  rw [List.foldl_append,List.foldl_append]
  change ((tailG (k+1) k ts).foldl step (step base (andG t))).getD _ false = _
  rw [first]
  exact ev
end PEqualNP.Outside.L_meta_9753.PositiveProducts

namespace PEqualNP.Outside.L_meta_9753.ShieldSplice
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open GuardErase PositiveProducts
variable {n : Nat} {L R I : Type}
variable (C : Circuit) (X : (Fin n → Bool) → L → Prop) (Y : (Fin n → Bool) → R → Prop)

def src (x : Fin n → Bool) (t : T) := get (C.wires (List.ofFn x)) t
def ProdPort (A : L → Prop) (B : R → Prop) :=
  ∃ t : T, good (n+C.gates.length) t ∧ ∀ x, src C x t=true ↔ Hit (fun p q => A p ∧ B q) (X x) (Y x)

theorem eliminate (mC : Monotone2 C) (E P Q : L → R → Prop)
    (D : (L → Prop) → (R → Prop) → Prop) (ok : Realizes E P Q D) (mon : Mon D)
    (sq : NoSquare E) (edge : ∃ p q,E p q)
    (A : I → L → Prop) (B : I → R → Prop) (items : List I) (allI : ∀ i,i∈items)
    (family : ∀ p q,Q p q ↔ ∃ i,A i p ∧ B i q)
    (prior : ∀ i,ProdPort C X Y (A i) (B i))
    (raw : ∀ p q,ProdPort C X Y (single p) (single q))
    (t : T) (ts : List T) (fits : ∀ u∈ts,good (n+C.gates.length) u)
    (permanent : ∀ x, Hit P (X x) (Y x) ↔ (t::ts).any (src C x)=true) :
    ∃ out : Circuit, Monotone2 out ∧ out.size=C.size+1+2*(ts.length+items.length) ∧
      ∀ x, out.eval (List.ofFn x)=true ↔ Hit E (X x) (Y x) := by
  classical
  obtain ⟨A',B',kind,exactCells⟩ := repairFamily E P Q D ok mon sq A B family edge
  have available (i : I) : ProdPort C X Y (A' i) (B' i) := by
    rcases kind i with ⟨ha,hb⟩ | ⟨p,q,ha,hb⟩
    · rw [ha,hb]; exact prior i
    · rw [ha,hb]; exact raw p q
  choose port valid spec using available
  let extra := items.map port
  have fit : ∀ u∈ts++extra,good (n+C.gates.length) u := by
    intro u h
    rcases List.mem_append.mp h with h | h
    · exact fits u h
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact valid i
  refine ⟨compile (n:=n) C t (ts++extra),monoCompile C mC t _,?_,?_⟩
  · rw [sizeCompile]
    simp [extra]
  · intro x
    rw [evalCompile C (List.ofFn x) (by simp) t (ts++extra) fit]
    change (src C x t || (ts++extra).any (src C x))=true ↔ _
    have matches : Hit E (X x) (Y x) ↔ Hit P (X x) (Y x) ∨ extra.any (src C x)=true := by
      constructor
      · rintro ⟨p,q,xp,yq,ep⟩
        rcases (exactCells p q).mp ep with hp | ⟨i,ap,bq⟩
        · exact Or.inl ⟨p,q,xp,yq,hp⟩
        · exact Or.inr (List.any_eq_true.mpr ⟨port i,List.mem_map.mpr ⟨i,allI i,rfl⟩,
            (spec i x).mpr ⟨p,q,xp,yq,ap,bq⟩⟩)
      · rintro (⟨p,q,xp,yq,hp⟩ | he)
        · exact ⟨p,q,xp,yq,(exactCells p q).mpr (Or.inl hp)⟩
        · obtain ⟨u,hu,okU⟩ := List.any_eq_true.mp he
          obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
          obtain ⟨p,q,xp,yq,ap,bq⟩ := (spec i x).mp okU
          exact ⟨p,q,xp,yq,(exactCells p q).mpr (Or.inr ⟨i,ap,bq⟩)⟩
    rw [matches,permanent x]
    simp [List.any_append,Bool.or_assoc]
end PEqualNP.Outside.L_meta_9753.ShieldSplice
