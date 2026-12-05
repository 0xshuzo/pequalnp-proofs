import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25471

private structure Node (V : Type) where
  D : V → V → Bool
  p : V → V

private def addEdge {V : Type} [DecidableEq V] (s : Node V) (a b : V) : Node V :=
  ⟨fun u v => if (u=a ∧ v=b) ∨ (u=b ∧ v=a) then true else s.D u v, s.p⟩

private def merge {V : Type} [DecidableEq V] (s : Node V) (a b : V) : Node V :=
  ⟨s.D,fun u => if s.p u = s.p b then s.p a else s.p u⟩

private def Link {V : Type} (s : Node V) (a b : V) :=
  ∃ u v, s.p u = s.p a ∧ s.p v = s.p b ∧ s.D u v = true

private def Base {V : Type} (s : Node V) :=
  ∃ f : Fin 4 → V, ∀ x y, x ≠ y → ∃ u v, s.p u = f x ∧ s.p v = f y ∧ s.D u v = true

private inductive Rule {V : Type} [DecidableEq V] (known : Node V → Prop) (s : Node V) : Prop
  | base : Base s → Rule known s
  | split (a b : V) : known (addEdge s a b) → known (merge s a b) → Rule known s
  | weak (r : Node V) : known r → (∃ q : V → V, s.p = fun u => q (r.p u)) →
      (∀ u v, r.D u v = true → s.D u v = true) → Rule known s

private structure History (V : Type) [DecidableEq V] where
  size : ℕ
  atN : ℕ → Node V
  valid : ∀ i, i<size → Rule (fun r => ∃ j < i, atN j=r) (atN i)

private def seen {V : Type} [DecidableEq V] (h : History V) (s : Node V) :=
  ∃ j < h.size, h.atN j=s

private def extendsH {V : Type} [DecidableEq V] (h h' : History V) :=
  ∀ s, seen h s → seen h' s

private def Makes {V : Type} [DecidableEq V] (h : History V) (k : ℕ) (P : History V → Prop) :=
  ∃ h', h'.size ≤ h.size+k ∧ extendsH h h' ∧ P h'

private theorem stay {V : Type} [DecidableEq V] (h : History V) {P : History V → Prop} (hp : P h) :
    Makes h 0 P := ⟨h,by omega, fun _ e => e,hp⟩

private theorem bind {V : Type} [DecidableEq V] {h : History V} {k l : ℕ} {P Q : History V → Prop}
    (p : Makes h k P) (q : ∀ h', extendsH h h' → P h' → Makes h' l Q) : Makes h (k+l) Q := by
  obtain ⟨g,hg,extg,pg⟩ := p
  obtain ⟨z,hz,extz,qz⟩ := q g extg pg
  exact ⟨z,by omega,fun s hs => extz s (extg s hs),qz⟩

private theorem relax {V : Type} [DecidableEq V] {h : History V} {k l : ℕ} {P Q : History V → Prop}
    (p : Makes h k P) (hl : k≤l) (pq : ∀ g, P g → Q g) : Makes h l Q := by
  obtain ⟨g,hg,eg,pg⟩ := p
  exact ⟨g,by omega,eg,pq g pg⟩

private theorem ruleMono {V : Type} [DecidableEq V] {s : Node V} {P Q : Node V → Prop}
    (pq : ∀ z, P z → Q z) (r : Rule P s) : Rule Q s := by
  cases r with
  | base e => exact .base e
  | split a b x y => exact .split a b (pq _ x) (pq _ y)
  | weak r x f d => exact .weak r (pq _ x) f d

private theorem emit {V : Type} [DecidableEq V] (h : History V) (s : Node V) (r : Rule (seen h) s) :
    Makes h 1 (fun g => seen g s) := by
  let get := fun i => if i=h.size then s else h.atN i
  have old (i) (hi : i<h.size) : get i = h.atN i := if_neg (by omega)
  have new : get h.size=s := by simp [get]
  let g : History V := ⟨h.size+1,get,by
    intro i hi
    by_cases eq : i=h.size
    · subst i; rw [new]
      apply ruleMono _ r
      rintro z ⟨j,hj,ej⟩
      exact ⟨j,hj,(old j hj).trans ej⟩
    · have lt : i<h.size := by omega
      rw [old _ lt]
      apply ruleMono _ (h.valid i lt)
      rintro z ⟨j,hj,ej⟩
      exact ⟨j,hj,(old j (by omega)).trans ej⟩⟩
  refine ⟨g,le_rfl,?_,h.size,by dsimp [g]; omega,new⟩
  rintro z ⟨j,hj,ej⟩
  exact ⟨j,by dsimp [g]; omega,(old j hj).trans ej⟩

private theorem loopBase {V : Type} (s : Node V) (u v : V) (uv : s.p u=s.p v) (d : s.D u v=true) :
    Base s := ⟨fun _ => s.p v,fun _ _ _ => ⟨u,v,uv,rfl,d⟩⟩

private theorem mergeBase {V : Type} [DecidableEq V] (s : Node V) (a b : V) (e : Link s a b) :
    Base (merge s a b) := by
  obtain ⟨u,v,eu,ev,d⟩ := e
  apply loopBase (merge s a b) u v _ d
  simp [merge,eu,ev]

private theorem linkRaw {V : Type} (s : Node V) {a b : V} (d : s.D a b=true) : Link s a b :=
  ⟨a,b,rfl,rfl,d⟩

private theorem addKeep {V : Type} [DecidableEq V] (s : Node V) (a b u v : V) (e : s.D u v=true) :
    (addEdge s a b).D u v=true := by simp [addEdge,e]

private theorem addLink {V : Type} [DecidableEq V] (s : Node V) (a b : V) :
    Link (addEdge s a b) a b ∧ Link (addEdge s a b) b a :=
  ⟨linkRaw _ (by simp [addEdge]),linkRaw _ (by simp [addEdge])⟩

private theorem linkKeep {V : Type} [DecidableEq V] (s : Node V) (a b : V) {u v : V} (e : Link s u v) :
    Link (addEdge s a b) u v := by
  obtain ⟨w,z,ew,ez,d⟩ := e
  exact ⟨w,z,ew,ez,addKeep _ _ _ _ _ d⟩

private def extra {V : Type} [DecidableEq V] (s : Node V) : List (V × V) → Node V
  | [] => s
  | (a,b)::es => extra (addEdge s a b) es

private theorem extraP {V : Type} [DecidableEq V] (s : Node V) (es : List (V × V)) :
    (extra s es).p=s.p := by induction es generalizing s with
  | nil => rfl
  | cons e es ih => exact ih _

private theorem extraD {V : Type} [DecidableEq V] (s : Node V) (es : List (V × V)) (u v : V) :
    (extra s es).D u v=true ↔ s.D u v=true ∨ (u,v)∈es ∨ (v,u)∈es := by
  induction es generalizing s with
  | nil => simp [extra]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    rw [extra, ih]
    simp [addEdge, Prod.ext_iff]
    tauto

private theorem transport {V : Type} [DecidableEq V] (h : History V) (s : Node V) (es : List (V × V))
    (support : ∀ a b, (a,b)∈es → Link s a b)
    (finish : ∀ g, extendsH h g → Makes g 1 (fun z => seen z (extra s es))) :
    Makes h (2*es.length+1) (fun z => seen z s) := by
  induction es generalizing h s with
  | nil => exact finish h (fun _ e => e)
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    have h1 := ih h (addEdge s a b) (fun u v e => linkKeep s a b (support u v (by simp [e])))
      finish
    have more := bind h1 (l := 2) (fun g _ ge => by
      have mb := emit g (merge s a b) (.base (mergeBase s a b (support a b (by simp))))
      exact bind mb (fun z ez mz => emit z s (.split a b (ez _ ge) mz)))
    exact relax more (by simp; omega) (fun _ e => e)

private structure Carry {V : Type} (d : V → V → Bool) (A : Finset V) (C : V → Fin 3) (s : Node V) : Prop where
  raw : ∀ u v, d u v=true → s.D u v=true
  same : ∀ u ∈ A, ∀ v ∈ A, C u=C v → s.p u=s.p v
  diff : ∀ u ∈ A, ∀ v ∈ A, C u≠C v → Link s u v

private def occurs {V : Type} (A : Finset V) (C : V → Fin 3) (j : Fin 3) :=
  ∃ u ∈ A, C u=j

private noncomputable def reprC {V : Type} [Nonempty V] (A : Finset V) (C : V → Fin 3) (j : Fin 3) : V := by
  classical
  exact if h : occurs A C j then Classical.choose h else Classical.arbitrary V

private theorem reprSpec {V : Type} [Nonempty V] {A : Finset V} {C : V → Fin 3} {j : Fin 3} (e : occurs A C j) :
    reprC A C j ∈ A ∧ C (reprC A C j)=j := by
  simp only [reprC,dif_pos e]
  exact Classical.choose_spec e

private noncomputable def pairs {V : Type} [Nonempty V] (A : Finset V) (C : V → Fin 3) : List (V × V) := by
  classical
  let L : List (Fin 3 × Fin 3) := [(0,1),(0,2),(1,2)]
  exact (L.filter (fun e => decide (occurs A C e.1 ∧ occurs A C e.2))).map
    (fun e => (reprC A C e.1,reprC A C e.2))

private theorem pairsLen {V : Type} [Nonempty V] (A : Finset V) (C : V → Fin 3) : (pairs A C).length ≤ 3 := by
  unfold pairs
  rw [List.length_map]
  exact List.length_filter_le ..

private theorem pairsMem {V : Type} [Nonempty V] (A : Finset V) (C : V → Fin 3) (u v : V) :
    (u,v) ∈ pairs A C ↔ ∃ i j : Fin 3, i<j ∧ occurs A C i ∧ occurs A C j ∧ u=reprC A C i ∧ v=reprC A C j := by
  have tri : ∀ i j : Fin 3, (i,j)∈([(0,1),(0,2),(1,2)] : List (Fin 3 × Fin 3)) ↔ i<j := by decide
  simp only [pairs,List.mem_map,List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i,j⟩,⟨inL,hi,hj⟩,eq⟩
    exact ⟨i,j,(tri i j).1 inL,hi,hj,(congrArg Prod.fst eq).symm,(congrArg Prod.snd eq).symm⟩
  · rintro ⟨i,j,lt,hi,hj,rfl,rfl⟩
    exact ⟨(i,j),⟨(tri i j).2 lt,hi,hj⟩,rfl⟩

private noncomputable def part {V : Type} [Nonempty V] [DecidableEq V] (A : Finset V) (C : V → Fin 3) (u : V) :=
  if u∈A then reprC A C (C u) else u

private noncomputable def canon {V : Type} [Nonempty V] [DecidableEq V]
    (d : V → V → Bool) (A : Finset V) (C : V → Fin 3) : Node V :=
  extra ⟨d, part A C⟩ (pairs A C)

private theorem canonicalCarry {V : Type} [Nonempty V] [DecidableEq V]
    (d : V → V → Bool) (A : Finset V) (C : V → Fin 3) : Carry d A C (canon d A C) := by
  have P : (canon d A C).p = part A C := extraP .. 
  constructor
  · intro u v e
    exact (extraD ..).2 (Or.inl e)
  · intro u hu v hv eq
    simp [P,part,hu,hv,eq]
  · intro u hu v hv ne
    have ou : occurs A C (C u) := ⟨u,hu,rfl⟩
    have ov : occurs A C (C v) := ⟨v,hv,rfl⟩
    obtain ⟨mu,cu⟩ := reprSpec ou
    obtain ⟨mv,cv⟩ := reprSpec ov
    refine ⟨reprC A C (C u),reprC A C (C v),by simp [P,part,hu,mu,cu],by simp [P,part,hv,mv,cv],?_⟩
    apply (extraD ..).2
    rcases lt_or_gt_of_ne ne with lt | lt
    · exact Or.inr (Or.inl ((pairsMem ..).2 ⟨_,_,lt,ou,ov,rfl,rfl⟩))
    · exact Or.inr (Or.inr ((pairsMem ..).2 ⟨_,_,lt,ov,ou,rfl,rfl⟩))

private theorem fromCanon {V : Type} [Nonempty V] [DecidableEq V] {d : V → V → Bool} {A : Finset V}
    {C : V → Fin 3} {h : History V} {s : Node V} (known : seen h (canon d A C)) (m : Carry d A C s) :
    Makes h 7 (fun g => seen g s) := by
  have support (u v : V) (he : (u,v)∈pairs A C) : Link s u v := by
    obtain ⟨i,j,hij,oi,oj,rfl,rfl⟩ := (pairsMem ..).1 he
    have hi := reprSpec oi
    have hj := reprSpec oj
    exact m.diff _ hi.1 _ hj.1 (by rw [hi.2,hj.2]; exact hij.ne)
  apply relax (transport h s (pairs A C) support ?_) (by have := pairsLen A C; omega) (fun _ e => e)
  intro g ext
  apply emit
  apply Rule.weak (canon d A C) (ext _ known)
  · refine ⟨s.p,?_⟩
    funext u
    simp only [canon, extraP, part]
    by_cases hu : u∈A
    · rw [if_pos hu]
      have e := reprSpec (show occurs A C (C u) from ⟨u,hu,rfl⟩)
      exact m.same u hu _ e.1 e.2.symm
    · rw [if_neg hu]
  · intro u v he
    rcases (extraD ..).1 he with e | e | e
    · exact (extraD ..).2 (Or.inl (m.raw _ _ e))
    · exact (extraD ..).2 (Or.inr (Or.inl e))
    · exact (extraD ..).2 (Or.inr (Or.inr e))

private theorem samePattern {V : Type} {d : V → V → Bool} {A : Finset V} {C C' : V → Fin 3} {s : Node V}
    (m : Carry d A C s) (pat : ∀ u ∈ A, ∀ v ∈ A, C' u=C' v ↔ C u=C v) : Carry d A C' s :=
  ⟨m.raw,fun u hu v hv e => m.same u hu v hv ((pat u hu v hv).1 e),
    fun u hu v hv e => m.diff u hu v hv (fun h => e ((pat u hu v hv).2 h))⟩

private theorem linkMove {V : Type} {s : Node V} {u v a b : V} (e : Link s a b)
    (eu : s.p u=s.p a) (ev : s.p v=s.p b) : Link s u v := by
  obtain ⟨w,z,hw,hz,d⟩ := e
  exact ⟨w,z,hw.trans eu.symm,hz.trans ev.symm,d⟩

private theorem carryMap {V : Type} {d : V → V → Bool} {A : Finset V} {C : V → Fin 3} {s r : Node V}
    (e : Carry d A C s) (q : V → V) (pq : ∀ u, r.p u=q (s.p u))
    (rd : ∀ u v, s.D u v=true → r.D u v=true) : Carry d A C r := by
  refine ⟨fun u v h => rd u v (e.raw u v h),?_,?_⟩
  · intro u hu v hv eq
    rw [pq,pq,e.same u hu v hv eq]
  · intro u hu v hv ne
    obtain ⟨w,z,ew,ez,hd⟩ := e.diff _ hu _ hv ne
    exact ⟨w,z,by rw [pq,pq,ew],by rw [pq,pq,ez],rd _ _ hd⟩

private theorem carryAdd {V : Type} [DecidableEq V] {d : V → V → Bool} {A : Finset V} {C : V → Fin 3}
    {s : Node V} (e : Carry d A C s) (a b : V) : Carry d A C (addEdge s a b) :=
  carryMap e id (fun _ => rfl) (addKeep s a b)

private theorem carryMerge {V : Type} [DecidableEq V] {d : V → V → Bool} {A : Finset V} {C : V → Fin 3}
    {s : Node V} (e : Carry d A C s) (a b : V) : Carry d A C (merge s a b) :=
  carryMap e (fun u => if u=s.p b then s.p a else u) (fun _ => rfl) (fun _ _ h => h)

private theorem carrySub {V : Type} {d : V → V → Bool} {A B : Finset V} {C : V → Fin 3} {s : Node V}
    (e : Carry d A C s) (sub : B ⊆ A) : Carry d B C s :=
  ⟨e.raw,fun u hu v hv => e.same u (sub hu) v (sub hv),fun u hu v hv => e.diff u (sub hu) v (sub hv)⟩

private theorem carryInsert {V : Type} [DecidableEq V] {d : V → V → Bool} {A : Finset V} {C : V → Fin 3}
    {s : Node V} (e : Carry d A C s) (v : V) (j : Fin 3) (fresh : v∉A)
    (eq : ∀ u ∈ A, C u=j → s.p v=s.p u)
    (ne : ∀ u ∈ A, C u≠j → Link s v u ∧ Link s u v) :
    Carry d (insert v A) (Function.update C v j) s := by
  have upd (u) (hu : u∈A) : Function.update C v j u = C u :=
    Function.update_of_ne (show u≠v by rintro rfl; exact fresh hu) ..
  refine ⟨e.raw,?_,?_⟩
  · intro x hx y hy h
    rcases Finset.mem_insert.mp hx with rfl | hxa <;> rcases Finset.mem_insert.mp hy with rfl | hya
    · rfl
    · rw [Function.update_self,upd _ hya] at h; exact eq y hya h.symm
    · rw [Function.update_self,upd _ hxa] at h; exact (eq x hxa h).symm
    · rw [upd _ hxa,upd _ hya] at h; exact e.same _ hxa _ hya h
  · intro x hx y hy h
    rcases Finset.mem_insert.mp hx with rfl | hxa <;> rcases Finset.mem_insert.mp hy with rfl | hya
    · exact (h rfl).elim
    · rw [Function.update_self,upd _ hya] at h; exact (ne y hya (Ne.symm h)).1
    · rw [Function.update_self,upd _ hxa] at h; exact (ne x hxa h).2
    · rw [upd _ hxa,upd _ hya] at h; exact e.diff _ hxa _ hya h

private theorem cliqueBase {V : Type} (s : Node V) (f : Fin 4 → V)
    (cl : ∀ i j, i≠j → Link s (f i) (f j)) : Base s := ⟨fun i => s.p (f i), cl⟩

private theorem splitScan {V : Type} [Nonempty V] [DecidableEq V] {d : V → V → Bool}
    {A : Finset V} {C : V → Fin 3} (v : V) (fresh : v∉A) (h : History V)
    (solve : ∀ g, extendsH h g → ∀ j s, Carry d (insert v A) (Function.update C v j) s →
      Makes g 7 (fun z => seen z s))
    (s : Node V) (m : Carry d A C s) : Makes h 31 (fun z => seen z s) := by
  classical
  have scan (L : List (Fin 3)) (s : Node V) (g : History V) (ext : extendsH h g) (m : Carry d A C s)
      (tested : ∀ u ∈ A, C u ∉ L → Link s v u ∧ Link s u v) :
      Makes g (8*L.length+7) (fun z => seen z s) := by
    induction L generalizing s g with
    | nil =>
      by_cases full : ∀ j, occurs A C j
      · let f : Fin 4 → V := Fin.cases v (reprC A C)
        have cl : Base s := by
          apply cliqueBase s f
          intro i k
          refine Fin.cases ?_ (fun i => ?_) i
          · refine Fin.cases ?_ (fun k => ?_) k
            · simp
            · intro _
              exact (tested _ (reprSpec (full k)).1 (by simp)).1
          · refine Fin.cases ?_ (fun k => ?_) k
            · intro _
              exact (tested _ (reprSpec (full i)).1 (by simp)).2
            · intro ne
              exact m.diff (reprC A C i) (reprSpec (full i)).1 (reprC A C k) (reprSpec (full k)).1 (by
                rw [(reprSpec (full i)).2,(reprSpec (full k)).2]
                exact fun eq => ne (congrArg Fin.succ eq))
        exact relax (emit g s (.base cl)) (by decide) (fun _ e => e)
      · obtain ⟨j,hj⟩ := not_forall.mp full
        apply solve g ext j s
        exact carryInsert m v j fresh (fun u hu eq => (hj ⟨u,hu,eq⟩).elim)
          (fun u hu _ => tested u hu (by simp))
    | cons j L ih =>
      by_cases occ : occurs A C j
      · let r := reprC A C j
        have hr : r∈A ∧ C r=j := reprSpec occ
        have cm := carryMerge m r v
        have same : (merge s r v).p v=(merge s r v).p r := by simp [merge]
        have one := solve g ext j (merge s r v) (carryInsert cm v j fresh
          (fun u hu eq => same.trans (cm.same _ hr.1 _ hu (hr.2.trans eq.symm)))
          (fun u hu ne => ⟨linkMove (cm.diff _ hr.1 _ hu (by rwa [hr.2,ne_comm])) same rfl,
            linkMove (cm.diff _ hu _ hr.1 (by rwa [hr.2])) rfl same⟩))
        have two := bind one (l := 8*L.length+8) (fun g' ext' doneV => by
          let s' := addEdge s r v
          have cm' : Carry d A C s' := carryAdd m r v
          have test' (u) (hu : u∈A) (hn : C u∉L) : Link s' v u ∧ Link s' u v := by
            by_cases eq : C u=j
            · have pr := cm'.same u hu r hr.1 (eq.trans hr.2.symm)
              exact ⟨linkMove (addLink s r v).2 rfl pr,linkMove (addLink s r v).1 pr rfl⟩
            · obtain ⟨l1,l2⟩ := tested u hu (by simp [eq,hn])
              exact ⟨linkKeep s r v l1,linkKeep s r v l2⟩
          have cont := ih s' g' (fun z hz => ext' z (ext z hz)) cm' test'
          have doneAll := bind cont (l := 1) (fun z ez doneD => emit z s (.split r v doneD (ez _ doneV)))
          exact relax doneAll (by omega) (fun _ e => e))
        exact relax two (by simp; omega) (fun _ e => e)
      · have rest := ih s g ext m (fun u hu hn => tested u hu (by
          have ne : C u≠j := fun eq => occ ⟨u,hu,eq⟩
          simp [ne,hn]))
        exact relax rest (by simp) (fun _ e => e)
  let colors : List (Fin 3) := [0,1,2]
  have allc : ∀ j, j∈colors := by decide
  exact scan colors s h (fun _ e => e) m (fun u _ no => (no (allc (C u))).elim)

private def front {n : ℕ} (d : Fin n → Fin n → Bool) (i : ℕ) :=
  Finset.univ.filter (fun u : Fin n => u.val < i ∧ ∃ v : Fin n, i≤v.val ∧ d u v=true)

private def legal {n : ℕ} (d : Fin n → Fin n → Bool) (i : ℕ) (C : Fin n → Fin 3) :=
  ∀ u v : Fin n, u.val < i → v.val < i → d u v=true → C u≠C v

private def Ready {n : ℕ} (d : Fin n → Fin n → Bool) (i : ℕ) (h : History (Fin n)) :=
  ∀ g, extendsH h g → ∀ C, legal d i C → ∀ s, Carry d (front d i) C s → Makes g 7 (fun z => seen z s)

private theorem localStep {n i : ℕ} [Nonempty (Fin n)] (d : Fin n → Fin n → Bool)
    (sym : ∀ u v, d u v=d v u) (diag : ∀ u, d u u=false) (hi : i<n)
    (h : History (Fin n)) (next : Ready d (i+1) h) (C : Fin n → Fin 3) (ok : legal d i C) :
    Makes h 31 (fun g => seen g (canon d (front d i) C)) := by
  classical
  let v : Fin n := ⟨i,hi⟩
  have vi : v.val=i := rfl
  have fresh : v ∉ front d i := by simp [front,vi]
  apply splitScan v fresh h _ _ (canonicalCarry d _ C)
  intro g ext j s carry
  let C' := Function.update C v j
  by_cases suc : legal d (i+1) C'
  · apply next g ext C' suc s (carrySub carry ?_)
    intro z hz
    obtain ⟨lz,w,hw,dw⟩ := (Finset.mem_filter.1 hz).2
    apply Finset.mem_insert.mpr
    by_cases zv : z=v
    · exact Or.inl zv
    · exact Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _,by
        have zz : z.val ≠ i := fun e => zv (Fin.ext (e.trans vi.symm))
        exact ⟨by omega,w,by omega,dw⟩⟩)
  · have bad : ∃ u w : Fin n, u.val < i+1 ∧ w.val < i+1 ∧ d u w=true ∧ C' u=C' w := by
      simpa [legal,not_imp,not_forall] using suc
    obtain ⟨u,w,hu,hw,edge,eq⟩ := bad
    have hits : u=v ∨ w=v := by
      by_contra! no
      have nu : u.val ≠ i := fun e => no.1 (Fin.ext (e.trans vi.symm))
      have nw : w.val ≠ i := fun e => no.2 (Fin.ext (e.trans vi.symm))
      exact ok u w (by omega) (by omega) edge (by simpa [C',Function.update_of_ne no.1,Function.update_of_ne no.2] using eq)
    have back {z : Fin n} (hz : z.val < i+1) (ed : d z v=true) : z∈insert v (front d i) := by
      by_cases zv : z=v
      · simp [zv]
      · apply Finset.mem_insert_of_mem
        have zz : z.val ≠ i := fun e => zv (Fin.ext (e.trans vi.symm))
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _,by exact ⟨by omega,v,by omega,ed⟩⟩
    have both : u∈insert v (front d i) ∧ w∈insert v (front d i) := by
      rcases hits with rfl | rfl
      · exact ⟨Finset.mem_insert_self ..,back hw ((sym ..) ▸ edge)⟩
      · exact ⟨back hu edge,Finset.mem_insert_self ..⟩
    have leaf := loopBase s u w (carry.same _ both.1 _ both.2 eq) (carry.raw u w edge)
    exact relax (emit g s (.base leaf)) (by decide) (fun _ e => e)

private theorem batch {V T : Type} [DecidableEq V] [DecidableEq T] (h : History V) (L : Finset T)
    (k : ℕ) (P : T → History V → Prop)
    (mono : ∀ x g z, extendsH g z → P x g → P x z)
    (one : ∀ g, extendsH h g → ∀ x, Makes g k (P x)) :
    Makes h (L.card*k) (fun g => ∀ x ∈ L, P x g) := by
  classical
  induction L using Finset.induction_on with
  | empty => exact ⟨h,by simp,fun _ e => e,by simp⟩
  | @insert x L hx ih =>
    have result := bind ih (l := k) (Q := fun z => ∀ y ∈ insert x L, P y z) (fun g hg prior => by
      obtain ⟨z,hz,hgz,px⟩ := one g hg x
      refine ⟨z,hz,hgz,?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | mem
      · exact px
      · exact mono y g z hgz (prior y mem))
    exact relax result (by rw [Finset.card_insert_of_notMem hx,Nat.add_one_mul]) (fun _ e => e)

private noncomputable def anchor {V : Type} [Nonempty V] (A : Finset V) : V := by
  classical
  exact if h : A.Nonempty then h.choose else Classical.arbitrary V

private theorem anchorMem {V : Type} [Nonempty V] (A : Finset V) (h : A.Nonempty) : anchor A∈A := by
  simp only [anchor,dif_pos h]
  exact h.choose_spec

private noncomputable def signature {V : Type} [Nonempty V] [DecidableEq V] (A : Finset V) (C : V → Fin 3) :
    (A.erase (anchor A)) → Fin 3 := fun u => C u.val - C (anchor A)

private theorem sigPattern {V : Type} [Nonempty V] [DecidableEq V] {A : Finset V} {C F : V → Fin 3}
    (key : signature A C=signature A F) (u) (hu : u∈A) (v) (hv : v∈A) :
    C u=C v ↔ F u=F v := by
  have eq (w) (hw : w∈A) : C w - C (anchor A) = F w - F (anchor A) := by
    by_cases wa : w=anchor A
    · simp [wa]
    · exact congrFun key ⟨w,Finset.mem_erase.mpr ⟨wa,hw⟩⟩
  have eu := eq u hu
  have ev := eq v hv
  constructor
  · intro same
    exact sub_left_inj.mp (eu.symm.trans ((congrArg (fun z => z-C (anchor A)) same).trans ev))
  · intro same
    exact sub_left_inj.mp (eu.trans ((congrArg (fun z => z-F (anchor A)) same).trans ev.symm))

private theorem layer {n t i : ℕ} [Nonempty (Fin n)] (d : Fin n → Fin n → Bool)
    (sym : ∀ u v, d u v=d v u) (diag : ∀ u, d u u=false) (hi : i<n)
    (width : (front d i).card≤t) (tp : 1≤t)
    (h : History (Fin n)) (next : Ready d (i+1) h) :
    Makes h (8*3^(t+1)) (Ready d i) := by
  classical
  let A := front d i
  let K := (A.erase (anchor A)) → Fin 3
  let P := fun (k : K) (g : History (Fin n)) => ∀ C, legal d i C → signature A C=k →
      ∃ F, signature A F=k ∧ seen g (canon d A F)
  have mono (k) (g z : History (Fin n)) (e : extendsH g z) (p : P k g) : P k z := by
    intro C hc key
    obtain ⟨F,hF,w⟩ := p C hc key
    exact ⟨F,hF,e _ w⟩
  have one (g : History (Fin n)) (ext : extendsH h g) (k : K) : Makes g 31 (P k) := by
    by_cases ex : ∃ F, legal d i F ∧ signature A F=k
    · obtain ⟨F,ok,key⟩ := ex
      have ng : Ready d (i+1) g := fun z ez => next z (fun s hs => ez s (ext s hs))
      exact relax (localStep d sym diag hi g ng F ok) le_rfl (fun z seenF _ _ _ => ⟨F,key,seenF⟩)
    · exact relax (stay g (P := P k) (fun C hc key => (ex ⟨C,hc,key⟩).elim)) (by decide) (fun _ p => p)
  have b := batch h (Finset.univ : Finset K) 31 P mono one
  apply relax b
  · have size : (A.erase (anchor A)).card≤t-1 := by
      by_cases ne : A.Nonempty
      · rw [Finset.card_erase_of_mem (anchorMem A ne)]; dsimp [A]; omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp ne]; simp
    have num : Fintype.card K=3^(A.erase (anchor A)).card := by simp only [K,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    rw [Finset.card_univ,num]
    have ht : t+1=(t-1)+2 := by omega
    rw [ht,pow_add]
    have le := Nat.pow_le_pow_right (by decide : 0<3) size
    omega
  · intro g allK z ext C ok s m
    obtain ⟨F,key,w⟩ := allK (signature A C) (Finset.mem_univ _) C ok rfl
    exact fromCanon (ext _ w) (samePattern m (sigPattern key))

private theorem runDP {n t : ℕ} [Nonempty (Fin n)] (d : Fin n → Fin n → Bool) (sym : ∀ u v, d u v=d v u)
    (diag : ∀ u, d u u=false) (width : ∀ i, (front d i).card≤t) (tp : 1≤t)
    (no : ¬∃ C : Fin n → Fin 3, ∀ u v, d u v=true → C u≠C v) :
    ∃ g : History (Fin n), g.size≤8*n*3^(t+1)+8 ∧ seen g ⟨d,id⟩ := by
  let root : Node (Fin n) := ⟨d,id⟩
  let empty : History (Fin n) := ⟨0,fun _ => root,by simp⟩
  let k := 8*3^(t+1)
  have levels (j i : ℕ) (eq : i+j=n) : ∃ h : History (Fin n), h.size ≤ j*k ∧ Ready d i h := by
    induction j generalizing i with
    | zero =>
      refine ⟨empty,by simp [empty],?_⟩
      intro g ext C ok
      exact (no ⟨C,fun u v e => ok u v (by have := u.isLt; omega) (by have := v.isLt; omega) e⟩).elim
    | succ j ih =>
      obtain ⟨h,size,r⟩ := ih (i+1) (by omega)
      obtain ⟨g,gs,_,rg⟩ := layer d sym diag (by omega : i<n) (width i) tp h r
      refine ⟨g,?_,rg⟩
      rw [Nat.succ_mul]
      change g.size≤h.size+k at gs
      omega
  obtain ⟨h,sz,ready⟩ := levels n 0 (by omega)
  let C : Fin n → Fin 3 := fun _ => 0
  have ok : legal d 0 C := by intro u v hu; omega
  have nil : front d 0 = ∅ := by simp [front]
  have m : Carry d (front d 0) C root := by
    rw [nil]
    exact ⟨fun _ _ e => e,by simp,by simp⟩
  obtain ⟨g,gs,_,w⟩ := ready h (fun _ e => e) C ok root m
  refine ⟨g,?_,w⟩
  have le := (Nat.add_le_add_right sz 7).trans' gs
  dsimp [k] at le
  nlinarith

private theorem main : ∀ (n t : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  (∀ i : ℕ, ((Finset.univ : Finset (Fin n)).filter (fun u => u.val < i ∧ ∃ v : Fin n, i ≤ v.val ∧ adj u v = true)).card ≤ t) →
  (¬ ∃ col : Fin n → Fin 3, ∀ u v, adj u v = true → col u ≠ col v) →
  ∃ (len : ℕ) (D : ℕ → Fin n → Fin n → Bool) (p : ℕ → Fin n → Fin n),
    0 < len ∧ len ≤ 8 * n * 3 ^ (t + 1) + 8 ∧
    D (len - 1) = adj ∧ p (len - 1) = (fun u => u) ∧
    (∀ i, i < len →
      ((∃ f : Fin 4 → Fin n, ∀ x y, x ≠ y → ∃ u v : Fin n, p i u = f x ∧ p i v = f y ∧ D i u v = true) ∨
        (∃ i1 i2 : ℕ, i1 < i ∧ i2 < i ∧ ∃ a b : Fin n,
          p i1 = p i ∧
          D i1 = (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else D i u v) ∧
          D i2 = D i ∧
          p i2 = (fun u => if p i u = p i b then p i a else p i u)) ∨
        (∃ i1 : ℕ, i1 < i ∧ ∃ q : Fin n → Fin n,
          p i = (fun u => q (p i1 u)) ∧ ∀ u v, D i1 u v = true → D i u v = true))) := by
  intro n t d sym diag width no
  have has : ∃ u v : Fin n, d u v=true := by
    by_contra! never
    apply no
    exact ⟨fun _ => 0,fun u v e => by simp_all⟩
  obtain ⟨a,b,ab⟩ := has
  letI : Nonempty (Fin n) := ⟨a⟩
  have ne : a≠b := by rintro rfl; rw [diag] at ab; contradiction
  have tp : 1≤t := by
    have f (u v : Fin n) (lt : u<v) (dedge : d u v=true) : 1≤t := by
      have mem : u ∈ front d v.val := Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt,v,le_rfl,dedge⟩
      exact (Finset.card_pos.mpr ⟨_,mem⟩).trans_le (width v.val)
    rcases lt_or_gt_of_ne ne with lt | lt
    · exact f a b lt ab
    · exact f b a lt ((sym a b) ▸ ab)
  obtain ⟨g,gs,j,hj,er⟩ := runDP d sym diag width tp no
  refine ⟨j+1,fun i => (g.atN i).D,fun i => (g.atN i).p,by omega,by omega,?_,?_,?_⟩
  · simpa only [Nat.add_sub_cancel] using congrArg Node.D er
  · funext u; simp [er]
  · intro i hi
    cases g.valid i (by omega) with
    | base e => exact Or.inl e
    | split a b e1 e2 =>
      obtain ⟨i1,lt1,eq1⟩ := e1
      obtain ⟨i2,lt2,eq2⟩ := e2
      exact Or.inr (Or.inl ⟨i1,i2,lt1,lt2,a,b,by simp only [eq1,addEdge],by simp only [eq1,addEdge],
        by simp only [eq2,merge],by simp only [eq2,merge]⟩)
    | weak r prev eq edges =>
      obtain ⟨i1,lt1,rfl⟩ := prev
      obtain ⟨q,hq⟩ := eq
      exact Or.inr (Or.inr ⟨i1,lt1,q,hq,edges⟩)

end PEqualNP.Outside.L_lib_25471

theorem PEqualNP.Outside.L_lib_25471 : ∀ (n t : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  (∀ i : ℕ, ((Finset.univ : Finset (Fin n)).filter (fun u => u.val < i ∧ ∃ v : Fin n, i ≤ v.val ∧ adj u v = true)).card ≤ t) →
  (¬ ∃ col : Fin n → Fin 3, ∀ u v, adj u v = true → col u ≠ col v) →
  ∃ (len : ℕ) (D : ℕ → Fin n → Fin n → Bool) (p : ℕ → Fin n → Fin n),
    0 < len ∧ len ≤ 8 * n * 3 ^ (t + 1) + 8 ∧
    D (len - 1) = adj ∧ p (len - 1) = (fun u => u) ∧
    (∀ i, i < len →
      ((∃ f : Fin 4 → Fin n, ∀ x y, x ≠ y → ∃ u v : Fin n, p i u = f x ∧ p i v = f y ∧ D i u v = true) ∨
        (∃ i1 i2 : ℕ, i1 < i ∧ i2 < i ∧ ∃ a b : Fin n,
          p i1 = p i ∧
          D i1 = (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else D i u v) ∧
          D i2 = D i ∧
          p i2 = (fun u => if p i u = p i b then p i a else p i u)) ∨
        (∃ i1 : ℕ, i1 < i ∧ ∃ q : Fin n → Fin n,
          p i = (fun u => q (p i1 u)) ∧ ∀ u v, D i1 u v = true → D i u v = true))) := PEqualNP.Outside.L_lib_25471.main
