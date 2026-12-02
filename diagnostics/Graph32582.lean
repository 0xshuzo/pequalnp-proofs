import PEqualNP.Defs
namespace PEqualNP.Outside.Sweep32577
open Finset
variable {E : Type*} [DecidableEq E]

def frontier (N : E → Finset E) (U T : Finset E) : Finset E :=
  (U \ T) ∩ T.biUnion N

theorem mem_front {N : E → Finset E} {U T : Finset E} {x : E} :
    x∈frontier N U T ↔ x∈U ∧ x∉T ∧ ∃ y∈T,x∈N y := by
  simp [frontier,and_assoc]

theorem front_insert (N : E → Finset E) (U T : Finset E) (x : E) :
    frontier N U (insert x T) ⊆ (frontier N U T).erase x ∪ ((N x∩U) \ T) := by
  intro j hj
  obtain ⟨ju,jout,y,yt,jy⟩ := mem_front.mp hj
  have ne : j≠x := fun eq => jout (eq ▸ Finset.mem_insert_self _ _)
  have jt : j∉T := fun t => jout (Finset.mem_insert_of_mem t)
  rcases Finset.mem_insert.mp yt with eq|old
  · subst y
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨jy,ju⟩,jt⟩))
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨ne,mem_front.mpr ⟨ju,jt,y,old,jy⟩⟩))

noncomputable def pick (N : E→Finset E) (U T : Finset E) : Option E :=
  if h : (frontier N U T).Nonempty then some h.choose else
  if h : (U \ T).Nonempty then some h.choose else none

noncomputable def sweepSet (N : E→Finset E) (U : Finset E) : Nat → Finset E
  | 0 => ∅
  | k+1 => match pick N U (sweepSet N U k) with
    | none => sweepSet N U k
    | some x => insert x (sweepSet N U k)

theorem picked {N : E→Finset E} {U T : Finset E} {x : E} (h : pick N U T=some x) :
    x∈U \ T ∧ (x∈frontier N U T ∨ frontier N U T=∅) := by
  classical
  by_cases a : (frontier N U T).Nonempty
  · have eq : a.choose=x := Option.some.inj (by simpa [pick,a] using h)
    subst x
    have m := a.choose_spec
    exact ⟨(Finset.mem_inter.mp m).1,Or.inl m⟩
  · by_cases b : (U \ T).Nonempty
    · have eq : b.choose=x := Option.some.inj (by simpa [pick,a,b] using h)
      subst x
      exact ⟨b.choose_spec,Or.inr (Finset.not_nonempty_iff_eq_empty.mp a)⟩
    · simp [pick,a,b] at h

theorem stopped {N : E→Finset E} {U T : Finset E} (h : pick N U T=none) : U⊆T := by
  intro j ju
  by_contra jt
  have b : (U \ T).Nonempty := ⟨j,Finset.mem_sdiff.mpr ⟨ju,jt⟩⟩
  by_cases a : (frontier N U T).Nonempty <;> simp [pick,a,b] at h

theorem prefix_count (N : E→Finset E) (U : Finset E) (k : Nat) :
    sweepSet N U k ⊆ U ∧ (sweepSet N U k).card=min k U.card := by
  induction k with
  | zero => simp [sweepSet]
  | succ k ih =>
    cases h : pick N U (sweepSet N U k) with
    | none =>
      have eq := Finset.Subset.antisymm ih.1 (stopped h)
      rw [sweepSet,h,eq]
      change U⊆U ∧ U.card=min (k+1) U.card
      have len := ih.2
      rw [eq] at len
      exact ⟨Finset.Subset.rfl,by omega⟩
    | some x =>
      obtain ⟨xu,xt⟩ := Finset.mem_sdiff.mp (picked h).1
      have more := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨ih.1,fun eq => xt (by rw [eq]; exact xu)⟩)
      rw [sweepSet,h]
      change insert x (sweepSet N U k)⊆U ∧ (insert x (sweepSet N U k)).card=min (k+1) U.card
      rw [Finset.card_insert_of_notMem xt]
      exact ⟨Finset.insert_subset_iff.mpr ⟨xu,ih.1⟩,by have := ih.2; omega⟩

theorem finish (N : E→Finset E) (U : Finset E) : sweepSet N U U.card=U := by
  have p := prefix_count N U U.card
  exact Finset.eq_of_subset_of_card_le p.1 (by rw [p.2, Nat.min_self])

theorem prefix_front (N : E→Finset E) (U : Finset E)
    (sym : ∀ i j,i∈N j → j∈N i) (degree : ∀ j∈U,(N j∩U).card≤2) (k : Nat) :
    (frontier N U (sweepSet N U k)).card≤2 := by
  classical
  induction k with
  | zero => simp [sweepSet,frontier]
  | succ k ih =>
    let T := sweepSet N U k
    change (frontier N U T).card≤2 at ih
    cases h : pick N U T with
    | none =>
      change (frontier N U (match pick N U T with | none => T | some y => insert y T)).card≤2
      rw [h]
      exact ih
    | some x =>
      change (frontier N U (match pick N U T with | none => T | some y => insert y T)).card≤2
      rw [h]
      change (frontier N U (insert x T)).card≤2
      have f := picked h
      have xu := (Finset.mem_sdiff.mp f.1).1
      have cap := (Finset.card_le_card (front_insert N U T x)).trans (Finset.card_union_le _ _)
      rcases f.2 with active|empty
      · obtain ⟨_,_,y,yt,hxy⟩ := mem_front.mp active
        have yu := (prefix_count N U k).1 yt
        have yn : y∈N x∩U := Finset.mem_inter.mpr ⟨sym x y hxy,yu⟩
        have sub : (N x∩U)\T ⊆ (N x∩U).erase y := by
          intro v hv
          obtain ⟨vm,vt⟩ := Finset.mem_sdiff.mp hv
          exact Finset.mem_erase.mpr ⟨fun eq => vt (eq ▸ yt),vm⟩
        have sz := Finset.card_le_card sub
        rw [Finset.card_erase_of_mem yn] at sz
        rw [Finset.card_erase_of_mem active] at cap
        have deg := degree x xu
        omega
      · rw [empty] at cap
        have sz := Finset.card_le_card (Finset.sdiff_subset : (N x∩U)\T⊆N x∩U)
        have deg := degree x xu
        simpa using (show (frontier N U (insert x T)).card≤2 by simp at cap; omega)

def legal (N : E→Finset E) (A : Finset E) : Prop := ∀ i∈A,∀j∈A,j∉N i
def xorSet (I F : Finset E) : Finset E := (I\F)∪(F\I)
theorem mem_xor {I F : Finset E} {e : E} :
    e∈xorSet I F ↔ (e∈I ∧ e∉F) ∨ (e∈F ∧ e∉I) := by simp [xorSet]
def base (N : E→Finset E) (I F T : Finset E) : Finset E :=
  (F∩T) ∪ (I \ (T∪frontier N (xorSet I F) T))
def frame (N : E→Finset E) (U T : Finset E) (x : E) : Finset E :=
  insert x (frontier N U (insert x T))

theorem old_inside {N : E→Finset E} {U T : Finset E} {x : E} :
    frontier N U T ⊆ frame N U T x := by
  intro j hj
  by_cases eq : j=x
  · exact Finset.mem_insert.mpr (Or.inl eq)
  · obtain ⟨ju,jt,y,yt,jy⟩ := mem_front.mp hj
    exact Finset.mem_insert.mpr (Or.inr (mem_front.mpr ⟨ju,by simpa [eq] using jt,
      y,Finset.mem_insert_of_mem yt,jy⟩))

theorem legal_sub {N : E→Finset E} {A B : Finset E} (h : legal N A) (s : B⊆A) : legal N B :=
  fun i hi j hj => h i (s hi) j (s hj)

theorem legal_base (N : E→Finset E) (I F T : Finset E)
    (sym : ∀ i j,i∈N j → j∈N i) (hi : legal N I) (hf : legal N F) : legal N (base N I F T) := by
  have cross (i j : E) (ift : i∈F∩T) (jr : j∈I\(T∪frontier N (xorSet I F) T)) :
      j∉N i := by
    intro ji
    obtain ⟨jf,jout⟩ := Finset.mem_sdiff.mp jr
    obtain ⟨ifin,it⟩ := Finset.mem_inter.mp ift
    have jnf : j∉F := fun m => hf i ifin j m ji
    have jt : j∉T := fun t => jout (Finset.mem_union.mpr (Or.inl t))
    exact jout (Finset.mem_union.mpr (Or.inr (mem_front.mpr
      ⟨mem_xor.mpr (Or.inl ⟨jf,jnf⟩),jt,i,it,ji⟩)))
  intro i ib j jb
  rcases Finset.mem_union.mp ib with a|a <;> rcases Finset.mem_union.mp jb with b|b
  · exact hf i (Finset.mem_inter.mp a).1 j (Finset.mem_inter.mp b).1
  · exact cross i j a b
  · exact fun ji => cross j i b a (sym j i ji)
  · exact hi i (Finset.mem_sdiff.mp a).1 j (Finset.mem_sdiff.mp b).1

theorem base_empty (N : E→Finset E) (I F : Finset E) : base N I F ∅=I := by
  simp [base,frontier]

theorem base_done (N : E→Finset E) (I F : Finset E) : base N I F (xorSet I F)=F := by
  ext e
  simp [base,frontier,xorSet]
  tauto

def middle (I F T B M : Finset E) : Prop :=
  (∀j∈T,j∈M ↔ j∈F) ∧ (∀j,j∉T → j∉B → (j∈M ↔ j∈I))

theorem segment (N : E→Finset E) (I F T : Finset E) (x : E) :
    let U := xorSet I F
    let B := frame N U T x
    let A := base N I F T
    let Z := base N I F (insert x T)
    middle I F T B A ∧ middle I F T B Z ∧ xorSet A Z ⊆ B := by
  dsimp only
  let U := xorSet I F
  let B := frame N U T x
  have old (j : E) (jb : j∉B) : j∉frontier N U T := fun jf => jb (old_inside jf)
  have nx (j : E) (jb : j∉B) : j≠x ∧ j∉frontier N U (insert x T) :=
    ⟨fun eq => jb (Finset.mem_insert.mpr (Or.inl eq)),
      fun m => jb (Finset.mem_insert.mpr (Or.inr m))⟩
  have first : middle I F T B (base N I F T) := by
    constructor
    · intro j jt
      simp [base,jt]
    · intro j jt jb
      simpa [base,jt,U] using (show (j∈I ∧ j∉frontier N U T) ↔ j∈I by simp [old j jb])
  have last : middle I F T B (base N I F (insert x T)) := by
    constructor
    · intro j jt
      simp [base,jt]
    · intro j jt jb
      obtain ⟨ne,out⟩ := nx j jb
      simp [base,ne,jt,out,U] at *
  refine ⟨first,last,?_⟩
  intro j hj
  by_contra jb
  have eq : j∈base N I F T ↔ j∈base N I F (insert x T) := by
    by_cases jt : j∈T
    · exact (first.1 j jt).trans (last.1 j jt).symm
    · exact (first.2 j jt jb).trans (last.2 j jt jb).symm
  rcases mem_xor.mp hj with h|h <;> tauto

def single (A Z : Finset E) : Prop := ∃e,(e∉A ∧ Z=insert e A) ∨ (e∉Z ∧ A=insert e Z)

inductive Walk (P : Finset E→Prop) :
    Finset E → Finset E → List (Finset E × Finset E) → Prop
  | nil {A} (h : P A) : Walk P A A []
  | cons {A X Z L} (h : P A) (s : single A X) (t : Walk P X Z L) :
      Walk P A Z ((A,X)::L)

theorem join {P : Finset E→Prop} {A X Z : Finset E} {L R}
    (l : Walk P A X L) (r : Walk P X Z R) : Walk P A Z (L++R) := by
  induction l with
  | nil h => exact r
  | cons h s t ih => exact .cons h s (ih r)

theorem endpoints {P : Finset E→Prop} {A Z : Finset E} {L} (h : Walk P A Z L) :
    P A ∧ P Z := by
  induction h with
  | nil h => exact ⟨h,h⟩
  | cons h s t ih => exact ⟨h,ih.2⟩

theorem states {P : Finset E→Prop} {A Z : Finset E} {L} (h : Walk P A Z L) :
    ∀ q∈L,P q.1 ∧ single q.1 q.2 ∧ P q.2 := by
  induction h with
  | nil _ => simp
  | cons h s t ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl|u
    · exact ⟨h,s,(endpoints t).1⟩
    · exact ih q u

theorem arm (P : Finset E→Prop) (K J : Finset E)
    (all : ∀ M, K⊆M → M⊆J → P M) (kj : K⊆J) :
    ∀ R : Finset E, R⊆J → (∀e∈R,e∉K) →
      ∃ L L', Walk P K (K∪R) L ∧ Walk P (K∪R) K L' ∧ L.length=R.card ∧ L'.length=R.card := by
  intro R
  induction R using Finset.induction_on with
  | empty =>
    intro _ _
    simp only [Finset.union_empty,Finset.card_empty]
    exact ⟨[],[],.nil (all _ Finset.Subset.rfl kj),.nil (all _ Finset.Subset.rfl kj),rfl,rfl⟩
  | @insert e R er ih =>
    intro rj rk
    have rr : R⊆insert e R := Finset.subset_insert _ _
    obtain ⟨L,Q,walk,back,len,qlen⟩ := ih (rr.trans rj) (fun i hi => rk i (rr hi))
    have ek := rk e (Finset.mem_insert_self _ _)
    have fresh : e∉K∪R := by simp [ek,er]
    have eq : K ∪ insert e R = insert e (K∪R) := by ext i; simp <;> tauto
    have cur := (endpoints walk).2
    have nxt := all (K∪insert e R) Finset.subset_union_left (Finset.union_subset kj rj)
    have add : single (K∪R) (K∪insert e R) := ⟨e, Or.inl ⟨fresh,eq⟩⟩
    have rem : single (K∪insert e R) (K∪R) := ⟨e, Or.inr ⟨fresh,eq⟩⟩
    exact ⟨L++[(K∪R,K∪insert e R)],(K∪insert e R,K∪R)::Q,
      join walk (.cons cur add (.nil nxt)),.cons nxt rem back,
      by simp [len,er],by simp [qlen,er]⟩

theorem local_walk {N : E→Finset E} {I F T B A Z : Finset E}
    (a : legal N A) (z : legal N Z)
    (ma : middle I F T B A) (mz : middle I F T B Z) :
    ∃ L, Walk (fun M => legal N M ∧ middle I F T B M) A Z L ∧
      L.length=(xorSet A Z).card := by
  let K := A∩Z
  let P := fun M => legal N M ∧ middle I F T B M
  have mid (M : Finset E) (km : K⊆M) (mu : M⊆A∪Z) : middle I F T B M := by
    have agree (j : E) (p : Prop) (h : j∈A ↔ p) (h' : j∈Z ↔ p) : j∈M ↔ p := by
      constructor
      · intro jm
        exact (Finset.mem_union.mp (mu jm)).elim h.mp h'.mp
      · intro hp
        exact km (Finset.mem_inter.mpr ⟨h.mpr hp,h'.mpr hp⟩)
    exact ⟨fun j jt => agree j _ (ma.1 j jt) (mz.1 j jt),
      fun j jt jb => agree j _ (ma.2 j jt jb) (mz.2 j jt jb)⟩
  have low (J : Finset E) (jleg : legal N J) (ju : J⊆A∪Z) :
      ∀ M,K⊆M → M⊆J → P M := by
    intro M km mj
    exact ⟨fun i hi j hj => jleg i (mj hi) j (mj hj),mid M km (mj.trans ju)⟩
  have ka : K⊆A := Finset.inter_subset_left
  have kz : K⊆Z := Finset.inter_subset_right
  obtain ⟨_,L,_,l,_,ll⟩ := arm P K A (low A a Finset.subset_union_left) ka
    (A\Z) Finset.sdiff_subset (fun e he k => (Finset.mem_sdiff.mp he).2 (kz k))
  obtain ⟨R,_,r,_,rr,_⟩ := arm P K Z (low Z z Finset.subset_union_right) kz
    (Z\A) Finset.sdiff_subset (fun e he k => (Finset.mem_sdiff.mp he).2 (ka k))
  have lhs : K∪(A\Z)=A := by ext e; simp [K] <;> tauto
  have rhs : K∪(Z\A)=Z := by ext e; simp [K] <;> tauto
  rw [lhs] at l
  rw [rhs] at r
  refine ⟨L++R,join l r,?_⟩
  have dis : Disjoint (A\Z) (Z\A) := by
    apply Finset.disjoint_left.mpr
    intro i p q
    exact (Finset.mem_sdiff.mp p).2 (Finset.mem_sdiff.mp q).1
  simp [ll,rr,xorSet,Finset.card_union_of_disjoint dis]
theorem weaken {P Q : Finset E→Prop} {A Z : Finset E} {L}
    (pq : ∀M,P M → Q M) (h : Walk P A Z L) : Walk Q A Z L := by
  induction h with
  | nil p => exact .nil (pq _ p)
  | cons p s t ih => exact .cons (pq _ p) s ih

noncomputable def boundary (N : E→Finset E) (U : Finset E) (n : Nat) : Finset E :=
  let T := sweepSet N U n
  match pick N U T with
  | some x => frame N U T x
  | none => ∅

theorem global_trace (N : E→Finset E) (I F : Finset E)
    (sym : ∀ i j,i∈N j → j∈N i) (hi : legal N I) (hf : legal N F)
    (deg : ∀ j∈xorSet I F,(N j∩xorSet I F).card≤2) :
    let U := xorSet I F
    ∃ L, Walk (legal N) I F L ∧ L.length≤3*U.card ∧
      ∀q∈L,∃k<U.card,
        let T := sweepSet N U k
        let B := boundary N U k
        frontier N U T⊆B ∧ B.card≤3 ∧ middle I F T B q.1 := by
  let U := xorSet I F
  let good (q : Finset E × Finset E) (k : Nat) :=
    let T := sweepSet N U k
    let B := boundary N U k
    frontier N U T⊆B ∧ B.card≤3 ∧ middle I F T B q.1
  have build (n : Nat) : ∃ L, Walk (legal N) I (base N I F (sweepSet N U n)) L ∧
      L.length≤3*n ∧ ∀q∈L,∃k<n,good q k := by
    induction n with
    | zero =>
      rw [sweepSet,base_empty]
      exact ⟨[],.nil hi,by simp,by simp⟩
    | succ n ih =>
      let T := sweepSet N U n
      obtain ⟨L,hL,len,occ⟩ := ih
      cases h : pick N U T with
      | none =>
        have step : sweepSet N U (n+1)=T := by change (match pick N U T with | none => T | some x => insert x T)=T; rw [h]
        rw [step]
        exact ⟨L,hL,by omega,fun q hq => by
          obtain ⟨k,kn,m⟩ := occ q hq
          exact ⟨k,by omega,m⟩⟩
      | some x =>
        have step : sweepSet N U (n+1)=insert x T := by
          change (match pick N U T with | none => T | some x => insert x T)=insert x T
          rw [h]
        let B := frame N U T x
        have bEq : boundary N U n=B := by change (match pick N U T with | some x => frame N U T x | none => ∅)=B; rw [h]
        have seg := segment N I F T x
        obtain ⟨R,walk,count⟩ := local_walk (legal_base N I F T sym hi hf)
          (legal_base N I F (insert x T) sym hi hf) seg.1 seg.2.1
        have lim := prefix_front N U sym deg (n+1)
        rw [step] at lim
        have small : B.card≤3 := by
          have ins := Finset.card_insert_le x (frontier N U (insert x T))
          change (insert x (frontier N U (insert x T))).card≤3
          omega
        have rc : R.length≤3 := calc
          R.length = _ := count
          _ ≤ B.card := Finset.card_le_card seg.2.2
          _ ≤ 3 := small
        rw [step]
        refine ⟨L++R,join hL (weaken (fun _ m => m.1) walk),by simp only [List.length_append]; omega,?_⟩
        intro q hq
        rcases List.mem_append.mp hq with u|u
        · obtain ⟨k,kn,m⟩ := occ q u
          exact ⟨k,by omega,m⟩
        · refine ⟨n,by omega,?_⟩
          change frontier N U T ⊆ boundary N U n ∧ (boundary N U n).card≤3 ∧ middle I F T (boundary N U n) q.1
          rw [bEq]
          exact ⟨old_inside,small,(states walk q u).1.2⟩
  obtain ⟨L,p,s,t⟩ := build U.card
  rw [finish] at p
  change Walk (legal N) I (base N I F (xorSet I F)) L at p
  rw [base_done] at p
  exact ⟨L,p,s,t⟩


section Physical
variable {V : Type*} [Fintype E] [DecidableEq V]
def atPort (d : E→V×V) (u : V) (x : E) : Prop := (d x).1=u ∨ (d x).2=u
instance (d : E→V×V) (u : V) : DecidablePred (atPort d u) := fun x => by
  unfold atPort
  infer_instance
def adjacent (d : E→V×V) (x : E) : Finset E :=
  Finset.univ.filter fun y => y≠x ∧ (atPort d (d x).1 y ∨ atPort d (d x).2 y)
theorem at_adj {d : E→V×V} {x y : E} :
    y∈adjacent d x ↔ y≠x ∧ (atPort d (d x).1 y ∨ atPort d (d x).2 y) := by
  simp [adjacent]
theorem adj_sym (d : E→V×V) (i j : E) (h : i∈adjacent d j) : j∈adjacent d i := by
  obtain ⟨ne,s⟩ := at_adj.mp h
  apply at_adj.mpr
  refine ⟨ne.symm,?_⟩
  unfold atPort at *
  rcases s with (a|a)|(a|a) <;> simp [a]
theorem port_one (d : E→V×V) (A : Finset E) (h : legal (adjacent d) A) (v : V) :
    (A.filter (atPort d v)).card≤1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨ia,ip⟩ := Finset.mem_filter.mp hi
  obtain ⟨ja,jp⟩ := Finset.mem_filter.mp hj
  by_contra ne
  apply h i ia j ja
  apply at_adj.mpr
  refine ⟨Ne.symm ne,?_⟩
  rcases ip with a|a <;> rw [a] <;> tauto
theorem degree (d : E→V×V) (I F : Finset E) (hi : legal (adjacent d) I)
    (hf : legal (adjacent d) F) : ∀j∈xorSet I F,(adjacent d j∩xorSet I F).card≤2 := by
  intro j hj
  have one (A C : Finset E) (ha : legal (adjacent d) A) (hc : legal (adjacent d) C)
      (ja : j∈A) (inc : xorSet I F⊆A∪C) : (adjacent d j∩xorSet I F).card≤2 := by
    let a := C.filter (atPort d (d j).1)
    let b := C.filter (atPort d (d j).2)
    have sub : adjacent d j∩xorSet I F ⊆ a∪b := by
      intro i h
      obtain ⟨ij,ix⟩ := Finset.mem_inter.mp h
      have ic : i∈C := (Finset.mem_union.mp (inc ix)).resolve_left (fun ia => ha j ja i ia ij)
      rcases (at_adj.mp ij).2 with p|p
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ic,p⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ic,p⟩)
    have q := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    have c0 : a.card≤1 := port_one d C hc _
    have c1 : b.card≤1 := port_one d C hc _
    omega
  rcases mem_xor.mp hj with h|h
  · apply one I F hi hf h.1
    intro i p
    rcases mem_xor.mp p with q|q
    · exact Finset.mem_union_left _ q.1
    · exact Finset.mem_union_right _ q.1
  · apply one F I hf hi h.1
    intro i p
    rcases mem_xor.mp p with q|q
    · exact Finset.mem_union_right _ q.1
    · exact Finset.mem_union_left _ q.1

end Physical
theorem flip (I F M : Finset E) {j : E} (same : j∈M ↔ j∈I) :
    j∈xorSet (xorSet I F) M ↔ j∈F := by
  simp only [mem_xor]
  tauto

theorem flip' (I F M : Finset E) {j : E} (same : j∈M ↔ j∈F) :
    j∈xorSet (xorSet I F) M ↔ j∈I := by
  simp only [mem_xor]
  tauto

theorem cleaned {N : E→Finset E} {I F T B M : Finset E}
    (sym : ∀ i j,i∈N j → j∈N i) (hi : legal N I) (hf : legal N F)
    (fr : frontier N (xorSet I F) T ⊆ B) (mid : middle I F T B M) :
    legal N ((xorSet (xorSet I F) M)\B) := by
  let H := xorSet (xorSet I F) M
  have typ (j : E) (hj : j∈H\B) :
      (j∈T → j∈I) ∧ (j∉T → j∈F) := by
    obtain ⟨hm,jb⟩ := Finset.mem_sdiff.mp hj
    exact ⟨fun jt => (flip' I F M (mid.1 j jt)).mp hm,
      fun jt => (flip I F M (mid.2 j jt jb)).mp hm⟩
  have cross (i j : E) (ih : i∈H\B) (jh : j∈H\B) (it : i∈T) (jt : j∉T) :
      j∉N i := by
    intro edge
    have ji := (typ i ih).1 it
    have jf := (typ j jh).2 jt
    have notI : j∉I := fun his => hi i ji j his edge
    exact (Finset.mem_sdiff.mp jh).2 (fr (mem_front.mpr
      ⟨mem_xor.mpr (Or.inr ⟨jf,notI⟩),jt,i,it,edge⟩))
  intro i ih j jh
  by_cases it : i∈T <;> by_cases jt : j∈T
  · exact hi i ((typ i ih).1 it) j ((typ j jh).1 jt)
  · exact cross i j ih jh it jt
  · exact fun edge => cross j i jh ih jt it (sym j i edge)
  · exact hf i ((typ i ih).2 it) j ((typ j jh).2 jt)

theorem restore {U V M B C : Finset E}
    (outside : (xorSet U M)\B=(xorSet V M)\C)
    (inside : (xorSet U M)∩B=(xorSet V M)∩C) : U=V := by
  ext j
  have out := Finset.ext_iff.mp outside j
  have inc := Finset.ext_iff.mp inside j
  simp only [Finset.mem_sdiff,Finset.mem_inter,mem_xor] at out inc
  tauto

theorem recover {I F L G T B M : Finset E} (same : xorSet I F=xorSet L G)
    (first : middle I F T B M) (second : middle L G T B M)
    (tags : I∩B=L∩B) : I=L ∧ F=G := by
  have src : I=L := by
    ext j
    by_cases jb : j∈B
    · simpa [jb] using Finset.ext_iff.mp tags j
    · by_cases jt : j∈T
      · have d := Finset.ext_iff.mp same j
        have dst := (first.1 j jt).symm.trans (second.1 j jt)
        simp only [mem_xor] at d
        tauto
      · exact (first.2 j jt jb).symm.trans (second.2 j jt jb)
  subst L
  refine ⟨rfl,?_⟩
  ext j
  have d := Finset.ext_iff.mp same j
  simp only [mem_xor] at d
  tauto

theorem small_tag (S : Finset E) (k : Nat) (bound : S.card≤k) :
    ∃ tags : Fin k → Option E,∀e,e∈S ↔ ∃j,tags j=some e := by
  classical
  let f := Fintype.equivFin (↥S)
  let tag (j : Fin k) : Option E :=
    if h : j.val<Fintype.card (↥S) then some ((f.symm ⟨j.val,h⟩).val) else none
  refine ⟨tag,?_⟩
  intro e
  constructor
  · intro he
    let x : ↥S := ⟨e,he⟩
    let t := f x
    have hk : t.val<k := lt_of_lt_of_le t.isLt (by simpa using bound)
    refine ⟨⟨t.val,hk⟩,?_⟩
    have ht : t.val<Fintype.card (↥S) := t.isLt
    dsimp only [tag]
    rw [dif_pos ht]
    change some (f.symm (f x)).val=some x.val
    rw [Equiv.symm_apply_apply]
  · rintro ⟨j,jm⟩
    dsimp only [tag] at jm
    split at jm
    next h =>
      have eq := Option.some.inj jm
      exact eq ▸ (f.symm ⟨j.val,h⟩).property
    next => contradiction

theorem load [Fintype E] {K : Type*} [Fintype K] (N : E→Finset E)
    (sym : ∀ i j,i∈N j → j∈N i) (M : Finset E)
    (T B : Finset E→K→Finset E) (D : Finset (Finset E × Finset E))
    (cover : ∀p∈D, legal N p.1 ∧ legal N p.2 ∧ ∃ k : K,
      let U := xorSet p.1 p.2
      frontier N U (T U k) ⊆ B U k ∧ (B U k).card≤3 ∧ middle p.1 p.2 (T U k) (B U k) M) :
    D.card≤(Finset.univ.filter (fun S : Finset E => ∀i∈S,∀j∈S,j∉N i)).card *
      Fintype.card K * (Fintype.card E+1)^6 := by
  classical
  let valid := Finset.univ.filter (fun S : Finset E => ∀i∈S,∀j∈S,j∉N i)
  let src (p : ↥D) := p.val.1
  let dst (p : ↥D) := p.val.2
  let U (p : ↥D) := xorSet (src p) (dst p)
  let a (p : ↥D) := (cover p.val p.property).2.2.choose
  let box (p : ↥D) := B (U p) (a p)
  let pre (p : ↥D) := T (U p) (a p)
  have spec (p : ↥D) :
      frontier N (U p) (pre p) ⊆ box p ∧ (box p).card≤3 ∧ middle (src p) (dst p) (pre p) (box p) M :=
    (cover p.val p.property).2.2.choose_spec
  let H (p : ↥D) := xorSet (U p) M
  let clean (p : ↥D) : ↥valid :=
    ⟨H p\box p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,cleaned sym
      (cover p.val p.property).1 (cover p.val p.property).2.1 (spec p).1 (spec p).2.2⟩⟩
  let tags (S : Finset E) (h : S.card≤3) := (small_tag S 3 h).choose
  have tags_inj {S R : Finset E} {h : S.card≤3} {g : R.card≤3} (eq : tags S h=tags R g) : S=R := by
    ext e
    rw [(small_tag S 3 h).choose_spec e,(small_tag R 3 g).choose_spec e]
    change (∃i,tags S h i=some e) ↔ ∃i,tags R g i=some e
    rw [eq]
  let w (p : ↥D) := H p∩box p
  let v (p : ↥D) := src p∩box p
  have wsmall (p : ↥D) : (w p).card≤3 :=
    (Finset.card_le_card Finset.inter_subset_right).trans (spec p).2.1
  have vsmall (p : ↥D) : (v p).card≤3 :=
    (Finset.card_le_card Finset.inter_subset_right).trans (spec p).2.1
  let enc (p : ↥D) : ↥valid × K × (Fin 3→Option E) × (Fin 3→Option E) :=
    (clean p,a p,tags (w p) (wsmall p),tags (v p) (vsmall p))
  have inj : Function.Injective enc := by
    intro p q eq
    have hc : clean p=clean q := congrArg Prod.fst eq
    have hk : a p=a q := congrArg (fun z => z.2.1) eq
    have hw : w p=w q := tags_inj (h := wsmall p) (g := wsmall q) (congrArg (fun z => z.2.2.1) eq)
    have hv : v p=v q := tags_inj (h := vsmall p) (g := vsmall q) (congrArg (fun z => z.2.2.2) eq)
    have hu : U p=U q := restore (congrArg Subtype.val hc) hw
    have boxes : box p=box q := by simp only [box,hu,hk]
    have pres : pre p=pre q := by simp only [pre,hu,hk]
    have mq := (spec q).2.2
    rw [←boxes,←pres] at mq
    change src p∩box p=src q∩box q at hv
    rw [←boxes] at hv
    have ends := recover hu (spec p).2.2 mq hv
    exact Subtype.ext (Prod.ext ends.1 ends.2)
  have sz := Fintype.card_le_of_injective enc inj
  change D.card≤valid.card * Fintype.card K * (Fintype.card E+1)^6
  simpa [pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using sz


theorem matching_routes [Fintype E] {V : Type*} [DecidableEq V] (d : E→V×V) :
    let N := adjacent d
    let m := Fintype.card E
    let valids := Finset.univ.filter (fun S : Finset E => ∀i∈S,∀j∈S,j∉N i)
    ∃ paths : (Finset E × Finset E) → List (Finset E × Finset E),
      (∀I∈valids,∀F∈valids,Walk (legal N) I F (paths (I,F)) ∧ (paths (I,F)).length≤3*m) ∧
      ∀q : Finset E × Finset E,
        ((valids.product valids).filter (fun p => q∈paths p)).card ≤ valids.card*(m+1)^7 := by
  classical
  let N := adjacent d
  let m := Fintype.card E
  let vals := Finset.univ.filter (fun S : Finset E => ∀i∈S,∀j∈S,j∉N i)
  have sm := adj_sym d
  have gv (I F : Finset E) (i : legal N I) (f : legal N F) :=
    global_trace N I F sm i f (degree d I F i f)
  let paths (p : Finset E × Finset E) := if h : legal N p.1 ∧ legal N p.2 then
    (gv p.1 p.2 h.1 h.2).choose else []
  have route (I F : Finset E) (i : legal N I) (f : legal N F) :
      Walk (legal N) I F (paths (I,F)) ∧ (paths (I,F)).length≤3*(xorSet I F).card ∧
      ∀q∈paths (I,F),∃k<(xorSet I F).card,
        frontier N (xorSet I F) (sweepSet N (xorSet I F) k) ⊆ boundary N (xorSet I F) k ∧
        (boundary N (xorSet I F) k).card≤3 ∧
        middle I F (sweepSet N (xorSet I F) k) (boundary N (xorSet I F) k) q.1 := by
    simpa [paths,i,f] using (gv I F i f).choose_spec
  refine ⟨paths,?_,?_⟩
  · intro I hi F hf
    have r := route I F (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hf).2
    exact ⟨r.1,r.2.1.trans (Nat.mul_le_mul_left _ (Finset.card_le_univ _))⟩
  · intro q
    let D := (vals.product vals).filter (fun p => q∈paths p)
    have h := load (K := Fin (m+1)) N sm q.1 (fun U k => sweepSet N U k.val)
      (fun U k => boundary N U k.val) D (by
        intro p hp
        obtain ⟨hv,occ⟩ := Finset.mem_filter.mp hp
        obtain ⟨il,fl⟩ := Finset.mem_product.mp hv
        have i : legal N p.1 := (Finset.mem_filter.mp il).2
        have f : legal N p.2 := (Finset.mem_filter.mp fl).2
        obtain ⟨k,kl,r⟩ := (route p.1 p.2 i f).2.2 q occ
        have le : (xorSet p.1 p.2).card≤m := Finset.card_le_univ _
        exact ⟨i,f,⟨k,by omega⟩,r⟩)
    change D.card≤vals.card*(m+1)^7
    simpa [vals,m,pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h


namespace Energy

open scoped BigOperators

theorem list_sq {B : Type*} [DecidableEq B] (L : List B) (d : B→ℝ) :
    (L.map d).sum^2 ≤ (L.length:ℝ)^2 * ∑b∈L.toFinset,(d b)^2 := by
  classical
  have one (i : Fin L.length) :
      (d (L.get i))^2 ≤ ∑b∈L.toFinset,(d b)^2 :=
    Finset.single_le_sum (fun b _ => sq_nonneg (d b)) (List.mem_toFinset.mpr (List.get_mem L i))
  have a := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L.length))
    (fun _ => (1:ℝ)) (fun i => d (L.get i))
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at a
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => one i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at b
  have e : (L.map d).sum=∑i:Fin L.length,d (L.get i) := by
    conv_lhs => rw [←List.ofFn_get L,List.map_ofFn,List.sum_ofFn]
    rfl
  rw [e]
  calc
    _ ≤ _ := a
    _ ≤ (L.length:ℝ) * ((L.length:ℝ) * ∑b∈L.toFinset,(d b)^2) :=
      mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)
    _ = _ := by ring

theorem sum_load {A B : Type*} [DecidableEq A] [DecidableEq B]
    (pairs : Finset A) (edges : Finset B) (paths : A→List B) (length load : Nat)
    (len : ∀p∈pairs,(paths p).length≤length)
    (use : ∀p∈pairs,∀b∈paths p,b∈edges)
    (traffic : ∀b∈edges,(pairs.filter (fun p => b∈paths p)).card≤load) (d : B→ℝ) :
    (∑p∈pairs,((paths p).map d).sum^2) ≤ (length:ℝ)^2 * load * (∑b∈edges,(d b)^2) := by
  classical
  have lift (p : A) (hp : p∈pairs) :
      (∑b∈(paths p).toFinset,(d b)^2)=∑b∈edges,if b∈paths p then (d b)^2 else 0 := by
    rw [←Finset.sum_filter]
    congr 1
    ext b
    simp only [List.mem_toFinset,Finset.mem_filter]
    exact ⟨fun h => ⟨use p hp b h,h⟩,And.right⟩
  have gather (b : B) : (∑p∈pairs,if b∈paths p then (d b)^2 else 0) =
      ((pairs.filter (fun p => b∈paths p)).card:ℝ)*(d b)^2 := by
    rw [←Finset.sum_filter]
    simp
  calc
    _ ≤ ∑p∈pairs,(length:ℝ)^2*(∑b∈(paths p).toFinset,(d b)^2) := by
      apply Finset.sum_le_sum
      intro p hp
      apply (list_sq (paths p) d).trans
      apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      gcongr
      exact_mod_cast len p hp
    _ = (length:ℝ)^2*(∑b∈edges, ((pairs.filter (fun p => b∈paths p)).card:ℝ)*(d b)^2) := by
      rw [←Finset.mul_sum]
      congr 1
      calc
        _ = ∑p∈pairs,∑b∈edges,if b∈paths p then (d b)^2 else 0 :=
          Finset.sum_congr rfl lift
        _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun b _ => gather b)
    _ ≤ (length:ℝ)^2*(∑b∈edges,(load:ℝ)*(d b)^2) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply Finset.sum_le_sum
      intro b hb
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast traffic b hb) (sq_nonneg _)
    _ = _ := by rw [←Finset.mul_sum,mul_assoc]

end Energy
theorem telescope {P : Finset E→Prop} {A Z : Finset E} {L}
    (h : Walk P A Z L) (f : Finset E→ℝ) :
    (L.map (fun q => f q.1-f q.2)).sum=f A-f Z := by
  induction h with
  | nil _ => simp
  | cons _ _ _ ih => simp [ih]

noncomputable def moveSet [Fintype E] (N : E→Finset E) : Finset (Finset E×Finset E) := by
  classical
  exact Finset.univ.filter fun q => legal N q.1 ∧ single q.1 q.2 ∧ legal N q.2

theorem poincare [Fintype E] {V : Type*} [DecidableEq V] (d : E→V×V) (f : Finset E→ℝ) :
    let N := adjacent d
    let m := Fintype.card E
    let valids := Finset.univ.filter (fun S : Finset E => ∀i∈S,∀j∈S,j∉N i)
    (∑q∈valids.product valids,(f q.1-f q.2)^2) ≤ (3*(m:ℝ))^2 *
      (valids.card*(m+1)^7:Nat) * ∑q∈moveSet N,(f q.1-f q.2)^2 := by
  classical
  let N := adjacent d
  let m := Fintype.card E
  let vals := Finset.univ.filter (fun S : Finset E => ∀i∈S,∀j∈S,j∉N i)
  obtain ⟨paths,good,hits⟩ := matching_routes d
  let P := vals.product vals
  have ends (q : Finset E × Finset E) (hq : q∈P) :
      Walk (legal N) q.1 q.2 (paths q) ∧ (paths q).length≤3*m :=
    good q.1 (Finset.mem_product.mp hq).1 q.2 (Finset.mem_product.mp hq).2
  have energy := Energy.sum_load P (moveSet N) paths (3*m) (vals.card*(m+1)^7)
    (fun p hp => (ends p hp).2) (fun p hp q hq =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,states (ends p hp).1 q hq⟩)
    (fun q _ => hits q) (fun q => f q.1-f q.2)
  have e : (∑q∈P,(f q.1-f q.2)^2)=(∑q∈P,((paths q).map (fun q => f q.1-f q.2)).sum^2) := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [telescope (ends _ hq).1]
  exact_mod_cast e.le.trans energy

noncomputable def toggleLabel (N : E→Finset E) (S : Finset E) (x : E) : Finset E := by
  classical
  exact if x∈S then S.erase x else if legal N (insert x S) then insert x S else S

theorem toggle_legal {N : E→Finset E} {S : Finset E} (s : legal N S) (x : E) :
    legal N (toggleLabel N S x) := by
  classical
  by_cases u : x∈S
  · simpa [toggleLabel,u] using legal_sub s (Finset.erase_subset x S)
  · by_cases v : legal N (insert x S) <;> simp [toggleLabel,u,v,s]

theorem toggle_twice {N : E→Finset E} {S : Finset E} (s : legal N S) (x : E) :
    toggleLabel N (toggleLabel N S x) x=S := by
  classical
  by_cases u : x∈S
  · simp [toggleLabel,u,Finset.insert_erase u,s]
  · by_cases v : legal N (insert x S) <;> simp [toggleLabel,u,v]

theorem single_toggle {N : E→Finset E} {A Z : Finset E} (z : legal N Z)
    (s : single A Z) : ∃e,toggleLabel N A e=Z := by
  classical
  obtain ⟨e,forward|back⟩ := s
  · obtain ⟨out,rfl⟩ := forward
    exact ⟨e,by simp [toggleLabel,out,z]⟩
  · obtain ⟨out,rfl⟩ := back
    exact ⟨e,by simp [toggleLabel,out]⟩

theorem move_energy [Fintype E] [Nonempty E] (N : E→Finset E) (f : Finset E→ℝ) :
    let vals := Finset.univ.filter (fun S : Finset E => ∀i∈S,∀j∈S,j∉N i)
    (∑q∈moveSet N,(f q.1-f q.2)^2) ≤
      ∑q∈vals.product (Finset.univ : Finset E),(f q.1-f (toggleLabel N q.1 q.2))^2 := by
  classical
  let slot (q : Finset E × Finset E) := if h : ∃e,toggleLabel N q.1 e=q.2 then h.choose else Classical.choice inferInstance
  have flips (q : Finset E × Finset E) (h : q∈moveSet N) : toggleLabel N q.1 (slot q)=q.2 := by
    obtain ⟨_,s,z⟩ := (Finset.mem_filter.mp h).2
    have ok := single_toggle z s
    simpa [slot,ok] using ok.choose_spec
  let enc (q : Finset E×Finset E) := (q.1,slot q)
  apply Finset.sum_le_sum_of_injOn enc
  · intro j hj k hk eq
    have sa : j.1=k.1 := congrArg (fun z : Finset E × E => z.1) eq
    have sl : slot j=slot k := congrArg (fun z : Finset E × E => z.2) eq
    apply Prod.ext sa
    rw [←flips j hj,←flips k hk,sa,sl]
  · rintro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp hq).2.1⟩,Finset.mem_univ _⟩
  · intro p hp
    change (f p.1-f p.2)^2≤(f p.1-f (toggleLabel N p.1 (slot p)))^2
    rw [flips p hp]
  · intro p _ _
    exact sq_nonneg _
theorem pair_square {S : Type*} [DecidableEq S] (T : Finset S) (f : S→ℝ)
    (centered : ∑x∈T,f x=0) :
    (∑q∈T.product T,(f q.1-f q.2)^2)=2*(T.card:ℝ)*∑x∈T,(f x)^2 := by
  classical
  have ep (s t : S) : (f s-f t)^2=f s^2+f t^2-(2*f s)*f t := by ring
  have row (s : S) : (∑t∈T,(f s-f t)^2)=(T.card:ℝ)*(f s)^2+∑t∈T,(f t)^2 := by
    calc
      _ = ∑t∈T,(f s^2+f t^2-(2*f s)*f t) := Finset.sum_congr rfl (fun t _ => ep s t)
      _ = _ := by
        rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,centered]
        simp [nsmul_eq_mul]
  change (∑q∈T ×ˢ T,(f q.1-f q.2)^2) = _
  rw [Finset.sum_product' T T (fun x y => (f x-f y)^2)]
  simp_rw [row]
  rw [Finset.sum_add_distrib,←Finset.mul_sum]
  simp [nsmul_eq_mul] <;> ring

theorem matching_gap [Fintype E] [Nonempty E] {V : Type*} [DecidableEq V]
    (d : E→V×V) (f : Finset E→ℝ) :
    let N := adjacent d
    let m := Fintype.card E
    let vals := Finset.univ.filter (fun S : Finset E => ∀i∈S,∀j∈S,j∉N i)
    (∑S∈vals,f S=0) → 2*(∑S∈vals,(f S)^2) ≤ (3*(m:ℝ))^2*(m+1:ℝ)^7*
      ∑q∈vals.product (Finset.univ : Finset E),(f q.1-f (toggleLabel N q.1 q.2))^2 := by
  classical
  let N := adjacent d
  let m := Fintype.card E
  let vals := Finset.univ.filter (fun S : Finset E => ∀i∈S,∀j∈S,j∉N i)
  dsimp only
  intro ctr
  have one : (∅ : Finset E)∈vals := by simp [vals]
  have vn : 0<(vals.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨_,one⟩
  let S := (∑j∈vals,(f j)^2)
  let A := (∑q∈vals.product (Finset.univ : Finset E),(f q.1-f (toggleLabel N q.1 q.2))^2)
  have p := poincare d f
  change (∑q∈vals.product vals,(f q.1-f q.2)^2) ≤ (3*(m:ℝ))^2 *
    ((vals.card*(m+1)^7:Nat):ℝ) * ∑q∈moveSet N,(f q.1-f q.2)^2 at p
  rw [pair_square vals f ctr] at p
  have t := move_energy N f
  change (∑q∈moveSet N,(f q.1-f q.2)^2)≤A at t
  change 2*S≤(3*(m:ℝ))^2*(m+1:ℝ)^7*A
  apply le_of_mul_le_mul_left _ vn
  calc
    (vals.card:ℝ)*(2*S)=2*(vals.card:ℝ)*S := by ring
    _ ≤ _ := p
    _ ≤ (3*(m:ℝ))^2*((vals.card*(m+1)^7:Nat):ℝ)*A :=
      mul_le_mul_of_nonneg_left t (by positivity)
    _ = _ := by push_cast; ring

end PEqualNP.Outside.Sweep32577
namespace PEqualNP.Outside.Matching32582
open PEqualNP.Outside.Sweep32577
variable {E V A : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]

def boards (d : E→V×V) : Finset (Finset E) :=
  Finset.univ.filter (fun S : Finset E => ∀i∈S,∀j∈S,j∉adjacent d i)
abbrev State (d : E→V×V) := ↥(boards d)
theorem board_legal {d : E→V×V} {s : Finset E} :
    s∈boards d ↔ legal (adjacent d) s := by simp [boards,legal]

def zero (d : E→V×V) : State d := ⟨∅,board_legal.mpr (by simp [legal])⟩
instance (d : E→V×V) : Nonempty (State d) := ⟨zero d⟩

noncomputable def flip (d : E→V×V) (e : E) (s : State d) : State d :=
  ⟨toggleLabel (adjacent d) s.1 e,board_legal.mpr (toggle_legal (board_legal.mp s.2) e)⟩
noncomputable def act (d : E→V×V) (e : E) : Equiv.Perm (State d) where
  toFun := flip d e
  invFun := flip d e
  left_inv s := Subtype.ext (toggle_twice (board_legal.mp s.2) e)
  right_inv s := Subtype.ext (toggle_twice (board_legal.mp s.2) e)

theorem stateCount (d : E→V×V) : Fintype.card (State d) ≤ 2^Fintype.card E := by
  classical
  simpa only [Fintype.card_coe,Fintype.card_finset] using
    (Finset.card_le_univ (boards d))

theorem sumState {α : Type*} (T : Finset α) (g : α→ℝ) :
    (∑ x∈T,g x) = ∑x:T,g x.val := by
  classical
  change _ = ∑x∈T.attach,g x.val
  exact (Finset.sum_attach T g).symm

noncomputable def extend (d : E→V×V) (f : State d→ℝ) (s : Finset E) : ℝ := by
  classical
  exact if h : s∈boards d then f ⟨s,h⟩ else 0
theorem extend_eq (d : E→V×V) (f : State d→ℝ) (s : State d) :
    extend d f s.val=f s := by classical simp [extend,s.property]

def charge (m : Nat) := (3*m)^2*(m+1)^7

theorem restrictedGap [Nonempty E] (d : E→V×V) (f : State d→ℝ)
    (center : ∑s,f s=0) :
    (∑s,(f s)^2) ≤ (charge (Fintype.card E):ℝ)*∑s,∑e,(f s-f (act d e s))^2 := by
  classical
  let T := boards d
  let ff := extend d f
  have ex (s : State d) : ff s.val=f s := extend_eq d f s
  have ey (s : State d) (e : E) :
      ff (toggleLabel (adjacent d) s.val e)=f (act d e s) := ex (act d e s)
  have c : ∑s∈T,ff s=0 := by rw [sumState]; simpa only [ex] using center
  have raw := matching_gap d ff c
  change 2*(∑s∈T,(ff s)^2) ≤ (3*(Fintype.card E:ℝ))^2*
    ((Fintype.card E:ℝ)+1)^7*∑q∈T.product (Finset.univ : Finset E),
    (ff q.1-ff (toggleLabel (adjacent d) q.1 q.2))^2 at raw
  rw [Finset.sum_product' T Finset.univ (fun x e =>
    (ff x-ff (toggleLabel (adjacent d) x e))^2),
    sumState T (fun s => (ff s)^2), sumState T (fun x => ∑e:E,
      (ff x-ff (toggleLabel (adjacent d) x e))^2)] at raw
  simp only [ex,ey] at raw
  unfold charge
  push_cast
  have z : 0≤∑s,(f s)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  linarith

noncomputable def slot (d : E→V×V) (tag : E ↪ A) (a : A) : Equiv.Perm (State d) := by
  classical
  exact if h : ∃e,tag e=a then act d h.choose else Equiv.refl _
theorem slot_eq (d : E→V×V) (tag : E ↪ A) (e : E) :
    slot d tag (tag e)=act d e := by
  classical
  have h : ∃x,tag x=tag e := ⟨e,rfl⟩
  simp only [slot,dif_pos h,tag.injective h.choose_spec]

theorem slot_rev (d : E→V×V) (tag : E ↪ A) (a : A) (s : State d) :
    (slot d tag a).symm s=slot d tag a s := by
  classical
  unfold slot
  split <;> rfl

theorem slotGap [Nonempty E] [Fintype A] (d : E→V×V) (tag : E ↪ A)
    (f : State d→ℝ) (center : ∑s,f s=0) :
    (∑s,(f s)^2) ≤ (charge (Fintype.card E):ℝ)*∑s,∑a,(f s-f (slot d tag a s))^2 := by
  classical
  apply (restrictedGap d f center).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro s _
  let price := fun a => (f s-f (slot d tag a s))^2
  calc
    _ = ∑a∈(Finset.univ : Finset E).map tag,price a := by
      rw [Finset.sum_map]; simp only [price,slot_eq]
    _ ≤ ∑a,price a := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => sq_nonneg _)
end PEqualNP.Outside.Matching32582
