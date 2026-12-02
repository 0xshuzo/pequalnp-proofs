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

end PEqualNP.Outside.Sweep32577
