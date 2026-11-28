import PEqualNP.Defs

open PEqualNP.ProofComplexity PEqualNP.Search
namespace PEqualNP.Outside.L_meta_9471.BoundedFamilies

abbrev V := Fin 6 × Fin 5
abbrev L := Literal V
abbrev C := Clause V
abbrev Val := V → Option Bool
def Holds (s : Val) (l : L) := s l.1 = some l.2
def Safe (s : Val) (c : C) : Prop :=
  (∃ l ∈ c, Holds s l) ∨
  ∃ a ∈ c, ∃ b ∈ c, a ≠ b ∧ s a.1 = none ∧ s b.1 = none
def Single (s : Val) (c : C) : Prop :=
  ∃ a ∈ c, s a.1 = none ∧ ∀ b ∈ c, b ≠ a → Holds s (negLit b)
def Ext (s t : Val) := ∀ v b, s v = some b → t v = some b
def BaseSafe (s : Val) := ∀ c ∈ PHP 6 5, Safe s c

theorem clash_holds {s : Val} {l : L} (a : Holds s l) (b : Holds s (negLit l)) : False := by
  simp only [Holds,negLit] at a b
  cases l.2 <;> simp_all

theorem unknown_of_neither {s : Val} {l : L} (a : ¬ Holds s l) (b : ¬ Holds s (negLit l)) :
    s l.1 = none := by
  simp only [Holds,negLit] at a b
  cases e : s l.1 with
  | none => rfl
  | some v => cases v <;> cases l.2 <;> simp_all

theorem safe_forces {s : Val} {G : Set C} {A : Set L}
    (gs : ∀ c ∈ G, Safe s c) (hs : ∀ l ∈ A, Holds s l) {l : L} (h : UPForces G A l) : Holds s l := by
  induction h with
  | hyp a => exact hs _ a
  | @unit d l hd hl others ih =>
    rcases gs d hd with ⟨v,hv,yes⟩ | ⟨a,ha,b,hb,ne,ua,ub⟩
    · by_cases eq : v = l
      · exact eq ▸ yes
      · exact (clash_holds yes (ih v hv eq)).elim
    · by_cases eq : a = l
      · have hit := ih b hb (by simpa [← eq] using Ne.symm ne)
        simp [Holds,negLit,ub] at hit
      · have hit := ih a ha eq
        simp [Holds,negLit,ua] at hit

theorem rup_not_dead {s : Val} {G : Set C} (gs : ∀ c ∈ G, Safe s c) {c : C} (r : IsRUP G c) :
    ¬ (∀ l ∈ c, Holds s (negLit l)) := by
  intro dead
  obtain ⟨d,hd,forces⟩ := r
  have prem : ∀ l ∈ negLit '' (↑c : Set L), Holds s l := by
    rintro l ⟨v,hv,rfl⟩
    exact dead v hv
  rcases gs d hd with ⟨v,hv,yes⟩ | ⟨v,hv,_,_,_,uv,_⟩
  · exact clash_holds yes (safe_forces gs prem (forces v hv))
  · have hit := safe_forces gs prem (forces v hv)
    simp [Holds,negLit,uv] at hit

theorem single_of_not_safe {s : Val} {c : C} (ns : ¬ Safe s c) (nd : ¬ ∀ l ∈ c, Holds s (negLit l)) :
    Single s c := by
  classical
  push Not at nd
  obtain ⟨a,ha,hna⟩ := nd
  have noyes : ∀ l ∈ c, ¬ Holds s l := fun l hl yes => ns (Or.inl ⟨l,hl,yes⟩)
  have ua := unknown_of_neither (noyes a ha) hna
  refine ⟨a,ha,ua,?_⟩
  intro b hb ne
  by_contra nb
  exact ns (Or.inr ⟨a,ha,b,hb,Ne.symm ne,ua,unknown_of_neither (noyes b hb) nb⟩)

def Proper (c : C) : Prop := ∀ l∈c, negLit l∉c
def Dead (s : Val) (c : C) : Prop := ∀ l∈c, Holds s (negLit l)

theorem negneg (l : L) : negLit (negLit l)=l := by
  obtain ⟨v,b⟩ := l
  cases b <;> rfl

theorem capture {G : Set C} {c : C} (ok : Proper c) (bad : ¬ IsRUP G c) :
    ∃ s : Val, (∀ d∈G, Safe s d) ∧ Dead s c := by
  classical
  let A := negLit '' (↑c : Set L)
  let F := UPForces G A
  have fromAssum {l : L} (hl : F l) (hn : F (negLit l)) : l∈A := by
    cases hl with
    | hyp a => exact a
    | @unit d p hd hp other =>
      exfalso
      apply bad
      refine ⟨d,hd,?_⟩
      intro u hu
      by_cases e : u=l
      · subst u
        exact hn
      · exact other u hu e
  have noPair {l : L} (hl : F l) (hn : F (negLit l)) : False := by
    obtain ⟨a,ha,ra⟩ := fromAssum hl hn
    obtain ⟨b,hb,rb⟩ := fromAssum hn (by simpa only [negneg] using hl)
    have eq : b=l := by simpa only [negneg] using congrArg negLit rb
    exact ok a ha ((ra.trans eq.symm).symm ▸ hb)
  let s : Val := fun i => if F (i,true) then some true else if F (i,false) then some false else none
  have same (l : L) : Holds s l ↔ F l := by
    rcases l with ⟨v,b⟩
    have imp : F (v,true) → ¬ F (v,false) := fun x y => noPair x y
    cases b <;> by_cases ht : F (v,true) <;> by_cases hf : F (v,false) <;>
      simp_all [Holds,s]
  refine ⟨s,?_,?_⟩
  · intro d hd
    have live : ¬Dead s d := fun dead => bad ⟨d,hd,fun l hl => (same _).1 (dead l hl)⟩
    by_contra ns
    obtain ⟨l,hl,unknown,rest⟩ := single_of_not_safe ns live
    have h : Holds s l := (same l).2 (.unit hd hl (fun k hk ne => (same _).1 (rest k hk ne)))
    simp [Holds,unknown] at h
  · intro l hl
    exact (same _).2 (.hyp ⟨l,hl,rfl⟩)

def Ordered (s : Val) : List C → Prop
  | [] => True
  | c::cs => Ordered s cs ∧ ((∀ d∈cs, Safe s d) → ¬Dead s c)

theorem simulate {G : Set C} {cs} (h : IsRUPRun G cs) (s : Val)
    (base : ∀ c∈G, Safe s c) : Ordered s cs := by
  induction h with
  | nil => trivial
  | learn _ learn ih =>
    refine ⟨ih,fun old => rup_not_dead ?_ learn⟩
    rintro d (hd|hd)
    · exact base d hd
    · exact old d hd

theorem reconstruct (G : Set C) (cs : List C) (proper : ∀ c∈cs, Proper c)
    (test : ∀ s : Val,(∀ d∈G, Safe s d) → Ordered s cs) : IsRUPRun G cs := by
  induction cs with
  | nil => exact .nil
  | cons c cs ih =>
    refine .learn (ih (fun d hd => proper d (List.mem_cons_of_mem _ hd))
      (fun s base => (test s base).1)) ?_
    by_contra bad
    obtain ⟨s,all,dead⟩ := capture (proper c List.mem_cons_self) bad
    exact (test s (fun d hd => all d (Or.inl hd))).2 (fun d hd => all d (Or.inr hd)) dead

/-- A unique unassigned literal is exactly the obstruction to stability whenever a
    clause is physically learnable from the current database. -/
theorem single_not_safe {s : Val} {h : C} (single : Single s h) : ¬ Safe s h := by
  obtain ⟨a, ha, ua, rest⟩ := single
  rintro (⟨b,hb,yes⟩ | ⟨b,hb,c,hc,bc,ub,uc⟩)
  · by_cases eq : b=a
    · subst b
      simp [Holds,ua] at yes
    · exact clash_holds yes (rest b hb eq)
  · by_cases eq : b=a
    · have ne : c≠a := fun q => bc (eq.trans q.symm)
      have hit := rest c hc ne
      simp [Holds,negLit,uc] at hit
    · have hit := rest b hb eq
      simp [Holds,negLit,ub] at hit

/-- After one paid helper, any fixed list of proper entries is physically legal
    precisely when the helper is unit on every previously obstructing board.
    The fixed list can include further nonunit clauses and learned singletons in
    any chronological order. -/
theorem oneHelperAll {G : Set C} {h : C} (paid : IsRUP G h) {cs : List C}
    (proper : ∀ c∈cs, Proper c) :
    IsRUPRun (insert h G) cs ↔
      ∀ s : Val, (∀ c∈G, Safe s c) → ¬ Ordered s cs → Single s h := by
  constructor
  · intro run s db bad
    apply single_of_not_safe _ (rup_not_dead db paid)
    intro good
    apply bad
    apply simulate run s
    intro c hc
    rcases Set.mem_insert_iff.mp hc with eq | old
    · subst c
      exact good
    · exact db c old
  · intro covering
    apply reconstruct _ _ proper
    intro s db
    by_contra bad
    have small : ∀ c∈G, Safe s c := fun c hc => db c (Set.mem_insert_of_mem _ hc)
    exact single_not_safe (covering s small bad) (db h (Set.mem_insert _ _))


theorem paidUnit {G : Set C} {hs : List C} (paid : IsRUPRun G hs) (s : Val)
    (base : ∀ c∈G, Safe s c) :
    (∀ h∈hs, Safe s h) ∨ ∃ h∈hs, Single s h := by
  classical
  induction paid with
  | nil => exact Or.inl (by simp)
  | @learn hs h old learn ih =>
    rcases ih with all | ⟨v,hv,one⟩
    · by_cases good : Safe s h
      · exact Or.inl (fun x hx => (List.mem_cons.mp hx).elim (fun eq => eq.symm ▸ good) (all x))
      · have alive := rup_not_dead (fun c hc => Or.elim hc (base c) (all c)) learn
        exact Or.inr ⟨h,List.mem_cons_self,single_of_not_safe good alive⟩
    · exact Or.inr ⟨v,List.mem_cons_of_mem _ hv,one⟩

/-- Arbitrarily many paid and potentially dependent helpers give an exact covering
    formulation for the remaining chronological suffix. -/
theorem manyHelpersAll {G : Set C} {hs cs : List C} (paid : IsRUPRun G hs)
    (proper : ∀ c∈cs, Proper c) :
    IsRUPRun (G ∪ {c | c∈hs}) cs ↔
      ∀ s : Val, (∀ c∈G, Safe s c) → ¬ Ordered s cs → ∃ h∈hs, Single s h := by
  constructor
  · intro run s base bad
    rcases paidUnit paid s base with all | someUnit
    · exact (bad (simulate run s (fun c hc => Or.elim hc (base c) (all c)))).elim
    · exact someUnit
  · intro cover
    apply reconstruct _ _ proper
    intro s db
    by_contra bad
    obtain ⟨h,hh,one⟩ := cover s (fun c hc => db c (Or.inl hc)) bad
    exact single_not_safe one (db h (Or.inr hh))

theorem dbForces {G H : Set C} {A : Set L} (sub : G ⊆ H) {l : L}
    (proof : UPForces G A l) : UPForces H A l := by
  induction proof with
  | hyp h => exact .hyp h
  | unit hd hl prev ih => exact .unit (sub hd) hl ih

theorem dbRUP {G H : Set C} (sub : G⊆H) {c : C} (proof : IsRUP G c) : IsRUP H c := by
  obtain ⟨d,hd,old⟩ := proof
  exact ⟨d,sub hd,fun l hl => dbForces sub (old l hl)⟩

/-- Every physical run leaving an arbitrary bank must purchase an entry
    available to the bank before it leaves. This gives an order-free hitting
    constraint, valid even if the bank itself cannot be learned. -/
theorem firstOutside {G K : Set C} {cs : List C} (run : IsRUPRun G cs) :
    (∀ c∈cs, c∈K) ∨ ∃ c∈cs, c∉K ∧ IsRUP (G∪K) c := by
  classical
  induction run with
  | nil => exact Or.inl (by simp)
  | @learn cs c old learned ih =>
    rcases ih with all | ⟨v,hv,notin,available⟩
    · by_cases known : c∈K
      · exact Or.inl (fun x hx => (List.mem_cons.mp hx).elim (fun eq => eq.symm ▸ known) (all x))
      · apply Or.inr
        refine ⟨c,List.mem_cons_self,known,dbRUP ?_ learned⟩
        intro d hd
        exact Or.elim hd Or.inl (fun h => Or.inr (all d h))
    · exact Or.inr ⟨v,List.mem_cons_of_mem _ hv,notin,available⟩

def CrossesEveryCut (G : Set C) (bank : Finset C) (target : C) : Prop :=
  ∀ A : Finset C, A ⊆ bank → target∉A →
    ∃ c∈bank, c∉A ∧ IsRUP (G ∪ (A : Set C)) c

theorem runCrosses {G : Set C} {bank : Finset C} {target : C} {xs : List C}
    (run : IsRUPRun G xs) (endMem : target∈xs) (within : ∀ c∈xs,c∈bank) :
    CrossesEveryCut G bank target := by
  intro A sub absent
  rcases firstOutside (K := (A : Set C)) run with all|⟨c,m,new,step⟩
  · exact (absent (all target endMem)).elim
  · exact ⟨c,within c m,new,step⟩

theorem paidRunFromCuts {G : Set C} {bank : Finset C} {target : C}
    (cuts : CrossesEveryCut G bank target) :
    ∃ xs : List C, IsRUPRun G xs ∧ target∈xs ∧ xs.Nodup ∧
      xs.length≤bank.card ∧ ∀ c∈xs,c∈bank := by
  classical
  have fill : ∀ (fuel : Nat) (xs : List C), IsRUPRun G xs → xs.Nodup →
      (∀ c∈xs,c∈bank) → bank.card≤xs.length+fuel →
      ∃ ys : List C, IsRUPRun G ys ∧ target∈ys ∧ ys.Nodup ∧
        ys.length≤bank.card ∧ ∀ c∈ys,c∈bank := by
    intro fuel
    induction fuel with
    | zero =>
      intro xs valid unique within price
      have sub : xs.toFinset ⊆ bank := fun c hc => within c (List.mem_toFinset.mp hc)
      have size := Finset.card_le_card sub
      rw [List.toFinset_card_of_nodup unique] at size
      by_cases found : target∈xs
      · exact ⟨xs,valid,found,unique,size,within⟩
      obtain ⟨c,cb,fresh,_⟩ := cuts xs.toFinset sub (fun h=>found (List.mem_toFinset.mp h))
      have larger : insert c xs.toFinset ⊆ bank := Finset.insert_subset cb sub
      have too := Finset.card_le_card larger
      rw [Finset.card_insert_of_notMem fresh, List.toFinset_card_of_nodup unique] at too
      omega
    | succ fuel ih =>
      intro xs valid unique within price
      have sub : xs.toFinset ⊆ bank := fun c hc => within c (List.mem_toFinset.mp hc)
      by_cases found : target∈xs
      · have size := Finset.card_le_card sub
        rw [List.toFinset_card_of_nodup unique] at size
        exact ⟨xs,valid,found,unique,size,within⟩
      obtain ⟨c,cb,fresh,available⟩ := cuts xs.toFinset sub (fun h=>found (List.mem_toFinset.mp h))
      have nov : c∉xs := fun h => fresh (List.mem_toFinset.mpr h)
      have step : IsRUP (G ∪ {v | v∈xs}) c := dbRUP (by
        intro d hd
        exact hd.elim Or.inl (fun h => Or.inr (List.mem_toFinset.mp h))) available
      apply ih (c::xs) (.learn valid step) (List.nodup_cons.mpr ⟨nov,unique⟩)
      · intro v m
        rcases List.mem_cons.mp m with rfl|old
        · exact cb
        · exact within v old
      · simp only [List.length_cons]; omega
  exact fill bank.card [] .nil (by simp) (by simp) (by simp)

theorem physicalBudgetCuts (G : Set C) (target : C) (budget : Nat) :
    (∃ xs : List C, IsRUPRun G xs ∧ target∈xs ∧ xs.length≤budget) ↔
    ∃ bank : Finset C, bank.card≤budget ∧ CrossesEveryCut G bank target := by
  classical
  constructor
  · rintro ⟨xs,h,mem,cost⟩
    exact ⟨xs.toFinset,(List.toFinset_card_le xs).trans cost,
      runCrosses h mem (fun _ m => List.mem_toFinset.mpr m)⟩
  · rintro ⟨bank,price,test⟩
    obtain ⟨xs,valid,m,_,cost,_⟩ := paidRunFromCuts test
    exact ⟨xs,valid,m,cost.trans price⟩

theorem postedAsCut (budget : Nat) :
    (∃ xs : List C, IsRUPRun (PHP 6 5) xs ∧ (∅:C)∈xs ∧ xs.length≤budget) ↔
    ∃ bank : Finset C, bank.card≤budget ∧ CrossesEveryCut (PHP 6 5) bank ∅ :=
  physicalBudgetCuts _ _ _

/-- A family of raw-stable boards remains simultaneously safe until a purchased
clause unlocks one of them. That clause is not false on any member. -/
theorem unrestrictedFrontier {G : Set C} {xs : List C} (run : IsRUPRun G xs)
    (empty : (∅:C)∈xs) (W : Set Val) (existsBoard : W.Nonempty)
    (base : ∀ s∈W,∀ d∈G,Safe s d) :
    ∃ c∈xs, (∀ s∈W,¬Dead s c) ∧ ∃ s∈W,Single s c := by
  classical
  let K : Set C := {c | ∀ s∈W,Safe s c}
  rcases firstOutside (K:=K) run with all|⟨c,mem,fresh,rup⟩
  · obtain ⟨s,sw⟩ := existsBoard
    have fail : Safe s (∅:C) := all ∅ empty s sw
    have impossible : False := by simpa [Safe] using fail
    exact impossible.elim
  · have nd (s : Val) (sw : s∈W) : ¬Dead s c := by
      apply rup_not_dead _ rup
      rintro d (raw|preserved)
      · exact base s sw d raw
      · exact preserved s sw
    have notall : ¬∀ s∈W,Safe s c := fresh
    push_neg at notall
    obtain ⟨s,m,ns⟩ := notall
    exact ⟨c,mem,nd,s,m,single_of_not_safe ns (nd s m)⟩

def Eval (x : V → Bool) (c : C) : Prop := ∃ l ∈ c, x l.1 = l.2

theorem firstFailure {I : Type} [Fintype I] (legal : C → Prop) (sat : I → C → Prop)
    (F : Set C)
    (pair : ∀ i j, i ≠ j → ∃ s : Val, (∀ c∈F, Safe s c) ∧
      (∀ c, legal c → sat i c → sat j c → Safe s c) ∧
      (∀ c, legal c → ¬sat i c → ¬sat j c → Dead s c))
    {rs : List C} (ok : IsRUPRun F rs) (allowed : ∀ c ∈ rs, legal c)
    (Z : Finset I) (failed : ∀ i∈Z, ∃ c∈rs, ¬sat i c) : Z.card ≤ rs.length := by
  classical
  induction ok generalizing Z with
  | nil =>
    have : Z=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i h => by simpa using failed i h)
    simp [this]
  | @learn xs c history pay ih =>
    let R := Z.filter (fun i => ∀ d∈xs, sat i d)
    have sub : R ⊆ Z := Finset.filter_subset _ _
    have fresh (i : I) (hi : i∈R) : ¬sat i c := by
      obtain ⟨d,hd,miss⟩ := failed i (sub hi)
      rcases List.mem_cons.mp hd with rfl|old
      · exact miss
      · exact (miss ((Finset.mem_filter.mp hi).2 d old)).elim
    have one : R.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      by_contra ne
      obtain ⟨s,raw,both,dead⟩ := pair i j ne
      have safe : ∀ d∈F ∪ {q | q∈xs}, Safe s d := by
        rintro d (hd|hd)
        · exact raw d hd
        · exact both d (allowed d (List.mem_cons_of_mem _ hd))
            ((Finset.mem_filter.mp hi).2 d hd) ((Finset.mem_filter.mp hj).2 d hd)
      exact rup_not_dead safe pay (dead c (allowed c List.mem_cons_self) (fresh i hi) (fresh j hj))
    have prior : (Z \ R).card ≤ xs.length := by
      apply ih (fun d hd => allowed d (List.mem_cons_of_mem _ hd))
      intro i hi
      obtain ⟨inside,out⟩ := Finset.mem_sdiff.mp hi
      by_contra! all
      exact out (Finset.mem_filter.mpr ⟨inside,all⟩)
    have n := Finset.card_sdiff_add_card_eq_card sub
    simp only [List.length_cons]
    omega

def Agrees (s : Val) (T : Set V) (x y : V → Bool) :=
  ∀ v ∈ T, s v = if x v = y v then some (x v) else none

theorem safe_agree {s : Val} {T : Set V} {x y : V → Bool} (a : Agrees s T x y) (c : C)
    (inside : ∀ l∈c, l.1∈T) (hx : Eval x c) (hy : Eval y c) : Safe s c := by
  obtain ⟨l,hl,xl⟩ := hx
  obtain ⟨m,hm,ym⟩ := hy
  by_cases left : x l.1 = y l.1
  · exact Or.inl ⟨l,hl,by simpa only [Holds,a l.1 (inside l hl),if_pos left] using congrArg some xl⟩
  by_cases right : x m.1 = y m.1
  · exact Or.inl ⟨m,hm,by simpa [Holds,a m.1 (inside m hm),right,ym]⟩
  refine Or.inr ⟨l,hl,m,hm,?_,by simp [a l.1 (inside l hl),left],by simp [a m.1 (inside m hm),right]⟩
  rintro rfl
  exact left (xl.trans ym.symm)

theorem dead_agree {s : Val} {T : Set V} {x y : V → Bool} (a : Agrees s T x y) (c : C)
    (inside : ∀ l∈c, l.1∈T) (hx : ¬Eval x c) (hy : ¬Eval y c) : Dead s c := by
  intro l hl
  have X := fun h => hx ⟨l,hl,h⟩
  have Y := fun h => hy ⟨l,hl,h⟩
  have val := a l.1 (inside l hl)
  cases e : x l.1 <;> cases f : y l.1 <;> cases g : l.2 <;>
    simp_all [Holds,negLit]

theorem agreementLower {I : Type} [Fintype I] (T : Set V) (x : I → V → Bool)
    (compatible : ∀ i j, i ≠ j → ∃ s : Val, BaseSafe s ∧ Agrees s T (x i) (x j))
    {rs : List C} (run : IsRUPRun (PHP 6 5) rs) (empty : (∅:C)∈rs)
    (inside : ∀ c∈rs, ∀ l∈c, l.1∈T) : Fintype.card I ≤ rs.length := by
  classical
  rw [← Finset.card_univ]
  apply (firstFailure (fun c : C => ∀ l∈c, l.1∈T) (fun i => Eval (x i)) (PHP 6 5)
      (fun i j ne => by
        obtain ⟨s,raw,a⟩ := compatible i j ne
        exact ⟨s,raw,safe_agree a,dead_agree a⟩) run inside Finset.univ ?_)
  intro i _
  exact ⟨∅,empty,by simp [Eval]⟩

def RowRule (s : Val) : Prop := ∀ i : Fin 6, (∃ j : Fin 5, s (i,j)=some true) ∨
  ∃ j k : Fin 5, j≠k ∧ s (i,j)=none ∧ s (i,k)=none
def ColumnRule (s : Val) : Prop := ∀ (i k : Fin 6) (j : Fin 5), i≠k →
  s (i,j)=some true → s (k,j)=some false

theorem rowCriterion (s : Val) (i : Fin 6) :
    Safe s (Finset.univ.image (fun j : Fin 5 => ((i,j),true))) ↔
    (∃ j : Fin 5, s (i,j)=some true) ∨
    ∃ j k : Fin 5, j≠k ∧ s (i,j)=none ∧ s (i,k)=none := by
  constructor
  · rintro (⟨z,mem,yes⟩|⟨z,mz,w,mw,ne,az,aw⟩)
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp mem
      exact Or.inl ⟨j,yes⟩
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp mz
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp mw
      exact Or.inr ⟨j,k,fun e => ne (e ▸ rfl),az,aw⟩
  · rintro (⟨j,yes⟩|⟨j,k,ne,aj,ak⟩)
    · exact Or.inl ⟨_,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,yes⟩
    · refine Or.inr ⟨_,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,
        _,Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩,?_,aj,ak⟩
      intro eq
      exact ne (congrArg (fun z : L => z.1.2) eq)

theorem pairCriterion (s : Val) (a b : V) (ne : a≠b) :
    Safe s {(a,false),(b,false)} ↔
      (s a=some true → s b=some false) ∧ (s b=some true → s a=some false) := by
  have pattern : Safe s {(a,false),(b,false)} ↔
      s a=some false ∨ s b=some false ∨ (s a=none ∧ s b=none) := by
    simp [Safe,Holds,ne,Ne.symm ne]
    <;> tauto
  rw [pattern]
  cases p : s a with
  | none => cases q : s b with
            | none => simp
            | some x => cases x <;> simp
  | some v => cases q : s b with
              | none => cases v <;> simp
              | some x => cases v <;> cases x <;> simp

theorem boardCriterion (s : Val) : BaseSafe s ↔ RowRule s ∧ ColumnRule s := by
  constructor
  · intro guard
    constructor
    · intro i
      exact (rowCriterion s i).1 (guard _ (Or.inl ⟨i,rfl⟩))
    · intro i k j ne
      have diff : (i,j)≠(k,j) := fun e => ne (congrArg Prod.fst e)
      exact ((pairCriterion s _ _ diff).1 (guard _ (Or.inr ⟨i,k,j,ne,rfl⟩))).1
  · rintro ⟨rows,cols⟩ _ (⟨i,rfl⟩|⟨i,k,j,ne,rfl⟩)
    · exact (rowCriterion s i).2 (rows i)
    · refine (pairCriterion s _ _ ?_).2 ⟨cols i k j ne,cols k i j ne.symm⟩
      exact fun e => ne (congrArg Prod.fst e)

end PEqualNP.Outside.L_meta_9471.BoundedFamilies

open PEqualNP.ProofComplexity PEqualNP.Search
namespace PEqualNP.Outside.L_meta_9471.AgreementTable
abbrev V := Fin 6 × Fin 5
abbrev Val := V → Option Bool
def bit (mask : Nat) (v : V) := mask.testBit (5*v.1.val+v.2.val)
abbrev I := Fin 21
def allowed (v : V) := bit 570425343 v
def assign (i : I) (v : V) := bit (([17043521, 4726849, 8536129, 8915073, 16851073, 2375809, 16910593, 2625793, 4276481, 4459009, 8458753, 2236929, 8917026, 16916514, 4472866, 17040514, 1581186, 8437890, 4719874, 16814338, 1196290] : List Nat).getD i.val 0) v
private def on (i j : I) : Nat :=
  match i.val with
  | 0 => ([0, 65, 65, 1, 16777217, 262145, 16777217, 4097, 1, 262145, 4097, 1, 4096, 16777216, 262144, 17039360, 0, 0, 0, 16781312, 0] : List Nat).getD j.val 0
  | 1 => ([65, 0, 65, 524289, 8193, 1, 1, 524289, 4194305, 4194305, 1, 8193, 524288, 8192, 4194304, 0, 532480, 0, 4718592, 0, 0] : List Nat).getD j.val 0
  | 2 => ([65, 65, 0, 8388609, 1, 16385, 131073, 1, 16385, 1, 8388609, 131073, 8388608, 131072, 16384, 0, 0, 8404992, 0, 0, 147456] : List Nat).getD j.val 0
  | 3 => ([1, 524289, 8388609, 0, 129, 129, 2049, 524289, 1, 2049, 8388609, 1, 8912896, 0, 0, 128, 524416, 8388736, 524288, 0, 0] : List Nat).getD j.val 0
  | 4 => ([16777217, 8193, 1, 129, 0, 129, 16777217, 1, 65537, 1, 65537, 8193, 0, 16785408, 0, 16777344, 8320, 128, 0, 16777216, 0] : List Nat).getD j.val 0
  | 5 => ([262145, 1, 16385, 129, 129, 0, 1, 2097153, 16385, 262145, 1, 2097153, 0, 0, 278528, 262272, 128, 16512, 0, 0, 16384] : List Nat).getD j.val 0
  | 6 => ([16777217, 1, 131073, 2049, 16777217, 1, 0, 257, 257, 2049, 1, 131073, 0, 16908288, 0, 16777216, 0, 0, 256, 16777472, 131328] : List Nat).getD j.val 0
  | 7 => ([4097, 524289, 1, 524289, 1, 2097153, 257, 0, 257, 1, 4097, 2097153, 528384, 0, 0, 0, 524288, 0, 524544, 4352, 256] : List Nat).getD j.val 0
  | 8 => ([1, 4194305, 16385, 1, 65537, 16385, 257, 257, 0, 4194305, 65537, 1, 0, 0, 4210688, 0, 0, 16384, 4194560, 256, 16640] : List Nat).getD j.val 0
  | 9 => ([262145, 4194305, 1, 2049, 1, 262145, 2049, 1, 4194305, 0, 513, 513, 0, 0, 4456448, 262144, 0, 0, 4194304, 0, 0] : List Nat).getD j.val 0
  | 10 => ([4097, 1, 8388609, 8388609, 65537, 1, 1, 4097, 65537, 513, 0, 513, 8392704, 0, 0, 0, 0, 8388608, 0, 4096, 0] : List Nat).getD j.val 0
  | 11 => ([1, 8193, 131073, 1, 8193, 2097153, 131073, 2097153, 1, 513, 513, 0, 0, 139264, 0, 0, 8192, 0, 0, 0, 131072] : List Nat).getD j.val 0
  | 12 => ([4096, 524288, 8388608, 8912896, 0, 0, 0, 528384, 0, 0, 8392704, 0, 0, 34, 34, 2, 524290, 8388610, 524290, 4098, 2] : List Nat).getD j.val 0
  | 13 => ([16777216, 8192, 131072, 0, 16785408, 0, 16908288, 0, 0, 0, 0, 139264, 34, 0, 34, 16777218, 8194, 2, 2, 16777218, 131074] : List Nat).getD j.val 0
  | 14 => ([262144, 4194304, 16384, 0, 0, 278528, 0, 0, 4210688, 4456448, 0, 0, 34, 34, 0, 262146, 2, 16386, 4194306, 2, 16386] : List Nat).getD j.val 0
  | 15 => ([17039360, 0, 0, 128, 16777344, 262272, 16777216, 0, 0, 262144, 0, 0, 2, 16777218, 262146, 0, 130, 130, 1026, 16777218, 2] : List Nat).getD j.val 0
  | 16 => ([0, 532480, 0, 524416, 8320, 128, 0, 524288, 0, 0, 0, 8192, 524290, 8194, 2, 130, 0, 130, 524290, 2, 1048578] : List Nat).getD j.val 0
  | 17 => ([0, 0, 8404992, 8388736, 128, 16512, 0, 0, 16384, 0, 8388608, 0, 8388610, 2, 16386, 130, 130, 0, 2, 32770, 16386] : List Nat).getD j.val 0
  | 18 => ([0, 4718592, 0, 524288, 0, 0, 256, 524544, 4194560, 4194304, 0, 0, 524290, 2, 4194306, 1026, 524290, 2, 0, 258, 258] : List Nat).getD j.val 0
  | 19 => ([16781312, 0, 0, 0, 16777216, 0, 16777472, 4352, 256, 0, 4096, 0, 4098, 16777218, 2, 16777218, 2, 32770, 258, 0, 258] : List Nat).getD j.val 0
  | 20 => ([0, 0, 147456, 0, 0, 16384, 131328, 256, 16640, 0, 0, 131072, 2, 131074, 16386, 2, 1048578, 16386, 258, 258, 0] : List Nat).getD j.val 0
  | _ => 0
private def off (i j : I) : Nat :=
  match i.val with
  | 0 => ([0, 649318334, 645509054, 578021182, 586862398, 853258046, 586802878, 718532286, 582659774, 851174846, 712699326, 584699326, 678686620, 553242524, 817606556, 821816124, 551800636, 544943932, 548661948, 687566524, 552185532] : List Nat).getD j.val 0
  | 1 => ([649318334, 0, 657825726, 590862142, 850845502, 596877118, 582342334, 597151422, 733388478, 733205950, 590794174, 865459646, 557305756, 817225628, 699637660, 548657980, 833085244, 557260604, 699914940, 548884156, 564502204] : List Nat).getD j.val 0
  | 2 => ([645509054, 657825726, 0, 863352638, 578592574, 593084222, 712881854, 592817854, 591183550, 590984638, 863808958, 727555518, 829796252, 679321500, 557432732, 544848700, 560308028, 830291772, 557169340, 545074876, 695058108] : List Nat).getD j.val 0
  | 3 => ([578021182, 590862142, 863352638, 0, 712431486, 726906750, 645265022, 592963198, 590788222, 657716606, 863430014, 592827774, 829941596, 544593756, 557037404, 678687612, 694671228, 964114300, 557314684, 544695932, 560313980] : List Nat).getD j.val 0
  | 4 => ([586862398, 850845502, 578592574, 712431486, 0, 718970750, 586995326, 584502910, 650026622, 582669694, 645844350, 853335422, 544657244, 821878620, 549101404, 687528828, 954654588, 679354236, 548854396, 553537148, 552377980] : List Nat).getD j.val 0
  | 5 => ([853258046, 596877118, 593084222, 726906750, 718970750, 0, 584693374, 668184190, 597343870, 865842558, 593145214, 668573054, 559132508, 551133020, 832290652, 953924476, 700686204, 693845884, 563329660, 551235196, 566869628] : List Nat).getD j.val 0
  | 6 => ([586802878, 582342334, 712881854, 645265022, 586995326, 584693374, 0, 852879102, 851228414, 649721086, 578610430, 719181054, 544597724, 687724252, 549041884, 553251452, 551933564, 545076860, 817230588, 821913340, 955102972] : List Nat).getD j.val 0
  | 7 => ([718532286, 597151422, 592817854, 592963198, 584502910, 668184190, 852879102, 0, 865513214, 596894974, 727117054, 668323070, 693628636, 550883036, 563326684, 550759036, 566742652, 559361660, 832039676, 953642748, 835038972] : List Nat).getD j.val 0
  | 8 => ([582659774, 733388478, 591183550, 590788222, 650026622, 597343870, 851228414, 865513214, 0, 733656318, 658418942, 597466366, 557231836, 549232348, 700104412, 549108348, 564567676, 557727356, 968276732, 817770236, 833404668] : List Nat).getD j.val 0
  | 9 => ([851174846, 733205950, 590984638, 657716606, 582669694, 865842558, 649721086, 596894974, 733656318, 0, 591062526, 597284350, 557049308, 549049820, 968603100, 817623420, 564385148, 557528444, 699658492, 549151996, 564770044] : List Nat).getD j.val 0
  | 10 => ([712699326, 590794174, 863808958, 863430014, 645844350, 593145214, 578610430, 727117054, 658418942, 591062526, 0, 593284606, 964095452, 545050076, 557493724, 544926076, 560385404, 830352764, 557246716, 679374076, 560770300] : List Nat).getD j.val 0
  | 11 => ([584699326, 865459646, 727555518, 592827774, 853335422, 668573054, 719181054, 668323070, 597466366, 597284350, 593284606, 0, 559271388, 954064348, 563715548, 551147900, 835050876, 559750524, 563468540, 551374076, 701340924] : List Nat).getD j.val 0
  | 12 => ([678686620, 557305756, 829796252, 829941596, 544657244, 559132508, 544597724, 693628636, 557231836, 557049308, 964095452, 559271388, 0, 645255133, 657698781, 611576669, 627560285, 897003357, 624421597, 746024669, 627420893] : List Nat).getD j.val 0
  | 13 => ([553242524, 817225628, 679321500, 544593756, 821878620, 551133020, 687724252, 550883036, 549232348, 549049820, 545050076, 954064348, 645255133, 0, 649699293, 620354397, 887480157, 612179805, 615897821, 620580573, 753770205] : List Nat).getD j.val 0
  | 14 => ([817606556, 699637660, 557432732, 557037404, 549101404, 832290652, 549041884, 563326684, 700104412, 968603100, 557493724, 563715548, 657698781, 649699293, 0, 884718429, 631480157, 624639837, 766753501, 616247005, 631881437] : List Nat).getD j.val 0
  | 15 => ([821816124, 548657980, 544848700, 678687612, 687528828, 953924476, 553251452, 550759036, 549108348, 817623420, 544926076, 551147900, 611576669, 620354397, 884718429, 0, 753130365, 746273661, 649329277, 620456573, 619297405] : List Nat).getD j.val 0
  | 16 => ([551800636, 833085244, 560308028, 694671228, 954654588, 700686204, 551933564, 566742652, 564567676, 564385148, 560385404, 835050876, 627560285, 887480157, 631480157, 753130365, 0, 761732989, 631757437, 619138685, 669359741] : List Nat).getD j.val 0
  | 17 => ([544943932, 557260604, 830291772, 964114300, 679354236, 693845884, 545076860, 559361660, 557727356, 557528444, 830352764, 559750524, 897003357, 612179805, 624639837, 746273661, 761732989, 0, 624376445, 645869181, 627916413] : List Nat).getD j.val 0
  | 18 => ([548661948, 699914940, 557169340, 557314684, 548854396, 563329660, 817230588, 832039676, 968276732, 699658492, 557246716, 563468540, 624421597, 615897821, 766753501, 649329277, 631757437, 624376445, 0, 884435709, 900053757] : List Nat).getD j.val 0
  | 19 => ([687566524, 548884156, 545074876, 544695932, 553537148, 551235196, 821913340, 953642748, 817770236, 549151996, 679374076, 551374076, 746024669, 620580573, 616247005, 620456573, 619138685, 645869181, 884435709, 0, 887959293] : List Nat).getD j.val 0
  | 20 => ([552185532, 564502204, 695058108, 560313980, 552377980, 566869628, 955102972, 835038972, 833404668, 564770044, 560770300, 701340924, 627420893, 753770205, 631881437, 619297405, 669359741, 627916413, 900053757, 887959293, 0] : List Nat).getD j.val 0
  | _ => 0

def board (i j : I) (v : V) : Option Bool :=
  if bit (on i j) v then some true else if bit (off i j) v then some false else none
def certify (i j : I) := i≠j →
  (∀ r : Fin 6, (∃ h : Fin 5, board i j (r,h)=some true) ∨
     ∃ h k : Fin 5, h≠k ∧ board i j (r,h)=none ∧ board i j (r,k)=none) ∧
  (∀ r s : Fin 6, ∀ h : Fin 5, r≠s → board i j (r,h)=some true → board i j (s,h)=some false) ∧
  ∀ v : V, allowed v = true → board i j v = if assign i v=assign j v then some (assign i v) else none
instance (i j : I) : Decidable (certify i j) := by unfold certify; infer_instance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private theorem row0 : ∀ j : I, certify 0 j := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private theorem row1 : ∀ j : I, certify 1 j := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private theorem row2 : ∀ j : I, certify 2 j := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private theorem row3 : ∀ j : I, certify 3 j := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private theorem row4 : ∀ j : I, certify 4 j := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private theorem row5 : ∀ j : I, certify 5 j := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private theorem row6 : ∀ j : I, certify 6 j := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private theorem row7 : ∀ j : I, certify 7 j := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private theorem row8 : ∀ j : I, certify 8 j := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private theorem row9 : ∀ j : I, certify 9 j := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private theorem row10 : ∀ j : I, certify 10 j := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private theorem row11 : ∀ j : I, certify 11 j := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private theorem row12 : ∀ j : I, certify 12 j := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private theorem row13 : ∀ j : I, certify 13 j := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private theorem row14 : ∀ j : I, certify 14 j := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private theorem row15 : ∀ j : I, certify 15 j := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private theorem row16 : ∀ j : I, certify 16 j := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private theorem row17 : ∀ j : I, certify 17 j := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private theorem row18 : ∀ j : I, certify 18 j := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private theorem row19 : ∀ j : I, certify 19 j := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private theorem row20 : ∀ j : I, certify 20 j := by decide +kernel
theorem chart (i j : I) : certify i j := by
  fin_cases i
  · exact row0 j
  · exact row1 j
  · exact row2 j
  · exact row3 j
  · exact row4 j
  · exact row5 j
  · exact row6 j
  · exact row7 j
  · exact row8 j
  · exact row9 j
  · exact row10 j
  · exact row11 j
  · exact row12 j
  · exact row13 j
  · exact row14 j
  · exact row15 j
  · exact row16 j
  · exact row17 j
  · exact row18 j
  · exact row19 j
  · exact row20 j
end PEqualNP.Outside.L_meta_9471.AgreementTable

namespace PEqualNP.Outside.L_meta_9471.BoundedFamilies
open PEqualNP.Outside.L_meta_9471
theorem physical26 {rs : List C} (run : IsRUPRun (PHP 6 5) rs) (endClause : (∅ : C) ∈ rs)
    (inside : ∀ c∈rs, ∀ l∈c, AgreementTable.allowed l.1 = true) : 21 ≤ rs.length := by
  have pairs (i j : AgreementTable.I) (ne : i ≠ j) := (AgreementTable.chart i j) ne
  change Fintype.card AgreementTable.I ≤ rs.length
  apply agreementLower {v | AgreementTable.allowed v = true} AgreementTable.assign ?_ run endClause inside
  intro i j ne
  obtain ⟨r,h,a⟩ := pairs i j ne
  exact ⟨AgreementTable.board i j,(boardCriterion _).2 ⟨r,h⟩,a⟩
end PEqualNP.Outside.L_meta_9471.BoundedFamilies
