import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2280_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

abbrev Word (n : Nat) := Fin n → Bool

noncomputable def supp {n : Nat} (f : Word n → Bool) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => ∃ x, f x ≠ f (Function.update x i (!(x i))))

theorem mem_supp {n : Nat} (f : Word n → Bool) (i : Fin n) :
    i ∈ supp f ↔ ∃ x, f x ≠ f (Function.update x i (!(x i))) := by
  classical
  simp [supp]

theorem no_change {n : Nat} (f : Word n → Bool) {i : Fin n} (hi : i ∉ supp f)
    (x : Word n) (b : Bool) : f (Function.update x i b) = f x := by
  by_cases hb : b=x i
  · simp [hb]
  · have hB : b= !(x i) := by cases he : x i <;> cases b <;> simp_all
    rw [hB]
    by_contra hn
    exact hi ((mem_supp _ _).mpr ⟨x,Ne.symm hn⟩)

theorem agrees {n : Nat} (f : Word n → Bool) (x y : Word n)
    (h : ∀ i ∈ supp f, x i=y i) : f x=f y := by
  classical
  have aux (S : Finset (Fin n)) (hs : ∀ i∈S, i∉supp f) (x : Word n)
      (he : ∀ i, i∉S → x i=y i) : f x=f y := by
    induction S using Finset.induction_on generalizing x with
    | empty => exact congrArg f (funext fun i => he i (by simp))
    | insert a S ha ih =>
      let z := Function.update x a (y a)
      have hz : f z=f x := no_change f (hs a (Finset.mem_insert_self _ _)) x _
      rw [← hz]
      apply ih (fun i hi => hs i (Finset.mem_insert_of_mem hi)) z
      intro i hi
      by_cases hh : i=a
      · subst i; simp [z]
      · simp [z,Function.update_of_ne hh,he i (by simp [hh,hi])]
  exact aux (supp f)ᶜ (by simp) x (by simpa using h)

theorem supp_le {n : Nat} (f : Word n → Bool) (S : Finset (Fin n))
    (h : ∀ x y, (∀ i∈S, x i=y i) → f x=f y) : supp f ⊆ S := by
  intro i hi
  by_contra hn
  obtain ⟨x,hx⟩ := (mem_supp _ _).mp hi
  apply hx (h _ _ ?_)
  intro j hj
  have e : j≠i := fun h => hn (h ▸ hj)
  simp [Function.update_of_ne e]

theorem inc_mono {n : Nat} (f : Word n → Bool)
    (h : ∀ x i, f x=true → f (Function.update x i true)=true) : Monotone f := by
  classical
  intro x y hxy
  rw [Bool.le_iff_imp]
  intro hx
  have aux (S : Finset (Fin n)) (x : Word n) (hxy : x≤y)
      (he : ∀ i, i∉S → x i=y i) (hx : f x=true) : f y=true := by
    induction S using Finset.induction_on generalizing x with
    | empty =>
      have e : x=y := funext fun i => he i (by simp)
      simpa only [e] using hx
    | insert a S ha ih =>
      let z := Function.update x a (y a)
      have hzy : z≤y := by
        intro i
        by_cases hh : i=a
        · subst i; simp [z]
        · simpa only [z,Function.update_of_ne hh] using hxy i
      have hZ : f z=true := by
        cases hy : y a
        · have hX : x a=false := Bool.eq_false_iff.mpr (fun ht => by
            have h' := hxy a
            rw [ht,hy] at h'
            exact (by decide : ¬ (true : Bool) ≤ false) h')
          have he : y a=x a := hy.trans hX.symm
          simp [z,he,hx]
        · simpa [z,hy] using h x a hx
      apply ih z hzy _ hZ
      intro i hi
      by_cases hh : i=a
      · subst i; simp [z]
      · simp [z,Function.update_of_ne hh,he i (by simp [hh,hi])]
  exact aux Finset.univ x hxy (by simp) hx

theorem const_empty {n : Nat} (f : Word n → Bool) (h : ∀ x y, f x=f y) : supp f=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨x,hx⟩ := (mem_supp _ _).mp hi
  exact hx (h _ _)

theorem mono_antitone {n : Nat} (f : Word n → Bool) (hm : Monotone f) (ha : Antitone f) :
    supp f=∅ := by
  have eq (x : Word n) : f (fun _ => false)=f x := by
    have h : (fun _ : Fin n => false) ≤ x := fun i => Bool.false_le _
    exact le_antisymm (hm h) (ha h)
  exact const_empty f (fun x y => (eq x).symm.trans (eq y))

theorem unique_small {n : Nat} (f : Word n → Bool) (i : Fin n) (h : supp f={i})
    (hm : Monotone f) : f=fun x => x i := by
  classical
  have ha : ∀ x y : Word n, x i=y i → f x=f y := fun x y hh =>
    agrees f x y (fun j hj => by have e := Finset.mem_singleton.mp (h ▸ hj); simpa only [e] using hh)
  let a : Word n := fun _ => false
  let b : Word n := fun _ => true
  have hN : f a ≠ f b := by
    intro he
    have hh : ∀ x, f x=f a := by
      intro x
      cases hx : x i
      · exact ha x a hx
      · exact (ha x b hx).trans he.symm
    have C := const_empty f (fun x y => (hh x).trans (hh y).symm)
    simp [h] at C
  have hL : f a≤f b := hm (fun _ => Bool.false_le _)
  have hb : f a=false ∧ f b=true := by cases h₁ : f a <;> cases h₂ : f b <;> simp_all [Bool.le_iff_imp]
  funext x
  cases hx : x i
  · exact (ha x a hx).trans hb.1
  · exact (ha x b hx).trans hb.2

def op (b a c : Bool) : Bool := if b then a && c else a || c

theorem op_comm (b a c : Bool) : op b a c=op b c a := by
  cases b <;> simp [op,Bool.and_comm,Bool.or_comm]

theorem op_assoc (b a c d : Bool) : op b (op b a c) d=op b a (op b c d) := by
  cases b <;> simp [op,Bool.and_assoc,Bool.or_assoc]

theorem op_mono (b a a' c c' : Bool) : a≤a' → c≤c' → op b a c ≤ op b a' c' := by
  revert b a a' c c'
  decide +kernel

inductive Tree (n : Nat)
  | leaf (i : Fin n)
  | node (w : Nat) (b : Bool) (l r : Tree n)

def Tree.eval {n : Nat} : Tree n → Word n → Bool
  | .leaf i, x => x i
  | .node _ b l r, x => op b (l.eval x) (r.eval x)

def Tree.root {n : Nat} : Tree n → Nat
  | .leaf i => i.val
  | .node w _ _ _ => w

def Tree.vars {n : Nat} : Tree n → Finset (Fin n)
  | .leaf i => {i}
  | .node _ _ l r => l.vars ∪ r.vars

def Tree.tags {n : Nat} : Tree n → Finset Nat
  | .leaf i => {i.val}
  | .node w _ l r => insert w (l.tags ∪ r.tags)

def Tree.size {n : Nat} : Tree n → Nat
  | .leaf _ => 0
  | .node _ _ l r => l.size+r.size+1

def Tree.readOnce {n : Nat} : Tree n → Prop
  | .leaf _ => True
  | .node _ _ l r => l.readOnce ∧ r.readOnce ∧ Disjoint l.vars r.vars

theorem Tree.vars_ne {n : Nat} (T : Tree n) : T.vars.Nonempty := by
  induction T with
  | leaf i => exact ⟨i,by simp [vars]⟩
  | node w b l r ih _ =>
    obtain ⟨i,hi⟩ := ih
    exact ⟨i,Finset.mem_union_left _ hi⟩

theorem Tree.size_exact {n : Nat} (T : Tree n) (h : T.readOnce) : T.size+1=T.vars.card := by
  induction T with
  | leaf i => simp [size,vars]
  | node w b l r ih ih' =>
    obtain ⟨h₁,h₂,hD⟩ := h
    rw [size,vars,Finset.card_union_of_disjoint hD,← ih h₁,← ih' h₂]
    omega

theorem Tree.only {n : Nat} (T : Tree n) (x y : Word n) (h : ∀ i∈T.vars, x i=y i) :
    T.eval x=T.eval y := by
  induction T with
  | leaf i => exact h i (Finset.mem_singleton_self _)
  | node w b l r ih ih' =>
    simp only [eval,ih (fun i hi => h i (Finset.mem_union_left _ hi)),
      ih' (fun i hi => h i (Finset.mem_union_right _ hi))]

theorem Tree.monotone {n : Nat} (T : Tree n) : Monotone T.eval := by
  induction T with
  | leaf i => exact fun x y h => h i
  | node w b l r ih ih' => exact fun x y h => op_mono _ _ _ _ _ (ih h) (ih' h)

theorem Tree.eval_const {n : Nat} (T : Tree n) (b : Bool) : T.eval (fun _ => b)=b := by
  induction T with
  | leaf i => rfl
  | node w p l r ih ih' =>
    rw [Tree.eval,ih,ih']
    cases p <;> cases b <;> rfl

theorem Tree.var_tag {n : Nat} (T : Tree n) {i : Fin n} (h : i∈T.vars) : i.val∈T.tags := by
  induction T with
  | leaf j => have he := Finset.mem_singleton.mp h; simp [tags,he]
  | node w b l r ih ih' =>
    exact Finset.mem_insert_of_mem (Finset.mem_union.mp h |>.elim
      (fun h => Finset.mem_union_left _ (ih h)) (fun h => Finset.mem_union_right _ (ih' h)))

def paint {n : Nat} (S : Finset (Fin n)) : Word n := fun i => decide (i∈S)

theorem paint_true {n : Nat} (S : Finset (Fin n)) {i : Fin n} : paint S i=true ↔ i∈S := by
  simp [paint]

theorem paint_word {n : Nat} (x : Word n) : paint (Finset.univ.filter (fun i => x i=true))=x := by
  funext i
  cases h : x i <;> simp [paint,h]

theorem paint_erase {n : Nat} (S : Finset (Fin n)) (a : Fin n) :
    paint (S.erase a)=Function.update (paint S) a false := by
  funext i
  by_cases h : i=a
  · subst i; simp [paint]
  · simp [paint,Function.update_of_ne h,h]

def Minimal {n : Nat} (f : Word n → Bool) (S : Finset (Fin n)) : Prop :=
  f (paint S)=true ∧ ∀ a∈S, f (paint (S.erase a))=false

def Meets {n : Nat} (f : Word n → Bool) (i j : Fin n) : Prop :=
  i ≠ j ∧ ∃ x : Word n, x i=true ∧ x j=true ∧ f x=true ∧
    ∀ a : Fin n, x a=true → f (Function.update x a false)=false

theorem meets_set {n : Nat} (f : Word n → Bool) (i j : Fin n) :
    Meets f i j ↔ i ≠ j ∧ ∃ S : Finset (Fin n), i∈S ∧ j∈S ∧ Minimal f S := by
  constructor
  · rintro ⟨h, x, hi, hj, hf, hF⟩
    let S := Finset.univ.filter (fun i => x i=true)
    refine ⟨h,S,by simp [S,hi],by simp [S,hj],?_⟩
    refine ⟨by simpa only [S,paint_word] using hf,fun a ha => ?_⟩
    rw [paint_erase,show paint S=x from paint_word x]
    exact hF a (Finset.mem_filter.mp ha).2
  · rintro ⟨h,S,hi,hj,hf,hF⟩
    exact ⟨h,paint S,(paint_true S).mpr hi,(paint_true S).mpr hj,hf,fun a ha =>
      paint_erase S a ▸ hF a ((paint_true S).mp ha)⟩

theorem min_subset {n : Nat} (T : Tree n) (S : Finset (Fin n)) (hM : Minimal T.eval S) :
    S ⊆ T.vars := by
  intro i hi
  by_contra hn
  have h := T.only (paint S) (paint (S.erase i)) (fun j hj => by
    have ne : j≠i := fun h => hn (h ▸ hj)
    simp [paint,Finset.mem_erase,ne])
  rw [hM.1,hM.2 i hi] at h
  contradiction

theorem eval_restrict {n : Nat} (T : Tree n) (S : Finset (Fin n)) :
    T.eval (paint S)=T.eval (paint (S∩T.vars)) :=
  T.only _ _ (fun i hi => by simp [paint,hi])

theorem eval_zero {n : Nat} (T : Tree n) (S : Finset (Fin n)) (hD : Disjoint S T.vars) :
    T.eval (paint S)=false := by
  rw [eval_restrict T S,Finset.disjoint_iff_inter_eq_empty.mp hD,
    show (paint (∅ : Finset (Fin n)))=(fun _ => false) from by funext i; simp [paint],T.eval_const]

theorem min_nonempty {n : Nat} (T : Tree n) (S : Finset (Fin n)) (h : Minimal T.eval S) :
    S.Nonempty := by
  by_contra hn
  have h0 := eval_zero T S (by simp [Finset.not_nonempty_iff_eq_empty.mp hn])
  rw [h.1] at h0
  contradiction

def Cross {n : Nat} (A B : Finset (Fin n)) (i j : Fin n) : Prop :=
  (i∈A ∧ j∈B) ∨ (i∈B ∧ j∈A)

theorem cross_comm {n : Nat} (A B : Finset (Fin n)) (i j : Fin n) :
    Cross A B i j ↔ Cross B A i j := by
  simp [Cross,or_comm]

theorem cross_union {n : Nat} (A B C : Finset (Fin n)) (i j : Fin n) :
    Cross (A∪B) C i j ↔ Cross A C i j ∨ Cross B C i j := by
  simp only [Cross,Finset.mem_union]
  tauto

theorem erase_irrelevant {n : Nat} (T : Tree n) (S : Finset (Fin n)) {a : Fin n} (h : a∉T.vars) :
    T.eval (paint (S.erase a))=T.eval (paint S) :=
  T.only _ _ (fun i hi => by
    have e : i≠a := fun e => h (e ▸ hi)
    simp [paint,e])

theorem erase_part {n : Nat} (S V : Finset (Fin n)) (a : Fin n) :
    (S.erase a)∩V=(S∩V).erase a := by
  ext i
  simp [and_left_comm,and_assoc]

theorem union_restrict {n : Nat} (T : Tree n) (S U : Finset (Fin n)) (h : Disjoint T.vars U) :
    T.eval (paint (S∪U))=T.eval (paint S) :=
  T.only _ _ (fun i hi => by
    have hU : i∉U := fun hU => Finset.disjoint_left.mp h hi hU
    simp [paint,hU])

theorem union_erase_restrict {n : Nat} (T : Tree n) (S U : Finset (Fin n)) (a : Fin n)
    (h : Disjoint T.vars U) :
    T.eval (paint ((S∪U).erase a))=T.eval (paint (S.erase a)) :=
  T.only _ _ (fun i hi => by
    have hU : i∉U := fun hU => Finset.disjoint_left.mp h hi hU
    simp [paint,hU])

theorem minimal_and {n : Nat} (u : Nat) (l r : Tree n) (h : Disjoint l.vars r.vars)
    (S : Finset (Fin n)) :
    Minimal (Tree.node u true l r).eval S ↔
      ∃ L R, S=L∪R ∧ Minimal l.eval L ∧ Minimal r.eval R := by
  constructor
  · intro hM
    let L := S∩l.vars
    let R := S∩r.vars
    have hSub : S ⊆ l.vars∪r.vars := min_subset _ S hM
    have e : S=L∪R := by
      ext i
      simp only [L,R,Finset.mem_union,Finset.mem_inter]
      constructor
      · intro hi
        have hh := Finset.mem_union.mp (hSub hi)
        tauto
      · tauto
    have hSat : (l.eval (paint S) && r.eval (paint S))=true := hM.1
    obtain ⟨hL,hR⟩ := Bool.and_eq_true_iff.mp hSat
    refine ⟨L,R,e,⟨?_,?_⟩,⟨?_,?_⟩⟩
    · simpa only [L,← eval_restrict] using hL
    · intro a ha
      have hs := Finset.mem_inter.mp ha
      have hbad : (l.eval (paint (S.erase a)) && r.eval (paint (S.erase a)))=false := hM.2 a hs.1
      have hr : a∉r.vars := fun hr => Finset.disjoint_left.mp h hs.2 hr
      rw [erase_irrelevant r S hr,hR,Bool.and_true,eval_restrict l _,erase_part] at hbad
      exact hbad
    · simpa only [R,← eval_restrict] using hR
    · intro a ha
      have hs := Finset.mem_inter.mp ha
      have hbad : (l.eval (paint (S.erase a)) && r.eval (paint (S.erase a)))=false := hM.2 a hs.1
      have hl : a∉l.vars := fun hl => Finset.disjoint_left.mp h hl hs.2
      rw [erase_irrelevant l S hl,hL,Bool.true_and,eval_restrict r _,erase_part] at hbad
      exact hbad
  · rintro ⟨L,R,rfl,hL,hR⟩
    have ld : Disjoint l.vars R := h.mono_right (min_subset r R hR)
    have rd : Disjoint r.vars L := h.symm.mono_right (min_subset l L hL)
    constructor
    · change (l.eval (paint (L∪R)) && r.eval (paint (L∪R)))=true
      rw [union_restrict l L R ld,Finset.union_comm,union_restrict r R L rd,hL.1,hR.1]
      rfl
    · intro a ha
      change (l.eval (paint ((L∪R).erase a)) && r.eval (paint ((L∪R).erase a)))=false
      rcases Finset.mem_union.mp ha with he|he
      · rw [union_erase_restrict l L R a ld,hL.2 a he]
        rfl
      · rw [Finset.union_comm,union_erase_restrict r R L a rd,hR.2 a he]
        simp

theorem minimal_or {n : Nat} (u : Nat) (l r : Tree n) (h : Disjoint l.vars r.vars)
    (S : Finset (Fin n)) :
    Minimal (Tree.node u false l r).eval S ↔ Minimal l.eval S ∨ Minimal r.eval S := by
  constructor
  · intro hM
    have hSat : (l.eval (paint S) || r.eval (paint S))=true := hM.1
    rw [Bool.or_eq_true] at hSat
    rcases hSat with hL|hR
    · refine Or.inl ⟨hL,fun a ha => ?_⟩
      have hb : (l.eval (paint (S.erase a)) || r.eval (paint (S.erase a)))=false := hM.2 a ha
      cases he : l.eval (paint (S.erase a)) <;> simp_all
    · refine Or.inr ⟨hR,fun a ha => ?_⟩
      have hb : (l.eval (paint (S.erase a)) || r.eval (paint (S.erase a)))=false := hM.2 a ha
      cases he : r.eval (paint (S.erase a)) <;> simp_all
  · intro hM
    rcases hM with hL|hR
    · have hd : Disjoint S r.vars := h.mono_left (min_subset l S hL)
      refine ⟨by change (l.eval (paint S) || r.eval (paint S))=true; rw [hL.1]; rfl,fun a ha => ?_⟩
      change (l.eval (paint (S.erase a)) || r.eval (paint (S.erase a)))=false
      rw [hL.2 a ha,eval_zero r _ (hd.mono_left (Finset.erase_subset a S))]
      rfl
    · have hd : Disjoint S l.vars := h.symm.mono_left (min_subset r S hR)
      refine ⟨by change (l.eval (paint S) || r.eval (paint S))=true; simp [hR.1],fun a ha => ?_⟩
      change (l.eval (paint (S.erase a)) || r.eval (paint (S.erase a)))=false
      rw [hR.2 a ha,eval_zero l _ (hd.mono_left (Finset.erase_subset a S))]
      rfl

theorem min_with {n : Nat} (T : Tree n) (h : T.readOnce) {i : Fin n} (hi : i∈T.vars) :
    ∃ S, i∈S ∧ Minimal T.eval S := by
  induction T generalizing i with
  | leaf j =>
    have e : i=j := Finset.mem_singleton.mp hi
    subst i
    refine ⟨{j},Finset.mem_singleton_self _,by simp [Minimal,Tree.eval,paint]⟩
  | node u b l r ih ih' =>
    obtain ⟨hl,hr,hd⟩ := h
    rcases Finset.mem_union.mp hi with hI|hJ
    · obtain ⟨S,hSi,hS⟩ := ih hl hI
      cases b
      · exact ⟨S,hSi,(minimal_or u l r hd S).mpr (Or.inl hS)⟩
      · obtain ⟨j,hj⟩ := r.vars_ne
        obtain ⟨R,_,hR⟩ := ih' hr hj
        exact ⟨S∪R,Finset.mem_union_left _ hSi,(minimal_and u l r hd _).mpr ⟨S,R,rfl,hS,hR⟩⟩
    · obtain ⟨S,hSi,hS⟩ := ih' hr hJ
      cases b
      · exact ⟨S,hSi,(minimal_or u l r hd S).mpr (Or.inr hS)⟩
      · obtain ⟨j,hj⟩ := l.vars_ne
        obtain ⟨L,_,hL⟩ := ih hl hj
        exact ⟨L∪S,Finset.mem_union_right _ hSi,(minimal_and u l r hd _).mpr ⟨L,S,rfl,hL,hS⟩⟩

theorem tree_support {n : Nat} (T : Tree n) (h : T.readOnce) : supp T.eval=T.vars := by
  apply Finset.Subset.antisymm (supp_le T.eval T.vars T.only)
  intro i hi
  obtain ⟨S,hI,hS⟩ := min_with T h hi
  apply (mem_supp _ _).mpr
  refine ⟨paint S,?_⟩
  rw [(paint_true S).mpr hI,Bool.not_true,← paint_erase,hS.1,hS.2 i hI]
  decide

def Links {n : Nat} (i j : Fin n) : Tree n → Prop
  | .leaf _ => False
  | .node _ b l r => Links i j l ∨ Links i j r ∨ (b=true ∧ Cross l.vars r.vars i j)

theorem links_inside {n : Nat} (T : Tree n) {i j : Fin n} (h : Links i j T) : i∈T.vars ∧ j∈T.vars := by
  induction T with
  | leaf i => exact (False.elim h)
  | node u b l r ih ih' =>
    rcases h with h|h|⟨_,h|h⟩
    · exact ⟨Finset.mem_union_left _ (ih h).1,Finset.mem_union_left _ (ih h).2⟩
    · exact ⟨Finset.mem_union_right _ (ih' h).1,Finset.mem_union_right _ (ih' h).2⟩
    · exact ⟨Finset.mem_union_left _ h.1,Finset.mem_union_right _ h.2⟩
    · exact ⟨Finset.mem_union_right _ h.1,Finset.mem_union_left _ h.2⟩

theorem links_meets {n : Nat} (T : Tree n) (h : T.readOnce) (i j : Fin n) : Links i j T ↔ Meets T.eval i j := by
  rw [meets_set]
  induction T with
  | leaf a =>
    constructor
    · exact False.elim
    · rintro ⟨hne,S,hi,hj,hS⟩
      have h := min_subset (Tree.leaf a) S hS
      exact hne ((Finset.mem_singleton.mp (h hi)).trans (Finset.mem_singleton.mp (h hj)).symm)
  | node u b l r ih ih' =>
    obtain ⟨hl,hr,hd⟩ := h
    cases b
    · simp only [Links,Bool.false_eq_true,false_and,or_false,ih hl,ih' hr,minimal_or _ _ _ hd]
      constructor
      · rintro (⟨hne,S,hi,hj,hS⟩|⟨hne,S,hi,hj,hS⟩)
        · exact ⟨hne,S,hi,hj,Or.inl hS⟩
        · exact ⟨hne,S,hi,hj,Or.inr hS⟩
      · rintro ⟨hne,S,hi,hj,h|h⟩
        · exact Or.inl ⟨hne,S,hi,hj,h⟩
        · exact Or.inr ⟨hne,S,hi,hj,h⟩
    · simp only [Links,eq_self_iff_true,true_and,ih hl,ih' hr,minimal_and _ _ _ hd]
      constructor
      · rintro (⟨hne,S,hi,hj,hS⟩|⟨hne,S,hi,hj,hS⟩|h)
        · obtain ⟨a,ha⟩ := r.vars_ne
          obtain ⟨R,_,hR⟩ := min_with r hr ha
          exact ⟨hne,S∪R,Finset.mem_union_left _ hi,Finset.mem_union_left _ hj,S,R,rfl,hS,hR⟩
        · obtain ⟨a,ha⟩ := l.vars_ne
          obtain ⟨L,_,hL⟩ := min_with l hl ha
          exact ⟨hne,L∪S,Finset.mem_union_right _ hi,Finset.mem_union_right _ hj,L,S,rfl,hL,hS⟩
        · rcases h with ⟨hI,hJ⟩|⟨hI,hJ⟩
          · obtain ⟨L,hi,hL⟩ := min_with l hl hI
            obtain ⟨R,hj,hR⟩ := min_with r hr hJ
            exact ⟨fun e => Finset.disjoint_left.mp hd (e ▸ hI) hJ,L∪R,
              Finset.mem_union_left _ hi,Finset.mem_union_right _ hj,L,R,rfl,hL,hR⟩
          · obtain ⟨L,hj,hL⟩ := min_with l hl hJ
            obtain ⟨R,hi,hR⟩ := min_with r hr hI
            exact ⟨fun e => Finset.disjoint_left.mp hd hJ (e ▸ hI),L∪R,
              Finset.mem_union_right _ hi,Finset.mem_union_left _ hj,L,R,rfl,hL,hR⟩
      · rintro ⟨hne,S,hi,hj,L,R,rfl,hL,hR⟩
        rcases Finset.mem_union.mp hi with hI|hI <;> rcases Finset.mem_union.mp hj with hJ|hJ
        · exact Or.inl ⟨hne,L,hI,hJ,hL⟩
        · exact Or.inr (Or.inr (Or.inl ⟨min_subset l L hL hI,min_subset r R hR hJ⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨min_subset r R hR hI,min_subset l L hL hJ⟩))
        · exact Or.inr (Or.inl ⟨hne,R,hI,hJ,hR⟩)

def ins {n : Nat} (x : Word n) : List Bool := List.ofFn x ++ [false,true]

theorem ins_len {n : Nat} (x : Word n) : (ins x).length=n+2 := by simp [ins]

def feed (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]

def exec (G : List Gate) (w : List Bool) : List Bool := (Circuit.mk G 0).wires w

theorem exec_cons (g : Gate) (G : List Gate) (w : List Bool) :
    exec (g::G) w = exec G (feed w g) := rfl

theorem exec_app (G H : List Gate) (w : List Bool) : exec (G++H) w=exec H (exec G w) := by
  simp [exec,Circuit.wires,List.foldl_append]

theorem exec_len (G : List Gate) (w : List Bool) : (exec G w).length=w.length+G.length := by
  induction G generalizing w with
  | nil => simp [exec,Circuit.wires]
  | cons a G ih => rw [exec_cons,ih]; simp [feed]; omega

theorem exec_keep (G : List Gate) (w : List Bool) (i : Nat) (hi : i<w.length) :
    (exec G w).getD i false=w.getD i false := by
  induction G generalizing w with
  | nil => rfl
  | cons a G ih =>
    rw [exec_cons,ih _ (by simp [feed]; omega)]
    exact List.getD_append _ _ _ _ hi

theorem exec_new (G : List Gate) (w : List Bool) (g : Gate) :
    (exec (G++[g]) w).getD (w.length+G.length) false =
      g.op.eval (g.inputs.map (fun i => (exec G w).getD i false)) := by
  rw [exec_app,← exec_len]
  simp [exec,Circuit.wires]

def val {n : Nat} (G : List Gate) (i : Nat) (x : Word n) : Bool :=
  (exec G (ins x)).getD i false

theorem val_keep {n : Nat} (G H : List Gate) (i : Nat) (hi : i<n+2+G.length) (x : Word n) :
    val (G++H) i x=val G i x := by
  unfold val
  rw [exec_app,exec_keep _ _ _ (by simpa only [exec_len,ins_len] using hi)]

theorem val_input {n : Nat} (G : List Gate) (i : Fin n) (x : Word n) : val G i.val x=x i := by
  rw [val,exec_keep _ _ _ (by rw [ins_len]; have := i.isLt; omega)]
  rw [ins,List.getD_append _ _ _ _ (by simpa using i.isLt)]
  simp [List.getD_eq_getElem?_getD,i.isLt]

theorem raw_agrees {n : Nat} {x y : Word n} (i : Nat)
    (h : ∀ j : Fin n, j.val=i → x j=y j) :
    (ins x).getD i false=(ins y).getD i false := by
  by_cases hi : i < n
  · exact (val_input [] ⟨i,hi⟩ x).trans ((h ⟨i,hi⟩ rfl).trans (val_input [] ⟨i,hi⟩ y).symm)
  · rw [ins,ins,List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt hi),
      List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt hi)]
    simp

def Allowed (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2

def Good (n : Nat) (G : List Gate) : Prop :=
  FanInTwo (Circuit.mk G 0) ∧ ReadsBack n (Circuit.mk G 0)

theorem good_left {n : Nat} {G H : List Gate} (h : Good n (G++H)) : Good n G := by
  constructor
  · exact fun g hg => h.1 g (List.mem_append_left _ hg)
  · intro j hj i hi
    change j < G.length at hj
    apply h.2 j (by change j < (G++H).length; simp only [List.length_append]; omega) i
    unfold gateAt at hi ⊢
    change i∈((G++H).getD j ⟨.or,[]⟩).inputs
    rw [List.getD_append _ _ _ _ hj]
    exact hi

theorem good_last {n : Nat} {G : List Gate} {g : Gate} (h : Good n (G++[g])) :
    ∀ i∈g.inputs, i<n+G.length := by
  intro i hi
  apply h.2 G.length (by simp) i
  change i∈((G++[g]).getD G.length ⟨.or,[]⟩).inputs
  simpa

def reads (g : Gate) : List Nat :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def binary (g : Gate) : Prop :=
  g.inputs.length=2 ∧ (g.op=.and ∨ g.op=.or)

theorem read_card (g : Gate) (h : Allowed g) [Decidable (binary g)] :
    (reads g).toFinset.card ≤ (if binary g then 2 else 1) := by
  classical
  have hop : g.op=.and ∨ g.op=.or ∨ g.op=.not := by simpa using h.1
  have hLen : g.inputs.length≤2 := h.2
  have hl := List.toFinset_card_le (l := reads g)
  unfold binary
  rcases hop with he|he|he
  · have hr : reads g=g.inputs := by simp [reads,he]
    rw [hr] at hl ⊢
    by_cases hn : g.inputs.length=2
    · simpa [he,hn] using hl
    · simp only [hn,false_and,ite_false]
      omega
  · have hr : reads g=g.inputs := by simp [reads,he]
    rw [hr] at hl ⊢
    by_cases hn : g.inputs.length=2
    · simpa [he,hn] using hl
    · simp only [hn,false_and,ite_false]
      omega
  · have hr : reads g=g.inputs.take 1 := by simp [reads,he]
    rw [hr,List.length_take] at hl
    rw [hr]
    simpa [he] using hl.trans (min_le_left _ _)

theorem read_eval (g : Gate) (w w' : List Bool)
    (h : ∀ i∈(reads g).toFinset, w.getD i false=w'.getD i false) :
    g.op.eval (g.inputs.map (fun i => w.getD i false)) =
      g.op.eval (g.inputs.map (fun i => w'.getD i false)) := by
  cases hop : g.op with
  | not =>
    simp only [GateOp.eval]
    cases hl : g.inputs with
    | nil => simp
    | cons a t =>
      have ha := h a (by simp [reads,hop,hl])
      simpa [hl] using congrArg Bool.not ha
  | and | or | maj | mod =>
    have he : g.inputs.map (fun i => w.getD i false) = g.inputs.map (fun i => w'.getD i false) := by
      apply List.map_congr_left
      intro i hi
      exact h i (by simpa [reads,hop] using hi)
    rw [he]

def demand (g : Gate) (n : Nat) (S : Finset Nat) : Finset Nat :=
  if n∈S then S.erase n ∪ (reads g).toFinset else S

theorem demand_size (g : Gate) (n : Nat) (S : Finset Nat) (h : Allowed g) :
    (demand g n S).card ≤ S.card+1 := by
  classical
  by_cases hs : n∈S
  · have hc := Finset.card_erase_add_one hs
    have hb := read_card g h
    rw [demand,if_pos hs]
    refine (Finset.card_union_le _ _).trans ?_
    split at hb <;> omega
  · simp [demand,hs]

theorem demand_eq (g : Gate) (n : Nat) (S : Finset Nat) (hg : Allowed g)
    (h : (demand g n S).card=S.card+1) :
    ∃ a b : Nat, n∈S ∧ a≠b ∧ Disjoint (S.erase n) ({a,b} : Finset Nat) ∧
      g.inputs=[a,b] ∧ (g.op=.and ∨ g.op=.or) ∧ demand g n S=(S.erase n)∪{a,b} := by
  classical
  have hn : n∈S := by
    by_contra hn
    simp [demand,hn] at h
  have he := Finset.card_erase_add_one hn
  have hf : S.card+1 ≤ (S.erase n).card+(reads g).toFinset.card := by
    rw [← h,demand,if_pos hn]
    exact Finset.card_union_le _ _
  have hc := read_card g hg
  have hB : binary g := by
    by_contra hh
    simp [hh] at hc
    omega
  obtain ⟨hL,ho⟩ := hB
  obtain ⟨a,b,hAB⟩ := List.length_eq_two.mp hL
  have hrs : (reads g).toFinset = {a,b} := by
    rcases ho with ho|ho <;> simp [reads,ho,hAB]
  have hd : demand g n S = S.erase n ∪ {a,b} := by simp [demand,hn,hrs]
  have hab : a≠b := by
    intro hab
    subst b
    rw [hrs] at hf
    simp at hf
    omega
  have hCard : ({a,b} : Finset Nat).card=2 := by simp [hab]
  have hs : ((S.erase n)∪{a,b}).card=(S.erase n).card+({a,b} : Finset Nat).card := by
    rw [← hd,h,hCard]
    omega
  exact ⟨a,b,hn,hab,Finset.card_union_eq_card_add_card.mp hs,hAB,ho,hd⟩

theorem demand_correct (g : Gate) (n : Nat) (S : Finset Nat) (w w' : List Bool)
    (hw : w.length=n) (hw' : w'.length=n)
    (h : ∀ i∈demand g n S, w.getD i false=w'.getD i false) :
    ∀ i∈S, (feed w g).getD i false=(feed w' g).getD i false := by
  intro i hi
  by_cases he : i=n
  · subst i
    have H : ∀ j∈(reads g).toFinset, w.getD j false=w'.getD j false := by
      intro j hj
      apply h
      rw [demand,if_pos hi]
      exact Finset.mem_union_right _ hj
    unfold feed
    rw [List.getD_append_right _ _ _ _ (by omega),List.getD_append_right _ _ _ _ (by omega),
      hw,hw',Nat.sub_self]
    exact read_eval g w w' H
  · by_cases hlt : i<n
    · unfold feed
      rw [List.getD_append _ _ _ _ (by omega),List.getD_append _ _ _ _ (by omega)]
      apply h
      by_cases hn : n∈S
      · rw [demand,if_pos hn]
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨he,hi⟩)
      · rwa [demand,if_neg hn]
    · unfold feed
      rw [List.getD_eq_default _ _ (by simp [hw]; omega),List.getD_eq_default _ _ (by simp [hw']; omega)]

def trace : List Gate → Nat → Finset Nat → Finset Nat
  | [],_,S => S
  | g::G,n,S => demand g n (trace G (n+1) S)

theorem trace_size (G : List Gate) (n : Nat) (S : Finset Nat) (h : ∀ g∈G, Allowed g) :
    (trace G n S).card ≤ S.card+G.length := by
  induction G generalizing n with
  | nil => simp [trace]
  | cons a G ih =>
    have hd := demand_size a n (trace G (n+1) S) (h a List.mem_cons_self)
    have hr := ih (n+1) (fun g hg => h g (List.mem_cons_of_mem _ hg))
    simp only [trace,List.length_cons]
    omega

theorem trace_snoc (G : List Gate) (g : Gate) (n : Nat) (S : Finset Nat) :
    trace (G++[g]) n S=trace G n (demand g (n+G.length) S) := by
  induction G generalizing n with
  | nil => simp [trace]
  | cons a G ih =>
    simp only [List.cons_append,trace,ih,List.length_cons]
    rw [show n+1+G.length=n+(G.length+1) by omega]

theorem trace_correct (G : List Gate) (n : Nat) (S : Finset Nat) (w w' : List Bool)
    (hw : w.length=n) (hw' : w'.length=n)
    (h : ∀ i∈trace G n S, w.getD i false=w'.getD i false) :
    ∀ i∈S, (exec G w).getD i false=(exec G w').getD i false := by
  induction G generalizing n w w' with
  | nil => exact h
  | cons g G ih =>
    intro i hi
    rw [exec_cons,exec_cons]
    apply ih (n+1) _ _ (by simp [feed,hw]) (by simp [feed,hw']) _ i hi
    exact demand_correct g n _ _ _ hw hw' h

def rawSet {n : Nat} (S : Finset (Fin n)) : Finset Nat := S.map Fin.valEmbedding

theorem needed {n : Nat} (G : List Gate) (u : Nat) (f : Word n → Bool) (h : ∀ x, val G u x=f x) :
    rawSet (supp f) ⊆ trace G (n+2) {u} := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
  by_contra hn
  obtain ⟨x,hx⟩ := (mem_supp _ _).mp hi
  let y := Function.update x i (!(x i))
  have he : ∀ q∈trace G (n+2) {u}, (ins x).getD q false=(ins y).getD q false := by
    intro q hq
    apply raw_agrees q
    intro a ha
    have ha' : a≠i := fun h => hn (by simpa [← ha,h] using hq)
    simp [y,Function.update_of_ne ha']
  have ht := trace_correct G (n+2) {u} (ins x) (ins y) (ins_len x) (ins_len y) he u (Finset.mem_singleton_self _)
  change val G u x=val G u y at ht
  exact hx ((h x).symm.trans (ht.trans (h y)))

def Interp {n : Nat} (G : List Gate) (T : Tree n) : Prop :=
  T.root < n+2+G.length ∧ ∀ x, T.eval x=val G T.root x

def Valid {n : Nat} (G : List Gate) : Tree n → Prop
  | .leaf i => Interp G (.leaf i)
  | .node u b l r => Interp G (.node u b l r) ∧ Valid G l ∧ Valid G r

theorem valid_root {n : Nat} (G : List Gate) (T : Tree n) : Valid G T → Interp G T := by
  cases T
  · exact id
  · exact And.left

theorem valid_keep {n : Nat} (G H : List Gate) (T : Tree n) (h : Valid G T) :
    Valid (G++H) T := by
  have lift (U : Tree n) (h : Interp G U) : Interp (G++H) U :=
    ⟨by simp only [List.length_append]; have := h.1; omega,fun x =>
      (h.2 x).trans (val_keep G H _ h.1 x).symm⟩
  induction T with
  | leaf i => exact lift _ h
  | node u b l r ih ih' => exact ⟨lift _ h.1,ih h.2.1,ih' h.2.2⟩

theorem valid_leaf {n : Nat} (G : List Gate) (i : Fin n) : Valid G (.leaf i) :=
  ⟨by have := i.isLt; simp only [Tree.root]; omega,fun x => (val_input G i x).symm⟩

theorem val_bin {n : Nat} (G : List Gate) (g : Gate) (a b : Nat) (p : Bool)
    (hI : g.inputs=[a,b]) (hOp : g.op=if p then .and else .or) (x : Word n) :
    val (G++[g]) (n+2+G.length) x=op p (val G a x) (val G b x) := by
  have h := exec_new G (ins x) g
  rw [ins_len] at h
  unfold val
  rw [h,hI,hOp]
  cases p <;> simp [GateOp.eval,op]

structure Forest {n : Nat} (G : List Gate) (S : Finset Nat) (V : Finset (Fin n)) where
  term : S → Tree n
  tagged : ∀ i, (term i).root=i.val
  readOnce : ∀ i, (term i).readOnce
  correct : ∀ i, Valid G (term i)
  bounded : ∀ i, (term i).vars ⊆ V
  separated : ∀ i j, i≠j → Disjoint (term i).vars (term j).vars
  covers : ∀ j<G.length, ∃ i, n+2+j ∈ (term i).tags

theorem makeForest {n : Nat} (G : List Gate) (S : Finset Nat) (V : Finset (Fin n))
    (hG : Good (n+2) G) (hTrace : trace G (n+2) S=rawSet V)
    (hSize : (rawSet V).card=S.card+G.length) :
    Nonempty (Forest G S V) := by
  classical
  induction G using List.reverseRecOn generalizing S with
  | nil =>
    change S=rawSet V at hTrace
    have hMem (a : Nat) : a∈S → a∈rawSet V := by rw [hTrace]; exact id
    have Obs (i : S) : ∃ v∈V, v.val=i.val := Finset.mem_map.mp (hMem _ i.property)
    choose v hv hv' using Obs
    refine ⟨⟨fun i => Tree.leaf (v i),hv',fun _ => True.intro,
      fun i => valid_leaf [] _,
      fun i => Finset.singleton_subset_iff.mpr (hv i),
      fun i j h => Finset.disjoint_singleton.mpr (fun he => h (Subtype.ext ((hv' i).symm.trans
        ((congrArg Fin.val he).trans (hv' j))))),by simp⟩⟩
  | append_singleton G g ih =>
    let u := n+2+G.length
    let A := demand g u S
    have hSmall : Good (n+2) G := good_left hG
    have hG' : Allowed g := hG.1 g (by simp)
    have hTrace' : trace G (n+2) A=rawSet V := (trace_snoc G g _ _).symm.trans hTrace
    have hs : (rawSet V).card ≤ A.card+G.length := by
      rw [← hTrace']
      exact trace_size G _ _ hSmall.1
    have hA : A.card = S.card+1 := by
      have h := demand_size g u S hG'
      change A.card≤_ at h
      simp only [List.length_append,List.length_singleton] at hSize
      omega
    obtain ⟨a,b,hu,hab,hD,hI,hOp,hA'⟩ := demand_eq g u S hG' hA
    have hA'' : A=S.erase u ∪ {a,b} := hA'
    have hEq : (rawSet V).card=A.card+G.length := by
      simp only [List.length_append,List.length_singleton] at hSize
      omega
    obtain ⟨F⟩ := ih A hSmall hTrace' hEq
    let aa : A := ⟨a,hA''.symm ▸ Finset.mem_union_right _ (by simp)⟩
    let bb : A := ⟨b,hA''.symm ▸ Finset.mem_union_right _ (by simp)⟩
    let L := F.term aa
    let R := F.term bb
    let p : Bool := decide (g.op=.and)
    have hp : g.op=if p then .and else .or := by
      rcases hOp with hp|hp <;> simp [p,hp]
    have heL : L.root=a := F.tagged aa
    have heR : R.root=b := F.tagged bb
    let Child (i : S) (hi : i.val≠u) : A :=
      ⟨i.val,hA''.symm ▸ Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hi,i.property⟩)⟩
    have cneA (i : S) (hi : i.val≠u) : aa ≠ Child i hi := by
      intro h
      have he : a=i.val := congrArg (fun z : A => z.val) h
      have ha : a∈S.erase u := he.symm ▸ Finset.mem_erase.mpr ⟨hi,i.property⟩
      exact Finset.disjoint_left.mp hD ha (by simp)
    have cneB (i : S) (hi : i.val≠u) : bb ≠ Child i hi := by
      intro h
      have he : b=i.val := congrArg (fun z : A => z.val) h
      have hb : b∈S.erase u := he.symm ▸ Finset.mem_erase.mpr ⟨hi,i.property⟩
      exact Finset.disjoint_left.mp hD hb (by simp)
    let M := Tree.node u p L R
    let arr (i : S) := if hi : i.val=u then M else F.term (Child i hi)
    refine ⟨⟨arr,?_,?_,?_,?_,?_,?_⟩⟩
    · intro i
      by_cases hi : i.val=u
      · simp [arr,hi,M,Tree.root]
      · simp [arr,hi,F.tagged,Child]
    · intro i
      by_cases hi : i.val=u
      · simpa [arr,hi,M,Tree.readOnce,L,R] using
          (show L.readOnce ∧ R.readOnce ∧ Disjoint L.vars R.vars from
            ⟨F.readOnce aa,F.readOnce bb,F.separated aa bb (fun h => hab (congrArg Subtype.val h))⟩)
      · simpa [arr,hi] using F.readOnce (Child i hi)
    · intro i
      by_cases hi : i.val=u
      · simp only [arr,dif_pos hi,M,Valid]
        refine ⟨⟨by simp [Tree.root,u],fun x => ?_⟩,valid_keep _ _ _ (F.correct aa),valid_keep _ _ _ (F.correct bb)⟩
        have hL := (valid_root G L (F.correct aa)).2 x
        have hR := (valid_root G R (F.correct bb)).2 x
        rw [heL] at hL
        rw [heR] at hR
        simp only [Tree.eval,Tree.root,hL,hR]
        exact (val_bin G g a b p hI hp x).symm
      · simpa [arr,hi] using valid_keep _ _ _ (F.correct (Child i hi))
    · intro i
      by_cases hi : i.val=u
      · simpa [arr,hi,M,Tree.vars] using Finset.union_subset (F.bounded aa) (F.bounded bb)
      · simpa [arr,hi] using F.bounded (Child i hi)
    · intro i j h
      by_cases hi : i.val=u <;> by_cases hj : j.val=u
      · exact (h (Subtype.ext (hi.trans hj.symm))).elim
      · simpa [arr,hi,hj,M,Tree.vars] using Finset.disjoint_union_left.mpr
          ⟨F.separated aa (Child j hj) (cneA j hj),F.separated bb (Child j hj) (cneB j hj)⟩
      · simpa [arr,hi,hj,M,Tree.vars] using (Finset.disjoint_union_left.mpr
          ⟨F.separated aa (Child i hi) (cneA i hi),F.separated bb (Child i hi) (cneB i hi)⟩).symm
      · have hn : Child i hi ≠ Child j hj := fun e =>
          h (Subtype.ext (congrArg (fun z : A => z.val) e))
        simpa [arr,hi,hj] using F.separated (Child i hi) (Child j hj) hn
    · intro j hj
      simp only [List.length_append,List.length_singleton] at hj
      by_cases hv : j=G.length
      · subst j
        exact ⟨⟨u,hu⟩,by simp [arr,M,Tree.tags,u]⟩
      · obtain ⟨i,hi⟩ := F.covers j (by omega)
        have toMem (x : Nat) : x∈A → x∈S.erase u ∪ {a,b} := by rw [hA'']; exact id
        have hmem := toMem i.val i.property
        rcases Finset.mem_union.mp hmem with hI|hI
        · have he := Finset.mem_erase.mp hI
          exact ⟨⟨i.val,he.2⟩,by simpa [arr,he.1,Child] using hi⟩
        · have hn : i=aa ∨ i=bb := by
            simpa only [Finset.mem_insert,Finset.mem_singleton,Subtype.ext_iff] using hI
          refine ⟨⟨u,hu⟩,?_⟩
          simp only [arr,dif_pos rfl,M,Tree.tags]
          rcases hn with rfl|rfl
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left R.tags hi)
          · exact Finset.mem_insert_of_mem (Finset.mem_union_right L.tags hi)

theorem tree_output {n : Nat} (G : List Gate) (u : Nat) (f : Word n → Bool)
    (hG : Good (n+2) G) (hf : ∀ x, val G u x=f x)
    (hBound : G.length ≤ (supp f).card-1) (hN : (supp f).Nonempty) :
    G.length=(supp f).card-1 ∧
      ∃ T : Tree n, T.root=u ∧ T.eval=f ∧ T.readOnce ∧ Valid G T ∧
        T.vars=supp f ∧ ∀ j < G.length, n+2+j ∈ T.tags := by
  let R := trace G (n+2) {u}
  have hSub : rawSet (supp f) ⊆ R := needed G u f hf
  have hC := Finset.card_le_card hSub
  have hT := trace_size G (n+2) {u} hG.1
  have h0 := Finset.card_pos.mpr hN
  simp only [rawSet,Finset.card_map] at hC
  simp only [Finset.card_singleton] at hT
  have hGood : R.card=(supp f).card := by dsimp [R] at *; omega
  have he : R=rawSet (supp f) := (Finset.eq_of_subset_of_card_le hSub
    (by simp [rawSet,hGood])).symm
  have hLen : G.length=(supp f).card-1 := by dsimp [R] at *; omega
  obtain ⟨F⟩ := makeForest G {u} (supp f) hG he (by
    simp only [rawSet,Finset.card_map,Finset.card_singleton]; omega)
  let i := (⟨u,Finset.mem_singleton_self _⟩ : ({u} : Finset Nat))
  let T := F.term i
  have hRoot : T.root=u := F.tagged i
  have hV : Valid G T := F.correct i
  have hEval : T.eval=f := funext fun x => by rw [(valid_root G T hV).2 x,hRoot,hf]
  refine ⟨hLen,T,hRoot,hEval,F.readOnce i,hV,?_,fun j hj => ?_⟩
  · rw [← tree_support T (F.readOnce i),hEval]
  · obtain ⟨i',hi'⟩ := F.covers j hj
    have he : i'=i := Subtype.ext (Finset.mem_singleton.mp i'.property)
    simpa only [he] using hi'

structure Frame (n : Nat) where
  wire : Nat
  flag : Bool
  rev : Bool
  other : Tree n

def Frame.on {n : Nat} (a : Frame n) (x : Tree n) : Tree n :=
  if a.rev then .node a.wire a.flag a.other x else .node a.wire a.flag x a.other

theorem Frame.vars_on {n : Nat} (a : Frame n) (x : Tree n) :
    (a.on x).vars=x.vars∪a.other.vars := by
  cases h : a.rev <;> simp [Frame.on,h,Tree.vars,Finset.union_comm]

theorem Frame.eval_on {n : Nat} (a : Frame n) (x : Tree n) (y : Word n) :
    (a.on x).eval y=op a.flag (x.eval y) (a.other.eval y) := by
  cases h : a.rev <;> simp [Frame.on,h,Tree.eval,op_comm]

theorem Frame.read_on {n : Nat} (a : Frame n) (x : Tree n) :
    (a.on x).readOnce ↔ x.readOnce ∧ a.other.readOnce ∧ Disjoint x.vars a.other.vars := by
  cases h : a.rev <;> simp [Frame.on,h,Tree.readOnce,disjoint_comm,and_left_comm,and_comm]

theorem Frame.valid_on {n : Nat} (a : Frame n) (x : Tree n) (G : List Gate) :
    Valid G (a.on x) → Valid G x := by
  unfold Frame.on
  split
  · exact fun h => h.2.2
  · exact fun h => h.2.1

theorem Frame.link_on {n : Nat} (a : Frame n) (x : Tree n) (i j : Fin n) :
    Links i j (a.on x) ↔ Links i j x ∨ Links i j a.other ∨
      (a.flag=true ∧ Cross x.vars a.other.vars i j) := by
  cases h : a.rev
  · simp [Frame.on,h,Links]
  · simp only [Frame.on,h,ite_true,Links,cross_comm a.other.vars]
    tauto

def wrap {n : Nat} : List (Frame n) → Tree n → Tree n
  | [],U => U
  | a::s,U => a.on (wrap s U)

theorem wrap_valid {n : Nat} (K : List (Frame n)) (U : Tree n) (G : List Gate) (h : Valid G (wrap K U)) :
    Valid G U := by
  induction K with
  | nil => exact h
  | cons a L ih => exact ih (a.valid_on (wrap L U) G h)

theorem wrap_read {n : Nat} (K : List (Frame n)) (U : Tree n) (h : (wrap K U).readOnce) :
    U.readOnce := by
  induction K with
  | nil => exact h
  | cons a L ih => exact ih ((a.read_on (wrap L U)).mp h).1

theorem wrap_vars {n : Nat} (K : List (Frame n)) (U : Tree n) : U.vars ⊆ (wrap K U).vars := by
  induction K with
  | nil => exact fun _ h => h
  | cons a L ih =>
    rw [wrap,a.vars_on]
    exact ih.trans Finset.subset_union_left

theorem wrap_avoids {n : Nat} (K : List (Frame n)) (U : Tree n) (h : (wrap K U).readOnce) :
    ∀ a∈K, Disjoint U.vars a.other.vars := by
  induction K with
  | nil => simp
  | cons a L ih =>
    have g := (a.read_on (wrap L U)).mp h
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact g.2.2.mono_left (wrap_vars L U)
    · exact ih g.1 q hq

theorem wrap_eq {n : Nat} (K : List (Frame n)) (U V : Tree n) (x y : Word n)
    (h : U.eval x=V.eval y) (ho : ∀ a∈K, a.other.eval x=a.other.eval y) :
    (wrap K U).eval x=(wrap K V).eval y := by
  induction K with
  | nil => exact h
  | cons a L ih =>
    have hp := ih (fun b hb => ho b (List.mem_cons_of_mem _ hb))
    rw [wrap,wrap,a.eval_on,a.eval_on,hp,ho a List.mem_cons_self]

theorem find_frame {n : Nat} (T : Tree n) (j : Nat) (ht : j∈T.tags) (hj : j≠T.root) :
    ∃ (K : List (Frame n)) (a : Frame n) (U : Tree n), T=wrap K (a.on U) ∧ U.root=j := by
  induction T with
  | leaf i => exact (hj (Finset.mem_singleton.mp ht)).elim
  | node u b l r ih ih' =>
    have hm : j∈l.tags ∨ j∈r.tags := Finset.mem_union.mp ((Finset.mem_insert.mp ht).resolve_left hj)
    rcases hm with hp|hp
    · by_cases hl : j=l.root
      · exact ⟨[],⟨u,b,false,r⟩,l,rfl,hl.symm⟩
      · obtain ⟨K,a,U,hU,hJ⟩ := ih hp hl
        exact ⟨⟨u,b,false,r⟩::K,a,U,congrArg (fun T => Tree.node u b T r) hU,hJ⟩
    · by_cases hr : j=r.root
      · exact ⟨[],⟨u,b,true,l⟩,r,rfl,hr.symm⟩
      · obtain ⟨K,a,U,hU,hJ⟩ := ih' hp hr
        exact ⟨⟨u,b,true,l⟩::K,a,U,congrArg (Tree.node u b l) hU,hJ⟩

theorem strict_side {n : Nat} (A B : Finset (Fin n)) (hd : Disjoint A B) (hb : B.Nonempty) :
    A ⊂ A∪B := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left,?_⟩
  intro h
  obtain ⟨a,ha⟩ := hb
  exact Finset.disjoint_left.mp hd (h.symm ▸ Finset.mem_union_right A ha) ha

theorem locate {n : Nat} (G : List Gate) (T : Tree n) (hV : Valid G T) (hR : T.readOnce)
    (j : Nat) (hj : j∈T.tags) :
    ∃ U : Tree n, Valid G U ∧ U.readOnce ∧ U.root=j ∧ U.vars ⊆ T.vars ∧
      (j=T.root ∨ U.vars ⊂ T.vars) := by
  induction T with
  | leaf i =>
    have h : j=i.val := Finset.mem_singleton.mp hj
    exact ⟨.leaf i,hV,hR,h.symm,fun _ a => a,Or.inl h⟩
  | node u b l r ih ih' =>
    rcases Finset.mem_insert.mp hj with h|h
    · exact ⟨.node u b l r,hV,hR,h.symm,fun _ a => a,Or.inl h⟩
    · obtain ⟨hl,hr,hd⟩ := hR
      rcases Finset.mem_union.mp h with hj|hj
      · obtain ⟨U,hU,hRO,hRoot,hs,_⟩ := ih hV.2.1 hl hj
        exact ⟨U,hU,hRO,hRoot,hs.trans Finset.subset_union_left,
          Or.inr (Finset.ssubset_of_subset_of_ssubset hs (strict_side l.vars r.vars hd r.vars_ne))⟩
      · obtain ⟨U,hU,hRO,hRoot,hs,_⟩ := ih' hV.2.2 hr hj
        exact ⟨U,hU,hRO,hRoot,hs.trans Finset.subset_union_right,Or.inr (by
          rw [Tree.vars,Finset.union_comm]
          exact Finset.ssubset_of_subset_of_ssubset hs (strict_side r.vars l.vars hd.symm l.vars_ne))⟩

def Marks {n : Nat} (p : Bool) : List (Frame n) → Finset (Fin n)
  | [] => ∅
  | a::s => (if a.flag=p then a.other.vars else ∅) ∪ Marks p s

theorem marks_mem {n : Nat} (p : Bool) (K : List (Frame n)) (i : Fin n) :
    i∈Marks p K ↔ ∃ a∈K, a.flag=p ∧ i∈a.other.vars := by
  induction K with
  | nil => simp [Marks]
  | cons a K ih =>
    simp only [Marks,Finset.mem_union,ih,List.mem_cons,exists_eq_or_imp]
    by_cases h : a.flag=p <;> simp [h]

structure Parts {n : Nat} (X H R : Tree n) (Y N : Finset (Fin n)) : Prop where
  combined : X.vars=H.vars∪R.vars
  separate : Disjoint H.vars R.vars
  goodH : H.readOnce
  goodR : R.readOnce
  rest : R.vars=Y∪N
  restSep : Disjoint Y N
  links : ∀ i j, Links i j X ↔ Links i j H ∨ Links i j R ∨ Cross H.vars Y i j

theorem split_wrap {n : Nat} (K : List (Frame n)) (a : Frame n) (H : Tree n)
    (h : (wrap K (a.on H)).readOnce) :
    Parts (wrap K (a.on H)) H (wrap K a.other) (Marks true (K++[a])) (Marks false (K++[a])) := by
  induction K with
  | nil =>
    obtain ⟨hH,hS,hd⟩ := (a.read_on H).mp h
    refine ⟨a.vars_on H,hd,hH,hS,?_,?_,fun i j => ?_⟩
    · cases hA : a.flag <;> simp [Marks,wrap,hA]
    · cases hA : a.flag <;> simp [Marks,hA]
    · rw [wrap,wrap,a.link_on]
      cases hA : a.flag <;> simp [Marks,hA,Cross]
  | cons c K ih =>
    let X := wrap K (a.on H)
    let R := wrap K a.other
    let Y := Marks true (K++[a])
    let N := Marks false (K++[a])
    obtain ⟨hx,hc,hxc⟩ := (c.read_on X).mp h
    have P : Parts X H R Y N := ih hx
    have hl : Disjoint H.vars c.other.vars := hxc.mono_left (by rw [P.combined]; exact Finset.subset_union_left)
    have hr : Disjoint R.vars c.other.vars := hxc.mono_left (by rw [P.combined]; exact Finset.subset_union_right)
    have hy : Y ⊆ R.vars := by rw [P.rest]; exact Finset.subset_union_left
    have hn : N ⊆ R.vars := by rw [P.rest]; exact Finset.subset_union_right
    change Parts (c.on X) H (c.on R) (Marks true (c::(K++[a]))) (Marks false (c::(K++[a])))
    refine ⟨?_,?_,P.goodH,(c.read_on R).mpr ⟨P.goodR,hc,hr⟩,?_,?_,fun i j => ?_⟩
    · rw [c.vars_on,c.vars_on,P.combined,Finset.union_assoc]
    · rw [c.vars_on]
      exact Finset.disjoint_union_right.mpr ⟨P.separate,hl⟩
    · rw [c.vars_on,P.rest]
      cases hC : c.flag <;> simp [Marks,hC,Y,N,Finset.union_assoc,Finset.union_comm,Finset.union_left_comm]
    · cases hC : c.flag
      · simp only [Marks,hC,Bool.false_eq_true,ite_false,Finset.empty_union,ite_true,Finset.disjoint_union_right]
        exact ⟨(hr.mono_left hy),P.restSep⟩
      · simp only [Marks,hC,Bool.true_eq_false,ite_false,Finset.empty_union,ite_true,Finset.disjoint_union_left]
        exact ⟨(hr.mono_left hn).symm,P.restSep⟩
    · rw [c.link_on,c.link_on,P.links,P.combined,cross_union]
      cases hC : c.flag
      · simp only [Marks,hC,Bool.false_eq_true,ite_false,Finset.empty_union,false_and,or_false]
        change (Links i j H ∨ Links i j R ∨ Cross H.vars Y i j) ∨ Links i j c.other ↔
          Links i j H ∨ (Links i j R ∨ Links i j c.other) ∨ Cross H.vars Y i j
        tauto
      · simp only [Marks,hC,ite_true,true_and]
        have hm : Cross H.vars (c.other.vars∪Y) i j ↔
            Cross H.vars c.other.vars i j ∨ Cross H.vars Y i j := by
          simp only [Cross,Finset.mem_union]
          tauto
        change ((Links i j H ∨ Links i j R ∨ Cross H.vars Y i j) ∨
          Links i j c.other ∨ (Cross H.vars c.other.vars i j ∨ Cross R.vars c.other.vars i j)) ↔
          Links i j H ∨ (Links i j R ∨ Links i j c.other ∨ Cross R.vars c.other.vars i j) ∨
            Cross H.vars (c.other.vars∪Y) i j
        rw [hm]
        tauto

theorem op_neutral (b a : Bool) : op b a b=a := by cases b <;> cases a <;> rfl

theorem op_absorb (b a : Bool) : op b a (!b)= !b := by cases b <;> cases a <;> rfl

theorem other_bit (a b : Bool) (h : a≠b) : a= !b := by cases a <;> cases b <;> simp_all

theorem pointer_flag {n : Nat} (K : List (Frame n)) (a : Frame n) (H : Tree n)
    (h : (wrap K (a.on H)).readOnce) (b : Bool) (g : Word n → Bool)
    (hEval : ∀ x, g x = op b ((wrap K (a.on H)).eval x) (H.eval x))
    (hS : supp g=(wrap K (a.on H)).vars) : b=a.flag := by
  by_contra hb
  obtain ⟨i,hi⟩ := a.other.vars_ne
  have hs : i∈supp g := by
    rw [hS]
    apply wrap_vars K (a.on H)
    rw [a.vars_on]
    exact Finset.mem_union_right _ hi
  have hTop := wrap_read K (a.on H) h
  have hd := (a.read_on H).mp hTop |>.2.2
  have hiN : i∉H.vars := fun he => Finset.disjoint_left.mp hd he hi
  obtain ⟨x,hx⟩ := (mem_supp _ _).mp hs
  let y := Function.update x i (!(x i))
  have hSym : H.eval x=H.eval y := H.only _ _ (fun j hj => by
    have hn : j≠i := fun he => hiN (he ▸ hj)
    simp [y,Function.update_of_ne hn])
  apply hx
  change g x=g y
  rw [hEval,hEval,← hSym]
  by_cases hB : H.eval x=b
  · have hv : H.eval x= !(a.flag) := hB.trans (other_bit _ _ hb)
    have hParent : (a.on H).eval x=(a.on H).eval y := by
      rw [a.eval_on,a.eval_on,← hSym,hv]
      rw [op_comm a.flag (!a.flag) (a.other.eval x),op_comm a.flag (!a.flag) (a.other.eval y),
        op_absorb,op_absorb]
    have hAnc (c : Frame n) (hc : c∈K) : c.other.eval x=c.other.eval y := by
      apply c.other.only _ _
      intro j hj
      have ha := wrap_avoids K (a.on H) h c hc
      have hj' : j≠i := fun he => by
        subst j
        exact Finset.disjoint_left.mp ha (by rw [a.vars_on]; exact Finset.mem_union_right _ hi) hj
      simp [y,Function.update_of_ne hj']
    rw [wrap_eq K (a.on H) (a.on H) x y hParent hAnc]
  · rw [other_bit _ _ hB,op_absorb,op_absorb]

theorem move_eval {n : Nat} (K : List (Frame n)) (a : Frame n) (H : Tree n) (x : Word n) :
    op a.flag ((wrap K (a.on H)).eval x) (H.eval x) =
      op a.flag (H.eval x) ((wrap K a.other).eval x) := by
  by_cases hh : H.eval x=a.flag
  · have ht : (a.on H).eval x=a.other.eval x := by rw [a.eval_on,hh,op_comm,op_neutral]
    rw [wrap_eq K (a.on H) a.other x x ht (by simp),op_comm]
  · have ht := other_bit _ _ hh
    rw [ht,op_absorb,op_comm a.flag (!a.flag),op_absorb]

theorem move_identical {n : Nat} (K : List (Frame n)) (a : Frame n) (H : Tree n)
    (h : ∀ c∈K, c.flag=a.flag) (x : Word n) :
    (wrap K (a.on H)).eval x=op a.flag (H.eval x) ((wrap K a.other).eval x) := by
  induction K with
  | nil => exact a.eval_on H x
  | cons c K ih =>
    have he := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    rw [wrap,wrap,c.eval_on,c.eval_on,he,h c List.mem_cons_self,op_assoc]

theorem cross_outside {n : Nat} {H R : Tree n} {B : Finset (Fin n)} {i j : Fin n}
    (hD : Disjoint H.vars R.vars) (hB : B ⊆ R.vars) (h : Cross H.vars B i j) :
    (¬ Links i j H) ∧ (¬ Links i j R) := by
  rcases h with h|h
  · exact ⟨fun e => Finset.disjoint_left.mp hD (links_inside H e).2 (hB h.2),
      fun e => Finset.disjoint_left.mp hD h.1 (links_inside R e).1⟩
  · exact ⟨fun e => Finset.disjoint_left.mp hD (links_inside H e).1 (hB h.1),
      fun e => Finset.disjoint_left.mp hD h.2 (links_inside R e).2⟩

theorem cross_separated {n : Nat} {A B C : Finset (Fin n)} {i j : Fin n}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    Cross A B i j → ¬ Cross A C i j := by
  rintro (h|h) (h'|h')
  · exact Finset.disjoint_left.mp hBC h.2 h'.2
  · exact Finset.disjoint_left.mp hAC h.1 h'.1
  · exact Finset.disjoint_left.mp hAB h'.1 h.1
  · exact Finset.disjoint_left.mp hBC h.1 h'.1

theorem diff_or {P Q : Prop} (h : Q → ¬P) : (¬ (P ↔ P ∨ Q)) ↔ Q := by
  classical
  constructor
  · intro hn
    by_contra hq
    exact hn ⟨Or.inl,fun hh => hh.resolve_right hq⟩
  · intro hq he
    exact h hq (he.mpr (Or.inr hq))

theorem diff_or_rev {P Q : Prop} (h : Q → ¬P) : (¬ (P ∨ Q ↔ P)) ↔ Q :=
  ⟨fun h0 => (diff_or h).mp (fun he => h0 he.symm),fun hQ he => (diff_or h).mpr hQ he.symm⟩

theorem swap_graph {n : Nat} (u v : Nat) (p q : Bool) (l r : Tree n)
    (hD : Disjoint l.vars r.vars) (hne : p≠q) (i j : Fin n) :
    (¬ (Links i j (.node u p l r) ↔ Links i j (.node v q l r))) ↔ Cross l.vars r.vars i j := by
  have h (e : Cross l.vars r.vars i j) := cross_outside hD (fun _ h => h) e
  cases p <;> cases q <;> simp only [Links,Bool.false_eq_true,Bool.true_eq_false,false_and,or_false,
    eq_self_iff_true,true_and] at *
  · exact (hne rfl).elim
  · simpa only [or_assoc] using
      diff_or (P := Links i j l ∨ Links i j r) (fun he hp => hp.elim (h he).1 (h he).2)
  · simpa only [or_assoc] using
      diff_or_rev (P := Links i j l ∨ Links i j r) (fun he hp => hp.elim (h he).1 (h he).2)
  · exact (hne rfl).elim

theorem move_graph {n : Nat} (K : List (Frame n)) (a : Frame n) (H : Tree n)
    (h : (wrap K (a.on H)).readOnce) (g : Word n → Bool)
    (hEval : ∀ x, g x=op a.flag ((wrap K (a.on H)).eval x) (H.eval x))
    (hNe : g ≠ (wrap K (a.on H)).eval) :
    ∃ U, U.readOnce ∧ U.eval=g ∧ U.vars=(wrap K (a.on H)).vars ∧
      ∃ A B : Finset (Fin n), A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
        A∪B ⊆ (wrap K (a.on H)).vars ∧
        ∀ i j, (¬ (Links i j (wrap K (a.on H)) ↔ Links i j U)) ↔ Cross A B i j := by
  classical
  let X := wrap K (a.on H)
  let R := wrap K a.other
  let B := Marks (!a.flag) (K++[a])
  let U := Tree.node 0 a.flag H R
  have pt := split_wrap K a H h
  have hb : B ⊆ R.vars := by
    cases e : a.flag
    · rw [pt.rest]
      simpa [B,e] using (Finset.subset_union_left :
        Marks true (K++[a]) ⊆ Marks true (K++[a]) ∪ Marks false (K++[a]))
    · rw [pt.rest]
      simpa [B,e] using (Finset.subset_union_right :
        Marks false (K++[a]) ⊆ Marks true (K++[a]) ∪ Marks false (K++[a]))
  have hNon : B.Nonempty := by
    by_contra hn
    have hs (c : Frame n) (hc : c∈K) : c.flag=a.flag := by
      by_contra he
      obtain ⟨i,hi⟩ := c.other.vars_ne
      have h' : i∈B := (marks_mem _ _ _).mpr ⟨c,List.mem_append_left _ hc,other_bit _ _ he,hi⟩
      exact hn ⟨i,h'⟩
    apply hNe
    funext x
    exact (hEval x).trans ((move_eval K a H x).trans (move_identical K a H hs x).symm)
  have hE : U.eval=g := funext fun x => (move_eval K a H x).symm.trans (hEval x).symm
  refine ⟨U,⟨pt.goodH,pt.goodR,pt.separate⟩,hE,pt.combined.symm,H.vars,B,H.vars_ne,hNon,
    pt.separate.mono_right hb,?_,?_⟩
  · rw [pt.combined]
    exact Finset.union_subset Finset.subset_union_left (hb.trans Finset.subset_union_right)
  · intro i j
    change (¬ (Links i j X ↔ Links i j U)) ↔ Cross H.vars B i j
    rw [pt.links]
    cases hf : a.flag
    · have h (e : Cross H.vars B i j) := cross_outside pt.separate hb e
      simp only [U,Links,hf,Bool.false_eq_true,false_and,or_false]
      have hE : B=Marks true (K++[a]) := by simp [B,hf]
      rw [← hE]
      simpa only [or_assoc] using
        diff_or_rev (P := Links i j H ∨ Links i j R) (fun he hp => hp.elim (h he).1 (h he).2)
    · let Y := Marks true (K++[a])
      have hB : B=Marks false (K++[a]) := by simp [B,hf]
      have hR : R.vars=Y∪B := pt.rest.trans (congrArg (fun V => Y∪V) hB.symm)
      have hd : Disjoint Y B := hB.symm ▸ pt.restSep
      have hY : Y ⊆ R.vars := by rw [hR]; exact Finset.subset_union_left
      have h (e : Cross H.vars B i j) := cross_outside pt.separate hb e
      have hx : Cross H.vars B i j → ¬ Cross H.vars Y i j :=
        cross_separated (pt.separate.mono_right hb) (pt.separate.mono_right hY) hd.symm
      have e : Cross H.vars R.vars i j ↔ Cross H.vars Y i j ∨ Cross H.vars B i j := by
        rw [hR]; simp only [Cross,Finset.mem_union]; tauto
      simp only [U,Links,hf,eq_self_iff_true,true_and,e]
      change (¬ ((Links i j H ∨ Links i j R ∨ Cross H.vars Y i j) ↔
        (Links i j H ∨ Links i j R ∨ (Cross H.vars Y i j ∨ Cross H.vars B i j)))) ↔ Cross H.vars B i j
      simp only [← or_assoc]
      exact diff_or (P := (Links i j H ∨ Links i j R) ∨ Cross H.vars Y i j)
        (fun he hp => hp.elim (fun hq => hq.elim (h he).1 (h he).2) (hx he))

theorem good_empty (n : Nat) : Good n [] := by simp [Good,FanInTwo,ReadsBack]

theorem good_push_bin {n : Nat} {G : List Gate} {a b : Nat} (p : Bool)
    (hG : Good n G) (ha : a<n+G.length) (hb : b<n+G.length) :
    Good n (G++[⟨if p then .and else .or,[a,b]⟩]) := by
  constructor
  · intro g hg
    rcases List.mem_append.mp hg with he|he
    · exact hG.1 g he
    · obtain rfl := List.mem_singleton.mp he
      cases p <;> simp
  · intro j hj i hi
    change i ∈ ((G++[_]).getD j ⟨.or,[]⟩).inputs at hi
    by_cases h : j<G.length
    · rw [List.getD_append _ _ _ _ h] at hi
      exact hG.2 j h i hi
    · change j < (G++[(⟨if p then .and else .or,[a,b]⟩ : Gate)]).length at hj
      have he : j=G.length := by simp only [List.length_append,List.length_singleton] at hj; omega
      subst j
      simp at hi
      rcases hi with rfl|rfl <;> assumption

theorem synth {n : Nat} (T : Tree n) (G : List Gate) (hG : Good (n+2) G) :
    ∃ H w, G <+: H ∧ Good (n+2) H ∧ H.length=G.length+T.size ∧
      w<n+2+H.length ∧ ∀ x, val H w x=T.eval x := by
  induction T generalizing G with
  | leaf i =>
    exact ⟨G,i.val,List.prefix_rfl,hG,by simp [Tree.size],by have := i.isLt; omega,val_input G i⟩
  | node u p l r ih ih' =>
    obtain ⟨L,a,hL,hGood,hLen,ha,hA⟩ := ih G hG
    obtain ⟨R,b,hR,hGood',hLen',hb,hB⟩ := ih' L hGood
    have ha' : a < n+2+R.length := by omega
    let g : Gate := ⟨if p then .and else .or,[a,b]⟩
    refine ⟨R++[g],n+2+R.length,(hL.trans hR).trans ⟨[g],rfl⟩,
      good_push_bin p hGood' ha' hb,by simp [Tree.size]; omega,by simp,fun x => ?_⟩
    rw [val_bin R g a b p rfl rfl,hB]
    have hV : val R a x=val L a x := by obtain ⟨J,rfl⟩ := hR; exact val_keep L J a ha x
    rw [hV,hA]
    rfl

def Fit {n : Nat} (s : Nat) (u v : Word n → Bool) : Prop :=
  ∃ C : Circuit, FanInTwo C ∧ ReadsBack (n+2) C ∧ C.size ≤ s ∧
    ∃ p q : Fin (n+2+C.size), ∀ x, (C.wires (ins x)).getD p.val false=u x ∧
      (C.wires (ins x)).getD q.val false=v x

theorem fit_tree {n : Nat} (T : Tree n) (h : T.readOnce) (m : Nat) (hm : T.vars.card=m) :
    Fit (m-1) T.eval T.eval := by
  obtain ⟨G,i,_,hG,hSz,hi,hval⟩ := synth T [] (good_empty (n+2))
  have eq := T.size_exact h
  refine ⟨⟨G,0⟩,hG.1,hG.2,?_,⟨i,hi⟩,⟨i,hi⟩,fun x => ⟨hval x,hval x⟩⟩
  change G.length ≤ m-1
  simp only [List.length_nil,Nat.zero_add] at hSz
  omega

def trim {n : Nat} (S : Finset (Fin n)) (x : Word n) : Word n :=
  fun i => if i∈S then x i else false

theorem trim_eq {n : Nat} (S : Finset (Fin n)) (g : Word n → Bool) (hS : supp g=S) (x : Word n) :
    g (trim S x)=g x := agrees g _ _ (fun i hi => if_pos (hS ▸ hi))

theorem wire_choice {n : Nat} (G : List Gate) (T : Tree n) (hV : Valid G T) (hR : T.readOnce)
    (hAll : ∀ j<G.length, n+2+j∈T.tags) (u : Nat) (hu : u<n+2+G.length) :
    (∃ b, ∀ x, val G u (trim T.vars x)=b) ∨
      (u∈T.tags ∧ ∀ x, val G u (trim T.vars x)=val G u x) := by
  by_cases ht : u∈T.tags
  · obtain ⟨U,hU,_,hRoot,hS,_⟩ := locate G T hV hR u ht
    have hi := (valid_root G U hU).2
    rw [hRoot] at hi
    exact Or.inr ⟨ht,fun x => (hi _).symm.trans ((U.only _ _ (fun i hi => if_pos (hS hi))).trans (hi x))⟩
  · by_cases hm : u<n
    · let i : Fin n := ⟨u,hm⟩
      have he : i∉T.vars := fun ho => ht (T.var_tag ho)
      exact Or.inl ⟨false,fun x => by change val G i.val (trim T.vars x)=false; rw [val_input]; exact if_neg he⟩
    · by_cases hh : u<n+2
      · refine Or.inl ⟨val G u (fun (_ : Fin n) => false),fun x => ?_⟩
        unfold val
        rw [exec_keep _ _ _ (by simpa only [ins_len] using hh),exec_keep _ _ _ (by simpa only [ins_len] using hh)]
        apply raw_agrees
        intro j hj
        exact (hm (hj ▸ j.isLt)).elim
      · have he : n+2+(u-(n+2))=u := by omega
        exact (ht (he ▸ hAll (u-(n+2)) (by omega))).elim

theorem no_constant {n : Nat} (T : Tree n) (g : Word n → Bool) (hS : supp g=T.vars) :
    ¬ ∃ b, ∀ x, g x=b := by
  rintro ⟨b,h⟩
  have he := const_empty g (fun x y => (h x).trans (h y).symm)
  rw [hS] at he
  exact Finset.not_nonempty_iff_eq_empty.mpr he T.vars_ne

theorem no_single {n : Nat} (G : List Gate) (T : Tree n) (hV : Valid G T) (hR : T.readOnce)
    (g : Word n → Bool) (hS : supp g=T.vars) (he : g≠T.eval) {w : Nat} (hw : w∈T.tags) :
    ¬ ∀ x, g x=val G w x := by
  intro h
  by_cases hr : w=T.root
  · exact he (funext fun x => (h x).trans (hr.symm ▸ ((valid_root G T hV).2 x).symm))
  · obtain ⟨U,hU,hRO,hRoot,_,hp⟩ := locate G T hV hR w hw
    have hg : U.eval=g := funext fun x => by rw [(valid_root G U hU).2 x,hRoot,← h]
    have hEq := tree_support U hRO
    rw [hg,hS] at hEq
    exact ((Finset.ssubset_iff_subset_ne.mp (hp.resolve_left hr)).2 hEq.symm)

theorem not_bound (a b : Bool) (h : a≤b) : (!b) ≤ (!a) := by
  cases a <;> cases b <;> simp_all [Bool.le_iff_imp]

theorem last_pair {n : Nat} (G : List Gate) (θ : Gate) (T : Tree n) (g : Word n → Bool)
    (hG : Good (n+2) (G++[θ])) (hV : Valid G T) (hR : T.readOnce)
    (hAll : ∀ j<G.length, n+2+j∈T.tags) (hS : supp g=T.vars) (he : g≠T.eval)
    (hgMono : Monotone g) (hEval : ∀ x, val (G++[θ]) (n+2+G.length) x=g x) :
    ∃ b u v, u∈T.tags ∧ v∈T.tags ∧ ∀ x, g x=op b (val G u x) (val G v x) := by
  classical
  have hb : ∀ i∈θ.inputs, i<n+2+G.length := good_last hG
  have hθ : Allowed θ := hG.1 θ (by simp)
  have ge (x : Word n) :
      g x=θ.op.eval (θ.inputs.map (fun i => val G i (trim T.vars x))) := by
    have hs := exec_new G (ins (trim T.vars x)) θ
    rw [ins_len] at hs
    rw [← trim_eq T.vars g hS x,← hEval]
    exact hs
  have case_wire (i : Nat) (hi : i∈θ.inputs) := wire_choice G T hV hR hAll i (hb i hi)
  have forbidC := no_constant T g hS
  have forbidS {i : Nat} (hi : i∈T.tags) := no_single G T hV hR g hS he hi
  have hop : (θ.op=.and ∨ θ.op=.or) ∨ θ.op=.not := by
    have h : θ.op=.and ∨ θ.op=.or ∨ θ.op=.not := by simpa using hθ.1
    tauto
  rcases hop with ho|ho
  · let c := decide (θ.op=.and)
    have hc : θ.op=if c then .and else .or := by rcases ho with h|h <;> simp [c,h]
    cases hl : θ.inputs with
    | nil =>
      exact (forbidC ⟨c,fun x => by rw [ge x,hl,hc]; cases c <;> rfl⟩).elim
    | cons a t =>
      cases t with
      | nil =>
        have hv (x : Word n) : g x=val G a (trim T.vars x) := by
          rw [ge x,hl,hc]
          cases c <;> simp [GateOp.eval]
        rcases case_wire a (by simp [hl]) with ⟨v,hv'⟩|⟨ha,hf⟩
        · exact (forbidC ⟨v,fun x => (hv x).trans (hv' x)⟩).elim
        · exact (forbidS ha (fun x => (hv x).trans (hf x))).elim
      | cons b t =>
        have hL := hθ.2
        rw [hl] at hL
        have ht0 : t.length=0 := by simp only [List.length_cons] at hL; omega
        have hnil : t=[] := List.length_eq_zero_iff.mp ht0
        subst t
        have hv (x : Word n) : g x=op c (val G a (trim T.vars x)) (val G b (trim T.vars x)) := by
          rw [ge x,hl,hc]
          cases c <;> simp [GateOp.eval,op]
        rcases case_wire a (by simp [hl]) with ⟨A,hA⟩|⟨hA,hVA⟩ <;>
          rcases case_wire b (by simp [hl]) with ⟨B,hB⟩|⟨hB,hVB⟩
        · exact (forbidC ⟨op c A B,fun x => by rw [hv x,hA x,hB x]⟩).elim
        · by_cases hA' : A=c
          · exact (forbidS hB (fun x => by rw [hv x,hA x,hVB x,hA',op_comm,op_neutral])).elim
          · exact (forbidC ⟨!c,fun x => by
                rw [hv x,hA x,other_bit A c hA',op_comm,op_absorb]⟩).elim
        · by_cases hB' : B=c
          · exact (forbidS hA (fun x => by rw [hv x,hB x,hVA x,hB',op_neutral])).elim
          · exact (forbidC ⟨!c,fun x => by rw [hv x,hB x,other_bit B c hB',op_absorb]⟩).elim
        · exact ⟨c,a,b,hA,hB,fun x => by rw [hv x,hVA x,hVB x]⟩
  · cases hl : θ.inputs with
    | nil => exact (forbidC ⟨true,fun x => by simp [ge x,hl,ho,GateOp.eval]⟩).elim
    | cons a t =>
      have hv (x : Word n) : g x= !(val G a (trim T.vars x)) := by rw [ge x,hl,ho]; rfl
      rcases case_wire a (by simp [hl]) with ⟨A,hA⟩|⟨hA,heA⟩
      · exact (forbidC ⟨!A,fun x => by rw [hv x,hA x]⟩).elim
      · obtain ⟨U,hU,_,hr,_,_⟩ := locate G T hV hR a hA
        have hh (x : Word n) : g x= !(U.eval x) := by rw [hv x,heA x,(valid_root G U hU).2 x,hr]
        have hg : Antitone g := fun x y hxy => by
          rw [hh x,hh y]
          exact not_bound _ _ (U.monotone hxy)
        have hf' := mono_antitone g hgMono hg
        rw [hS] at hf'
        exact (Finset.not_nonempty_iff_eq_empty.mpr hf' T.vars_ne).elim

def Companion {n : Nat} (T : Tree n) (g : Word n → Bool) : Prop :=
  ∃ U, U.readOnce ∧ U.eval=g ∧ U.vars=T.vars ∧
    ∃ A B : Finset (Fin n), A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A∪B ⊆ T.vars ∧
      ∀ i j, (¬ (Links i j T ↔ Links i j U)) ↔ Cross A B i j

theorem from_top {n : Nat} (G : List Gate) (T : Tree n) (g : Word n → Bool)
    (hR : T.readOnce) (hV : Valid G T) (hS : supp g=T.vars) (hne : g≠T.eval)
    (b : Bool) (w : Nat) (hw : w∈T.tags)
    (hEval : ∀ x, g x=op b (T.eval x) (val G w x)) : Companion T g := by
  by_cases hr : w=T.root
  · apply (hne ?_).elim
    funext x
    rw [hEval,hr,← (valid_root G T hV).2 x]
    cases b <;> cases T.eval x <;> rfl
  obtain ⟨K,a,U,rfl,h⟩ := find_frame T w hw hr
  have hU := a.valid_on U G (wrap_valid K (a.on U) G hV)
  have hv (x : Word n) : g x=op b ((wrap K (a.on U)).eval x) (U.eval x) := by
    rw [hEval,(valid_root G U hU).2 x,h]
  have hp := pointer_flag K a U hR b g hv hS
  rw [hp] at hv
  exact move_graph K a U hR g hv hne

theorem binary_support {n : Nat} (G : List Gate) (g : Word n → Bool) (b : Bool)
    (A B : Tree n) (hA : Valid G A) (hB : Valid G B) (u v : Nat)
    (hu : A.root=u) (hv : B.root=v) (hG : ∀ x, g x=op b (val G u x) (val G v x)) :
    supp g ⊆ A.vars∪B.vars := by
  apply supp_le
  intro x y hxy
  have ha : A.eval x=A.eval y := A.only _ _ (fun i hi => hxy i (Finset.mem_union_left _ hi))
  have hb : B.eval x=B.eval y := B.only _ _ (fun i hi => hxy i (Finset.mem_union_right _ hi))
  simp only [(valid_root G A hA).2, (valid_root G B hB).2,hu,hv] at ha hb
  rw [hG,hG,ha,hb]

theorem fork_split {n : Nat} (G : List Gate) (l r : Tree n)
    (hL : Valid G l) (hR : Valid G r) (hl : l.readOnce) (hr : r.readOnce)
    (hd : Disjoint l.vars r.vars) (g : Word n → Bool) (b : Bool)
    (hS : supp g=l.vars∪r.vars) (u v : Nat) (hu : u∈l.tags) (hv : v∈r.tags)
    (hEval : ∀ x, g x=op b (val G u x) (val G v x)) :
    u=l.root ∧ v=r.root := by
  obtain ⟨A,hA,_,ha,ha',ha''⟩ := locate G l hL hl u hu
  obtain ⟨B,hB,_,hb,hb',hb''⟩ := locate G r hR hr v hv
  have hG := binary_support G g b A B hA hB u v ha hb hEval
  rw [hS] at hG
  have hl' : l.vars ⊆ A.vars := by
    intro i hi
    have h := Finset.mem_union.mp (hG (Finset.mem_union_left r.vars hi))
    exact h.resolve_right (fun h => Finset.disjoint_left.mp hd hi (hb' h))
  have hr' : r.vars ⊆ B.vars := by
    intro i hi
    have h := Finset.mem_union.mp (hG (Finset.mem_union_right l.vars hi))
    exact h.resolve_left (fun h => Finset.disjoint_left.mp hd (ha' h) hi)
  exact ⟨ha''.resolve_right (fun h => (Finset.ssubset_iff_subset_ne.mp h).2 (Finset.Subset.antisymm ha' hl')),
    hb''.resolve_right (fun h => (Finset.ssubset_iff_subset_ne.mp h).2 (Finset.Subset.antisymm hb' hr'))⟩

theorem fork_same {n : Nat} (G : List Gate) (l : Tree n)
    (hL : Valid G l) (hl : l.readOnce) (g : Word n → Bool) (b : Bool)
    (u v : Nat) (hu : u∈l.tags) (hv : v∈l.tags)
    (hEval : ∀ x, g x=op b (val G u x) (val G v x)) :
    supp g ⊆ l.vars := by
  obtain ⟨A,hA,_,ha,ha',_⟩ := locate G l hL hl u hu
  obtain ⟨B,hB,_,hb,hb',_⟩ := locate G l hL hl v hv
  exact (binary_support G g b A B hA hB u v ha hb hEval).trans (Finset.union_subset ha' hb')

theorem classify {n : Nat} (G : List Gate) (T : Tree n) (g : Word n → Bool)
    (hR : T.readOnce) (hV : Valid G T) (hS : supp g=T.vars) (hne : g≠T.eval)
    (b : Bool) (u v : Nat) (hu : u∈T.tags) (hv : v∈T.tags)
    (hEval : ∀ x, g x=op b (val G u x) (val G v x)) : Companion T g := by
  have vEq := (valid_root G T hV).2
  by_cases hu' : u=T.root
  · refine from_top G T g hR hV hS hne b v hv (fun x => ?_)
    rw [hEval,hu',← vEq x]
  by_cases hv' : v=T.root
  · refine from_top G T g hR hV hS hne b u hu (fun x => ?_)
    rw [hEval,hv',← vEq x,op_comm]
  cases T with
  | leaf i => exact (hu' (Finset.mem_singleton.mp hu)).elim
  | node w p l r =>
    change supp g=l.vars∪r.vars at hS
    obtain ⟨hl,hr,hd⟩ := hR
    have hL := hV.2.1
    have hRn := hV.2.2
    have H (x : Word n) : g x=op b (l.eval x) (r.eval x) := by
      have ha := Finset.mem_union.mp ((Finset.mem_insert.mp hu).resolve_left hu')
      have hb := Finset.mem_union.mp ((Finset.mem_insert.mp hv).resolve_left hv')
      rcases ha with ha|ha <;> rcases hb with hb|hb
      · have h := fork_same G l hL hl g b u v ha hb hEval
        rw [hS] at h
        have e := strict_side l.vars r.vars hd r.vars_ne
        exact ((Finset.ssubset_iff_subset_ne.mp e).2
          (Finset.Subset.antisymm Finset.subset_union_left h)).elim
      · obtain ⟨he,he'⟩ := fork_split G l r hL hRn hl hr hd g b hS u v ha hb hEval
        rw [hEval,he,he',← (valid_root G l hL).2 x,← (valid_root G r hRn).2 x]
      · have hSw : supp g=r.vars∪l.vars := hS.trans (Finset.union_comm _ _)
        have hSwap (x : Word n) : g x=op b (val G v x) (val G u x) := by rw [hEval,op_comm]
        obtain ⟨he,he'⟩ := fork_split G r l hRn hL hr hl hd.symm g b hSw u v ha hb
          (fun x => hEval x)
        rw [hEval,he,he',← (valid_root G l hL).2 x,← (valid_root G r hRn).2 x,op_comm]
      · have h := fork_same G r hRn hr g b u v ha hb hEval
        rw [hS,Finset.union_comm] at h
        have e := strict_side r.vars l.vars hd.symm l.vars_ne
        exact ((Finset.ssubset_iff_subset_ne.mp e).2
          (Finset.Subset.antisymm Finset.subset_union_left h)).elim
    have hp : p≠b := by
      intro he
      apply hne
      funext x
      exact (H x).trans (by simp [Tree.eval,he])
    exact ⟨.node 0 b l r,⟨hl,hr,hd⟩,funext fun x => (H x).symm,rfl,
      l.vars,r.vars,l.vars_ne,r.vars_ne,hd,fun _ a => a,fun i j => swap_graph w 0 p b l r hd hp i j⟩

theorem large_support {n : Nat} (f g : Word n → Bool) (hne : f≠g) (h : (supp f).Nonempty)
    (he : supp g=supp f) (hf : Monotone f) (hg : Monotone g) : 2≤(supp f).card := by
  by_contra! hn
  have hC := Finset.card_pos.mpr h
  have hC' : (supp f).card=1 := by omega
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hC'
  exact hne ((unique_small f i hi hf).trans (unique_small g i (he.trans hi) hg).symm)

theorem sorted_case {n : Nat} (G : List Gate) (u v : Nat) (f g : Word n → Bool)
    (hG : Good (n+2) G) (hu : u<v) (hv : v<n+2+G.length)
    (hLen : G.length≤(supp f).card)
    (hf : ∀ x, val G u x=f x) (hg : ∀ x, val G v x=g x)
    (hN : (supp f).Nonempty) (hs : supp g=supp f) (hne : f≠g)
    (hfM : Monotone f) (hgM : Monotone g) :
    Fit ((supp f).card-1) f f ∧ Fit ((supp f).card-1) g g ∧
      ∃ A B : Finset (Fin n), A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A∪B ⊆ supp f ∧
        ∀ i j, (¬ (Meets f i j ↔ Meets g i j)) ↔ Cross A B i j := by
  have hC := large_support f g hne hN hs hfM hgM
  let m := u+1-(n+2)
  let L := G.take m
  have hm : m ≤ G.length := by dsimp [m]; omega
  have hL : L.length=m := by simp [L,List.length_take,Nat.min_eq_left hm]
  have hG' : G=L++(G.drop m) := (List.take_append_drop m G).symm
  have hGood : Good (n+2) L := good_left (hG' ▸ hG)
  have hU : u<n+2+L.length := by rw [hL]; dsimp [m]; omega
  have hEv (x : Word n) : val L u x=f x := by
    rw [← val_keep L (G.drop m) u hU x,← hG',hf]
  have hBound : L.length≤(supp f).card-1 := by rw [hL]; dsimp [m]; omega
  obtain ⟨hSize,T,hRoot,hTE,hR,hV,hVars,hAll⟩ := tree_output L u f hGood hEv hBound hN
  have hPos : 0 < m := by omega
  have hv' : v=n+2+L.length := by dsimp [m] at hL hPos; omega
  have hGSize : G.length=m+1 := by omega
  have hOne : (G.drop m).length=1 := by simp [hGSize]
  have one (K : List Gate) (h : K.length=1) : ∃ θ, K=[θ] := by
    cases K with
    | nil => simp at h
    | cons a K =>
      have he : K.length=0 := by change K.length+1=1 at h; omega
      exact ⟨a,congrArg (List.cons a) (List.length_eq_zero_iff.mp he)⟩
  obtain ⟨θ,hθ⟩ := one (G.drop m) hOne
  have hApp : G=L++[θ] := hG'.trans (congrArg (L++ ·) hθ)
  have hEval (x : Word n) : val (L++[θ]) (n+2+L.length) x=g x := by
    rw [← hApp,← hv',hg]
  have hNe : g≠T.eval := by rwa [hTE,ne_comm]
  have hSup : supp g=T.vars := hs.trans hVars.symm
  obtain ⟨b,a,c,ha,hc,hOp⟩ := last_pair L θ T g (hApp ▸ hG) hV hR hAll hSup hNe hgM hEval
  obtain ⟨U,hUR,hUE,hUV,A,B,hA,hB,hSep,hUn,hGraph⟩ :=
    classify L T g hR hV hSup hNe b a c ha hc hOp
  refine ⟨hTE ▸ fit_tree T hR (supp f).card (congrArg Finset.card hVars),
    hUE ▸ fit_tree U hUR (supp f).card (congrArg Finset.card (hUV.trans hVars)),
    A,B,hA,hB,hSep,hVars ▸ hUn,fun i j => ?_⟩
  have h := hGraph i j
  rw [links_meets T hR,links_meets U hUR,hTE,hUE] at h
  exact h

theorem main {n : Nat} (f g : Word n → Bool) (hN : (supp f).Nonempty) (hS : supp g=supp f)
    (hne : f≠g) (hf : Monotone f) (hg : Monotone g) (h : Fit (supp f).card f g) :
    Fit ((supp f).card-1) f f ∧ Fit ((supp f).card-1) g g ∧
      ∃ A B : Finset (Fin n), A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A∪B ⊆ supp f ∧
        ∀ i j, (¬ (Meets f i j ↔ Meets g i j)) ↔ Cross A B i j := by
  obtain ⟨C,hC,hBack,hLen,u,v,hEval⟩ := h
  have hG : Good (n+2) C.gates := ⟨hC,hBack⟩
  have hu : u.val≠v.val := by
    intro he
    apply hne
    funext x
    exact (hEval x).1.symm.trans (he.symm ▸ (hEval x).2)
  rcases lt_or_gt_of_ne hu with hL|hR
  · exact sorted_case C.gates u.val v.val f g hG hL v.isLt hLen
      (fun x => (hEval x).1) (fun x => (hEval x).2) hN hS hne hf hg
  · have hBound : C.gates.length≤(supp g).card := hS.symm ▸ hLen
    obtain ⟨h₁,h₂,A,B,hA,hB,hD,hUn,hGraph⟩ := sorted_case C.gates v.val u.val g f hG hR u.isLt
      hBound (fun x => (hEval x).2) (fun x => (hEval x).1) (hS.symm ▸ hN) hS.symm hne.symm hg hf
    refine ⟨hS ▸ h₂,hS ▸ h₁,A,B,hA,hB,hD,hS ▸ hUn,fun i j => ?_⟩
    constructor
    · intro hh
      exact (hGraph i j).mp (fun h => hh h.symm)
    · intro hh h
      exact (hGraph i j).mpr hh h.symm

theorem decidable_eq_agree {n : Nat} :
    (fun a b : Fin n => Classical.propDecidable (a=b)) = (inferInstance : DecidableEq (Fin n)) := by
  funext a b
  exact Subsingleton.elim _ _

theorem update_agree {n : Nat} (x : Word n) (i : Fin n) (b : Bool) :
    (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
     Function.update x i b) = Function.update x i b := by
  exact congrArg (fun d : DecidableEq (Fin n) => @Function.update (Fin n) (fun _ => Bool) d x i b)
    decidable_eq_agree

theorem union_agree {n : Nat} (A B : Finset (Fin n)) :
    (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
     A∪B) = A∪B := by
  exact congrArg (fun d : DecidableEq (Fin n) => @max (Finset (Fin n)) (@Finset.instMax (Fin n) d) A B)
    decidable_eq_agree

theorem supp_agree {n : Nat} (f : Word n → Bool) :
    (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
     (Finset.univ : Finset (Fin n)).filter (fun i => ∃ x : Fin n → Bool, f x ≠ f (Function.update x i (!(x i))))) =
      supp f := by
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_supp]
  apply exists_congr
  intro x
  rw [update_agree]

theorem mono_agree {n : Nat} (f : Word n → Bool) :
    (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
     ∀ (x : Fin n → Bool) (i : Fin n), f x=true → f (Function.update x i true)=true) →
      Monotone f := by
  intro h
  apply inc_mono
  intro x i hx
  have he := h x i hx
  rw [update_agree] at he
  exact he

theorem meets_agree {n : Nat} (f : Word n → Bool) (i j : Fin n) :
    (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
     i ≠ j ∧ ∃ x : Fin n → Bool, x i=true ∧ x j=true ∧ f x=true ∧
       ∀ a : Fin n, x a=true → f (Function.update x a false)=false) ↔ Meets f i j := by
  simp only [Meets,update_agree]

end PEqualNP.Outside.L_lib_2280_aux

theorem PEqualNP.Outside.L_lib_2280 :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (n : Nat) (f g : (Fin n → Bool) → Bool),
  let support := fun (u : (Fin n → Bool) → Bool) =>
    (Finset.univ : Finset (Fin n)).filter (fun i =>
      ∃ x : Fin n → Bool, u x ≠ u (Function.update x i (!(x i))))
  let fit := fun (b : Nat) (u v : (Fin n → Bool) → Bool) =>
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+2) C ∧ C.size ≤ b ∧
      ∃ p q : Fin (n+2+C.size), ∀ x : Fin n → Bool,
        let w := C.wires (List.ofFn x ++ [false,true])
        w.getD p.val false = u x ∧ w.getD q.val false = v x
  let increasing := fun (u : (Fin n → Bool) → Bool) =>
    ∀ (x : Fin n → Bool) (i : Fin n), u x = true → u (Function.update x i true) = true
  let meets := fun (u : (Fin n → Bool) → Bool) (i j : Fin n) =>
    i ≠ j ∧ ∃ x : Fin n → Bool, x i = true ∧ x j = true ∧ u x = true ∧
      ∀ k : Fin n, x k = true → u (Function.update x k false) = false
  let S := support f
  S.Nonempty → support g = S → f ≠ g → increasing f → increasing g →
    fit S.card f g →
      fit (S.card-1) f f ∧ fit (S.card-1) g g ∧
      ∃ A B : Finset (Fin n), A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B ⊆ S ∧
        ∀ i j : Fin n, (¬ (meets f i j ↔ meets g i j)) ↔
          ((i ∈ A ∧ j ∈ B) ∨ (i ∈ B ∧ j ∈ A)) := by
  intro n f g
  dsimp only
  have hf := PEqualNP.Outside.L_lib_2280_aux.supp_agree f
  have hg := PEqualNP.Outside.L_lib_2280_aux.supp_agree g
  rw [hf,hg]
  intro hN hS hn hF hG h
  obtain ⟨h₁,h₂,A,B,hA,hB,hD,hU,hG'⟩ := PEqualNP.Outside.L_lib_2280_aux.main f g hN hS hn
    (PEqualNP.Outside.L_lib_2280_aux.mono_agree f hF) (PEqualNP.Outside.L_lib_2280_aux.mono_agree g hG) h
  refine ⟨h₁,h₂,A,B,hA,hB,hD,?_,fun i j => ?_⟩
  · rwa [PEqualNP.Outside.L_lib_2280_aux.union_agree]
  · rw [PEqualNP.Outside.L_lib_2280_aux.meets_agree f i j,PEqualNP.Outside.L_lib_2280_aux.meets_agree g i j]
    exact hG' i j
