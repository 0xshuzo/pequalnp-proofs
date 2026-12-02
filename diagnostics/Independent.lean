import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_17681.Generation
open PEqualNP.CircuitLowerBounds
abbrev V (n m : ℕ) := Fin n ⊕ Fin m
abbrev Edge (n m : ℕ) := Fin n × Fin m
abbrev Flags {n m : ℕ} (E : Finset (Edge n m)) := {e : Edge n m // e∈E}

def rel {n m} (E : Finset (Edge n m)) : V n m → V n m → Prop
  | .inl p,.inr l => (p,l)∈E
  | .inr l,.inl p => (p,l)∈E
  | _,_ => False
instance {n m} (E : Finset (Edge n m)) (p q : V n m) : Decidable (rel E p q) := by
  cases p <;> cases q <;> unfold rel <;> infer_instance
def squareFree {n m} (E : Finset (Edge n m)) :=
  ∀a b : Fin n, ∀c d : Fin m, a≠b → c≠d → ¬((a,c)∈E ∧ (a,d)∈E ∧ (b,c)∈E ∧ (b,d)∈E)
def neighborhood {n m} (E : Finset (Edge n m)) (v : V n m) := Finset.univ.filter (rel E v)
theorem flipRel {n m} {E : Finset (Edge n m)} (a b : V n m) : rel E a b ↔ rel E b a := by
  cases a <;> cases b <;> rfl
theorem noLoop {n m} (E : Finset (Edge n m)) (a : V n m) : ¬rel E a a := by
  cases a <;> simp [rel]
theorem codegree {n m} {E : Finset (Edge n m)} (sq : squareFree E)
    (a b : V n m) (ab : a≠b) : (neighborhood E a ∩ neighborhood E b).card≤1 := by
  apply Finset.card_le_one.mpr
  intro c hc d hd
  obtain ⟨ac,bc⟩:=Finset.mem_inter.mp hc
  obtain ⟨ad,bd⟩:=Finset.mem_inter.mp hd
  have h₁:=(Finset.mem_filter.mp ac).2
  have h₂:=(Finset.mem_filter.mp ad).2
  have h₃:=(Finset.mem_filter.mp bc).2
  have h₄:=(Finset.mem_filter.mp bd).2
  by_contra cd
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all only [rel, ne_eq, Sum.inl.injEq,Sum.inr.injEq, not_false_eq_true]
  · exact sq _ _ _ _ ab cd ⟨h₁,h₂,h₃,h₄⟩
  · exact sq _ _ _ _ cd ab ⟨h₁,h₃,h₂,h₄⟩

def leftEnd {n m} (e : Edge n m) : V n m := .inl e.1
def rightEnd {n m} (e : Edge n m) : V n m := .inr e.2
def flag {n m} (e : Edge n m) (q : V n m) := decide (q=leftEnd e ∨ q=rightEnd e)
def pick {n m} : V n m →Bool | .inl _=>true | .inr _=>false
def key {n m} (b:Bool) (e:Edge n m) := if b then leftEnd e else rightEnd e
def value {n m} (b:Bool) (e:Edge n m) := if b then rightEnd e else leftEnd e
theorem recover {n m} (b:Bool) (e f:Edge n m) (hk:key b e=key b f) (hv:value b e=value b f) : e=f := by
  cases b <;> apply Prod.ext <;> simp_all [key,value,leftEnd,rightEnd]
theorem own {n m} {E : Finset (Edge n m)} {c j : V n m} {e : Edge n m}
    (cj : rel E c j) (ce : flag e c=true) (je : flag e j=true) :
    key (pick c) e=c ∧ value (pick c) e=j := by
  have ne : c≠j := fun h=>noLoop E j (h ▸ cj)
  simp only [flag,decide_eq_true_eq] at ce je
  rcases ce with rfl|rfl <;> rcases je with rfl|rfl <;> simp_all [pick,key,value,leftEnd,rightEnd]

theorem narrow {n m} {E : Finset (Edge n m)} (sq : squareFree E) (A B : Finset (V n m))
    (ok : ∀a∈A,∀b∈B,rel E a b) : A.card≤1 ∨ B.card≤1 := by
  by_cases small : A.card≤1
  · exact Or.inl small
  obtain ⟨a,ha,b,hb,ab⟩:=Finset.one_lt_card.mp (Nat.lt_of_not_ge small)
  right
  apply (Finset.card_le_card (t:=neighborhood E a ∩ neighborhood E b) _).trans (codegree sq a b ab)
  intro x hx
  exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok a ha x hx⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok b hb x hx⟩⟩
end PEqualNP.Outside.L_meta_17681.Generation

namespace PEqualNP.Outside.L_meta_17681.Generation
inductive GateView (α : Type) (w : ℕ) where
  | zero
  | input (q : α)
  | meet (a b : ℕ) (ha:a<w) (hb:b<w)
  | join (a b : ℕ) (ha:a<w) (hb:b<w)
structure Tape (α : Type) where
  view : ∀w,GateView α w
  ors : Finset ℕ
  ands : Finset ℕ
  orMem : ∀w a b ha hb, view w=.join a b ha hb → w∈ors
  andMem : ∀w a b ha hb, view w=.meet a b ha hb → w∈ands
namespace Tape
variable {α : Type} [DecidableEq α]
def eval (D : Tape α) (x : α→Bool) (w : ℕ) : Bool :=
  match D.view w with
  | .zero => false
  | .input q => x q
  | .meet a b _ _ => D.eval x a && D.eval x b
  | .join a b _ _ => D.eval x a || D.eval x b
termination_by w
def raw (D : Tape α) (w : ℕ) : Finset α :=
  match D.view w with
  | .zero => ∅
  | .input q => {q}
  | .meet .. => ∅
  | .join a b _ _ => D.raw a ∪ D.raw b
termination_by w
def Meet (D : Tape α) (w : ℕ) := ∃a b, ∃ha:a<w,∃hb:b<w,D.view w=.meet a b ha hb
theorem firstRead (D : Tape α) (x : α→Bool) (k : ℕ) (quiet : ∀j,D.Meet j → j<k → D.eval x j=false) :
    ∀w,w<k → D.eval x w=true → ∃j∈D.raw w,x j=true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro wk hit
    rw [raw]
    cases h:D.view w with
    | zero => rw [eval,h] at hit; contradiction
    | input q => exact ⟨q,by simp,by simpa only [eval,h] using hit⟩
    | meet a b ha hb => exact (by have z:=quiet w ⟨a,b,ha,hb,h⟩ wk; simp_all : False).elim
    | join a b ha hb =>
      rw [eval,h,Bool.or_eq_true] at hit
      rcases hit with x|y
      · obtain ⟨j,hj,t⟩:=ih a ha (lt_trans ha wk) x
        exact ⟨j,Finset.mem_union_left _ hj,t⟩
      · obtain ⟨j,hj,t⟩:=ih b hb (lt_trans hb wk) y
        exact ⟨j,Finset.mem_union_right _ hj,t⟩
theorem fires (D : Tape α) (x:α→Bool) (w:ℕ) : ∀q∈D.raw w, x q=true → D.eval x w=true := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    rw [raw,eval]
    cases h:D.view w with
    | zero => simp
    | input q => simp
    | meet a b ha hb => simp
    | join a b ha hb =>
      intro q hq hqv
      rcases Finset.mem_union.mp hq with l|r
      · simp [ih a ha q l hqv]
      · simp [ih b hb q r hqv]
end Tape
end PEqualNP.Outside.L_meta_17681.Generation

namespace PEqualNP.Outside.L_meta_17681.Generation.Anchor
variable {α : Type} [DecidableEq α]
def Admission (F : ℕ → Finset α) (O : Finset ℕ) := ∀ w,
  (F w).card ≤ 1 ∨ (∃ i<w, F w ⊆ F i) ∨
  (w∈O ∧ ∃ a<w, ∃ b<w, F w ⊆ F a ∪ F b)
theorem thinout (F : ℕ → Finset α) (O : Finset ℕ) (h : Admission F O) (z : α) (N : ℕ) :
    ∃ R : Finset α, R.card ≤ (O.filter (·<N)).card ∧ z∉R ∧ ∀ i<N, (F i \ R).card ≤ 1 := by
  classical
  induction N with
  | zero => exact ⟨∅,by simp,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨R,hR,hz,prior⟩ := ih
    have sub : O.filter (·<n) ⊆ O.filter (·<n+1) :=
      fun i hi => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,by have := (Finset.mem_filter.mp hi).2;omega⟩
    have keep (small : (F n \ R).card ≤ 1) :
        ∃ R' : Finset α, R'.card ≤ (O.filter (·<n+1)).card ∧ z∉R' ∧ ∀ i<n+1, (F i \ R').card ≤ 1 :=
      ⟨R,hR.trans (Finset.card_le_card sub),hz,fun i hi => by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
        · exact prior _ hi
        · exact small⟩
    by_cases tiny : (F n \ R).card ≤ 1
    · exact keep tiny
    obtain h0|⟨a,ha,hs⟩|⟨ho,a,ha,b,hb,hu⟩ := h n
    · exact keep ((Finset.card_le_card Finset.sdiff_subset).trans h0)
    · apply keep
      exact (Finset.card_le_card (Finset.sdiff_subset_sdiff hs (Finset.Subset.refl _))).trans (prior a ha)
    · have all : F n \ R ⊆ (F a \ R) ∪ (F b \ R) := by
        intro i hi
        obtain ⟨good,old⟩ := Finset.mem_sdiff.mp hi
        rcases Finset.mem_union.mp (hu good) with hx|hx
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,old⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,old⟩)
      have two : (F n \ R).card ≤ 2 :=
        (Finset.card_le_card all).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add (prior a ha) (prior b hb)))
      have ex : ∃ x ∈ F n \ R, x ≠ z := by
        obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge tiny)
        by_cases h : x=z
        · exact ⟨y,hy,fun e => hxy (h.trans e.symm)⟩
        · exact ⟨x,hx,h⟩
      obtain ⟨x,hx,hne⟩ := ex
      have ns : O.filter (·<n+1) = insert n (O.filter (·<n)) := by
        ext i
        simp only [Finset.mem_filter,Finset.mem_insert]
        constructor
        · rintro ⟨hi,lt⟩
          by_cases eq : i=n
          · exact Or.inl eq
          · exact Or.inr ⟨hi,by omega⟩
        · rintro (rfl|⟨hi,lt⟩)
          · exact ⟨ho,by omega⟩
          · exact ⟨hi,by omega⟩
      have card : (O.filter (·<n+1)).card = (O.filter (·<n)).card+1 := by rw [ns];simp
      refine ⟨insert x R, (Finset.card_insert_le ..).trans (by omega), by simpa [hz] using Ne.symm hne, ?_⟩
      intro i hi
      have eq : F i \ insert x R = (F i \ R).erase x := by ext u; simp;tauto
      rw [eq]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
      · exact (Finset.card_le_card (Finset.erase_subset ..)).trans (prior _ hi)
      · rw [Finset.card_erase_of_mem hx];omega

theorem many (F : ℕ → Finset α) (O : Finset ℕ) (h : Admission F O) (z : α)
    (roots : Finset ℕ) (N : ℕ) (before : ∀ i∈roots, i<N) :
    (roots.biUnion F).card ≤ O.card + roots.card := by
  classical
  obtain ⟨R,size,_,tiny⟩:=thinout F O h z N
  have contain : roots.biUnion F ⊆ R ∪ roots.biUnion (fun i=>F i \ R) := by
    intro x hx
    by_cases inR : x∈R
    · exact Finset.mem_union_left _ inR
    · obtain ⟨i,hi,hx⟩:=Finset.mem_biUnion.mp hx
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_sdiff.mpr ⟨hx,inR⟩⟩)
  have past := size.trans (Finset.card_filter_le ..)
  have sum : (∑i∈roots,(F i \ R).card) ≤ ∑_i∈roots,1 :=
    Finset.sum_le_sum (fun i hi=>tiny i (before i hi))
  have small := (Finset.card_biUnion_le).trans sum
  simp at small
  exact (Finset.card_le_card contain).trans ((Finset.card_union_le ..).trans (Nat.add_le_add past small))

def primitiveGraph (P : ℕ → Finset α) (O : Finset ℕ) := ∀ w,
    (P w).card ≤ 1 ∨ (∃ i < w, P w = P i) ∨
    (w ∈ O ∧ ∃ a < w, ∃ b < w, P w = P a ∪ P b)

def localSupport (P : ℕ → Finset α) (T : Finset α) (w : ℕ) := if P w ⊆ T then P w else ∅
def multi (P : ℕ → Finset α) (O : Finset ℕ) (T : Finset α) :=
  O.filter fun w=>P w ⊆ T ∧ 2≤(P w).card

theorem localRoots (P : ℕ → Finset α) (O : Finset ℕ) (graph : primitiveGraph P O)
    (T : Finset α) (roots : Finset ℕ) (N : ℕ) (z : α) (before : ∀ i∈roots, i<N)
    (inside : ∀ i∈roots, P i ⊆ T) :
    (roots.biUnion P).card ≤ (multi P O T).card + roots.card := by
  classical
  have ok : Admission (localSupport P T) (multi P O T) := by
    intro w
    by_cases here : P w ⊆ T
    · by_cases small : (P w).card≤1
      · exact Or.inl (by simpa [localSupport,here] using small)
      · rcases graph w with base|⟨a,ha,eq⟩|⟨pay,a,ha,b,hb,eq⟩
        · exact False.elim (small base)
        · exact Or.inr (Or.inl ⟨a,ha,by simp [localSupport,eq]⟩)
        · have ap : P a ⊆ T := fun _ h=>here (eq ▸ Finset.mem_union_left _ h)
          have bp : P b ⊆ T := fun _ h=>here (eq ▸ Finset.mem_union_right _ h)
          exact Or.inr (Or.inr ⟨Finset.mem_filter.mpr ⟨pay,here,by omega⟩,a,ha,b,hb,
            by simp only [localSupport,if_pos here,if_pos ap,if_pos bp]; rw [eq]⟩)
    · exact Or.inl (by simp [localSupport,here])
  have same : roots.biUnion P = roots.biUnion (localSupport P T) := by
    ext x
    simp only [Finset.mem_biUnion]
    exact exists_congr fun i=> and_congr_right (fun hi=>by simp [localSupport,inside i hi])
  rw [same]
  exact many _ _ ok z roots N before

theorem separate (P : ℕ → Finset α) (O : Finset ℕ) (T U : Finset α)
    (codegree : (T ∩ U).card ≤ 1) : Disjoint (multi P O T) (multi P O U) := by
  rw [Finset.disjoint_left]
  intro w ht hu
  obtain ⟨_,t,k⟩:=Finset.mem_filter.mp ht
  obtain ⟨_,u,_⟩:=Finset.mem_filter.mp hu
  have sub : P w ⊆ T∩U := fun _ h=>Finset.mem_inter.mpr ⟨t h,u h⟩
  have bound:=(Finset.card_le_card sub).trans codegree
  omega
end PEqualNP.Outside.L_meta_17681.Generation.Anchor
namespace PEqualNP.Outside.L_meta_17681.Generation
theorem fibers {α β : Type} [DecidableEq α] [DecidableEq β] [Fintype β] (s : Finset α) (f : α→β) :
    (∑b:β,(s.filter (fun a=>f a=b)).card)=s.card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  simp

private theorem portImage {α β : Type} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (r : Finset ℕ) (label : α→β) (P : ℕ→Finset β) (port : α→ℕ)
    (used : ∀e∈s, port e∈r) (readVal : ∀e∈s, label e∈P (port e)) :
    s.image label ⊆ r.biUnion P := by
  intro x hx
  obtain ⟨e,he,eqx⟩ : ∃ e∈s, label e=x := Finset.mem_image.mp hx
  rw [←eqx]
  exact Finset.mem_biUnion.mpr ⟨port e,used e he,readVal e he⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem chargedRaw {Pin Flag : Type} [Fintype Pin] [Fintype Flag] [DecidableEq Pin] [DecidableEq Flag]
    (seed : Pin) (pick : Pin→Bool) (neighbor : Pin→Finset Pin)
    (codegree : ∀c d, c≠d → (neighbor c ∩ neighbor d).card≤1)
    (key val : Bool→Flag→Pin)
    (injectFlag : ∀ b e f, key b e=key b f → val b e=val b f → e=f)
    (P : ℕ→Finset Pin) (O A : Finset ℕ) (graph : Anchor.primitiveGraph P O) (owner : Flag→ℕ)
    (center : ℕ→Pin) (arm : ℕ→ℕ)
    (paid : ∀e, owner e∈A)
    (inside : ∀e, P (arm (owner e)) ⊆ neighbor (center (owner e)))
    (touch : ∀e, key (pick (center (owner e))) e=center (owner e) ∧
                  val (pick (center (owner e))) e ∈ P (arm (owner e))) :
    (Finset.univ : Finset Flag).card ≤ A.card + (O.filter fun w=>2≤(P w).card).card := by
  classical
  let jobs := (Finset.univ : Finset Flag).image owner
  let assigned := fun (c:Pin)=>(Finset.univ : Finset Flag).filter fun e=>center (owner e)=c
  let gs := fun (c:Pin)=>jobs.filter (fun g=>center g=c)
  let charge := fun (c:Pin)=>Anchor.multi P O (neighbor c)
  have byCenter (c : Pin) : (assigned c).card ≤ (charge c).card + (gs c).card := by
    let r := (gs c).image arm
    let b := pick c
    have inj : Set.InjOn (val b) (assigned c : Set Flag) := by
      intro e he f hf eq
      have ce:=(Finset.mem_filter.mp he).2
      have cf:=(Finset.mem_filter.mp hf).2
      have k1:=(touch e).1
      have k2:=(touch f).1
      rw [ce] at k1
      rw [cf] at k2
      exact injectFlag b e f (k1.trans k2.symm) eq
    have reach : (assigned c).image (val b) ⊆ r.biUnion P := by
      refine portImage (assigned c) r (val b) P (fun e=>arm (owner e)) ?_ ?_
      · intro e he
        have ce : center (owner e)=c := (Finset.mem_filter.mp he).2
        have j : owner e∈jobs := Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩
        exact Finset.mem_image.mpr ⟨owner e,Finset.mem_filter.mpr ⟨j,ce⟩,rfl⟩
      · intro e he
        have ce : center (owner e)=c := (Finset.mem_filter.mp he).2
        have valHit:=(touch e).2
        rw [ce] at valHit
        exact valHit
    have enclosed : ∀w∈r,P w ⊆ neighbor c := by
      intro w hw
      obtain ⟨g,hg,eqw⟩:=Finset.mem_image.mp hw
      rw [←eqw]
      obtain ⟨j,ce⟩:=Finset.mem_filter.mp hg
      obtain ⟨e,_,eqg⟩:=Finset.mem_image.mp j
      rw [←eqg] at ce ⊢
      simpa only [ce] using inside e
    have bound:=Anchor.localRoots P O graph (neighbor c)
      r (r.sup id + 1) seed (fun i hi=>Nat.lt_succ_of_le (Finset.le_sup (f:=id) hi)) enclosed
    calc
      (assigned c).card = ((assigned c).image (val b)).card := (Finset.card_image_of_injOn inj).symm
      _ ≤ (r.biUnion P).card := Finset.card_le_card reach
      _ ≤ (charge c).card+r.card := bound
      _ ≤ (charge c).card+(gs c).card := Nat.add_le_add_left Finset.card_image_le _
  have split : (Finset.univ.biUnion charge).card=∑ c:Pin,(charge c).card := by
    rw [Finset.card_biUnion (by
      intro c _ d _ ne
      apply Anchor.separate
      exact codegree c d ne)]
  have sub : Finset.univ.biUnion charge ⊆ O.filter fun w=>2≤(P w).card := by
    intro w hw
    obtain ⟨c,_,wh⟩:=Finset.mem_biUnion.mp hw
    obtain ⟨pay,_,two⟩:=Finset.mem_filter.mp wh
    exact Finset.mem_filter.mpr ⟨pay,two⟩
  have jsub : jobs ⊆ A := by
    intro g hg
    obtain ⟨e,_,eqg⟩:=Finset.mem_image.mp hg
    exact eqg ▸ paid e
  have total:= Finset.sum_le_sum (s:=Finset.univ) (fun c _=>byCenter c)
  have flags : (∑ c:Pin,(assigned c).card)=(Finset.univ : Finset Flag).card := by
    exact fibers Finset.univ (fun e:Flag=>center (owner e))
  have gsSize : (∑ c:Pin,(gs c).card)=jobs.card := fibers jobs center
  rw [Finset.sum_add_distrib,flags,gsSize,←split] at total
  have jc:=Finset.card_le_card jsub
  have oc:=Finset.card_le_card sub
  omega
end PEqualNP.Outside.L_meta_17681.Generation

namespace PEqualNP.Outside.L_meta_17681.Generation
open Tape
variable {n m : ℕ} (E : Finset (Edge n m)) (D : Tape (V n m))
def onlyOne (w:ℕ) := ∀e∈E,∀f∈E,D.eval (flag e) w=true → D.eval (flag f) w=true → e=f
def relaxed := ∀w a b ha hb,D.view w=.meet a b ha hb →
    (∀i∈D.raw a,∀j∈D.raw b,rel E i j) ∨ onlyOne E D w

theorem rawGraph : Anchor.primitiveGraph D.raw D.ors := by
  intro w
  rw [Tape.raw]
  cases h:D.view w with
  | zero => simp
  | input q => simp
  | meet a b ha hb => simp
  | join a b ha hb => exact Or.inr (Or.inr ⟨D.orMem _ _ _ _ _ h,a,ha,b,hb,rfl⟩)

theorem starCosts (sq : squareFree E) (good : relaxed E D) (v:ℕ) (empty:D.raw v=∅)
    (all : ∀e∈E,D.eval (flag e) v=true) (nonempty:E.Nonempty)
    (rawPins : ∀q:V n m,∃w,D.raw w={q}) :
    E.card ≤ D.ands.card+(D.ors.filter fun w=>2≤(D.raw w).card).card := by
  classical
  have event (e:Flags E) : ∃w,D.Meet w ∧ D.eval (flag e.val) w=true := by
    by_contra no
    have quiet : ∀j,D.Meet j → j<v+1 → D.eval (flag e.val) j=false :=
      fun j hj _ => Bool.eq_false_iff.mpr (fun h=>no ⟨j,hj,h⟩)
    obtain ⟨i,hi,_⟩:=D.firstRead (flag e.val) (v+1) quiet v (by omega) (all _ e.property)
    simp [empty] at hi
  let owner (e:Flags E):=Nat.find (event e)
  have learn (e:Flags E) : D.Meet (owner e) ∧ D.eval (flag e.val) (owner e)=true := Nat.find_spec (event e)
  obtain ⟨seed,seedMem⟩:=nonempty
  have select (k:ℕ) : ∃c:V n m, ∃t:ℕ, ∀e:Flags E,owner e=k →
      D.raw t⊆neighborhood E c ∧ key (pick c) e.val=c ∧ value (pick c) e.val∈D.raw t := by
    by_cases active:∃e:Flags E,owner e=k
    · obtain ⟨e,he⟩:=active
      obtain ⟨a,b,ha,hb,view⟩:D.Meet k:=he ▸ (learn e).1
      have reads (f:Flags E) (hf:owner f=k) :
          (∃i∈D.raw a, flag f.val i=true) ∧ (∃j∈D.raw b,flag f.val j=true) := by
        have quiet : ∀j,D.Meet j→j<k→D.eval (flag f.val) j=false := by
          intro j hj lt
          apply Bool.eq_false_iff.mpr
          intro yes
          have seen : owner f≤j := Nat.find_min' (event f) ⟨hj,yes⟩
          omega
        have hit : D.eval (flag f.val) k=true := hf ▸ (learn f).2
        rw [Tape.eval,view,Bool.and_eq_true] at hit
        exact ⟨D.firstRead _ _ quiet a ha hit.1,D.firstRead _ _ quiet b hb hit.2⟩
      rcases good _ _ _ _ _ view with clean|single
      · obtain ⟨⟨u,hu,_⟩,⟨z,hz,_⟩⟩:=reads e he
        have side (p q:ℕ) (c:V n m) (hc:c∈D.raw p) (few:(D.raw p).card≤1)
            (compat:∀i∈D.raw p,∀j∈D.raw q,rel E i j)
            (extract:∀f:Flags E,owner f=k→(∃i∈D.raw p,flag f.val i=true)∧(∃j∈D.raw q,flag f.val j=true)) :
            ∀f:Flags E,owner f=k→ D.raw q⊆neighborhood E c ∧ key (pick c) f.val=c ∧ value (pick c) f.val∈D.raw q := by
          intro f hf
          obtain ⟨⟨i,hi,onI⟩,⟨j,hj,onJ⟩⟩:=extract f hf
          have eq:=Finset.card_le_one.mp few i hi c hc
          subst i
          obtain ⟨h₁,h₂⟩:=own (compat c hc j hj) onI onJ
          exact ⟨fun y hy=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,compat c hc y hy⟩,h₁,h₂ ▸ hj⟩
        rcases narrow sq _ _ clean with l|r
        · exact ⟨u,b,side a b u hu l clean reads⟩
        · exact ⟨z,a,side b a z hz r (fun i hi j hj=>(flipRel _ _).mp (clean j hj i hi)) (fun f hf=>(reads f hf).symm)⟩
      · obtain ⟨t,rawt⟩:=rawPins (rightEnd e.val)
        refine ⟨leftEnd e.val,t,?_⟩
        intro f hf
        have eq:f=e := Subtype.ext (single _ f.property _ e.property (hf ▸ (learn f).2) (he ▸ (learn e).2))
        subst f
        rw [rawt]
        refine ⟨?_,rfl,Finset.mem_singleton_self _⟩
        intro j hj
        have eq:=Finset.mem_singleton.mp hj
        subst j
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.property⟩
    · exact ⟨leftEnd seed,0,fun e he=>False.elim (active ⟨e,he⟩)⟩
  choose c arm cert using select
  have paid (e:Flags E) : owner e∈D.ands := by
    obtain ⟨a,b,ha,hb,h⟩:=(learn e).1
    exact D.andMem _ _ _ _ _ h
  have price:=chargedRaw (leftEnd seed) pick (neighborhood E) (codegree sq)
    (fun b (e:Flags E)=>key b e.val) (fun b (e:Flags E)=>value b e.val)
    (fun b e f h₁ h₂=>Subtype.ext (recover b e.val f.val h₁ h₂))
    D.raw D.ors D.ands (rawGraph D) owner c arm paid
    (fun e=>(cert (owner e) e rfl).1) (fun e=>(cert (owner e) e rfl).2)
  simpa only [Finset.card_univ,Fintype.card_coe] using price
end PEqualNP.Outside.L_meta_17681.Generation

namespace PEqualNP.Outside.L_meta_17681.Generation
open Tape
variable {n m : ℕ} (E M:Finset (Edge n m)) (D:Tape (V n m))
def matched (w:ℕ) : Finset (Flags M) := Finset.univ.filter fun e=>D.eval (flag e.val) w=true
def chosen (w:ℕ) : Finset (Flags M) := if (D.raw w).card≤1 then matched M D w else ∅
theorem matchCosts (sq:squareFree E) (good:relaxed E D) (sub:M⊆E)
    (li:Set.InjOn Prod.fst (M:Set (Edge n m))) (ri:Set.InjOn Prod.snd (M:Set (Edge n m)))
    (v:ℕ) (empty:D.raw v=∅) (all:∀e∈E,D.eval (flag e) v=true) :
    M.card ≤ (D.ors.filter (fun w=>(D.raw w).card≤1)).card + 1 := by
  classical
  by_cases ne:M.Nonempty
  · obtain ⟨e,he⟩:=ne
    let seed:Flags M:=⟨e,he⟩
    have admission:Anchor.Admission (chosen M D) (D.ors.filter (fun w=>(D.raw w).card≤1)) := by
      intro w
      by_cases ok:(D.raw w).card≤1
      · cases view:D.view w with
        | zero =>
          left
          have z:matched M D w=∅ := by ext f; simp [matched,Tape.eval,view]
          simp [chosen,ok,z]
        | input q =>
          left
          rw [chosen,if_pos ok,Finset.card_le_one]
          intro f hf g hg
          have a:=(Finset.mem_filter.mp hf).2
          have b:=(Finset.mem_filter.mp hg).2
          rw [Tape.eval,view] at a b
          cases q with
          | inl p =>
            have eq₁:p=f.val.1 := by simpa [flag,leftEnd,rightEnd] using a
            have eq₂:p=g.val.1 := by simpa [flag,leftEnd,rightEnd] using b
            exact Subtype.ext (li f.property g.property (eq₁.symm.trans eq₂))
          | inr l =>
            have eq₁:l=f.val.2 := by simpa [flag,leftEnd,rightEnd] using a
            have eq₂:l=g.val.2 := by simpa [flag,leftEnd,rightEnd] using b
            exact Subtype.ext (ri f.property g.property (eq₁.symm.trans eq₂))
        | meet a b ha hb =>
          rcases good _ _ _ _ _ view with clean|single
          · have merge (f:Flags M) (hf:f∈matched M D w) : f∈matched M D a ∧ f∈matched M D b := by
              have val:=(Finset.mem_filter.mp hf).2
              rw [Tape.eval,view,Bool.and_eq_true] at val
              exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,val.1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,val.2⟩⟩
            rcases narrow sq _ _ clean with l|r
            · exact Or.inr (Or.inl ⟨a,ha,by simpa [chosen,ok,l] using
                (show matched M D w⊆matched M D a from fun f hf=>(merge f hf).1)⟩)
            · exact Or.inr (Or.inl ⟨b,hb,by simpa [chosen,ok,r] using
                (show matched M D w⊆matched M D b from fun f hf=>(merge f hf).2)⟩)
          · left
            rw [chosen,if_pos ok,Finset.card_le_one]
            intro f hf g hg
            exact Subtype.ext (single _ (sub f.property) _ (sub g.property) (Finset.mem_filter.mp hf).2 (Finset.mem_filter.mp hg).2)
        | join a b ha hb =>
          have eq : D.raw w=D.raw a∪D.raw b := by rw [Tape.raw,view]
          have aa:(D.raw a).card≤1 := (Finset.card_le_card (show D.raw a⊆D.raw a∪D.raw b from fun _ hx=>Finset.mem_union_left _ hx)).trans (eq ▸ ok)
          have bb:(D.raw b).card≤1 := (Finset.card_le_card (show D.raw b⊆D.raw a∪D.raw b from fun _ hx=>Finset.mem_union_right _ hx)).trans (eq ▸ ok)
          refine Or.inr (Or.inr ⟨Finset.mem_filter.mpr ⟨D.orMem _ _ _ _ _ view,ok⟩,a,ha,b,hb,?_⟩)
          simp only [chosen,if_pos ok,if_pos aa,if_pos bb]
          intro f hf
          have t:=(Finset.mem_filter.mp hf).2
          rw [Tape.eval,view,Bool.or_eq_true] at t
          rcases t with l|r
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,l⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,r⟩)
      · left; simp [chosen,ok]
    have top:chosen M D v=Finset.univ := by
      ext f
      simp [chosen,empty,matched,all f.val (sub f.property)]
    have cost:=Anchor.many (chosen M D) _ admission seed {v} (v+1)
      (by intro i hi; obtain rfl:=Finset.mem_singleton.mp hi;omega)
    simpa [top] using cost
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne];simp

theorem sharp (sq:squareFree E) (good:relaxed E D) (sub:M⊆E)
    (li:Set.InjOn Prod.fst (M:Set (Edge n m))) (ri:Set.InjOn Prod.snd (M:Set (Edge n m)))
    (v:ℕ) (empty:D.raw v=∅) (all:∀e∈E,D.eval (flag e) v=true) (nonempty:E.Nonempty)
    (rawPins:∀q:V n m,∃w,D.raw w={q}) : E.card+M.card≤D.ands.card+D.ors.card+1 := by
  classical
  have large:=starCosts E D sq good v empty all nonempty rawPins
  have small:=matchCosts E M D sq good sub li ri v empty all
  let L:=D.ors.filter fun w=>2≤(D.raw w).card
  let S:=D.ors.filter fun w=>(D.raw w).card≤1
  have dis:Disjoint L S := by
    rw [Finset.disjoint_left]
    intro w hl hs
    have a:=(Finset.mem_filter.mp hl).2
    have b:=(Finset.mem_filter.mp hs).2
    omega
  have union:L∪S⊆D.ors := Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..)
  have size:=Finset.card_le_card union
  rw [Finset.card_union_of_disjoint dis] at size
  change E.card≤D.ands.card+L.card at large
  change M.card≤S.card+1 at small
  omega
end PEqualNP.Outside.L_meta_17681.Generation

namespace PEqualNP.Outside.L_meta_17681.Generation
variable {n m:ℕ} (E M:Finset (Edge n m)) (D:Tape (V n m))
def prunes := ∀w a b ha hb,D.view w=.meet a b ha hb →
  (D.raw a).card≤1 ∨ (D.raw b).card≤1 ∨ onlyOne M D w

def groups := ∃ owner:Flags E→ℕ, ∃c:ℕ→V n m,∃arm:ℕ→ℕ,
  (∀e,owner e∈D.ands) ∧ (∀e,D.raw (arm (owner e))⊆neighborhood E (c (owner e))) ∧
  ∀e,key (pick (c (owner e))) e.val=c (owner e) ∧ value (pick (c (owner e))) e.val∈D.raw (arm (owner e))

theorem matchingPruneCosts (good:prunes M D)
    (li:Set.InjOn Prod.fst (M:Set (Edge n m))) (ri:Set.InjOn Prod.snd (M:Set (Edge n m)))
    (v:ℕ) (empty:D.raw v=∅) (all:∀e∈M,D.eval (flag e) v=true) :
    M.card ≤ (D.ors.filter (fun w=>(D.raw w).card≤1)).card + 1 := by
  classical
  by_cases ne:M.Nonempty
  · obtain ⟨e,he⟩:=ne
    let seed:Flags M:=⟨e,he⟩
    have admission:Anchor.Admission (chosen M D) (D.ors.filter (fun w=>(D.raw w).card≤1)) := by
      intro w
      by_cases ok:(D.raw w).card≤1
      · cases view:D.view w with
        | zero =>
          left
          have z:matched M D w=∅ := by ext f; simp [matched,Tape.eval,view]
          simp [chosen,ok,z]
        | input q =>
          left
          rw [chosen,if_pos ok,Finset.card_le_one]
          intro f hf g hg
          have a:=(Finset.mem_filter.mp hf).2
          have b:=(Finset.mem_filter.mp hg).2
          rw [Tape.eval,view] at a b
          cases q with
          | inl p =>
            have eq₁:p=f.val.1 := by simpa [flag,leftEnd,rightEnd] using a
            have eq₂:p=g.val.1 := by simpa [flag,leftEnd,rightEnd] using b
            exact Subtype.ext (li f.property g.property (eq₁.symm.trans eq₂))
          | inr l =>
            have eq₁:l=f.val.2 := by simpa [flag,leftEnd,rightEnd] using a
            have eq₂:l=g.val.2 := by simpa [flag,leftEnd,rightEnd] using b
            exact Subtype.ext (ri f.property g.property (eq₁.symm.trans eq₂))
        | meet a b ha hb =>
          have merge (f:Flags M) (hf:f∈matched M D w) : f∈matched M D a ∧ f∈matched M D b := by
            have val:=(Finset.mem_filter.mp hf).2
            rw [Tape.eval,view,Bool.and_eq_true] at val
            exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,val.1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,val.2⟩⟩
          rcases good _ _ _ _ _ view with l|r|single
          · exact Or.inr (Or.inl ⟨a,ha,by simpa [chosen,ok,l] using
              (show matched M D w⊆matched M D a from fun f hf=>(merge f hf).1)⟩)
          · exact Or.inr (Or.inl ⟨b,hb,by simpa [chosen,ok,r] using
              (show matched M D w⊆matched M D b from fun f hf=>(merge f hf).2)⟩)
          · left
            rw [chosen,if_pos ok,Finset.card_le_one]
            intro f hf g hg
            exact Subtype.ext (single _ f.property _ g.property (Finset.mem_filter.mp hf).2 (Finset.mem_filter.mp hg).2)
        | join a b ha hb =>
          have eq : D.raw w=D.raw a∪D.raw b := by rw [Tape.raw,view]
          have aa:(D.raw a).card≤1 := (Finset.card_le_card (show D.raw a⊆D.raw a∪D.raw b from fun _ hx=>Finset.mem_union_left _ hx)).trans (eq ▸ ok)
          have bb:(D.raw b).card≤1 := (Finset.card_le_card (show D.raw b⊆D.raw a∪D.raw b from fun _ hx=>Finset.mem_union_right _ hx)).trans (eq ▸ ok)
          refine Or.inr (Or.inr ⟨Finset.mem_filter.mpr ⟨D.orMem _ _ _ _ _ view,ok⟩,a,ha,b,hb,?_⟩)
          simp only [chosen,if_pos ok,if_pos aa,if_pos bb]
          intro f hf
          have t:=(Finset.mem_filter.mp hf).2
          rw [Tape.eval,view,Bool.or_eq_true] at t
          rcases t with l|r
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,l⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,r⟩)
      · left; simp [chosen,ok]
    have top:chosen M D v=Finset.univ := by
      ext f
      simp [chosen,empty,matched,all f.val f.property]
    have cost:=Anchor.many (chosen M D) _ admission seed {v} (v+1)
      (by intro i hi; obtain rfl:=Finset.mem_singleton.mp hi;omega)
    simpa [top] using cost
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne];simp

theorem independent (sq:squareFree E) (organization:groups E D) (good:prunes M D) (sub:M⊆E)
    (li:Set.InjOn Prod.fst (M:Set (Edge n m))) (ri:Set.InjOn Prod.snd (M:Set (Edge n m)))
    (v:ℕ) (empty:D.raw v=∅) (all:∀e∈E,D.eval (flag e) v=true) (nonempty:E.Nonempty)
    : E.card+M.card≤D.ands.card+D.ors.card+1 := by
  classical
  obtain ⟨seed,seedmem⟩:=nonempty
  obtain ⟨owner,c,arm,paid,pure,cover⟩:=organization
  have bill:=chargedRaw (leftEnd seed) pick (neighborhood E) (codegree sq)
    (fun b (e:Flags E)=>key b e.val) (fun b (e:Flags E)=>value b e.val)
    (fun b e f h₁ h₂=>Subtype.ext (recover b e.val f.val h₁ h₂))
    D.raw D.ors D.ands (rawGraph D) owner c arm paid pure cover
  have large:E.card≤D.ands.card+(D.ors.filter fun w=>2≤(D.raw w).card).card:=by
    simpa only [Finset.card_univ,Fintype.card_coe] using bill
  have small:=matchingPruneCosts M D good li ri v empty (fun e he=>all e (sub he))
  let L:=D.ors.filter fun w=>2≤(D.raw w).card
  let S:=D.ors.filter fun w=>(D.raw w).card≤1
  have dis:Disjoint L S := by
    rw [Finset.disjoint_left]
    intro w hl hs
    have a:=(Finset.mem_filter.mp hl).2
    have b:=(Finset.mem_filter.mp hs).2
    omega
  have union:L∪S⊆D.ors := Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..)
  have size:=Finset.card_le_card union
  rw [Finset.card_union_of_disjoint dis] at size
  change E.card≤D.ands.card+L.card at large
  change M.card≤S.card+1 at small
  omega
end PEqualNP.Outside.L_meta_17681.Generation
