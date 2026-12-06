import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_602_aux.Anchor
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
end PEqualNP.Outside.L_meta_602_aux.Anchor

namespace PEqualNP.Outside.L_meta_602_aux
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
    (seed : Pin) (neighbor : Pin→Finset Pin)
    (codegree : ∀c d, c≠d → (neighbor c ∩ neighbor d).card≤1)
    (P : ℕ→Finset Pin) (O A : Finset ℕ) (graph : Anchor.primitiveGraph P O) (owner : Flag→ℕ)
    (center : ℕ→Pin) (arm : ℕ→ℕ)
    (other : Flag → Pin)
    (inj : ∀ e f, center (owner e)=center (owner f) → other e=other f → e=f)
    (paid : ∀e, owner e∈A)
    (inside : ∀e, P (arm (owner e)) ⊆ neighbor (center (owner e)))
    (touch : ∀e, other e ∈ P (arm (owner e))) :
    (Finset.univ : Finset Flag).card ≤ A.card + (O.filter fun w=>2≤(P w).card).card := by
  classical
  let jobs := (Finset.univ : Finset Flag).image owner
  let assigned := fun (c:Pin)=>(Finset.univ : Finset Flag).filter fun e=>center (owner e)=c
  let gs := fun (c:Pin)=>jobs.filter (fun g=>center g=c)
  let charge := fun (c:Pin)=>Anchor.multi P O (neighbor c)
  have byCenter (c : Pin) : (assigned c).card ≤ (charge c).card + (gs c).card := by
    let r := (gs c).image arm
    have injOn : Set.InjOn other (assigned c : Set Flag) := by
      intro e he f hf eq
      exact inj e f ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm) eq
    have reach : (assigned c).image other ⊆ r.biUnion P := by
      refine portImage (assigned c) r other P (fun e=>arm (owner e)) ?_ ?_
      · intro e he
        have ce : center (owner e)=c := (Finset.mem_filter.mp he).2
        have j : owner e∈jobs := Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩
        exact Finset.mem_image.mpr ⟨owner e,Finset.mem_filter.mpr ⟨j,ce⟩,rfl⟩
      · intro e he
        have ce : center (owner e)=c := (Finset.mem_filter.mp he).2
        have valHit:=touch e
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
      (assigned c).card = ((assigned c).image other).card := (Finset.card_image_of_injOn injOn).symm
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
inductive Node (V : Type) (w : ℕ)
| base : V → Node V w
| zero : Node V w
| join : Fin w → Fin w → Node V w
| meet : Fin w → Fin w → Node V w

variable {V : Type} [DecidableEq V]

structure Bank (V : Type) where
  node : (w : ℕ) → Node V w
  ors : Finset ℕ
  ands : Finset ℕ
  or_mem : ∀ w a b, node w = .join a b → w ∈ ors
  and_mem : ∀ w a b, node w = .meet a b → w ∈ ands

def primitiveStep (s : Node V w) (f : Fin w → Finset V) : Finset V := match s with
  | .base v => {v}
  | .zero => ∅
  | .join a b => f a ∪ f b
  | .meet _ _ => ∅

def pruneStep (s : Node V w) (p f : Fin w → Finset V) : Finset V := match s with
  | .base v => {v}
  | .zero => ∅
  | .join a b => f a ∪ f b
  | .meet a b => if (p a).card ≤ 1 then f a else f b

def truthStep (s : Node V w) (x : V → Bool) (f : Fin w → Bool) : Bool := match s with
  | .base v => x v
  | .zero => false
  | .join a b => f a || f b
  | .meet a b => f a && f b

structure Replay (D : Bank V) where
  P : ℕ → Finset V
  S : ℕ → Finset V
  T : (V → Bool) → ℕ → Bool
  prim : ∀ w, P w = primitiveStep (D.node w) (fun i=>P i)
  prune : ∀ w, S w = pruneStep (D.node w) (fun i=>P i) (fun i=>S i)
  truth : ∀ x w, T x w = truthStep (D.node w) x (fun i=>T x i)

theorem over (D : Bank V) (r : Replay D) (x : V → Bool) (w : ℕ) :
    r.T x w = true → ∃i∈r.S w, x i=true := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    rw [r.truth x w,r.prune w]
    cases h : D.node w with
    | base i => exact fun hi=>⟨i,by simp [pruneStep],hi⟩
    | zero => simp [truthStep]
    | join a b =>
      simp only [truthStep,Bool.or_eq_true,pruneStep,Finset.mem_union]
      rintro (ha|hb)
      · obtain ⟨i,hi,hx⟩:=ih a a.isLt ha
        exact ⟨i,Or.inl hi,hx⟩
      · obtain ⟨i,hi,hx⟩:=ih b b.isLt hb
        exact ⟨i,Or.inr hi,hx⟩
    | meet a b =>
      simp only [truthStep,Bool.and_eq_true,pruneStep]
      rintro ⟨ha,hb⟩
      split
      · exact ih a a.isLt ha
      · exact ih b b.isLt hb

theorem rawShape (D : Bank V) (r : Replay D) : Anchor.primitiveGraph r.P D.ors := by
  intro w
  have hw:=r.prim w
  cases g : D.node w with
  | base v => exact Or.inl (by simp [g,primitiveStep] at hw; simp [hw])
  | zero => exact Or.inl (by simp [g,primitiveStep] at hw; simp [hw])
  | meet a b => exact Or.inl (by simp [g,primitiveStep] at hw; simp [hw])
  | join a b => exact Or.inr (Or.inr ⟨D.or_mem w a b g,a,a.isLt,b,b.isLt,by simpa [g,primitiveStep] using hw⟩)

variable {D : Bank V}
def thin (r : Replay D) (w : ℕ) := if (r.P w).card ≤ 1 then r.S w else ∅

theorem pruneAdmission (D : Bank V) (r : Replay D)
    (chooseSide : ∀ w a b, D.node w=.meet a b → (r.P a).card≤1 ∨ (r.P b).card≤1) :
    Anchor.Admission (thin r) (D.ors.filter fun w=>(r.P w).card≤1) := by
  intro w
  by_cases small : (r.P w).card≤1
  · have hp:=r.prim w
    have hs:=r.prune w
    cases g : D.node w with
    | base v => exact Or.inl (by simp [g,pruneStep] at hs; simp [thin,small,hs])
    | zero => exact Or.inl (by simp [g,pruneStep] at hs; simp [thin,small,hs])
    | meet a b =>
      have one:=chooseSide _ _ _ g
      simp only [g,pruneStep] at hs
      by_cases ha : (r.P a).card≤1
      · exact Or.inr (Or.inl ⟨a,a.isLt,by simp [thin,small,ha,hs]⟩)
      · have hb:=one.resolve_left ha
        exact Or.inr (Or.inl ⟨b,b.isLt,by simp [thin,small,hb,hs,ha]⟩)
    | join a b =>
      simp only [g,primitiveStep] at hp
      have ha : (r.P a).card≤1 := (Finset.card_le_card (Finset.subset_union_left : r.P a ⊆ r.P a ∪ r.P b)).trans (hp ▸ small)
      have hb : (r.P b).card≤1 := (Finset.card_le_card (Finset.subset_union_right : r.P b ⊆ r.P a ∪ r.P b)).trans (hp ▸ small)
      simp only [g,pruneStep] at hs
      exact Or.inr (Or.inr ⟨Finset.mem_filter.mpr ⟨D.or_mem w a b g,small⟩,a,a.isLt,b,b.isLt,by simp [thin,small,ha,hb,hs]⟩)
  · exact Or.inl (by simp [thin,small])

theorem coverCost (D : Bank V) (r : Replay D) (seed : V) (o k : ℕ) (adj : V → V → Prop)
    (chooseSide : ∀ w a b, D.node w=.meet a b → (r.P a).card≤1 ∨ (r.P b).card≤1)
    (out : (r.P o).card≤1)
    (positive : ∀ i j, adj i j → r.T (fun p=>decide (p=i ∨ p=j)) o=true)
    (minimum : ∀ U : Finset V, (∀ i j, adj i j → i∈U ∨ j∈U) → k≤U.card) :
    k ≤ (D.ors.filter fun w=>(r.P w).card≤1).card+1 := by
  have covers : k≤(r.S o).card := by
    apply minimum
    intro i j e
    obtain ⟨p,hp,h⟩ := over D r _ _ (positive i j e)
    simp only [decide_eq_true_eq] at h
    rcases h with rfl|rfl
    · exact Or.inl hp
    · exact Or.inr hp
  have cost:=Anchor.many (thin r) _ (pruneAdmission D r chooseSide) seed {o} (o+1) (by simp)
  apply covers.trans
  simpa [thin,out] using cost
def hit (A F : Finset V) := ∃v∈A,v∈F

def crossed (D : Bank V) (r : Replay D) (F : Finset V) (w : ℕ) :=
  ∃a b, D.node w = .meet a b ∧ hit (r.P a) F ∧ hit (r.P b) F

theorem traceBirth (D : Bank V) (r : Replay D) (F : Finset V) (w : ℕ) :
    r.T (fun v=>decide (v∈F)) w=true → hit (r.P w) F ∨ ∃j,crossed D r F j := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    have hp:=r.prim w
    rw [r.truth]
    cases g : D.node w with
    | zero => simp [truthStep]
    | base p =>
      intro h
      have eq : r.P w={p} := by simpa [g,primitiveStep] using hp
      exact Or.inl ⟨p,by simp [eq],by simpa [truthStep] using h⟩
    | join a b =>
      have eq : r.P w=r.P a∪r.P b := by simpa [g,primitiveStep] using hp
      simp only [truthStep,Bool.or_eq_true]
      rintro (ha|hb)
      · rcases ih a a.isLt ha with ⟨p,pa,pf⟩|done
        · exact Or.inl ⟨p,eq ▸ Finset.mem_union_left _ pa,pf⟩
        · exact Or.inr done
      · rcases ih b b.isLt hb with ⟨p,pb,pf⟩|done
        · exact Or.inl ⟨p,eq ▸ Finset.mem_union_right _ pb,pf⟩
        · exact Or.inr done
    | meet a b =>
      simp only [truthStep,Bool.and_eq_true]
      rintro ⟨ha,hb⟩
      rcases ih a a.isLt ha with pa|done
      · rcases ih b b.isLt hb with pb|done
        · exact Or.inr ⟨w,a,b,g,pa,pb⟩
        · exact Or.inr done
      · exact Or.inr done

theorem oneSide (N : V → Finset V)
    (codeg : ∀v w,v≠w → (N v∩N w).card≤1)
    (A B : Finset V) (compat : ∀x∈A,∀y∈B,y∈N x) :
    A.card≤1 ∨ B.card≤1 := by
  by_cases small : A.card≤1
  · exact Or.inl small
  obtain ⟨x,hx,y,hy,ne⟩:=Finset.one_lt_card.mp (Nat.lt_of_not_ge small)
  have sub : B⊆N x∩N y := fun p hp=>Finset.mem_inter.mpr ⟨compat x hx p hp,compat y hy p hp⟩
  exact Or.inr ((Finset.card_le_card sub).trans (codeg x y ne))

theorem singleton_of_hit (A F : Finset V) (small : A.card≤1) (h : hit A F) :
    ∃c,A={c} := by
  obtain ⟨p,hp,_⟩:=h
  have nz:=Finset.card_pos.mpr (show A.Nonempty from ⟨p,hp⟩)
  exact Finset.card_eq_one.mp (by omega)

theorem cleanBound {E : Type} [Fintype E] [DecidableEq E] [Fintype V]
    (D : Bank V) (r : Replay D) (seed : V) (o k : ℕ)
    (N : V → Finset V) (ends : E → Finset V)
    (symm : ∀x y, y∈N x → x∈N y) (irrefl : ∀ x,x∉N x)
    (codeg : ∀v w,v≠w → (N v∩N w).card≤1)
    (edge_id : ∀(e f:E) (x y:V),x≠y → x∈ends e → y∈ends e → x∈ends f → y∈ends f → e=f)
    (safe : ∀w a b,D.node w=.meet a b → ∀x∈r.P a,∀y∈r.P b,y∈N x)
    (out : r.P o=∅)
    (positive : ∀e,r.T (fun p=>decide (p∈ends e)) o=true)
    (minimum : ∀U : Finset V,(∀e,hit U (ends e)) → k≤U.card) :
    Fintype.card E + k ≤ D.ands.card + D.ors.card + 1 := by
  classical
  have existsGate (e : E) : ∃w,crossed D r (ends e) w := by
    rcases traceBirth D r _ o (positive e) with h|h
    · exfalso
      simpa [out,hit] using h
    · exact h
  choose owner birth using existsGate
  have paid (e : E) : owner e∈D.ands := by
    obtain ⟨a,b,g,_,_⟩:=birth e
    exact D.and_mem _ _ _ g
  have sel (w : ℕ) : ∃c : V,∃t : ℕ, ∀e, owner e=w →
      r.P t ⊆ N c ∧ ∃z∈r.P t,c≠z ∧ c∈ends e ∧ z∈ends e := by
    by_cases used : ∃e, owner e=w
    · obtain ⟨e,h⟩:=used
      obtain ⟨a,b,g,pa,pb⟩ : crossed D r (ends e) w := h ▸ birth e
      have comp:=safe w a b g
      have same (f:E) (h' : owner f=w) : hit (r.P a) (ends f) ∧ hit (r.P b) (ends f) := by
        obtain ⟨a',b',g',pa',pb'⟩ : crossed D r (ends f) w := h' ▸ birth f
        rw [g] at g'
        cases g'
        exact ⟨pa',pb'⟩
      rcases oneSide N codeg _ _ comp with sa|sb
      · obtain ⟨c,hc⟩:=singleton_of_hit _ _ sa pa
        have mc : c∈r.P a := by simp [hc]
        refine ⟨c,b,?_⟩
        intro f hf
        obtain ⟨ha,hb⟩:=same f hf
        obtain ⟨z,hz,zf⟩:=hb
        have cf : c∈ends f := by simpa [hit,hc] using ha
        have adj:=comp c mc z hz
        exact ⟨fun t ht=>comp c mc t ht,z,hz,(by intro eq; apply irrefl c; simpa only [← eq] using adj),cf,zf⟩
      · obtain ⟨c,hc⟩:=singleton_of_hit _ _ sb pb
        have mc : c∈r.P b := by simp [hc]
        refine ⟨c,a,?_⟩
        intro f hf
        obtain ⟨ha,hb⟩:=same f hf
        obtain ⟨z,hz,zf⟩:=ha
        have cf : c∈ends f := by simpa [hit,hc] using hb
        have adj:=symm z c (comp z hz c mc)
        exact ⟨fun t ht=>symm t c (comp t ht c mc),z,hz,(by intro eq; apply irrefl c; simpa only [← eq] using adj),cf,zf⟩
    · exact ⟨seed,0,fun e h=>False.elim (used ⟨e,h⟩)⟩
  choose center arm cert using sel
  have label (e:E) := (cert _ e rfl).2
  choose other prop using label
  have inj (e f:E) (eq:center (owner e)=center (owner f)) (eo:other e=other f) : e=f := by
    exact edge_id e f _ _ (prop e).2.1 (prop e).2.2.1 (prop e).2.2.2
      (by simpa only [eq] using (prop f).2.2.1) (by simpa only [eo] using (prop f).2.2.2)
  have large:=chargedRaw seed N codeg r.P D.ors D.ands (rawShape D r) owner center arm other inj paid
    (fun e=>(cert _ e rfl).1) (fun e=>(prop e).1)
  have covers := minimum (r.S o) (fun e=>by
    obtain ⟨p,hp,hf⟩:=over D r _ _ (positive e)
    exact ⟨p,hp,of_decide_eq_true hf⟩)
  have ad:=pruneAdmission D r (fun w a b g=>oneSide N codeg _ _ (safe w a b g))
  have cost:=Anchor.many (thin r) _ ad seed {o} (o+1) (by simp)
  simp [thin,out] at cost
  let thick:=D.ors.filter (fun w=>2≤(r.P w).card)
  let small:=D.ors.filter (fun w=>(r.P w).card≤1)
  have dis : Disjoint thick small := by
    rw [Finset.disjoint_left]
    intro w hw hs
    have a:=(Finset.mem_filter.mp hw).2
    have b:=(Finset.mem_filter.mp hs).2
    omega
  have sub : thick∪small ⊆ D.ors := Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..)
  have count:=Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis] at count
  change Fintype.card E ≤ D.ands.card + thick.card at large
  change (r.S o).card ≤ small.card+1 at cost
  omega
end PEqualNP.Outside.L_meta_602_aux
