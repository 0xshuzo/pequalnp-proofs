import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_181.BinaryCover
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]
abbrev Assignment (V : Type) := V → Bool
def mix (a b c : Assignment V) : Assignment V := fun i => (a i ^^ b i) ^^ c i
private def parity (s : Finset (V)) (a : Assignment V) : Bool :=
  decide (Odd (s.filter (fun v => a v = true)).card)

private lemma insert_parity {i : V} {s : Finset (V)} (hi : i ∉ s)
    (a : Assignment V) :
    parity (insert i s) a = (a i ^^ parity s a) := by
  unfold parity
  rw [Finset.filter_insert]
  cases h : a i with
  | false => simp [h]
  | true =>
    have hn : i ∉ s.filter (fun v => a v = true) := fun hm => hi (Finset.mem_filter.mp hm).1
    rw [if_pos rfl, Finset.card_insert_of_notMem hn]
    simp only [Nat.odd_add_one, decide_not, Bool.true_xor]

private lemma mix_parity (s : Finset (V)) (a b c : Assignment V) :
    parity s (mix a b c) = ((parity s a ^^ parity s b) ^^ parity s c) := by
  induction s using Finset.induction_on with
  | empty => simp [parity]
  | @insert i s hi ih =>
    rw [insert_parity hi, insert_parity hi, insert_parity hi, insert_parity hi, ih]
    simp only [mix]
    cases a i <;> cases b i <;> cases c i <;>
      cases parity s a <;> cases parity s b <;> cases parity s c <;> rfl

private lemma eqsat_iff (a : Assignment V) (q : LinEq (V)) :
    LinEqSat a q ↔ parity q.1 a = q.2 := by
  cases q with
  | mk s b =>
    cases b <;> simp [LinEqSat, parity]

private lemma mix_false_eq (q : LinEq (V)) (a b c : Assignment V)
    (ha : ¬ LinEqSat a q) (hb : ¬ LinEqSat b q) (hc : ¬ LinEqSat c q) :
    ¬ LinEqSat (mix a b c) q := by
  simp only [eqsat_iff] at *
  rw [mix_parity]
  generalize q.2 = s at *
  generalize parity q.1 a = x at *
  generalize parity q.1 b = y at *
  generalize parity q.1 c = z at *
  cases s <;> cases x <;> cases y <;> cases z <;> simp_all


theorem closed (C : LinClause V) (x y z : Assignment V)
    (hx : ¬LinClauseSat x C) (hy : ¬LinClauseSat y C) (hz : ¬LinClauseSat z C) :
    ¬LinClauseSat (mix x y z) C := by
  simp only [LinClauseSat, not_exists, not_and] at *
  exact fun q hq => mix_false_eq q x y z (hx q hq) (hy q hq) (hz q hq)

theorem cancelMix (x y z : Assignment V) : mix x y (mix x y z) = z := by
  funext i
  simp only [mix]
  cases x i <;> cases y i <;> cases z i <;> rfl

theorem flip (a : Assignment V) (f : Finset V) (b : Bool) :
    LinEqSat a (f,!b) ↔ ¬LinEqSat a (f,b) := by
  simp only [eqsat_iff]
  generalize parity f a = p
  cases b <;> cases p <;> decide

theorem oneTrue (f : Finset V) (b : Bool) (x v u : Assignment V)
    (hx : ¬LinEqSat x (f,b)) (hv : LinEqSat v (f,b)) (hu : ¬ LinEqSat u (f,b)) :
    LinEqSat (mix x v u) (f,b) := by
  simp only [eqsat_iff] at *
  change parity f (mix x v u) = b
  rw [mix_parity]
  change parity f x ≠ b at hx
  change parity f v = b at hv
  change parity f u ≠ b at hu
  have law (s t u b : Bool) : s ≠ b → t = b → u ≠ b → ((s ^^ t) ^^ u) = b := by
    cases s <;> cases t <;> cases u <;> cases b <;> decide
  exact law _ _ _ _ hx hv hu

def Implies (A R : LinClause V) := ∀ x : Assignment V, LinClauseSat x A → LinClauseSat x R

theorem split {A B R : LinClause V}
    (ent : ∀ x, LinClauseSat x A → LinClauseSat x B → LinClauseSat x R)
    (na : ¬ Implies A R) (nb : ¬ Implies B R) :
    ∃ (f : Finset V) (b : Bool), (f,b) ∈ A ∧ (f,b) ∉ R ∧ (f,!b) ∉ R ∧
      Implies A (insert (f,b) R) ∧ Implies B (insert (f,!b) R) := by
  classical
  unfold Implies at na nb
  push Not at na nb
  obtain ⟨v,av,rv⟩ := na
  obtain ⟨u,bu,ru⟩ := nb
  obtain ⟨⟨f,b⟩,mem,hit⟩ := av
  have cold : ¬ LinEqSat u (f,b) := fun hu => ru (ent u ⟨_,mem,hu⟩ bu)
  have cut : ∀ x : Assignment V, ¬LinClauseSat x R →
      LinClauseSat x A → LinEqSat x (f,b) := by
    intro x rx ax
    by_contra miss
    let z := mix x v u
    have rz : ¬LinClauseSat z R := closed R x v u rx rv ru
    have bz : ¬LinClauseSat z B := fun bz => rz (ent z ⟨_,mem,oneTrue _ _ x v u miss hit cold⟩ bz)
    have bx : ¬LinClauseSat x B := fun bx => rx (ent x ax bx)
    have bv : ¬LinClauseSat v B := fun bv => rv (ent v ⟨_,mem,hit⟩ bv)
    have bu' := closed B x v z bx bv bz
    exact bu' (by simpa [z,cancelMix] using bu)
  refine ⟨f,b,mem,fun m => rv ⟨_,m,hit⟩,fun m => ru ⟨_,m,(flip _ _ _).2 cold⟩,?_,?_⟩
  · intro x ax
    by_cases rx : LinClauseSat x R
    · obtain ⟨l,ml,h⟩ := rx
      exact ⟨l,Finset.mem_insert_of_mem ml,h⟩
    · exact ⟨_,Finset.mem_insert_self _ _,cut x rx ax⟩
  · intro x bx
    by_cases rx : LinClauseSat x R
    · obtain ⟨l,ml,h⟩ := rx
      exact ⟨l,Finset.mem_insert_of_mem ml,h⟩
    · exact ⟨_,Finset.mem_insert_self _ _,(flip _ _ _).2 (fun h => rx (ent x ⟨_,mem,h⟩ bx))⟩

theorem three_lines {F : Set (LinClause V)} {xs : List (LinClause V)}
    {A B R : LinClause V} (base : IsLinDerivation F xs) (ha : A∈xs) (hb : B∈xs)
    (ent : ∀ x, LinClauseSat x A → LinClauseSat x B → LinClauseSat x R) :
    ∃ added : List (LinClause V), added.length ≤ 3 ∧ R ∈ added ∧ IsLinDerivation F (added ++ xs) := by
  classical
  by_cases a : Implies A R
  · exact ⟨[R],by change 1 ≤ 3; decide,by simp,.weak base ha a⟩
  by_cases b : Implies B R
  · exact ⟨[R],by change 1 ≤ 3; decide,by simp,.weak base hb b⟩
  obtain ⟨f,p,mem,rp,rn,aw,bw⟩ := split ent a b
  let L := insert (f,p) R
  let H := insert (f,!p) R
  have d1 : IsLinDerivation F (L::xs) := .weak base ha aw
  have d2 : IsLinDerivation F (H::L::xs) := .weak d1 (List.mem_cons_of_mem _ hb) bw
  refine ⟨[R,H,L],by change 3 ≤ 3; decide,by simp,?_⟩
  cases p with
  | false =>
    apply IsLinDerivation.res d2 (C:=L) (D:=H) (by simp) (by simp)
    have hn : (f,true) ∉ R := rn
    exact ⟨f,by simp [L],by simp [H],by simp [L,H,rp,hn]⟩
  | true =>
    apply IsLinDerivation.res d2 (C:=H) (D:=L) (by simp) (by simp)
    have hn : (f,false) ∉ R := rn
    exact ⟨f,by simp [H],by simp [L],by simp [L,H,rp,hn]⟩
namespace PairProjection
variable {V : Type} [DecidableEq V]

def move (d x : Assignment V) : Assignment V := fun i => x i ^^ d i
private theorem pmove (d x : Assignment V) (s : Finset V) :
    parity s (move d x)=(parity s x ^^ parity s d) := by
  induction s using Finset.induction_on with
  | empty => simp [parity]
  | @insert i s hi ih =>
    rw [insert_parity hi,insert_parity hi,insert_parity hi,ih]
    change ((x i ^^ d i) ^^ (parity s x ^^ parity s d)) =
      ((x i ^^ parity s x) ^^ (d i ^^ parity s d))
    cases x i <;> cases d i <;> cases parity s x <;> cases parity s d <;> rfl

private theorem plus_exists (s t : Finset V) :
    ∃ u : Finset V, ∀ x : Assignment V, parity u x=(parity s x ^^ parity t x) := by
  induction t using Finset.induction_on with
  | empty => exact ⟨s,fun x => by simp [parity]⟩
  | @insert i t hi ih =>
    obtain ⟨u,hu⟩ := ih
    by_cases m : i∈u
    · refine ⟨u.erase i,?_⟩
      intro x
      have h := insert_parity (Finset.notMem_erase i u) x
      rw [Finset.insert_erase m,hu] at h
      rw [insert_parity hi]
      have law (a b c k : Bool) : (b ^^ c) = (a ^^ k) → k = (b ^^ (a ^^ c)) := by
        cases a <;> cases b <;> cases c <;> cases k <;> decide
      exact law _ _ _ _ h
    · refine ⟨insert i u,?_⟩
      intro x
      rw [insert_parity m,insert_parity hi,hu]
      cases x i <;> cases parity s x <;> cases parity t x <;> rfl

noncomputable def plus (s t : Finset V) := Classical.choose (plus_exists s t)
private theorem pplus (s t : Finset V) (x : Assignment V) :
    parity (plus s t) x=(parity s x ^^ parity t x) := Classical.choose_spec (plus_exists s t) x

def crosses (d : Assignment V) (q : LinEq V) := parity q.1 d
def shift (d : Assignment V) (q : LinEq V) : LinEq V := (q.1,q.2 ^^ crosses d q)
noncomputable def compareEq (q r : LinEq V) : LinEq V := (plus q.1 r.1, !(q.2 ^^ r.2))
def shifted (d : Assignment V) (C : LinClause V) := C.image (shift d)
noncomputable def collapse (d : Assignment V) (U : LinClause V) : LinClause V :=
  (U.filter (fun q => crosses d q=false)) ∪
  (((U.filter (fun q => crosses d q=true)).product (U.filter (fun q => crosses d q=true))).image
    (fun t => compareEq t.1 t.2))
noncomputable def pairClause (d : Assignment V) (A B : LinClause V) :=
  collapse d (A ∪ shifted d B)

private theorem modify (d x : Assignment V) (q : LinEq V) :
    LinEqSat (move d x) q ↔
    if crosses d q then ¬LinEqSat x q else LinEqSat x q := by
  simp only [eqsat_iff,pmove,crosses]
  cases parity q.1 x <;> cases parity q.1 d <;> cases q.2 <;> decide

private theorem shif (d x : Assignment V) (q : LinEq V) :
    LinEqSat x (shift d q) ↔ LinEqSat (move d x) q := by
  simp only [eqsat_iff,shift,crosses,pmove]
  cases parity q.1 x <;> cases parity q.1 d <;> cases q.2 <;> decide

private theorem comp (x : Assignment V) (q r : LinEq V) :
    LinEqSat x (compareEq q r) ↔ ¬(LinEqSat x q ↔ LinEqSat x r) := by
  simp only [eqsat_iff,compareEq,pplus]
  cases parity q.1 x <;> cases parity r.1 x <;> cases q.2 <;> cases r.2 <;> decide

theorem collapsed (d x : Assignment V) (U : LinClause V) :
    LinClauseSat x (collapse d U) ↔ LinClauseSat x U ∧ LinClauseSat (move d x) U := by
  classical
  have inv (q : LinEq V) (e : crosses d q=false) :
      LinEqSat (move d x) q ↔ LinEqSat x q := by simpa [e] using modify d x q
  have rev (q : LinEq V) (e : crosses d q=true) :
      LinEqSat (move d x) q ↔ ¬LinEqSat x q := by simpa [e] using modify d x q
  constructor
  · rintro ⟨u,m,hit⟩
    rcases Finset.mem_union.mp m with one|two
    · obtain ⟨q,e⟩ := Finset.mem_filter.mp one
      exact ⟨⟨u,q,hit⟩,⟨u,q,(inv u e).mpr hit⟩⟩
    · obtain ⟨⟨q,r⟩,mem,rfl⟩ := Finset.mem_image.mp two
      obtain ⟨a,b⟩ := Finset.mem_product.mp mem
      obtain ⟨mq,eq⟩ := Finset.mem_filter.mp a
      obtain ⟨mr,er⟩ := Finset.mem_filter.mp b
      have h := (comp x q r).mp hit
      by_cases qx : LinEqSat x q
      · have z : ¬LinEqSat x r := fun rx => h ⟨fun _ => rx,fun _ => qx⟩
        exact ⟨⟨q,mq,qx⟩,⟨r,mr,(rev r er).mpr z⟩⟩
      · have z : LinEqSat x r := by tauto
        exact ⟨⟨r,mr,z⟩,⟨q,mq,(rev q eq).mpr qx⟩⟩
  · rintro ⟨⟨q,mq,qx⟩,⟨r,mr,rt⟩⟩
    cases eq : crosses d q with
    | false => exact ⟨q,Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mq,eq⟩),qx⟩
    | true =>
      cases er : crosses d r with
      | false => exact ⟨r,Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mr,er⟩),(inv r er).mp rt⟩
      | true =>
        refine ⟨compareEq q r, Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(q,r),Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨mq,eq⟩,Finset.mem_filter.mpr ⟨mr,er⟩⟩,rfl⟩),?_⟩
        exact (comp x q r).mpr (fun both => (rev r er).mp rt (both.mp qx))

private theorem move_twice (d x : Assignment V) : move d (move d x)=x := by
  funext i
  change ((x i ^^ d i) ^^ d i)=x i
  cases x i <;> cases d i <;> rfl

private theorem joint (d x : Assignment V) (A B : LinClause V) :
    LinClauseSat x (A ∪ shifted d B) ↔ LinClauseSat x A ∨ LinClauseSat (move d x) B := by
  constructor
  · rintro ⟨q,m,s⟩
    rcases Finset.mem_union.mp m with h|h
    · exact Or.inl ⟨q,h,s⟩
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      exact Or.inr ⟨a,ha,(shif d x a).mp s⟩
  · rintro (⟨q,m,s⟩|⟨q,m,s⟩)
    · exact ⟨q,Finset.mem_union_left _ m,s⟩
    · exact ⟨shift d q,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q,m,rfl⟩),(shif d x q).mpr s⟩

theorem pair_spec (d x : Assignment V) (A B : LinClause V) :
    LinClauseSat x (pairClause d A B) ↔
      (LinClauseSat x A ∨ LinClauseSat (move d x) B) ∧
      (LinClauseSat (move d x) A ∨ LinClauseSat x B) := by
  simp only [pairClause,collapsed,joint,move_twice]

theorem exact_projection (d x : Assignment V) (S : Set (LinClause V)) :
    (∀ A∈S, ∀ B∈S, LinClauseSat x (pairClause d A B)) ↔
    (∀ A∈S, LinClauseSat x A) ∨ (∀ B∈S, LinClauseSat (move d x) B) := by
  classical
  constructor
  · intro h
    by_cases a : ∀ A∈S, LinClauseSat x A
    · exact Or.inl a
    · push Not at a
      obtain ⟨A,ha,miss⟩ := a
      exact Or.inr (fun B hb => ((pair_spec d x A B).mp (h A ha B hb)).1.resolve_left miss)
  · rintro (h|h) A ha B hb
    · exact (pair_spec d x A B).mpr ⟨Or.inl (h A ha),Or.inr (h B hb)⟩
    · exact (pair_spec d x A B).mpr ⟨Or.inr (h B hb),Or.inl (h A ha)⟩

theorem compile_pair (d : Assignment V) {F : Set (LinClause V)} {xs : List (LinClause V)}
    {A B : LinClause V} (base : IsLinDerivation F xs) (ha:A∈xs) (hb:B∈xs) :
    ∃ added : List (LinClause V), added.length≤3 ∧ pairClause d A B∈added ∧ IsLinDerivation F (added++xs) :=
  three_lines base ha hb (fun x sa sb => (pair_spec d x A B).mpr ⟨Or.inl sa,Or.inr sb⟩)

theorem lift_step (d : Assignment V) {F : Set (LinClause V)} {xs : List (LinClause V)}
    {A B R Q : LinClause V} (base : IsLinDerivation F xs)
    (ha:pairClause d A Q∈xs) (hb:pairClause d B Q∈xs)
    (ent : ∀x, LinClauseSat x A → LinClauseSat x B → LinClauseSat x R) :
    ∃ added : List (LinClause V), added.length≤3 ∧ pairClause d R Q∈added ∧ IsLinDerivation F (added++xs) := by
  apply three_lines base ha hb
  intro x hx hy
  have a := (pair_spec d x A Q).mp hx
  have b := (pair_spec d x B Q).mp hy
  apply (pair_spec d x R Q).mpr
  constructor
  · by_cases q : LinClauseSat (move d x) Q
    · exact Or.inr q
    · exact Or.inl (ent x (a.1.resolve_right q) (b.1.resolve_right q))
  · by_cases q : LinClauseSat x Q
    · exact Or.inr q
    · exact Or.inl (ent _ (a.2.resolve_right q) (b.2.resolve_right q))
end PairProjection
namespace WholeOrbit
open PairProjection
variable {V : Type} [DecidableEq V]
abbrev rel (A B C : LinClause V) := ∀ x : Assignment V, LinClauseSat x A → LinClauseSat x B → LinClauseSat x C
def preserves (s : LinClause V → LinClause V) :=
  ∀ A B C, rel A B C → rel (s A) (s B) (s C)

theorem false_res {C D R : LinClause V} (h : IsLinResolvent C D R)
    (a : V → Bool) (hR : ¬ LinClauseSat a R) :
    ¬ LinClauseSat a C ∨ ¬ LinClauseSat a D := by
  obtain ⟨f, hC, hD, rfl⟩ := h
  by_cases hf : Odd (f.filter (fun v => a v = true)).card
  · left
    rintro ⟨q, hq, hs⟩
    refine hR ⟨q, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨?_, hq⟩), hs⟩
    rintro rfl
    have := hs.1 hf
    cases this
  · right
    rintro ⟨q, hq, hs⟩
    refine hR ⟨q, Finset.mem_union_right _ (Finset.mem_erase.2 ⟨?_, hq⟩), hs⟩
    rintro rfl
    exact hf (hs.2 rfl)



theorem map_history {F G : Set (LinClause V)} {pi ys : List (LinClause V)}
    (d : IsLinDerivation F pi) (base : IsLinDerivation G ys) (s : LinClause V → LinClause V)
    (hs : preserves s) (seed : ∀A∈F, s A∈G ∨ s A∈ys) :
    ∃ δ : List (LinClause V), IsLinDerivation G (δ++ys) ∧
      δ.length ≤ 3*pi.length ∧ ∀A∈pi, s A∈δ++ys := by
  induction d with
  | nil => exact ⟨[],by simpa using base,by simp,by simp⟩
  | @ax pi C d hC ih =>
    obtain ⟨δ,ok,sz,allp⟩ := ih
    have valid : IsLinDerivation G ((s C)::(δ++ys)) := by
      rcases seed C hC with m|m
      · exact .ax ok m
      · exact .weak ok (List.mem_append_right _ m) (fun _ h => h)
    refine ⟨s C::δ,valid,by simp only [List.length_cons]; omega,?_⟩
    intro A mem
    rcases List.mem_cons.mp mem with rfl|m
    · exact .head _
    · exact .tail _ (allp A m)
  | @weak pi B C d hB ent ih =>
    obtain ⟨δ,ok,sz,allp⟩ := ih
    have valid : IsLinDerivation G ((s C)::(δ++ys)) :=
      .weak ok (allp B hB) (fun x h => hs B B C (fun y h _ => ent y h) x h h)
    refine ⟨s C::δ,valid,by simp only [List.length_cons]; omega,?_⟩
    intro A mem
    rcases List.mem_cons.mp mem with rfl|m
    · exact .head _
    · exact .tail _ (allp A m)
  | @res pi C D R d hc hd hR ih =>
    obtain ⟨δ,ok,sz,allp⟩ := ih
    have yes : rel C D R := by
      intro x hx hy
      by_contra h
      rcases false_res hR x h with a|b
      · exact a hx
      · exact b hy
    obtain ⟨ds,dsz,mem,valid⟩ := three_lines ok (allp C hc) (allp D hd) (hs C D R yes)
    refine ⟨ds++δ,by simpa [List.append_assoc] using valid,by simp only [List.length_append,List.length_cons]; omega,?_⟩
    intro A ma
    rw [List.append_assoc]
    rcases List.mem_cons.mp ma with rfl|m
    · exact List.mem_append_left _ mem
    · exact List.mem_append_right _ (allp A m)

theorem left_pres (v : Assignment V) (Q : LinClause V) : preserves (fun A => pairClause v A Q) := by
  intro A B R ent x hx hy
  have a := (pair_spec v x A Q).mp hx
  have b := (pair_spec v x B Q).mp hy
  apply (pair_spec v x R Q).mpr
  constructor
  · by_cases q : LinClauseSat (move v x) Q
    · exact Or.inr q
    · exact Or.inl (ent _ (a.1.resolve_right q) (b.1.resolve_right q))
  · by_cases q : LinClauseSat x Q
    · exact Or.inr q
    · exact Or.inl (ent _ (a.2.resolve_right q) (b.2.resolve_right q))

theorem right_pres (v : Assignment V) (Q : LinClause V) : preserves (pairClause v Q) := by
  intro A B R ent x hx hy
  have a := (pair_spec v x Q A).mp hx
  have b := (pair_spec v x Q B).mp hy
  apply (pair_spec v x Q R).mpr
  constructor
  · by_cases q : LinClauseSat x Q
    · exact Or.inl q
    · exact Or.inr (ent _ (a.1.resolve_left q) (b.1.resolve_left q))
  · by_cases q : LinClauseSat (move v x) Q
    · exact Or.inl q
    · exact Or.inr (ent _ (a.2.resolve_left q) (b.2.resolve_left q))

def bank (v : Assignment V) (F : Set (LinClause V)) : Set (LinClause V) :=
  {R | ∃ A∈F, ∃ B∈F, R=pairClause v A B}

abbrev affineRef (F : Set (LinClause V)) (pi : List (LinClause V)) : Prop :=
  IsLinDerivation F pi ∧ (∅ : LinClause V) ∈ pi

private theorem all_columns (v : Assignment V) {F : Set (LinClause V)} {pi : List (LinClause V)}
    (ref : affineRef F pi) (sources : List (LinClause V)) (ok : ∀Q∈sources,Q∈F) :
    ∃ ys : List (LinClause V), IsLinDerivation (bank v F) ys ∧
      ys.length≤3*pi.length*sources.length ∧ ∀Q∈sources, pairClause v ∅ Q∈ys := by
  induction sources with
  | nil => exact ⟨[],.nil,by simp,by simp⟩
  | cons Q qs ih =>
    obtain ⟨zs,okz,sz,allz⟩ := ih (fun q m => ok q (.tail _ m))
    have hQ := ok Q (.head _)
    obtain ⟨δ,valid,cost,vis⟩ := map_history ref.1 okz _ (left_pres v Q)
      (fun A ha => Or.inl (show pairClause v A Q∈bank v F from ⟨A,ha,Q,hQ,rfl⟩))
    refine ⟨δ++zs,valid,?_,?_⟩
    · simp only [List.length_append,List.length_cons,Nat.mul_succ]
      omega
    · intro q m
      rcases List.mem_cons.mp m with rfl|h
      · exact vis ∅ ref.2
      · exact List.mem_append_right _ (allz q h)

theorem refute_projection (v : Assignment V) {F : Set (LinClause V)} {pi : List (LinClause V)}
    (ref : affineRef F pi) (sources : List (LinClause V)) (hF : ∀A,A∈F ↔ A∈sources) :
    ∃ out : List (LinClause V), affineRef (bank v F) out ∧
      out.length ≤ 3*pi.length*(sources.length+1) := by
  obtain ⟨ys,valid,sz,visible⟩ := all_columns v ref sources (fun A m => (hF A).mpr m)
  obtain ⟨δ,der,cost,cover⟩ := map_history ref.1 valid _ (right_pres v ∅)
    (fun A ha => Or.inr (visible A ((hF A).mp ha)))
  refine ⟨δ++ys,⟨der,?_⟩,?_⟩
  · have h := cover ∅ ref.2
    simpa [pairClause,collapse,shifted] using h
  · simp only [List.length_append,Nat.mul_succ]
    omega
theorem refute_posted_input (v : Assignment V) {F : Set (Clause V)} {pi : List (LinClause V)}
    (ref : IsLinRefutation F pi) (sources : List (LinClause V))
    (hF : ∀A,A∈(linOfClause '' F) ↔ A∈sources) :
    ∃ out : List (LinClause V), affineRef (bank v (linOfClause '' F)) out ∧
      out.length ≤ 3*pi.length*(sources.length+1) :=
  refute_projection v ref sources hF
end WholeOrbit
end PEqualNP.Outside.L_pcx_181.BinaryCover
