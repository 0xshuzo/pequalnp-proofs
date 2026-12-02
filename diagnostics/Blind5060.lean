import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_5060.Routing
open PEqualNP.AndCount PEqualNP.AndCount.AndCountCircuit
variable {n : Nat}
def hit (A U : Finset (Fin n)) := ∃ v ∈ A, v ∈ U
def touched (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) :=
  hit (C.leftVars i) U ∨ hit (C.rightVars i) U
def born (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) :=
  hit (C.leftVars i) U ∧ hit (C.rightVars i) U
def link (C : AndCountCircuit n) (j i : Fin C.size) := j ∈ C.leftGates i ∨ j ∈ C.rightGates i
def livePred (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) :=
  (hit (C.leftVars i) U ∨ ∃ j∈C.leftGates i,C.gateVal U j=true) ∨
    hit (C.rightVars i) U ∨ ∃ j∈C.rightGates i,C.gateVal U j=true
noncomputable def live (C : AndCountCircuit n) (U : Finset (Fin n)) : Finset (Fin C.size) := by
  classical
  exact Finset.univ.filter (livePred C U)
lemma live_iff (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) :
    i∈live C U ↔ livePred C U i := by classical simp [live]
lemma birth_pos (C : AndCountCircuit n) (U : Finset (Fin n)) (j : Fin C.size)
    (b : born C U j) : C.gateVal U j=true := by
  have pos : ∀ d : Nat, 0<d → C.gateValFuel U d j=true := by
    intro d h
    cases d with
    | zero => omega
    | succ k =>
      simp only [gateValFuel,sideTrue,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨Or.inl b.1,Or.inl b.2⟩
  exact pos C.size (by have := j.isLt; omega)
lemma touch_live (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size)
    (t : touched C U i) : i∈live C U := by
  apply (live_iff ..).mpr
  rcases t with l|r
  · exact Or.inl (Or.inl l)
  · exact Or.inr (Or.inl r)
lemma birth_reader (C : AndCountCircuit n) (U : Finset (Fin n)) (j i : Fin C.size)
    (b : born C U j) (edge : link C j i) : i∈live C U := by
  apply (live_iff ..).mpr
  have on := birth_pos C U j b
  rcases edge with l|r
  · exact Or.inl (Or.inr ⟨j,l,on⟩)
  · exact Or.inr (Or.inr ⟨j,r,on⟩)
lemma saturated (C : AndCountCircuit n) (U : Finset (Fin n)) (R : Finset (Fin C.size))
    (raw : ∀ i∈R, touched C U i) (full : (live C U).card ≤ R.card) : live C U = R := by
  exact (Finset.eq_of_subset_of_card_le (fun i h => touch_live C U i (raw i h)) full).symm

/-- Some bare origin on every positive input either is observable or has an actual strict reader. -/
theorem used_origin (C : AndCountCircuit n) (U : Finset (Fin n)) (out : C.outVars=∅)
    (pos : C.eval U=true) :
    ∃ j, born C U j ∧ (j∈C.outGates ∨ ∃ (i : Fin C.size), (j < i) ∧ link C j i) := by
  classical
  by_contra absent
  have never (j i : Fin C.size) (b : born C U j) (lt : j < i) (edge : link C j i) : False :=
    absent ⟨j,b,Or.inr ⟨i,lt,edge⟩⟩
  have raw : ∀ d i, C.gateValFuel U d i=true → born C U i := by
    intro d
    induction d with
    | zero => intro i h; cases h
    | succ k ih =>
      intro i h
      simp only [gateValFuel,sideTrue,Bool.and_eq_true,decide_eq_true_eq] at h
      constructor
      · rcases h.1 with direct|⟨j,hj,lt,on⟩
        · exact direct
        · exact (never j i (ih j on) lt (Or.inl hj)).elim
      · rcases h.2 with direct|⟨j,hj,lt,on⟩
        · exact direct
        · exact (never j i (ih j on) lt (Or.inr hj)).elim
  simp only [eval,out,Finset.notMem_empty,false_and,exists_false,false_or,decide_eq_true_eq] at pos
  obtain ⟨j,hj,on⟩ := pos
  exact absent ⟨j,raw C.size j on,Or.inl hj⟩

/-- Negative rows that saturate the reader bound constrain every possible immediate consumer.
The common reader index may be the origin itself, in which case strict ordering excludes it. -/
theorem two_rows (C : AndCountCircuit n) (F U V : Finset (Fin n)) (g : Fin C.size)
    (out : C.outVars=∅) (good : C.eval F=true) (bad : C.eval U=false)
    (unique : ∀ j, born C F j → j=g) (u : born C U g) (v : born C V g)
    (only : ∀ i, i∈live C U → i∈live C V → i=g) : False := by
  obtain ⟨j,b,use⟩ := used_origin C F out good
  have id := unique j b
  subst j
  rcases use with observed|⟨i,lt,edge⟩
  · have yes : C.eval U=true := by
      unfold eval
      exact decide_eq_true (Or.inr ⟨g,observed,birth_pos C U g u⟩)
    simp [bad] at yes
  · exact (ne_of_lt lt) (only i (birth_reader C U g i u edge) (birth_reader C V g i v edge)).symm
end PEqualNP.Outside.L_meta_5060.Routing

namespace PEqualNP.Outside.L_meta_5060.Routing
open PEqualNP.AndCount PEqualNP.AndCount.AndCountCircuit
abbrev V := Fin 42
abbrev I := Fin 19
def L : Array Nat := #[16513,33026,66052,132104,264208,528416,1056832,2097151,34359738369,137438953476,549755813904,2199023255616,4194560,16778240,67112960,268451840,1073807360,4295229440,17180917760]
def R : Array Nat := #[34630270976,69260541952,138521083904,277042167808,554084335616,1108168671232,2216337342464,4398044413952,68719476738,274877906952,1099511627808,2097280,8389120,33556480,134225920,536903680,2147614720,8590458880,0]
def ports (m : Nat) : Finset V := Finset.univ.filter fun v => m.testBit v.val
def bitHit (m : Nat) (p l : V) := m.testBit p.val || m.testBit l.val
def touchRef (i : I) (p l : V) := bitHit (L[i.val]?.getD 0) p l || bitHit (R[i.val]?.getD 0) p l
def birthRef (i : I) (p l : V) := bitHit (L[i.val]?.getD 0) p l && bitHit (R[i.val]?.getD 0) p l
def sampleReads (p l : V) : Finset I := Finset.univ.filter fun i => touchRef i p l
def bank (C : AndCountCircuit 42) (e : Fin C.size ≃ I) :=
  ∀ i, let a := ports (L[(e i).val]?.getD 0); let b := ports (R[(e i).val]?.getD 0)
    (C.leftVars i=a ∧ C.rightVars i=b) ∨ (C.leftVars i=b ∧ C.rightVars i=a)
lemma ports_hits (m : Nat) (p l : V) : hit (ports m) {p,l} ↔ bitHit m p l=true := by
  simp only [hit,ports,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton,
    bitHit,Bool.or_eq_true]
  constructor
  · rintro ⟨v,h,rfl|rfl⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h|h)
    · exact ⟨p,h,Or.inl rfl⟩
    · exact ⟨l,h,Or.inr rfl⟩
lemma bank_profile (C : AndCountCircuit 42) (e : Fin C.size ≃ I) (shape : bank C e) (i : Fin C.size)
    (p l : V) : (touched C {p,l} i ↔ touchRef (e i) p l=true) ∧ (born C {p,l} i ↔ birthRef (e i) p l=true) := by
  rcases shape i with h|h <;>
    simp only [touched,born,h.1,h.2,ports_hits,touchRef,birthRef,Bool.or_eq_true,Bool.and_eq_true] <;> tauto
private theorem numerics :
  (sampleReads 0 22).card=5 ∧ (sampleReads 2 24).card=5 ∧
  (∀ i, i∈sampleReads 0 22 → i∈sampleReads 2 24 → i=7) ∧
  birthRef 7 0 22=true ∧ birthRef 7 2 24=true ∧
  ∀ i, birthRef i 0 26=true → i=7 := by decide +kernel

theorem bank_obstruction (C : AndCountCircuit 42) (e : Fin C.size ≃ I) (shape : bank C e)
    (o : C.outVars=∅) (good : C.eval {0,26}=true) (bad : C.eval {0,22}=false)
    (capA : (live C {0,22}).card ≤ 5) (capB : (live C {2,24}).card ≤ 5) : False := by
  classical
  let g := e.symm 7
  have eq (p l : V) (size : (sampleReads p l).card=5) (lim : (live C {p,l}).card ≤ 5) :
      live C {p,l} = (sampleReads p l).image e.symm := by
    apply saturated
    · rintro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      apply (bank_profile C e shape _ p l).1.mpr
      simpa only [e.apply_symm_apply] using (Finset.mem_filter.mp hj).2
    · rwa [Finset.card_image_of_injective _ e.symm.injective,size]
  have eg : e g=7 := e.apply_symm_apply _
  apply two_rows C {0,26} {0,22} {2,24} g o good bad
  · intro j hit
    exact e.injective ((numerics.2.2.2.2.2 _ ((bank_profile C e shape _ _ _).2.mp hit)).trans eg.symm)
  · exact (bank_profile C e shape _ _ _).2.mpr (eg ▸ numerics.2.2.2.1)
  · exact (bank_profile C e shape _ _ _).2.mpr (eg ▸ numerics.2.2.2.2.1)
  · intro i a b
    rw [eq 0 22 numerics.1 capA] at a
    rw [eq 2 24 numerics.2.1 capB] at b
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp a
    obtain ⟨k,hk,h⟩ := Finset.mem_image.mp b
    have kj := e.symm.injective h
    subst k
    exact congrArg e.symm (numerics.2.2.1 _ hj hk)

end PEqualNP.Outside.L_meta_5060.Routing

namespace PEqualNP.Outside.L_meta_5060.Routing
open PEqualNP.AndCount PEqualNP.AndCount.AndCountCircuit
variable {A B I : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableEq I]
private theorem absent {T : Type*} [Fintype T] [DecidableEq T] (s : Finset T)
    (small : s.card < Fintype.card T) : ∃ t, t ∉ s := by
  by_contra! no
  rw [Finset.eq_univ_of_forall no,Finset.card_univ] at small
  omega

/-- Two other readers of a point can only block their own lines.
The proposed consumer and actual neighbors account for the remaining forbidden choices. -/
theorem avoiding_pair (P : A → Finset I) (L : B → Finset I) (N : A → Finset B)
    (g k : I) (other : k≠g) (a b d : Nat)
    (pointLarge : a < Fintype.card A) (lineLarge : 3*b+d < Fintype.card B)
    (ps : ∀ p, (P p).card=3 ∧ g∈P p) (ls : ∀ l, (L l).card=3 ∧ g∈L l)
    (pwidth : (Finset.univ.filter fun p => k∈P p).card ≤ a)
    (lwidth : ∀ t, t≠g → (Finset.univ.filter fun l => t∈L l).card ≤ b)
    (degree : ∀ p, (N p).card ≤ d) :
    ∃ p l, l∉N p ∧ k∉P p ∪ L l ∧ (P p ∪ L l).card=5 := by
  classical
  obtain ⟨p,hp⟩ := absent _ (lt_of_le_of_lt pwidth pointLarge)
  have noK : k∉P p := fun h => hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have ec : ((P p).erase g).card=2 := by
    have := Finset.card_erase_add_one (ps p).2
    have := (ps p).1
    omega
  obtain ⟨u,v,ne,pair⟩ := Finset.card_eq_two.mp ec
  have ug : u≠g := by
    have h : u∈(P p).erase g := by rw [pair]; simp
    exact (Finset.mem_erase.mp h).1
  have vg : v≠g := by
    have h : v∈(P p).erase g := by rw [pair]; simp
    exact (Finset.mem_erase.mp h).1
  let X (s : I) := Finset.univ.filter (fun l => s∈L l)
  have band (s : I) (neq : s≠g) : (X s).card ≤ b := lwidth s neq
  let barred := (N p ∪ X k) ∪ (X u ∪ X v)
  have small : barred.card < Fintype.card B := by
    have h1 := Finset.card_union_le (N p) (X k)
    have h2 := Finset.card_union_le (X u) (X v)
    have h3 := Finset.card_union_le (N p ∪ X k) (X u ∪ X v)
    have h4 := degree p
    have h5 := band k other
    have h6 := band u ug
    have h7 := band v vg
    dsimp only [barred]; omega
  obtain ⟨l,hl⟩ := absent barred small
  have clear : l∉N p ∧ k∉L l ∧ u∉L l ∧ v∉L l := by
    simpa [barred,X,not_or,and_assoc] using hl
  have inter : P p ∩ L l = {g} := by
    ext x
    simp only [Finset.mem_inter,Finset.mem_singleton]
    constructor
    · rintro ⟨px,lx⟩
      by_contra xg
      have inside := Finset.mem_erase.mpr ⟨xg,px⟩
      rw [pair] at inside
      rcases Finset.mem_insert.mp inside with eq|otherV
      · exact clear.2.2.1 (eq ▸ lx)
      · exact clear.2.2.2 ((Finset.mem_singleton.mp otherV) ▸ lx)
    · rintro rfl
      exact ⟨(ps p).2,(ls l).2⟩
  refine ⟨p,l,clear.1,fun h => (Finset.mem_union.mp h).elim noK clear.2.1,?_⟩
  have counts := Finset.card_union_add_card_inter (P p) (L l)
  rw [inter,Finset.card_singleton,(ps p).1,(ls l).1] at counts
  omega
end PEqualNP.Outside.L_meta_5060.Routing

namespace PEqualNP.Outside.L_meta_5060.Routing
open PEqualNP.AndCount PEqualNP.AndCount.AndCountCircuit
variable {n : Nat}
def reads (C : AndCountCircuit n) (v : Fin n) : Finset (Fin C.size) :=
  Finset.univ.filter fun i => v∈C.leftVars i ∨ v∈C.rightVars i
lemma mem_reads (C : AndCountCircuit n) (v : Fin n) (i : Fin C.size) :
    i∈reads C v ↔ v∈C.leftVars i ∨ v∈C.rightVars i := by simp [reads]
lemma pair_touch (C : AndCountCircuit n) (p l : Fin n) (i : Fin C.size)
    (h : i∈reads C p ∪ reads C l) : touched C {p,l} i := by
  rcases Finset.mem_union.mp h with a|b
  · rcases (mem_reads ..).mp a with a|a
    · exact Or.inl ⟨p,a,by simp⟩
    · exact Or.inr ⟨p,a,by simp⟩
  · rcases (mem_reads ..).mp b with b|b
    · exact Or.inl ⟨l,b,by simp⟩
    · exact Or.inr ⟨l,b,by simp⟩

theorem broad_unused (C : AndCountCircuit n) (pt ln : Fin 21 → Fin n) (g : Fin C.size)
    (N : Fin 21 → Finset (Fin 21)) (degree : ∀ p, (N p).card ≤ 5)
    (ps : ∀ p, (reads C (pt p)).card=3 ∧ g∈reads C (pt p))
    (ls : ∀ l, (reads C (ln l)).card=3 ∧ g∈reads C (ln l))
    (width : ∀ k, k≠g →
      (Finset.univ.filter fun p => k∈reads C (pt p)).card ≤ 5 ∧
      (Finset.univ.filter fun l => k∈reads C (ln l)).card ≤ 5)
    (hot : ∀ p l, born C {pt p,ln l} g)
    (cap : ∀ p l, l∉N p → (live C {pt p,ln l}).card ≤ 5) :
    ∀ k, k≠g → ¬link C g k := by
  intro k ne edge
  obtain ⟨p,l,anti,missing,count⟩ := avoiding_pair (fun p => reads C (pt p))
    (fun l => reads C (ln l)) N g k ne 5 5 5 (by decide) (by decide)
    ps ls (width k ne).1 (fun t neq => (width t neq).2) degree
  have full : live C {pt p,ln l}=reads C (pt p)∪reads C (ln l) :=
    saturated _ _ _ (fun i h => pair_touch _ _ _ i h) (by rw [count]; exact cap p l anti)
  exact missing (full ▸ birth_reader C _ g k (hot p l) edge)

def hide (C : AndCountCircuit n) (g : Fin C.size) : AndCountCircuit n :=
  { C with leftVars := fun i => if i=g then ∅ else C.leftVars i,
           rightVars := fun i => if i=g then ∅ else C.rightVars i }

theorem hide_eval (C : AndCountCircuit n) (g : Fin C.size) (outside : g∉C.outGates)
    (dead : ∀ i, g < i → ¬link C g i) (U : Finset (Fin n)) :
    (hide C g).eval U = C.eval U := by
  let D := hide C g
  have vals : ∀ d i, i≠g → D.gateValFuel U d i=C.gateValFuel U d i := by
    intro d
    induction d with
    | zero => intro i _; rfl
    | succ d ih =>
      intro i ne
      have left : D.leftVars i=C.leftVars i := by simp [D,hide,ne]
      have right : D.rightVars i=C.rightVars i := by simp [D,hide,ne]
      have arm (B : Finset (Fin n)) (F : Finset (Fin C.size))
          (used : ∀ j ∈ F, link C j i) :
          sideTrue U B F i (D.gateValFuel U d)=sideTrue U B F i (C.gateValFuel U d) := by
        unfold sideTrue
        rw [decide_eq_decide]
        apply or_congr_right
        intro _
        constructor <;> rintro ⟨j,hj,lt,on⟩ <;> refine ⟨j,hj,lt,?_⟩
        · have jg : j≠g := by rintro rfl; exact dead i lt (used j hj)
          rwa [←ih j jg]
        · have jg : j≠g := by rintro rfl; exact dead i lt (used j hj)
          rwa [ih j jg]
      simp only [gateValFuel,left,right]
      change (sideTrue _ _ (C.leftGates i) i _ && sideTrue _ _ (C.rightGates i) i _) = _
      rw [arm _ _ (fun j h => Or.inl h),arm _ _ (fun j h => Or.inr h)]
  change D.eval U=C.eval U
  unfold eval
  rw [decide_eq_decide]
  apply or_congr_right
  intro _
  constructor <;> rintro ⟨j,hj,on⟩ <;> refine ⟨j,hj,?_⟩
  · have jg : j≠g := fun h => outside (h ▸ hj)
    exact (vals C.size j jg) ▸ on
  · have jg : j≠g := fun h => outside (h ▸ hj)
    exact (vals C.size j jg).symm ▸ on

lemma hide_reads (C : AndCountCircuit n) (g : Fin C.size) (v : Fin n) :
    reads (hide C g) v=(reads C v).erase g := by
  ext i
  by_cases eq : i=g
  · subst i; simp [reads,hide]
  · simp [reads,hide,eq]
end PEqualNP.Outside.L_meta_5060.Routing
