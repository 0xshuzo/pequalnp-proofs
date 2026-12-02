import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_133.TwoParent
open PEqualNP.ProofComplexity
variable {V:Type} [DecidableEq V]
abbrev Form (V : Type) := Finset V
def bit (a : V → Bool) (f : Form V) : Bool := decide (Odd (f.filter (fun v => a v=true)).card)
theorem equation (a : V → Bool) (f : Form V) (v : Bool) : LinEqSat a (f,v) ↔ bit a f = v := by
  cases v <;> simp [LinEqSat,bit]

def toggle (a b : V → Bool) : V→Bool := fun i => a i ^^ b i
theorem insert_bit {i : V} {s : Finset V} (hi : i ∉ s) (a : V→Bool) :
    bit a (insert i s) = (a i ^^ bit a s) := by
  unfold bit
  rw [Finset.filter_insert]
  cases h : a i with
  | false => simp [h]
  | true =>
    have hn : i ∉ s.filter (fun v => a v=true) := fun hm => hi (Finset.mem_filter.mp hm).1
    rw [if_pos rfl,Finset.card_insert_of_notMem hn]
    simp only [Nat.odd_add_one,decide_not,Bool.true_xor]
theorem toggle_bit (a b : V→Bool) (s : Finset V) :
    bit (toggle a b) s = (bit a s ^^ bit b s) := by
  induction s using Finset.induction_on with
  | empty => simp [bit]
  | @insert i s hi ih =>
    rw [insert_bit hi,insert_bit hi,insert_bit hi,ih]
    simp only [toggle]
    cases a i <;> cases b i <;> cases bit a s <;> cases bit b s <;> rfl
def tri (a b c : V → Bool) := toggle (toggle a b) c
def mark (a : V → Bool) (e : LinEq V) := bit a e.1 == e.2
theorem mark_iff (a : V → Bool) (e : LinEq V) : mark a e=true ↔ LinEqSat a e := by
  obtain ⟨f,s⟩ := e
  simpa [mark] using (equation a f s).symm

theorem triMark (a b c : V → Bool) (e : LinEq V) :
    mark (tri a b c) e=(mark a e ^^ mark b e ^^ mark c e) := by
  obtain ⟨f,s⟩ := e
  simp only [mark,tri,toggle_bit]
  cases bit a f <;> cases bit b f <;> cases bit c f <;> cases s <;> rfl

theorem unmarked {a : V → Bool} {T : LinClause V} (h : ¬LinClauseSat a T) {e : LinEq V}
    (mem : e∈T) : mark a e=false :=
  Bool.eq_false_iff.mpr (fun bad => h ⟨e,mem,(mark_iff a e).mp bad⟩)

theorem triClosed {a b c : V → Bool} {T : LinClause V}
    (ha : ¬LinClauseSat a T) (hb : ¬LinClauseSat b T) (hc : ¬LinClauseSat c T) :
    ¬LinClauseSat (tri a b c) T := by
  rintro ⟨e,mem,lit⟩
  have yes := (mark_iff _ _).mpr lit
  rw [triMark,unmarked ha mem,unmarked hb mem,unmarked hc mem] at yes
  contradiction

def opposite (e : LinEq V) : LinEq V := (e.1,!e.2)
theorem flipMark (a : V → Bool) (e : LinEq V) : mark a (opposite e)= !mark a e := by
  obtain ⟨f,s⟩ := e
  simp only [mark,opposite]
  cases bit a f <;> cases s <;> rfl

theorem separate (C D T : LinClause V)
    (ent : ∀ a,LinClauseSat a C → LinClauseSat a D → LinClauseSat a T)
    (wC : ∃ a, LinClauseSat a C ∧ ¬LinClauseSat a T)
    (wD : ∃ a, LinClauseSat a D ∧ ¬LinClauseSat a T) :
    ∃ e∈C, e∉T ∧ opposite e∉T ∧
      (∀ a,LinClauseSat a C → LinClauseSat a (insert e T)) ∧
      (∀ a,LinClauseSat a D → LinClauseSat a (insert (opposite e) T)) := by
  classical
  obtain ⟨u,cu,tu⟩ := wC
  obtain ⟨v,dv,tv⟩ := wD
  obtain ⟨e,he,eu⟩ := cu
  obtain ⟨d,hd,dv⟩ := dv
  have et := (mark_iff _ _).mpr eu
  have dt := (mark_iff _ _).mpr dv
  have cutsC (x) (cx : LinClauseSat x C) (tx : ¬LinClauseSat x T) : mark x d=false :=
    unmarked (fun dx=>tx (ent x cx dx)) hd
  have cutsD (x) (dx : LinClauseSat x D) (tx : ¬LinClauseSat x T) : mark x e=false :=
    unmarked (fun cx=>tx (ent x cx dx)) he
  have du := cutsC u ⟨e,he,eu⟩ tu
  have ev := cutsD v ⟨d,hd,dv⟩ tv
  have notE : e∉T := fun hit => tu ⟨e,hit,eu⟩
  have notO : opposite e∉T := fun hit => tv ⟨_,hit,(mark_iff _ _).mp (by rw [flipMark,ev]; rfl)⟩
  refine ⟨e,he,notE,notO,?_,?_⟩
  · intro x cx
    by_cases tx : LinClauseSat x T
    · obtain ⟨g,hg,yes⟩ := tx
      exact ⟨g,Finset.mem_insert_of_mem hg,yes⟩
    · refine ⟨e,Finset.mem_insert_self _ _, (mark_iff x e).mp ?_⟩
      cases ex:mark x e with
      | true => rfl
      | false =>
        have a : LinClauseSat (tri u v x) C := ⟨e,he,(mark_iff _ _).mp (by rw [triMark,et,ev,ex]; rfl)⟩
        have b : LinClauseSat (tri u v x) D := ⟨d,hd,(mark_iff _ _).mp (by rw [triMark,du,dt,cutsC x cx tx]; rfl)⟩
        exact (triClosed tu tv tx (ent _ a b)).elim
  · intro x dx
    by_cases tx : LinClauseSat x T
    · obtain ⟨g,hg,yes⟩ := tx
      exact ⟨g,Finset.mem_insert_of_mem hg,yes⟩
    · exact ⟨_,Finset.mem_insert_self _ _,(mark_iff _ _).mp (by rw [flipMark,cutsD x dx tx]; rfl)⟩

theorem semanticPair {F : Set (LinClause V)} {pi : List (LinClause V)} (proof : IsLinDerivation F pi)
    {C D : LinClause V} (hc : C∈pi) (hd : D∈pi) (T : LinClause V)
    (ent : ∀ a,LinClauseSat a C → LinClauseSat a D → LinClauseSat a T) :
    ∃ pre : List (LinClause V), pre.length≤3 ∧ T∈pre ∧ IsLinDerivation F (pre++pi) := by
  classical
  by_cases a : ∀ x,LinClauseSat x C → LinClauseSat x T
  · exact ⟨[T],by change 1 ≤ 3; decide,by simp,.weak proof hc a⟩
  by_cases b : ∀ x,LinClauseSat x D → LinClauseSat x T
  · exact ⟨[T],by change 1 ≤ 3; decide,by simp,.weak proof hd b⟩
  push_neg at a b
  obtain ⟨⟨f,bit⟩,_,hn,hb,l,r⟩ := separate C D T ent a b
  let L := insert (f,bit) T
  let R := insert (opposite (f,bit)) T
  have first : IsLinDerivation F (L::pi) := .weak proof hc l
  have second : IsLinDerivation F (R::L::pi) := .weak first (List.mem_cons_of_mem _ hd) r
  refine ⟨[T,R,L],by change 3 ≤ 3; decide,by simp,?_⟩
  cases bit
  · apply IsLinDerivation.res second (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    exact ⟨f,by simp [L],by simp [R,opposite],by simp_all [L,R,opposite]⟩
  · apply IsLinDerivation.res second List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    exact ⟨f,by simp [R,opposite],by simp [L],by simp_all [L,R,opposite]⟩
end PEqualNP.Outside.L_pcx_133.TwoParent

namespace PEqualNP.Outside.L_pcx_133.Fiber
open PEqualNP.ProofComplexity
open PEqualNP.Outside.L_pcx_133.TwoParent
variable {V : Type} [DecidableEq V]
abbrev Board (V : Type) := V → Bool
def blend (A B : LinClause V) (v x : Board V) : Prop :=
  (¬LinClauseSat x A) ∧ (¬LinClauseSat (toggle x v) B) ∨
  (¬LinClauseSat (toggle x v) A) ∧ (¬LinClauseSat x B)
theorem flip_twice (x v : Board V) : toggle (toggle x v) v = x := by
  funext i
  simp only [toggle]
  cases x i <;> cases v i <;> rfl
theorem blend_invariant (A B : LinClause V) (v x : Board V) :
    blend A B v (toggle x v) ↔ blend A B v x := by
  unfold blend
  rw [flip_twice, or_comm]
theorem blend_derivable {F : Set (LinClause V)} {pi : List (LinClause V)}
    (piok : IsLinDerivation F pi) {A B : LinClause V} (ha : A ∈ pi) (hb : B ∈ pi)
    (T : LinClause V) (v : Board V) (hT : ∀ x, ¬LinClauseSat x T → blend A B v x) :
    ∃ pre : List (LinClause V), pre.length ≤ 3 ∧ T ∈ pre ∧ IsLinDerivation F (pre++pi) := by
  apply semanticPair piok ha hb T
  intro x a b
  by_contra ht
  rcases hT x ht with h | h
  · exact h.1 a
  · exact h.2 b

theorem unchanged {R : LinClause V} {x v : Board V}
    (hx : ¬LinClauseSat x R) (hy : ¬LinClauseSat (toggle x v) R)
    {e : LinEq V} (mem : e ∈ R) : bit v e.1 = false := by
  obtain ⟨f,s⟩ := e
  have a := unmarked hx mem
  have b := unmarked hy mem
  simp only [mark,toggle_bit] at a b
  cases h : bit v f <;> cases k : bit x f <;> cases s <;> simp_all

theorem survivors {C D R : LinClause V} {x v : Board V}
    (hx : ¬LinClauseSat x R) (hy : ¬LinClauseSat (toggle x v) R)
    (h : IsLinResolvent C D R) :
    ∃ f : Finset V,
      (∀ e ∈ C, bit v e.1 = true → e = (f,false)) ∧
      (∀ e ∈ D, bit v e.1 = true → e = (f,true)) := by
  obtain ⟨f,_,_,rfl⟩ := h
  refine ⟨f,?_,?_⟩
  · intro e he changeBit
    by_contra other
    have mem : e ∈ C.erase (f,false) ∪ D.erase (f,true) :=
      Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨other,he⟩)
    rw [unchanged hx hy mem] at changeBit
    contradiction
  · intro e he changeBit
    by_contra other
    have mem : e ∈ C.erase (f,false) ∪ D.erase (f,true) :=
      Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨other,he⟩)
    rw [unchanged hx hy mem] at changeBit
    contradiction

def twoChanges (A : LinClause V) (v : Board V) : Prop :=
  ∃ e ∈ A, ∃ d ∈ A, e ≠ d ∧ bit v e.1 = true ∧ bit v d.1 = true

theorem both_paid {A B C D R : LinClause V} {x v : Board V}
    (hx : ¬LinClauseSat x R) (hy : ¬LinClauseSat (toggle x v) R)
    (res : IsLinResolvent C D R) (ha : twoChanges A v) (hb : twoChanges B v) :
    A ≠ C ∧ B ≠ D := by
  obtain ⟨f,left,right⟩ := survivors hx hy res
  constructor
  · rintro rfl
    obtain ⟨e,he,d,hd,neq,et,dt⟩ := ha
    exact neq ((left e he et).trans (left d hd dt).symm)
  · rintro rfl
    obtain ⟨e,he,d,hd,neq,et,dt⟩ := hb
    exact neq ((right e he et).trans (right d hd dt).symm)
end PEqualNP.Outside.L_pcx_133.Fiber
