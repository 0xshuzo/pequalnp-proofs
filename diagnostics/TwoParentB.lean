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
