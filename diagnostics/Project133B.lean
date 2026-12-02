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

namespace PEqualNP.Outside.L_pcx_133.Project
open PEqualNP.ProofComplexity
open PEqualNP.Outside.L_pcx_133.TwoParent
variable {V : Type} [DecidableEq V]
abbrev Board (V : Type) := V → Bool
def flip (i : V) (w : Finset V) := if i ∈ w then w.erase i else insert i w
theorem bit_flip (i : V) (w : Finset V) (x : Board V) :
    bit x (flip i w) = (x i ^^ bit x w) := by
  by_cases h : i ∈ w
  · rw [flip,if_pos h]
    have eq := insert_bit (Finset.notMem_erase i w) x
    rw [Finset.insert_erase h] at eq
    rw [eq]
    cases x i <;> cases bit x (w.erase i) <;> rfl
  · rw [flip,if_neg h,insert_bit h]

theorem plus_exists (u v : Finset V) :
    ∃ w : Finset V, ∀ x : Board V, bit x w = (bit x u ^^ bit x v) := by
  induction u using Finset.induction_on with
  | empty => exact ⟨v,fun x => by simp [bit]⟩
  | @insert i u hi ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨flip i w,fun x => ?_⟩
    rw [bit_flip,hw,insert_bit hi]
    cases x i <;> cases bit x u <;> cases bit x v <;> rfl

noncomputable def plus (u v : Finset V) := Classical.choose (plus_exists u v)
theorem bit_plus (x : Board V) (u v : Finset V) : bit x (plus u v) = (bit x u ^^ bit x v) :=
  Classical.choose_spec (plus_exists u v) x

noncomputable def cross (e p : LinEq V) : LinEq V := (plus e.1 p.1, !(e.2 ^^ p.2))
theorem mark_cross (x : Board V) (e p : LinEq V) :
    mark x (cross e p) = (mark x e ^^ mark x p) := by
  simp only [mark,cross,bit_plus]
  cases bit x e.1 <;> cases bit x p.1 <;> cases e.2 <;> cases p.2 <;> rfl

def moved (v : Board V) (e : LinEq V) : LinEq V := (e.1,e.2 ^^ bit v e.1)
theorem mark_moved (v x : Board V) (e : LinEq V) :
    mark x (moved v e) = mark (toggle x v) e := by
  simp only [mark,moved,toggle_bit]
  cases bit v e.1 <;> cases bit x e.1 <;> cases e.2 <;> rfl

theorem mark_toggle (x v : Board V) (e : LinEq V) :
    mark (toggle x v) e = (mark x e ^^ bit v e.1) := by
  simp only [mark,toggle_bit]
  cases bit x e.1 <;> cases bit v e.1 <;> cases e.2 <;> rfl

theorem fails (x : Board V) (D : LinClause V) :
    (¬ LinClauseSat x D) ↔ ∀ e ∈ D, mark x e = false := by
  constructor
  · exact fun h _ he => unmarked h he
  · intro hn h
    obtain ⟨e,he,yes⟩ := h
    have r := (mark_iff x e).mpr yes
    rw [hn e he] at r
    contradiction

noncomputable def normalized (v : Board V) (p e : LinEq V) :=
  if bit v e.1 then cross e p else e

theorem projection (D : LinClause V) (v : Board V) :
    ∃ T : LinClause V, ∀ x : Board V, (¬LinClauseSat x T) ↔
      (¬LinClauseSat x D) ∨ (¬LinClauseSat (toggle x v) D) := by
  classical
  by_cases hp : ∃ p ∈ D, bit v p.1 = true
  · obtain ⟨p,hp,pv⟩ := hp
    refine ⟨D.image (normalized v p),fun x => ?_⟩
    constructor
    · intro h
      have van (e : LinEq V) (he : e ∈ D) : mark x (normalized v p e) = false :=
        (fails x _).mp h _ (Finset.mem_image_of_mem _ he)
      cases k : mark x p with
      | false =>
        left
        apply (fails x D).mpr
        intro e he
        have m := van e he
        cases b : bit v e.1 <;> simpa [normalized,b,mark_cross,k] using m
      | true =>
        right
        apply (fails (toggle x v) D).mpr
        intro e he
        have m := van e he
        rw [mark_toggle]
        cases b : bit v e.1 <;> simpa [normalized,b,mark_cross,k] using m
    · intro hr
      apply (fails x _).mpr
      intro g hg
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hg
      rcases hr with l|r
      · have ep := (fails x D).mp l e he
        have pp := (fails x D).mp l p hp
        cases b : bit v e.1 <;> simp [normalized,b,mark_cross,ep,pp]
      · have ep := (fails (toggle x v) D).mp r e he
        have pp := (fails (toggle x v) D).mp r p hp
        rw [mark_toggle] at ep pp
        cases b : bit v e.1 <;> cases m : mark x e <;> cases k : mark x p <;>
          simp_all [normalized,mark_cross]
  · push_neg at hp
    refine ⟨D,fun x => ⟨Or.inl,?_⟩⟩
    rintro (h|h)
    · exact h
    · apply (fails x D).mpr
      intro e he
      have m := (fails _ D).mp h e he
      rw [mark_toggle] at m
      cases b : bit v e.1 with
      | false => simpa [b] using m
      | true => exact (by have t := hp e he; simp_all)

theorem toggled (x v : Board V) : toggle (toggle x v) v = x := by
  funext i
  simp only [toggle]
  cases x i <;> cases v i <;> rfl

theorem physical_blend {F : Set (LinClause V)} {pi : List (LinClause V)} (ok : IsLinDerivation F pi)
    {A B : LinClause V} (ha : A ∈ pi) (hb : B ∈ pi) (v : Board V) :
    ∃ T : LinClause V, (∀ x : Board V, (¬LinClauseSat x T) ↔
       ((¬LinClauseSat x A) ∧ (¬LinClauseSat (toggle x v) B)) ∨
       ((¬LinClauseSat (toggle x v) A) ∧ (¬LinClauseSat x B))) ∧
       ∃ pre : List (LinClause V), pre.length ≤ 3 ∧ T ∈ pre ∧ IsLinDerivation F (pre++pi) := by
  classical
  let D := A ∪ B.image (moved v)
  have spec (x : Board V) : (¬LinClauseSat x D) ↔ (¬LinClauseSat x A) ∧ (¬LinClauseSat (toggle x v) B) := by
    simp only [D,fails,Finset.forall_mem_union,Finset.forall_mem_image,mark_moved]
  obtain ⟨T,eq⟩ := projection D v
  have q (x : Board V) := (eq x).trans (or_congr (spec x) (spec (toggle x v)))
  simp only [toggled] at q
  refine ⟨T,q,semanticPair ok ha hb T ?_⟩
  intro x a b
  by_contra ht
  rcases (q x).mp ht with h|h
  · exact h.1 a
  · exact h.2 b
end PEqualNP.Outside.L_pcx_133.Project
