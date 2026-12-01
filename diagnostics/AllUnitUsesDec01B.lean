import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_134_unit_all
open PEqualNP.ProofComplexity

variable {V : Type} [DecidableEq V]
abbrev UnitClause (q : LinEq V) : LinClause V := {q}
def opposite (q : LinEq V) : LinEq V := (q.1,!q.2)

/-- A derivation with selected resolutions against one fixed unit premise. -/
inductive Counted (F : Set (LinClause V)) (q : LinEq V) : List (LinClause V) → ℕ → Prop
  | start : Counted F q [] 0
  | ax {pi n C} : Counted F q pi n → C ∈ F → Counted F q (C::pi) n
  | weak {pi n C D} : Counted F q pi n → C ∈ pi →
      (∀ a, LinClauseSat a C → LinClauseSat a D) → Counted F q (D::pi) n
  | res {pi n C D R} : Counted F q pi n → C ∈ pi → D ∈ pi →
      IsLinResolvent C D R → Counted F q (R::pi) n
  | markWeak {pi n D} : Counted F q pi n → UnitClause q ∈ pi →
      (∀ a, LinClauseSat a (UnitClause q) → LinClauseSat a D) →
      Counted F q (D::pi) (n+1)
  | mark {pi n C D R} : Counted F q pi n → C ∈ pi → D ∈ pi →
      IsLinResolvent C D R → (C = UnitClause q ∨ D = UnitClause q) →
      Counted F q (R::pi) (n+1)

theorem Counted.deriv {F : Set (LinClause V)} {q pi n} (d : Counted F q pi n) :
    IsLinDerivation F pi := by
  induction d with
  | start => exact .nil
  | ax _ h ih => exact .ax ih h
  | weak _ m w ih => exact .weak ih m w
  | res _ a b r ih => exact .res ih a b r
  | markWeak _ m w ih => exact .weak ih m w
  | mark _ a b r _ ih => exact .res ih a b r

theorem insert_le {a : LinEq V} {C D : LinClause V} (h : C ⊆ insert a D) :
    insert a C ⊆ insert a D := by
  intro t ht
  rcases Finset.mem_insert.mp ht with rfl | m
  · exact Finset.mem_insert_self _ _
  · exact h m

theorem keep_nopivot {e p : LinEq V} {C C' R : LinClause V} (h : C' ⊆ insert e C)
    (keep : C.erase p ⊆ R) (miss : p ∉ C') : C' ⊆ insert e R := by
  intro t ht
  rcases Finset.mem_insert.mp (h ht) with rfl | hc
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (keep (Finset.mem_erase.mpr ⟨fun eq => miss (eq ▸ ht),hc⟩))

theorem keep_erased {e p : LinEq V} {C C' R : LinClause V} (h : C' ⊆ insert e C)
    (keep : C.erase p ⊆ R) : C'.erase p ⊆ insert e R := by
  intro t ht
  obtain ⟨ne,m⟩ := Finset.mem_erase.mp ht
  rcases Finset.mem_insert.mp (h m) with rfl | hc
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (keep (Finset.mem_erase.mpr ⟨ne,hc⟩))

theorem lift_res {e : LinEq V} {C D C' D' R : LinClause V}
    (hr : IsLinResolvent C D R) (hc : C' ⊆ insert e C) (hd : D' ⊆ insert e D) :
    C' ⊆ insert e R ∨ D' ⊆ insert e R ∨
      ∃ S, IsLinResolvent C' D' S ∧ S ⊆ insert e R := by
  obtain ⟨f,_,_,rfl⟩ := hr
  by_cases a : (f,false) ∈ C'
  · by_cases b : (f,true) ∈ D'
    · right; right
      exact ⟨_,⟨f,a,b,rfl⟩,Finset.union_subset
        (keep_erased hc Finset.subset_union_left) (keep_erased hd Finset.subset_union_right)⟩
    · exact Or.inr (Or.inl (keep_nopivot hd Finset.subset_union_right b))
  · exact Or.inl (keep_nopivot hc Finset.subset_union_left a)

theorem keep_unit_mate {q : LinEq V} {C D R : LinClause V} (res : IsLinResolvent C D R)
    (marked : C=UnitClause q ∨ D=UnitClause q) :
    (UnitClause q = C ∧ insert (opposite q) D ⊆ insert (opposite q) R) ∨
      (UnitClause q = D ∧ insert (opposite q) C ⊆ insert (opposite q) R) := by
  obtain ⟨f,hc,hd,rfl⟩ := res
  rcases marked with rfl | rfl
  · have eq : (f,false)=q := Finset.mem_singleton.mp hc
    subst q
    left; refine ⟨rfl,insert_le ?_⟩
    intro t ht
    by_cases same : t=(f,true)
    · subst t; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨same,ht⟩))
  · have eq : (f,true)=q := Finset.mem_singleton.mp hd
    subst q
    right; refine ⟨rfl,insert_le ?_⟩
    intro t ht
    by_cases same : t=(f,false)
    · subst t; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨same,ht⟩))

theorem lift_weak {e : LinEq V} {C C' D : LinClause V} (hc : C' ⊆ insert e C)
    (weak : ∀ a, LinClauseSat a C → LinClauseSat a D) :
    ∀ a, LinClauseSat a C' → LinClauseSat a (insert e D) := by
  rintro a ⟨t,mt,st⟩
  rcases Finset.mem_insert.mp (hc mt) with rfl | mc
  · exact ⟨_,Finset.mem_insert_self _ _,st⟩
  · obtain ⟨b,mb,sb⟩ := weak a ⟨t,mc,st⟩
    exact ⟨_,Finset.mem_insert_of_mem mb,sb⟩

def TrueGiven (q : LinEq V) (C : LinClause V) : Prop :=
  ∀ a, LinEqSat a q → LinClauseSat a C

theorem flip_exact (a : V → Bool) (q : LinEq V) :
    LinEqSat a (opposite q) ↔ ¬LinEqSat a q := by
  obtain ⟨f,b⟩ := q
  by_cases h : Odd (f.filter (fun v => a v=true)).card <;>
    cases b <;> simp [LinEqSat,opposite,h]

theorem sound_res {C D R : LinClause V} (h : IsLinResolvent C D R)
    (a : V → Bool) (c : LinClauseSat a C) (d : LinClauseSat a D) : LinClauseSat a R := by
  obtain ⟨f,_,_,rfl⟩ := h
  obtain ⟨x,mx,sx⟩ := c
  obtain ⟨y,my,sy⟩ := d
  by_cases ex : x=(f,false)
  · by_cases ey : y=(f,true)
    · subst x; subst y
      exact False.elim ((flip_exact a (f,false)).mp sy sx)
    · exact ⟨y,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ey,my⟩),sy⟩
  · exact ⟨x,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ex,mx⟩),sx⟩

theorem relative_weak {q : LinEq V} {T C R : LinClause V}
    (sub : T ⊆ insert (opposite q) C)
    (h : ∀ a, LinEqSat a q → LinClauseSat a C → LinClauseSat a R) :
    ∀ a, LinClauseSat a T → LinClauseSat a (insert (opposite q) R) := by
  rintro a ⟨u,mu,su⟩
  by_cases s : LinEqSat a q
  · rcases Finset.mem_insert.mp (sub mu) with eq | c
    · subst u; exact ((flip_exact a q).mp su s).elim
    · obtain ⟨v,mv,sv⟩ := h a s ⟨u,c,su⟩
      exact ⟨v,Finset.mem_insert_of_mem mv,sv⟩
  · exact ⟨_,Finset.mem_insert_self _ _,(flip_exact a q).mpr s⟩

def HasShadow (q : LinEq V) (rho : List (LinClause V)) (c : LinClause V) : Prop :=
  TrueGiven q c ∨ ∃ t ∈ rho, t ⊆ insert (opposite q) c

structure Reduced (F : Set (LinClause V)) (q : LinEq V) (pi rho : List (LinClause V))
    (n : ℕ) : Prop where
  deriv : IsLinDerivation F rho
  size : rho.length + n ≤ pi.length
  unit : 0<n → UnitClause q ∈ rho
  exactZero : n=0 → rho=pi
  cover : ∀ c ∈ pi, HasShadow q rho c

theorem zero {F : Set (LinClause V)} {q : LinEq V} {pi : List (LinClause V)}
    (d : IsLinDerivation F pi) : Reduced F q pi pi 0 :=
  ⟨d,by simp,by omega,fun _ => rfl,fun c mc => Or.inr
    ⟨c,mc,fun _ m => Finset.mem_insert_of_mem m⟩⟩

theorem add_result {F : Set (LinClause V)} {q pi rho n}
    (old : Reduced F q pi rho n) (pos : 0<n)
    {c t : LinClause V} (der : IsLinDerivation F (t::rho)) (sub : t ⊆ insert (opposite q) c) :
    Reduced F q (c::pi) (t::rho) n := by
  refine ⟨der,by have := old.size; simp only [List.length_cons]; omega,
    fun _ => List.mem_cons_of_mem _ (old.unit pos),by omega,?_⟩
  intro b m
  rcases List.mem_cons.mp m with rfl | tail
  · exact Or.inr ⟨_,List.mem_cons_self,sub⟩
  · rcases old.cover b tail with rel | ⟨v,mv,sv⟩
    · exact Or.inl rel
    · exact Or.inr ⟨v,List.mem_cons_of_mem _ mv,sv⟩

theorem skip_result {F : Set (LinClause V)} {q pi rho n} (old : Reduced F q pi rho n)
    {c : LinClause V} (sh : HasShadow q rho c) {n' : ℕ} (pos : 0<n') (unit : UnitClause q∈rho)
    (sz : rho.length+n'≤(c::pi).length) : Reduced F q (c::pi) rho n' := by
  refine ⟨old.deriv,sz,fun _ => unit,by omega,?_⟩
  intro a m
  rcases List.mem_cons.mp m with rfl | tail
  · exact sh
  · exact old.cover _ tail

theorem reduce {F : Set (LinClause V)} {q pi n} (d : Counted F q pi n) :
    ∃ rho, Reduced F q pi rho n := by
  induction d with
  | start => exact ⟨_,zero .nil⟩
  | @ax pi n C prev h ih =>
    by_cases no : n=0
    · subst_vars; exact ⟨_,zero (.ax prev.deriv h)⟩
    · obtain ⟨rho,old⟩ := ih
      exact ⟨_,add_result old (by omega) (.ax old.deriv h) (fun _ m => Finset.mem_insert_of_mem m)⟩
  | @weak pi n C D prev m w ih =>
    by_cases no : n=0
    · subst_vars; exact ⟨_,zero (.weak prev.deriv m w)⟩
    · obtain ⟨rho,old⟩ := ih
      rcases old.cover _ m with rel | ⟨t,mt,sub⟩
      · exact ⟨_,skip_result old (Or.inl (fun a s => w a (rel a s))) (by omega) (old.unit (by omega))
          (by have := old.size; simp only [List.length_cons]; omega)⟩
      · exact ⟨_,add_result old (by omega) (.weak old.deriv mt (lift_weak sub w)) (Finset.Subset.refl _)⟩
  | @res pi n C D R prev mC mD hr ih =>
    by_cases no : n=0
    · subst_vars; exact ⟨_,zero (.res prev.deriv mC mD hr)⟩
    · obtain ⟨rho,old⟩ := ih
      have skipShadow (sh : HasShadow q rho R) : ∃ t, Reduced F q (R::pi) t n :=
        ⟨_,skip_result old sh (by omega) (old.unit (by omega))
          (by have := old.size; simp only [List.length_cons]; omega)⟩
      rcases old.cover _ mC with c | ⟨x,mx,hx⟩ <;> rcases old.cover _ mD with d | ⟨y,my,hy⟩
      · exact skipShadow (Or.inl (fun a s => sound_res hr a (c a s) (d a s)))
      · exact ⟨_,add_result old (by omega) (.weak old.deriv my
          (relative_weak hy (fun a s sy => sound_res hr a (c a s) sy))) (Finset.Subset.refl _)⟩
      · exact ⟨_,add_result old (by omega) (.weak old.deriv mx
          (relative_weak hx (fun a s sx => sound_res hr a sx (d a s)))) (Finset.Subset.refl _)⟩
      · rcases lift_res hr hx hy with sub | sub | ⟨t,ht,sub⟩
        · exact skipShadow (Or.inr ⟨_,mx,sub⟩)
        · exact skipShadow (Or.inr ⟨_,my,sub⟩)
        · exact ⟨_,add_result old (by omega) (.res old.deriv mx my ht) sub⟩
  | @markWeak pi n D prev m w ih =>
    obtain ⟨rho,old⟩ := ih
    have hu : UnitClause q∈rho := by
      by_cases pos : 0<n
      · exact old.unit pos
      · rw [old.exactZero (by omega)]; exact m
    exact ⟨_,skip_result old (Or.inl (fun a s => w a ⟨q,Finset.mem_singleton_self _,s⟩)) (by omega) hu
      (by have := old.size; simp only [List.length_cons]; omega)⟩
  | @mark pi n C D R prev mC mD hr marked ih =>
    obtain ⟨rho,old⟩ := ih
    have hu : UnitClause q∈rho := by
      by_cases pos : 0<n
      · exact old.unit pos
      · rw [old.exactZero (by omega)]; rcases marked with rfl | rfl <;> assumption
    have saved (sh : HasShadow q rho R) : ∃ t, Reduced F q (R::pi) t (n+1) :=
      ⟨_,skip_result old sh (by omega) hu (by have := old.size; simp only [List.length_cons]; omega)⟩
    rcases keep_unit_mate hr marked with ⟨eq,h⟩ | ⟨eq,h⟩
    · rcases old.cover _ mD with rel | ⟨t,m,sub⟩
      · exact saved (Or.inl (fun a s => sound_res hr a
          (eq ▸ (show LinClauseSat a (UnitClause q) from ⟨_,Finset.mem_singleton_self _,s⟩)) (rel a s)))
      · exact saved (Or.inr ⟨t,m,sub.trans h⟩)
    · rcases old.cover _ mC with rel | ⟨t,m,sub⟩
      · exact saved (Or.inl (fun a s => sound_res hr a (rel a s)
          (eq ▸ (show LinClauseSat a (UnitClause q) from ⟨_,Finset.mem_singleton_self _,s⟩))))
      · exact saved (Or.inr ⟨t,m,sub.trans h⟩)

theorem finish {F : Set (LinClause V)} {q : LinEq V} {pi n} (d : Counted F q pi n)
    (hempty : (∅ : LinClause V) ∈ pi) (pos : 0<n) :
    ∃ rho, IsLinDerivation F rho ∧ (∅ : LinClause V) ∈ rho ∧ rho.length+n≤pi.length+1 := by
  obtain ⟨rho,short⟩ := reduce d
  rcases short.cover _ hempty with rel | ⟨t,mt,sub⟩
  · have w : ∀ a, LinClauseSat a (UnitClause q) → LinClauseSat a (∅ : LinClause V) := by
      rintro a ⟨e,me,se⟩
      exact rel a ((Finset.mem_singleton.mp me) ▸ se)
    exact ⟨_,.weak short.deriv (short.unit pos) w,List.mem_cons_self,
      by have := short.size; simp only [List.length_cons]; omega⟩
  -- A representative of the empty clause is either empty or the opposite unit.
  · by_cases empty : t=∅
    · subst t; exact ⟨_,short.deriv,mt,by have := short.size; omega⟩
    · have et : t=UnitClause (opposite q) := by
        apply Finset.Subset.antisymm sub
        obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr empty
        have ex : x=opposite q := by simpa using sub hx
        subst x
        exact Finset.singleton_subset_iff.mpr hx
      have um := short.unit pos
      rw [et] at mt
      obtain ⟨f,b⟩ := q
      have der : IsLinDerivation F ((∅ : LinClause V)::rho) := by
        cases b
        · exact .res short.deriv um mt ⟨f,by simp [UnitClause],by simp [UnitClause,opposite],by simp [UnitClause,opposite]⟩
        · exact .res short.deriv mt um ⟨f,by simp [UnitClause,opposite],by simp [UnitClause],by simp [UnitClause,opposite]⟩
      exact ⟨_,der,List.mem_cons_self,by have := short.size; simp only [List.length_cons]; omega⟩

/-- A shortest refutation uses a particular unit as a weakening or resolution premise at most once. -/
theorem shortest_unit (F : Set (LinClause V)) {q pi n} (d : Counted F q pi n)
    (root : (∅ : LinClause V) ∈ pi)
    (shortest : ∀ rho, IsLinDerivation F rho → (∅ : LinClause V) ∈ rho → pi.length≤rho.length) :
    n≤1 := by
  by_contra! h
  obtain ⟨rho,der,ending,size⟩ := finish d root (by omega)
  have := shortest rho der ending
  omega

end PEqualNP.Outside.L_pcx_134_unit_all
