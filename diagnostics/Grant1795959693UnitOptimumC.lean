import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_166.UnitMinor
open PEqualNP.ProofComplexity Finset
abbrev Big := Fin 5 × Fin 4
abbrev Small := Fin 4 × Fin 3
def pigeon (m n : Nat) (i : Fin m) : Clause (Fin m × Fin n) := univ.image (fun j => ((i,j),true))
def collision (m n : Nat) (i k : Fin m) (j : Fin n) : Clause (Fin m × Fin n) :=
  {((i,j),false),((k,j),false)}
def raw (m n : Nat) : Finset (Clause (Fin m × Fin n)) :=
  (univ.image (pigeon m n)) ∪
    ((univ.filter (fun v : Fin m × Fin m × Fin n => v.1≠v.2.1)).image
       (fun v => collision m n v.1 v.2.1 v.2.2))
theorem raw_spec {m n : Nat} {C : Clause (Fin m×Fin n)} : C∈raw m n ↔ C∈PHP m n := by
  simp only [raw,mem_union,mem_image,mem_univ,mem_filter,true_and]
  constructor
  · rintro (⟨i,rfl⟩|⟨⟨i,k,j⟩,ne,rfl⟩)
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr ⟨i,k,j,ne,rfl⟩
  · rintro (⟨i,rfl⟩|⟨i,k,j,ne,rfl⟩)
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr ⟨⟨i,k,j⟩,ne,rfl⟩

def emb (p : Fin 5) (h : Fin 4) (u : Small) : Big := (p.succAbove u.1,h.succAbove u.2)
def lower (p : Fin 5) (h : Fin 4) (z : Big) : Small :=
  (⟨(z.1.val - (if p<z.1 then 1 else 0))%4, Nat.mod_lt _ (by decide)⟩,
   ⟨(z.2.val - (if h<z.2 then 1 else 0))%3, Nat.mod_lt _ (by decide)⟩)
def switch (p : Fin 5) (h : Fin 4) (u : Small) (z : Big) : Option (Small × Bool) :=
  if z=(p,h) then some (u,false)
  else if z=(p,(emb p h u).2) ∨ z=((emb p h u).1,h) then some (u,true)
  else if z=emb p h u ∨ z.1=p ∨ z.2=h then none
  else some (lower p h z,true)

def translate {A B : Type} [DecidableEq B] (f : A→Option (B×Bool)) (z : A×Bool) :
    Finset (B×Bool) :=
  match f z.1 with
  | none => ∅
  | some (w,s) => {(w,if z.2 then s else !s)}
def body {A B : Type} [DecidableEq B] (f : A→Option (B×Bool)) (c : Clause A) :=
  c.biUnion (translate f)
def paid {A B : Type} [DecidableEq A] [DecidableEq B] (pin : A→Bool) (f : A→Option (B×Bool)) (c : Clause A) : Bool :=
  decide (∀ z∈c, f z.1=none → z.2=pin z.1) &&
    decide (∀ z∈body f c, (z.1,!z.2)∉body f c)

end PEqualNP.Outside.L_pcx_166.UnitMinor
namespace PEqualNP.Outside.L_pcx_166.UnitMinor
open PEqualNP.ProofComplexity Finset
variable {A B : Type} [DecidableEq A] [DecidableEq B]
def flip (y : B×Bool) : B×Bool := (y.1,!y.2)
theorem twice (y : B×Bool) : flip (flip y)=y := by rcases y with ⟨a,b⟩; cases b <;> rfl
def Good (pin : A→Bool) (f : A→Option (B×Bool)) (c : Clause A) : Prop :=
  (∀ z∈c, f z.1=none → z.2=pin z.1) ∧ (∀ z∈body f c, flip z∉body f c)
def Join {T : Type} [DecidableEq T] (p n : Clause T) (w : T) :=
  p.erase (w,true) ∪ n.erase (w,false)
theorem monoBody (f : A→Option (B×Bool)) {a b : Clause A} (inc : a⊆b) :
    body f a⊆body f b := by
  intro z h
  obtain ⟨v,hv,mem⟩:=mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨v,inc hv,mem⟩
theorem peeled {f : A→Option (B×Bool)} {c r : Clause A} {w : A×Bool}
    (inc : c.erase w⊆r) (z : B×Bool) (hz : z∈body f c) : z∈body f r ∨ z∈translate f w := by
  obtain ⟨v,hv,mem⟩:=mem_biUnion.mp hz
  by_cases eq : v=w
  · exact Or.inr (eq ▸ mem)
  · exact Or.inl (mem_biUnion.mpr ⟨v,inc (mem_erase.mpr ⟨eq,hv⟩),mem⟩)
theorem fixedClean {pin : A→Bool} {f : A→Option (B×Bool)} {c r : Clause A} {w : A×Bool}
    (inc : c.erase w⊆r) (hr : Good pin f r) (rightBit : f w.1=none → w.2=pin w.1) :
    ∀ z∈c, f z.1=none → z.2=pin z.1 := by
  intro z mem off
  by_cases eq : z=w
  · subst z; exact rightBit off
  · exact hr.1 z (inc (mem_erase.mpr ⟨eq,mem⟩)) off
theorem boundedClean {pin : A→Bool} {f : A→Option (B×Bool)} {c r : Clause A}
    (ok : ∀ z∈c, f z.1=none → z.2=pin z.1) (hr : Good pin f r) (inc : body f c⊆body f r) :
    Good pin f c := ⟨ok,fun z hz opp=> hr.2 z (inc hz) (inc opp)⟩
theorem extraClean {pin : A→Bool} {f : A→Option (B×Bool)} {c r : Clause A} {v : B×Bool}
    (ok : ∀ z∈c, f z.1=none → z.2=pin z.1) (hr : Good pin f r)
    (inc : ∀ z∈body f c, z∈body f r ∨ z=v) (opp : flip v∉body f r) : Good pin f c := by
  refine ⟨ok,?_⟩
  intro z hz hy
  rcases inc z hz with h|e
  · rcases inc (flip z) hy with hh|eq
    · exact hr.2 _ h hh
    · have zz : flip v=z := by rw [←eq,twice]
      exact opp (zz.symm ▸ h)
  · subst z
    rcases inc (flip v) hy with hh|eq
    · exact opp hh
    · rcases v with ⟨i,b⟩; cases b <;> simp [flip] at eq

theorem localstep {pin : A→Bool} {f : A→Option (B×Bool)} {p n : Clause A} {w : A}
    (hr : Good pin f (Join p n w)) :
    (Good pin f p ∧ body f p⊆body f (Join p n w)) ∨
    (Good pin f n ∧ body f n⊆body f (Join p n w)) ∨
    (∃v : B×Bool, f w=some v ∧ Good pin f p ∧ Good pin f n ∧
      (∀z∈body f p, z∈body f (Join p n w) ∨ z=v) ∧
      (∀z∈body f n, z∈body f (Join p n w) ∨ z=flip v)) := by
  have lp : p.erase (w,true)⊆Join p n w := fun _ h=>mem_union_left _ h
  have ln : n.erase (w,false)⊆Join p n w := fun _ h=>mem_union_right _ h
  cases hw : f w with
  | none =>
    cases v : pin w with
    | true =>
      have inc : body f p⊆body f (Join p n w) := by
        intro z hz
        rcases peeled lp z hz with h|h
        · exact h
        · simp [translate,hw] at h
      exact Or.inl ⟨boundedClean (fixedClean lp hr (fun _=>v.symm)) hr inc,inc⟩
    | false =>
      have inc : body f n⊆body f (Join p n w) := by
        intro z hz
        rcases peeled ln z hz with h|h
        · exact h
        · simp [translate,hw] at h
      exact Or.inr (Or.inl ⟨boundedClean (fixedClean ln hr (fun _=>v.symm)) hr inc,inc⟩)
  | some v =>
    have op := fixedClean lp hr (by intro off; change f w=none at off; rw [hw] at off; contradiction)
    have on := fixedClean ln hr (by intro off; change f w=none at off; rw [hw] at off; contradiction)
    have bp : ∀z∈body f p, z∈body f (Join p n w) ∨ z=v := by
      intro z hz
      rcases peeled lp z hz with a|b
      · exact Or.inl a
      · right; rcases v with ⟨i,bv⟩; simpa [translate,hw] using b
    have bn : ∀z∈body f n, z∈body f (Join p n w) ∨ z=flip v := by
      intro z hz
      rcases peeled ln z hz with a|b
      · exact Or.inl a
      · right; rcases v with ⟨i,bv⟩; simpa [translate,hw,flip] using b
    by_cases a : v∈body f (Join p n w)
    · have inc : body f p⊆body f (Join p n w) := by
        intro z hz; rcases bp z hz with ok|rfl; exact ok; exact a
      exact Or.inl ⟨boundedClean op hr inc,inc⟩
    by_cases b : flip v∈body f (Join p n w)
    · have inc : body f n⊆body f (Join p n w) := by
        intro z hz; rcases bn z hz with ok|rfl; exact ok; exact b
      exact Or.inr (Or.inl ⟨boundedClean on hr inc,inc⟩)
    exact Or.inr (Or.inr ⟨v,rfl,extraClean op hr bp b,extraClean on hr bn (by simpa [twice] using a),bp,bn⟩)
end PEqualNP.Outside.L_pcx_166.UnitMinor
namespace PEqualNP.Outside.L_pcx_166.UnitMinor
open PEqualNP.ProofComplexity Finset
variable {A B : Type} [DecidableEq A] [DecidableEq B]
abbrev Mark (T : Type) := T × Clause T
inductive History (F : Set (Clause A)) : List (Clause A) → List (Mark A) → Prop
  | nil : History F [] []
  | ax {t tags c} : History F t tags → c∈F → History F (c::t) tags
  | res {t tags p n w} : History F t tags → p∈t → n∈t → (w,true)∈p → (w,false)∈n →
    History F (Join p n w::t) ((w,Join p n w)::tags)

theorem mark {F : Set (Clause A)} {t : List (Clause A)} (h : IsDerivation F t) :
    ∃tags, History F t tags := by
  induction h with
  | nil => exact ⟨_,History.nil⟩
  | ax prev ax ih => obtain ⟨tags,h⟩:=ih; exact ⟨_,History.ax h ax⟩
  | res prev mp mn step ih =>
    obtain ⟨tags,h⟩:=ih
    obtain ⟨w,pp,nn,rfl⟩:=step
    exact ⟨_,History.res h mp mn pp nn⟩

noncomputable def fee (pin : A→Bool) (f : A→Option (B×Bool)) (m : Mark A) : Nat := by
  classical
  exact if (f m.1).isSome=true ∧ Good pin f m.2 then 1 else 0

def Covers (pin : A→Bool) (f : A→Option (B×Bool)) (s : List (Clause B)) (c : Clause A) :=
  Good pin f c → ∃d∈s, d⊆body f c
theorem push {s : List (Clause B)} {F : Set (Clause B)} (hs : IsDerivation F s)
    {a b : Clause B} (ma : a∈s) (mb : b∈s) {y : B×Bool} (pa : y∈a) (nb : flip y∈b) :
    IsDerivation F ((a.erase y ∪ b.erase (flip y))::s) := by
  rcases y with ⟨w,k⟩
  cases k with
  | false =>
    apply IsDerivation.res hs mb ma
    exact ⟨w,nb,pa,Finset.union_comm _ _⟩
  | true =>
    apply IsDerivation.res hs ma mb
    exact ⟨w,pa,nb,rfl⟩

theorem compiler (pin : A→Bool) {F : Set (Clause A)} {G : Set (Clause B)} (f : A→Option (B×Bool))
    (seeds : List (Clause B)) (start : IsDerivation G seeds)
    (imageAx : ∀c∈F, Covers pin f seeds c) {t marks} (hist : History F t marks) :
    ∃s, IsDerivation G s ∧ s.length≤seeds.length+(marks.map (fee pin f)).sum ∧
      (∀ c∈seeds, c∈s) ∧ (∀c∈t, Covers pin f s c) := by
  classical
  induction hist with
  | nil => exact ⟨seeds,start,by simp,fun _ h=>h,by simp⟩
  | @ax t marks c hist ax ih =>
    obtain ⟨s,hs,size,inc,rep⟩:=ih
    refine ⟨s,hs,size,inc,?_⟩
    intro d mem hd
    rcases List.mem_cons.mp mem with rfl|old
    · obtain ⟨r,m,le⟩:=imageAx _ ax hd
      exact ⟨r,inc _ m,le⟩
    · exact rep _ old hd
  | @res t marks p n w hist mp mn pp nn ih =>
    obtain ⟨s,hs,size,inc,rep⟩:=ih
    let R := Join p n w
    have oldSize : s.length≤seeds.length+(((w,R)::marks).map (fee pin f)).sum := by
      simp only [List.map_cons,List.sum_cons]; omega
    have keep (head : Covers pin f s R) :
        ∃s', IsDerivation G s' ∧ s'.length≤seeds.length+(((w,R)::marks).map (fee pin f)).sum ∧
          (∀c∈seeds,c∈s') ∧ ∀c∈R::t,Covers pin f s' c :=
      ⟨s,hs,oldSize,inc,fun c m=>by rcases List.mem_cons.mp m with rfl|old; exact head; exact rep c old⟩
    by_cases ok : Good pin f R
    · rcases localstep ok with ⟨gp,sub⟩|⟨gn,sub⟩|⟨v,eq,gp,gn,ip,in'⟩
      · obtain ⟨d,m,dd⟩:=rep _ mp gp
        exact keep (fun _=>⟨d,m,fun _ h=>sub (dd h)⟩)
      · obtain ⟨d,m,dd⟩:=rep _ mn gn
        exact keep (fun _=>⟨d,m,fun _ h=>sub (dd h)⟩)
      · obtain ⟨a,ma,aa⟩:=rep _ mp gp
        obtain ⟨b,mb,bb⟩:=rep _ mn gn
        by_cases ap : a⊆body f R
        · exact keep (fun _=>⟨a,ma,ap⟩)
        by_cases bp : b⊆body f R
        · exact keep (fun _=>⟨b,mb,bp⟩)
        have pa : v∈a := by
          by_contra nn
          exact ap (fun z hz=>by rcases ip z (aa hz) with h|h; exact h; exact (nn (h ▸ hz)).elim)
        have nb : flip v∈b := by
          by_contra nn
          exact bp (fun z hz=>by rcases in' z (bb hz) with h|h; exact h; exact (nn (h ▸ hz)).elim)
        let d := a.erase v ∪ b.erase (flip v)
        have sub : d⊆body f R := by
          intro z hz
          rcases mem_union.mp hz with h|h
          · obtain ⟨ne,mem⟩:=mem_erase.mp h
            exact (ip z (aa mem)).resolve_right ne
          · obtain ⟨ne,mem⟩:=mem_erase.mp h
            exact (in' z (bb mem)).resolve_right ne
        have paidOne : fee pin f (w,R)=1 := by simp [fee,eq,ok]
        refine ⟨d::s,push hs ma mb pa nb,?_,fun c m=>List.mem_cons_of_mem _ (inc c m),?_⟩
        · change s.length+1 ≤ seeds.length + (fee pin f (w,R) + (marks.map (fee pin f)).sum)
          rw [paidOne]
          omega
        · intro c mem hc
          rcases List.mem_cons.mp mem with rfl|old
          · exact ⟨d,List.mem_cons_self,sub⟩
          · obtain ⟨e,ee,le⟩:=rep _ old hc
            exact ⟨e,List.mem_cons_of_mem _ ee,le⟩
    · exact keep (fun h=>(ok h).elim)
end PEqualNP.Outside.L_pcx_166.UnitMinor
namespace PEqualNP.Outside.L_pcx_166.UnitMinor
open PEqualNP.ProofComplexity Finset
theorem listRaw {V : Type} [DecidableEq V] (F : Set (Clause V)) (s : List (Clause V))
    (ok : ∀c∈s,c∈F) : IsDerivation F s := by
  induction s with
  | nil => exact IsDerivation.nil
  | cons c s ih =>
    exact IsDerivation.ax (ih (fun d h=>ok d (List.mem_cons_of_mem c h))) (ok c List.mem_cons_self)
theorem goodPaid {pin : Big→Bool} {f : Big→Option (Small×Bool)} {c : Clause Big} (h : Good pin f c) :
    paid pin f c=true := by
  simp only [paid,Bool.and_eq_true,decide_eq_true_eq]
  exact h
theorem littleSize : (raw 4 3).card=22 := by decide +kernel

def pin (z : Big) : Bool := decide (z≠((0,0) : Big))
def small (z : Big) : Option (Small×Bool) :=
  if z.1=0 ∨ z.2=0 then none else some (lower 0 0 z,true)
def unit : Clause Big := {(((0,0) : Big),false)}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
theorem mapped : ((raw 5 4).filter (fun c=>paid pin small c)).image (body small)=raw 4 3 := by decide +kernel
theorem unitFree : Good pin small unit := by
  constructor
  · intro z h _
    obtain rfl := Finset.mem_singleton.mp h
    decide
  · simp [unit,body,translate,small]
theorem unitBody : body small unit=∅ := by simp [unit,body,translate,small]

theorem unitPrefix {π : List (Clause Big)} (hp : IsDerivation (PHP 5 4) π) (hu : unit∈π) :
    ∃ marks, History (PHP 5 4) π marks ∧ ∃ ρ : List (Clause Small),
      IsRefutation (PHP 4 3) ρ ∧ ρ.length≤22+(marks.map (fee pin small)).sum := by
  classical
  obtain ⟨ms,hist⟩ := mark hp
  let seed := (raw 4 3).toList
  have seeds : IsDerivation (PHP 4 3) seed := listRaw _ _ (fun c m=>raw_spec.mp (Finset.mem_toList.mp m))
  have axs : ∀c∈PHP 5 4, Covers pin small seed c := by
    intro c hc gc
    have h : body small c ∈ ((raw 5 4).filter (fun q=>paid pin small q)).image (body small) :=
      mem_image.mpr ⟨c,mem_filter.mpr ⟨raw_spec.mpr hc,goodPaid gc⟩,rfl⟩
    rw [mapped] at h
    exact ⟨_,Finset.mem_toList.mpr h,fun _ m=>m⟩
  obtain ⟨s,hs,size,_,rep⟩ := compiler pin small seed seeds axs hist
  obtain ⟨d,md,inc⟩ := rep _ hu unitFree
  rw [unitBody] at inc
  have eq : d=∅ := Finset.subset_empty.mp inc
  exact ⟨ms,hist,s,⟨hs,eq ▸ md⟩,by simpa [seed,littleSize] using size⟩
end PEqualNP.Outside.L_pcx_166.UnitMinor

namespace PEqualNP.Outside.L_pcx_166.UnitRaws
open PEqualNP.ProofComplexity
abbrev V := Fin 5 × Fin 4
abbrev C := Clause V
def bits (word : Nat) (z : V) := word.testBit (4*z.1.val+z.2.val)
def pigeon (p : Fin 5) : C := Finset.univ.image (fun h : Fin 4 => ((p,h),true))
def coll (p q : Fin 5) (h : Fin 4) : C := {((p,h),false),((q,h),false)}
def fails (s : V → Bool) (A : C) := ∀ l∈A,s l.1≠l.2
def ax : Fin 45 → C
  | 0 => pigeon 0
  | 1 => pigeon 1
  | 2 => pigeon 2
  | 3 => pigeon 3
  | 4 => pigeon 4
  | 5 => coll 0 1 0
  | 6 => coll 0 2 0
  | 7 => coll 0 3 0
  | 8 => coll 0 4 0
  | 9 => coll 1 2 0
  | 10 => coll 1 3 0
  | 11 => coll 1 4 0
  | 12 => coll 2 3 0
  | 13 => coll 2 4 0
  | 14 => coll 3 4 0
  | 15 => coll 0 1 1
  | 16 => coll 0 2 1
  | 17 => coll 0 3 1
  | 18 => coll 0 4 1
  | 19 => coll 1 2 1
  | 20 => coll 1 3 1
  | 21 => coll 1 4 1
  | 22 => coll 2 3 1
  | 23 => coll 2 4 1
  | 24 => coll 3 4 1
  | 25 => coll 0 1 2
  | 26 => coll 0 2 2
  | 27 => coll 0 3 2
  | 28 => coll 0 4 2
  | 29 => coll 1 2 2
  | 30 => coll 1 3 2
  | 31 => coll 1 4 2
  | 32 => coll 2 3 2
  | 33 => coll 2 4 2
  | 34 => coll 3 4 2
  | 35 => coll 0 1 3
  | 36 => coll 0 2 3
  | 37 => coll 0 3 3
  | 38 => coll 0 4 3
  | 39 => coll 1 2 3
  | 40 => coll 1 3 3
  | 41 => coll 1 4 3
  | 42 => coll 2 3 3
  | 43 => coll 2 4 3
  | _ => coll 3 4 3
def key : Fin 26 → Fin 45
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | 5 => 6
  | 6 => 7
  | 7 => 8
  | 8 => 19
  | 9 => 20
  | 10 => 21
  | 11 => 22
  | 12 => 23
  | 13 => 24
  | 14 => 29
  | 15 => 30
  | 16 => 31
  | 17 => 32
  | 18 => 33
  | 19 => 34
  | 20 => 39
  | 21 => 40
  | 22 => 41
  | 23 => 42
  | 24 => 43
  | _ => 44
def word : Fin 26 → Nat
  | 0 => 541185
  | 1 => 540705
  | 2 => 525345
  | 3 => 33825
  | 4 => 541201
  | 5 => 540961
  | 6 => 529441
  | 7 => 99361
  | 8 => 541217
  | 9 => 533537
  | 10 => 164897
  | 11 => 533057
  | 12 => 164417
  | 13 => 141377
  | 14 => 533569
  | 15 => 541249
  | 16 => 295489
  | 17 => 541729
  | 18 => 295969
  | 19 => 280609
  | 20 => 272513
  | 21 => 295553
  | 22 => 541313
  | 23 => 296993
  | 24 => 542753
  | _ => 558113

theorem rowsListed : ∀ p : Fin 5, ∃ i : Fin 45, ax i=pigeon p := by
  intro p; fin_cases p <;> first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩ | exact ⟨4,rfl⟩
theorem colsListed : ∀ (p q : Fin 5) (h : Fin 4), p≠q → ∃ i : Fin 45, ax i=coll p q h := by
  intro p q h ne
  fin_cases p <;> fin_cases q <;> first | exact False.elim (ne rfl) | (fin_cases h <;> decide +kernel)
theorem listed {A : C} (raw : A ∈ PHP 5 4) : ∃ i : Fin 45, ax i=A := by
  rcases raw with ⟨p,rfl⟩ | ⟨p,q,h,ne,rfl⟩
  · exact rowsListed p
  · exact colsListed p q h ne

def misses (w : Nat) (A : C) := decide (∀ l : V × Bool, l∈A → bits w l.1≠l.2)
theorem misses_iff {w : Nat} {A : C} : misses w A=true ↔ fails (bits w) A := by
  simp [misses,fails]

theorem one (i : Fin 26) : bits (word i) (0,0)=true := by fin_cases i <;> decide +kernel
theorem unique (i : Fin 26) (j : Fin 45) (h : misses (word i) (ax j)=true) : j=key i := by
  have checked : ∀ (k : Fin 26), (List.finRange 45).all
      (fun j => !(misses (word k) (ax j)) || j==key k)=true := by
    intro k; fin_cases k <;> decide +kernel
  have q := (List.all_eq_true.mp (checked i)) j (by simp)
  simpa [h] using q
theorem labels : Function.Injective (fun i : Fin 26 => ax (key i)) := by
  intro a b
  have checked : ∀ i : Fin 26, (List.finRange 26).all
      (fun j=> decide (ax (key i) ≠ ax (key j)) || i==j)=true := by
    intro i; fin_cases i <;> decide +kernel
  intro e
  have q := (List.all_eq_true.mp (checked a)) b (by simp)
  simpa [e] using q

theorem backing {π : List C} {s : V→Bool} {A : C}
    (d : IsDerivation (PHP 5 4) π) (mem : A∈π) (bad : fails s A) :
    ∃ B∈π,B∈PHP 5 4 ∧ fails s B := by
  induction d generalizing A with
  | nil => simp at mem
  | @ax l C pre raw ih =>
    rcases List.mem_cons.mp mem with eq|old
    · subst A; exact ⟨C,by simp,raw,bad⟩
    · obtain ⟨B,b,f,k⟩ := ih old bad
      exact ⟨B,List.mem_cons_of_mem _ b,f,k⟩
  | @res l C D R pre mc md rule ih =>
    have prev : ∃ B∈l,B∈PHP 5 4 ∧ fails s B := by
      rcases List.mem_cons.mp mem with eq|old
      · subst A
        obtain ⟨v,_,_,e⟩ := rule
        cases hv : s v with
        | false =>
          apply ih mc
          intro t ht
          by_cases pos : t=(v,true)
          · subst t; simp [hv]
          · exact bad t (by rw [e];exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨pos,ht⟩))
        | true =>
          apply ih md
          intro t ht
          by_cases neg : t=(v,false)
          · subst t; simp [hv]
          · exact bad t (by rw [e];exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨neg,ht⟩))
      · exact ih old bad
    obtain ⟨B,b,f,k⟩ := prev
    exact ⟨B,List.mem_cons_of_mem _ b,f,k⟩

theorem protected26 {π : List C} (d : IsDerivation (PHP 5 4) π)
    (unit : ({(((0,0) : V),false)} : C)∈π) :
    ∀ i : Fin 26, ax (key i)∈π := by
  intro i
  have fail : fails (bits (word i)) ({(((0,0) : V),false)} : C) := by
    intro t mem
    obtain rfl := Finset.mem_singleton.mp mem
    simpa using one i
  obtain ⟨B,mem,raw,bad⟩ := backing d unit fail
  obtain ⟨j,rfl⟩ := listed raw
  rw [← unique i j (misses_iff.mpr bad)]
  exact mem
end PEqualNP.Outside.L_pcx_166.UnitRaws
namespace PEqualNP.Outside.L_pcx_166.UnitLedger
open PEqualNP.ProofComplexity Finset
open PEqualNP.Outside.L_pcx_166.UnitMinor
open PEqualNP.Outside.L_pcx_166

theorem parentFails {p n : Clause Big} {v : Big} {s : Big → Bool} (bad : UnitRaws.fails s (Join p n v)) :
    (s v=false → UnitRaws.fails s p) ∧ (s v=true → UnitRaws.fails s n) := by
  constructor
  · intro sv l lm
    by_cases e : l=(v,true)
    · subst l; simp [sv]
    · exact bad _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e,lm⟩))
  · intro sv l lm
    by_cases e : l=(v,false)
    · subst l; simp [sv]
    · exact bad _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨e,lm⟩))

theorem rawSites {t marks} (hist : History (PHP 5 4) t marks) :
    ∃ roots : List (Clause Big), roots.length + marks.length = t.length ∧
      (∀ A∈roots,A∈PHP 5 4) ∧ ∀ (C : Clause Big), C∈t →
        ∀ s, UnitRaws.fails s C → ∃ A∈roots,UnitRaws.fails s A := by
  induction hist with
  | nil => exact ⟨[],rfl,by simp,by simp⟩
  | @ax t tags c prev raw ih =>
    obtain ⟨rs,sz,hf,rep⟩ := ih
    refine ⟨c::rs,by simp only [List.length_cons]; omega,?_,?_⟩
    · intro A m
      rcases List.mem_cons.mp m with rfl|old
      · exact raw
      · exact hf _ old
    · intro C m s fail
      rcases List.mem_cons.mp m with rfl|old
      · exact ⟨_,List.mem_cons_self,fail⟩
      · obtain ⟨A,ma,qa⟩ := rep _ old s fail
        exact ⟨A,List.mem_cons_of_mem _ ma,qa⟩
  | @res t tags p n w prev hp hn pp nn ih =>
    obtain ⟨rs,sz,hf,rep⟩ := ih
    refine ⟨rs,by simp only [List.length_cons]; omega,hf,?_⟩
    intro C mem s fail
    rcases List.mem_cons.mp mem with rfl|old
    · cases val : s w with
      | false => exact rep _ hp s ((parentFails fail).1 val)
      | true => exact rep _ hn s ((parentFails fail).2 val)
    · exact rep _ old s fail

theorem pivotSite {t marks} (hist : History (PHP 5 4) t marks) {x : Big}
    {a b : Big→Bool} (same : ∀ z, z≠x → a z=b z)
    (sep : ∀ D∈PHP 5 4, UnitRaws.fails a D → UnitRaws.fails b D → False) :
    ∀ C∈t, UnitRaws.fails a C → UnitRaws.fails b C → ∃ m∈marks,m.1=x := by
  induction hist with
  | nil => simp
  | @ax t tags c prev raw ih =>
    intro A m fa fb
    rcases List.mem_cons.mp m with rfl|old
    · exact (sep _ raw fa fb).elim
    · exact ih _ old fa fb
  | @res t tags p n w prev hp hn pp nn ih =>
    intro C mem fa fb
    have lift (e : ∃ m∈tags,m.1=x) : ∃ m∈(w,Join p n w)::tags,m.1=x := by
      obtain ⟨m,mm,eq⟩ := e; exact ⟨m,List.mem_cons_of_mem _ mm,eq⟩
    rcases List.mem_cons.mp mem with rfl|old
    · by_cases eq : w=x
      · exact ⟨_,List.mem_cons_self,eq⟩
      · apply lift
        have samev := same w eq
        cases hv : a w with
        | false => exact ih _ hp ((parentFails fa).1 hv) ((parentFails fb).1 (samev.symm.trans hv))
        | true => exact ih _ hn ((parentFails fa).2 hv) ((parentFails fb).2 (samev.symm.trans hv))
    · exact lift (ih _ old fa fb)

def top (i : Fin 4) : Fin 26 := ⟨i.val,by omega⟩
def bottom (i : Fin 4) : Fin 26 := ⟨i.val+4,by omega⟩
def cell (i : Fin 4) : Big := (i.succ,0)
theorem twinDiff : ∀ (i : Fin 4) (z : Big), z≠cell i →
    UnitRaws.bits (UnitRaws.word (top i)) z = UnitRaws.bits (UnitRaws.word (bottom i)) z := by decide +kernel
theorem keysApart : ∀ i : Fin 4,UnitRaws.key (top i)≠UnitRaws.key (bottom i) := by decide +kernel

theorem failWord (i : Fin 26) : UnitRaws.fails (UnitRaws.bits (UnitRaws.word i)) unit := by
  intro t mem
  obtain rfl := Finset.mem_singleton.mp mem
  simpa using UnitRaws.one i
theorem chargeColumn (ms : List (Mark Big)) :
    (ms.map (fee pin small)).sum + (ms.filter (fun m=>m.1.2==0)).length ≤ ms.length := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    by_cases z : m.1.2=0
    · have free : fee pin small m=0 := by simp [fee,small,z]
      simp only [List.map_cons,List.sum_cons,free,Nat.zero_add,List.filter_cons,List.length_cons]
      simp [z] <;> omega
    · have click : fee pin small m ≤ 1 := by unfold fee; split <;> omega
      simp only [List.map_cons,List.sum_cons,List.filter_cons,List.length_cons]
      simp [z] <;> omega

theorem unitCost {k : Nat} {π : List (Clause Big)} (d : IsDerivation (PHP 5 4) π) (mem : unit∈π)
    (smallFloor : ∀ ρ : List (Clause Small), IsRefutation (PHP 4 3) ρ → k≤ρ.length) :
    k+8≤π.length := by
  classical
  obtain ⟨ms,H,ρ,refute,size⟩ := unitPrefix d mem
  obtain ⟨roots,length,raw,sound⟩ := rawSites H
  have uses (i : Fin 26) : UnitRaws.ax (UnitRaws.key i)∈roots := by
    obtain ⟨A,al,fail⟩ := sound _ mem _ (failWord i)
    obtain ⟨j,rfl⟩ := UnitRaws.listed (raw _ al)
    rw [←UnitRaws.unique i j (UnitRaws.misses_iff.mpr fail)]
    exact al
  let f (i : Fin 26) : ↥roots.toFinset := ⟨_,List.mem_toFinset.mpr (uses i)⟩
  have fi : Function.Injective f := fun _ _ e=>UnitRaws.labels (congrArg Subtype.val e)
  have card := Fintype.card_le_of_injective f fi
  have rawCount : 26 ≤ roots.length := by
    have h : 26≤roots.toFinset.card := by
      calc
        26 = Fintype.card (Fin 26) := (Fintype.card_fin _).symm
        _ ≤ Fintype.card ↥roots.toFinset := card
        _ = _ := Fintype.card_coe roots.toFinset
    exact le_trans h (List.toFinset_card_le (l:=roots))
  let zero := ms.filter (fun m=>m.1.2==0)
  have all4 (i : Fin 4) : ∃ m∈zero,m.1=cell i := by
    have separate (D : Clause Big) (r : D∈PHP 5 4)
        (a : UnitRaws.fails (UnitRaws.bits (UnitRaws.word (top i))) D)
        (b : UnitRaws.fails (UnitRaws.bits (UnitRaws.word (bottom i))) D) : False := by
      obtain ⟨j,rfl⟩ := UnitRaws.listed r
      exact keysApart i ((UnitRaws.unique _ _ (UnitRaws.misses_iff.mpr a)).symm.trans (UnitRaws.unique _ _ (UnitRaws.misses_iff.mpr b)))
    obtain ⟨m,hm,eq⟩ := pivotSite H (twinDiff i) separate _ mem (failWord _) (failWord _)
    exact ⟨m,List.mem_filter.mpr ⟨hm,by simp [eq,cell]⟩,eq⟩
  choose v hv he using all4
  let pick (i : Fin 4) : ↥zero.toFinset := ⟨_,List.mem_toFinset.mpr (hv i)⟩
  have inj : Function.Injective pick := by
    intro i j eq
    have e : v i=v j := congrArg Subtype.val eq
    have same : cell i=cell j := (he i).symm.trans ((congrArg Prod.fst e).trans (he j))
    have q := congrArg (fun a : Big=>a.1.val) same
    exact Fin.ext (by simpa [cell] using q)
  have four : 4 ≤ zero.length := by
    have c := Fintype.card_le_of_injective pick inj
    have b : 4 ≤ zero.toFinset.card := by
      calc
        4 = Fintype.card (Fin 4) := (Fintype.card_fin _).symm
        _ ≤ Fintype.card ↥zero.toFinset := c
        _ = _ := Fintype.card_coe zero.toFinset
    exact le_trans b (List.toFinset_card_le (l:=zero))
  have budget := chargeColumn ms
  change 4 ≤ (ms.filter (fun m=>m.1.2==0)).length at four
  have paid : (ms.map (fee pin small)).sum + 4 ≤ ms.length := (Nat.add_le_add_left four _).trans budget
  have h := smallFloor ρ refute
  omega
end PEqualNP.Outside.L_pcx_166.UnitLedger
namespace PEqualNP.Outside.L_pcx_166.GuardLift
open PEqualNP.ProofComplexity Finset
abbrev S := Fin 4 × Fin 3
abbrev B := Fin 5 × Fin 4
def cell (x : S) : B := (x.1.succ,x.2.succ)
def liftL (l : Literal S) : Literal B := (cell l.1,l.2)
def liftC (c : Clause S) : Clause B := c.image liftL
def g : Literal B := ((0,0),false)
def row (m n : Nat) (i : Fin m) : Clause (Fin m × Fin n) :=
  univ.image fun h : Fin n => ((i,h),true)
def col (m n : Nat) (i j : Fin m) (h : Fin n) : Clause (Fin m × Fin n) :=
  {((i,h),false),((j,h),false)}
def seeded (i : Fin 4) : Clause B := row 5 4 i.succ
def collision (i : Fin 4) : Clause B := col 5 4 0 i.succ 0
def bank : List (Clause B) :=
 [seeded 0,seeded 1,seeded 2,seeded 3,collision 0,collision 1,collision 2,collision 3]
theorem rawSeed (i : Fin 4) : seeded i ∈ PHP 5 4 := Or.inl ⟨i.succ,rfl⟩
theorem rawCollision (i : Fin 4) : collision i ∈ PHP 5 4 :=
  Or.inr ⟨0,i.succ,0,by intro e; have v := congrArg Fin.val e; simp at v,rfl⟩
theorem seedList {xs : List (Clause B)} (ok : ∀x∈xs,x∈PHP 5 4) :
    IsDerivation (PHP 5 4) xs := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    exact .ax (ih (fun x m=>ok x (List.mem_cons_of_mem a m))) (ok a List.mem_cons_self)
theorem ready : IsDerivation (PHP 5 4) bank := by
  apply seedList
  intro x m
  simp only [bank,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with e|e|e|e|e|e|e|e <;> subst x <;> first | exact rawSeed _ | exact rawCollision _
theorem library : ∀ i : Fin 4, seeded i∈bank ∧ collision i∈bank ∧
    ((i.succ,0),true)∈seeded i ∧ ((i.succ,0),false)∈collision i ∧
    insert g (liftC (row 4 3 i))=(seeded i).erase ((i.succ,0),true) ∪ (collision i).erase ((i.succ,0),false) := by
  intro i
  fin_cases i <;> simp only [bank,seeded,collision,row,col,liftC,g] <;> decide +kernel
theorem negs : ∀ (i j : Fin 4) (h : Fin 3), liftC (col 4 3 i j h) = col 5 4 i.succ j.succ h.succ := by decide +kernel
theorem inject : Function.Injective liftL := by
  intro a b eq
  have all : ∀ a b : Literal S, liftL a=liftL b → a=b := by decide +kernel
  exact all a b eq
theorem distinct : ∀ l : Literal S, g ≠ liftL l := by decide +kernel
theorem eraseLift (a : Clause S) (l : Literal S) :
    (liftC a).erase (liftL l)=liftC (a.erase l) := by
  ext x
  simp only [liftC,Finset.mem_erase,Finset.mem_image]
  constructor
  · rintro ⟨ne,y,mem,rfl⟩
    exact ⟨y,⟨fun z=>ne (congrArg liftL z),mem⟩,rfl⟩
  · rintro ⟨y,⟨ne,mem⟩,rfl⟩
    exact ⟨fun z=>ne (inject z),y,mem,rfl⟩
def tagged (s : Clause S) (b : Clause B) := b=insert g (liftC s) ∨
  (b=liftC s ∧ ∃ (i j : Fin 4) (h : Fin 3), s=col 4 3 i j h)
theorem combineBoth {α : Type} [DecidableEq α] (g : α) (A D : Finset α) :
    insert g (A ∪ D) = insert g A ∪ insert g D := by
  apply Finset.ext
  intro w
  simp only [Finset.mem_insert,Finset.mem_union]
  constructor
  · rintro (eq|a|d)
    · exact Or.inl (Or.inl eq)
    · exact Or.inl (Or.inr a)
    · exact Or.inr (Or.inr d)
  · rintro ((eq|a)|(eq|d))
    · exact Or.inl eq
    · exact Or.inr (Or.inl a)
    · exact Or.inl eq
    · exact Or.inr (Or.inr d)
theorem combineLeft {α : Type} [DecidableEq α] (g : α) (A D : Finset α) :
    insert g (A ∪ D) = insert g A ∪ D := by
  apply Finset.ext
  intro w
  simp only [Finset.mem_insert,Finset.mem_union]
  exact or_assoc.symm
theorem step {p n t : Clause S} {p' n' : Clause B} (dp : tagged p p') (dn : tagged n n')
    (rule : IsResolvent p n t) : IsResolvent p' n' (insert g (liftC t)) := by
  obtain ⟨v,pp,nn,rfl⟩ := rule
  have a : liftL (v,true) ∈ liftC p := Finset.mem_image_of_mem _ pp
  have b : liftL (v,false) ∈ liftC n := Finset.mem_image_of_mem _ nn
  rcases dp with rfl|⟨_,i,j,h,ep⟩
  · refine ⟨cell v,Finset.mem_insert_of_mem a,?_,?_⟩
    · rcases dn with rfl|⟨rfl,_⟩
      · exact Finset.mem_insert_of_mem b
      · exact b
    · have er (A : Clause B) (l : Literal S) :
          (insert g A).erase (liftL l) = insert g (A.erase (liftL l)) := by
        ext w
        simp only [Finset.mem_erase,Finset.mem_insert]
        have ne:=distinct l
        aesop
      change insert g (liftC (p.erase (v,true) ∪ n.erase (v,false))) =
        (insert g (liftC p)).erase (liftL (v,true)) ∪ n'.erase (liftL (v,false))
      have mapUnion (A D : Clause S) : liftC (A∪D)=liftC A ∪ liftC D := by simp only [liftC,Finset.image_union]
      rcases dn with rfl|⟨rfl,_⟩
      · rw [mapUnion,er,er,eraseLift,eraseLift]
        exact combineBoth _ _ _
      · rw [mapUnion,er,eraseLift,eraseLift]
        exact combineLeft _ _ _
  · subst p
    simp [col] at pp
theorem replay {π : List (Clause S)} (d : IsDerivation (PHP 4 3) π) :
    ∃ out : List (Clause B), IsDerivation (PHP 5 4) out ∧ out.length=π.length+8 ∧
      (∀a∈bank,a∈out) ∧ ∀a∈π,∃b∈out,tagged a b := by
  induction d with
  | nil => exact ⟨bank,ready,rfl,fun _ m=>m,by simp⟩
  | @ax π a d ax ih =>
    obtain ⟨out,h,len,pre,rep⟩ := ih
    have add (b : Clause B) (h2 : IsDerivation (PHP 5 4) (b::out)) (tag : tagged a b) :
        ∃ out' : List (Clause B), IsDerivation (PHP 5 4) out' ∧ out'.length=(a::π).length+8 ∧
          (∀x∈bank,x∈out') ∧ ∀x∈a::π,∃y∈out',tagged x y := by
      refine ⟨_,h2,by simp [len,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm],fun x m=>List.mem_cons_of_mem _ (pre _ m),?_⟩
      intro x m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨b,List.mem_cons_self,tag⟩
      · obtain ⟨y,mm,ty⟩ := rep _ m
        exact ⟨y,List.mem_cons_of_mem _ mm,ty⟩
    rcases ax with ⟨i,rfl⟩|⟨i,j,hole,ne,rfl⟩
    · obtain ⟨ha,hb,pp,nn,eq⟩ := library i
      exact add _ (.res h (pre _ ha) (pre _ hb) ⟨_,pp,nn,eq⟩) (Or.inl rfl)
    · apply add (liftC (col 4 3 i j hole)) (.ax h ?_) (Or.inr ⟨rfl,i,j,hole,rfl⟩)
      rw [negs]
      exact Or.inr ⟨i.succ,j.succ,hole.succ,fun e=>ne (Fin.succ_inj.mp e),rfl⟩
  | @res π p n r d mp mn rule ih =>
    obtain ⟨out,h,len,pre,rep⟩ := ih
    obtain ⟨p',pm,pa⟩ := rep _ mp
    obtain ⟨n',nm,na⟩ := rep _ mn
    let z := insert g (liftC r)
    refine ⟨z::out,.res h pm nm (step pa na rule),by simp [len,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm],
      fun a m=>List.mem_cons_of_mem _ (pre _ m),?_⟩
    intro a mem
    rcases List.mem_cons.mp mem with rfl|mm
    · exact ⟨z,List.mem_cons_self,Or.inl rfl⟩
    · obtain ⟨b,bm,ab⟩ := rep _ mm
      exact ⟨b,List.mem_cons_of_mem _ bm,ab⟩
theorem unitFrom {π : List (Clause S)} (d : IsRefutation (PHP 4 3) π) :
    ∃ out : List (Clause B), IsDerivation (PHP 5 4) out ∧ {g}∈out ∧ out.length=π.length+8 := by
  obtain ⟨out,h,len,_,rep⟩ := replay d.1
  obtain ⟨b,bm,tag⟩ := rep ∅ d.2
  rcases tag with eq|⟨_,i,j,k,im⟩
  · exact ⟨out,h,by simpa [eq,liftC] using bm,len⟩
  · have no : ∀(i j : Fin 4)(k : Fin 3), (∅ : Clause S) ≠ col 4 3 i j k := by decide +kernel
    exact False.elim (no i j k im)
end PEqualNP.Outside.L_pcx_166.GuardLift

namespace PEqualNP.Outside.L_pcx_166.UnitOptimum
open PEqualNP.ProofComplexity
theorem iffBudget (k : Nat) :
    (∃ q : List (Clause GuardLift.S), IsRefutation (PHP 4 3) q ∧ q.length≤k) ↔
    (∃ p : List (Clause GuardLift.B), IsDerivation (PHP 5 4) p ∧ {GuardLift.g}∈p ∧ p.length≤k+8) := by
  constructor
  · rintro ⟨q,d,le⟩
    obtain ⟨p,v,unit,sz⟩ := GuardLift.unitFrom d
    exact ⟨p,v,unit,by omega⟩
  · rintro ⟨p,v,one,le⟩
    by_contra bad
    have floor (q : List (Clause GuardLift.S)) (d : IsRefutation (PHP 4 3) q) : k+1≤q.length := by
      by_contra loss
      exact bad ⟨q,d,by omega⟩
    have low := UnitLedger.unitCost v one floor
    omega
end PEqualNP.Outside.L_pcx_166.UnitOptimum
