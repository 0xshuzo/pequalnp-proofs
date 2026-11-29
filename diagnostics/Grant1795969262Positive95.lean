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

end PEqualNP.Outside.L_pcx_166.UnitLedger
namespace PositiveCosts166
open PEqualNP.ProofComplexity Finset
open PEqualNP.Outside.L_pcx_166
open PEqualNP.Outside.L_pcx_166.UnitMinor
def token : Clause Big := {(((0,0) : Big),true)}
def anchor : Fin 7 → Big
  | 0 => (0,1)
  | 1 => (0,2)
  | 2 => (0,3)
  | 3 => (1,0)
  | 4 => (2,0)
  | 5 => (3,0)
  | _ => (4,0)
def fixed (i : Fin 7) (z : Big) := decide (z ≠ anchor i)
def substMap (i : Fin 7) (z : Big) : Option (Small × Bool) :=
  if z.1=(anchor i).1 ∨ z.2=(anchor i).2 then none
  else some (lower (anchor i).1 (anchor i).2 z,true)
def active (i : Fin 7) (z : Big) : Nat := if (substMap i z).isSome then 1 else 0
def mass (z : Big) :=
  active 0 z + active 1 z + active 2 z + active 3 z + active 4 z + active 5 z + active 6 z
theorem atom (z : Big) : mass z + (if z.2=0 then 2 else if z.1=0 then 1 else 0) ≤ 5 := by
  have closed : ∀ z : Big, mass z + (if z.2=0 then 2 else if z.1=0 then 1 else 0) ≤ 5 := by decide +kernel
  exact closed z
theorem intact (i : Fin 7) : Good (fixed i) (substMap i) token := by
  apply And.intro
  · intro z mem erased
    obtain rfl := Finset.mem_singleton.mp mem
    fin_cases i <;> decide
  · intro z hz
    have empty : ∀ i : Fin 7, body (substMap i) token=∅ := by decide +kernel
    rw [empty] at hz
    exact False.elim (Finset.notMem_empty _ hz)
theorem projected (i : Fin 7) : body (substMap i) token=∅ := by
  have e : ∀ i : Fin 7, body (substMap i) token=∅ := by decide +kernel
  exact e i
end PositiveCosts166
namespace PositiveCosts166
open PEqualNP.ProofComplexity Finset
open PEqualNP.Outside.L_pcx_166
open PEqualNP.Outside.L_pcx_166.UnitMinor
def key : Fin 41 → Fin 45
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 9
  | 6 => 10
  | 7 => 11
  | 8 => 12
  | 9 => 13
  | 10 => 14
  | 11 => 15
  | 12 => 16
  | 13 => 17
  | 14 => 18
  | 15 => 19
  | 16 => 20
  | 17 => 21
  | 18 => 22
  | 19 => 23
  | 20 => 24
  | 21 => 25
  | 22 => 26
  | 23 => 27
  | 24 => 28
  | 25 => 29
  | 26 => 30
  | 27 => 31
  | 28 => 32
  | 29 => 33
  | 30 => 34
  | 31 => 35
  | 32 => 36
  | 33 => 37
  | 34 => 38
  | 35 => 39
  | 36 => 40
  | 37 => 41
  | 38 => 42
  | 39 => 43
  | _ => 44
def sample : Fin 41 → Nat
  | 0 => 541200
  | 1 => 540930
  | 2 => 540690
  | 3 => 525330
  | 4 => 33810
  | 5 => 540946
  | 6 => 529426
  | 7 => 99346
  | 8 => 528706
  | 9 => 98626
  | 10 => 71746
  | 11 => 540962
  | 12 => 541202
  | 13 => 533522
  | 14 => 164882
  | 15 => 528932
  | 16 => 532772
  | 17 => 164132
  | 18 => 533012
  | 19 => 164372
  | 20 => 141332
  | 21 => 532804
  | 22 => 533524
  | 23 => 541204
  | 24 => 295444
  | 25 => 529474
  | 26 => 540994
  | 27 => 295234
  | 28 => 541714
  | 29 => 295954
  | 30 => 280594
  | 31 => 270728
  | 32 => 272408
  | 33 => 295448
  | 34 => 541208
  | 35 => 268418
  | 36 => 295298
  | 37 => 541058
  | 38 => 296978
  | 39 => 542738
  | _ => 558098
def sel : Fin 7 → Big
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 0)
  | 4 => (2, 0)
  | 5 => (3, 0)
  | _ => (4, 0)
def before : Fin 7 → Nat
  | 0 => 541200
  | 1 => 541200
  | 2 => 541200
  | 3 => 540930
  | 4 => 540690
  | 5 => 525330
  | _ => 33810
def after : Fin 7 → Nat
  | 0 => 541202
  | 1 => 541204
  | 2 => 541208
  | 3 => 540946
  | 4 => 540946
  | 5 => 529426
  | _ => 99346
open PEqualNP.Outside.L_pcx_166.UnitRaws (bits ax misses)
def hits (a : Nat) (i : Fin 45) := misses a (ax i)
set_option maxRecDepth 8192
theorem pref (i : Fin 41) : bits (sample i) (0,0)=false := by fin_cases i <;> decide +kernel
theorem uni (i : Fin 41) : ∀ j : Fin 45, hits (sample i) j = true → j=key i := by
  fin_cases i <;> decide +kernel
theorem apart : Function.Injective (fun i : Fin 41 => ax (key i)) := by
  have z : ∀ i j : Fin 41, ax (key i)=ax (key j) → i=j := by decide +kernel
  exact fun _ _ h=>z _ _ h
theorem twins : ∀ (i : Fin 7) (z : Big), z≠sel i → bits (before i) z=bits (after i) z := by decide +kernel
theorem zeroBits : ∀ i : Fin 7, bits (before i) (0,0)=false ∧ bits (after i) (0,0)=false := by decide +kernel
theorem opposite (i : Fin 7) : ∀ j : Fin 45, hits (before i) j=true → hits (after i) j=false := by
  fin_cases i <;> decide +kernel
theorem tokenFail (w : Nat) (b : bits w (0,0)=false) : UnitRaws.fails (bits w) token := by
  intro z hz
  obtain rfl := Finset.mem_singleton.mp hz
  simpa using b
theorem sites {π ms} (H : History (PHP 5 4) π ms) (mem : token∈π) :
    41+ms.length ≤ π.length ∧ ∀ i : Fin 7, ∃ m∈ms, m.1=sel i := by
  obtain ⟨roots,len,raw,rep⟩ := UnitLedger.rawSites H
  have used (i : Fin 41) : ax (key i)∈roots := by
    obtain ⟨A,ma,wrong⟩ := rep _ mem _ (tokenFail _ (pref i))
    obtain ⟨j,rfl⟩ := UnitRaws.listed (raw _ ma)
    rw [← uni i j (UnitRaws.misses_iff.mpr wrong)]
    exact ma
  let f (i : Fin 41) : ↥roots.toFinset := ⟨_,List.mem_toFinset.mpr (used i)⟩
  have inj : Function.Injective f := fun _ _ e=>apart (congrArg Subtype.val e)
  have bound := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin,Fintype.card_coe] at bound
  have cap := List.toFinset_card_le (l:=roots)
  refine ⟨by omega,?_⟩
  intro i
  apply UnitLedger.pivotSite H (twins i) _ _ mem (tokenFail _ (zeroBits i).1) (tokenFail _ (zeroBits i).2)
  intro D hd h1 h2
  obtain ⟨j,rfl⟩ := UnitRaws.listed hd
  have no := opposite i j (UnitRaws.misses_iff.mpr h1)
  have yes : hits (after i) j=true := UnitRaws.misses_iff.mpr h2
  rw [no] at yes
  exact Bool.noConfusion yes
end PositiveCosts166
namespace PositiveCosts166
open PEqualNP.ProofComplexity Finset
open PEqualNP.Outside.L_pcx_166
open PEqualNP.Outside.L_pcx_166.UnitMinor
structure Entry where
  pivot : Big
  result : Clause Big
  neg : Clause Big
  deriving DecidableEq
def forget (e : Entry) : Mark Big := (e.pivot,e.result)
inductive Trace : List (Clause Big) → List Entry → Prop
  | nil : Trace [] []
  | ax {t tags c} : Trace t tags → c∈PHP 5 4 → Trace (c::t) tags
  | res {t tags p n w} : Trace t tags → p∈t → n∈t → (w,true)∈p → (w,false)∈n →
    Trace (Join p n w::t) (⟨w,Join p n w,n⟩::tags)
theorem trace {π : List (Clause Big)} (d : IsDerivation (PHP 5 4) π) : ∃es, Trace π es := by
  induction d with
  | nil => exact ⟨_,.nil⟩
  | ax prev ax ih => obtain ⟨es,H⟩ := ih; exact ⟨_,.ax H ax⟩
  | res prev mp mn rule ih =>
    obtain ⟨es,H⟩ := ih
    obtain ⟨w,pp,nn,rfl⟩ := rule
    exact ⟨_,.res H mp mn pp nn⟩
theorem history {π es} (T : Trace π es) : History (PHP 5 4) π (es.map forget) := by
  induction T with
  | nil => exact .nil
  | ax h raw ih => exact .ax ih raw
  | res h hp hn pp nn ih => exact .res ih hp hn pp nn
theorem taggedRead {π es} (T : Trace π es) {u : Big → Bool} {D : Clause Big}
    (only : ∀ A∈PHP 5 4, UnitRaws.fails u A → A=D)
    (negative : ∀ w : Big, (w,true)∉D) :
    ∀ C∈π, UnitRaws.fails u C → C=D ∨ ∃e∈es,e.neg=D := by
  induction T with
  | nil => simp
  | @ax t tags a prev raw ih =>
    intro C m bad
    rcases List.mem_cons.mp m with eq|old
    · exact Or.inl (only _ (eq ▸ raw) bad)
    · exact ih _ old bad
  | @res t tags p n w prev mp mn pp nn ih =>
    intro C mem bad
    have up {A : Clause Big} (v : A=D ∨ ∃ e∈tags,e.neg=D) :
        A=D ∨ ∃e∈(⟨w,Join p n w,n⟩ : Entry)::tags,e.neg=D := by
      rcases v with eq|⟨e,me,eq⟩
      · exact Or.inl eq
      · exact Or.inr ⟨e,List.mem_cons_of_mem _ me,eq⟩
    rcases List.mem_cons.mp mem with rfl|old
    · cases val : u w with
      | false =>
        rcases ih p mp ((UnitLedger.parentFails bad).1 val) with eq|⟨e,me,eq⟩
        · exact False.elim (negative w (eq ▸ pp))
        · exact Or.inr ⟨e,List.mem_cons_of_mem _ me,eq⟩
      | true =>
        rcases ih n mn ((UnitLedger.parentFails bad).2 val) with eq|⟨e,me,eq⟩
        · exact Or.inr ⟨_,List.mem_cons_self,eq⟩
        · exact Or.inr ⟨e,List.mem_cons_of_mem _ me,eq⟩
    · exact up (ih _ old bad)
theorem survives {π es} (T : Trace π es) : ∀e∈es, (e.pivot,false)∈e.neg ∧
    e.neg.erase (e.pivot,false) ⊆ e.result := by
  induction T with
  | nil => simp
  | ax h raw ih => exact ih
  | @res t tags p n w prev mp mn pp nn ih =>
    intro e mem
    rcases List.mem_cons.mp mem with rfl|old
    · exact ⟨nn,fun _ hx=>Finset.mem_union_right _ hx⟩
    · exact ih _ old
end PositiveCosts166
namespace PositiveCosts166
open PEqualNP.ProofComplexity Finset
open PEqualNP.Outside.L_pcx_166.UnitMinor
set_option maxRecDepth 8000
def actual (i : Fin 7) := ((raw 5 4).filter (fun c=>paid (fixed i) (substMap i) c)).image (body (substMap i))
theorem tables (i : Fin 7) : actual i=raw 4 3 := by
  fin_cases i <;> decide +kernel
theorem demand {π ms} (H : History (PHP 5 4) π ms) (mem : token∈π)
    (smallLB : ∀s, IsRefutation (PHP 4 3) s → 52≤s.length) (i : Fin 7) :
    30≤(ms.map (fee (fixed i) (substMap i))).sum := by
  classical
  let seed := (raw 4 3).toList
  have seeds : IsDerivation (PHP 4 3) seed := listRaw _ _ (fun c m=>raw_spec.mp (Finset.mem_toList.mp m))
  have axs : ∀c∈PHP 5 4, Covers (fixed i) (substMap i) seed c := by
    intro c hc gc
    have im : body (substMap i) c ∈ actual i := mem_image.mpr
      ⟨c,mem_filter.mpr ⟨raw_spec.mpr hc,goodPaid gc⟩,rfl⟩
    rw [tables] at im
    exact ⟨_,Finset.mem_toList.mpr im,fun _ m=>m⟩
  obtain ⟨s,hs,size,_,rep⟩ := compiler (fixed i) (substMap i) seed seeds axs H
  obtain ⟨d,md,inc⟩ := rep _ mem (intact i)
  rw [projected] at inc
  have empty : d=∅ := Finset.subset_empty.mp inc
  have lb := smallLB s ⟨hs,empty ▸ md⟩
  have len : seed.length=22 := by simp [seed,littleSize]
  omega
end PositiveCosts166
namespace PositiveCosts166
open PEqualNP.ProofComplexity Finset
open PEqualNP.Outside.L_pcx_166
open PEqualNP.Outside.L_pcx_166.UnitMinor
def fee7 (f : Fin 7 → Nat) : Nat :=
  3*(f 0 + f 1 + f 2) + f 3 + f 4 + f 5 + f 6
theorem feeMono {f g : Fin 7→Nat} (le : ∀i,f i≤g i) : fee7 f≤fee7 g := by
  have h0:=le 0; have h1:=le 1; have h2:=le 2; have h3:=le 3
  have h4:=le 4; have h5:=le 5; have h6:=le 6
  unfold fee7
  omega
def livePrice (e : Entry) (i : Fin 7) := active i e.pivot
def liveRead (i : Fin 7) (x y : Big) : Nat :=
  if (substMap i x).isSome ∧ ((substMap i y).isSome ∨ y=anchor i) then 1 else 0
noncomputable def charged (e : Entry) (i : Fin 7) := fee (fixed i) (substMap i) (forget e)
theorem basic (e : Entry) (i : Fin 7) : charged e i ≤ livePrice e i := by
  classical
  unfold charged fee livePrice active forget
  split
  · rename_i h
    simp [h.1]
  · omega
theorem witnessPrice (e : Entry) (y : Big) (kept : (y,false)∈e.result) (i : Fin 7) :
    charged e i ≤ liveRead i e.pivot y := by
  classical
  unfold charged fee forget
  split
  · rename_i h
    have side : (substMap i y).isSome=true ∨ y=anchor i := by
      cases eq : substMap i y with
      | some v => exact Or.inl rfl
      | none =>
        have hv := h.2.1 (y,false) kept eq
        by_cases same : y=anchor i
        · exact Or.inr same
        · simp [fixed,same] at hv
    simp [liveRead,h.1,side]
  · omega
def tokenWeight (i : Fin 30) : Nat := if i.val<12 then 6 else 1
def leftEnd : Fin 30 → Big
  | 0 => (0, 1)
  | 1 => (0, 1)
  | 2 => (0, 1)
  | 3 => (0, 1)
  | 4 => (0, 2)
  | 5 => (0, 2)
  | 6 => (0, 2)
  | 7 => (0, 2)
  | 8 => (0, 3)
  | 9 => (0, 3)
  | 10 => (0, 3)
  | 11 => (0, 3)
  | 12 => (1, 1)
  | 13 => (1, 1)
  | 14 => (1, 1)
  | 15 => (2, 1)
  | 16 => (2, 1)
  | 17 => (3, 1)
  | 18 => (1, 2)
  | 19 => (1, 2)
  | 20 => (1, 2)
  | 21 => (2, 2)
  | 22 => (2, 2)
  | 23 => (3, 2)
  | 24 => (1, 3)
  | 25 => (1, 3)
  | 26 => (1, 3)
  | 27 => (2, 3)
  | 28 => (2, 3)
  | _ => (3, 3)
def rightEnd : Fin 30 → Big
  | 0 => (1, 1)
  | 1 => (2, 1)
  | 2 => (3, 1)
  | 3 => (4, 1)
  | 4 => (1, 2)
  | 5 => (2, 2)
  | 6 => (3, 2)
  | 7 => (4, 2)
  | 8 => (1, 3)
  | 9 => (2, 3)
  | 10 => (3, 3)
  | 11 => (4, 3)
  | 12 => (2, 1)
  | 13 => (3, 1)
  | 14 => (4, 1)
  | 15 => (3, 1)
  | 16 => (4, 1)
  | 17 => (4, 1)
  | 18 => (2, 2)
  | 19 => (3, 2)
  | 20 => (4, 2)
  | 21 => (3, 2)
  | 22 => (4, 2)
  | 23 => (4, 2)
  | 24 => (2, 3)
  | 25 => (3, 3)
  | 26 => (4, 3)
  | 27 => (3, 3)
  | 28 => (4, 3)
  | _ => (4, 3)
def wIndex : Fin 30 → Fin 41
  | 0 => 11
  | 1 => 12
  | 2 => 13
  | 3 => 14
  | 4 => 21
  | 5 => 22
  | 6 => 23
  | 7 => 24
  | 8 => 31
  | 9 => 32
  | 10 => 33
  | 11 => 34
  | 12 => 15
  | 13 => 16
  | 14 => 17
  | 15 => 18
  | 16 => 19
  | 17 => 20
  | 18 => 25
  | 19 => 26
  | 20 => 27
  | 21 => 28
  | 22 => 29
  | 23 => 30
  | 24 => 35
  | 25 => 36
  | 26 => 37
  | 27 => 38
  | 28 => 39
  | _ => 40

def supplier (i : Fin 30) : Clause Big := { (leftEnd i,false),(rightEnd i,false) }
theorem attributes : (∀ i, leftEnd i ≠ rightEnd i) ∧
    (∀ i j, supplier i=supplier j → i=j) ∧
    (∀ i, UnitRaws.ax (key (wIndex i))=supplier i) ∧ (∀ i, token≠supplier i) := by decide +kernel
theorem caps : (∀ x : Big, fee7 (fun k=>active k x)≤9) ∧
    (∀ i, fee7 (fun k=>liveRead k (leftEnd i) (rightEnd i))+tokenWeight i≤9) ∧
    (∀ i, fee7 (fun k=>liveRead k (rightEnd i) (leftEnd i))+tokenWeight i≤9) := by
  decide +kernel
theorem allUsed {π es} (H : Trace π es) (mem : token∈π) (i : Fin 30) :
    ∃e∈es,e.neg=supplier i := by
  let j := wIndex i
  have sep (A : Clause Big) (h : A∈PHP 5 4) (wrong : UnitRaws.fails (UnitRaws.bits (sample j)) A) : A=supplier i := by
    obtain ⟨l,rfl⟩ := UnitRaws.listed h
    have eq := uni j l (UnitRaws.misses_iff.mpr wrong)
    exact (congrArg UnitRaws.ax eq).trans (attributes.2.2.1 i)
  have neg : ∀w : Big, (w,true)∉supplier i := by
    intro w
    simp [supplier]
  exact (taggedRead H sep neg _ mem (tokenFail _ (pref j))).resolve_left (attributes.2.2.2 i)
def tax (e : Entry) : Nat := ∑ i : Fin 30, if e.neg=supplier i then tokenWeight i else 0
theorem payment {π es} (H : Trace π es) {e : Entry} (mem : e∈es) : fee7 (charged e) + tax e ≤ 9 := by
  classical
  by_cases found : ∃i,e.neg=supplier i
  · obtain ⟨i,he⟩:=found
    have pay : tax e=tokenWeight i := by
      unfold tax
      rw [Finset.sum_eq_single i]
      · simp [he]
      · intro j _ ne
        have no : e.neg≠supplier j := fun eq=>ne (attributes.2.1 _ _ (eq.symm.trans he))
        simp [no]
      · simp
    rw [pay]
    have safe:=survives H _ mem
    rw [he] at safe
    have ends : e.pivot=leftEnd i ∨ e.pivot=rightEnd i := by
      simpa [supplier] using safe.1
    rcases ends with hx|hx
    · have keep : (rightEnd i,false)∈e.result := by
        apply safe.2
        apply mem_erase.mpr
        refine ⟨?_,by simp [supplier]⟩
        intro bad
        exact attributes.1 i (((congrArg Prod.fst bad).trans hx).symm)
      have cost:=feeMono (witnessPrice e _ keep)
      rw [hx] at cost
      exact (Nat.add_le_add_right cost _).trans (caps.2.1 i)
    · have keep : (leftEnd i,false)∈e.result := by
        apply safe.2
        apply mem_erase.mpr
        refine ⟨?_,by simp [supplier]⟩
        intro bad
        exact attributes.1 i ((congrArg Prod.fst bad).trans hx)
      have cost:=feeMono (witnessPrice e _ keep)
      rw [hx] at cost
      exact (Nat.add_le_add_right cost _).trans (caps.2.2 i)
  · have zero : tax e=0 := by
      unfold tax
      apply Finset.sum_eq_zero
      intro i _
      have no : e.neg≠supplier i := fun he=>found ⟨_,he⟩
      simp [no]
    rw [zero,Nat.add_zero]
    exact (feeMono (basic e)).trans (caps.1 _)
theorem totalTax (es : List Entry) :
    (es.map tax).sum = ∑ i : Fin 30, (es.map (fun e=>if e.neg=supplier i then tokenWeight i else 0)).sum := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [Finset.sum_add_distrib,←ih]
    rfl
theorem seen (es : List Entry) (i : Fin 30) (ok : ∃ e∈es,e.neg=supplier i) :
    tokenWeight i ≤ (es.map (fun e=>if e.neg=supplier i then tokenWeight i else 0)).sum := by
  induction es with
  | nil => simp at ok
  | cons a xs ih =>
    obtain ⟨e,mem,eq⟩:=ok
    rcases List.mem_cons.mp mem with rfl|old
    · simp [eq]
    · have h:=ih ⟨_,old,eq⟩
      simp only [List.map_cons,List.sum_cons]
      omega
theorem bill (es : List Entry) (bound : ∀e∈es,fee7 (charged e) + tax e≤9) :
    fee7 (fun i=>((es.map forget).map (fee (fixed i) (substMap i))).sum) + (es.map tax).sum ≤ 9*es.length := by
  induction es with
  | nil => simp [fee7]
  | cons a xs ih =>
    have key:=bound a List.mem_cons_self
    have rest:=ih (fun e m=>bound _ (List.mem_cons_of_mem _ m))
    simp only [fee7,charged] at key rest ⊢
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega
theorem ninetyFive {π : List (Clause Big)} (d : IsDerivation (PHP 5 4) π) (mem : token∈π)
    (smallLB : ∀s, IsRefutation (PHP 4 3) s → 52≤s.length) : 95≤π.length := by
  obtain ⟨es,t⟩:=trace d
  have s:=(sites (history t) mem).1
  have seven:=demand (history t) mem smallLB
  have bundle := feeMono (f:=fun _=>30) seven
  have sum90 : (∑i : Fin 30,tokenWeight i)=90 := by decide +kernel
  have coupons : 90≤(es.map tax).sum := by
    rw [totalTax,←sum90]
    exact Finset.sum_le_sum (fun i _=>seen es i (allUsed t mem i))
  have tab:=bill es (fun _ m=>payment t m)
  change 390≤_ at bundle
  rw [List.length_map] at s
  omega
end PositiveCosts166
