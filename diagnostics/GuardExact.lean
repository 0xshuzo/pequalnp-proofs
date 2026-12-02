import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_169.UnitMinor
open PEqualNP.ProofComplexity Finset
abbrev Big := Fin 5 × Fin 4
abbrev Small := Fin 3 × Fin 2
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

end PEqualNP.Outside.L_pcx_169.UnitMinor
namespace PEqualNP.Outside.L_pcx_169.UnitMinor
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
end PEqualNP.Outside.L_pcx_169.UnitMinor
namespace PEqualNP.Outside.L_pcx_169.UnitMinor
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
end PEqualNP.Outside.L_pcx_169.UnitMinor
namespace PEqualNP.Outside.L_pcx_169.UnitMinor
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
theorem littleSize : (raw 3 2).card=9 := by decide +kernel

def pin (z : Big) : Bool := decide (z≠((0,0) : Big) ∧ z≠((1,1) : Big))
def small (z : Big) : Option (Small×Bool) :=
  if z.1.val < 2 ∨ z.2.val < 2 then none else
    some ((⟨(z.1.val-2)%3,Nat.mod_lt _ (by decide)⟩,⟨(z.2.val-2)%2,Nat.mod_lt _ (by decide)⟩),true)
def unit : Clause Big := {(((0,0) : Big),false),(((1,1) : Big),false)}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
theorem mapped : ((raw 5 4).filter (fun c=>paid pin small c)).image (body small)=raw 3 2 := by decide +kernel
theorem unitFree : Good pin small unit := by
  exact (by decide +kernel : paid pin small unit = true) |> fun h => by
    simpa [paid,Good,flip] using h
theorem unitBody : body small unit=∅ := by decide +kernel

theorem unitPrefix {π : List (Clause Big)} (hp : IsDerivation (PHP 5 4) π) (hu : unit∈π) :
    ∃ marks, History (PHP 5 4) π marks ∧ ∃ ρ : List (Clause Small),
      IsRefutation (PHP 3 2) ρ ∧ ρ.length≤9+(marks.map (fee pin small)).sum := by
  classical
  obtain ⟨ms,hist⟩ := mark hp
  let seed := (raw 3 2).toList
  have seeds : IsDerivation (PHP 3 2) seed := listRaw _ _ (fun c m=>raw_spec.mp (Finset.mem_toList.mp m))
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
end PEqualNP.Outside.L_pcx_169.UnitMinor

namespace PEqualNP.Outside.L_pcx_169.UnitRaws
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
def key : Fin 15 → Fin 45
  | 0 => 2
  | 1 => 6
  | 2 => 19
  | 3 => 3
  | 4 => 7
  | 5 => 20
  | 6 => 44
  | 7 => 4
  | 8 => 8
  | 9 => 21
  | 10 => 32
  | 11 => 33
  | 12 => 34
  | 13 => 42
  | _ => 43
def word : Fin 15 → Nat
  | 0 => 540705
  | 1 => 540961
  | 2 => 541217
  | 3 => 525345
  | 4 => 529441
  | 5 => 533537
  | 6 => 558113
  | 7 => 33825
  | 8 => 99361
  | 9 => 164897
  | 10 => 541729
  | 11 => 295969
  | 12 => 280609
  | 13 => 296993
  | _ => 542753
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

theorem one (i : Fin 15) : bits (word i) (0,0)=true ∧ bits (word i) (1,1)=true := by fin_cases i <;> decide +kernel
theorem unique (i : Fin 15) (j : Fin 45) (h : misses (word i) (ax j)=true) : j=key i := by
  have checked : ∀ (k : Fin 15), (List.finRange 45).all
      (fun j => !(misses (word k) (ax j)) || j==key k)=true := by
    intro k; fin_cases k <;> decide +kernel
  have q := (List.all_eq_true.mp (checked i)) j (by simp)
  simpa [h] using q
theorem labels : Function.Injective (fun i : Fin 15 => ax (key i)) := by
  intro a b
  have checked : ∀ i : Fin 15, (List.finRange 15).all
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

end PEqualNP.Outside.L_pcx_169.UnitRaws
namespace PEqualNP.Outside.L_pcx_169.UnitLedger
open PEqualNP.ProofComplexity Finset
open PEqualNP.Outside.L_pcx_169.UnitMinor
open PEqualNP.Outside.L_pcx_169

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

def top : Fin 6 → Fin 15
  | 0 => 0
  | 1 => 0
  | 2 => 3
  | 3 => 3
  | 4 => 7
  | _ => 7
def bottom : Fin 6 → Fin 15
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 5
  | 4 => 8
  | _ => 9
def cell : Fin 6 → Big
  | 0 => (2,0)
  | 1 => (2,1)
  | 2 => (3,0)
  | 3 => (3,1)
  | 4 => (4,0)
  | _ => (4,1)
theorem cellInj : Function.Injective cell := by decide +kernel
theorem cellCol (i : Fin 6) : (cell i).2.val<2 := by fin_cases i <;> decide
theorem twinDiff : ∀ (i : Fin 6) (z : Big), z≠cell i →
    UnitRaws.bits (UnitRaws.word (top i)) z = UnitRaws.bits (UnitRaws.word (bottom i)) z := by decide +kernel
theorem keysApart : ∀ i : Fin 6,UnitRaws.key (top i)≠UnitRaws.key (bottom i) := by decide +kernel

theorem failWord (i : Fin 15) : UnitRaws.fails (UnitRaws.bits (UnitRaws.word i)) unit := by
  intro t mem
  rcases Finset.mem_insert.mp mem with rfl|last
  · simpa using (UnitRaws.one i).1
  · obtain rfl := Finset.mem_singleton.mp last
    simpa using (UnitRaws.one i).2
theorem chargeColumn (ms : List (Mark Big)) :
    (ms.map (fee pin small)).sum + (ms.filter (fun m=>decide (m.1.2.val<2))).length ≤ ms.length := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    by_cases z : m.1.2.val<2
    · have free : fee pin small m=0 := by simp [fee,small,z]
      simp only [List.map_cons,List.sum_cons,free,Nat.zero_add,List.filter_cons,List.length_cons]
      simp [z] at ih ⊢ <;> omega
    · have click : fee pin small m ≤ 1 := by unfold fee; split <;> omega
      simp only [List.map_cons,List.sum_cons,List.filter_cons,List.length_cons]
      simp [z] at ih ⊢ <;> omega

theorem unitCost {k : Nat} {π : List (Clause Big)} (d : IsDerivation (PHP 5 4) π) (mem : unit∈π)
    (smallFloor : ∀ ρ : List (Clause Small), IsRefutation (PHP 3 2) ρ → k≤ρ.length) :
    k+12≤π.length := by
  classical
  obtain ⟨ms,H,ρ,refute,size⟩ := unitPrefix d mem
  obtain ⟨roots,length,raw,sound⟩ := rawSites H
  have uses (i : Fin 15) : UnitRaws.ax (UnitRaws.key i)∈roots := by
    obtain ⟨A,al,fail⟩ := sound _ mem _ (failWord i)
    obtain ⟨j,rfl⟩ := UnitRaws.listed (raw _ al)
    rw [←UnitRaws.unique i j (UnitRaws.misses_iff.mpr fail)]
    exact al
  let f (i : Fin 15) : ↥roots.toFinset := ⟨_,List.mem_toFinset.mpr (uses i)⟩
  have fi : Function.Injective f := fun _ _ e=>UnitRaws.labels (congrArg Subtype.val e)
  have card := Fintype.card_le_of_injective f fi
  have rawCount : 15 ≤ roots.length := by
    have h : 15≤roots.toFinset.card := by
      calc
        15 = Fintype.card (Fin 15) := (Fintype.card_fin _).symm
        _ ≤ Fintype.card ↥roots.toFinset := card
        _ = _ := Fintype.card_coe roots.toFinset
    exact le_trans h (List.toFinset_card_le (l:=roots))
  let zero := ms.filter (fun m=>decide (m.1.2.val<2))
  have all4 (i : Fin 6) : ∃ m∈zero,m.1=cell i := by
    have separate (D : Clause Big) (r : D∈PHP 5 4)
        (a : UnitRaws.fails (UnitRaws.bits (UnitRaws.word (top i))) D)
        (b : UnitRaws.fails (UnitRaws.bits (UnitRaws.word (bottom i))) D) : False := by
      obtain ⟨j,rfl⟩ := UnitRaws.listed r
      exact keysApart i ((UnitRaws.unique _ _ (UnitRaws.misses_iff.mpr a)).symm.trans (UnitRaws.unique _ _ (UnitRaws.misses_iff.mpr b)))
    obtain ⟨m,hm,eq⟩ := pivotSite H (twinDiff i) separate _ mem (failWord _) (failWord _)
    exact ⟨m,List.mem_filter.mpr ⟨hm,by simpa [eq] using cellCol i⟩,eq⟩
  choose v hv he using all4
  let pick (i : Fin 6) : ↥zero.toFinset := ⟨_,List.mem_toFinset.mpr (hv i)⟩
  have inj : Function.Injective pick := by
    intro i j eq
    have e : v i=v j := congrArg Subtype.val eq
    have same : cell i=cell j := (he i).symm.trans ((congrArg Prod.fst e).trans (he j))
    exact cellInj same
  have four : 6 ≤ zero.length := by
    have c := Fintype.card_le_of_injective pick inj
    have b : 6 ≤ zero.toFinset.card := by
      calc
        6 = Fintype.card (Fin 6) := (Fintype.card_fin _).symm
        _ ≤ Fintype.card ↥zero.toFinset := c
        _ = _ := Fintype.card_coe zero.toFinset
    exact le_trans b (List.toFinset_card_le (l:=zero))
  have budget := chargeColumn ms
  change 6 ≤ (ms.filter (fun m=>decide (m.1.2.val<2))).length at four
  have paid : (ms.map (fee pin small)).sum + 6 ≤ ms.length := (Nat.add_le_add_left four _).trans budget
  have h := smallFloor ρ refute
  omega
end PEqualNP.Outside.L_pcx_169.UnitLedger
namespace PEqualNP.Outside.L_pcx_169.SmallFloor

open PEqualNP.ProofComplexity
theorem snd_res {V : Type} [DecidableEq V] {C D R : LinClause V} (h : IsLinResolvent C D R) (a : V → Bool) (hR : ¬ LinClauseSat a R) :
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

section gen
variable {V : Type} [DecidableEq V] {ι : Type} [DecidableEq ι] (F : Set (LinClause V)) (Pt : ι → (V → Bool) → Prop)
  (H : ∀ R ∈ F, ∃ k0 : ι, ∀ k, k ≠ k0 → ∀ a, Pt k a → LinClauseSat a R)

def Hit (K : Finset ι) (N : Finset (LinClause V)) : Prop := ∀ k ∈ K, ∃ a, Pt k a ∧ ∃ R ∈ N, ¬ LinClauseSat a R

theorem hit_step {K : Finset ι} {N Q : Finset (LinClause V)} {R : LinClause V} (h : Hit Pt K N)
    (hq : ∀ a, ¬ LinClauseSat a R → ∃ D ∈ Q, ¬ LinClauseSat a D) : Hit Pt K (N.erase R ∪ Q) := by
  intro k hk
  obtain ⟨a, ha, M, hM, hs⟩ := h k hk
  by_cases e : M = R
  · subst e
    obtain ⟨D, hD, hd⟩ := hq a hs
    exact ⟨a, ha, D, Finset.mem_union_right _ hD, hd⟩
  · exact ⟨a, ha, M, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨e, hM⟩), hs⟩

theorem hit_ax {K : Finset ι} {N : Finset (LinClause V)} {R : LinClause V} (h : Hit Pt K N) (k0 : ι)
    (hk0 : ∀ k, k ≠ k0 → ∀ a, Pt k a → LinClauseSat a R) : Hit Pt (K.erase k0) (N.erase R) := by
  intro k hk
  obtain ⟨hne, hk⟩ := Finset.mem_erase.1 hk
  obtain ⟨a, ha, M, hM, hs⟩ := h k hk
  refine ⟨a, ha, M, Finset.mem_erase.2 ⟨?_, hM⟩, hs⟩
  rintro rfl
  exact hs (hk0 k hne a ha)

theorem card_step (N Q : Finset (LinClause V)) (R : LinClause V) (hR : R ∈ N) : (N.erase R ∪ Q).card + 1 ≤ N.card + Q.card := by
  have h1 := Finset.card_union_le (N.erase R) Q
  have h2 := Finset.card_erase_of_mem hR
  have h3 := Finset.card_pos.2 ⟨R, hR⟩
  omega

theorem tl {N : Finset (LinClause V)} {R : LinClause V} {π : List (LinClause V)} (h : ∀ M ∈ N, M ∈ R :: π) : ∀ M ∈ N.erase R, M ∈ π := by
  intro M hM
  obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hM
  rcases List.mem_cons.1 (h M h2) with e | e
  · exact absurd e h1
  · exact e

theorem tln {N : Finset (LinClause V)} {R : LinClause V} {π : List (LinClause V)} (h : ∀ M ∈ N, M ∈ R :: π) (hR : R ∉ N) : ∀ M ∈ N, M ∈ π := by
  intro M hM
  rcases List.mem_cons.1 (h M hM) with e | e
  · subst e; exact absurd hM hR
  · exact e

include H in
theorem plain {π : List (LinClause V)} (hπ : IsLinDerivation F π) : ∀ (N : Finset (LinClause V)) (K : Finset ι),
    (∀ M ∈ N, M ∈ π) → Hit Pt K N → 2 * K.card ≤ π.length + N.card := by
  induction hπ with
  | nil =>
    intro N K hN hK
    have : K = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro k hk
      obtain ⟨_, _, M, hM, _⟩ := hK k hk
      have := hN M hM
      simp at this
    simp [this]
  | @ax π C hπ hC ih =>
    intro N K hN hK
    by_cases hR : C ∈ N
    · obtain ⟨k0, hk0⟩ := H C hC
      have := ih (N.erase C) (K.erase k0) (tl hN) (hit_ax Pt hK k0 hk0)
      have h2 := Finset.card_erase_of_mem hR
      have h3 := Finset.card_pos.2 ⟨C, hR⟩
      have h4 := Finset.pred_card_le_card_erase (s := K) (a := k0)
      rw [List.length_cons]
      omega
    · have := ih N K (tln hN hR) hK
      rw [List.length_cons]; omega
  | @res π C D R hπ hC hD hr ih =>
    intro N K hN hK
    by_cases hR : R ∈ N
    · have hh := hit_step Pt (Q := {C, D}) hK (R := R) (fun a ha => by
        rcases snd_res hr a ha with h | h
        · exact ⟨C, by simp, h⟩
        · exact ⟨D, by simp, h⟩)
      have := ih _ K (fun M hM => by
        rcases Finset.mem_union.1 hM with h | h
        · exact tl hN M h
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl <;> assumption) hh
      have h2 := card_step N {C, D} R hR
      have h3 : ({C, D} : Finset (LinClause V)).card ≤ 2 := Finset.card_le_two
      rw [List.length_cons]; omega
    · have := ih N K (tln hN hR) hK
      rw [List.length_cons]; omega
  | @weak π C D hπ hC hw ih =>
    intro N K hN hK
    by_cases hR : D ∈ N
    · have hh := hit_step Pt (Q := {C}) hK (R := D) (fun a ha => ⟨C, by simp, fun h => ha (hw a h)⟩)
      have := ih _ K (fun M hM => by
        rcases Finset.mem_union.1 hM with h | h
        · exact tl hN M h
        · simp only [Finset.mem_singleton] at h
          subst h; exact hC) hh
      have h2 := card_step N {C} D hR
      rw [Finset.card_singleton] at h2
      rw [List.length_cons]; omega
    · have := ih N K (tln hN hR) hK
      rw [List.length_cons]; omega

include H in
theorem marked (hF : ∀ R ∈ F, ∀ q ∈ R, q.1.card = 1) {π : List (LinClause V)} (hπ : IsLinDerivation F π) : ∀ (N : Finset (LinClause V)) (K : Finset ι),
    (∀ M ∈ N, M ∈ π) → Hit Pt K N → (∃ M ∈ N, ∃ q ∈ M, q.1.card ≠ 1) → 2 * K.card + 1 ≤ π.length + N.card := by
  induction hπ with
  | nil =>
    rintro N K hN _ ⟨M, hM, _⟩
    have := hN M hM
    simp at this
  | @ax π C hπ hC ih =>
    rintro N K hN hK ⟨M, hM, q, hq, hc⟩
    by_cases hR : C ∈ N
    · obtain ⟨k0, hk0⟩ := H C hC
      have hne : M ≠ C := by rintro rfl; exact hc (hF _ hC q hq)
      have := ih (N.erase C) (K.erase k0) (tl hN) (hit_ax Pt hK k0 hk0) ⟨M, Finset.mem_erase.2 ⟨hne, hM⟩, q, hq, hc⟩
      have h2 := Finset.card_erase_of_mem hR
      have h3 := Finset.card_pos.2 ⟨C, hR⟩
      have h4 := Finset.pred_card_le_card_erase (s := K) (a := k0)
      rw [List.length_cons]
      omega
    · have := ih N K (tln hN hR) hK ⟨M, hM, q, hq, hc⟩
      rw [List.length_cons]; omega
  | @res π C D R hπ hC hD hr ih =>
    rintro N K hN hK ⟨M, hM, q, hq, hc⟩
    by_cases hR : R ∈ N
    · have hh := hit_step Pt (Q := {C, D}) hK (R := R) (fun a ha => by
        rcases snd_res hr a ha with h | h
        · exact ⟨C, by simp, h⟩
        · exact ⟨D, by simp, h⟩)
      have hm : ∃ M ∈ N.erase R ∪ {C, D}, ∃ q ∈ M, q.1.card ≠ 1 := by
        by_cases e : M = R
        · subst e
          obtain ⟨f, _, _, rfl⟩ := hr
          rcases Finset.mem_union.1 hq with h | h
          · exact ⟨C, by simp, q, Finset.mem_of_mem_erase h, hc⟩
          · exact ⟨D, by simp, q, Finset.mem_of_mem_erase h, hc⟩
        · exact ⟨M, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨e, hM⟩), q, hq, hc⟩
      have := ih _ K (fun M hM => by
        rcases Finset.mem_union.1 hM with h | h
        · exact tl hN M h
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl <;> assumption) hh hm
      have h2 := card_step N {C, D} R hR
      have h3 : ({C, D} : Finset (LinClause V)).card ≤ 2 := Finset.card_le_two
      rw [List.length_cons]; omega
    · have := ih N K (tln hN hR) hK ⟨M, hM, q, hq, hc⟩
      rw [List.length_cons]; omega
  | @weak π C D hπ hC hw ih =>
    rintro N K hN hK ⟨M, hM, q, hq, hc⟩
    by_cases hR : D ∈ N
    · have hh := hit_step Pt (Q := {C}) hK (R := D) (fun a ha => ⟨C, by simp, fun h => ha (hw a h)⟩)
      have := plain F Pt H hπ _ K (fun M hM => by
        rcases Finset.mem_union.1 hM with h | h
        · exact tl hN M h
        · simp only [Finset.mem_singleton] at h
          subst h; exact hC) hh
      have h2 := card_step N {C} D hR
      rw [Finset.card_singleton] at h2
      rw [List.length_cons]; omega
    · have := ih N K (tln hN hR) hK ⟨M, hM, q, hq, hc⟩
      rw [List.length_cons]; omega

include H in
/-- Two disjoint parts of the frontier that both lead to the same starting clause cost one line more. -/
theorem split (i : ι) (p p' : V → Bool) (hp : Pt i p) (hp' : Pt i p') {π : List (LinClause V)} (hπ : IsLinDerivation F π) :
    ∀ (A B : Finset (LinClause V)) (K : Finset ι), Disjoint A B → (∀ M ∈ A ∪ B, M ∈ π) → Hit Pt K (A ∪ B) →
      (∃ M ∈ A, ¬ LinClauseSat p M) → (∃ M ∈ B, ¬ LinClauseSat p' M) → 2 * K.card + 1 ≤ π.length + (A ∪ B).card := by
  -- one step on the part that holds the head
  have stepR : ∀ {π : List (LinClause V)} (hπ : IsLinDerivation F π) (R : LinClause V) (Q A B : Finset (LinClause V)) (K : Finset ι) (r : V → Bool),
      Q.card ≤ 2 → (∀ M ∈ Q, M ∈ π) → (∀ a, ¬ LinClauseSat a R → ∃ D ∈ Q, ¬ LinClauseSat a D) → R ∈ A → Disjoint A B →
      (∀ M ∈ A ∪ B, M ∈ R :: π) → Hit Pt K (A ∪ B) → (∃ M ∈ A, ¬ LinClauseSat r M) →
      ((∀ (A' : Finset (LinClause V)), Disjoint A' B → (∀ M ∈ A' ∪ B, M ∈ π) → Hit Pt K (A' ∪ B) → (∃ M ∈ A', ¬ LinClauseSat r M) →
        2 * K.card + 1 ≤ π.length + (A' ∪ B).card)) → 2 * K.card + 1 ≤ (R :: π).length + (A ∪ B).card := by
    intro π hπ R Q A B K r hQ hQm hq hRA hd hN hK hA ih
    have hRN : R ∈ A ∪ B := Finset.mem_union_left _ hRA
    have hRB : R ∉ B := fun h => (Finset.disjoint_left.1 hd hRA) h
    have hh := hit_step Pt hK hq
    have hmem : ∀ M ∈ (A ∪ B).erase R ∪ Q, M ∈ π := by
      intro M hM
      rcases Finset.mem_union.1 hM with h | h
      · exact tl hN M h
      · exact hQm M h
    have hcs := card_step (A ∪ B) Q R hRN
    rw [List.length_cons]
    by_cases hQB : Disjoint Q B
    · have e : (A ∪ B).erase R ∪ Q = (A.erase R ∪ Q) ∪ B := by
        rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hRB]
        ext x; simp only [Finset.mem_union]; tauto
      rw [e] at hh hmem hcs
      have hd' : Disjoint (A.erase R ∪ Q) B := by
        rw [Finset.disjoint_union_left]
        exact ⟨hd.mono_left (Finset.erase_subset _ _), hQB⟩
      have hA' : ∃ M ∈ A.erase R ∪ Q, ¬ LinClauseSat r M := by
        obtain ⟨M, hM, hs⟩ := hA
        by_cases eM : M = R
        · subst eM
          obtain ⟨D, hD, hdd⟩ := hq r hs
          exact ⟨D, Finset.mem_union_right _ hD, hdd⟩
        · exact ⟨M, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨eM, hM⟩), hs⟩
      have := ih _ hd' hmem hh hA'
      omega
    · have h1 := plain F Pt H hπ _ K hmem hh
      obtain ⟨x, hxQ, hxB⟩ := Finset.not_disjoint_iff.1 hQB
      have hxN : x ∈ (A ∪ B).erase R := Finset.mem_erase.2 ⟨by rintro rfl; exact hRB hxB, Finset.mem_union_right _ hxB⟩
      have h2 : ((A ∪ B).erase R ∪ Q).card + 1 ≤ ((A ∪ B).erase R).card + Q.card := by
        have hi := Finset.card_union_add_card_inter ((A ∪ B).erase R) Q
        have : 0 < ((A ∪ B).erase R ∩ Q).card := Finset.card_pos.2 ⟨x, Finset.mem_inter.2 ⟨hxN, hxQ⟩⟩
        omega
      have h3 := Finset.card_erase_of_mem hRN
      have h4 := Finset.card_pos.2 ⟨R, hRN⟩
      omega
  have stepA : ∀ {π : List (LinClause V)} (hπ : IsLinDerivation F π) (R : LinClause V) (A B : Finset (LinClause V)) (K : Finset ι) (r r' : V → Bool),
      Pt i r → Pt i r' → R ∈ F → R ∈ A → Disjoint A B → (∀ M ∈ A ∪ B, M ∈ R :: π) → Hit Pt K (A ∪ B) → (∃ M ∈ A, ¬ LinClauseSat r M) → (∃ M ∈ B, ¬ LinClauseSat r' M) →
      (∀ (A' : Finset (LinClause V)) (K' : Finset ι), Disjoint A' B → (∀ M ∈ A' ∪ B, M ∈ π) → Hit Pt K' (A' ∪ B) → (∃ M ∈ A', ¬ LinClauseSat r M) →
        2 * K'.card + 1 ≤ π.length + (A' ∪ B).card) → 2 * K.card + 1 ≤ (R :: π).length + (A ∪ B).card := by
    intro π hπ R A B K r r' hr hr' hRF hRA hd hN hK hA hB ih
    obtain ⟨k0, hk0⟩ := H R hRF
    have hRN : R ∈ A ∪ B := Finset.mem_union_left _ hRA
    have hRB : R ∉ B := fun h => (Finset.disjoint_left.1 hd hRA) h
    have h3 := Finset.card_erase_of_mem hRN
    have h4 := Finset.card_pos.2 ⟨R, hRN⟩
    rw [List.length_cons]
    by_cases hi : k0 = i
    · subst hi
      have hh : Hit Pt K ((A ∪ B).erase R) := by
        intro k hk
        by_cases hkk : k = k0
        · subst hkk
          obtain ⟨M, hM, hs⟩ := hB
          exact ⟨r', hr', M, Finset.mem_erase.2 ⟨by rintro rfl; exact hRB hM, Finset.mem_union_right _ hM⟩, hs⟩
        · exact hit_ax Pt hK k0 hk0 k (Finset.mem_erase.2 ⟨hkk, hk⟩)
      have := plain F Pt H hπ _ K (tl hN) hh
      omega
    · have e : (A ∪ B).erase R = A.erase R ∪ B := by
        rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hRB]
      have hh := hit_ax Pt hK k0 hk0
      have hmem := tl hN
      rw [e] at hh hmem h3
      have hA' : ∃ M ∈ A.erase R, ¬ LinClauseSat r M := by
        obtain ⟨M, hM, hs⟩ := hA
        exact ⟨M, Finset.mem_erase.2 ⟨by rintro rfl; exact hs (hk0 i (Ne.symm hi) r hr), hM⟩, hs⟩
      have := ih _ _ (hd.mono_left (Finset.erase_subset _ _)) hmem hh hA'
      have h5 := Finset.pred_card_le_card_erase (s := K) (a := k0)
      omega
  induction hπ with
  | nil =>
    rintro A B K _ hN _ ⟨M, hM, _⟩ _
    have := hN M (Finset.mem_union_left _ hM)
    simp at this
  | @ax π C hπ hC ih =>
    intro A B K hd hN hK hA hB
    by_cases hRA : C ∈ A
    · exact stepA hπ C A B K p p' hp hp' hC hRA hd hN hK hA hB (fun A' K' h1 h2 h3 h4 => ih A' B K' h1 h2 h3 h4 hB)
    · by_cases hRB : C ∈ B
      · rw [Finset.union_comm]
        rw [Finset.union_comm] at hN hK
        refine stepA hπ C B A K p' p hp' hp hC hRB hd.symm hN hK hB hA (fun A' K' h1 h2 h3 h4 => ?_)
        rw [Finset.union_comm] at h2 h3 ⊢
        exact ih A A' K' h1.symm h2 h3 hA h4
      · have := ih A B K hd (tln hN (by simp [hRA, hRB])) hK hA hB
        rw [List.length_cons]; omega
  | @res π C D R hπ hC hD hr ih =>
    intro A B K hd hN hK hA hB
    have q1 : ({C, D} : Finset (LinClause V)).card ≤ 2 := Finset.card_le_two
    have q2 : ∀ M ∈ ({C, D} : Finset (LinClause V)), M ∈ π := by
      intro M h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl <;> assumption
    have q3 : ∀ a, ¬ LinClauseSat a R → ∃ E ∈ ({C, D} : Finset (LinClause V)), ¬ LinClauseSat a E := by
      intro a ha
      rcases snd_res hr a ha with h | h
      · exact ⟨C, by simp, h⟩
      · exact ⟨D, by simp, h⟩
    by_cases hRA : R ∈ A
    · exact stepR hπ R _ A B K p q1 q2 q3 hRA hd hN hK hA (fun A' h1 h2 h3 h4 => ih A' B K h1 h2 h3 h4 hB)
    · by_cases hRB : R ∈ B
      · rw [Finset.union_comm]
        rw [Finset.union_comm] at hN hK
        refine stepR hπ R _ B A K p' q1 q2 q3 hRB hd.symm hN hK hB (fun A' h1 h2 h3 h4 => ?_)
        rw [Finset.union_comm] at h2 h3 ⊢
        exact ih A A' K h1.symm h2 h3 hA h4
      · have := ih A B K hd (tln hN (by simp [hRA, hRB])) hK hA hB
        rw [List.length_cons]; omega
  | @weak π C D hπ hC hw ih =>
    intro A B K hd hN hK hA hB
    have q1 : ({C} : Finset (LinClause V)).card ≤ 2 := by simp
    have q2 : ∀ M ∈ ({C} : Finset (LinClause V)), M ∈ π := by
      intro M h
      simp only [Finset.mem_singleton] at h
      subst h; exact hC
    have q3 : ∀ a, ¬ LinClauseSat a D → ∃ E ∈ ({C} : Finset (LinClause V)), ¬ LinClauseSat a E :=
      fun a ha => ⟨C, by simp, fun h => ha (hw a h)⟩
    by_cases hRA : D ∈ A
    · exact stepR hπ D _ A B K p q1 q2 q3 hRA hd hN hK hA (fun A' h1 h2 h3 h4 => ih A' B K h1 h2 h3 h4 hB)
    · by_cases hRB : D ∈ B
      · rw [Finset.union_comm]
        rw [Finset.union_comm] at hN hK
        refine stepR hπ D _ B A K p' q1 q2 q3 hRB hd.symm hN hK hB (fun A' h1 h2 h3 h4 => ?_)
        rw [Finset.union_comm] at h2 h3 ⊢
        exact ih A A' K h1.symm h2 h3 hA h4
      · have := ih A B K hd (tln hN (by simp [hRA, hRB])) hK hA hB
        rw [List.length_cons]; omega


include H in
theorem low [Fintype ι] [Nontrivial ι] (hF : ∀ R ∈ F, ∀ q ∈ R, q.1.card = 1) (hex : ∀ k, ∃ a, Pt k a)
    (hV : ∀ v : V, ∃ i, ∃ p p' : V → Bool, Pt i p ∧ Pt i p' ∧ p v = true ∧ p' v = false)
    {π : List (LinClause V)} (hπ : IsLinDerivation F π) : ∅ ∈ π → 2 * Fintype.card ι ≤ π.length := by
  have nos : ∀ a : V → Bool, ¬ LinClauseSat a ∅ := by rintro a ⟨q, hq, _⟩; simp at hq
  have hc : (Finset.univ : Finset ι).card = Fintype.card ι := rfl
  induction hπ with
  | nil => intro h; simp at h
  | @ax π C hπ hC ih =>
    intro h
    rcases List.mem_cons.1 h with e | e
    · exfalso
      obtain ⟨k0, hk0⟩ := H C hC
      obtain ⟨k, hk⟩ : ∃ k : ι, k ≠ k0 := exists_ne k0
      obtain ⟨a, ha⟩ := hex k
      have := hk0 k hk a ha
      rw [← e] at this
      exact nos a this
    · have := ih e
      rw [List.length_cons]; omega
  | @res π C D R hπ hC hD hr ih =>
    intro h
    rcases List.mem_cons.1 h with e | e
    · have hu : ∀ a, ¬ LinClauseSat a C ∨ ¬ LinClauseSat a D := fun a => snd_res hr a (e ▸ nos a)
      have hit : Hit Pt Finset.univ ({C, D} : Finset (LinClause V)) := by
        intro k _
        obtain ⟨a, ha⟩ := hex k
        rcases hu a with h | h
        · exact ⟨a, ha, C, by simp, h⟩
        · exact ⟨a, ha, D, by simp, h⟩
      have hm : ∀ M ∈ ({C, D} : Finset (LinClause V)), M ∈ π := by
        intro M h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl <;> assumption
      have c2 : ({C, D} : Finset (LinClause V)).card ≤ 2 := Finset.card_le_two
      obtain ⟨f, hfC, hfD, hR⟩ := hr
      rw [← e] at hR
      have hR := hR.symm
      rw [Finset.union_eq_empty] at hR
      have eC : C = {(f, false)} := by
        rw [← Finset.insert_erase hfC, hR.1]; rfl
      have eD : D = {(f, true)} := by
        rw [← Finset.insert_erase hfD, hR.2]; rfl
      by_cases hf : f.card = 1
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hf
        obtain ⟨i, p, p', hp, hp', hv1, hv2⟩ := hV v
        have hdis : Disjoint ({C} : Finset (LinClause V)) {D} := by
          rw [Finset.disjoint_singleton, eC, eD]
          intro h
          have := Finset.singleton_injective h
          simp at this
        have hs := split F Pt H i p p' hp hp' hπ {C} {D} Finset.univ hdis
          (by rw [← Finset.insert_eq]; exact hm) (by rw [← Finset.insert_eq]; exact hit)
          ⟨C, by simp, by
            rw [eC]; rintro ⟨q, hq, hs⟩
            rw [Finset.mem_singleton] at hq; subst hq
            simp [LinEqSat, hv1, Finset.filter_singleton] at hs⟩
          ⟨D, by simp, by
            rw [eD]; rintro ⟨q, hq, hs⟩
            rw [Finset.mem_singleton] at hq; subst hq
            simp [LinEqSat, hv2, Finset.filter_singleton] at hs⟩
        rw [← Finset.insert_eq, hc] at hs
        rw [List.length_cons]; omega
      · have := marked F Pt H hF hπ {C, D} Finset.univ hm hit ⟨C, by simp, (f, false), hfC, hf⟩
        rw [hc] at this
        rw [List.length_cons]; omega
    · have := ih e
      rw [List.length_cons]; omega
  | @weak π C D hπ hC hw ih =>
    intro h
    rcases List.mem_cons.1 h with e | e
    · have hit : Hit Pt Finset.univ ({C} : Finset (LinClause V)) := by
        intro k _
        obtain ⟨a, ha⟩ := hex k
        exact ⟨a, ha, C, by simp, fun h => nos a (e ▸ hw a h)⟩
      have := plain F Pt H hπ {C} Finset.univ (by simpa using hC) hit
      rw [hc, Finset.card_singleton] at this
      rw [List.length_cons]; omega
    · have := ih e
      rw [List.length_cons]; omega


theorem pair_of {x e : LinClause V} {Q : Finset (LinClause V)} (hQ : Q.card ≤ 2) (hx : x ∈ Q) (he : e ∈ Q) (hne : x ≠ e) : Q = {x, e} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  · rw [Finset.card_pair hne]; exact hQ

include H in
/-- Both disjoint parts hold a line with a form of size other than one: two lines more. -/
theorem dm (hF : ∀ R ∈ F, ∀ q ∈ R, q.1.card = 1) {π : List (LinClause V)} (hπ : IsLinDerivation F π) :
    ∀ (A B : Finset (LinClause V)) (K : Finset ι), Disjoint A B → (∀ M ∈ A ∪ B, M ∈ π) → Hit Pt K (A ∪ B) →
      (∃ M ∈ A, ∃ q ∈ M, q.1.card ≠ 1) → (∃ M ∈ B, ∃ q ∈ M, q.1.card ≠ 1) → 2 * K.card + 2 ≤ π.length + (A ∪ B).card := by
  have stepQ : ∀ {π : List (LinClause V)} (hπ : IsLinDerivation F π) (R : LinClause V) (Q A B : Finset (LinClause V)) (K : Finset ι),
      Q.card ≤ 2 → (∀ M ∈ Q, M ∈ π) → (∀ a, ¬ LinClauseSat a R → ∃ D ∈ Q, ¬ LinClauseSat a D) →
      ((∃ q ∈ R, q.1.card ≠ 1) → (∃ D ∈ Q, ∃ q ∈ D, q.1.card ≠ 1) ∨ Q.card ≤ 1) → R ∈ A → Disjoint A B →
      (∀ M ∈ A ∪ B, M ∈ R :: π) → Hit Pt K (A ∪ B) → (∃ M ∈ A, ∃ q ∈ M, q.1.card ≠ 1) → (∃ M ∈ B, ∃ q ∈ M, q.1.card ≠ 1) →
      ((∀ (A' : Finset (LinClause V)), Disjoint A' B → (∀ M ∈ A' ∪ B, M ∈ π) → Hit Pt K (A' ∪ B) → (∃ M ∈ A', ∃ q ∈ M, q.1.card ≠ 1) →
        2 * K.card + 2 ≤ π.length + (A' ∪ B).card)) → 2 * K.card + 2 ≤ (R :: π).length + (A ∪ B).card := by
    intro π hπ R Q A B K hQ hQm hq hqm hRA hd hN hK hA hB ih
    have hRN : R ∈ A ∪ B := Finset.mem_union_left _ hRA
    have hRB : R ∉ B := fun h => (Finset.disjoint_left.1 hd hRA) h
    have hh := hit_step Pt hK hq
    have hmem : ∀ M ∈ (A ∪ B).erase R ∪ Q, M ∈ π := by
      intro M hM
      rcases Finset.mem_union.1 hM with h | h
      · exact tl hN M h
      · exact hQm M h
    have hcs := card_step (A ∪ B) Q R hRN
    have h3 := Finset.card_erase_of_mem hRN
    have h4 := Finset.card_pos.2 ⟨R, hRN⟩
    have hmk : ∃ M ∈ (A ∪ B).erase R ∪ Q, ∃ q ∈ M, q.1.card ≠ 1 := by
      obtain ⟨M, hM, hs⟩ := hB
      exact ⟨M, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨by rintro rfl; exact hRB hM, Finset.mem_union_right _ hM⟩), hs⟩
    have h1 := marked F Pt H hF hπ _ K hmem hh hmk
    rw [List.length_cons]
    by_cases hQ1 : Q.card ≤ 1
    · omega
    by_cases hQB : Disjoint Q B
    · have e : (A ∪ B).erase R ∪ Q = (A.erase R ∪ Q) ∪ B := by
        rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hRB]
        ext x; simp only [Finset.mem_union]; tauto
      rw [e] at hh hmem hcs
      have hd' : Disjoint (A.erase R ∪ Q) B := by
        rw [Finset.disjoint_union_left]
        exact ⟨hd.mono_left (Finset.erase_subset _ _), hQB⟩
      have hA' : ∃ M ∈ A.erase R ∪ Q, ∃ q ∈ M, q.1.card ≠ 1 := by
        obtain ⟨M, hM, hs⟩ := hA
        by_cases eM : M = R
        · subst eM
          rcases hqm hs with ⟨D, hD, hdd⟩ | h
          · exact ⟨D, Finset.mem_union_right _ hD, hdd⟩
          · exact absurd h hQ1
        · exact ⟨M, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨eM, hM⟩), hs⟩
      have := ih _ hd' hmem hh hA'
      omega
    · obtain ⟨x, hxQ, hxB⟩ := Finset.not_disjoint_iff.1 hQB
      have hxN : x ∈ (A ∪ B).erase R := Finset.mem_erase.2 ⟨by rintro rfl; exact hRB hxB, Finset.mem_union_right _ hxB⟩
      have h2 : ((A ∪ B).erase R ∪ Q).card + 1 ≤ ((A ∪ B).erase R).card + Q.card := by
        have hi := Finset.card_union_add_card_inter ((A ∪ B).erase R) Q
        have : 0 < ((A ∪ B).erase R ∩ Q).card := Finset.card_pos.2 ⟨x, Finset.mem_inter.2 ⟨hxN, hxQ⟩⟩
        omega
      omega
  have stepA : ∀ {π : List (LinClause V)} (R : LinClause V) (A B : Finset (LinClause V)) (K : Finset ι),
      R ∈ F → R ∈ A → Disjoint A B → (∀ M ∈ A ∪ B, M ∈ R :: π) → Hit Pt K (A ∪ B) → (∃ M ∈ A, ∃ q ∈ M, q.1.card ≠ 1) →
      (∀ (A' : Finset (LinClause V)) (K' : Finset ι), Disjoint A' B → (∀ M ∈ A' ∪ B, M ∈ π) → Hit Pt K' (A' ∪ B) → (∃ M ∈ A', ∃ q ∈ M, q.1.card ≠ 1) →
        2 * K'.card + 2 ≤ π.length + (A' ∪ B).card) → 2 * K.card + 2 ≤ (R :: π).length + (A ∪ B).card := by
    intro π R A B K hRF hRA hd hN hK hA ih
    obtain ⟨k0, hk0⟩ := H R hRF
    have hRN : R ∈ A ∪ B := Finset.mem_union_left _ hRA
    have hRB : R ∉ B := fun h => (Finset.disjoint_left.1 hd hRA) h
    have h3 := Finset.card_erase_of_mem hRN
    have h4 := Finset.card_pos.2 ⟨R, hRN⟩
    have e : (A ∪ B).erase R = A.erase R ∪ B := by
      rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hRB]
    have hh := hit_ax Pt hK k0 hk0
    have hmem := tl hN
    rw [e] at hh hmem h3
    have hA' : ∃ M ∈ A.erase R, ∃ q ∈ M, q.1.card ≠ 1 := by
      obtain ⟨M, hM, q, hq, hs⟩ := hA
      exact ⟨M, Finset.mem_erase.2 ⟨by rintro rfl; exact hs (hF _ hRF q hq), hM⟩, q, hq, hs⟩
    have := ih _ _ (hd.mono_left (Finset.erase_subset _ _)) hmem hh hA'
    have h5 := Finset.pred_card_le_card_erase (s := K) (a := k0)
    rw [List.length_cons]
    omega
  induction hπ with
  | nil =>
    rintro A B K _ hN _ ⟨M, hM, _⟩ _
    have := hN M (Finset.mem_union_left _ hM)
    simp at this
  | @ax π C hπ hC ih =>
    intro A B K hd hN hK hA hB
    by_cases hRA : C ∈ A
    · exact stepA C A B K hC hRA hd hN hK hA (fun A' K' h1 h2 h3 h4 => ih A' B K' h1 h2 h3 h4 hB)
    · by_cases hRB : C ∈ B
      · rw [Finset.union_comm]
        rw [Finset.union_comm] at hN hK
        refine stepA C B A K hC hRB hd.symm hN hK hB (fun A' K' h1 h2 h3 h4 => ?_)
        rw [Finset.union_comm] at h2 h3 ⊢
        exact ih A A' K' h1.symm h2 h3 hA h4
      · have := ih A B K hd (tln hN (by simp [hRA, hRB])) hK hA hB
        rw [List.length_cons]; omega
  | @res π C D R hπ hC hD hr ih =>
    intro A B K hd hN hK hA hB
    have q1 : ({C, D} : Finset (LinClause V)).card ≤ 2 := Finset.card_le_two
    have q2 : ∀ M ∈ ({C, D} : Finset (LinClause V)), M ∈ π := by
      intro M h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl <;> assumption
    have q3 : ∀ a, ¬ LinClauseSat a R → ∃ E ∈ ({C, D} : Finset (LinClause V)), ¬ LinClauseSat a E := by
      intro a ha
      rcases snd_res hr a ha with h | h
      · exact ⟨C, by simp, h⟩
      · exact ⟨D, by simp, h⟩
    have q4 : (∃ q ∈ R, q.1.card ≠ 1) → (∃ E ∈ ({C, D} : Finset (LinClause V)), ∃ q ∈ E, q.1.card ≠ 1) ∨ ({C, D} : Finset (LinClause V)).card ≤ 1 := by
      rintro ⟨q, hq, hc⟩
      left
      obtain ⟨f, _, _, rfl⟩ := hr
      rcases Finset.mem_union.1 hq with h | h
      · exact ⟨C, by simp, q, Finset.mem_of_mem_erase h, hc⟩
      · exact ⟨D, by simp, q, Finset.mem_of_mem_erase h, hc⟩
    by_cases hRA : R ∈ A
    · exact stepQ hπ R _ A B K q1 q2 q3 q4 hRA hd hN hK hA hB (fun A' h1 h2 h3 h4 => ih A' B K h1 h2 h3 h4 hB)
    · by_cases hRB : R ∈ B
      · rw [Finset.union_comm]
        rw [Finset.union_comm] at hN hK
        refine stepQ hπ R _ B A K q1 q2 q3 q4 hRB hd.symm hN hK hB hA (fun A' h1 h2 h3 h4 => ?_)
        rw [Finset.union_comm] at h2 h3 ⊢
        exact ih A A' K h1.symm h2 h3 hA h4
      · have := ih A B K hd (tln hN (by simp [hRA, hRB])) hK hA hB
        rw [List.length_cons]; omega
  | @weak π C D hπ hC hw ih =>
    intro A B K hd hN hK hA hB
    have q1 : ({C} : Finset (LinClause V)).card ≤ 2 := by simp
    have q2 : ∀ M ∈ ({C} : Finset (LinClause V)), M ∈ π := by
      intro M h
      simp only [Finset.mem_singleton] at h
      subst h; exact hC
    have q3 : ∀ a, ¬ LinClauseSat a D → ∃ E ∈ ({C} : Finset (LinClause V)), ¬ LinClauseSat a E :=
      fun a ha => ⟨C, by simp, fun h => ha (hw a h)⟩
    have q4 : (∃ q ∈ D, q.1.card ≠ 1) → (∃ E ∈ ({C} : Finset (LinClause V)), ∃ q ∈ E, q.1.card ≠ 1) ∨ ({C} : Finset (LinClause V)).card ≤ 1 :=
      fun _ => Or.inr (by simp)
    by_cases hRA : D ∈ A
    · exact stepQ hπ D _ A B K q1 q2 q3 q4 hRA hd hN hK hA hB (fun A' h1 h2 h3 h4 => ih A' B K h1 h2 h3 h4 hB)
    · by_cases hRB : D ∈ B
      · rw [Finset.union_comm]
        rw [Finset.union_comm] at hN hK
        refine stepQ hπ D _ B A K q1 q2 q3 q4 hRB hd.symm hN hK hB hA (fun A' h1 h2 h3 h4 => ?_)
        rw [Finset.union_comm] at h2 h3 ⊢
        exact ih A A' K h1.symm h2 h3 hA h4
      · have := ih A B K hd (tln hN (by simp [hRA, hRB])) hK hA hB
        rw [List.length_cons]; omega

/-- A clause false at points that cover both values of every variable, with literal forms only, is empty. -/
theorem four {p q p' q' : V → Bool} (hcov : ∀ (v : V) (s : Bool), p v = s ∨ q v = s ∨ p' v = s ∨ q' v = s) (x : LinClause V)
    (h1 : ¬ LinClauseSat p x) (h2 : ¬ LinClauseSat q x) (h3 : ¬ LinClauseSat p' x) (h4 : ¬ LinClauseSat q' x) :
    x = ∅ ∨ ∃ e ∈ x, e.1.card ≠ 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hne, hall⟩ := hcon
  obtain ⟨e, he⟩ := hne
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (hall e he)
  have sat : ∀ a : V → Bool, a v = e.2 → LinClauseSat a x := by
    intro a ha
    refine ⟨e, he, ?_⟩
    unfold LinEqSat
    rw [hv, Finset.filter_singleton, ha]
    cases e.2 <;> simp
  rcases hcov v e.2 with h | h | h | h
  · exact h1 (sat _ h)
  · exact h2 (sat _ h)
  · exact h3 (sat _ h)
  · exact h4 (sat _ h)

include H in
/-- Two starting clauses needed on both sides: two lines more. -/
theorem s2 (hF : ∀ R ∈ F, ∀ q ∈ R, q.1.card = 1) (i j : ι) (p p' q q' : V → Bool) (hp : Pt i p) (hp' : Pt i p') (hq : Pt j q) (hq' : Pt j q')
    (hcov : ∀ (v : V) (s : Bool), p v = s ∨ q v = s ∨ p' v = s ∨ q' v = s) {π : List (LinClause V)} (hπ : IsLinDerivation F π) : ∅ ∉ π →
    ∀ (A B : Finset (LinClause V)) (K : Finset ι), Disjoint A B → (∀ M ∈ A ∪ B, M ∈ π) → Hit Pt K (A ∪ B) →
      (∃ M ∈ A, ¬ LinClauseSat p M) → (∃ M ∈ A, ¬ LinClauseSat q M) → (∃ M ∈ B, ¬ LinClauseSat p' M) → (∃ M ∈ B, ¬ LinClauseSat q' M) →
      2 * K.card + 2 ≤ π.length + (A ∪ B).card := by
  have stepR : ∀ {π : List (LinClause V)} (hπ : IsLinDerivation F π) (R : LinClause V) (Q A B : Finset (LinClause V)) (K : Finset ι) (p p' q q' : V → Bool),
      Pt i p → Pt i p' → Pt j q → Pt j q' → (∀ (v : V) (s : Bool), p v = s ∨ q v = s ∨ p' v = s ∨ q' v = s) → ∅ ∉ π →
      Q.card ≤ 2 → (∀ M ∈ Q, M ∈ π) → (∀ a, ¬ LinClauseSat a R → ∃ D ∈ Q, ¬ LinClauseSat a D) → R ∈ A → Disjoint A B →
      (∀ M ∈ A ∪ B, M ∈ R :: π) → Hit Pt K (A ∪ B) → (∃ M ∈ A, ¬ LinClauseSat p M) → (∃ M ∈ A, ¬ LinClauseSat q M) →
      (∃ M ∈ B, ¬ LinClauseSat p' M) → (∃ M ∈ B, ¬ LinClauseSat q' M) →
      ((∀ (A' : Finset (LinClause V)), Disjoint A' B → (∀ M ∈ A' ∪ B, M ∈ π) → Hit Pt K (A' ∪ B) → (∃ M ∈ A', ¬ LinClauseSat p M) → (∃ M ∈ A', ¬ LinClauseSat q M) →
        2 * K.card + 2 ≤ π.length + (A' ∪ B).card)) → 2 * K.card + 2 ≤ (R :: π).length + (A ∪ B).card := by
    intro π hπ R Q A B K p p' q q' hp hp' hq hq' hcov hemp hQ hQm hqq hRA hd hN hK hA hAq hB hBq ih
    have hRN : R ∈ A ∪ B := Finset.mem_union_left _ hRA
    have hRB : R ∉ B := fun h => (Finset.disjoint_left.1 hd hRA) h
    have hh := hit_step Pt hK hqq
    have hmem : ∀ M ∈ (A ∪ B).erase R ∪ Q, M ∈ π := by
      intro M hM
      rcases Finset.mem_union.1 hM with h | h
      · exact tl hN M h
      · exact hQm M h
    have hcs := card_step (A ∪ B) Q R hRN
    have h3 := Finset.card_erase_of_mem hRN
    have h4 := Finset.card_pos.2 ⟨R, hRN⟩
    have e0 : (A ∪ B).erase R = A.erase R ∪ B := by
      rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hRB]
    rw [List.length_cons]
    by_cases hQB : Disjoint Q B
    · have e : (A ∪ B).erase R ∪ Q = (A.erase R ∪ Q) ∪ B := by
        rw [e0]
        ext x; simp only [Finset.mem_union]; tauto
      rw [e] at hh hmem hcs
      have hd' : Disjoint (A.erase R ∪ Q) B := by
        rw [Finset.disjoint_union_left]
        exact ⟨hd.mono_left (Finset.erase_subset _ _), hQB⟩
      have hA' : ∀ r : V → Bool, (∃ M ∈ A, ¬ LinClauseSat r M) → ∃ M ∈ A.erase R ∪ Q, ¬ LinClauseSat r M := by
        rintro r ⟨M, hM, hs⟩
        by_cases eM : M = R
        · subst eM
          obtain ⟨D, hD, hdd⟩ := hqq r hs
          exact ⟨D, Finset.mem_union_right _ hD, hdd⟩
        · exact ⟨M, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨eM, hM⟩), hs⟩
      have := ih _ hd' hmem hh (hA' p hA) (hA' q hAq)
      omega
    obtain ⟨x, hxQ, hxB⟩ := Finset.not_disjoint_iff.1 hQB
    have hxN : x ∈ (A ∪ B).erase R := Finset.mem_erase.2 ⟨by rintro rfl; exact hRB hxB, Finset.mem_union_right _ hxB⟩
    have h2 : ((A ∪ B).erase R ∪ Q).card + 1 ≤ ((A ∪ B).erase R).card + Q.card := by
      have hi := Finset.card_union_add_card_inter ((A ∪ B).erase R) Q
      have : 0 < ((A ∪ B).erase R ∩ Q).card := Finset.card_pos.2 ⟨x, Finset.mem_inter.2 ⟨hxN, hxQ⟩⟩
      omega
    by_cases hsub : Q ⊆ B
    · have hs : (A ∪ B).erase R ∪ Q = (A ∪ B).erase R := by
        apply Finset.union_eq_left.2
        intro y hy
        exact Finset.mem_erase.2 ⟨by rintro rfl; exact hRB (hsub hy), Finset.mem_union_right _ (hsub hy)⟩
      rw [hs] at hh hmem
      have h1 := plain F Pt H hπ _ K hmem hh
      omega
    · obtain ⟨y, hyQ, hyB⟩ := Finset.not_subset.1 hsub
      have hxy : x ≠ y := by rintro rfl; exact hyB hxB
      have eQ := pair_of hQ hxQ hyQ hxy
      have e : (A ∪ B).erase R ∪ Q = (A.erase R ∪ {y}) ∪ B := by
        rw [e0, eQ]
        ext z
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ((h | h) | (h | h))
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
          · subst h; exact Or.inr hxB
          · exact Or.inl (Or.inr h)
        · rintro ((h | h) | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inr h)
          · exact Or.inl (Or.inr h)
      have hd' : Disjoint (A.erase R ∪ {y}) B := by
        rw [Finset.disjoint_union_left]
        exact ⟨hd.mono_left (Finset.erase_subset _ _), Finset.disjoint_singleton_left.2 hyB⟩
      have fin1 : 2 * K.card + 1 ≤ π.length + ((A ∪ B).erase R ∪ Q).card → 2 * K.card + 2 ≤ π.length + 1 + (A ∪ B).card := by
        intro h; omega
      have look : ∀ r : V → Bool, (∃ M ∈ A, ¬ LinClauseSat r M) → (∃ M ∈ A.erase R ∪ {y}, ¬ LinClauseSat r M) ∨ ¬ LinClauseSat r x := by
        rintro r ⟨M, hM, hs⟩
        by_cases eM : M = R
        · subst eM
          obtain ⟨D, hD, hdd⟩ := hqq r hs
          rw [eQ] at hD
          simp only [Finset.mem_insert, Finset.mem_singleton] at hD
          rcases hD with rfl | rfl
          · exact Or.inr hdd
          · exact Or.inl ⟨D, Finset.mem_union_right _ (Finset.mem_singleton_self _), hdd⟩
        · exact Or.inl ⟨M, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨eM, hM⟩), hs⟩
      rcases look p hA with hl | hpx
      · apply fin1
        have hh' := hh; have hmem' := hmem
        rw [e] at hh' hmem' ⊢
        exact split F Pt H i p p' hp hp' hπ _ _ K hd' hmem' hh' hl hB
      rcases look q hAq with hl | hqx
      · apply fin1
        have hh' := hh; have hmem' := hmem
        rw [e] at hh' hmem' ⊢
        exact split F Pt H j q q' hq hq' hπ _ _ K hd' hmem' hh' hl hBq
      have hxN' : x ∈ (A ∪ B).erase R ∪ Q := Finset.mem_union_right _ hxQ
      have eX : ({x} : Finset (LinClause V)) ∪ ((A ∪ B).erase R ∪ Q).erase x = (A ∪ B).erase R ∪ Q := by
        rw [← Finset.insert_eq, Finset.insert_erase hxN']
      have dX : Disjoint ({x} : Finset (LinClause V)) (((A ∪ B).erase R ∪ Q).erase x) := by
        rw [Finset.disjoint_singleton_left]; exact Finset.notMem_erase _ _
      have inN : ∀ M ∈ B, M ≠ x → M ∈ ((A ∪ B).erase R ∪ Q).erase x := by
        intro M hM hMx
        exact Finset.mem_erase.2 ⟨hMx, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨by rintro rfl; exact hRB hM, Finset.mem_union_right _ hM⟩)⟩
      obtain ⟨M1, hM1, hs1⟩ := hB
      by_cases hx1 : M1 = x
      swap
      · apply fin1
        have hh' := hh; have hmem' := hmem
        rw [← eX] at hh' hmem' ⊢
        exact split F Pt H i p p' hp hp' hπ _ _ K dX hmem' hh' ⟨x, by simp, hpx⟩ ⟨M1, inN M1 hM1 hx1, hs1⟩
      obtain ⟨M2, hM2, hs2⟩ := hBq
      by_cases hx2 : M2 = x
      swap
      · apply fin1
        have hh' := hh; have hmem' := hmem
        rw [← eX] at hh' hmem' ⊢
        exact split F Pt H j q q' hq hq' hπ _ _ K dX hmem' hh' ⟨x, by simp, hqx⟩ ⟨M2, inN M2 hM2 hx2, hs2⟩
      subst hx1
      rw [hx2] at hs2
      rcases four hcov M1 hpx hqx hs1 hs2 with h | h
      · exact absurd (h ▸ hQm _ hxQ) hemp
      · exact fin1 (marked F Pt H hF hπ _ K hmem hh ⟨M1, hxN', h⟩)
  have stepA : ∀ {π : List (LinClause V)} (hπ : IsLinDerivation F π) (R : LinClause V) (A B : Finset (LinClause V)) (K : Finset ι) (p p' q q' : V → Bool),
      Pt i p → Pt i p' → Pt j q → Pt j q' → R ∈ F → R ∈ A → Disjoint A B → (∀ M ∈ A ∪ B, M ∈ R :: π) → Hit Pt K (A ∪ B) →
      (∃ M ∈ A, ¬ LinClauseSat p M) → (∃ M ∈ A, ¬ LinClauseSat q M) → (∃ M ∈ B, ¬ LinClauseSat p' M) → (∃ M ∈ B, ¬ LinClauseSat q' M) →
      (∀ (A' : Finset (LinClause V)) (K' : Finset ι), Disjoint A' B → (∀ M ∈ A' ∪ B, M ∈ π) → Hit Pt K' (A' ∪ B) → (∃ M ∈ A', ¬ LinClauseSat p M) → (∃ M ∈ A', ¬ LinClauseSat q M) →
        2 * K'.card + 2 ≤ π.length + (A' ∪ B).card) → 2 * K.card + 2 ≤ (R :: π).length + (A ∪ B).card := by
    intro π hπ R A B K p p' q q' hp hp' hq hq' hRF hRA hd hN hK hA hAq hB hBq ih
    obtain ⟨k0, hk0⟩ := H R hRF
    have hRN : R ∈ A ∪ B := Finset.mem_union_left _ hRA
    have hRB : R ∉ B := fun h => (Finset.disjoint_left.1 hd hRA) h
    have h3 := Finset.card_erase_of_mem hRN
    have h4 := Finset.card_pos.2 ⟨R, hRN⟩
    rw [List.length_cons]
    have keep : ∀ (l : ι) (r' : V → Bool), Pt l r' → (∃ M ∈ B, ¬ LinClauseSat r' M) → k0 = l → 2 * K.card + 2 ≤ π.length + 1 + (A ∪ B).card := by
      rintro l r' hr' ⟨M, hM, hs⟩ rfl
      have hh : Hit Pt K ((A ∪ B).erase R) := by
        intro k hk
        by_cases hkk : k = k0
        · subst hkk
          exact ⟨r', hr', M, Finset.mem_erase.2 ⟨by rintro rfl; exact hRB hM, Finset.mem_union_right _ hM⟩, hs⟩
        · exact hit_ax Pt hK k0 hk0 k (Finset.mem_erase.2 ⟨hkk, hk⟩)
      have := plain F Pt H hπ _ K (tl hN) hh
      omega
    by_cases hi : k0 = i
    · exact keep i p' hp' hB hi
    by_cases hj : k0 = j
    · exact keep j q' hq' hBq hj
    have e : (A ∪ B).erase R = A.erase R ∪ B := by
      rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hRB]
    have hh := hit_ax Pt hK k0 hk0
    have hmem := tl hN
    rw [e] at hh hmem h3
    have hA' : ∃ M ∈ A.erase R, ¬ LinClauseSat p M := by
      obtain ⟨M, hM, hs⟩ := hA
      exact ⟨M, Finset.mem_erase.2 ⟨by rintro rfl; exact hs (hk0 i (Ne.symm hi) p hp), hM⟩, hs⟩
    have hAq' : ∃ M ∈ A.erase R, ¬ LinClauseSat q M := by
      obtain ⟨M, hM, hs⟩ := hAq
      exact ⟨M, Finset.mem_erase.2 ⟨by rintro rfl; exact hs (hk0 j (Ne.symm hj) q hq), hM⟩, hs⟩
    have := ih _ _ (hd.mono_left (Finset.erase_subset _ _)) hmem hh hA' hAq'
    have h5 := Finset.pred_card_le_card_erase (s := K) (a := k0)
    omega
  have hcov' : ∀ (v : V) (s : Bool), p' v = s ∨ q' v = s ∨ p v = s ∨ q v = s := by
    intro v s; rcases hcov v s with h | h | h | h <;> simp [h]
  induction hπ with
  | nil =>
    rintro _ A B K _ hN _ ⟨M, hM, _⟩ _ _ _
    have := hN M (Finset.mem_union_left _ hM)
    simp at this
  | @ax π C hπ hC ih =>
    intro hemp A B K hd hN hK hA hAq hB hBq
    have hemp' : ∅ ∉ π := fun h => hemp (List.mem_cons_of_mem _ h)
    by_cases hRA : C ∈ A
    · exact stepA hπ C A B K p p' q q' hp hp' hq hq' hC hRA hd hN hK hA hAq hB hBq (fun A' K' h1 h2 h3 h4 h5 => ih hemp' A' B K' h1 h2 h3 h4 h5 hB hBq)
    · by_cases hRB : C ∈ B
      · rw [Finset.union_comm]
        rw [Finset.union_comm] at hN hK
        refine stepA hπ C B A K p' p q' q hp' hp hq' hq hC hRB hd.symm hN hK hB hBq hA hAq (fun A' K' h1 h2 h3 h4 h5 => ?_)
        rw [Finset.union_comm] at h2 h3 ⊢
        exact ih hemp' A A' K' h1.symm h2 h3 hA hAq h4 h5
      · have := ih hemp' A B K hd (tln hN (by simp [hRA, hRB])) hK hA hAq hB hBq
        rw [List.length_cons]; omega
  | @res π C D R hπ hC hD hr ih =>
    intro hemp A B K hd hN hK hA hAq hB hBq
    have hemp' : ∅ ∉ π := fun h => hemp (List.mem_cons_of_mem _ h)
    have q1 : ({C, D} : Finset (LinClause V)).card ≤ 2 := Finset.card_le_two
    have q2 : ∀ M ∈ ({C, D} : Finset (LinClause V)), M ∈ π := by
      intro M h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl <;> assumption
    have q3 : ∀ a, ¬ LinClauseSat a R → ∃ E ∈ ({C, D} : Finset (LinClause V)), ¬ LinClauseSat a E := by
      intro a ha
      rcases snd_res hr a ha with h | h
      · exact ⟨C, by simp, h⟩
      · exact ⟨D, by simp, h⟩
    by_cases hRA : R ∈ A
    · exact stepR hπ R _ A B K p p' q q' hp hp' hq hq' hcov hemp' q1 q2 q3 hRA hd hN hK hA hAq hB hBq (fun A' h1 h2 h3 h4 h5 => ih hemp' A' B K h1 h2 h3 h4 h5 hB hBq)
    · by_cases hRB : R ∈ B
      · rw [Finset.union_comm]
        rw [Finset.union_comm] at hN hK
        refine stepR hπ R _ B A K p' p q' q hp' hp hq' hq hcov' hemp' q1 q2 q3 hRB hd.symm hN hK hB hBq hA hAq (fun A' h1 h2 h3 h4 h5 => ?_)
        rw [Finset.union_comm] at h2 h3 ⊢
        exact ih hemp' A A' K h1.symm h2 h3 hA hAq h4 h5
      · have := ih hemp' A B K hd (tln hN (by simp [hRA, hRB])) hK hA hAq hB hBq
        rw [List.length_cons]; omega
  | @weak π C D hπ hC hw ih =>
    intro hemp A B K hd hN hK hA hAq hB hBq
    have hemp' : ∅ ∉ π := fun h => hemp (List.mem_cons_of_mem _ h)
    have q1 : ({C} : Finset (LinClause V)).card ≤ 2 := by simp
    have q2 : ∀ M ∈ ({C} : Finset (LinClause V)), M ∈ π := by
      intro M h
      simp only [Finset.mem_singleton] at h
      subst h; exact hC
    have q3 : ∀ a, ¬ LinClauseSat a D → ∃ E ∈ ({C} : Finset (LinClause V)), ¬ LinClauseSat a E :=
      fun a ha => ⟨C, by simp, fun h => ha (hw a h)⟩
    by_cases hRA : D ∈ A
    · exact stepR hπ D _ A B K p p' q q' hp hp' hq hq' hcov hemp' q1 q2 q3 hRA hd hN hK hA hAq hB hBq (fun A' h1 h2 h3 h4 h5 => ih hemp' A' B K h1 h2 h3 h4 h5 hB hBq)
    · by_cases hRB : D ∈ B
      · rw [Finset.union_comm]
        rw [Finset.union_comm] at hN hK
        refine stepR hπ D _ B A K p' p q' q hp' hp hq' hq hcov' hemp' q1 q2 q3 hRB hd.symm hN hK hB hBq hA hAq (fun A' h1 h2 h3 h4 h5 => ?_)
        rw [Finset.union_comm] at h2 h3 ⊢
        exact ih hemp' A A' K h1.symm h2 h3 hA hAq h4 h5
      · have := ih hemp' A B K hd (tln hN (by simp [hRA, hRB])) hK hA hAq hB hBq
        rw [List.length_cons]; omega

include H in
theorem low2 [Fintype ι] [Nontrivial ι] (hF : ∀ R ∈ F, ∀ q ∈ R, q.1.card = 1) (hex : ∀ k, ∃ a, Pt k a)
    (hV : ∀ v : V, ∃ i j, ∃ p p' q q' : V → Bool, Pt i p ∧ Pt i p' ∧ Pt j q ∧ Pt j q' ∧ p v = true ∧ p' v = false ∧ q v = true ∧ q' v = false ∧
      ∀ (w : V) (s : Bool), p w = s ∨ q w = s ∨ p' w = s ∨ q' w = s)
    {π : List (LinClause V)} (hπ : IsLinDerivation F π) : ∅ ∈ π → 2 * Fintype.card ι + 1 ≤ π.length := by
  have nos : ∀ a : V → Bool, ¬ LinClauseSat a ∅ := by rintro a ⟨q, hq, _⟩; simp at hq
  have hc : (Finset.univ : Finset ι).card = Fintype.card ι := rfl
  induction hπ with
  | nil => intro h; simp at h
  | @ax π C hπ hC ih =>
    intro h
    rcases List.mem_cons.1 h with e | e
    · exfalso
      obtain ⟨k0, hk0⟩ := H C hC
      obtain ⟨k, hk⟩ : ∃ k : ι, k ≠ k0 := exists_ne k0
      obtain ⟨a, ha⟩ := hex k
      have := hk0 k hk a ha
      rw [← e] at this
      exact nos a this
    · have := ih e
      rw [List.length_cons]; omega
  | @res π C D R hπ hC hD hr ih =>
    intro h
    by_cases hin : ∅ ∈ π
    · have := ih hin
      rw [List.length_cons]; omega
    rcases List.mem_cons.1 h with e | e
    · have hu : ∀ a, ¬ LinClauseSat a C ∨ ¬ LinClauseSat a D := fun a => snd_res hr a (e ▸ nos a)
      have hit : Hit Pt Finset.univ ({C, D} : Finset (LinClause V)) := by
        intro k _
        obtain ⟨a, ha⟩ := hex k
        rcases hu a with h | h
        · exact ⟨a, ha, C, by simp, h⟩
        · exact ⟨a, ha, D, by simp, h⟩
      have hm : ∀ M ∈ ({C, D} : Finset (LinClause V)), M ∈ π := by
        intro M h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl <;> assumption
      have c2 : ({C, D} : Finset (LinClause V)).card ≤ 2 := Finset.card_le_two
      obtain ⟨f, hfC, hfD, hR⟩ := hr
      rw [← e] at hR
      have hR := hR.symm
      rw [Finset.union_eq_empty] at hR
      have eC : C = {(f, false)} := by
        rw [← Finset.insert_erase hfC, hR.1]; rfl
      have eD : D = {(f, true)} := by
        rw [← Finset.insert_erase hfD, hR.2]; rfl
      have hdis : Disjoint ({C} : Finset (LinClause V)) {D} := by
        rw [Finset.disjoint_singleton, eC, eD]
        intro h
        have := Finset.singleton_injective h
        simp at this
      by_cases hf : f.card = 1
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hf
        obtain ⟨i, j, p, p', q, q', hp, hp', hq, hq', hv1, hv2, hv3, hv4, hcov⟩ := hV v
        have fC : ∀ r : V → Bool, r v = true → ¬ LinClauseSat r C := by
          intro r hr
          rw [eC]; rintro ⟨q, hq, hs⟩
          rw [Finset.mem_singleton] at hq; subst hq
          simp [LinEqSat, hr, Finset.filter_singleton] at hs
        have fD : ∀ r : V → Bool, r v = false → ¬ LinClauseSat r D := by
          intro r hr
          rw [eD]; rintro ⟨q, hq, hs⟩
          rw [Finset.mem_singleton] at hq; subst hq
          simp [LinEqSat, hr, Finset.filter_singleton] at hs
        have hs := s2 F Pt H hF i j p p' q q' hp hp' hq hq' hcov hπ hin {C} {D} Finset.univ hdis
          (by rw [← Finset.insert_eq]; exact hm) (by rw [← Finset.insert_eq]; exact hit)
          ⟨C, by simp, fC p hv1⟩ ⟨C, by simp, fC q hv3⟩ ⟨D, by simp, fD p' hv2⟩ ⟨D, by simp, fD q' hv4⟩
        rw [← Finset.insert_eq, hc] at hs
        rw [List.length_cons]; omega
      · have hs := dm F Pt H hF hπ {C} {D} Finset.univ hdis
          (by rw [← Finset.insert_eq]; exact hm) (by rw [← Finset.insert_eq]; exact hit)
          ⟨C, by simp, (f, false), hfC, hf⟩ ⟨D, by simp, (f, true), hfD, hf⟩
        rw [← Finset.insert_eq, hc] at hs
        rw [List.length_cons]; omega
    · exact absurd e hin
  | @weak π C D hπ hC hw ih =>
    intro h
    by_cases hin : ∅ ∈ π
    · have := ih hin
      rw [List.length_cons]; omega
    rcases List.mem_cons.1 h with e | e
    · have hno : ∀ a, ¬ LinClauseSat a C := fun a h => nos a (e ▸ hw a h)
      have hit : Hit Pt Finset.univ ({C} : Finset (LinClause V)) := by
        intro k _
        obtain ⟨a, ha⟩ := hex k
        exact ⟨a, ha, C, by simp, hno a⟩
      obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.2 (show C ≠ ∅ by rintro rfl; exact hin hC)
      have hcard : q.1.card ≠ 1 := by
        intro h1
        obtain ⟨v, hv⟩ := Finset.card_eq_one.1 h1
        refine hno (fun _ => q.2) ⟨q, hq, ?_⟩
        unfold LinEqSat
        rw [hv, Finset.filter_singleton]
        cases q.2 <;> simp
      have := marked F Pt H hF hπ {C} Finset.univ (by simpa using hC) hit ⟨C, by simp, q, hq, hcard⟩
      rw [hc, Finset.card_singleton] at this
      rw [List.length_cons]; omega
    · exact absurd e hin

end gen

abbrev W := Fin 3 × Fin 2
def asg (m : ℕ) : W → Bool := fun v => m.testBit (2 * v.1.val + v.2.val)
def ptl : List (List ℕ) := [[24, 36], [18, 33], [6, 9], [37], [26], [25], [38], [22], [41]]
def pts (k : Fin 9) : List ℕ := ptl.getD k.val []
def Pt (k : Fin 9) (a : W → Bool) : Prop := ∃ m ∈ pts k, a = asg m

def satb (a : W → Bool) (C : LinClause W) : Bool :=
  decide (∃ q ∈ C, (Odd (q.1.filter (fun v => a v = true)).card ↔ q.2 = true))
theorem satb_sat {a : W → Bool} {C : LinClause W} (h : satb a C = true) : LinClauseSat a C := by
  unfold satb at h
  rw [decide_eq_true_eq] at h
  exact h

theorem factP : ∀ i : Fin 3, ∃ k0 : Fin 9, ∀ k, k ≠ k0 → ∀ m ∈ pts k,
    satb (asg m) (linOfClause (Finset.univ.image (fun j : Fin 2 => ((i, j), true)))) = true := by decide +kernel
theorem factH : ∀ (i i' : Fin 3) (j : Fin 2), i ≠ i' → ∃ k0 : Fin 9, ∀ k, k ≠ k0 → ∀ m ∈ pts k,
    satb (asg m) (linOfClause {((i, j), false), ((i', j), false)}) = true := by decide +kernel
set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem factV : ∀ v : W, ∃ i j : Fin 9, ∃ p ∈ pts i, ∃ p' ∈ pts i, ∃ q ∈ pts j, ∃ q' ∈ pts j, asg p v = true ∧ asg p' v = false ∧ asg q v = true ∧ asg q' v = false ∧
    ∀ (w : W) (s : Bool), asg p w = s ∨ asg q w = s ∨ asg p' w = s ∨ asg q' w = s := by decide +kernel
theorem factE : ∀ k : Fin 9, pts k ≠ [] := by decide +kernel

def FF : Set (LinClause W) := (fun C => linOfClause C) '' PHP 3 2

theorem HH : ∀ R ∈ FF, ∃ k0 : Fin 9, ∀ k, k ≠ k0 → ∀ a, Pt k a → LinClauseSat a R := by
  rintro R ⟨C, hC, rfl⟩
  rcases hC with ⟨i, rfl⟩ | ⟨i, i', j, hne, rfl⟩
  · obtain ⟨k0, h⟩ := factP i
    exact ⟨k0, fun k hk a ⟨m, hm, e⟩ => e ▸ satb_sat (h k hk m hm)⟩
  · obtain ⟨k0, h⟩ := factH i i' j hne
    exact ⟨k0, fun k hk a ⟨m, hm, e⟩ => e ▸ satb_sat (h k hk m hm)⟩

theorem hF1 : ∀ R ∈ FF, ∀ q ∈ R, q.1.card = 1 := by
  rintro R ⟨C, hC, rfl⟩ q hq
  simp only [linOfClause, Finset.mem_image] at hq
  obtain ⟨l, _, rfl⟩ := hq
  simp

theorem exP (k : Fin 9) : ∃ a, Pt k a := by
  obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ (factE k)
  exact ⟨_, m, hm, rfl⟩

theorem hVV (v : W) : ∃ i j, ∃ p p' q q' : W → Bool, Pt i p ∧ Pt i p' ∧ Pt j q ∧ Pt j q' ∧ p v = true ∧ p' v = false ∧ q v = true ∧ q' v = false ∧
      ∀ (w : W) (s : Bool), p w = s ∨ q w = s ∨ p' w = s ∨ q' w = s := by
  obtain ⟨i, j, p, h1, p', h2, q, h3, q', h4, h5, h6, h7, h8, h9⟩ := factV v
  exact ⟨i, j, asg p, asg p', asg q, asg q', ⟨p, h1, rfl⟩, ⟨p', h2, rfl⟩, ⟨q, h3, rfl⟩, ⟨q', h4, rfl⟩, h5, h6, h7, h8, h9⟩

end PEqualNP.Outside.L_pcx_169.SmallFloor

theorem PEqualNP.Outside.L_pcx_169.SmallFloor : ¬ (∃ π : List (PEqualNP.ProofComplexity.LinClause (Fin 3 × Fin 2)), PEqualNP.ProofComplexity.IsLinRefutation (PEqualNP.ProofComplexity.PHP 3 2) π ∧ π.length ≤ 18) := by
  rintro ⟨π, ⟨h1, h2⟩, h3⟩
  have := PEqualNP.Outside.L_pcx_169.SmallFloor.low2 PEqualNP.Outside.L_pcx_169.SmallFloor.FF PEqualNP.Outside.L_pcx_169.SmallFloor.Pt PEqualNP.Outside.L_pcx_169.SmallFloor.HH PEqualNP.Outside.L_pcx_169.SmallFloor.hF1 PEqualNP.Outside.L_pcx_169.SmallFloor.exP PEqualNP.Outside.L_pcx_169.SmallFloor.hVV h1 h2
  rw [Fintype.card_fin] at this
  omega

namespace PEqualNP.Outside.L_pcx_169.Sim

open PEqualNP.ProofComplexity

theorem linLit_injective {V : Type} :
    Function.Injective (fun l : Literal V => (({l.1} : Finset V), l.2)) := by
  rintro ⟨a, s⟩ ⟨b, t⟩ h
  simp only [Prod.mk.injEq, Finset.singleton_inj] at h
  exact Prod.ext h.1 h.2

theorem linOfClause_resolvent {V : Type} [DecidableEq V] {C D R : Clause V}
    (h : IsResolvent C D R) : IsLinResolvent (linOfClause D) (linOfClause C) (linOfClause R) := by
  obtain ⟨v, hC, hD, rfl⟩ := h
  refine ⟨{v}, Finset.mem_image.mpr ⟨(v, false), hD, rfl⟩,
    Finset.mem_image.mpr ⟨(v, true), hC, rfl⟩, ?_⟩
  unfold linOfClause
  rw [Finset.image_union, Finset.image_erase linLit_injective,
    Finset.image_erase linLit_injective, Finset.union_comm]

theorem lin_of_derivation {V : Type} [DecidableEq V] {F : Set (Clause V)} {π : List (Clause V)}
    (h : IsDerivation F π) :
    IsLinDerivation ((fun C => linOfClause C) '' F) (π.map linOfClause) := by
  induction h with
  | nil => exact IsLinDerivation.nil
  | ax _ hC ih => exact IsLinDerivation.ax ih ⟨_, hC, rfl⟩
  | res _ hC hD hR ih =>
    exact IsLinDerivation.res ih (List.mem_map_of_mem hD) (List.mem_map_of_mem hC)
      (linOfClause_resolvent hR)

end PEqualNP.Outside.L_pcx_169.Sim

namespace PEqualNP.Outside.L_pcx_169
open PEqualNP.ProofComplexity
theorem littleOrdinary (ρ : List (Clause UnitMinor.Small)) (h : IsRefutation (PHP 3 2) ρ) : 19 ≤ ρ.length := by
  by_contra short
  apply SmallFloor
  refine ⟨ρ.map linOfClause,⟨Sim.lin_of_derivation h.1,?_⟩,?_⟩
  · have m : linOfClause (∅ : Clause UnitMinor.Small) ∈ ρ.map linOfClause := List.mem_map_of_mem h.2
    simpa [linOfClause] using m
  · simpa only [List.length_map] using (show ρ.length ≤ 18 by omega)
theorem twoLower (π : List (Clause UnitMinor.Big)) (d : IsDerivation (PHP 5 4) π)
    (hu : ({(((0,0) : UnitMinor.Big),false),(((1,1) : UnitMinor.Big),false)} : Clause _)∈π) :
    31≤π.length := UnitLedger.unitCost d hu littleOrdinary
end PEqualNP.Outside.L_pcx_169
