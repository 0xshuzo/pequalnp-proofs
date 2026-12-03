import PEqualNP.Defs
namespace PEqualNP.Outside.UnitProjection165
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

end PEqualNP.Outside.UnitProjection165
namespace PEqualNP.Outside.UnitProjection165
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
end PEqualNP.Outside.UnitProjection165
namespace PEqualNP.Outside.UnitProjection165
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
end PEqualNP.Outside.UnitProjection165
namespace PEqualNP.Outside.UnitProjection165
open PEqualNP.ProofComplexity Finset
theorem listRaw {V : Type} [DecidableEq V] (F : Set (Clause V)) (s : List (Clause V))
    (ok : ∀c∈s,c∈F) : IsDerivation F s := by
  induction s with
  | nil => exact IsDerivation.nil
  | cons c s ih =>
    exact IsDerivation.ax (ih (fun d h=>ok d (List.mem_cons_of_mem c h))) (ok c List.mem_cons_self)

end PEqualNP.Outside.UnitProjection165
namespace PEqualNP.Outside.UnitProjection165
open PEqualNP.ProofComplexity Finset
abbrev Pin := Fin 5 × Fin 4
abbrev Minor := Fin 4 × Fin 3
def fixed (u z : Pin) : Bool := decide (z≠u)
def bodyMap (u z : Pin) : Option (Minor×Bool) :=
  if z.1=u.1 ∨ z.2=u.2 then none else
    some ((⟨(z.1.val-(if u.1<z.1 then 1 else 0))%4,Nat.mod_lt _ (by decide)⟩,
      ⟨(z.2.val-(if u.2<z.2 then 1 else 0))%3,Nat.mod_lt _ (by decide)⟩),true)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem images : ∀u:Pin, ((raw 5 4).filter (fun c=>paid (fixed u) (bodyMap u) c)).image
    (body (bodyMap u))=raw 4 3 := by decide +kernel

theorem minorInputs : (raw 4 3).card=22 := by decide +kernel

theorem thirty (minorLower : ∀{p : List (Clause (Fin 4 × Fin 3))},IsRefutation (PHP 4 3) p → 52≤p.length) {π : List (Clause Pin)} {marks : List (Mark Pin)}
    (hπ : History (PHP 5 4) π marks) (fin : ∅∈π) (u : Pin) :
    30≤(marks.map (fee (fixed u) (bodyMap u))).sum := by
  classical
  let seed := (raw 4 3).toList
  have seeds : IsDerivation (PHP 4 3) seed := listRaw _ _
    (fun c m=>raw_spec.mp (Finset.mem_toList.mp m))
  have axs : ∀c∈PHP 5 4, Covers (fixed u) (bodyMap u) seed c := by
    intro c hc gc
    have paid' : paid (fixed u) (bodyMap u) c=true := by simpa [paid,Good,flip] using gc
    have h : body (bodyMap u) c∈((raw 5 4).filter
        (fun q => paid (fixed u) (bodyMap u) q)).image (body (bodyMap u)) :=
      mem_image.mpr ⟨c,mem_filter.mpr ⟨raw_spec.mpr hc,paid'⟩,rfl⟩
    rw [images u] at h
    exact ⟨_,Finset.mem_toList.mpr h,fun _ m=>m⟩
  obtain ⟨s,hs,size,_,rep⟩ := compiler (fixed u) (bodyMap u) seed seeds axs hπ
  obtain ⟨z,hz,sub⟩ := rep ∅ fin (by simp [Good,body])
  have ez : z=∅ := Finset.subset_empty.mp (by simpa [body] using sub)
  have bound := minorLower ⟨hs,ez ▸ hz⟩
  have sl : seed.length=22 := by simp [seed,minorInputs]
  omega

noncomputable def weight (r : Mark Pin) := ∑u:Pin, fee (fixed u) (bodyMap u) r

theorem addWeights (marks : List (Mark Pin)) :
    (marks.map weight).sum=∑u:Pin,(marks.map (fee (fixed u) (bodyMap u))).sum := by
  induction marks with
  | nil => simp
  | cons r marks ih => simp only [List.map_cons,List.sum_cons,ih,Finset.sum_add_distrib,weight]

theorem sixHundred (minorLower : ∀{p : List (Clause (Fin 4 × Fin 3))},IsRefutation (PHP 4 3) p → 52≤p.length) {π : List (Clause Pin)} (ref : IsRefutation (PHP 5 4) π) :
    ∃ ms, History (PHP 5 4) π ms ∧ (∀u:Pin,30≤(ms.map (fee (fixed u) (bodyMap u))).sum) ∧
      600≤(ms.map weight).sum := by
  obtain ⟨ms,h⟩ := mark ref.1
  have all := thirty minorLower h ref.2
  refine ⟨ms,h,all,?_⟩
  rw [addWeights]
  calc 600=∑_u:Pin,(30:Nat) := by decide +kernel
       _ ≤ _ := Finset.sum_le_sum (fun u _=>all u)

theorem chartBound (r : Mark Pin) : weight r≤12 := by
  classical
  let slots := fun u : Pin => if r.1.1≠u.1 ∧ r.1.2≠u.2 then 1 else (0:Nat)
  have per (u : Pin) : fee (fixed u) (bodyMap u) r ≤ slots u := by
    by_cases h : r.1.1=u.1 ∨ r.1.2=u.2
    · simp only [fee,bodyMap,if_pos h,Option.isSome_none,Bool.false_eq_true,false_and,if_false]
      exact Nat.zero_le _
    · push Not at h
      simp [slots,h,fee]
      split <;> decide
  have card : ∀w : Pin,(∑u:Pin,(if w.1≠u.1 ∧ w.2≠u.2 then 1 else (0:Nat)))=12 := by decide +kernel
  exact (Finset.sum_le_sum (fun u _=>per u)).trans_eq (card r.1)

end PEqualNP.Outside.UnitProjection165


namespace PEqualNP.Outside.UnitProjection165
open PEqualNP.ProofComplexity Finset
abbrev V := Fin 5 × Fin 4
abbrev C := Clause V
abbrev row (i : Fin 5) := pigeon 5 4 i
abbrev pair (i j : Fin 5) (h : Fin 4) := collision 5 4 i j h

def keyClause (i : Fin 45) : C := ![row 0, row 1, row 2, row 3, row 4, pair 0 1 0, pair 0 1 1, pair 0 1 2, pair 0 1 3, pair 0 2 0, pair 0 2 1, pair 0 2 2, pair 0 2 3, pair 0 3 0, pair 0 3 1, pair 0 3 2, pair 0 3 3, pair 0 4 0, pair 0 4 1, pair 0 4 2, pair 0 4 3, pair 1 2 0, pair 1 2 1, pair 1 2 2, pair 1 2 3, pair 1 3 0, pair 1 3 1, pair 1 3 2, pair 1 3 3, pair 1 4 0, pair 1 4 1, pair 1 4 2, pair 1 4 3, pair 2 3 0, pair 2 3 1, pair 2 3 2, pair 2 3 3, pair 2 4 0, pair 2 4 1, pair 2 4 2, pair 2 4 3, pair 3 4 0, pair 3 4 1, pair 3 4 2, pair 3 4 3] i
def rawWord (i : Fin 45) : Nat := ![541200, 541185, 540705, 525345, 33825, 541201, 540962, 532804, 270728, 540961, 541202, 533524, 272408, 529441, 533522, 541204, 295448, 99361, 164882, 295444, 541208, 540946, 541217, 533569, 272513, 529426, 533537, 541249, 295553, 99346, 164897, 295489, 541313, 528706, 533057, 541729, 296993, 98626, 164417, 295969, 542753, 71746, 141377, 280609, 558113] i


def board (i : Fin 45) (v : V) : Bool := (rawWord i).testBit (4*v.1.val+v.2.val)
abbrev L := Literal V
def Sat (u : L → Bool) (c : C) := ∃l∈c,u l=true
instance (u : L → Bool) (c : C) : Decidable (Sat u c) :=
  inferInstanceAs (Decidable (∃l∈c,u l=true))

def truth (i : Fin 45) (l : L) := decide (l.2=(rawWord i).testBit (4*l.1.1.val+l.1.2.val))

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem critical :
    (∀ i r,row r ≠ keyClause i → Sat (truth i) (row r)) ∧
    (∀ i a b h,a ≠ b → pair a b h ≠ keyClause i → Sat (truth i) (pair a b h)) ∧
    (∀ i j,keyClause i=keyClause j → i=j) := by decide +kernel

theorem satResolve {a : V → Bool} {P N R : C} {v : V}
    (hR : R = P.erase (v, true) ∪ N.erase (v, false))
    (hP : ClauseSat a P) (hN : ClauseSat a N) : ClauseSat a R := by
  obtain ⟨p, hp, hpa⟩ := hP
  by_cases h : p = (v, true)
  · subst p
    obtain ⟨n, hn, hna⟩ := hN
    have hn' : n ≠ (v, false) := by
      intro e
      subst n
      change a v = false at hna
      change a v = true at hpa
      simp [hpa] at hna
    refine ⟨n, ?_, hna⟩
    rw [hR]
    exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hn', hn⟩)
  · refine ⟨p, ?_, hpa⟩
    rw [hR]
    exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h, hp⟩)



theorem footprint {π ms} (hist : History (PHP 5 4) π ms) :
    ∃U : Finset C,U.card+ms.length≤π.length ∧ (∀b∈U,b∈PHP 5 4) ∧
      ∀a:V→Bool,(∀b∈U,ClauseSat a b) → ∀c∈π,ClauseSat a c := by
  classical
  induction hist with
  | nil => exact ⟨∅,by simp,by simp,by simp⟩
  | @ax t ms c hist hc ih =>
    obtain ⟨U,sz,sound,cov⟩:=ih
    refine ⟨insert c U,?_,?_,?_⟩
    · have ins := Finset.card_insert_le c U
      simp only [List.length_cons]; omega
    · intro b hb
      rcases mem_insert.mp hb with rfl|h
      · exact hc
      · exact sound _ h
    · intro a ok b hb
      rcases List.mem_cons.mp hb with rfl|h
      · exact ok _ (mem_insert_self _ _)
      · exact cov _ (fun x hx=>ok _ (mem_insert_of_mem hx)) _ h
  | @res t ms p n w hist mp mn _ _ ih =>
    obtain ⟨U,sz,sound,cov⟩:=ih
    refine ⟨U,by simp only [List.length_cons]; omega,sound,?_⟩
    intro a ok c hc
    rcases List.mem_cons.mp hc with rfl|h
    · exact satResolve rfl (cov _ ok _ mp) (cov _ ok _ mn)
    · exact cov _ ok _ h

theorem markBudget {π ms} (hist : History (PHP 5 4) π ms) (fin : ∅∈π) :
    45+ms.length≤π.length := by
  classical
  obtain ⟨U,sz,src,cov⟩:=footprint hist
  have required (i : Fin 45) : keyClause i∈U := by
    by_contra no
    have ok (b : C) (hb : b∈U) : ClauseSat (board i) b := by
      have diff : b≠keyClause i := fun eq=>no (eq ▸ hb)
      have yes : Sat (truth i) b := by
        rcases src _ hb with ⟨r,rfl⟩|⟨p,q,h,ne,rfl⟩
        · exact critical.1 i r diff
        · exact critical.2.1 i p q h ne diff
      obtain ⟨l,hl,hv⟩:=yes
      refine ⟨l,hl,?_⟩
      change board i l.1=l.2
      exact (of_decide_eq_true hv).symm
    obtain ⟨l,hl,_⟩:=cov (board i) ok _ fin
    exact Finset.notMem_empty l hl
  let f (i : Fin 45) : ↥U := ⟨keyClause i,required i⟩
  have inj : Function.Injective f := fun i j e=>critical.2.2 i j (congrArg Subtype.val e)
  have card : 45 ≤ U.card := by
    simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective f inj
  omega

theorem thresholdCount {X : Type} (W : X→Nat) (cap : ∀x,W x≤12) (l : List X) :
    (l.map W).sum≤6*l.length+6*(l.filter (fun x=>decide (7≤W x))).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have bound := cap x
    by_cases h : 7≤W x
    · simp [h,List.filter_cons]
      omega
    · simp [h,List.filter_cons]
      omega

end PEqualNP.Outside.UnitProjection165
namespace PEqualNP.Outside.UnitProjection165
open PEqualNP.ProofComplexity Finset
def intact (z u : Pin) := z.1 ≠ u.1 ∧ z.2 ≠ u.2
instance (z u : Pin) : Decidable (intact z u) := inferInstanceAs (Decidable (_∧_))
def slots (w : Pin) (avoid : List Pin) : Nat :=
  ∑u:Pin, (if intact w u ∧ ∀x∈avoid,x=u ∨ intact x u then 1 else 0)

theorem survives (r : Mark Pin) (xs : List Pin)
    (mem : ∀x∈xs,(x,false)∈r.2) : weight r≤slots r.1 xs := by
  classical
  apply Finset.sum_le_sum
  intro u _
  by_cases yes : (bodyMap u r.1).isSome=true ∧ Good (fixed u) (bodyMap u) r.2
  · have hp : intact r.1 u := by
      by_contra no
      have eq : r.1.1=u.1 ∨ r.1.2=u.2 := by
        by_cases h : r.1.1=u.1
        · exact Or.inl h
        · exact Or.inr (Classical.byContradiction (fun ne=>no ⟨h,ne⟩))
      have bad := yes.1
      simp [bodyMap,eq] at bad
    have others (x) (hx : x∈xs) : x=u ∨ intact x u := by
      by_cases same : x=u
      · exact Or.inl same
      right
      by_contra no
      have eq : x.1=u.1 ∨ x.2=u.2 := by
        by_cases h : x.1=u.1
        · exact Or.inl h
        · exact Or.inr (Classical.byContradiction (fun ne=>no ⟨h,ne⟩))
      have val := yes.2.1 (x,false) (mem _ hx) (by simp [bodyMap,eq])
      simp [fixed,same] at val
    simp only [fee,if_pos yes,if_pos (And.intro hp others),Nat.le_refl]
  · simp [fee,yes]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem n0 : ∀w:Pin,slots w []=12 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem n1 : ∀w x:Pin,x≠w → slots w [x]≤9 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
theorem n2 : ∀w x y:Pin,x≠w → y≠w → x≠y → slots w [x,y]≤6 := by decide +kernel

theorem noNegative (r : Mark Pin) : weight r≤12 :=
  (survives r [] (by simp)).trans_eq (n0 r.1)
theorem oneNegative (r : Mark Pin) (x : Pin) (hx : x≠r.1) (mem : (x,false)∈r.2) :
    weight r≤9 := (survives r [x] (by simpa using mem)).trans (n1 r.1 x hx)
theorem twoNegative (r : Mark Pin) (x y : Pin) (hx : x≠r.1) (hy : y≠r.1)
    (diff : x≠y) (mx : (x,false)∈r.2) (my : (y,false)∈r.2) :
    weight r≤6 := by
  apply (survives r [x,y] ?_).trans (n2 r.1 x y hx hy diff)
  intro z hz
  rcases (by simpa using hz : z=x ∨ z=y) with rfl|rfl
  · exact mx
  · exact my
end PEqualNP.Outside.UnitProjection165

namespace PEqualNP.Outside.UnitProjection165
open PEqualNP.ProofComplexity Finset

noncomputable def lowNegative (r : Mark Pin) : Bool := by
  classical
  exact decide (¬∃x y:Pin,x≠r.1 ∧ y≠r.1 ∧ x≠y ∧ (x,false)∈r.2 ∧ (y,false)∈r.2)

theorem sparseCount (l : List (Mark Pin)) :
    (l.map weight).sum≤6*l.length+6*(l.filter lowNegative).length := by
  classical
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases h : lowNegative x=true
    · have cap := noNegative x
      simp [h]
      omega
    · have pair : ∃p q:Pin,p≠x.1 ∧ q≠x.1 ∧ p≠q ∧ (p,false)∈x.2 ∧ (q,false)∈x.2 := by
        by_contra none
        apply h
        unfold lowNegative
        exact decide_eq_true none
      obtain ⟨p,q,hp,hq,d,ap,aq⟩:=pair
      have cap := twoNegative x p q hp hq d ap aq
      simp [h]
      omega

theorem sixteen (minorLower : ∀{p : List (Clause (Fin 4 × Fin 3))},IsRefutation (PHP 4 3) p → 52≤p.length) {π : List (Clause Pin)} (ref : IsRefutation (PHP 5 4) π)
    (short : π.length≤129) :
    ∃ms,History (PHP 5 4) π ms ∧ ms.length≤84 ∧ 16≤(ms.filter lowNegative).length := by
  obtain ⟨ms,his,_,sum⟩:=sixHundred minorLower ref
  have budget := markBudget his ref.2
  have sparse := sparseCount ms
  exact ⟨ms,his,by omega,by omega⟩

end PEqualNP.Outside.UnitProjection165
