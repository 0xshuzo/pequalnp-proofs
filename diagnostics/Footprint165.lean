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
def hits (i : Fin 45) (c : C) : Bool := c.toList.any fun l=>decide (board i l.1=l.2)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem witnesses45 :
    (∀i:Fin 45,∀c∈raw 5 4,c≠keyClause i → hits i c=true) ∧
    (∀i j:Fin 45,keyClause i=keyClause j → i=j) := by decide +kernel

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
      have yes := witnesses45.1 i _ (raw_spec.mpr (src _ hb)) diff
      obtain ⟨l,hl,val⟩:=List.any_eq_true.mp yes
      exact ⟨l,Finset.mem_toList.mp hl,of_decide_eq_true val⟩
    obtain ⟨l,hl,_⟩:=cov (board i) ok _ fin
    exact Finset.notMem_empty l hl
  let f (i : Fin 45) : ↥U := ⟨keyClause i,required i⟩
  have inj : Function.Injective f := fun i j e=>witnesses45.2 i j (congrArg Subtype.val e)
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
