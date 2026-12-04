import PEqualNP.Defs
-- Reuses the signed UnitMinor compiler kernel-checked in GuardRestrictionB.

namespace PEqualNP.Outside.L_pcx_151.Minor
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

end PEqualNP.Outside.L_pcx_151.Minor
namespace PEqualNP.Outside.L_pcx_151.Minor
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
end PEqualNP.Outside.L_pcx_151.Minor
namespace PEqualNP.Outside.L_pcx_151.Minor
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
end PEqualNP.Outside.L_pcx_151.Minor
namespace PEqualNP.Outside.L_pcx_151.Minor
open PEqualNP.ProofComplexity Finset
theorem listRaw {V : Type} [DecidableEq V] (F : Set (Clause V)) (s : List (Clause V))
    (ok : ∀c∈s,c∈F) : IsDerivation F s := by
  induction s with
  | nil => exact IsDerivation.nil
  | cons c s ih =>
    exact IsDerivation.ax (ih (fun d h=>ok d (List.mem_cons_of_mem c h))) (ok c List.mem_cons_self)
end PEqualNP.Outside.L_pcx_151.Minor
namespace PEqualNP.Outside.L_pcx_151.Minor
open PEqualNP.ProofComplexity Finset
def cellMap {m n} (r : Equiv.Perm (Fin m)) (h : Equiv.Perm (Fin n)) (x : Fin m×Fin n) := (r x.1,h x.2)
def signMap {A B : Type} (f:A→B) (lit:A×Bool) := (f lit.1,lit.2)
theorem permAx {m n} (r : Equiv.Perm (Fin m)) (h : Equiv.Perm (Fin n)) {C : Clause (Fin m×Fin n)}
    (ax:C∈PHP m n) : C.image (signMap (cellMap r h))∈PHP m n := by
  rcases ax with ⟨i,rfl⟩ | ⟨i,j,k,neq,rfl⟩
  · left
    refine ⟨r i,?_⟩
    rw [Finset.image_image]
    ext x
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨v,rfl⟩; exact ⟨h v,rfl⟩
    · rintro ⟨v,rfl⟩
      obtain ⟨u,hu⟩ := h.surjective v
      exact ⟨u,by simp [signMap,cellMap,hu]⟩
  · right
    refine ⟨r i,r j,h k,fun e=>neq (r.injective e),?_⟩
    simp [signMap,cellMap]
theorem bodyMove {A B U : Type} [DecidableEq U] [DecidableEq B] (g:A→U) (f:U→Option (B×Bool)) (C:Clause A) :
    body f (C.image (signMap g)) = body (fun x=>f (g x)) C := by
  classical
  ext l
  simp only [body,Finset.mem_biUnion,Finset.mem_image]
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,ok⟩; exact ⟨a,ha,ok⟩
  · rintro ⟨a,ha,ok⟩; exact ⟨_,⟨a,ha,rfl⟩,ok⟩
def Admissible {m n s t} (pin : (Fin m×Fin n)→Bool) (f:(Fin m×Fin n)→Option ((Fin s×Fin t)×Bool)) : Prop :=
  ∀ C∈PHP m n, Good pin f C → body f C ∈ PHP s t
theorem transport {m n s t} {pin f} (ok:@Admissible m n s t pin f)
    (r : Equiv.Perm (Fin m)) (h : Equiv.Perm (Fin n)) :
    Admissible (fun x=>pin (cellMap r h x)) (fun x=>f (cellMap r h x)) := by
  intro C hc good
  let g := cellMap r h
  have move := bodyMove g f C
  have clean : Good pin f (C.image (signMap g)) := by
    refine ⟨?_,?_⟩
    · rintro z hz
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hz
      exact good.1 l hl
    · rw [move]; exact good.2
  rw [←move];exact ok _ (permAx r h hc) clean
def portMap (a b : Nat) (sel : Bool) (x : Fin (a+2) × Fin (b+2)) : Option ((Fin (a+1)×Fin (b+1))×Bool) :=
  if x.1.val=a+1 then
    if sel && decide (x.2.val=0 ∨ x.2.val=b+1) then some ((0,0),decide (x.2.val=0)) else none
  else if x.2.val=b+1 then (if sel && decide (x.1.val=0) then some ((0,0),true) else none)
  else if sel && decide (x.1.val=0 ∧ x.2.val=0) then none
  else some ((⟨x.1.val%(a+1),Nat.mod_lt _ (by omega)⟩,⟨x.2.val%(b+1),Nat.mod_lt _ (by omega)⟩),true)
def portBit (a b:Nat) (sel:Bool) (x:Fin (a+2)×Fin (b+2)) :=
  !(!sel && decide (x.1.val=a+1 ∧ x.2.val=b+1))
def PaidRaw (a b:Nat) (sel:Bool) :=
  ((raw (a+2) (b+2)).filter (fun C=>paid (portBit a b sel) (portMap a b sel) C=true)).image (body (portMap a b sel))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
theorem bigData : ∀sel:Bool, PaidRaw 3 2 sel = raw 4 3 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
theorem smallData : ∀sel:Bool, PaidRaw 2 1 sel = raw 3 2 := by decide +kernel
theorem canonical {a b} {sel:Bool} (data:PaidRaw a b sel=raw (a+1) (b+1)) :
    Admissible (portBit a b sel) (portMap a b sel) := by
  intro C hc good
  have fee0 : paid (portBit a b sel) (portMap a b sel) C=true := by
    simpa [paid,Good,flip] using good
  apply raw_spec.mp
  rw [←data]
  exact Finset.mem_image.mpr ⟨C,Finset.mem_filter.mpr ⟨raw_spec.mpr hc,fee0⟩,rfl⟩
theorem runPort {a b} {t : List (Clause (Fin (a+2)×Fin (b+2)))} {marks}
    (H:History (PHP (a+2) (b+2)) t marks) (hu:∅∈t)
    (sel:Bool) (data:PaidRaw a b sel=raw (a+1) (b+1))
    (r : Equiv.Perm (Fin (a+2))) (h : Equiv.Perm (Fin (b+2))) :
    ∃ ρ : List (Clause (Fin (a+1)×Fin (b+1))), IsRefutation (PHP (a+1) (b+1)) ρ ∧
       ρ.length ≤ (raw (a+1) (b+1)).card+
         (marks.map (fee (fun x=>portBit a b sel (cellMap r h x)) (fun x=>portMap a b sel (cellMap r h x)))).sum := by
  classical
  let f := fun x=>portMap a b sel (cellMap r h x)
  let pin := fun x=>portBit a b sel (cellMap r h x)
  let seed := (raw (a+1) (b+1)).toList
  have start : IsDerivation (PHP (a+1) (b+1)) seed := listRaw _ _ (fun c m=>raw_spec.mp (Finset.mem_toList.mp m))
  have ok : Admissible pin f := transport (canonical data) r h
  have ax : ∀c∈PHP (a+2) (b+2), Covers pin f seed c := by
    intro c hc good;exact ⟨_,Finset.mem_toList.mpr (raw_spec.mpr (ok c hc good)),fun _ x=>x⟩
  obtain ⟨s,hs,sz,_,rep⟩ := compiler pin f seed start ax H
  have clean : Good pin f ∅ := by simp [Good,body]
  obtain ⟨d,hd,le⟩ := rep ∅ hu clean
  have eq : d=∅ := Finset.subset_empty.mp (by simpa [body] using le)
  exact ⟨s,⟨hs,eq ▸ hd⟩,by simpa [seed,pin,f] using sz⟩
theorem corpusTransfer {π : List (Clause (Fin 5 × Fin 4))} (h : IsRefutation (PHP 5 4) π) :
    ∃ms, History (PHP 5 4) π ms ∧ ∀ (sel:Bool) (r:Equiv.Perm (Fin 5)) (c:Equiv.Perm (Fin 4)),
      ∃ρ, IsRefutation (PHP 4 3) ρ ∧ ρ.length ≤ 22+
        (ms.map (fee (fun x=>portBit 3 2 sel (cellMap r c x)) (fun x=>portMap 3 2 sel (cellMap r c x)))).sum := by
  obtain ⟨ms,H⟩ := mark h.1
  refine ⟨ms,H,fun sel r c => ?_⟩
  have card : (raw 4 3).card=22 := by decide +kernel
  simpa [card] using runPort H h.2 sel (bigData sel) r c
end PEqualNP.Outside.L_pcx_151.Minor
