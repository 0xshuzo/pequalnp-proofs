import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_166.CrossQuery
open PEqualNP.ProofComplexity

variable {V : Type} [DecidableEq V] {F : Set (Clause V)}

def fails (s : V → Bool) (C : Clause V) := ∀ l ∈ C, s l.1 ≠ l.2

structure Book (V : Type) [DecidableEq V] (F : Set (Clause V)) where
  term : Nat → Clause V
  leaf : Set Nat
  pivot : Nat → V
  left : Nat → Nat
  right : Nat → Nat
  axiomAt : ∀ i ∈ leaf, term i ∈ F
  leftLt : ∀ i ∉ leaf, left i < i
  rightLt : ∀ i ∉ leaf, right i < i
  stepAt : ∀ i ∉ leaf, term i =
    (term (left i)).erase (pivot i,true) ∪ (term (right i)).erase (pivot i,false)

theorem leftFails (B : Book V F) {i : Nat} (h : i ∉ B.leaf)
    {s : V → Bool} (bad : fails s (B.term i)) (sel : s (B.pivot i) = false) :
    fails s (B.term (B.left i)) := by
  intro l mem
  by_cases e : l = (B.pivot i,true)
  · subst l
    simpa using sel
  · apply bad
    rw [B.stepAt i h]
    exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e,mem⟩)

theorem rightFails (B : Book V F) {i : Nat} (h : i ∉ B.leaf)
    {s : V → Bool} (bad : fails s (B.term i)) (sel : s (B.pivot i) = true) :
    fails s (B.term (B.right i)) := by
  intro l mem
  by_cases e : l = (B.pivot i,false)
  · subst l
    simpa using sel
  · apply bad
    rw [B.stepAt i h]
    exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨e,mem⟩)

end PEqualNP.Outside.L_pcx_166.CrossQuery

namespace PEqualNP.Outside.L_pcx_166.PositiveGate
open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_166.CrossQuery
variable {V : Type} [DecidableEq V] {F : Set (Clause V)}

def fence (x : V) (K : V → Prop) (C : Clause V) : Prop :=
  ∀ l ∈ C, l=(x,false) ∨ l.2=true ∧ K l.1

def positive (K : V → Prop) (C : Clause V) : Prop :=
  ∀ l ∈ C, l.2=true ∧ K l.1

theorem cross (B : Book V F) (x : V) (K : V → Prop)
    (raw : ∀ c∈F, (x,false)∈c → ¬fence x K c)
    (i : Nat) (start : fence x K (B.term i)) :
    (∃ j ≤ i, positive K (B.term j)) ∨
    (∃ j ≤ i, j∉B.leaf ∧ (x,false)∈B.term j ∧ fence x K (B.term j) ∧ ¬K (B.pivot j)) := by
  classical
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases mark : (x,false) ∈ B.term i
    · by_cases leaf : i∈B.leaf
      · exact False.elim (raw _ (B.axiomAt i leaf) mark start)
      by_cases inside : K (B.pivot i)
      · have parent : fence x K (B.term (B.left i)) := by
          intro l hl
          by_cases eq : l=(B.pivot i,true)
          · subst l
            exact Or.inr ⟨rfl,inside⟩
          · apply start
            rw [B.stepAt i leaf]
            exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq,hl⟩)
        have lt := B.leftLt i leaf
        rcases ih _ lt parent with ⟨j,hj,h⟩|⟨j,hj,h⟩
        · exact Or.inl ⟨j,hj.trans (Nat.le_of_lt lt),h⟩
        · exact Or.inr ⟨j,hj.trans (Nat.le_of_lt lt),h⟩
      · exact Or.inr ⟨i,le_rfl,leaf,mark,start,inside⟩
    · left
      refine ⟨i,le_rfl,?_⟩
      intro l m
      rcases start l m with eq|h
      · subst l
        exact False.elim (mark m)
      · exact h

abbrev Cell := Fin 5 × Fin 4

theorem rawGate (x : Cell) (K : Cell → Prop) (C : Clause Cell) (raw : C ∈ PHP 5 4)
    (contains : (x,false)∈C) : ¬ fence x K C := by
  rcases raw with ⟨p,rfl⟩|⟨p,q,h,ne,rfl⟩
  · obtain ⟨j,_,eq⟩ := Finset.mem_image.mp contains
    cases eq
  · intro f
    have a := f ((p,h),false) (by simp)
    have b := f ((q,h),false) (by simp)
    have ae : (((p,h) : Cell),false)=(x,false) := a.elim id (fun z=>by cases z.1)
    have be : (((q,h) : Cell),false)=(x,false) := b.elim id (fun z=>by cases z.1)
    exact ne (congrArg (fun l : Cell × Bool=>l.1.1) (ae.trans be.symm))

theorem unitGate (B : Book Cell (PHP 5 4)) (x : Cell) (K : Cell → Prop) (i : Nat)
    (unit : B.term i={(x,false)}) :
    (∃ j ≤ i, positive K (B.term j)) ∨
    (∃ j ≤ i, j∉B.leaf ∧ (x,false)∈B.term j ∧ fence x K (B.term j) ∧ ¬K (B.pivot j)) := by
  apply cross B x K (rawGate x K) i
  intro l m
  exact Or.inl (Finset.mem_singleton.mp (unit ▸ m))


theorem seek (B : Book V F) (x : V) (K : V → Prop)
    (raw : ∀ c∈F, ¬fence x K c) (i : Nat) (start : fence x K (B.term i)) :
    ∃ j ≤ i, j∉B.leaf ∧ fence x K (B.term j) ∧ ¬K (B.pivot j) := by
  classical
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases leaf : i∈B.leaf
    · exact False.elim (raw _ (B.axiomAt i leaf) start)
    by_cases inside : K (B.pivot i)
    · have lt := B.leftLt i leaf
      obtain ⟨j,hj,rest⟩ := ih _ lt (by
        intro l hl
        by_cases eq : l=(B.pivot i,true)
        · subst l
          exact Or.inr ⟨rfl,inside⟩
        · apply start
          rw [B.stepAt i leaf]
          exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq,hl⟩))
      exact ⟨j,hj.trans (Nat.le_of_lt lt),rest⟩
    · exact ⟨i,le_rfl,leaf,start,inside⟩

theorem trap (B : Book V F) (x : V) (s : V→Bool)
    (raw : ∀ C∈F, fails s C → (x,true)∈C) (i : Nat)
    (early : ∀ j ≤ i, j∉B.leaf → B.pivot j≠x)
    (bad : fails s (B.term i)) : (x,true)∈B.term i := by
  classical
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases leaf : i∈B.leaf
    · exact raw _ (B.axiomAt i leaf) bad
    have ne := early i le_rfl leaf
    cases sel : s (B.pivot i) with
    | false =>
      have lt := B.leftLt i leaf
      have mem := ih _ lt (fun j hj => early j (hj.trans (Nat.le_of_lt lt))) (leftFails B leaf bad sel)
      rw [B.stepAt i leaf]
      apply Finset.mem_union_left
      exact Finset.mem_erase.mpr ⟨fun e=>ne (congrArg Prod.fst e).symm,mem⟩
    | true =>
      have lt := B.rightLt i leaf
      have mem := ih _ lt (fun j hj => early j (hj.trans (Nat.le_of_lt lt))) (rightFails B leaf bad sel)
      rw [B.stepAt i leaf]
      exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨by simp,mem⟩)

abbrev H := Fin 4
def key (h : H) : Cell := (0,h)
def col (r h : H) : Cell := (r.succ,h)
def allow (h : H) (u v : Cell) (w : Cell) : Prop :=
  (w.1≠0 ∧ w.2=h) ∨ w=u ∨ w=v
def masks : Array Nat := #[541200,295440,533520,164880,272400,149520,540960,295200,529440,99360,268320,84000,532800,164160,528960,98880,137280,75840,270720,147840,266880,82560,136320,74880]

def board (k : Fin 24) (w : Cell) : Bool :=
  (masks[k.val]?.getD 0).testBit (4*w.1.val+w.2.val)

set_option maxRecDepth 10000 in
theorem axrows : ∀ (k : Fin 24) (p : Fin 5), p≠0 → ∃h : H,board k (p,h)=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem axcols : ∀ (k : Fin 24) (p q : Fin 5) (h : H), p≠q →
    board k (p,h)=false ∨ board k (q,h)=false := by decide +kernel

theorem blocker (k : Fin 24) (h : H) (C : Clause Cell) (src : C∈PHP 5 4)
    (bad : fails (board k) C) : (key h,true)∈C := by
  rcases src with ⟨p,rfl⟩|⟨p,q,t,ne,rfl⟩
  · by_cases eq : p=0
    · subst p
      exact Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩
    · obtain ⟨j,jh⟩ := axrows k p eq
      exact False.elim (bad ((p,j),true) (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩) jh)
  · rcases axcols k p q t ne with a|a
    · exact False.elim (bad ((p,t),false) (by simp) a)
    · exact False.elim (bad ((q,t),false) (by simp) a)

def off (h : H) (r : Fin 5) (u v : Cell) : Bool :=
  (List.finRange 4).any (fun j => ((r,j) != u) && ((r,j) != v) && (j != h))

theorem offExists : ∀ h r u v, off h r u v=true := by decide +kernel

theorem noRaw (h : H) (u v : Cell) (C : Clause Cell) (src : C∈PHP 5 4) :
    ¬fence (key h) (allow h u v) C := by
  rcases src with ⟨p,rfl⟩|⟨p,q,t,ne,rfl⟩
  · intro f
    have z := offExists h p u v
    obtain ⟨j,_,ok⟩ := List.any_eq_true.mp z
    simp only [Bool.and_eq_true,bne_iff_ne] at ok
    have hh := f ((p,j),true) (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    rcases hh with e|⟨_,a⟩
    · cases e
    · rcases a with ⟨_,a⟩|a|a
      · exact ok.2 a
      · exact ok.1.1 a
      · exact ok.1.2 a
  · intro f
    have a := f ((p,t),false) (by simp)
    have b := f ((q,t),false) (by simp)
    have ae : (((p,t) : Cell),false)=(key h,false) := a.elim id (fun z=>by cases z.1)
    have be : (((q,t) : Cell),false)=(key h,false) := b.elim id (fun z=>by cases z.1)
    exact ne (congrArg (fun l : Cell × Bool=>l.1.1) (ae.trans be.symm))

def isolates (k : Fin 24) (r h : H) (u v : Cell) : Bool :=
  ((u == col r h) || !board k u) && ((v == col r h) || !board k v) &&
  ((List.finRange 5).all (fun i => ((i,h) == col r h) || !board k (i,h)))
def test (r h : H) (u v : Cell) : Bool :=
  (List.finRange 24).any (fun k => isolates k r h u v)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 600000 in
theorem iso00 : ∀ u v, test 0 0 u v=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 600000 in
theorem iso01 : ∀ u v, test 0 1 u v=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 600000 in
theorem iso02 : ∀ u v, test 0 2 u v=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 600000 in
theorem iso03 : ∀ u v, test 0 3 u v=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 600000 in
theorem iso10 : ∀ u v, test 1 0 u v=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 600000 in
theorem iso11 : ∀ u v, test 1 1 u v=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 600000 in
theorem iso12 : ∀ u v, test 1 2 u v=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 600000 in
theorem iso13 : ∀ u v, test 1 3 u v=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 600000 in
theorem iso20 : ∀ u v, test 2 0 u v=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 600000 in
theorem iso21 : ∀ u v, test 2 1 u v=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 600000 in
theorem iso22 : ∀ u v, test 2 2 u v=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 600000 in
theorem iso23 : ∀ u v, test 2 3 u v=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 600000 in
theorem iso30 : ∀ u v, test 3 0 u v=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 600000 in
theorem iso31 : ∀ u v, test 3 1 u v=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 600000 in
theorem iso32 : ∀ u v, test 3 2 u v=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 600000 in
theorem iso33 : ∀ u v, test 3 3 u v=true := by decide +kernel
theorem checked (r h : H) : ∀u v, test r h u v=true := by
  fin_cases r <;> fin_cases h
  · exact iso00
  · exact iso01
  · exact iso02
  · exact iso03
  · exact iso10
  · exact iso11
  · exact iso12
  · exact iso13
  · exact iso20
  · exact iso21
  · exact iso22
  · exact iso23
  · exact iso30
  · exact iso31
  · exact iso32
  · exact iso33

theorem privateOrColumn (B : Book Cell (PHP 5 4)) (h : H) (i : Nat)
    (unit : B.term i={(key h,false)}) (early : ∀ j ≤ i,j∉B.leaf → B.pivot j≠key h)
    (u v : Cell) (nu : u≠key h) (nv : v≠key h) :
    ∃ j ≤ i, j∉B.leaf ∧ ¬ allow h u v (B.pivot j) ∧ fence (key h) (allow h u v) (B.term j) ∧
      ((key h,false)∈B.term j ∨ ∀r : H, (col r h,true)∈B.term j) := by
  classical
  obtain ⟨j,hj,branch,allowed,away⟩ := seek B (key h) (allow h u v) (noRaw h u v) i (by
    intro l m; exact Or.inl (Finset.mem_singleton.mp (unit ▸ m)))
  refine ⟨j,hj,branch,away,allowed,?_⟩
  by_cases mark : (key h,false)∈B.term j
  · exact Or.inl mark
  right
  intro r
  obtain ⟨k,_,kiso⟩ := List.any_eq_true.mp (checked r h u v)
  unfold isolates at kiso
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,List.all_eq_true] at kiso
  by_contra missing
  have bad : fails (board k) (B.term j) := by
    intro l mem on
    rcases allowed l mem with e|⟨sg,a⟩
    · subst l; exact mark mem
    have yes : board k l.1=true := on.trans sg
    have eq : l.1=col r h := by
      rcases a with ⟨_,hc⟩|e|e
      · have cellEq : l.1=(l.1.1,h) := Prod.ext rfl hc
        rcases kiso.2 l.1.1 (List.mem_finRange _) with ok|no
        · exact cellEq.trans ok
        · rw [← cellEq] at no
          simp [yes] at no
      · rcases kiso.1.1 with ok|no
        · exact e.trans ok
        · simp_all
      · rcases kiso.1.2 with ok|no
        · exact e.trans ok
        · simp_all
    have le : l=(col r h,true) := Prod.ext eq sg
    exact missing (le ▸ mem)
  have forced := trap B (key h) (board k) (blocker k h) j
    (fun z lz => early z (lz.trans hj)) bad
  rcases allowed (key h,true) forced with e|⟨_,a⟩
  · cases e
  · rcases a with ⟨notzero,_⟩|e|e
    · exact notzero rfl
    · exact nu e.symm
    · exact nv e.symm

def near (h : H) (C : Clause Cell) : Prop := ∃u v : Cell,
  fence (key h) (allow h u v) C ∧ ((key h,false)∈C ∨ ∀r : H,(col r h,true)∈C)

theorem escapeTwo : ∀ (h : H) (u v : Cell), ∃r : H,col r h≠u ∧ col r h≠v := by decide +kernel

theorem nearUnique {a b : H} {C : Clause Cell} (ha : near a C) (hb : near b C) : a=b := by
  obtain ⟨_,_,fa,da⟩ := ha
  obtain ⟨u,v,fb,db⟩ := hb
  by_contra diff
  have neq : key a ≠ key b := fun e=>diff (congrArg Prod.snd e)
  have noguard {s t : H} {u v : Cell} (f : fence (key t) (allow t u v) C)
      (st : key s ≠ key t) (m : (key s,false)∈C) : False := by
    rcases f _ m with e|⟨e,_⟩
    · exact st (congrArg Prod.fst e)
    · cases e
  rcases da with ma|ca
  · exact noguard fb neq ma
  rcases db with mb|_
  · exact noguard fa (Ne.symm neq) mb
  obtain ⟨r,ru,rv⟩ := escapeTwo a u v
  rcases fb _ (ca r) with e|⟨_,hh⟩
  · cases e
  · rcases hh with ⟨_,e⟩|e|e
    · exact diff e
    · exact ru e
    · exact rv e

def threeSite {T : Type} (a b c : T) (i : Fin 3) : T :=
  if i=0 then a else if i=1 then b else c

theorem threeInj {T : Type} {a b c : T} (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    Function.Injective (threeSite a b c) := by
  intro i j eq
  fin_cases i <;> fin_cases j <;> simp_all [threeSite]

theorem three (B : Book Cell (PHP 5 4)) (h : H) (i : Nat)
    (unit : B.term i={(key h,false)}) (early : ∀ j ≤ i,j∉B.leaf → B.pivot j≠key h) :
    ∃f : Fin 3→Nat, Function.Injective f ∧ ∀t, f t ≤ i ∧ f t∉B.leaf ∧
      near h (B.term (f t)) ∧ ¬ ((B.pivot (f t)).1≠0 ∧ (B.pivot (f t)).2=h) := by
  classical
  let fill := col 0 h
  have fillNe : fill≠key h := by simp [fill,col,key]
  obtain ⟨a,ai,ag,aa,fa,da⟩ := privateOrColumn B h i unit early fill fill fillNe fillNe
  obtain ⟨b,bi,bg,ba,fb,db⟩ := privateOrColumn B h i unit early (B.pivot a) fill (early a ai ag) fillNe
  obtain ⟨c,ci,cg,ca,fc,dc⟩ := privateOrColumn B h i unit early (B.pivot a) (B.pivot b)
    (early a ai ag) (early b bi bg)
  have ab : a≠b := by intro e; subst b; exact ba (Or.inr (Or.inl rfl))
  have ac : a≠c := by intro e; subst c; exact ca (Or.inr (Or.inl rfl))
  have bc : b≠c := by intro e; subst c; exact ca (Or.inr (Or.inr rfl))
  refine ⟨threeSite a b c,threeInj ab ac bc,?_⟩
  intro t
  fin_cases t
  · exact ⟨ai,ag,⟨_,_,fa,da⟩,fun e=>aa (Or.inl e)⟩
  · exact ⟨bi,bg,⟨_,_,fb,db⟩,fun e=>ba (Or.inl e)⟩
  · exact ⟨ci,cg,⟨_,_,fc,dc⟩,fun e=>ca (Or.inl e)⟩

theorem twelve (B : Book Cell (PHP 5 4)) (line : H→Nat)
    (unit : ∀h, B.term (line h)={(key h,false)})
    (early : ∀h j,j≤line h → j∉B.leaf → B.pivot j≠key h) :
    ∃f : H × Fin 3 → Nat, Function.Injective f ∧ ∀h t,
      f (h,t)≤line h ∧ f (h,t)∉B.leaf ∧ near h (B.term (f (h,t))) ∧
      ¬ ((B.pivot (f (h,t))).1≠0 ∧ (B.pivot (f (h,t))).2=h) := by
  classical
  choose sel inj spec using (fun h => three B h (line h) (unit h) (early h))
  refine ⟨fun z=>sel z.1 z.2,?_,spec⟩
  rintro ⟨h,i⟩ ⟨k,j⟩ eq
  change sel h i=sel k j at eq
  have same : h=k := nearUnique ((eq ▸ (spec h i).2.2.1) : near h (B.term (sel k j))) (spec k j).2.2.1
  subst k
  exact Prod.ext rfl (inj h eq)
end PEqualNP.Outside.L_pcx_166.PositiveGate
