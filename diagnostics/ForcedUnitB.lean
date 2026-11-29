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

theorem probe (B : Book V F) (v : V) (s t : V → Bool)
    (diff : ∀ w, w ≠ v → s w = t w)
    (apart : ∀ A ∈ F, ¬ (fails s A ∧ fails t A)) (i : Nat)
    (hs : fails s (B.term i)) (ht : fails t (B.term i)) :
    ∃ j ≤ i, j ∉ B.leaf ∧ B.pivot j = v ∧ fails s (B.term j) ∧ fails t (B.term j) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases leaf : i ∈ B.leaf
    · exact False.elim (apart _ (B.axiomAt i leaf) ⟨hs,ht⟩)
    by_cases e : B.pivot i = v
    · exact ⟨i,le_rfl,leaf,e,hs,ht⟩
    have same := diff _ e
    cases sel : s (B.pivot i) with
    | false =>
      have lt := B.leftLt i leaf
      obtain ⟨j,hj,rest⟩ := ih _ lt (leftFails B leaf hs sel) (leftFails B leaf ht (same.symm.trans sel))
      exact ⟨j,Nat.le_trans hj (Nat.le_of_lt lt),rest⟩
    | true =>
      have lt := B.rightLt i leaf
      obtain ⟨j,hj,rest⟩ := ih _ lt (rightFails B leaf hs sel) (rightFails B leaf ht (same.symm.trans sel))
      exact ⟨j,Nat.le_trans hj (Nat.le_of_lt lt),rest⟩

def uniqueBefore (B : Book V F) (v : V) (last site : Nat) :=
  ∀ j ≤ last, j ∉ B.leaf → B.pivot j = v → j = site

theorem rightProbe (B : Book V F) (v : V) (s t : V → Bool)
    (diff : ∀ w, w ≠ v → s w = t w) (apart : ∀ A ∈ F, ¬ (fails s A ∧ fails t A))
    (last site : Nat) (u : uniqueBefore B v last site) (one : t v = true)
    (hs : fails s (B.term last)) (ht : fails t (B.term last)) :
    site ∉ B.leaf ∧ B.right site < site ∧ fails t (B.term (B.right site)) := by
  obtain ⟨j,hj,branch,val,_,bt⟩ := probe B v s t diff apart last hs ht
  obtain rfl := u _ hj branch val
  exact ⟨branch,B.rightLt _ branch,rightFails B branch bt (by simpa only [val] using one)⟩

end PEqualNP.Outside.L_pcx_166.CrossQuery

namespace PEqualNP.Outside.L_pcx_166.PairGeo
open PEqualNP.ProofComplexity
abbrev Cell := Fin 5 × Fin 4
abbrev Val := Cell → Bool
def safe (s t : Val) : Prop :=
  (∀ p : Fin 5, ∃ h : Fin 4, s (p,h)=true ∨ t (p,h)=true) ∧
  ∀ p q : Fin 5, p≠q → ∀ h : Fin 4,
    s (p,h)=false ∨ s (q,h)=false ∨ t (p,h)=false ∨ t (q,h)=false

def good (x : Cell) (s t : Val) : Prop :=
  (∀ z : Cell, z≠x → s z=t z) ∧ t x=true ∧ safe s t

def bits (m : Nat) : Val := fun (p,h) => m.testBit (4*p.val+h.val)
def pack (x y : Cell) (a b c d e f : Val) : Prop :=
  good x a b ∧ good x c d ∧ good y e f ∧
  (∀ z : Cell, e z = b z ∨ e z = d z) ∧ (∀ z : Cell, f z = b z ∨ f z = d z)

set_option maxHeartbeats 2500000 in
theorem aligned : pack (0,0) (1,0) (bits 541200) (bits 541201)
    (bits 540960) (bits 540961) (bits 541185) (bits 541201) := by
  unfold pack good safe
  repeat' apply And.intro
  all_goals first
    | (intro p q neq h; fin_cases p <;> fin_cases q <;> first | exact False.elim (neq rfl) | (fin_cases h <;> decide +kernel))
    | (intro p; fin_cases p <;> first | exact ⟨(0 : Fin 4),by decide⟩ | exact ⟨(1 : Fin 4),by decide⟩ | exact ⟨(2 : Fin 4),by decide⟩ | exact ⟨(3 : Fin 4),by decide⟩)
    | (intro ⟨p,h⟩; fin_cases p <;> fin_cases h <;> decide +kernel)
    | decide +kernel
set_option maxHeartbeats 2500000 in
theorem crossed : pack (0,0) (1,1) (bits 541200) (bits 541201)
    (bits 540960) (bits 540961) (bits 541185) (bits 541217) := by
  unfold pack good safe
  repeat' apply And.intro
  all_goals first
    | (intro p q neq h; fin_cases p <;> fin_cases q <;> first | exact False.elim (neq rfl) | (fin_cases h <;> decide +kernel))
    | (intro p; fin_cases p <;> first | exact ⟨(0 : Fin 4),by decide⟩ | exact ⟨(1 : Fin 4),by decide⟩ | exact ⟨(2 : Fin 4),by decide⟩ | exact ⟨(3 : Fin 4),by decide⟩)
    | (intro ⟨p,h⟩; fin_cases p <;> fin_cases h <;> decide +kernel)
    | decide +kernel

theorem safeApart {s t : Val} (hs : safe s t) {C : Clause Cell} (hc : C ∈ PHP 5 4)
    (a : ∀ l∈C,s l.1≠l.2) (b : ∀ l∈C,t l.1≠l.2) : False := by
  rcases hc with ⟨p,rfl⟩ | ⟨p,q,h,pq,rfl⟩
  · obtain ⟨h,z|z⟩ := hs.1 p
    · exact a ((p,h),true) (Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩) z
    · exact b ((p,h),true) (Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩) z
  · rcases hs.2 p q pq h with z|z|z|z
    · exact a ((p,h),false) (by simp) z
    · exact a ((q,h),false) (by simp) z
    · exact b ((p,h),false) (by simp) z
    · exact b ((q,h),false) (by simp) z

def move {A : Type} [DecidableEq A] (p q a b : A) :=
  (Equiv.swap p a).trans (Equiv.swap ((Equiv.swap p a) q) b)
theorem rows : ∀ p q : Fin 5, p≠q → move p q 0 1 p=0 ∧ move p q 0 1 q=1 := by decide
theorem cols : ∀ h k : Fin 4, h≠k → move h k 0 1 h=0 ∧ move h k 0 1 k=1 := by decide

def liftVal (r : Fin 5 ≃ Fin 5) (k : Fin 4 ≃ Fin 4) (a : Val) : Val :=
  fun z => a (r z.1,k z.2)

theorem safeLift {a b : Val} (ok : safe a b) (r : Fin 5 ≃ Fin 5) (k : Fin 4 ≃ Fin 4) :
    safe (liftVal r k a) (liftVal r k b) := by
  refine ⟨?_,?_⟩
  · intro p
    obtain ⟨j,z⟩ := ok.1 (r p)
    exact ⟨k.symm j,by simpa [liftVal] using z⟩
  · intro p q ne h
    exact ok.2 _ _ (fun eq => ne (r.injective eq)) (k h)

theorem goodLift {a b : Val} {x : Cell} (r : Fin 5 ≃ Fin 5) (k : Fin 4 ≃ Fin 4)
    (ok : good (r x.1,k x.2) a b) : good x (liftVal r k a) (liftVal r k b) := by
  refine ⟨?_,ok.2.1,safeLift ok.2.2 r k⟩
  intro z ne
  apply ok.1
  intro eq
  exact ne (Prod.ext (r.injective (congrArg Prod.fst eq)) (k.injective (congrArg Prod.snd eq)))

theorem transport {a b c d e f : Val} {x y X Y : Cell}
    (r : Fin 5 ≃ Fin 5) (k : Fin 4 ≃ Fin 4)
    (hx : (r x.1,k x.2)=X) (hy : (r y.1,k y.2)=Y) (ok : pack X Y a b c d e f) :
    ∃ a b c d e f, pack x y a b c d e f := by
  subst X
  subst Y
  obtain ⟨ga,gc,ge,ce,cf⟩ := ok
  exact ⟨_,_,_,_,_,_,goodLift r k ga,goodLift r k gc,goodLift r k ge,
    fun z => ce (r z.1,k z.2),fun z => cf (r z.1,k z.2)⟩

theorem anyPair (x y : Cell) (neq : x.1 ≠ y.1) :
    ∃ a b c d e f, pack x y a b c d e f := by
  obtain ⟨hr,hs⟩ := rows _ _ neq
  by_cases eq : x.2=y.2
  · apply transport (move x.1 y.1 0 1) (Equiv.swap x.2 0) (X:=(0,0)) (Y:=(1,0)) (ok:=aligned)
    · apply Prod.ext hr
      simp
    · apply Prod.ext hs
      rw [← eq]
      simp
  · obtain ⟨hc,hd⟩ := cols _ _ eq
    exact transport _ _ (Prod.ext hr hc) (Prod.ext hs hd) crossed

end PEqualNP.Outside.L_pcx_166.PairGeo
namespace PEqualNP.Outside.L_pcx_166.UnitShape
open PEqualNP.ProofComplexity
open PEqualNP.Outside.L_pcx_166.CrossQuery
open PEqualNP.Outside.L_pcx_166.PairGeo

def permitted (x z : Cell) (s : Bool) : Prop :=
  (z=x ∧ s=false) ∨ (z.1=x.1 ∧ z≠x ∧ s=true)

def masked : Fin 4 → Nat
  | 0 => 541200
  | 1 => 99360
  | 2 => 137280
  | 3 => 270720

set_option maxHeartbeats 2500000 in
theorem tested (i : Fin 4) : good (0,0) (bits (masked i)) (bits (masked i+1)) := by
  fin_cases i <;> unfold good safe
  all_goals repeat' apply And.intro
  all_goals first
    | (intro p q neq h; fin_cases p <;> fin_cases q <;> first | exact False.elim (neq rfl) | (fin_cases h <;> decide +kernel))
    | (intro p; fin_cases p <;> first | exact ⟨(0 : Fin 4),by decide⟩ | exact ⟨(1 : Fin 4),by decide⟩ | exact ⟨(2 : Fin 4),by decide⟩ | exact ⟨(3 : Fin 4),by decide⟩)
    | (intro ⟨p,h⟩; fin_cases p <;> fin_cases h <;> decide +kernel)
    | decide +kernel

theorem maskCovers : ∀ (z : Cell) (s : Bool), ¬permitted (0,0) z s →
    ∃ i : Fin 4, bits (masked i+1) z=s := by
  unfold permitted
  decide +kernel

theorem available (x z : Cell) (s : Bool) (no : ¬permitted x z s) :
    ∃ a b, good x a b ∧ b z=s := by
  let r := Equiv.swap x.1 (0 : Fin 5)
  let c := Equiv.swap x.2 (0 : Fin 4)
  have row : r x.1=0 := by simp [r]
  have col : c x.2=0 := by simp [c]
  have pivot : (r x.1,c x.2) = ((0,0) : Cell) := Prod.ext row col
  have same : (r z.1,c z.2) = ((0,0) : Cell) ↔ z=x := by
    constructor
    · intro h
      have e := h.trans pivot.symm
      exact Prod.ext (r.injective (congrArg Prod.fst e)) (c.injective (congrArg Prod.snd e))
    · rintro rfl
      exact pivot
  have no' : ¬permitted (0,0) (r z.1,c z.2) s := by
    intro h
    apply no
    rcases h with ⟨eq,sg⟩|⟨eq,ne,sg⟩
    · exact Or.inl ⟨same.mp eq,sg⟩
    · exact Or.inr ⟨r.injective (eq.trans row.symm),fun e=>ne (same.mpr e),sg⟩
  obtain ⟨i,hi⟩ := maskCovers _ _ no'
  refine ⟨liftVal r c (bits (masked i)),liftVal r c (bits (masked i+1)),?_,hi⟩
  apply goodLift
  rw [pivot]
  exact tested i

theorem parentShape (B : Book Cell (PHP 5 4)) {last site : Nat} {x : Cell}
    (empty : B.term last=∅) (ux : uniqueBefore B x last site) :
    ∀ l∈B.term (B.right site), permitted x l.1 l.2 := by
  intro l mem
  by_contra neq
  obtain ⟨a,b,ok,eq⟩ := available x l.1 l.2 neq
  have bad (s : Val) : fails s (B.term last) := by simp [fails,empty]
  obtain ⟨_,_,hs⟩ := rightProbe B x a b ok.1
    (fun _ h ⟨u,v⟩=>safeApart ok.2.2 h u v) last site ux ok.2.1 (bad a) (bad b)
  exact hs l mem eq

theorem parentUnit (B : Book Cell (PHP 5 4)) {last site : Nat} {x : Cell}
    (empty : B.term last=∅) (ux : uniqueBefore B x last site)
    (hasPivot : (x,false)∈B.term (B.right site))
    (isolated : ∀ z : Cell, z.1=x.1 → (z,true)∉B.term (B.right site)) :
    B.term (B.right site)={(x,false)} := by
  ext l
  constructor
  · intro mem
    rcases parentShape B empty ux l mem with ⟨eq,sg⟩|⟨row,_,sg⟩
    · exact Finset.mem_singleton.mpr (Prod.ext eq sg)
    · exact False.elim (isolated l.1 row (by rw [←sg]; exact mem))
  · intro mem
    obtain rfl := Finset.mem_singleton.mp mem
    exact hasPivot
end PEqualNP.Outside.L_pcx_166.UnitShape
namespace PEqualNP.Outside.L_pcx_166.CrossQuery
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V] {F : Set (Clause V)}

def amend (B : Book V F) (n : Nat) (tail : ∀ j ≥ n, j ∈ B.leaf)
    (C : Clause V) (ax : Bool) (v : V) (l r : Nat)
    (raw : ax=true → C∈F) (prior : ax=false → l<n ∧ r<n)
    (res : ax=false → C=(B.term l).erase (v,true) ∪ (B.term r).erase (v,false)) : Book V F where
  term := fun j => if j=n then C else B.term j
  leaf := {j | if j=n then ax=true else j∈B.leaf}
  pivot := fun j => if j=n then v else B.pivot j
  left := fun j => if j=n then l else B.left j
  right := fun j => if j=n then r else B.right j
  axiomAt := by
    intro j leaf
    change (if j=n then ax=true else j∈B.leaf) at leaf
    split <;> rename_i e
    · exact raw (by simpa [e] using leaf)
    · exact B.axiomAt _ (by simpa [e] using leaf)
  leftLt := by
    intro j branch
    change ¬ (if j=n then ax=true else j∈B.leaf) at branch
    by_cases e : j=n
    · subst j
      simp only [if_pos rfl] at branch ⊢
      exact (prior (by cases ax <;> simp_all)).1
    · simpa [e] using B.leftLt j (by simpa [e] using branch)
  rightLt := by
    intro j branch
    change ¬ (if j=n then ax=true else j∈B.leaf) at branch
    by_cases e : j=n
    · subst j
      simp only [if_pos rfl] at branch ⊢
      exact (prior (by cases ax <;> simp_all)).2
    · simpa [e] using B.rightLt j (by simpa [e] using branch)
  stepAt := by
    intro j branch
    change ¬ (if j=n then ax=true else j∈B.leaf) at branch
    by_cases e : j=n
    · subst j
      have br : ax=false := by cases ax <;> simp_all
      obtain ⟨lh,rh⟩ := prior br
      simpa [Nat.ne_of_lt lh,Nat.ne_of_lt rh] using res br
    · have orig : j∉B.leaf := by simpa [e] using branch
      have lt : j<n := by by_contra hn; exact orig (tail _ (by omega))
      have lh := Nat.ne_of_lt (Nat.lt_trans (B.leftLt j orig) lt)
      have rh := Nat.ne_of_lt (Nat.lt_trans (B.rightLt j orig) lt)
      simpa [e,lh,rh] using B.stepAt j orig

theorem extend (B : Book V F) (n : Nat) (tail : ∀j≥n,j∈B.leaf)
    (C : Clause V) (ax : Bool) (v : V) (l r : Nat)
    (raw : ax=true → C∈F) (prior : ax=false → l<n ∧ r<n)
    (res : ax=false → C=(B.term l).erase (v,true) ∪ (B.term r).erase (v,false)) :
    ∃ D : Book V F, (∀j≥n+1,j∈D.leaf) ∧
      (List.range (n+1)).map D.term=(List.range n).map B.term ++ [C] := by
  let D := amend B n tail C ax v l r raw prior res
  refine ⟨D,?_,?_⟩
  · intro j hj
    have ne : j ≠ n := by omega
    change (if j=n then ax=true else j∈B.leaf)
    simpa [ne] using tail j (by omega)
  · rw [List.range_succ, List.map_append]
    have prev : (List.range n).map D.term=(List.range n).map B.term := by
      apply List.map_congr_left
      intro j mem
      have ne := Nat.ne_of_lt (List.mem_range.mp mem)
      simp [D,amend,ne]
    rw [prev]
    simp [D,amend]

theorem physical [Inhabited V] (someRaw : ∃A,A∈F) {π : List (Clause V)} (d : IsDerivation F π) :
    ∃ B : Book V F, (∀j≥π.length,j∈B.leaf) ∧ (List.range π.length).map B.term=π.reverse := by
  induction d with
  | nil =>
    obtain ⟨A,hA⟩ := someRaw
    let B : Book V F := ⟨fun _=>A,Set.univ,fun _=>default,fun _=>0,fun _=>0,
      fun _ _=>hA,by simp,by simp,by simp⟩
    exact ⟨B,by simp [B],rfl⟩
  | @ax π C prev hc ih =>
    obtain ⟨B,tail,eq⟩ := ih
    obtain ⟨D,dt,rows⟩ := extend B π.length tail C true default 0 0 (fun _=>hc) (by simp) (by simp)
    exact ⟨D,dt,by simpa [eq] using rows⟩
  | @res π A E C prev ha he hr ih =>
    obtain ⟨B,tail,eq⟩ := ih
    have findOld (X : Clause V) (hx : X∈π) : ∃j<π.length,B.term j=X := by
      have hh : X∈(List.range π.length).map B.term := by simpa [eq] using hx
      obtain ⟨j,jin,jval⟩ := List.mem_map.mp hh
      exact ⟨j,List.mem_range.mp jin,jval⟩
    obtain ⟨l,lh,la⟩ := findOld A ha
    obtain ⟨r,rh,re⟩ := findOld E he
    obtain ⟨v,_,_,rule⟩ := hr
    obtain ⟨D,dt,rows⟩ := extend B π.length tail C false v l r (by simp) (fun _=>⟨lh,rh⟩)
      (fun _=>by simpa [la,re] using rule)
    exact ⟨D,dt,by simpa [eq] using rows⟩
end PEqualNP.Outside.L_pcx_166.CrossQuery
namespace PEqualNP.Outside.L_pcx_166.UnitShape
open PEqualNP.ProofComplexity
open PEqualNP.Outside.L_pcx_166.CrossQuery
open PEqualNP.Outside.L_pcx_166.PairGeo

theorem rowSource (x z : Cell) {C : Clause Cell} (raw : C ∈ PHP 5 4)
    (same : z.1=x.1) (pos : (z,true)∈C) : (x,true)∈C := by
  rcases raw with ⟨p,rfl⟩ | ⟨p,q,h,ne,rfl⟩
  · obtain ⟨i,_,e⟩ := Finset.mem_image.mp pos
    have row : p = z.1 := congrArg (fun l : Cell × Bool => l.1.1) e
    apply Finset.mem_image.mpr
    refine ⟨x.2,Finset.mem_univ _,?_⟩
    exact Prod.ext (Prod.ext (row.trans same) rfl) rfl
  · simp at pos

theorem beforeFirst (B : Book Cell (PHP 5 4)) {site : Nat} {x : Cell}
    (first : ∀ j < site, j∉B.leaf → B.pivot j≠x) (i : Nat) (hi : i<site) :
    ∀ z : Cell, z.1=x.1 → (z,true)∈B.term i → (x,true)∈B.term i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro z same mem
    by_cases leaf : i∈B.leaf
    · exact rowSource _ _ (B.axiomAt i leaf) same mem
    have ne := first i hi leaf
    have neq : (x,true)≠(B.pivot i,true) :=
      fun e=>ne (congrArg Prod.fst e).symm
    rw [B.stepAt i leaf] at mem ⊢
    rcases Finset.mem_union.mp mem with l|r
    · have lt := B.leftLt i leaf
      have inherited := ih _ lt (lt.trans hi) z same (Finset.mem_erase.mp l).2
      exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨neq,inherited⟩)
    · have lt := B.rightLt i leaf
      have inherited := ih _ lt (lt.trans hi) z same (Finset.mem_erase.mp r).2
      exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨by simp,inherited⟩)

theorem mustUnit (B : Book Cell (PHP 5 4)) {last site : Nat} {x : Cell}
    (empty : B.term last=∅) (earliest : ∀ i < last, B.term i≠∅)
    (within : site≤last) (ux : uniqueBefore B x last site) :
    B.term (B.right site)={(x,false)} := by
  have no : ¬permitted x x true := by simp [permitted]
  obtain ⟨a,b,g,_⟩ := available x x true no
  have bad (s : Val) : fails s (B.term last) := by simp [fails,empty]
  obtain ⟨_,lt,_⟩ := rightProbe B x a b g.1
    (fun _ h ⟨u,v⟩=>safeApart g.2.2 h u v) last site ux g.2.1 (bad a) (bad b)
  have first : ∀ j < site, j∉B.leaf → B.pivot j≠x := by
    intro j hj branch e
    have eq := ux j (Nat.le_trans (Nat.le_of_lt hj) within) branch e
    omega
  have isolated (z : Cell) (same : z.1=x.1) (mem : (z,true)∈B.term (B.right site)) : False :=
    no (parentShape B empty ux _ (beforeFirst B first _ lt z same mem))
  have present := Finset.nonempty_iff_ne_empty.mpr
    (earliest _ (Nat.lt_of_lt_of_le lt within))
  obtain ⟨l,hl⟩ := present
  have lit : (x,false)∈B.term (B.right site) := by
    rcases parentShape B empty ux l hl with ⟨eq,sg⟩|⟨same,_,sg⟩
    · have e : l=(x,false) := Prod.ext eq sg
      simpa only [e] using hl
    · exact False.elim (isolated _ same (by rw [←sg]; exact hl))
  exact parentUnit B empty ux lit isolated

theorem posted {π : List (Clause Cell)} (refute : IsRefutation (PHP 5 4) π) :
    ∃ B : Book Cell (PHP 5 4), (List.range π.length).map B.term = π.reverse ∧
      ∃ last < π.length, B.term last=∅ ∧
        ∀ (x : Cell) (site : Nat), site≤last → uniqueBefore B x last site →
          B.term (B.right site)={(x,false)} := by
  classical
  have raw : ∃A,A∈PHP 5 4 := ⟨_,Or.inl ⟨(0 : Fin 5),rfl⟩⟩
  obtain ⟨B,_,terms⟩ := physical raw refute.1
  have empty : (∅ : Clause Cell)∈(List.range π.length).map B.term := by
    simpa only [terms,List.mem_reverse] using refute.2
  obtain ⟨j,mem,eq⟩ := List.mem_map.mp empty
  have existsEmpty : ∃ k, B.term k=∅ := ⟨j,eq⟩
  let last := Nat.find existsEmpty
  have le : last≤j := Nat.find_min' existsEmpty eq
  have em : B.term last=∅ := Nat.find_spec existsEmpty
  refine ⟨B,terms,last,Nat.lt_of_le_of_lt le (List.mem_range.mp mem),em,?_⟩
  intro x site inside unique
  exact mustUnit B em (fun k hk=>Nat.find_min existsEmpty hk) inside unique
end PEqualNP.Outside.L_pcx_166.UnitShape
