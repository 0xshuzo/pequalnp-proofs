import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_32582.TreePorts

variable {V : Type} [DecidableEq V]
inductive Tree (V : Type)
  | root (v : V)
  | leaf (t : Tree V) (x a b : V)

open Tree

def verts : Tree V → Finset V
  | .root p => {p}
  | .leaf t _ a b => insert a (insert b (verts t))

def sound : Tree V → Prop
  | .root _ => True
  | .leaf t x a b => sound t ∧ x ∈ verts t ∧ a ∉ verts t ∧ b ∉ verts t ∧ a ≠ b

abbrev Rows (V : Type) := List (Finset V)

def touched (L : Rows V) (q : V) : Prop := ∃ e ∈ L, q ∈ e

theorem touch_cons (e : Finset V) (L : Rows V) (q : V) :
    touched (e :: L) q ↔ q ∈ e ∨ touched L q := by simp [touched]

def build : Tree V → V → Rows V
  | .root _, _ => []
  | .leaf t x a b, p =>
      if p=a then {x,b} :: build t x else if p=b then {x,a} :: build t x
      else {a,b} :: build t p

theorem occupied (t : Tree V) (w : sound t) (p : V) (hp : p∈verts t) (q : V) :
    touched (build t p) q ↔ q ∈ verts t ∧ q ≠ p := by
  induction t generalizing p with
  | root v =>
    have eq : p = v := by simpa [verts] using hp
    subst p
    simp [verts,build,touched]
  | leaf t x a b ih =>
    obtain ⟨wt,hx,ha,hb,hab⟩ := w
    simp only [verts,Finset.mem_insert] at hp ⊢
    by_cases pa : p=a
    · subst p
      simp only [build,if_pos rfl,if_true,touch_cons,Finset.mem_insert,Finset.mem_singleton]
      rw [ih wt x hx]
      grind
    · by_cases pb : p=b
      · subst p
        simp only [build,if_neg pa,if_pos rfl,if_true,touch_cons,Finset.mem_insert,Finset.mem_singleton]
        rw [ih wt x hx]
        grind
      · have pt : p ∈ verts t := by tauto
        simp only [build,if_neg pa,if_neg pb,touch_cons,Finset.mem_insert,Finset.mem_singleton]
        rw [ih wt p pt]
        grind

def legal : Tree V → Rows V → Prop
  | .root _, L => L=[]
  | .leaf t x a b, L => ∃ e R, L=e::R ∧ legal t R ∧
      (e={a,b} ∨ e={x,a} ∨ e={x,b}) ∧ ∀ v∈e, ¬touched R v

theorem build_legal (t : Tree V) (w : sound t) (p : V) (hp : p∈verts t) :
    legal t (build t p) := by
  induction t generalizing p with
  | root v => rfl
  | leaf t x a b ih =>
    obtain ⟨wt,hx,ha,hb,hab⟩ := w
    by_cases pa : p=a
    · subst p
      simp only [build,if_pos rfl]
      refine ⟨_,_,rfl,ih wt x hx,Or.inr (Or.inr rfl),?_⟩
      intro v hv
      rw [occupied t wt x hx]
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      grind
    · by_cases pb : p=b
      · subst p
        simp only [build,if_neg pa,if_pos rfl]
        refine ⟨_,_,rfl,ih wt x hx,Or.inr (Or.inl rfl),?_⟩
        intro v hv
        rw [occupied t wt x hx]
        simp only [Finset.mem_insert,Finset.mem_singleton] at hv
        grind
      · have pt : p∈verts t := by
          simp only [verts,Finset.mem_insert] at hp
          tauto
        simp only [build,if_neg pa,if_neg pb]
        refine ⟨_,_,rfl,ih wt p pt,Or.inl rfl,?_⟩
        intro v hv
        rw [occupied t wt p pt]
        simp only [Finset.mem_insert,Finset.mem_singleton] at hv
        grind

theorem every (t : Tree V) (w : sound t) (L : Rows V) (h : legal t L) :
    ∃ p ∈ verts t, L=build t p := by
  induction t generalizing L with
  | root v => exact ⟨v,by simp [verts],h⟩
  | leaf t x a b ih =>
    obtain ⟨wt,hx,ha,hb,hab⟩ := w
    obtain ⟨e,R,rfl,prev,casesE,free⟩ := h
    obtain ⟨p,hp,rfl⟩ := ih wt R prev
    have pa : p ≠ a := fun eq => ha (eq ▸ hp)
    have pb : p ≠ b := fun eq => hb (eq ▸ hp)
    rcases casesE with rfl | rfl | rfl
    · exact ⟨p,by simp [verts,hp],by simp [build,pa,pb]⟩
    · have outsideX := free x (by simp)
      rw [occupied t wt p hp] at outsideX
      have eq : x=p := by tauto
      exact ⟨b,by simp [verts],by simp [build,hab.symm,eq]⟩
    · have outsideX := free x (by simp)
      rw [occupied t wt p hp] at outsideX
      have eq : x=p := by tauto
      exact ⟨a,by simp [verts],by simp [build,eq]⟩

/-- Arbitrary forbidden edges and any other predicate on the actual labeled row
pairs filter the same ports. Each feasible row list occurs exactly once. -/
noncomputable def portEquiv (t : Tree V) (w : sound t) (allow : Rows V → Prop) :
    {p : V // p∈verts t ∧ allow (build t p)} ≃
      {L : Rows V // legal t L ∧ allow L} := by
  classical
  apply Equiv.ofBijective (fun p => ⟨build t p.val,build_legal t w p.val p.property.1,p.property.2⟩)
  constructor
  · intro p q e
    apply Subtype.ext
    by_contra ne
    have eq : build t p.val = build t q.val := congrArg Subtype.val e
    have no : ¬touched (build t p.val) p.val := by rw [occupied t w p.val p.property.1]; simp
    rw [eq] at no
    exact no ((occupied t w q.val q.property.1 p.val).mpr ⟨p.property.1,ne⟩)
  · intro L
    obtain ⟨p,hp,eq⟩ := every t w L.val L.property.1
    have allowed : allow (build t p) := eq ▸ L.property.2
    exact ⟨⟨p,hp,allowed⟩,Subtype.ext eq.symm⟩


/-- Closing a cut overlap identifies b with a. All other raw labels retain their
meaning. An injective set of active endpoints is exactly what the projected
matching needs: two occupied copies violate disjointness, or collapse a pair. -/
def merge (a b q : V) := if q=b then a else q
def compatible (a b : V) (L : Rows V) : Prop :=
  Set.InjOn (merge a b) {q | touched L q}

theorem two_ports (t : Tree V) (w : sound t) (a b : V) (ab : a≠b)
    (ha : a∈verts t) (hb : b∈verts t) (p : V) (hp : p∈verts t) :
    compatible a b (build t p) ↔ p=a ∨ p=b := by
  constructor
  · intro safe
    by_contra nh
    have pa : a≠p := fun e => nh (Or.inl e.symm)
    have pb : b≠p := fun e => nh (Or.inr e.symm)
    have ua := (occupied t w p hp a).mpr ⟨ha,pa⟩
    have ub := (occupied t w p hp b).mpr ⟨hb,pb⟩
    exact ab (safe ua ub (by simp [merge,ab]))
  · intro h x hx y hy eq
    change touched (build t p) x at hx
    change touched (build t p) y at hy
    have xx := ((occupied t w p hp x).mp hx).2
    have yy := ((occupied t w p hp y).mp hy).2
    by_cases xb : x=b <;> by_cases yb : y=b <;> simp [merge,xb,yb] at eq <;> grind

/-- Closing a leaf-built component leaves at most two valid completions, even
with arbitrary restrictions on the actual selected pairs. The type on the left
is obtained simply by checking the two possible free labels. -/
noncomputable def cycleEquiv (t : Tree V) (w : sound t) (a b : V) (ab : a≠b)
    (ha : a∈verts t) (hb : b∈verts t) (allow : Rows V → Prop) :
    {p : V // (p=a ∨ p=b) ∧ allow (build t p)} ≃
      {L : Rows V // legal t L ∧ compatible a b L ∧ allow L} := by
  let e := portEquiv t w (fun L => compatible a b L ∧ allow L)
  refine Equiv.trans ?_ e
  refine Equiv.subtypeEquivRight ?_
  intro p
  constructor
  · rintro ⟨h,allowed⟩
    have hp : p∈verts t := by rcases h with rfl | rfl <;> assumption
    exact ⟨hp,(two_ports t w a b ab ha hb p hp).mpr h,allowed⟩
  · rintro ⟨hp,safe,allowed⟩
    exact ⟨(two_ports t w a b ab ha hb p hp).mp safe,allowed⟩

end PEqualNP.Outside.L_meta_32582.TreePorts
namespace PEqualNP.Outside.PortPass32577
open PEqualNP.Outside.L_meta_32582.TreePorts
variable {V : Type} [DecidableEq V]

def pass (allow : Finset V → Bool) : PEqualNP.Outside.L_meta_32582.TreePorts.Tree V → Finset V
  | .root p => {p}
  | .leaf t x a b =>
    let S := pass allow t
    (if allow {a,b} then S else ∅) ∪
      (if x∈S ∧ allow {x,b} then {a} else ∅) ∪
      (if x∈S ∧ allow {x,a} then {b} else ∅)

theorem pass_iff (allow : Finset V→Bool) (t : PEqualNP.Outside.L_meta_32582.TreePorts.Tree V) (w : sound t) (p : V) :
    p∈pass allow t ↔ p∈verts t ∧ ∀e∈build t p, allow e=true := by
  induction t generalizing p with
  | root v => simp [pass,verts,build]
  | leaf t x a b ih =>
    obtain ⟨wt,hx,ha,hb,ab⟩ := w
    have law := ih wt
    by_cases pa : p=a
    · subst p
      have absent : a∉pass allow t := fun mem => ha ((law a).mp mem).1
      simp only [pass,verts,build,if_pos rfl,Finset.mem_union,Finset.mem_insert,
        List.mem_cons,forall_eq_or_imp]
      split_ifs <;> simp_all [Finset.mem_singleton] <;> grind
    · by_cases pb : p=b
      · subst p
        have absent : b∉pass allow t := fun mem => hb ((law b).mp mem).1
        simp only [pass,verts,build,if_neg pa,if_pos rfl,Finset.mem_union,Finset.mem_insert,
          List.mem_cons,forall_eq_or_imp]
        split_ifs <;> simp_all [Finset.mem_singleton] <;> grind
      · simp only [pass,verts,build,if_neg pa,if_neg pb,Finset.mem_union,Finset.mem_insert,
          List.mem_cons,forall_eq_or_imp]
        split_ifs <;> simp_all [Finset.mem_singleton] <;> grind

noncomputable def treeDecode (allow : Finset V→Bool) (t : PEqualNP.Outside.L_meta_32582.TreePorts.Tree V) (w : sound t) :
    ↥(pass allow t) ≃ {L : Rows V // legal t L ∧ ∀e∈L,allow e=true} :=
  (Equiv.subtypeEquivRight (pass_iff allow t w)).trans
    (portEquiv t w (fun L => ∀e∈L,allow e=true))

noncomputable def cycleDecode (allow : Finset V→Bool) (t : PEqualNP.Outside.L_meta_32582.TreePorts.Tree V) (w : sound t)
    (a b : V) (ab : a≠b) (ha : a∈verts t) (hb : b∈verts t) :
    ↥((pass allow t).filter (fun p => p=a ∨ p=b)) ≃
      {L : Rows V // legal t L ∧ compatible a b L ∧ ∀e∈L,allow e=true} := by
  refine (Equiv.subtypeEquivRight ?_).trans (cycleEquiv t w a b ab ha hb (fun L => ∀e∈L,allow e=true))
  intro p
  rw [Finset.mem_filter,pass_iff allow t w]
  constructor
  · rintro ⟨⟨_,h⟩,ends⟩; exact ⟨ends,h⟩
  · rintro ⟨ends,h⟩
    refine ⟨⟨?_,h⟩,ends⟩
    rcases ends with rfl|rfl <;> assumption
end PEqualNP.Outside.PortPass32577
