import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_166_Column
open PEqualNP.ProofComplexity
abbrev H := Fin 4
abbrev V := H × H
abbrev C := Clause V
def masks : Array Nat := #[33825, 18465, 33345, 10305, 17025, 9345, 33810, 18450, 33090, 6210, 16770, 5250, 33300, 10260, 33060, 6180, 8580, 4740, 16920, 9240, 16680, 5160, 8520, 4680]
def atCell (k : Fin 24) (v : V) : Bool := (masks[k.val]?.getD 0).testBit (4*v.1.val+v.2.val)
def target (h : H) : C := Finset.univ.image (fun r : H=>((r,h),true))
def good (c : C) : Prop := ∀k, ClauseSat (atCell k) c
def one (h : H) (u : V) : C := insert (u,true) (target h)
def two (h : H) (u v : V) : C := insert (v,true) (one h u)

set_option maxRecDepth 10000 in
theorem avoids : ∀r h : H, ∀u v : V, u≠(r,h) → v≠(r,h) →
    ∃k : Fin 24, atCell k u=false ∧ atCell k v=false ∧ ∀j : H, j≠r → atCell k (j,h)=false := by decide +kernel

theorem spine {c : C} {h : H} {u v : V} (g : good c) (sub : c⊆two h u v) :
    target h ⊆ c := by
  intro l m
  obtain ⟨r,_,rfl⟩:=Finset.mem_image.mp m
  by_contra missing
  let s : V := (r,if h=0 then 1 else 0)
  have ns : s≠(r,h) := by
    intro eq
    have e:=congrArg Prod.snd eq
    by_cases z : h=0 <;> simp_all [s]
  let a := if u=(r,h) then s else u
  let b := if v=(r,h) then s else v
  have sa : a≠(r,h) := by by_cases eq : u=(r,h) <;> simp_all [a]
  have sb : b≠(r,h) := by by_cases eq : v=(r,h) <;> simp_all [b]
  obtain ⟨k,ua,vb,off⟩:=avoids r h a b sa sb
  obtain ⟨x,hx,on⟩:=g k
  have atx:=sub hx
  rcases Finset.mem_insert.mp atx with ev|rest
  · subst x
    by_cases eq : v=(r,h)
    · exact missing (eq ▸ hx)
    · change atCell k v=true at on
      simp [b,eq,on] at vb
  rcases Finset.mem_insert.mp rest with eu|rest
  · subst x
    by_cases eq : u=(r,h)
    · exact missing (eq ▸ hx)
    · change atCell k u=true at on
      simp [a,eq,on] at ua
  obtain ⟨j,_,ej⟩:=Finset.mem_image.mp rest
  subst x
  by_cases eq : j=r
  · subst j; exact missing hx
  · change atCell k (j,h)=true at on
    simp [off j eq] at on

theorem firstParent {p n c : C} {w : V} (cut : c=p.erase (w,true) ∪ n.erase (w,false)) :
    p⊆insert (w,true) c := by
  intro x m
  by_cases eq : x=(w,true)
  · exact Finset.mem_insert.mpr (Or.inl eq)
  · apply Finset.mem_insert.mpr
    right
    rw [cut]
    exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq,m⟩)

theorem oneStep {p n : C} {w : V} {h : H} (g : good p)
    (step : target h=p.erase (w,true) ∪ n.erase (w,false)) (fresh : p≠target h) :
    p=one h w ∧ (w,true)∉target h := by
  have sub:=firstParent step
  have ext : p⊆two h w w := fun x m=>Finset.mem_insert_of_mem (sub m)
  have all:=spine g ext
  have tr : (w,true)∈p := by
    by_contra no
    apply fresh
    apply Finset.Subset.antisymm _ all
    intro x hx
    rcases Finset.mem_insert.mp (sub hx) with eq|yes
    · exact False.elim (no (eq ▸ hx))
    · exact yes
  constructor
  · apply Finset.Subset.antisymm sub
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|yes
    · exact tr
    · exact all yes
  · intro m
    apply fresh
    apply Finset.Subset.antisymm _ all
    intro x hx
    rcases Finset.mem_insert.mp (sub hx) with rfl|q
    · exact m
    · exact q


theorem tcard (h : H) : (target h).card=4 := by fin_cases h <;> decide +kernel

theorem narrow {p : C} {h : H} {u v : V} (size : p.card≤5) (g : good p)
    (sub : p⊆two h u v) : target h⊆p ∧ ∃z : V, p⊆one h z := by
  classical
  have inc:=spine g sub
  refine ⟨inc,?_⟩
  by_cases vr : (v,true)∈one h u
  · refine ⟨u,?_⟩
    intro l ml
    rcases Finset.mem_insert.mp (sub ml) with rfl|q
    · exact vr
    · exact q
  by_cases vp : (v,true)∈p
  · by_cases ut : (u,true)∈target h
    · refine ⟨v,?_⟩
      intro l ml
      rcases Finset.mem_insert.mp (sub ml) with rfl|q
      · exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp q with rfl|q
      · exact Finset.mem_insert_of_mem ut
      · exact Finset.mem_insert_of_mem q
    by_cases up : (u,true)∈p
    · have all : two h u v ⊆p := by
        intro l ml
        rcases Finset.mem_insert.mp ml with rfl|q
        · exact vp
        rcases Finset.mem_insert.mp q with rfl|q
        · exact up
        · exact inc q
      have six : (two h u v).card=6 := by
        rw [two,Finset.card_insert_of_notMem vr,one,Finset.card_insert_of_notMem ut,tcard]
      have cap := Finset.card_le_card all
      omega
    · refine ⟨v,?_⟩
      intro l ml
      rcases Finset.mem_insert.mp (sub ml) with rfl|q
      · exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp q with rfl|q
      · exact False.elim (up ml)
      · exact Finset.mem_insert_of_mem q
  · refine ⟨u,?_⟩
    intro l ml
    rcases Finset.mem_insert.mp (sub ml) with rfl|q
    · exact False.elim (vp ml)
    · exact q

theorem allrows : ∀(k : Fin 24)(r : H), ∃h : H,atCell k (r,h)=true := by decide +kernel
theorem allcols : ∀(k : Fin 24)(p q h : H), p≠q →
  atCell k (p,h)=false ∨ atCell k (q,h)=false := by decide +kernel
theorem soundAx {A : C} (raw : A∈PHP 4 4) : good A := by
  intro k
  rcases raw with ⟨p,rfl⟩|⟨p,q,t,neq,rfl⟩
  · obtain ⟨h,on⟩:=allrows k p
    exact ⟨((p,h),true),Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩,on⟩
  · rcases allcols k p q t neq with a|b
    · exact ⟨((p,t),false),by simp,a⟩
    · exact ⟨((q,t),false),by simp,b⟩

theorem goodRes {P N R : C} (gp : good P) (gn : good N) (rule : IsResolvent P N R) : good R := by
  obtain ⟨v,_,_,eq⟩ := rule
  intro k
  cases ev : atCell k v with
  | false =>
    obtain ⟨l,ml,on⟩ := gp k
    have ne : l≠(v,true) := by intro e; subst l; simp [ev] at on
    exact ⟨l,eq.symm ▸ Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ne,ml⟩),on⟩
  | true =>
    obtain ⟨l,ml,on⟩ := gn k
    have ne : l≠(v,false) := by intro e; subst l; simp [ev] at on
    exact ⟨l,eq.symm ▸ Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne,ml⟩),on⟩

theorem rawNoRow : ∀ (h p : H), ¬ target h ⊆ Finset.univ.image (fun t : H=>((p,t),true)) := by decide +kernel
theorem rawNoPair : ∀ (h p q t : H), ¬ target h ⊆ {((p,t),false),((q,t),false)} := by decide +kernel
def thin (h : H) (c : C) : Prop := target h⊆c ∧ ∃u, c⊆one h u

theorem widthInvariant (h : H) {π : List C} (d : IsDerivation (PHP 4 4) π)
    (small : ∀c∈π,c.card≤5) : ∀c∈π,good c ∧ ¬thin h c := by
  induction d with
  | nil => simp
  | @ax L A d ax ih =>
    have old := ih (fun c m=>small c (List.mem_cons_of_mem _ m))
    intro c m
    rcases List.mem_cons.mp m with rfl|q
    · refine ⟨soundAx ax,?_⟩
      intro f
      rcases ax with ⟨p,rfl⟩|⟨p,q,t,_,rfl⟩
      · exact rawNoRow h p f.1
      · exact rawNoPair h p q t f.1
    · exact old c q
  | @res L P N R d mp mn rule ih =>
    have old := ih (fun c m=>small c (List.mem_cons_of_mem _ m))
    intro c m
    rcases List.mem_cons.mp m with rfl|q
    · refine ⟨goodRes (old P mp).1 (old N mn).1 rule,?_⟩
      obtain ⟨v,_,_,eq⟩:=rule
      rintro ⟨_,u,sub⟩
      have pos:=firstParent eq
      have bound : P⊆two h u v := by
        intro l ml
        rcases Finset.mem_insert.mp (pos ml) with e|oldmem
        · exact Finset.mem_insert.mpr (Or.inl e)
        · exact Finset.mem_insert_of_mem (sub oldmem)
      exact (old P mp).2 (narrow (small P (List.mem_cons_of_mem _ mp)) (old P mp).1 bound)
    · exact old c q

theorem widthSix {π : List C} (d : IsDerivation (PHP 4 4) π) {h : H} (reached : target h∈π) :
    ∃c∈π, 6≤c.card := by
  classical
  by_contra no
  have sm : ∀ c∈π,c.card≤5 := by
    intro c m
    by_contra bad
    exact no ⟨c,m,by omega⟩
  apply (widthInvariant h d sm _ reached).2
  exact ⟨fun _ m=>m,(0,0),fun _ m=>Finset.mem_insert_of_mem m⟩
end PEqualNP.Outside.L_pcx_166_Column
