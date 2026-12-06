import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1731_aux

open scoped BigOperators
noncomputable section
namespace Stencil

abbrev D := ZMod 3

def signed (b : Bool) : D := if b then 1 else 2

theorem sig_ne (b : Bool) : signed b≠0 := by cases b <;> decide
theorem sig_neg (b : Bool) : -(signed b)=signed (!b) := by cases b <;> decide
theorem sig_flip (b : Bool) : (2:D)*signed b=signed (!b) := by cases b <;> decide
theorem sig_one (b : Bool) : decide (signed b=1)=b := by cases b <;> decide
theorem sig_inj : Function.Injective signed := by intro a b; cases a <;> cases b <;> decide
theorem sig_diff (b : Bool) : signed b≠signed (!b) := by cases b <;> decide
theorem sig_surj_nonzero (x : D) (hx : x≠0) : ∃ b : Bool,signed b=x := by
  fin_cases x
  · exact (hx rfl).elim
  · exact ⟨true,rfl⟩
  · exact ⟨false,rfl⟩

theorem third : ∀ g x : D,x≠0 → g≠0 → g≠x → g= -x := by decide +kernel

theorem square_digits : ∀ (a b p q : D),a≠0 → b≠0 →
    p≠a → p≠b → q≠ -a → q≠b → p≠q → p=a+b ∧ q= -a+b := by decide +kernel

theorem cube_digits : ∀ a b c t u : D,a≠0 → b≠0 → c≠0 →
    t≠a+b → t≠b+c → u≠ -a+b → u≠b+c → t≠u →
    t=a+b+c ∧ u= -a+b+c := by decide +kernel

theorem same2 : ∀ a b : Bool,signed a+signed b≠0 ↔ a=b := by decide +kernel
theorem same3 : ∀ a b c : Bool,signed a+signed b+signed c=0 ↔ a=b ∧ a=c := by decide +kernel
theorem nand3 : ∀ a b c : Bool,
    (¬(a=c ∧ a=false)) ∧ (¬(b=c ∧ b=false)) ∧ (¬(a=b ∧ a=c)) ↔ c=!(a && b) := by decide +kernel

section Points
variable {E : Type} [Fintype E] [DecidableEq E]
abbrev Point (E : Type) := E→D

def unit (i : E) (a : D) : Point E := fun j=>if j=i then a else 0
def edge (x y : Point E) : Prop := (Finset.univ.filter (fun i=>x i≠y i)).card=1
def linear (s : E→D) (x : Point E) : D := ∑ i,x i*s i

theorem point_unit (s : E→D) (i : E) (a : D) : linear s (unit i a)=a*s i := by
  unfold linear
  rw [Finset.sum_eq_single i]
  · simp [unit]
  · intro j _ hj
    simp [unit,hj]
  · simp

theorem point_zero (s : E→D) : linear s 0=0 := by simp [linear]

theorem point_add (s : E→D) (x y : Point E) : linear s (x+y)=linear s x+linear s y := by
  simp [linear,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem axis_edge (i : E) (a b : D) (h : a≠b) : edge (unit i a) (unit i b) := by
  have he : (Finset.univ.filter (fun j=>unit i a j≠unit i b j))={i} := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    by_cases e : j=i
    · simp [e,unit,h]
    · simp [e,unit]
  simp [edge,he]

theorem axis_zero (i : E) : unit i 0=0 := by funext j; simp [unit]

theorem edge_add (x y z : Point E) : edge (x+z) (y+z) ↔ edge x y := by
  unfold edge
  have he : Finset.univ.filter (fun j=>(x+z) j≠(y+z) j)=Finset.univ.filter (fun j=>x j≠y j) := by
    ext j
    simp
  rw [he]

theorem edge_coord (i j : E) (h : i≠j) (a b : D) (hb : b≠0) :
    edge (unit i a) (unit i a+unit j b) := by
  have e : edge 0 (unit j b) := by
    rw [←axis_zero j]
    exact axis_edge _ _ _ (Ne.symm hb)
  have hh := (edge_add 0 (unit j b) (unit i a)).2 e
  simpa only [zero_add,add_zero,add_comm] using hh

theorem point_proper (s : E→D) (hs : ∀ i,s i≠0) {x y : Point E} (he : edge x y) :
    linear s x≠linear s y := by
  unfold edge at he
  obtain ⟨j,h⟩ := Finset.card_eq_one.mp he
  have hJ : j ∈ Finset.univ.filter (fun i=>x i≠y i) := by rw [h]; exact Finset.mem_singleton_self _
  have hd : x j≠y j := (Finset.mem_filter.mp hJ).2
  have same (i : E) (hi : i≠j) : x i=y i := by
    by_contra hh
    have hi' : i ∈ Finset.univ.filter (fun i=>x i≠y i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩
    rw [h,Finset.mem_singleton] at hi'
    exact hi hi'
  intro hEq
  have hf : linear s x-linear s y=(x j-y j)*s j := by
    unfold linear
    rw [←Finset.sum_sub_distrib,Finset.sum_eq_single j]
    · ring
    · intro i _ hi
      rw [same i hi,sub_self]
    · simp
  rw [hEq,sub_self] at hf
  exact hd (sub_eq_zero.mp ((mul_eq_zero.mp hf.symm).resolve_right (hs j)))

end Points

section Patches
variable {E : Type} [Fintype E] [DecidableEq E]

def Axes : Finset (Point E) :=
  insert 0 ((Finset.univ : Finset (E×Bool)).image (fun i=>unit i.1 (signed i.2)))

theorem axis_mem (i : E) (a : Bool) : unit i (signed a) ∈ Axes := by
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i,a),Finset.mem_univ _,rfl⟩)

theorem axes_zero : (0 : Point E) ∈ Axes := Finset.mem_insert_self _ _

theorem axes_size : (Axes (E:=E)).card ≤ 1+2*Fintype.card E := by
  apply (Finset.card_insert_le _ _).trans
  have h := Finset.card_image_le
    (s:=(Finset.univ : Finset (E×Bool))) (f:=fun i=>unit i.1 (signed i.2))
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_bool] at h
  omega

def Sq (i j : E) (a : Bool) := unit i (signed a)+unit j (signed a)
def Sq' (i j : E) (a : Bool) := unit i (signed (!a))+unit j (signed a)
def Cu (i j k : E) (a : Bool) := Sq i j a+unit k (signed a)
def Cu' (i j k : E) (a : Bool) := Sq' i j a+unit k (signed a)

def patch (a : Bool) : List E→Finset (Point E)
  | [i,j] => {Sq i j a,Sq' i j a}
  | [i,j,k] => {Sq i j a,Sq' i j a,Sq j k a,Sq' j k a,Cu i j k a,Cu' i j k a}
  | _ => ∅

theorem patch_size (a : Bool) : ∀ l : List E,(patch a l).card ≤ 2*l.length := by
  rintro (_|⟨i,_|⟨j,_|⟨k,_|⟨l,L⟩⟩⟩⟩)
  · simp [patch]
  · simp [patch]
  · have he := Finset.card_insert_le (Sq i j a) ({Sq' i j a} : Finset (Point E))
    simp only [Finset.card_singleton] at he
    exact he.trans (by change 2 ≤ 4; decide)
  · have h₁ := Finset.card_insert_le (Sq i j a) {Sq' i j a,Sq j k a,Sq' j k a,Cu i j k a,Cu' i j k a}
    have h₂ := Finset.card_insert_le (Sq' i j a) {Sq j k a,Sq' j k a,Cu i j k a,Cu' i j k a}
    have h₃ := Finset.card_insert_le (Sq j k a) {Sq' j k a,Cu i j k a,Cu' i j k a}
    have h₄ := Finset.card_insert_le (Sq' j k a) {Cu i j k a,Cu' i j k a}
    have h₅ := Finset.card_insert_le (Cu i j k a) {Cu' i j k a}
    rw [Finset.card_singleton] at h₅
    change ({Sq i j a,Sq' i j a,Sq j k a,Sq' j k a,Cu i j k a,Cu' i j k a}:Finset (Point E)).card ≤ 6
    omega
  · simp [patch]

def Proper (U : Finset (Point E)) (f : Point E→D) :=
  ∀ x ∈ U,∀ y ∈ U,edge x y→f x≠f y

theorem proper_symm {U : Finset (Point E)} {f : Point E→D} (h : Proper U f) {x y : Point E}
    (hx : x ∈ U) (hy : y ∈ U) (he : edge y x) : f x≠f y :=
  (h y hy x hx he).symm

theorem axis_known {U : Finset (Point E)} {f : Point E→D}
    (hU : Axes ⊆ U) (hf : Proper U f) (h0 : f 0=0) (i : E) (a : Bool) :
    f (unit i (signed a))=signed a*f (unit i 1) := by
  cases a
  · have hi : f (unit i 1)≠0 := by
      have h := hf (unit i 1) (hU (axis_mem i true)) 0 (hU axes_zero)
        (by rw [←axis_zero i]; exact axis_edge _ _ _ (by decide))
      rwa [h0] at h
    have hj : f (unit i 2)≠0 := by
      have h := hf (unit i 2) (hU (axis_mem i false)) 0 (hU axes_zero)
        (by rw [←axis_zero i]; exact axis_edge _ _ _ (by decide))
      rwa [h0] at h
    have hd := hf (unit i 2) (hU (axis_mem i false)) (unit i 1) (hU (axis_mem i true))
      (axis_edge _ _ _ (by decide))
    change f (unit i 2)=2*f (unit i 1)
    rw [third _ _ hi hj hd]
    have he : (2:D)=-1 := by decide
    rw [he,neg_one_mul]
  · change f (unit i 1)=1*f (unit i 1)
    rw [one_mul]

theorem square_known {U : Finset (Point E)} {f : Point E→D}
    (hU : Axes ⊆ U) (hf : Proper U f) (h0 : f 0=0)
    (i j : E) (b : Bool) (h₁ : Sq i j b ∈ U) (h₂ : Sq' i j b ∈ U) :
    f (Sq i j b)=linear (fun i=>f (unit i 1)) (Sq i j b) ∧
    f (Sq' i j b)=linear (fun i=>f (unit i 1)) (Sq' i j b) := by
  let a := signed b
  let x := unit i a
  let x' := unit i (signed (!b))
  let y := unit j a
  have hx : x ∈ U := hU (axis_mem _ b)
  have hx' : x' ∈ U := hU (axis_mem _ (!b))
  have hy : y ∈ U := hU (axis_mem _ b)
  have ladd (t v : Point E) (q : E) (a : D) (ha : a≠0) (hq : v=unit q a) :
      edge t (t+v) := by
    subst v
    have he : edge 0 (unit q a) := by rw [←axis_zero q]; exact axis_edge _ _ _ ha.symm
    simpa only [zero_add,add_zero,add_comm] using (edge_add 0 _ t).2 he
  have hX : f x≠0 := by
    have h := hf 0 (hU axes_zero) x hx (by rw [←axis_zero i]; exact axis_edge _ _ _ (sig_ne b).symm)
    simpa only [h0,ne_comm] using h
  have hY : f y≠0 := by
    have h := hf 0 (hU axes_zero) y hy (by rw [←axis_zero j]; exact axis_edge _ _ _ (sig_ne b).symm)
    simpa only [h0,ne_comm] using h
  have hXX : f x'= -(f x) := by
    change f (unit i (signed (!b)))= -(f (unit i (signed b)))
    rw [axis_known hU hf h0 i (!b),axis_known hU hf h0 i b,←sig_neg,neg_mul]
  have e₁ : f (Sq i j b)≠f x := proper_symm hf h₁ hx (ladd x y j a (sig_ne b) rfl)
  have e₂ : f (Sq i j b)≠f y := proper_symm hf h₁ hy
    (by change edge y (x+y); rw [add_comm x y]; exact ladd y x i a (sig_ne b) rfl)
  have e₃ : f (Sq' i j b)≠ -(f x) := by
    rw [←hXX]
    exact proper_symm hf h₂ hx' (ladd x' y j a (sig_ne b) rfl)
  have e₄ : f (Sq' i j b)≠f y := proper_symm hf h₂ hy
    (by change edge y (x'+y); rw [add_comm x' y]; exact ladd y x' i _ (sig_ne (!b)) rfl)
  have e₅ : f (Sq i j b)≠f (Sq' i j b) := hf _ h₁ _ h₂
    ((edge_add x x' y).2 (axis_edge i _ _ (sig_diff b)))
  obtain ⟨hP,hQ⟩ := square_digits (f x) (f y) _ _ hX hY e₁ e₂ e₃ e₄ e₅
  change _=linear _ (x+y) ∧ _=linear _ (x'+y)
  rw [hP,hQ,←hXX,point_add,point_add,point_unit,point_unit,point_unit]
  change f (unit i (signed b))+f (unit j (signed b))=_ ∧ f (unit i (signed (!b)))+f (unit j (signed b))=_
  rw [axis_known hU hf h0 i b,axis_known hU hf h0 j b,axis_known hU hf h0 i (!b)]
  exact ⟨rfl,rfl⟩

theorem cube_known {U : Finset (Point E)} {f : Point E→D}
    (hU : Axes ⊆ U) (hf : Proper U f) (h0 : f 0=0)
    (i j k : E) (b : Bool) (hP : patch b [i,j,k] ⊆ U) :
    f (Cu i j k b)=linear (fun i=>f (unit i 1)) (Cu i j k b) ∧
    f (Cu' i j k b)=linear (fun i=>f (unit i 1)) (Cu' i j k b) := by
  have hv₁ := hP (by simp [patch] : Sq i j b ∈ patch b [i,j,k])
  have hv₂ := hP (by simp [patch] : Sq' i j b ∈ patch b [i,j,k])
  have hv₃ := hP (by simp [patch] : Sq j k b ∈ patch b [i,j,k])
  have hv₄ := hP (by simp [patch] : Sq' j k b ∈ patch b [i,j,k])
  have ht := hP (by simp [patch] : Cu i j k b ∈ patch b [i,j,k])
  have hu := hP (by simp [patch] : Cu' i j k b ∈ patch b [i,j,k])
  have s₁ := square_known hU hf h0 i j b hv₁ hv₂
  have s₂ := square_known hU hf h0 j k b hv₃ hv₄
  let s (i : E) := f (unit i 1)
  let a := signed b
  let x := a*s i
  let y := a*s j
  let z := a*s k
  have nz (i : E) : s i≠0 := by
    have h := hf (unit i 1) (hU (axis_mem i true)) 0 (hU axes_zero)
      (by rw [←axis_zero i]; exact axis_edge _ _ _ (by decide))
    simpa only [h0] using h
  have no (i : E) : a*s i≠0 := mul_ne_zero (sig_ne b) (nz i)
  have hp₁ : f (Sq i j b)=x+y := by rw [s₁.1,Sq,point_add,point_unit,point_unit]
  have hp₂ : f (Sq' i j b)= -x+y := by rw [s₁.2,Sq',point_add,point_unit,point_unit,←sig_neg,neg_mul]
  have hp₃ : f (Sq j k b)=y+z := by rw [s₂.1,Sq,point_add,point_unit,point_unit]
  have ladder (v : Point E) (i : E) (b : Bool) : edge v (v+unit i (signed b)) := by
    have e : edge 0 (unit i (signed b)) := by rw [←axis_zero i]; exact axis_edge _ _ _ (sig_ne b).symm
    simpa only [zero_add,add_zero,add_comm] using (edge_add 0 _ v).2 e
  have d₁ : f (Cu i j k b)≠x+y := hp₁ ▸ proper_symm hf ht hv₁ (ladder _ k b)
  have d₂ : f (Cu i j k b)≠y+z := by
    rw [←hp₃]
    apply proper_symm hf ht hv₃
    have h := ladder (Sq j k b) i b
    simpa only [Cu,Sq,add_assoc,add_left_comm,add_comm] using h
  have d₃ : f (Cu' i j k b)≠ -x+y := hp₂ ▸ proper_symm hf hu hv₂ (ladder _ k b)
  have d₄ : f (Cu' i j k b)≠y+z := by
    rw [←hp₃]
    apply proper_symm hf hu hv₃
    have h := ladder (Sq j k b) i (!b)
    simpa only [Cu',Sq,Sq',add_assoc,add_left_comm,add_comm] using h
  have d₅ : f (Cu i j k b)≠f (Cu' i j k b) := hf _ ht _ hu
    (by
      unfold Cu Cu' Sq Sq'
      exact (edge_add _ _ _).2 ((edge_add _ _ _).2
        (axis_edge _ _ _ (sig_diff b))))
  obtain ⟨hT,hU'⟩ := cube_digits x y z _ _ (no i) (no j) (no k) d₁ d₂ d₃ d₄ d₅
  constructor
  · rw [hT]
    simp [Cu,Sq,point_add,point_unit,x,y,z,s,a]
  · rw [hU']
    simp [Cu',Sq',point_add,point_unit,x,y,z,s,a,(sig_neg b).symm,neg_mul]

end Patches
end Stencil

namespace Stencil

section Host

variable {E J : Type} [Fintype E] [DecidableEq E] [Fintype J] [DecidableEq J]

def starPoint : Bool→List E→Point E
  | _,[] => 0
  | b,[i] => unit i (signed b)
  | b,[i,j] => Sq i j b
  | b,[i,j,k] => Cu i j k b
  | _,_ => 0

theorem star_get (b : Bool) (L : List E) (h : L.Nodup) (hl : L.length ≤ 3) (i : E) :
    starPoint b L i=if i ∈ L then signed b else 0 := by
  rcases L with _|⟨a,_|⟨c,_|⟨e,_|⟨v,L⟩⟩⟩⟩
  · simp [starPoint]
  · simp [starPoint,unit]
  · simp only [List.nodup_cons,List.mem_singleton] at h
    by_cases hA : i=a <;> by_cases hC : i=c <;> simp_all [starPoint,Sq,unit,Pi.add_apply]
  · simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or, true_and] at h
    by_cases hA : i=a <;> by_cases hC : i=c <;> by_cases hE : i=e <;>
      simp_all [starPoint,Cu,Sq,unit,Pi.add_apply]
  · simp at hl
    omega

def host (stars : J→List E) (sign : J→Bool) : Finset (Point E) :=
  Axes ∪ Finset.univ.biUnion (fun j=>patch (sign j) (stars j))

theorem host_axes (stars : J→List E) (sign : J→Bool) : Axes ⊆ host stars sign :=
  Finset.subset_union_left

theorem host_patch (stars : J→List E) (sign : J→Bool) (j : J) :
    patch (sign j) (stars j) ⊆ host stars sign := by
  intro x hx
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hx⟩)

theorem host_star (stars : J→List E) (sign : J→Bool) (j : J) :
    starPoint (sign j) (stars j) ∈ host stars sign := by
  have hAx := host_axes stars sign
  have hP := host_patch stars sign j
  rcases h : stars j with _|⟨a,_|⟨b,_|⟨c,_|⟨d,L⟩⟩⟩⟩
  · apply hAx
    exact axes_zero
  · apply hAx
    exact axis_mem _ _
  · apply hP
    rw [h]
    simp [starPoint,patch]
  · apply hP
    rw [h]
    simp [starPoint,patch]
  · apply hAx
    exact axes_zero

theorem host_size (stars : J→List E) (sign : J→Bool)
    (hl : (∑ j,(stars j).length)=2*Fintype.card E) :
    (host stars sign).card ≤ 1+6*Fintype.card E := by
  have ha := axes_size (E:=E)
  have hf : (Finset.univ.biUnion (fun j=>patch (sign j) (stars j))).card ≤ ∑ j,2*(stars j).length :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun j _=>patch_size _ _))
  rw [←Finset.mul_sum,hl] at hf
  have he : (host stars sign).card ≤ (Axes (E:=E)).card+(Finset.univ.biUnion (fun j=>patch (sign j) (stars j))).card :=
    Finset.card_union_le _ _
  omega

theorem uniquely_linear (stars : J→List E) (sign : J→Bool) (f : Point E→D)
    (hf : Proper (host stars sign) f) (h0 : f 0=0) (x : Point E) (hx : x ∈ host stars sign) :
    f x=linear (fun e=>f (unit e 1)) x := by
  have hAx := host_axes stars sign
  have hP := host_patch stars sign
  have one (i j : E) (b : Bool) (hA : Sq i j b ∈ host stars sign) (hB : Sq' i j b ∈ host stars sign) :=
    square_known hAx hf h0 i j b hA hB
  rcases Finset.mem_union.mp hx with h|h
  · rcases Finset.mem_insert.mp h with rfl|hx
    · rw [h0,point_zero]
    · obtain ⟨⟨i,b⟩,_,rfl⟩ := Finset.mem_image.mp hx
      exact (axis_known hAx hf h0 i b).trans (point_unit (fun e=>f (unit e 1)) i (signed b)).symm
  · obtain ⟨j,_,hQ⟩ := Finset.mem_biUnion.mp h
    let b := sign j
    rcases hL : stars j with _|⟨i,_|⟨k,_|⟨l,_|⟨d,L⟩⟩⟩⟩
    · simp [hL,patch] at hQ
    · simp [hL,patch] at hQ
    · have hs : patch b [i,k] ⊆ host stars sign := by
        simpa only [←hL] using hP j
      have hLin := one i k b (hs (by simp [patch])) (hs (by simp [patch]))
      rw [hL] at hQ
      simp only [patch,Finset.mem_insert,Finset.mem_singleton] at hQ
      rcases hQ with rfl|rfl
      · exact hLin.1
      · exact hLin.2
    · have hs : patch b [i,k,l] ⊆ host stars sign := by simpa only [←hL] using hP j
      have h₁ := one i k b (hs (by simp [patch])) (hs (by simp [patch]))
      have h₂ := one k l b (hs (by simp [patch])) (hs (by simp [patch]))
      have h₃ := cube_known hAx hf h0 i k l b hs
      rw [hL] at hQ
      simp only [patch,Finset.mem_insert,Finset.mem_singleton] at hQ
      rcases hQ with rfl|rfl|rfl|rfl|rfl|rfl
      · exact h₁.1
      · exact h₁.2
      · exact h₂.1
      · exact h₂.2
      · exact h₃.1
      · exact h₃.2
    · simp [hL,patch] at hQ

def legalColor (U : Finset (Point E)) (hz : (0:Point E) ∈ U) (f : U→D) : Prop :=
  f ⟨0,hz⟩=0 ∧ ∀ x y : U,edge x.val y.val→f x≠f y

def clamp (U : Finset (Point E)) (c : U→D) (x : Point E) : D :=
  if hx : x ∈ U then c ⟨x,hx⟩ else 0

theorem clamp_in (U : Finset (Point E)) (c : U→D) (x : Point E) (hx : x ∈ U) :
    clamp U c x=c ⟨x,hx⟩ := dif_pos hx

abbrev HostColors (stars : J→List E) (sign : J→Bool) :=
  {c : host stars sign→D // legalColor (host stars sign) (host_axes _ _ axes_zero) c}

def colorMap (stars : J→List E) (sign : J→Bool) : (E→Bool)≃HostColors stars sign := by
  let U := host stars sign
  let render (b : E→Bool) : HostColors stars sign :=
    ⟨fun x=>linear (fun j=>signed (b j)) x.val,
      point_zero _,fun x y h=>point_proper _ (fun j=>sig_ne _) h⟩
  refine Equiv.ofBijective render ⟨?_,?_⟩
  · intro b c he
    funext i
    apply sig_inj
    let x : U := ⟨unit i 1,host_axes _ _ (axis_mem i true)⟩
    have h := congrArg (fun c : HostColors stars sign=>c.val x) he
    change linear (fun j=>signed (b j)) (unit i 1)=linear (fun j=>signed (c j)) (unit i 1) at h
    simpa only [point_unit,one_mul] using h
  · intro c
    let f := clamp U c.val
    have h0 : f 0=0 := (clamp_in _ _ _ (host_axes _ _ axes_zero)).trans c.property.1
    have hf : Proper U f := by
      intro x hx y hy h
      change clamp U c.val x≠clamp U c.val y
      rw [clamp_in _ _ _ hx,clamp_in _ _ _ hy]
      exact c.property.2 _ _ h
    have nz (i : E) : f (unit i 1)≠0 := by
      have h := hf _ (host_axes _ _ (axis_mem i true)) 0 (host_axes _ _ axes_zero)
        (by rw [←axis_zero i]; exact axis_edge _ _ _ (by decide))
      rwa [h0] at h
    choose b hb using fun i=>sig_surj_nonzero _ (nz i)
    refine ⟨b,Subtype.ext (funext fun x=>?_ )⟩
    change linear (fun i=>signed (b i)) x.val=c.val x
    simp only [hb]
    exact (uniquely_linear stars sign f hf h0 _ x.property).symm.trans (clamp_in _ _ _ x.property)

theorem colorMap_apply (stars : J→List E) (sign : J→Bool) (u : E→Bool) (x : host stars sign) :
    (colorMap stars sign u).val x=linear (fun i=>signed (u i)) x.val := rfl

theorem star_value (stars : J→List E) (sign : J→Bool) (j : J) (u : E→Bool)
    (hn : (stars j).Nodup) (hl : (stars j).length ≤ 3) :
    (colorMap stars sign u).val ⟨starPoint (sign j) (stars j),host_star stars sign j⟩ =
      ∑ e ∈ (stars j).toFinset,signed (sign j)*signed (u e) := by
  rw [colorMap_apply,linear]
  simp only [star_get _ _ hn hl,ite_mul,zero_mul,←Finset.sum_filter]
  congr 1
  ext e
  simp

end Host
end Stencil

namespace Wiring

open scoped Classical

abbrev Wire (d g : ℕ) := Fin (d+g+1)
abbrev Clause (g : ℕ) := Fin g × Fin 3
abbrev Occ (g : ℕ) := Clause g × Fin 3

def gateName {d g : ℕ} (i : Fin g) : Wire d g := (i.natAdd d).succ
def inputName {d g : ℕ} (i : Fin d) : Wire d g := (i.castAdd g).succ

def literal {d g : ℕ} (a b : Fin g→Wire d g) (i : Fin g) (j k : Fin 3) : Wire d g :=
  if j=0 then ![a i,gateName i,0] k
  else if j=1 then ![b i,gateName i,0] k
  else ![a i,b i,gateName i] k

def tagOf {d g : ℕ} (a b : Fin g→Wire d g) (o : Occ g) : Wire d g :=
  literal a b o.1.1 o.1.2 o.2

section Graph

variable {d g : ℕ} (f : Occ g→Wire d g)

def ways (w : Wire d g) : Finset (Occ g) :=
  Finset.univ.filter (fun o=>f o=w)

def width (w : Wire d g) : ℕ := (ways f w).card

abbrev Slot := Σ w : Wire d g, Fin (width f w)
abbrev Copy := Σ w : Wire d g, Fin (width f w+1)

def slotEquiv : Occ g≃Slot f := (Equiv.sigmaFiberEquiv f).symm.trans
  (Equiv.sigmaCongrRight (fun w=>Fintype.equivFinOfCardEq (by simp [ways,width,Fintype.card_subtype])))

theorem slot_wire (q : Occ g) : (slotEquiv f q).1=f q := rfl

theorem slot_read (q : Slot f) : f ((slotEquiv f).symm q)=q.1 := by
  rw [←slot_wire f,Equiv.apply_symm_apply]

abbrev Left := Wire d g ⊕ Copy f
abbrev Right := Wire d g ⊕ Slot f ⊕ Clause g
abbrev Vertex := Left f ⊕ Right f
abbrev Edge := (Wire d g×Bool) ⊕ (Slot f×Bool) ⊕ Occ g

def eltRead (w : Wire d g) (b : Bool) : Edge f := .inl (w,b)
def eltChain (w : Wire d g) (j : Fin (width f w)) (b : Bool) : Edge f := .inr (.inl (⟨w,j⟩,b))
def eltOcc (q : Occ g) : Edge f := .inr (.inr q)

def rootNode (w : Wire d g) : Left f := .inr ⟨w,0⟩
def copyNode (w : Wire d g) (j : Fin (width f w+1)) : Left f := .inr ⟨w,j⟩
def readNode (w : Wire d g) : Vertex f := .inl (.inl w)

def leftOf : Edge f→Left f
  | .inl (w,b) => if b then .inl w else rootNode f w
  | .inr (.inl (⟨w,j⟩,b)) => copyNode f w (if b then j.succ else j.castSucc)
  | .inr (.inr q) => copyNode f (slotEquiv f q).1 (slotEquiv f q).2.succ

def rightOf : Edge f→Right f
  | .inl (w,_) => .inl w
  | .inr (.inl (s,_)) => .inr (.inl s)
  | .inr (.inr q) => .inr (.inr q.1)

def Lof (e : Edge f) : Vertex f := .inl (leftOf f e)
def Rof (e : Edge f) : Vertex f := .inr (rightOf f e)
def sideOf : Vertex f→Bool := Sum.elim (fun _=>false) (fun _=>true)

theorem lNEr (e : Edge f) : Lof f e≠Rof f e := by simp [Lof,Rof]

theorem node_index (w w' : Wire d g) (i : Fin (width f w+1)) (j : Fin (width f w'+1)) :
    copyNode f w i=copyNode f w' j ↔ w=w' ∧ i.val=j.val := by
  constructor
  · intro h
    have he := Sum.inr.inj h
    exact ⟨congrArg Sigma.fst he,congrArg (fun p : Copy f=>p.2.val) he⟩
  · rintro ⟨rfl,h⟩
    exact congrArg (copyNode f w) (Fin.ext h)

theorem endpoints_inj : Function.Injective (fun e : Edge f=>(Lof f e,Rof f e)) := by
  intro e e' he
  have hR : rightOf f e=rightOf f e' := Sum.inr.inj (congrArg Prod.snd he)
  have hL : leftOf f e=leftOf f e' := Sum.inl.inj (congrArg Prod.fst he)
  rcases e with ⟨w,b⟩|⟨⟨w,i⟩,b⟩|o <;> rcases e' with ⟨w',b'⟩|⟨⟨w',i'⟩,b'⟩|o' <;>
    simp only [rightOf,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl] at hR
  · subst w'
    congr 2
    cases b <;> cases b' <;> simp [leftOf,rootNode] at hL ⊢
  · have hw := congrArg Sigma.fst hR
    dsimp only at hw
    subst w'
    have hi : i=i' := Fin.ext (congrArg (fun p : Slot f=>p.2.val) hR)
    subst i'
    have hb : b=b' := by
      cases b <;> cases b' <;> simp [leftOf,node_index] at hL ⊢
      all_goals omega
    rw [hb]
  · have h := (node_index f _ _ _ _).1 hL
    have heq : slotEquiv f o=slotEquiv f o' := by
      rcases he₀ : slotEquiv f o with ⟨w,i⟩
      rcases he₁ : slotEquiv f o' with ⟨w',j⟩
      rw [he₀,he₁] at h
      obtain ⟨hw,hi⟩ := h
      dsimp only at hw hi
      subst w'
      have e : i=j := Fin.ext (by simpa using hi)
      subst j
      rfl
    exact congrArg (eltOcc f) ((slotEquiv f).injective heq)

def prior (w : Wire d g) (i : Fin (width f w+1)) (h : i.val≠0) : Fin (width f w) :=
  ⟨i.val-1,by have:=i.isLt; omega⟩

def onward (w : Wire d g) (i : Fin (width f w+1)) (h : i.val < width f w) : Fin (width f w) := ⟨i.val,h⟩

def copyStar (w : Wire d g) (i : Fin (width f w+1)) : List (Edge f) :=
  (if h : i.val=0 then [eltRead f w false]
    else [eltChain f w (prior f w i h) true,eltOcc f ((slotEquiv f).symm ⟨w,prior f w i h⟩)]) ++
    (if h : i.val < width f w then [eltChain f w (onward f w i h) false] else [])

def leftStar : Left f→List (Edge f)
  | .inl w => [eltRead f w true]
  | .inr ⟨w,i⟩ => copyStar f w i

def rightStar : Right f→List (Edge f)
  | .inl w => [eltRead f w true,eltRead f w false]
  | .inr (.inl ⟨w,i⟩) => [eltChain f w i false,eltChain f w i true]
  | .inr (.inr q) => List.ofFn (fun j : Fin 3=>eltOcc f (q,j))

def star : Vertex f→List (Edge f) := Sum.elim (leftStar f) (rightStar f)

theorem prior_val (w : Wire d g) (i : Fin (width f w+1)) (h : i.val≠0) :
    (prior f w i h).succ=i := Fin.ext (by change i.val-1+1=i.val; omega)

theorem onward_val (w : Wire d g) (i : Fin (width f w+1)) (h : i.val < width f w) :
    (onward f w i h).castSucc=i := Fin.ext rfl

theorem belong_left (e : Edge f) (v : Left f) : e ∈ leftStar f v ↔ leftOf f e=v := by
  rcases v with w|⟨w,i⟩
  · rcases e with ⟨z,b⟩|⟨⟨z,j⟩,b⟩|q
    · cases b <;> simp [leftOf,leftStar,eltRead,rootNode]
    · simp [leftOf,leftStar,eltRead,copyNode]
    · simp [leftOf,leftStar,eltRead,copyNode]
  · change e ∈ copyStar f w i ↔ leftOf f e=copyNode f w i
    constructor
    · intro hE
      simp only [copyStar,List.mem_append] at hE
      rcases hE with hE|hE
      · by_cases h0 : i.val=0
        · rw [dif_pos h0] at hE
          obtain rfl := List.mem_singleton.mp hE
          exact congrArg (copyNode f w) (Fin.ext (by simp [h0]))
        · rw [dif_neg h0] at hE
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hE
          rcases hE with rfl|rfl
          · change copyNode f w (prior f w i h0).succ=copyNode f w i
            rw [prior_val]
          · change copyNode f ((slotEquiv f) ((slotEquiv f).symm ⟨w,prior f w i h0⟩)).1
              ((slotEquiv f) ((slotEquiv f).symm ⟨w,prior f w i h0⟩)).2.succ=copyNode f w i
            rw [Equiv.apply_symm_apply,prior_val]
      · by_cases ht : i.val < width f w
        · rw [dif_pos ht] at hE
          obtain rfl := List.mem_singleton.mp hE
          exact congrArg (copyNode f w) (onward_val f w i ht)
        · rw [dif_neg ht] at hE
          exact (List.not_mem_nil hE).elim
    · intro hE
      unfold copyStar
      rcases e with ⟨z,b⟩|⟨⟨z,j⟩,b⟩|q
      · cases b
        · have hh := (node_index f _ _ _ _).1 hE
          obtain ⟨hz,hi⟩ := hh
          subst z
          have h0 : i.val=0 := hi.symm
          rw [dif_pos h0]
          exact List.mem_append_left _ (by simp [eltRead])
        · contradiction
      · cases b
        · have hh := (node_index f _ _ _ _).1 hE
          obtain ⟨hz,hi⟩ := hh
          subst z
          have hi' : i.val < width f w := hi ▸ j.isLt
          have hEq : onward f w i hi'=j := Fin.ext hi.symm
          rw [dif_pos hi',hEq]
          exact List.mem_append_right _ (by simp [eltChain])
        · have hh := (node_index f _ _ _ _).1 hE
          obtain ⟨hz,hi⟩ := hh
          subst z
          have h0 : i.val≠0 := by change j.val+1=i.val at hi; omega
          have hEq : prior f w i h0=j := Fin.ext (by change i.val-1=j.val; change j.val+1=i.val at hi; omega)
          rw [dif_neg h0,hEq]
          exact List.mem_append_left _ (by simp [eltChain])
      · have hh := (node_index f _ _ _ _).1 hE
        generalize e : slotEquiv f q=s at hh
        rcases s with ⟨z',j'⟩
        obtain ⟨hz,hi⟩ := hh
        change z'=w at hz
        subst z'
        have h0 : i.val≠0 := by change j'.val+1=i.val at hi; omega
        have hEq : prior f w i h0=j' := Fin.ext (by change i.val-1=j'.val; change j'.val+1=i.val at hi; omega)
        have e' : (slotEquiv f).symm ⟨w,j'⟩=q := (slotEquiv f).symm_apply_eq.mpr e.symm
        rw [dif_neg h0,hEq,e']
        exact List.mem_append_left _ (by simp [eltOcc])

theorem belong_right (e : Edge f) (v : Right f) : e ∈ rightStar f v ↔ rightOf f e=v := by
  rcases v with w|⟨w,i⟩|q
  · rcases e with ⟨z,b⟩|⟨⟨z,j⟩,b⟩|o
    · cases b <;> simp [rightOf,rightStar,eltRead]
    · simp [rightOf,rightStar,eltRead]
    · simp [rightOf,rightStar,eltRead]
  · rcases e with ⟨z,b⟩|⟨⟨z,j⟩,b⟩|o
    · simp [rightOf,rightStar,eltChain]
    · cases b <;> simp [rightOf,rightStar,eltChain]
    · simp [rightOf,rightStar,eltChain]
  · rcases e with ⟨z,b⟩|⟨⟨z,j⟩,b⟩|⟨o,i⟩
    · simp [rightOf,rightStar,List.mem_ofFn,eltOcc]
    · simp [rightOf,rightStar,List.mem_ofFn,eltOcc]
    · fin_cases i <;> simp [rightOf,rightStar,List.mem_ofFn,eltOcc]

theorem star_mem (v : Vertex f) (e : Edge f) : e ∈ star f v ↔ Lof f e=v ∨ Rof f e=v := by
  cases v <;> simp [star,Lof,Rof,belong_left,belong_right]

theorem star_nodup (v : Vertex f) : (star f v).Nodup := by
  rcases v with (w|⟨w,i⟩)|(w|⟨w,i⟩|q)
  · simp [star,leftStar,eltRead]
  · change (copyStar f w i).Nodup
    unfold copyStar
    by_cases h0 : i.val=0 <;> by_cases ht : i.val < width f w
    · rw [dif_pos h0,dif_pos ht]; simp [eltRead,eltChain]
    · rw [dif_pos h0,dif_neg ht]; simp
    · rw [dif_neg h0,dif_pos ht]; simp [eltChain,eltOcc]
    · rw [dif_neg h0,dif_neg ht]; simp [eltChain,eltOcc]
  · simp [star,rightStar,eltRead]
  · simp [star,rightStar,eltChain]
  · change (List.ofFn (fun j : Fin 3=>eltOcc f (q,j))).Nodup
    exact List.nodup_ofFn.mpr (fun i j h=>congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj h)))

theorem star_short (v : Vertex f) : (star f v).length ≤ 3 := by
  rcases v with (w|⟨w,i⟩)|(w|⟨w,i⟩|q)
  · simp [star,leftStar]
  · change (copyStar f w i).length ≤ 3
    unfold copyStar
    split <;> split <;> simp
  · simp [star,rightStar]
  · simp [star,rightStar]
  · simp [star,rightStar]

theorem star_degree (v : Vertex f) :
    (star f v).length=(Finset.univ.filter (fun e=>Lof f e=v ∨ Rof f e=v)).card := by
  have he : (star f v).toFinset=Finset.univ.filter (fun e=>Lof f e=v ∨ Rof f e=v) := by
    ext e
    simp only [List.mem_toFinset,star_mem,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [←he,List.toFinset_card_of_nodup (star_nodup f v)]

theorem incidence_total : (∑ v,(star f v).length)=2*Fintype.card (Edge f) := by
  letI : ∀ P : Prop,Decidable P := Classical.propDecidable
  simp_rw [star_degree,Finset.card_filter]
  rw [Finset.sum_comm]
  have h (e : Edge f) : (∑ v,if Lof f e=v ∨ Rof f e=v then (1:ℕ) else 0)=2 := by
    let p (v : Vertex f) := Lof f e=v ∨ Rof f e=v
    change (∑ v : Vertex f,if p v then (1:ℕ) else 0)=2
    have he : Finset.univ.filter p={Lof f e,Rof f e} := by
      ext v
      simp [p,eq_comm]
    have hc : (Finset.univ.filter p).card=2 := by rw [he,Finset.card_pair (lNEr f e)]
    exact (Finset.card_filter _ _).symm.trans hc
  calc
    _ = ∑ _ : Edge f,(2:ℕ) := Finset.sum_congr rfl (fun e _=>h e)
    _ = _ := by simp [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.mul_comm]

theorem fCard_slot : Fintype.card (Slot f)=9*g := by
  rw [←Fintype.card_congr (slotEquiv f)]
  simp [Occ,Clause,Fintype.card_prod]
  ring

theorem fCard_edge : Fintype.card (Edge f)=2*(d+g+1)+27*g := by
  have h : Fintype.card (Occ g)=9*g := (Fintype.card_congr (slotEquiv f)).trans (fCard_slot f)
  simp only [Edge,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,fCard_slot,h]
  ring

theorem fCard_vertex : Fintype.card (Vertex f)=3*(d+g+1)+21*g := by
  have hC : Fintype.card (Copy f)=Fintype.card (Slot f)+(d+g+1) := by
    simp [Copy,Slot,Fintype.card_sigma,Fintype.card_fin,Finset.sum_add_distrib]
  simp only [Vertex,Left,Right,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Clause,hC,fCard_slot]
  ring

end Graph
end Wiring

namespace Wiring

open Stencil
open scoped Classical

section Logic
variable {d g : ℕ} (f : Occ g→Wire d g)

def boardSign (v : Vertex f) : Bool := !(sideOf f v)

def scoreLocal (b : Edge f→Bool) (v : Vertex f) : D :=
  ∑ e ∈ (star f v).toFinset,signed (boardSign f v)*signed (b e)

def allowed (out : Wire d g) (v : Vertex f) (x : D) : Bool :=
  match v with
  | .inl (.inl w) => decide (x≠0 ∧ (w=0→x=2) ∧ (w=out→x=1))
  | .inl (.inr k) =>
    if (copyStar f k.1 k.2).length=3 then decide (x=0)
    else if (copyStar f k.1 k.2).length=2 then decide (x≠0) else true
  | .inr _ => decide (x≠0)

theorem cubic_rule (out : Wire d g) (v : Vertex f) (h : (star f v).length=3) :
    (∀ j,allowed f out v j=decide (j=0)) ∨
    (∀ j,allowed f out v j=decide (j≠0)) := by
  rcases v with (w|w)|(w|w|w)
  · simp [star,leftStar] at h
  · left
    intro j
    have he : (copyStar f w.1 w.2).length=3 := h
    simp [allowed,he]
  · right; intro j; rfl
  · right; intro j; rfl
  · right; intro j; rfl

theorem sum_list {X : Type} [DecidableEq X] (L : List X) (hn : L.Nodup) (g : X→D) :
    (∑ i ∈ L.toFinset,g i)=(L.map g).sum := by
  induction L with
  | nil => simp
  | cons a p ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp hn
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using ha),List.map_cons,List.sum_cons,ih hn]

theorem raw_score (b : Edge f→Bool) (v : Vertex f) :
    scoreLocal f b v=signed (boardSign f v)*((star f v).map (fun e=>signed (b e))).sum := by
  unfold scoreLocal
  rw [←Finset.mul_sum,sum_list _ (star_nodup f v)]

theorem score_read (b : Edge f→Bool) (w : Wire d g) :
    scoreLocal f b (readNode f w)=signed (b (eltRead f w true)) := by
  rw [raw_score]
  simp [readNode,star,leftStar,boardSign,sideOf,signed]

theorem project_read (b : Edge f→Bool) (w out : Wire d g) :
    allowed f out (readNode f w) (scoreLocal f b (readNode f w))=true ↔
      (w=0→b (eltRead f w true)=false) ∧ (w=out→b (eltRead f w true)=true) := by
  rw [score_read]
  cases h : b (eltRead f w true) <;>
    simp [allowed,readNode,signed,h,show (2:D)≠0 by decide,show (2:D)≠1 by decide,show (1:D)≠2 by decide]

theorem sub_read_rule (b : Edge f→Bool) (w out : Wire d g) :
    allowed f out (.inr (.inl w)) (scoreLocal f b (.inr (.inl w)))=true ↔
      b (eltRead f w true)=b (eltRead f w false) := by
  rw [raw_score]
  simp only [allowed,boardSign,sideOf,Sum.elim_inr,Bool.not_true,star,rightStar,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rw [decide_eq_true_eq,mul_ne_zero_iff]
  exact ⟨fun h=>(same2 _ _).1 h.2,fun h=>⟨sig_ne _,(same2 _ _).2 h⟩⟩

theorem sub_chain_rule (b : Edge f→Bool) (w out : Wire d g) (i : Fin (width f w)) :
    allowed f out (.inr (.inr (.inl ⟨w,i⟩))) (scoreLocal f b (.inr (.inr (.inl ⟨w,i⟩))))=true ↔
      b (eltChain f w i false)=b (eltChain f w i true) := by
  rw [raw_score]
  simp only [allowed,boardSign,sideOf,Sum.elim_inr,Bool.not_true,star,rightStar,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rw [decide_eq_true_eq,mul_ne_zero_iff]
  exact ⟨fun h=>(same2 _ _).1 h.2,fun h=>⟨sig_ne _,(same2 _ _).2 h⟩⟩

theorem clause_rule (b : Edge f→Bool) (q : Clause g) (out : Wire d g) :
    allowed f out (.inr (.inr (.inr q))) (scoreLocal f b (.inr (.inr (.inr q))))=true ↔
      ¬(b (eltOcc f (q,0))=b (eltOcc f (q,1)) ∧ b (eltOcc f (q,0))=b (eltOcc f (q,2))) := by
  rw [raw_score]
  have he : (List.ofFn (fun i : Fin 3=>eltOcc f (q,i)))=
      [eltOcc f (q,0),eltOcc f (q,1),eltOcc f (q,2)] := by simp [List.ofFn_succ]
  change (decide (signed false * ((List.ofFn (fun i : Fin 3=>eltOcc f (q,i))).map (fun e=>signed (b e))).sum≠0))=true ↔ _
  rw [he,decide_eq_true_eq,mul_ne_zero_iff]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,←add_assoc,ne_eq,same3]
  exact ⟨And.right,fun h=>⟨sig_ne _,h⟩⟩

def allEqual (b : Edge f→Bool) (S : List (Edge f)) : Prop :=
  ∀ x ∈ S,∀ y ∈ S,b x=b y

theorem equal2 (b : Edge f→Bool) (i j : Edge f) :
    allEqual f b [i,j] ↔ b i=b j := by
  constructor
  · exact fun h=>h i (by simp) j (by simp)
  · intro h x hx y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> first | rfl | exact h | exact h.symm

theorem equal3 (b : Edge f→Bool) (i j k : Edge f) :
    allEqual f b [i,j,k] ↔ b i=b j ∧ b i=b k := by
  constructor
  · exact fun h=>⟨h i (by simp) j (by simp),h i (by simp) k (by simp)⟩
  · rintro ⟨hij,hik⟩ x hx y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
      first | rfl | exact hij | exact hik | exact hij.symm | exact hik.symm | exact hij.symm.trans hik | exact hik.symm.trans hij

theorem copy_rule (b : Edge f→Bool) (w out : Wire d g) (j : Fin (width f w+1)) :
    allowed f out (.inl (copyNode f w j)) (scoreLocal f b (.inl (copyNode f w j)))=true ↔
      allEqual f b (copyStar f w j) := by
  rw [raw_score]
  change (if (copyStar f w j).length=3 then
      decide (signed true*((copyStar f w j).map (fun e=>signed (b e))).sum=0)
    else if (copyStar f w j).length=2 then
      decide (signed true*((copyStar f w j).map (fun e=>signed (b e))).sum≠0) else true)=true ↔ _
  have proof (s : List (Edge f)) (h : s.length ≤ 3) :
      (if s.length=3 then decide (signed true*(s.map (fun e=>signed (b e))).sum=0)
       else if s.length=2 then decide (signed true*(s.map (fun e=>signed (b e))).sum≠0) else true)=true ↔
       allEqual f b s := by
    rcases s with _|⟨i,_|⟨j,_|⟨k,_|⟨l,L⟩⟩⟩⟩
    · simp [allEqual]
    · simp [allEqual]
    · rw [equal2]
      simp only [List.length_cons,List.length_nil,show (2:ℕ)≠3 by decide,if_false,if_pos rfl,
        List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,show signed true=1 by rfl,one_mul,add_zero,
        if_true,decide_eq_true_eq,same2]
    · rw [equal3]
      simp only [List.length_cons,List.length_nil,if_pos rfl,List.map_cons,List.map_nil,List.sum_cons,
        List.sum_nil,show signed true=1 by rfl,one_mul,add_zero,if_true,decide_eq_true_eq,←add_assoc,same3]
    · simp at h
      omega
  exact proof _ (star_short f (.inl (copyNode f w j)))

def edgeName (e : Edge f) : Wire d g :=
  match e with
  | .inl (w,_) => w
  | .inr (.inl (s,_)) => s.1
  | .inr (.inr o) => f o

def liftBits (u : Wire d g→Bool) (e : Edge f) : Bool := u (edgeName f e)
def readBits (b : Edge f→Bool) (w : Wire d g) : Bool := b (eltRead f w true)

theorem incidence_name (e : Edge f) (w : Wire d g) (i : Fin (width f w+1))
    (h : e ∈ copyStar f w i) : edgeName f e=w := by
  have hx : e ∈ leftStar f (copyNode f w i) := h
  have he := (belong_left f e (copyNode f w i)).1 hx
  rcases e with ⟨z,v⟩|⟨⟨z,j⟩,v⟩|q
  · cases v
    · exact ((node_index f _ _ _ _).1 he).1
    · contradiction
  · exact ((node_index f _ _ _ _).1 he).1
  · exact (slot_wire f q).symm.trans ((node_index f _ _ _ _).1 he).1

def coreBit (b : Edge f→Bool) (w : Wire d g) (j : Fin (width f w+1)) : Bool :=
  if h : j.val=0 then b (eltRead f w false) else b (eltChain f w (prior f w j h) true)

def coreEdge (w : Wire d g) (i : Fin (width f w+1)) : Edge f :=
  if h : i.val=0 then eltRead f w false else eltChain f w (prior f w i h) true

theorem core_mem (w : Wire d g) (i : Fin (width f w+1)) : coreEdge f w i ∈ copyStar f w i := by
  unfold copyStar coreEdge
  by_cases h : i.val=0 <;> simp [h]

theorem core_bit (b : Edge f→Bool) (w : Wire d g) (i : Fin (width f w+1)) :
    b (coreEdge f w i)=coreBit f b w i := by unfold coreBit coreEdge; split <;> rfl

theorem previous_self (w : Wire d g) (i : Fin (width f w)) : prior f w i.succ (by simp)=i := by
  apply Fin.ext
  simp [prior]

theorem next_self (w : Wire d g) (i : Fin (width f w)) : onward f w i.castSucc i.isLt=i := rfl

theorem force_bits (b : Edge f→Bool) (out : Wire d g)
    (hb : ∀ v,allowed f out v (scoreLocal f b v)=true) :
    liftBits f (readBits f b)=b := by
  have co (w : Wire d g) (i : Fin (width f w+1)) :=
    (copy_rule f b w out i).1 (hb (.inl (copyNode f w i)))
  have sub (w : Wire d g) (i : Fin (width f w)) :=
    (sub_chain_rule f b w out i).1 (hb (.inr (.inr (.inl ⟨w,i⟩))))
  have rd (w : Wire d g) := (sub_read_rule f b w out).1 (hb (.inr (.inl w)))
  have ho (w : Wire d g) (i : Fin (width f w)) :
      eltChain f w i false ∈ copyStar f w i.castSucc := by
    exact (belong_left f _ (copyNode f w i.castSucc)).2 rfl
  have he (w : Wire d g) (i : Fin (width f w)) : coreBit f b w i.succ=coreBit f b w i.castSucc := by
    have h₁ : coreBit f b w i.succ=b (eltChain f w i true) := by
      simp [coreBit,previous_self]
    have h₂ := co w i.castSucc _ (ho w i) (coreEdge f w i.castSucc) (core_mem f w i.castSucc)
    rw [core_bit f b w i.castSucc] at h₂
    exact h₁.trans ((sub w i).symm.trans h₂)
  have hCore (w : Wire d g) (i : Fin (width f w+1)) : coreBit f b w i=readBits f b w := by
    induction i using Fin.induction with
    | zero => simpa [coreBit,readBits] using (rd w).symm
    | succ i ih => exact (he w i).trans ih
  funext e
  rcases e with ⟨w,v⟩|⟨⟨w,i⟩,v⟩|o
  · cases v
    · exact rd w
    · rfl
  · cases v
    · have hh := co w i.castSucc _ (ho w i) (coreEdge f w i.castSucc) (core_mem f w i.castSucc)
      rw [core_bit f b w i.castSucc,hCore] at hh
      exact hh.symm
    · have hh : coreBit f b w i.succ=b (eltChain f w i true) := by simp [coreBit,previous_self]
      exact (hCore w i.succ).symm.trans hh
  · let s := slotEquiv f o
    let w := s.1
    let i := s.2
    have hx : eltOcc f o ∈ copyStar f w i.succ :=
      (belong_left f _ (copyNode f w i.succ)).2 rfl
    have he := co w i.succ _ hx (coreEdge f w i.succ) (core_mem f w i.succ)
    rw [core_bit f b w i.succ,hCore] at he
    exact (congrArg (readBits f b) (slot_wire f o).symm).trans he.symm

theorem no_bad_copy (out : Wire d g) (u : Wire d g→Bool) (w : Wire d g) (j : Fin (width f w+1)) :
    allowed f out (.inl (copyNode f w j)) (scoreLocal f (liftBits f u) (.inl (copyNode f w j)))=true := by
  apply (copy_rule f (liftBits f u) w out j).2
  intro x hx y hy
  apply congrArg u
  exact (incidence_name f x w j hx).trans (incidence_name f y w j hy).symm

end Logic

def accepts {d g : ℕ} (a b : Fin g→Wire d g) (out : Wire d g) (A : Fin d→Bool→Bool)
    (u : Wire d g→Bool) : Prop :=
  u 0=false ∧ u out=true ∧ (∀ i,u (gateName i)=!(u (a i) && u (b i))) ∧
  ∀ i,A i (u (inputName i))=true

def signLegal {d g : ℕ} (f : Occ g→Wire d g) (out : Wire d g) (A : Fin d→Bool→Bool)
    (e : Edge f→Bool) : Prop :=
  (∀ v,allowed f out v (scoreLocal f e v)=true) ∧
  ∀ i,A i (readBits f e (inputName i))=true

theorem clauses_nand {d g : ℕ} (a b : Fin g→Wire d g) (u : Wire d g→Bool)
    (h0 : u 0=false) (i : Fin g) :
    (∀ j : Fin 3,
      ¬(u (literal a b i j 0)=u (literal a b i j 1) ∧
        u (literal a b i j 0)=u (literal a b i j 2))) ↔
      u (gateName i)=!(u (a i) && u (b i)) := by
  have he : (∀ j : Fin 3,
      ¬(u (literal a b i j 0)=u (literal a b i j 1) ∧
        u (literal a b i j 0)=u (literal a b i j 2))) ↔
      ¬(u (a i)=u (gateName i) ∧ u (a i)=false) ∧
      ¬(u (b i)=u (gateName i) ∧ u (b i)=false) ∧
      ¬(u (a i)=u (b i) ∧ u (a i)=u (gateName i)) := by
    constructor
    · intro h
      exact ⟨by simpa [literal,h0] using h 0,by simpa [literal,h0] using h 1,by simpa [literal,h0] using h 2⟩
    · rintro ⟨h₁,h₂,h₃⟩ j
      fin_cases j
      · simpa [literal,h0] using h₁
      · simpa [literal,h0] using h₂
      · simpa [literal,h0] using h₃
  exact he.trans (nand3 _ _ _)

theorem of_accepts {d g : ℕ} (a b : Fin g→Wire d g) (out : Wire d g) (A : Fin d→Bool→Bool)
    (u : Wire d g→Bool) (hu : accepts a b out A u) :
    signLegal (tagOf a b) out A (liftBits (tagOf a b) u) := by
  let f := tagOf a b
  refine ⟨?_,hu.2.2.2⟩
  intro v
  rcases v with (w|⟨w,j⟩)|(w|⟨w,j⟩|⟨i,k⟩)
  · exact (project_read f _ w out).2 ⟨fun e=>e.symm ▸ hu.1,fun e=>e.symm ▸ hu.2.1⟩
  · exact no_bad_copy f out u w j
  · exact (sub_read_rule f _ w out).2 rfl
  · exact (sub_chain_rule f _ w out j).2 rfl
  · exact (clause_rule f _ (i,k) out).2 ((clauses_nand a b u hu.1 i).2 (hu.2.2.1 i) k)

theorem read_accepts {d g : ℕ} (a b : Fin g→Wire d g) (out : Wire d g) (A : Fin d→Bool→Bool)
    (s : Edge (tagOf a b)→Bool) (hs : signLegal (tagOf a b) out A s) :
    accepts a b out A (readBits (tagOf a b) s) := by
  let f := tagOf a b
  let u := readBits f s
  have h0 : u 0=false := ((project_read f s 0 out).1 (hs.1 (readNode f 0))).1 rfl
  have hO : u out=true := ((project_read f s out out).1 (hs.1 (readNode f out))).2 rfl
  have hS := force_bits f s out hs.1
  refine ⟨h0,hO,?_,hs.2⟩
  intro i
  apply (clauses_nand a b u h0 i).1
  intro j
  have hV := (clause_rule f s (i,j) out).1 (hs.1 (.inr (.inr (.inr (i,j)))))
  rw [←hS] at hV
  exact hV

def verifierSigns {d g : ℕ} (a b : Fin g→Wire d g) (out : Wire d g) (A : Fin d→Bool→Bool) :
    {u // accepts a b out A u} ≃ {s // signLegal (tagOf a b) out A s} where
  toFun u := ⟨liftBits (tagOf a b) u.val,of_accepts a b out A u.val u.property⟩
  invFun s := ⟨readBits (tagOf a b) s.val,read_accepts a b out A s.val s.property⟩
  left_inv _ := rfl
  right_inv s := Subtype.ext (force_bits (tagOf a b) s.val out s.property.1)

theorem signs_port {d g : ℕ} (a b : Fin g→Wire d g) (out : Wire d g) (A : Fin d→Bool→Bool)
    (u : {u // accepts a b out A u}) (j : Wire d g) :
    (verifierSigns a b out A u).val (eltRead (tagOf a b) j true)=u.val j := rfl

end Wiring

open Wiring Stencil

section Actual

variable {d g : ℕ} (f : Occ g→Wire d g)

abbrev N := Fintype.card (Vertex f)
abbrev M := Fintype.card (Edge f)
def eV : Vertex f≃Fin (N f) := Fintype.equivFin _
def eE : Edge f≃Fin (M f) := Fintype.equivFin _
def ll (e : Fin (M f)) : Fin (N f) := eV f (Lof f ((eE f).symm e))
def rr (e : Fin (M f)) : Fin (N f) := eV f (Rof f ((eE f).symm e))
def sides (v : Fin (N f)) := sideOf f ((eV f).symm v)
def reads (w : Wire d g) := eV f (readNode f w)
def stars (v : Fin (N f)) := (star f ((eV f).symm v)).map (eE f)
def sign (v : Fin (N f)) := boardSign f ((eV f).symm v)
def geom (v : Fin (N f)) : Point (Fin (M f)) :=
  fun e=>if ll f e=v then (1:D) else if rr f e=v then 2 else 0
def targetDegree (v : Fin (N f)) := (Finset.univ.filter (fun e=>ll f e=v ∨ rr f e=v)).card

theorem ll_rr (e : Fin (M f)) : ll f e≠rr f e := (eV f).injective.ne (lNEr f _)

theorem stars_mem (v : Fin (N f)) (e : Fin (M f)) :
    e ∈ stars f v ↔ ll f e=v ∨ rr f e=v := by
  unfold stars
  rw [List.mem_map]
  constructor
  · rintro ⟨j,hj,rfl⟩
    rcases (star_mem f _ _).1 hj with h|h
    · left
      simp [ll,h]
    · right
      simp [rr,h]
  · intro he
    refine ⟨(eE f).symm e,(star_mem f _ _).2 ?_,by simp⟩
    exact he.imp (fun h=>(eV f).injective (h.trans ((eV f).apply_symm_apply v).symm))
      (fun h=>(eV f).injective (h.trans ((eV f).apply_symm_apply v).symm))

theorem stars_nodup (v : Fin (N f)) : (stars f v).Nodup :=
  (star_nodup f _).map (eE f).injective

theorem stars_len (v : Fin (N f)) : (stars f v).length=(star f ((eV f).symm v)).length :=
  List.length_map (eE f)

theorem geom_deg (v : Fin (N f)) : (stars f v).length=targetDegree f v := by
  have h : (stars f v).toFinset=Finset.univ.filter (fun e=>ll f e=v ∨ rr f e=v) := by
    ext e
    simp [stars_mem]
  rw [targetDegree,←h,List.toFinset_card_of_nodup (stars_nodup f v)]

theorem geom_point (v : Fin (N f)) : geom f v=starPoint (sign f v) (stars f v) := by
  funext e
  rw [star_get _ _ (stars_nodup f v) (by rw [stars_len]; exact star_short f _)]
  have hm := stars_mem f v e
  by_cases hL : ll f e=v
  · have hS : sign f v=true := by subst v; simp [sign,boardSign,ll,Lof,sideOf,eV]
    simp [geom,hL,hS,signed,hm.mpr (Or.inl hL)]
  · by_cases hR : rr f e=v
    · have hS : sign f v=false := by subst v; simp [sign,boardSign,rr,Rof,sideOf,eV]
      simp [geom,hL,hR,hS,signed,hm.mpr (Or.inr hR)]
    · have hn : e ∉ stars f v := fun h=>(hm.mp h).elim hL hR
      simp [geom,hL,hR,hn]

abbrev canvas := host (stars f) (sign f)
theorem canvas_zero : (0 : Point (Fin (M f))) ∈ canvas f := host_axes _ _ axes_zero
theorem canvas_geom (v : Fin (N f)) : geom f v ∈ canvas f := by
  rw [geom_point]
  exact host_star _ _ _

theorem canvas_size : (canvas f).card ≤ 1+6*M f := by
  have h : (∑ j,(stars f j).length)=2*Fintype.card (Fin (M f)) := by
    simp_rw [stars_len]
    have he := Equiv.sum_comp (eV f).symm (fun v=>(star f v).length)
    exact he.trans ((incidence_total f).trans (by rw [Fintype.card_fin]))
  simpa only [Fintype.card_fin] using host_size (stars f) (sign f) h

def wireRelabel : (Edge f→Bool)≃(Fin (M f)→Bool) :=
  Equiv.arrowCongr (eE f) (Equiv.refl _)

def palette (out : Wire d g) (v : Fin (N f)) : D→Bool := allowed f out ((eV f).symm v)

def renderGraph (u : Edge f→Bool) : HostColors (stars f) (sign f) :=
  colorMap _ _ (wireRelabel f u)

theorem render_value (u : Edge f→Bool) (v : Fin (N f)) :
    (renderGraph f u).val ⟨geom f v,canvas_geom f v⟩=scoreLocal f u ((eV f).symm v) := by
  have e : (renderGraph f u).val ⟨starPoint (sign f v) (stars f v),host_star _ _ v⟩=
    ∑ j ∈ (stars f v).toFinset,signed (sign f v)*signed (wireRelabel f u j) :=
    star_value _ _ _ _ (stars_nodup f v) (by rw [stars_len]; exact star_short f _)
  have hX : (⟨geom f v,canvas_geom f v⟩ : canvas f)=
      ⟨starPoint (sign f v) (stars f v),host_star _ _ v⟩ := Subtype.ext (geom_point f v)
  have hs : (stars f v).toFinset=((star f ((eV f).symm v)).toFinset.image (eE f)) := by
    ext j
    simp only [stars,List.mem_toFinset,List.mem_map,Finset.mem_image]
  rw [hX,e,scoreLocal,hs,Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro j _
    have h : wireRelabel f u (eE f j)=u j := by simp [wireRelabel]
    rw [h]
    rfl
  · intro x _ y _ h
    exact (eE f).injective h

theorem read_value (u : Edge f→Bool) (j : Wire d g) :
    (renderGraph f u).val ⟨geom f (reads f j),canvas_geom f (reads f j)⟩=signed (readBits f u j) := by
  rw [render_value,reads,Equiv.symm_apply_apply,score_read,readBits]

def fitGraph (out : Wire d g) (A : Fin d→Bool→Bool) (c : canvas f→D) : Prop :=
  legalColor (canvas f) (canvas_zero f) c ∧
  (∀ v,palette f out v (c ⟨geom f v,canvas_geom f v⟩)=true) ∧
      ∀ i,A i (decide (c ⟨geom f (reads f (inputName i)),canvas_geom f _⟩=1))=true

theorem render_fits (out : Wire d g) (A : Fin d→Bool→Bool) (u : Edge f→Bool) :
    signLegal f out A u ↔ fitGraph f out A (renderGraph f u).val := by
  constructor
  · intro hu
    refine ⟨(renderGraph f u).property,?_,?_⟩
    · intro v
      rw [render_value]
      exact hu.1 _
    · intro i
      rw [read_value,sig_one]
      exact hu.2 i
  · intro hu
    refine ⟨?_,?_⟩
    · intro v
      have hh := hu.2.1 (eV f v)
      rw [render_value,palette,Equiv.symm_apply_apply] at hh
      exact hh
    · intro i
      have hh := hu.2.2 i
      rw [read_value,sig_one] at hh
      exact hh

def toGraph (out : Wire d g) (A : Fin d→Bool→Bool) :
    {u // signLegal f out A u}≃{c // fitGraph f out A c} := by
  let e := (wireRelabel f).trans (colorMap (stars f) (sign f))
  let r (u : {u // signLegal f out A u}) : {c // fitGraph f out A c} :=
    ⟨(e u.val).val,(render_fits f out A u.val).1 u.property⟩
  refine Equiv.ofBijective r ⟨?_,?_⟩
  · intro a b he
    apply Subtype.ext
    apply e.injective
    apply Subtype.ext
    exact congrArg (fun z : {c // fitGraph f out A c} => z.val) he
  · intro c
    let v : HostColors (stars f) (sign f) := ⟨c.val,c.property.1⟩
    let u : Edge f→Bool := e.symm v
    have he : renderGraph f u=v := e.apply_symm_apply v
    have h : signLegal f out A u := (render_fits f out A u).2 (by rw [he]; exact c.property)
    exact ⟨⟨u,h⟩,Subtype.ext (congrArg (fun z : HostColors (stars f) (sign f) => z.val) he)⟩

theorem read_graph (out : Wire d g) (A : Fin d→Bool→Bool)
    (u : {u // signLegal f out A u}) (j : Wire d g) :
    (toGraph f out A u).val ⟨geom f (reads f j),canvas_geom f (reads f j)⟩=
      signed (readBits f u.val j) := read_value f u.val j

end Actual

set_option maxHeartbeats 1800000 in

theorem finish1731 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (d g : Nat),
  let W := Fin (d+g+1)
  let input := fun (i : Fin d) => (i.castAdd g).succ
  let gate := fun (i : Fin g) => (i.natAdd d).succ
  ∀ (a b : Fin g → W) (out : W),
    (∀ i, (a i).val < (gate i).val ∧ (b i).val < (gate i).val) →
    ∃ (n m : Nat) (l r : Fin m → Fin n) (side : Fin n → Bool)
      (port : W → Fin n) (L : Fin n → Fin 3 → Bool),
      let V := Fin m → Fin 3
      let site := fun v e => if l e = v then (1 : Fin 3) else if r e = v then 2 else 0
      let deg := fun v => (Finset.univ.filter (fun e => l e = v ∨ r e = v)).card
      n ≤ 8*(d+g+1)+28*g ∧ m ≤ 8*(d+g+1)+28*g ∧
      (∀ e, side (l e) = false ∧ side (r e) = true) ∧
      Function.Injective (fun e => (l e, r e)) ∧ Function.Injective port ∧
      (∀ v, deg v ≤ 3) ∧ (∀ j, deg (port j) = 1) ∧
      (∀ v, deg v = 3 → (∀ h, L v h = decide (h = 0)) ∨ (∀ h, L v h = decide (h ≠ 0))) ∧
      ∃ (U : Finset V) (hz : (0 : V) ∈ U) (hp : ∀ v, site v ∈ U),
        U.card ≤ 1+6*m ∧
        ∀ A : Fin d → Bool → Bool,
          let readWire := fun (c : U → Fin 3) j => c ⟨site (port j), hp (port j)⟩
          let fits := fun (c : U → Fin 3) =>
            c ⟨0,hz⟩ = 0 ∧
            (∀ x y : U, (Finset.univ.filter (fun e => x.val e ≠ y.val e)).card = 1 → c x ≠ c y) ∧
            (∀ v, L v (c ⟨site v,hp v⟩) = true) ∧
            ∀ i, A i (decide (readWire c (input i) = 1)) = true
          let accepts := fun (u : W → Bool) =>
            u 0 = false ∧ u out = true ∧ (∀ i, u (gate i) = !(u (a i) && u (b i))) ∧
            ∀ i, A i (u (input i)) = true
          ∃ F : {u : W → Bool // accepts u} ≃ {c : U → Fin 3 // fits c},
            ∀ u j, readWire (F u).val j = (if u.val j then 1 else 2) := by
  intro d g W input gate a b out _
  let f := tagOf a b
  classical
  refine ⟨N f,M f,ll f,rr f,sides f,reads f,palette f out,?_⟩
  intro VX site deg
  have hSite (v : Fin (N f)) : site v=geom f v := by
    funext e
    by_cases hl : ll f e=v <;> by_cases hr : rr f e=v <;> simp [site,geom,hl,hr] <;> rfl
  have hDeg (v : Fin (N f)) : deg v=targetDegree f v := by
    unfold deg targetDegree
    apply congrArg Finset.card
    ext e
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  have hbnds : N f ≤ 8*(d+g+1)+28*g ∧ M f ≤ 8*(d+g+1)+28*g := by
    simp only [N,M,fCard_vertex,fCard_edge]
    constructor <;> omega
  have hLength (v : Fin (N f)) : deg v=(star f ((eV f).symm v)).length :=
    (hDeg v).trans ((geom_deg f v).symm.trans (stars_len f v))
  refine ⟨hbnds.1,hbnds.2,?_,?_,?_,?_,?_,?_,?_⟩
  · intro e
    simp [sides,ll,rr,Lof,Rof,sideOf]
  · have inject : Function.Injective (fun e : Fin (M f)=> (ll f e,rr f e)) := by
      intro x y h
      apply (eE f).symm.injective
      exact endpoints_inj f (Prod.ext ((eV f).injective (congrArg Prod.fst h))
        ((eV f).injective (congrArg Prod.snd h)))
    exact inject
  · intro x y h
    exact Sum.inl.inj (Sum.inl.inj ((eV f).injective h))
  · intro v
    rw [hLength]
    exact star_short f _
  · intro j
    rw [hLength,reads,Equiv.symm_apply_apply]
    rfl
  · intro v h
    rcases cubic_rule f out ((eV f).symm v) ((hLength v).symm.trans h) with ht|ht
    · left
      intro j
      exact (ht j).trans (decide_eq_decide.mpr (by rfl))
    · right
      intro j
      exact (ht j).trans (decide_eq_decide.mpr (by rfl))
  · have hMem (v : Fin (N f)) : site v ∈ canvas f := by
      rw [hSite]
      exact canvas_geom f v
    refine ⟨canvas f,canvas_zero f,hMem,canvas_size f,?_⟩
    intro A readWire fits accepts'
    have hAccept : accepts'=accepts a b out A := by
      funext u
      exact propext Iff.rfl
    have hFit (c : canvas f→D) : fits c ↔ fitGraph f out A c := by
      have hread (j : Wire d g) : readWire c j=c ⟨geom f (reads f j),canvas_geom f _⟩ :=
        congrArg c (Subtype.ext (hSite _))
      have hL (v : Fin (N f)) :
          c ⟨site v,hMem v⟩=c ⟨geom f v,canvas_geom f v⟩ := congrArg c (Subtype.ext (hSite v))
      let near (x y : canvas f) : Prop :=
        letI : ∀ P : Prop, Decidable P := Classical.propDecidable
        (Finset.univ.filter (fun i => (x.val i : Fin 3) ≠ y.val i)).card=1
      have hNear (x y : canvas f) : near x y ↔ edge x.val y.val := by
        dsimp only [near,edge]
        apply Iff.of_eq
        apply congrArg (fun a : ℕ => a=1)
        apply congrArg Finset.card
        ext i
        simp only [Finset.mem_filter]
      have hInput (i : Fin d) :
          @decide (readWire c (input i)=(1:Fin 3)) (Classical.propDecidable _) =
            @decide (c ⟨geom f (reads f (inputName i)),canvas_geom f _⟩=(1:D))
              (ZMod.decidableEq 3 _ _) := by
        apply decide_eq_decide.mpr
        apply Iff.of_eq
        exact congrArg (fun z : D => z=(1:D)) (hread (input i))
      unfold fits fitGraph legalColor
      constructor
      · rintro ⟨h0,hE,hP,hA⟩
        refine ⟨⟨h0,fun x y hxy=>hE x y ((hNear x y).2 hxy)⟩,?_,?_⟩
        · intro v
          exact (congrArg (palette f out v) (hL v)).symm.trans (hP v)
        · intro i
          exact (congrArg (A i) (hInput i)).symm.trans (hA i)
      · rintro ⟨⟨h0,hE⟩,hP,hA⟩
        refine ⟨h0,fun x y hxy=>hE x y ((hNear x y).1 hxy),?_,?_⟩
        · intro v
          exact (congrArg (palette f out v) (hL v)).trans (hP v)
        · intro i
          exact (congrArg (A i) (hInput i)).trans (hA i)
    let E := (verifierSigns a b out A).trans (toGraph f out A)
    let F := Equiv.subtypeEquiv (Equiv.refl (Wire d g→Bool)) (fun x=>
      show accepts' x↔accepts a b out A x by rw [hAccept])
    let G := Equiv.subtypeEquiv (Equiv.refl (canvas f→D)) (fun x=>
      show fitGraph f out A x↔fits x from (hFit x).symm)
    refine ⟨F.trans (E.trans G),?_⟩
    intro u j
    have h : readWire (G (E (F u))).val j=(E (F u)).val ⟨geom f (reads f j),canvas_geom f _⟩ :=
      congrArg (E (F u)).val (Subtype.ext (hSite _))
    change readWire (G (E (F u))).val j = _
    have h' := read_graph f out A (verifierSigns a b out A (F u)) j
    refine h.trans (h'.trans ?_)
    change signed (u.val j) = _
    cases u.val j <;> simp [signed] <;> rfl

end
end PEqualNP.Outside.L_lib_1731_aux


theorem PEqualNP.Outside.L_lib_1731 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (d g : Nat),
  let W := Fin (d+g+1)
  let input := fun (i : Fin d) => (i.castAdd g).succ
  let gate := fun (i : Fin g) => (i.natAdd d).succ
  ∀ (a b : Fin g → W) (out : W),
    (∀ i, (a i).val < (gate i).val ∧ (b i).val < (gate i).val) →
    ∃ (n m : Nat) (l r : Fin m → Fin n) (side : Fin n → Bool)
      (port : W → Fin n) (L : Fin n → Fin 3 → Bool),
      let V := Fin m → Fin 3
      let site := fun v e => if l e = v then (1 : Fin 3) else if r e = v then 2 else 0
      let deg := fun v => (Finset.univ.filter (fun e => l e = v ∨ r e = v)).card
      n ≤ 8*(d+g+1)+28*g ∧ m ≤ 8*(d+g+1)+28*g ∧
      (∀ e, side (l e) = false ∧ side (r e) = true) ∧
      Function.Injective (fun e => (l e, r e)) ∧ Function.Injective port ∧
      (∀ v, deg v ≤ 3) ∧ (∀ j, deg (port j) = 1) ∧
      (∀ v, deg v = 3 → (∀ h, L v h = decide (h = 0)) ∨ (∀ h, L v h = decide (h ≠ 0))) ∧
      ∃ (U : Finset V) (hz : (0 : V) ∈ U) (hp : ∀ v, site v ∈ U),
        U.card ≤ 1+6*m ∧
        ∀ A : Fin d → Bool → Bool,
          let readWire := fun (c : U → Fin 3) j => c ⟨site (port j), hp (port j)⟩
          let fits := fun (c : U → Fin 3) =>
            c ⟨0,hz⟩ = 0 ∧
            (∀ x y : U, (Finset.univ.filter (fun e => x.val e ≠ y.val e)).card = 1 → c x ≠ c y) ∧
            (∀ v, L v (c ⟨site v,hp v⟩) = true) ∧
            ∀ i, A i (decide (readWire c (input i) = 1)) = true
          let accepts := fun (u : W → Bool) =>
            u 0 = false ∧ u out = true ∧ (∀ i, u (gate i) = !(u (a i) && u (b i))) ∧
            ∀ i, A i (u (input i)) = true
          ∃ F : {u : W → Bool // accepts u} ≃ {c : U → Fin 3 // fits c},
            ∀ u j, readWire (F u).val j = (if u.val j then 1 else 2) := by
  exact PEqualNP.Outside.L_lib_1731_aux.finish1731
