import Mathlib
import PEqualNP.Defs

-- The distance extension is adapted from the local proof of L-lib-25673.
-- The square integration and rank descent adapt the local proof of L-lib-25669.

namespace PEqualNP.Outside.L_lib_25798_aux

abbrev Pos := ℕ × ℕ

def dist (x y : Pos) : ℤ := ↑(Nat.dist x.1 y.1+Nat.dist x.2 y.2)

theorem dist_comm (x y : Pos) : dist x y=dist y x := by
  unfold dist
  rw [Nat.dist_comm x.1 y.1,Nat.dist_comm x.2 y.2]

theorem dist_refl (x : Pos) : dist x x=0 := by simp [dist]

theorem dist_tri (x y z : Pos) : dist x z≤dist x y+dist y z := by
  have h₁ := Nat.dist.triangle_inequality x.1 y.1 z.1
  have h₂ := Nat.dist.triangle_inequality x.2 y.2 z.2
  unfold dist
  omega

def Valid (R C : ℕ) (x : Pos) := x.1+1 < R ∧ x.2+1 < C
def InGrid (R C : ℕ) (x : Pos) := x.1 < R ∧ x.2 < C
def Corner (x p : Pos) := x.1≤p.1 ∧ p.1≤x.1+1 ∧ x.2≤p.2 ∧ p.2≤x.2+1

def Touch (z x : Pos) :=
  (z.1=x.1 ∧ (z.2=x.2+1 ∨ x.2=z.2+1)) ∨ (z.2=x.2 ∧ (z.1=x.1+1 ∨ x.1=z.1+1))

theorem touch_flip {x y : Pos} (h : Touch x y) : Touch y x := by
  unfold Touch at *
  omega

structure Grid where
  R : ℕ
  C : ℕ
  d : ℕ → ℕ → Fin 3
  grp : ℕ → ℕ → ℕ
  reg : ℕ → ℕ → ℕ
  f : ℕ → ℕ → ℕ → ℤ

def Grid.ok (G : Grid) (x : Pos) := Valid G.R G.C x
def Grid.emptyCell (G : Grid) (x : Pos) := G.d x.1 x.2=0
def Grid.group (G : Grid) (x : Pos) := G.grp x.1 x.2
def Grid.region (G : Grid) (x : Pos) := G.reg x.1 x.2
def Grid.val (G : Grid) (x p : Pos) := G.f (G.group x) p.1 p.2

def Border (G : Grid) (g r : ℕ) :=
  ∃ x y, G.ok x ∧ G.emptyCell x ∧ G.region x=r ∧
    G.ok y ∧ ¬G.emptyCell y ∧ G.group y=g ∧ Touch y x

def Compatible (G : Grid) (x y : Pos) :=
  G.group x=G.group y ∨ ∃ r, Border G (G.group x) r ∧ Border G (G.group y) r

def Bounds (G : Grid) :=
  ∀ x y, G.ok x → G.ok y → ¬G.emptyCell x → ¬G.emptyCell y → Compatible G x y →
    ∀ p q, Corner x p → Corner y q → |G.val x p-G.val y q|≤dist p q

def Adjoining (G : Grid) :=
  ∀ x y, G.ok x → G.ok y → Touch x y →
    (¬G.emptyCell x → ¬G.emptyCell y → G.group x=G.group y) ∧
    (G.emptyCell x → G.emptyCell y → G.region x=G.region y)

def Trace (G : Grid) (r : ℕ) (p : Pos) (a : ℤ) : Prop :=
  ∃ x, G.ok x ∧ ¬G.emptyCell x ∧ Border G (G.group x) r ∧ Corner x p ∧ a=G.val x p

theorem trace_bound {G : Grid} (H : Bounds G) {r : ℕ} {p q : Pos} {a b : ℤ}
    (hp : Trace G r p a) (hq : Trace G r q b) : |a-b|≤dist p q := by
  obtain ⟨x,hx,he,hB,hP,rfl⟩ := hp
  obtain ⟨y,hy,hf,hD,hQ,rfl⟩ := hq
  exact H x y hx hy he hf (.inr ⟨r,hB,hD⟩) p q hP hQ

def Scores (G : Grid) (r : ℕ) (p : Pos) : Set ℤ :=
  {z | ∃ q a, Trace G r q a ∧ z=a+dist q p}

noncomputable def extVal (G : Grid) (r : ℕ) (p : Pos) : ℤ :=
  letI := Classical.propDecidable
  if ∃ q a, Trace G r q a then sInf (Scores G r p) else 0

theorem ext_le {G : Grid} (H : Bounds G) {r : ℕ} {q : Pos} {a : ℤ} (h : Trace G r q a) (p : Pos) :
    extVal G r p≤a+dist q p := by
  have hT : ∃ q a, Trace G r q a := ⟨q,a,h⟩
  unfold extVal
  rw [if_pos hT]
  apply csInf_le
  · refine ⟨a-dist q p,?_⟩
    rintro _ ⟨z,b,hz,rfl⟩
    have h₁ := (abs_le.mp (trace_bound H h hz)).2
    have h₂ := dist_tri q p z
    rw [dist_comm p z] at h₂
    omega
  · exact ⟨q,a,h,rfl⟩

theorem ext_min {G : Grid} (H : Bounds G) {r : ℕ} (h : ∃ q a, Trace G r q a) (p : Pos) :
    ∃ q a, Trace G r q a ∧ extVal G r p=a+dist q p := by
  rcases h with ⟨q,a,hq⟩
  have hT : ∃ q a, Trace G r q a := ⟨q,a,hq⟩
  have hS : (Scores G r p).Nonempty := ⟨_,q,a,hq,rfl⟩
  have hb : BddBelow (Scores G r p) := by
    refine ⟨a-dist q p,?_⟩
    rintro _ ⟨z,b,hz,rfl⟩
    have h₁ := (abs_le.mp (trace_bound H hq hz)).2
    have h₂ := dist_tri q p z
    rw [dist_comm p z] at h₂
    omega
  unfold extVal
  rw [if_pos hT]
  exact Int.csInf_mem hS hb

theorem ext_trace {G : Grid} (H : Bounds G) {r : ℕ} {p : Pos} {a : ℤ} (h : Trace G r p a) :
    extVal G r p=a := by
  apply le_antisymm
  · simpa only [dist_refl,add_zero] using ext_le H h p
  · obtain ⟨q,b,hq,he⟩ := ext_min H ⟨p,a,h⟩ p
    have hh := (abs_le.mp (trace_bound H hq h)).1
    omega

theorem ext_lip {G : Grid} (H : Bounds G) (r : ℕ) (p q : Pos) :
    |extVal G r p-extVal G r q|≤dist p q := by
  by_cases h : ∃ q a, Trace G r q a
  · have one_side (p q : Pos) : extVal G r p≤extVal G r q+dist p q := by
      obtain ⟨u,a,hu,he⟩ := ext_min H h q
      have h₁ := ext_le H hu p
      have h₂ := dist_tri u q p
      rw [dist_comm q p] at h₂
      omega
    have h₁ := one_side p q
    have h₂ := one_side q p
    rw [dist_comm q p] at h₂
    exact abs_le.mpr ⟨by omega,by omega⟩
  · have hd : 0≤dist p q := by unfold dist; positivity
    simpa only [extVal,if_neg h,sub_self,abs_zero] using hd

noncomputable def cellVal (G : Grid) (x p : Pos) : ℤ :=
  letI := Classical.propDecidable
  if G.emptyCell x then extVal G (G.region x) p else G.val x p

theorem cell_lip {G : Grid} (H : Bounds G) {x p q : Pos} (hx : G.ok x) (hp : Corner x p) (hq : Corner x q) :
    |cellVal G x p-cellVal G x q|≤dist p q := by
  by_cases he : G.emptyCell x
  · simp only [cellVal,if_pos he]
    exact ext_lip H _ _ _
  · simp only [cellVal,if_neg he]
    exact H x x hx hx he he (.inl rfl) p q hp hq

theorem cell_glue {G : Grid} (H : Bounds G) (J : Adjoining G) {x y p : Pos}
    (hx : G.ok x) (hy : G.ok y) (ht : Touch x y) (hp : Corner x p) (hq : Corner y p) :
    cellVal G x p=cellVal G y p := by
  by_cases h : G.emptyCell x <;> by_cases h' : G.emptyCell y
  · simp only [cellVal,if_pos h,if_pos h',(J x y hx hy ht).2 h h']
  · simp only [cellVal,if_pos h,if_neg h']
    exact ext_trace H ⟨y,hy,h',⟨x,y,hx,h,rfl,hy,h',rfl,touch_flip ht⟩,hq,rfl⟩
  · simp only [cellVal,if_neg h,if_pos h']
    exact (ext_trace H ⟨x,hx,h,⟨y,x,hy,h',rfl,hx,h,rfl,ht⟩,hp,rfl⟩).symm
  · simp only [cellVal,if_neg h,if_neg h']
    unfold Grid.val
    rw [(J x y hx hy ht).1 h h']

theorem tile_independent {G : Grid} (H : Bounds G) (J : Adjoining G) {x y p : Pos}
    (hx : G.ok x) (hy : G.ok y) (hp : Corner x p) (hq : Corner y p) :
    cellVal G x p=cellVal G y p := by
  let z : Pos := (x.1,y.2)
  have hz : G.ok z := ⟨hx.1,hy.2⟩
  have hr : Corner z p := ⟨hp.1,hp.2.1,hq.2.2.1,hq.2.2.2⟩
  have ht₁ (hn : x≠z) : Touch x z := by
    have he : x.2≠y.2 := fun h => hn (Prod.ext rfl h)
    left
    refine ⟨rfl,?_⟩
    have h₁ := hp.2.2.1
    have h₂ := hp.2.2.2
    have h₃ := hq.2.2.1
    have h₄ := hq.2.2.2
    change x.2=y.2+1 ∨ y.2=x.2+1
    omega
  have ht₂ (hn : z≠y) : Touch z y := by
    have he : x.1≠y.1 := fun h => hn (Prod.ext h rfl)
    right
    refine ⟨rfl,?_⟩
    have h₁ := hp.1
    have h₂ := hp.2.1
    have h₃ := hq.1
    have h₄ := hq.2.1
    change x.1=y.1+1 ∨ y.1=x.1+1
    omega
  have h₁ : cellVal G x p=cellVal G z p := by
    by_cases he : x=z
    · rw [he]
    · exact cell_glue H J hx hz (ht₁ he) hp hr
  have h₂ : cellVal G z p=cellVal G y p := by
    by_cases he : z=y
    · rw [he]
    · exact cell_glue H J hz hy (ht₂ he) hr hq
  exact h₁.trans h₂

def lower (R x : ℕ) := min x (R-2)

theorem lower_coord {R x : ℕ} (hR : 2≤R) (h : x < R) :
    lower R x+1 < R ∧ lower R x≤x ∧ x≤lower R x+1 := by
  unfold lower
  by_cases he : x≤R-2
  · rw [min_eq_left he]
    omega
  · rw [min_eq_right (by omega)]
    omega

noncomputable def globalVal (G : Grid) (p : Pos) : ℤ :=
  cellVal G (lower G.R p.1,lower G.C p.2) p

theorem grid_corner {G : Grid} {x p : Pos} (hx : G.ok x) (h : Corner x p) :
    InGrid G.R G.C p := ⟨lt_of_le_of_lt h.2.1 hx.1,lt_of_le_of_lt h.2.2.2 hx.2⟩

theorem global_eq {G : Grid} (H : Bounds G) (J : Adjoining G) (hR : 2≤G.R) (hC : 2≤G.C)
    {x p : Pos} (hx : G.ok x) (hp : Corner x p) : globalVal G p=cellVal G x p := by
  obtain ⟨h₁,h₂⟩ := grid_corner hx hp
  obtain ⟨a₁,a₂,a₃⟩ := lower_coord hR h₁
  obtain ⟨b₁,b₂,b₃⟩ := lower_coord hC h₂
  exact tile_independent H J ⟨a₁,b₁⟩ hx ⟨a₂,a₃,b₂,b₃⟩ hp

theorem global_h {G : Grid} (H : Bounds G) (J : Adjoining G) (hR : 2≤G.R) (hC : 2≤G.C)
    (i j : ℕ) (hi : i < G.R) (hj : j+1 < G.C) :
    |globalVal G (i,j)-globalVal G (i,j+1)|≤1 := by
  obtain ⟨h₁,h₂,h₃⟩ := lower_coord hR hi
  let x : Pos := (lower G.R i,j)
  have hx : G.ok x := ⟨h₁,hj⟩
  have hp : Corner x (i,j) := ⟨h₂,h₃,le_rfl,Nat.le_succ _⟩
  have hq : Corner x (i,j+1) := ⟨h₂,h₃,Nat.le_succ _,le_rfl⟩
  rw [global_eq H J hR hC hx hp,global_eq H J hR hC hx hq]
  have hD : dist (i,j) (i,j+1)=1 := by
    unfold dist Nat.dist
    simp
  exact (cell_lip H hx hp hq).trans_eq hD

theorem global_v {G : Grid} (H : Bounds G) (J : Adjoining G) (hR : 2≤G.R) (hC : 2≤G.C)
    (i j : ℕ) (hi : i+1 < G.R) (hj : j < G.C) :
    |globalVal G (i,j)-globalVal G (i+1,j)|≤1 := by
  obtain ⟨h₁,h₂,h₃⟩ := lower_coord hC hj
  let x : Pos := (i,lower G.C j)
  have hx : G.ok x := ⟨hi,h₁⟩
  have hp : Corner x (i,j) := ⟨le_rfl,Nat.le_succ _,h₂,h₃⟩
  have hq : Corner x (i+1,j) := ⟨Nat.le_succ _,le_rfl,h₂,h₃⟩
  rw [global_eq H J hR hC hx hp,global_eq H J hR hC hx hq]
  have hD : dist (i,j) (i+1,j)=1 := by
    unfold dist Nat.dist
    simp
  exact (cell_lip H hx hp hq).trans_eq hD

theorem unit_chain (F : ℕ → ℤ) (R : ℕ) (h : ∀ i, i+1 < R → |F i-F (i+1)|≤1)
    (i j : ℕ) (hi : i < R) (hj : j < R) : |F i-F j|≤(Nat.dist i j:ℤ) := by
  have hInc (i j : ℕ) (hij : i≤j) (hj : j < R) : |F i-F j|≤(j:ℤ)-i := by
    induction j with
    | zero =>
      have he : i=0 := by omega
      simp [he]
    | succ j ih =>
      by_cases he : i=j+1
      · simp [he]
      · rw [show F i-F (j+1)=(F i-F j)+(F j-F (j+1)) by ring]
        have h₁ := abs_add_le (F i-F j) (F j-F (j+1))
        have h₂ := ih (by omega) (by omega)
        have h₃ := h j hj
        omega
  rcases le_total i j with ha|hb
  · rw [Nat.dist_eq_sub_of_le ha,Int.natCast_sub ha]
    exact hInc _ _ ha hj
  · rw [abs_sub_comm,Nat.dist_eq_sub_of_le_right hb,Int.natCast_sub hb]
    exact hInc _ _ hb hi

theorem all_lip {G : Grid} (H : Bounds G) (J : Adjoining G) {x y p q : Pos}
    (hx : G.ok x) (hy : G.ok y) (hd : ¬G.emptyCell x) (he : ¬G.emptyCell y)
    (hp : Corner x p) (hq : Corner y q) : |G.val x p-G.val y q|≤dist p q := by
  have hR : 2≤G.R := by have := hx.1; omega
  have hC : 2≤G.C := by have := hx.2; omega
  obtain ⟨hp₁,hp₂⟩ := grid_corner hx hp
  obtain ⟨hq₁,hq₂⟩ := grid_corner hy hq
  have h₁ := unit_chain (fun t => globalVal G (t,p.2)) G.R
    (fun i hi => global_v H J hR hC i p.2 hi hp₂) p.1 q.1 hp₁ hq₁
  have h₂ := unit_chain (fun t => globalVal G (q.1,t)) G.C
    (fun j hj => global_h H J hR hC q.1 j hq₁ hj) p.2 q.2 hp₂ hq₂
  have h₃ := abs_add_le (globalVal G p-globalVal G (q.1,p.2)) (globalVal G (q.1,p.2)-globalVal G q)
  rw [show (globalVal G p-globalVal G (q.1,p.2))+(globalVal G (q.1,p.2)-globalVal G q)=
    globalVal G p-globalVal G q by ring] at h₃
  change |globalVal G p-globalVal G (q.1,p.2)|≤_ at h₁
  change |globalVal G (q.1,p.2)-globalVal G q|≤_ at h₂
  have hg₁ : globalVal G p=G.val x p := by rw [global_eq H J hR hC hx hp,cellVal,if_neg hd]
  have hg₂ : globalVal G q=G.val y q := by rw [global_eq H J hR hC hy hq,cellVal,if_neg he]
  rw [hg₁] at h₁
  rw [hg₂] at h₂
  rw [hg₁,hg₂] at h₃
  unfold dist
  omega

theorem board_adjoining (G : Grid)
    (hdh : ∀ i j, i+1 < G.R → j+2 < G.C → G.d i j≠0 → G.d i (j+1)≠0 → G.grp i j=G.grp i (j+1))
    (hdv : ∀ i j, i+2 < G.R → j+1 < G.C → G.d i j≠0 → G.d (i+1) j≠0 → G.grp i j=G.grp (i+1) j)
    (heh : ∀ i j, i+1 < G.R → j+2 < G.C → G.d i j=0 → G.d i (j+1)=0 → G.reg i j=G.reg i (j+1))
    (hev : ∀ i j, i+2 < G.R → j+1 < G.C → G.d i j=0 → G.d (i+1) j=0 → G.reg i j=G.reg (i+1) j) :
    Adjoining G := by
  rintro ⟨i,j⟩ ⟨k,l⟩ hx hy ht
  change i+1 < G.R ∧ j+1 < G.C at hx
  change k+1 < G.R ∧ l+1 < G.C at hy
  change (i=k ∧ (j=l+1 ∨ l=j+1)) ∨ (j=l ∧ (i=k+1 ∨ k=i+1)) at ht
  rcases ht with ⟨e,h|h⟩|⟨e,h|h⟩
  · subst k j
    exact ⟨fun h₁ h₂ => (hdh i l hy.1 (by omega) h₂ h₁).symm,
      fun h₁ h₂ => (heh i l hy.1 (by omega) h₂ h₁).symm⟩
  · subst k l
    exact ⟨fun h₁ h₂ => hdh i j hx.1 (by omega) h₁ h₂,fun h₁ h₂ => heh i j hx.1 (by omega) h₁ h₂⟩
  · subst l i
    exact ⟨fun h₁ h₂ => (hdv k j (by omega) hy.2 h₂ h₁).symm,
      fun h₁ h₂ => (hev k j (by omega) hy.2 h₂ h₁).symm⟩
  · subst l k
    exact ⟨fun h₁ h₂ => hdv i j (by omega) hx.2 h₁ h₂,fun h₁ h₂ => hev i j (by omega) hx.2 h₁ h₂⟩

theorem offsets {x p : Pos} (h : Corner x p) :
    ∃ a b, a≤1 ∧ b≤1 ∧ p=(x.1+a,x.2+b) := by
  rcases h with ⟨h₁,h₂,h₃,h₄⟩
  exact ⟨p.1-x.1,p.2-x.2,by omega,by omega,Prod.ext (by simp [Nat.add_sub_cancel_left, h₁])
    (by simp [Nat.add_sub_cancel_left,h₃])⟩

def RawBorder (G : Grid) (g r : ℕ) :=
  ∃ x y z w : ℕ, x+1 < G.R ∧ y+1 < G.C ∧ G.d x y=0 ∧ G.reg x y=r ∧
    z+1 < G.R ∧ w+1 < G.C ∧ G.d z w≠0 ∧ G.grp z w=g ∧
    ((z=x ∧ (w=y+1 ∨ y=w+1)) ∨ (w=y ∧ (z=x+1 ∨ x=z+1)))

theorem raw_border {G : Grid} {g r : ℕ} (h : Border G g r) : RawBorder G g r := by
  obtain ⟨⟨x,y⟩,⟨z,w⟩,hx,hd,hr,hy,he,hg,ht⟩ := h
  exact ⟨x,y,z,w,hx.1,hx.2,hd,hr,hy.1,hy.2,he,hg,ht⟩

theorem board_bounds (G : Grid)
    (h : ∀ i j k l : ℕ, i+1 < G.R → j+1 < G.C → k+1 < G.R → l+1 < G.C →
      G.d i j≠0 → G.d k l≠0 →
      (G.grp i j=G.grp k l ∨ ∃ r, RawBorder G (G.grp i j) r ∧ RawBorder G (G.grp k l) r) →
      ∀ a b p q : ℕ, a≤1 → b≤1 → p≤1 → q≤1 →
        |G.f (G.grp i j) (i+a) (j+b)-G.f (G.grp k l) (k+p) (l+q)|≤dist (i+a,j+b) (k+p,l+q)) :
    Bounds G := by
  rintro ⟨i,j⟩ ⟨k,l⟩ hx hy he hf hxy u v hu hv
  obtain ⟨a,b,ha,hb,rfl⟩ := offsets hu
  obtain ⟨p,q,hp,hq,rfl⟩ := offsets hv
  have hc : G.grp i j=G.grp k l ∨ ∃ r, RawBorder G (G.grp i j) r ∧ RawBorder G (G.grp k l) r := by
    rcases hxy with hxy|⟨r,hr,hs⟩
    · exact .inl hxy
    · exact .inr ⟨r,raw_border hr,raw_border hs⟩
  exact h i j k l hx.1 hx.2 hy.1 hy.2 he hf hc a b p q ha hb hp hq

theorem board_lip {G : Grid} (H : Bounds G) (h : Adjoining G)
    (i j k l : ℕ) (hi : i+1 < G.R) (hj : j+1 < G.C) (hk : k+1 < G.R) (hl : l+1 < G.C)
    (he : G.d i j≠0) (hf : G.d k l≠0)
    (a b p q : ℕ) (ha : a≤1) (hb : b≤1) (hp : p≤1) (hq : q≤1) :
    |G.f (G.grp i j) (i+a) (j+b)-G.f (G.grp k l) (k+p) (l+q)|≤dist (i+a,j+b) (k+p,l+q) := by
  have hu : Corner (i,j) (i+a,j+b) := by simp only [Corner]; omega
  have hv : Corner (k,l) (k+p,l+q) := by simp only [Corner]; omega
  exact @all_lip G H h (i,j) (k,l) (i+a,j+b) (k+p,l+q) ⟨hi,hj⟩ ⟨hk,hl⟩ he hf hu hv

namespace Shift

abbrev Label := Bool × ℕ

def Compatible (B : ℕ → ℕ → Prop) (a b : Label) : Prop :=
  if a.1=b.1 then a.2=b.2 else if a.1 then B b.2 a.2 else B a.2 b.2

def On (R C i j : ℕ) : Prop := i+1<R ∧ j+1<C

def Touch (i j k l : ℕ) : Prop :=
  (k=i ∧ (l=j+1 ∨ j=l+1)) ∨ (l=j ∧ (k=i+1 ∨ i=k+1))

def Border (R C : ℕ) (d : ℕ → ℕ → Fin 3) (grp reg : ℕ → ℕ → ℕ) (r g : ℕ) : Prop :=
  ∃ x y z w : ℕ, x + 1 < R ∧ y + 1 < C ∧ d x y = 0 ∧ reg x y = r ∧
    z + 1 < R ∧ w + 1 < C ∧ d z w ≠ 0 ∧ grp z w = g ∧ Touch x y z w

def label (d : ℕ → ℕ → Fin 3) (grp reg : ℕ → ℕ → ℕ) (i j : ℕ) : Label :=
  if d i j=0 then (false,reg i j) else (true,grp i j)

theorem labCompatible {R C : ℕ} (d : ℕ → ℕ → Fin 3) (grp reg : ℕ → ℕ → ℕ) (i j k l : ℕ)
    (hi : On R C i j) (hk : On R C k l) (ht : Touch i j k l) :
    (d i j=0 → d k l=0 → reg i j=reg k l) →
    (d i j≠0 → d k l≠0 → grp i j=grp k l) →
    Compatible (Border R C d grp reg) (label d grp reg i j) (label d grp reg k l) := by
  intro he hd
  by_cases h₁ : d i j=0 <;> by_cases h₂ : d k l=0 <;> simp [label,Compatible,h₁,h₂]
  · exact he h₁ h₂
  · exact ⟨i,j,k,l,hi.1,hi.2,h₁,rfl,hk.1,hk.2,h₂,rfl,ht⟩
  · have ht' : Touch k l i j := by unfold Touch at *; aesop
    exact ⟨k,l,i,j,hk.1,hk.2,h₂,rfl,hi.1,hi.2,h₁,rfl,ht'⟩
  · exact hd h₁ h₂

def potential (H V : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  (∑ k ∈ Finset.range i, V k 0) + ∑ k ∈ Finset.range j, H i k

theorem stepR (H V : ℕ → ℕ → ℤ) (i j : ℕ) :
    potential H V i (j+1)=potential H V i j+H i j := by
  simp [potential,Finset.sum_range_succ,add_assoc]

theorem stepD {R C : ℕ} (H V : ℕ → ℕ → ℤ)
    (hs : ∀ i j, i+2<R → j+2<C → H i j+V i (j+1)=V i j+H (i+1) j)
    (i j : ℕ) (hi : i+2<R) (hj : j+1<C) : potential H V (i+1) j=potential H V i j+V i j := by
  induction j with
  | zero => simp [potential,Finset.sum_range_succ]
  | succ j ih =>
    rw [stepR,stepR H V i j,ih (by omega),add_assoc,←hs i j hi hj,←add_assoc]

theorem const_of_rank {R C : ℕ} (A : ℕ → ℕ → Prop) (tag rank : ℕ → ℕ → ℕ) (P : ℕ → ℕ → ℤ)
    (down : ∀ i j, On R C i j → A i j → rank i j=0 ∨
      ∃ k l, On R C k l ∧ A k l ∧ tag k l=tag i j ∧ rank k l<rank i j ∧ Touch i j k l)
    (unique : ∀ i j k l, On R C i j → On R C k l → A i j → A k l →
      tag i j=tag k l → rank i j=0 → rank k l=0 → i=k ∧ j=l)
    (same : ∀ i j k l, On R C i j → On R C k l → A i j → A k l → Touch i j k l → P i j=P k l) :
    ∀ i j k l, On R C i j → On R C k l → A i j → A k l → tag i j=tag k l → P i j=P k l := by
  have descend (m : ℕ) (i j : ℕ) (hh : rank i j=m) (hV : On R C i j) (hA : A i j) :
      ∃ k l, On R C k l ∧ A k l ∧ tag k l=tag i j ∧ rank k l=0 ∧ P k l=P i j := by
    induction m using Nat.strong_induction_on generalizing i j with
    | ind m ih =>
      obtain hz | ⟨k,l,hK,hB,ht,hr,hN⟩ := down i j hV hA
      · exact ⟨i,j,hV,hA,rfl,hz,rfl⟩
      · obtain ⟨x,y,hX,hY,ht',hr',hp⟩ := ih (rank k l) (by omega) k l rfl hK hB
        exact ⟨x,y,hX,hY,ht'.trans ht,hr',hp.trans (same i j k l hV hK hA hB hN).symm⟩
  intro i j k l hi hk hI hK e
  obtain ⟨x,y,hX,hY,hB,h0,hp⟩ := descend _ i j rfl hi hI
  obtain ⟨u,v,hU,hV,hC,h1,hq⟩ := descend _ k l rfl hk hK
  obtain ⟨rfl,rfl⟩ := unique x y u v hX hU hY hV (hB.trans (e.trans hC.symm)) h0 h1
  exact hp.symm.trans hq

theorem tag_of_touch {R C : ℕ} {A : ℕ → ℕ → Prop} {q : ℕ → ℕ → ℕ}
    (right : ∀ i j, i+1<R → j+2<C → A i j → A i (j+1) → q i j=q i (j+1))
    (down : ∀ i j, i+2<R → j+1<C → A i j → A (i+1) j → q i j=q (i+1) j)
    (i j k l : ℕ) (hi : On R C i j) (hk : On R C k l) (hn : Touch i j k l) (h₁ : A i j) (h₂ : A k l) :
    q i j=q k l := by
  rcases hn with ⟨hK,hL|hL⟩|⟨hL,hK|hK⟩
  · subst k; subst l
    exact right i j hi.1 (by have := hk.2; omega) h₁ h₂
  · subst k; subst j
    exact (right i l hk.1 (by have := hi.2; omega) h₂ h₁).symm
  · subst l; subst k
    exact down i j (by have := hk.1; omega) hi.2 h₁ h₂
  · subst l; subst i
    exact (down k j (by have := hi.1; omega) hk.2 h₂ h₁).symm

noncomputable def value {R C : ℕ} (A : ℕ → ℕ → Prop) (tag : ℕ → ℕ → ℕ) (P : ℕ → ℕ → ℤ)
    (a : ℕ) : ℤ := by
  classical
  exact if h : ∃ z : ℕ × ℕ, On R C z.1 z.2 ∧ A z.1 z.2 ∧ tag z.1 z.2=a then
    P h.choose.1 h.choose.2
  else 0

theorem value_on {R C : ℕ} {A : ℕ → ℕ → Prop} {tag : ℕ → ℕ → ℕ} {P : ℕ → ℕ → ℤ}
    (hc : ∀ i j k l, On R C i j → On R C k l → A i j → A k l → tag i j=tag k l → P i j=P k l)
    {i j : ℕ} (h : On R C i j) (hA : A i j) :
    value (R := R) (C := C) A tag P (tag i j)=P i j := by
  classical
  have hh : ∃ z : ℕ × ℕ, On R C z.1 z.2 ∧ A z.1 z.2 ∧ tag z.1 z.2=tag i j :=
    ⟨(i,j),h,hA,rfl⟩
  rw [value,dif_pos hh]
  exact hc _ _ i j hh.choose_spec.1 h hh.choose_spec.2.1 hA hh.choose_spec.2.2

theorem touch_symm {i j k l : ℕ} (h : Touch i j k l) : Touch k l i j := by
  unfold Touch at *
  omega

def Empty (R C : ℕ) (d : ℕ → ℕ → Fin 3) (p : Pos) : Prop :=
  On R C p.1 p.2 ∧ d p.1 p.2=0

def EmptyLink (R C : ℕ) (d : ℕ → ℕ → Fin 3) (p q : Pos) : Prop :=
  Empty R C d p ∧ Empty R C d q ∧ Touch p.1 p.2 q.1 q.2

abbrev Reach (R C : ℕ) (d : ℕ → ℕ → Fin 3) (p q : Pos) :=
  Relation.ReflTransGen (EmptyLink R C d) p q

theorem reach_symm {R C : ℕ} {d : ℕ → ℕ → Fin 3} {p q : Pos} (h : Reach R C d p q) :
    Reach R C d q p := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    exact (Relation.ReflTransGen.single
      (show EmptyLink R C d _ _ from ⟨h.2.1,h.1,touch_symm h.2.2⟩)).trans ih

theorem reach_preserves {R C : ℕ} {d : ℕ → ℕ → Fin 3} {β : Type}
    (v : ℕ → ℕ → β)
    (hv : ∀ p q, EmptyLink R C d p q → v p.1 p.2=v q.1 q.2)
    {p q : Pos} (h : Reach R C d p q) : v p.1 p.2=v q.1 q.2 := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (hv _ _ h)

def access (R C : ℕ) (d : ℕ → ℕ → Fin 3) (p : Pos) (z : ℕ) :=
  Reach R C d p (Nat.unpair z)

theorem access_some (R C : ℕ) (d : ℕ → ℕ → Fin 3) (p : Pos) :
    ∃ z, access R C d p z := by
  refine ⟨Nat.pair p.1 p.2,?_⟩
  simp only [access,Nat.unpair_pair]
  cases p
  exact .refl

noncomputable def rep (R C : ℕ) (d : ℕ → ℕ → Fin 3) (i j : ℕ) : ℕ := by
  letI : DecidablePred (access R C d (i,j)) := fun _ => Classical.propDecidable _
  exact Nat.find (access_some R C d (i,j))

theorem rep_reach {R C : ℕ} {d : ℕ → ℕ → Fin 3} (i j : ℕ) :
    Reach R C d (i,j) (Nat.unpair (rep R C d i j)) := by
  exact @Nat.find_spec _ (fun _ => Classical.propDecidable _) (access_some R C d (i,j))

theorem rep_agrees {R C : ℕ} {d : ℕ → ℕ → Fin 3} {i j k l : ℕ}
    (h : Reach R C d (i,j) (k,l)) : rep R C d i j = rep R C d k l := by
  classical
  apply Nat.le_antisymm
  · exact @Nat.find_min' _ (fun _ => Classical.propDecidable _)
      (access_some R C d (i,j)) _ (h.trans (rep_reach k l))
  · exact @Nat.find_min' _ (fun _ => Classical.propDecidable _)
      (access_some R C d (k,l)) _ ((reach_symm h).trans (rep_reach i j))

theorem rep_connect {R C : ℕ} {d : ℕ → ℕ → Fin 3} {i j k l : ℕ}
    (h : rep R C d i j=rep R C d k l) : Reach R C d (i,j) (k,l) := by
  have hi := rep_reach (R:=R) (C:=C) (d:=d) i j
  have hk := rep_reach (R:=R) (C:=C) (d:=d) k l
  rw [h] at hi
  exact hi.trans (reach_symm hk)

def Fit (G : Grid) (g e : ℕ) (u : ℤ) :=
  ∀ i j k l : ℕ, i+1<G.R → j+1<G.C → k+1<G.R → l+1<G.C →
    G.d i j≠0 → G.d k l≠0 → G.grp i j=g → G.grp k l=e →
    ∀ a b p q : ℕ, a≤1 → b≤1 → p≤1 → q≤1 →
      |G.f g (i+a) (j+b)-G.f e (k+p) (l+q)-u| ≤ dist (i+a,j+b) (k+p,l+q)

theorem fit_flip {G : Grid} {g e : ℕ} {u : ℤ} (h : Fit G g e u) :
    Fit G e g (-u) := by
  intro i j k l hi hj hk hl hd he hg hs a b p q ha hb hp hq
  have h' := h k l i j hk hl hi hj he hd hs hg p q a b hp hq ha hb
  rw [dist_comm] at h'
  rwa [show G.f e (i+a) (j+b)-G.f g (k+p) (l+q)-(-u) =
      -(G.f g (k+p) (l+q)-G.f e (i+a) (j+b)-u) by ring,abs_neg]

theorem fit_zero {G : Grid} {g : ℕ} {u : ℤ} (h : Fit G g g u) : Fit G g g 0 := by
  intro i j k l hi hj hk hl hd he hg hs a b p q ha hb hp hq
  have h' := h i j k l hi hj hk hl hd he hg hs a b p q ha hb hp hq
  have h'' := fit_flip h i j k l hi hj hk hl hd he hg hs a b p q ha hb hp hq
  obtain ⟨h₁,h₂⟩ := abs_le.mp h'
  obtain ⟨h₃,h₄⟩ := abs_le.mp h''
  exact abs_le.mpr ⟨by linarith,by linarith⟩

noncomputable def off (G : Grid) (hf : ∀ g e, ∃ u, Fit G g e u) (g e : ℕ) : ℤ :=
  if g=e then 0 else if g<e then (hf g e).choose else -(hf e g).choose

theorem off_swap (G : Grid) (hf : ∀ g e, ∃ u, Fit G g e u) (g e : ℕ) :
    off G hf e g = -off G hf g e := by
  rcases lt_trichotomy g e with h|rfl|h
  · simp [off,h,h.ne,h.ne',not_lt_of_ge h.le]
  · simp [off]
  · simp [off,h,h.ne,h.ne',not_lt_of_ge h.le]

theorem off_fit (G : Grid) (hf : ∀ g e, ∃ u, Fit G g e u) (g e : ℕ) :
    Fit G g e (off G hf g e) := by
  rcases lt_trichotomy g e with h|rfl|h
  · simpa only [off,ite_eq_right h.ne,ite_eq_left h] using (hf g e).choose_spec
  · simpa [off] using fit_zero (hf g g).choose_spec
  · simpa only [off,ite_eq_right h.ne',ite_eq_right (not_lt_of_ge h.le)] using fit_flip (hf e g).choose_spec

noncomputable def anchor (B : ℕ → ℕ → Prop) (r : ℕ) : ℕ := by
  classical
  exact if h : ∃ g, B r g then h.choose else 0

theorem anchor_border {B : ℕ → ℕ → Prop} {r g : ℕ} (h : B r g) :
    B r (anchor B r) := by
  classical
  have ex : ∃ g, B r g := ⟨g,h⟩
  rw [anchor,dite_eq_left ex]
  exact ex.choose_spec

noncomputable def bias (B : ℕ → ℕ → Prop) (T : ℕ → ℕ → ℤ) (r g : ℕ) : ℤ :=
  T (anchor B r) g

theorem bias_delta {B : ℕ → ℕ → Prop} {T : ℕ → ℕ → ℤ}
    (two : ∀ r i j k, B r i → B r j → B r k → i=j ∨ i=k ∨ j=k)
    (diag : ∀ i, T i i=0) (symm : ∀ i j, T j i= -T i j)
    {r g e : ℕ} (hg : B r g) (he : B r e) :
    bias B T r e-bias B T r g = T g e := by
  by_cases h : g=e
  · subst e
    simp [diag]
  have h' : anchor B r=g ∨ anchor B r=e := by
    rcases two r (anchor B r) g e (anchor_border hg) hg he with ha|ha|ha
    · exact .inl ha
    · exact .inr ha
    · exact (h ha).elim
  rcases h' with h'|h'
  · simp [bias,h',diag]
  · simp [bias,h',diag,symm g e]

noncomputable def weight (B : ℕ → ℕ → Prop) (T : ℕ → ℕ → ℤ) (x y : Label) : ℤ :=
  if x.1=y.1 then 0 else if x.1 then -bias B T y.2 x.2 else bias B T x.2 y.2

theorem weight_swap (B : ℕ → ℕ → Prop) (T : ℕ → ℕ → ℤ) (x y : Label) :
    weight B T y x = -weight B T x y := by
  rcases x with ⟨x,i⟩
  rcases y with ⟨y,j⟩
  cases x <;> cases y <;> simp [weight]

theorem quad (B : ℕ → ℕ → Prop) (T : ℕ → ℕ → ℤ)
    (two : ∀ r i j k, B r i → B r j → B r k → i=j ∨ i=k ∨ j=k)
    (diag : ∀ i, T i i=0) (symm : ∀ i j, T j i= -T i j)
    (x y z w : Label)
    (hxy : Compatible B x y) (hyz : Compatible B y z)
    (hxw : Compatible B x w) (hwz : Compatible B w z) :
    weight B T x y+weight B T y z = weight B T x w+weight B T w z := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  rcases z with ⟨k,z⟩
  rcases w with ⟨l,w⟩
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp [Compatible,weight] at *
  all_goals try (subst_vars; rfl)
  all_goals try (subst_vars; ring)
  · have h₁ := bias_delta two diag symm hxy hxw
    have h₂ := bias_delta two diag symm hyz hwz
    linarith
  · have h₁ := bias_delta two diag symm hxy hyz
    have h₂ := bias_delta two diag symm hxw hwz
    linarith

theorem step_flip {a b w : ℤ} (h : b=a+w) : a=b+(-w) := by omega

theorem touch_step {R C : ℕ} (B : ℕ → ℕ → Prop) (T : ℕ → ℕ → ℤ) (L : ℕ → ℕ → Label)
    (H V : ℕ → ℕ → ℤ)
    (hh : ∀ i j, H i j=weight B T (L i j) (L i (j+1)))
    (hv : ∀ i j, V i j=weight B T (L i j) (L (i+1) j))
    (hs : ∀ i j, i+2<R → j+2<C → H i j+V i (j+1)=V i j+H (i+1) j)
    {i j k l : ℕ} (hi : On R C i j) (hk : On R C k l) (ht : Touch i j k l) :
    potential H V k l=potential H V i j+weight B T (L i j) (L k l) := by
  rcases ht with ⟨hK,hL|hL⟩|⟨hL,hK|hK⟩
  · subst k; subst l
    rw [stepR,hh]
  · subst k; subst j
    rw [weight_swap B T (L i l) (L i (l+1)),←hh]
    exact step_flip (stepR H V i l)
  · subst l; subst k
    rw [stepD H V hs i j (by have := hk.1; omega) hi.2,hv]
  · subst l; subst i
    rw [weight_swap B T (L k j) (L (k+1) j),←hv]
    exact step_flip (stepD H V hs k j (by have := hi.1; omega) hi.2)

set_option maxHeartbeats 1000000 in
theorem integrate (R C : ℕ) (d : ℕ → ℕ → Fin 3) (grp rk : ℕ → ℕ → ℕ)
    (hrD : ∀ i j, i+1<R → j+2<C → d i j≠0 → d i (j+1)≠0 → grp i j=grp i (j+1))
    (hdD : ∀ i j, i+2<R → j+1<C → d i j≠0 → d (i+1) j≠0 → grp i j=grp (i+1) j)
    (dnD : ∀ i j, On R C i j → d i j≠0 → rk i j=0 ∨
      ∃ k l, On R C k l ∧ d k l≠0 ∧ grp k l=grp i j ∧ rk k l<rk i j ∧ Touch i j k l)
    (uqD : ∀ i j k l, On R C i j → On R C k l → d i j≠0 → d k l≠0 →
      grp i j=grp k l → rk i j=0 → rk k l=0 → i=k ∧ j=l)
    (T : ℕ → ℕ → ℤ) (diag : ∀ i, T i i=0) (symm : ∀ i j, T j i= -T i j)
    (two : ∀ r i j k, Border R C d grp (rep R C d) r i → Border R C d grp (rep R C d) r j →
      Border R C d grp (rep R C d) r k → i=j ∨ i=k ∨ j=k) :
    ∃ t : ℕ → ℤ, ∀ r i j, Border R C d grp (rep R C d) r i → Border R C d grp (rep R C d) r j →
      t j-t i=T i j := by
  let B := Border R C d grp (rep R C d)
  let L := label d grp (rep R C d)
  let W := weight B T
  let H (i j : ℕ) := W (L i j) (L i (j+1))
  let V (i j : ℕ) := W (L i j) (L (i+1) j)
  let P := potential H V
  have hc (i j k l : ℕ) (hi : On R C i j) (hk : On R C k l) (ht : Touch i j k l) :
      Compatible B (L i j) (L k l) := by
    apply labCompatible d grp (rep R C d) i j k l hi hk ht
    · intro ha hb
      apply rep_agrees
      exact .single (show EmptyLink R C d (i,j) (k,l) from ⟨⟨hi,ha⟩,⟨hk,hb⟩,ht⟩)
    · exact tag_of_touch hrD hdD i j k l hi hk ht
  have hs (i j : ℕ) (hi : i+2<R) (hj : j+2<C) : H i j+V i (j+1)=V i j+H (i+1) j := by
    have h₀ : On R C i j := ⟨by omega,by omega⟩
    have h₁ : On R C i (j+1) := ⟨by omega,by omega⟩
    have h₂ : On R C (i+1) (j+1) := ⟨by omega,by omega⟩
    have h₃ : On R C (i+1) j := ⟨by omega,by omega⟩
    exact quad B T two diag symm _ _ _ _
      (hc _ _ _ _ h₀ h₁ (Or.inl ⟨rfl,Or.inl rfl⟩))
      (hc _ _ _ _ h₁ h₂ (Or.inr ⟨rfl,Or.inl rfl⟩))
      (hc _ _ _ _ h₀ h₃ (Or.inr ⟨rfl,Or.inl rfl⟩))
      (hc _ _ _ _ h₃ h₂ (Or.inl ⟨rfl,Or.inl rfl⟩))
  have step {i j k l : ℕ} (hi : On R C i j) (hk : On R C k l) (ht : Touch i j k l) :
      P k l=P i j+W (L i j) (L k l) :=
    touch_step B T L H V (fun _ _ => rfl) (fun _ _ => rfl) hs hi hk ht
  have Gval := const_of_rank (fun i j => d i j≠0) grp rk P dnD uqD (by
    intro i j k l hi hk hI hK ht
    exact (by simpa [W,L,label,weight,hI,hK] using step hi hk ht : P k l=P i j).symm)
  have Eval (i j k l : ℕ) (h : rep R C d i j=rep R C d k l) : P i j=P k l := by
    apply reach_preserves P _ (rep_connect h)
    rintro ⟨i,j⟩ ⟨k,l⟩ ⟨⟨hi,ha⟩,⟨hk,hb⟩,ht⟩
    exact (by simpa [W,L,label,weight,ha,hb] using step hi hk ht : P k l=P i j).symm
  refine ⟨value (R := R) (C := C) (fun i j => d i j≠0) grp P,?_⟩
  rintro r g e (hg : B r g) (he : B r e)
  have hb := bias_delta two diag symm hg he
  obtain ⟨i,j,k,l,hi,hj,hI,hr,hk,hl,hK,hG,ht⟩ := hg
  obtain ⟨i',j',k',l',hi',hj',hI',hr',hk',hl',hK',hE,ht'⟩ := he
  subst g
  subst e
  rw [value_on Gval ⟨hk,hl⟩ hK,value_on Gval ⟨hk',hl'⟩ hK']
  have hEq := Eval i j i' j' (hr.trans hr'.symm)
  have hA : P k l=P i j+bias B T r (grp k l) := by
    simpa [W,L,label,weight,hI,hK,hr] using step ⟨hi,hj⟩ ⟨hk,hl⟩ ht
  have hB : P k' l'=P i' j'+bias B T r (grp k' l') := by
    simpa [W,L,label,weight,hI',hK',hr'] using step ⟨hi',hj'⟩ ⟨hk',hl'⟩ ht'
  calc
    P k' l'-P k l = bias B T r (grp k' l')-bias B T r (grp k l) := by
      rw [hA,hB,hEq]
      ring
    _ = T (grp k l) (grp k' l') := hb

end Shift

end PEqualNP.Outside.L_lib_25798_aux

set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_25798 :
    ∀ (R C : ℕ) (d : ℕ → ℕ → Fin 3) (grp rk reg : ℕ → ℕ → ℕ) (f : ℕ → ℕ → ℕ → ℤ),
  (∀ i j : ℕ, i + 1 < R → j + 2 < C → d i j ≠ 0 → d i (j + 1) ≠ 0 → grp i j = grp i (j + 1)) →
  (∀ i j : ℕ, i + 2 < R → j + 1 < C → d i j ≠ 0 → d (i + 1) j ≠ 0 → grp i j = grp (i + 1) j) →
  (∀ i j : ℕ, i + 1 < R → j + 1 < C → d i j ≠ 0 → (rk i j = 0 ∨ (∃ k l : ℕ, k + 1 < R ∧ l + 1 < C ∧ d k l ≠ 0 ∧ grp k l = grp i j ∧ rk k l < rk i j ∧ ((k = i ∧ (l = j + 1 ∨ j = l + 1)) ∨ (l = j ∧ (k = i + 1 ∨ i = k + 1)))))) →
  (∀ i j k l : ℕ, i + 1 < R → j + 1 < C → k + 1 < R → l + 1 < C → d i j ≠ 0 → d k l ≠ 0 → grp i j = grp k l → rk i j = 0 → rk k l = 0 → (i = k ∧ j = l)) →
  (∀ i j : ℕ, i + 1 < R → j + 2 < C → d i j = 0 → d i (j + 1) = 0 → reg i j = reg i (j + 1)) →
  (∀ i j : ℕ, i + 2 < R → j + 1 < C → d i j = 0 → d (i + 1) j = 0 → reg i j = reg (i + 1) j) →
  (∀ i1 j1 i2 j2 i3 j3 k1 l1 k2 l2 k3 l3 : ℕ,
     i1 + 1 < R → j1 + 1 < C → d i1 j1 = 0 → i2 + 1 < R → j2 + 1 < C → d i2 j2 = 0 → i3 + 1 < R → j3 + 1 < C → d i3 j3 = 0 →
     reg i1 j1 = reg i2 j2 → reg i2 j2 = reg i3 j3 →
     k1 + 1 < R → l1 + 1 < C → d k1 l1 ≠ 0 → k2 + 1 < R → l2 + 1 < C → d k2 l2 ≠ 0 → k3 + 1 < R → l3 + 1 < C → d k3 l3 ≠ 0 →
     ((k1 = i1 ∧ (l1 = j1 + 1 ∨ j1 = l1 + 1)) ∨ (l1 = j1 ∧ (k1 = i1 + 1 ∨ i1 = k1 + 1))) → ((k2 = i2 ∧ (l2 = j2 + 1 ∨ j2 = l2 + 1)) ∨ (l2 = j2 ∧ (k2 = i2 + 1 ∨ i2 = k2 + 1))) → ((k3 = i3 ∧ (l3 = j3 + 1 ∨ j3 = l3 + 1)) ∨ (l3 = j3 ∧ (k3 = i3 + 1 ∨ i3 = k3 + 1))) →
     (grp k1 l1 = grp k2 l2 ∨ grp k1 l1 = grp k3 l3 ∨ grp k2 l2 = grp k3 l3)) →
  (∀ i j : ℕ, i + 1 < R → j + 1 < C →
       (d i j = 1 → (f (grp i j) i (j + 1) = f (grp i j) (i + 1) j ∧ f (grp i j) i j + f (grp i j) (i + 1) (j + 1) = 2 * f (grp i j) i (j + 1) ∧ |f (grp i j) i (j + 1) - f (grp i j) i j| = 1)) ∧
       (d i j = 2 → (f (grp i j) i j = f (grp i j) (i + 1) (j + 1) ∧ f (grp i j) i (j + 1) + f (grp i j) (i + 1) j = 2 * f (grp i j) i j ∧ |f (grp i j) i j - f (grp i j) i (j + 1)| = 1))) →
  ((∃ t : ℕ → ℤ,
      (∀ i j k l : ℕ, i + 1 < R → j + 1 < C → k + 1 < R → l + 1 < C → d i j ≠ 0 → d k l ≠ 0 →
       ∀ a b p q : ℕ, a ≤ 1 → b ≤ 1 → p ≤ 1 → q ≤ 1 →
         |(f (grp i j) (i + a) (j + b) + t (grp i j)) - (f (grp k l) (k + p) (l + q) + t (grp k l))| ≤ ((Nat.dist (i + a) (k + p) + Nat.dist (j + b) (l + q) : ℕ) : ℤ))) ↔
   (∀ g e : ℕ, ∃ u : ℤ,
       ∀ i j k l : ℕ, i + 1 < R → j + 1 < C → k + 1 < R → l + 1 < C → d i j ≠ 0 → d k l ≠ 0 → grp i j = g → grp k l = e →
       ∀ a b p q : ℕ, a ≤ 1 → b ≤ 1 → p ≤ 1 → q ≤ 1 →
         |f g (i + a) (j + b) - f e (k + p) (l + q) - u| ≤ ((Nat.dist (i + a) (k + p) + Nat.dist (j + b) (l + q) : ℕ) : ℤ))) := by
  intro R C d grp rk reg f hrD hdD dnD uqD hrE hdE hThree _
  open L_lib_25798_aux in
  constructor
  · rintro ⟨t,ht⟩ g e
    refine ⟨t e-t g,?_⟩
    intro i j k l hi hj hk hl hI hK hg he a b p q ha hb hp hq
    have H := ht i j k l hi hj hk hl hI hK a b p q ha hb hp hq
    rw [hg,he] at H
    convert H using 2
    ring
  · intro hf
    let GR : Grid := ⟨R,C,d,grp,reg,f⟩
    have fits : ∀ g e, ∃ u, Shift.Fit GR g e u := hf
    let T := Shift.off GR fits
    let rnew := Shift.rep R C d
    have hReach {i j k l : ℕ} (h : rnew i j=rnew k l) : reg i j=reg k l := by
      apply Shift.reach_preserves reg _ (Shift.rep_connect h)
      rintro ⟨i,j⟩ ⟨k,l⟩ ⟨⟨hi,ha⟩,⟨hk,hb⟩,ht⟩
      exact Shift.tag_of_touch hrE hdE i j k l hi hk ht ha hb
    have hDown (i j : ℕ) (h : Shift.On R C i j) (hd : d i j≠0) :
        rk i j=0 ∨ ∃ k l, Shift.On R C k l ∧ d k l≠0 ∧ grp k l=grp i j ∧
          rk k l<rk i j ∧ Shift.Touch i j k l := by
      obtain hz|⟨k,l,hk,hl,hK,ht,hr,hN⟩ := dnD i j h.1 h.2 hd
      · exact .inl hz
      · exact .inr ⟨k,l,⟨hk,hl⟩,hK,ht,hr,hN⟩
    have hUnique (i j k l : ℕ) (h : Shift.On R C i j) (h' : Shift.On R C k l) :
        d i j≠0 → d k l≠0 → grp i j=grp k l → rk i j=0 → rk k l=0 → i=k ∧ j=l :=
      uqD i j k l h.1 h.2 h'.1 h'.2
    have hTwo : ∀ r a b c, Shift.Border R C d grp rnew r a → Shift.Border R C d grp rnew r b →
        Shift.Border R C d grp rnew r c → a=b ∨ a=c ∨ b=c := by
      rintro r a b c ⟨i,j,k,l,hi,hj,hI,hr,hk,hl,hK,rfl,ht⟩
        ⟨i',j',k',l',hi',hj',hI',hr',hk',hl',hK',rfl,ht'⟩
        ⟨i'',j'',k'',l'',hi'',hj'',hI'',hr'',hk'',hl'',hK'',rfl,ht''⟩
      exact hThree i j i' j' i'' j'' k l k' l' k'' l'' hi hj hI hi' hj' hI' hi'' hj'' hI''
        (hReach (hr.trans hr'.symm)) (hReach (hr'.trans hr''.symm)) hk hl hK hk' hl' hK'
        hk'' hl'' hK'' ht ht' ht''
    obtain ⟨t,ht⟩ := Shift.integrate R C d grp rk hrD hdD hDown hUnique T
      (fun i => by simp [T,Shift.off]) (Shift.off_swap GR fits) hTwo
    let G : Grid := ⟨R,C,d,grp,rnew,fun g i j => f g i j+t g⟩
    have heR (i j : ℕ) (hi : i+1<R) (hj : j+2<C)
        (h₁ : d i j=0) (h₂ : d i (j+1)=0) : rnew i j=rnew i (j+1) :=
      Shift.rep_agrees (.single (show Shift.EmptyLink R C d (i,j) (i,j+1) from
        ⟨⟨⟨hi,by omega⟩,h₁⟩,⟨⟨hi,by omega⟩,h₂⟩,.inl ⟨rfl,.inl rfl⟩⟩))
    have heD (i j : ℕ) (hi : i+2<R) (hj : j+1<C)
        (h₁ : d i j=0) (h₂ : d (i+1) j=0) : rnew i j=rnew (i+1) j :=
      Shift.rep_agrees (.single (show Shift.EmptyLink R C d (i,j) (i+1,j) from
        ⟨⟨⟨by omega,hj⟩,h₁⟩,⟨⟨by omega,hj⟩,h₂⟩,.inr ⟨rfl,.inl rfl⟩⟩))
    have adj : Adjoining G := board_adjoining G hrD hdD heR heD
    have border {g r : ℕ} (h : RawBorder G g r) : Shift.Border R C d grp rnew r g := h
    have H : Bounds G := by
      apply board_bounds G
      intro i j k l hi hj hk hl hI hK h a b p q ha hb hp hq
      have he : t (grp k l)-t (grp i j)=T (grp i j) (grp k l) := by
        rcases h with he|⟨r,h₁,h₂⟩
        · change grp i j=grp k l at he
          simp [he,T,Shift.off]
        · exact ht r _ _ (border h₁) (border h₂)
      have H := Shift.off_fit GR fits (grp i j) (grp k l)
        i j k l hi hj hk hl hI hK rfl rfl a b p q ha hb hp hq
      change |f (grp i j) (i+a) (j+b)-f (grp k l) (k+p) (l+q)-T (grp i j) (grp k l)| ≤ _ at H
      change |f (grp i j) (i+a) (j+b)+t (grp i j)-(f (grp k l) (k+p) (l+q)+t (grp k l))| ≤ _
      rw [← he] at H
      convert H using 2
      ring
    exact ⟨t,board_lip H adj⟩
