import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_169_aux.Marker
open PEqualNP.ProofComplexity Finset
abbrev V := Fin 5 × Fin 4
abbrev C := Clause V
abbrev L := V × Bool
def join (p n : C) (w : V) := p.erase (w,true) ∪ n.erase (w,false)
inductive Op
  | ax (c : C)
  | step (p n : C) (w : V)
  deriving DecidableEq
def output : Op → C
  | .ax c => c
  | .step p n w => join p n w
inductive Run (F : Set C) : List Op → Prop
  | nil : Run F []
  | ax {t : List Op} (h : Run F t) {c : C} (raw : c∈F) : Run F (.ax c::t)
  | step {t : List Op} (h : Run F t) {p n : C} {w : V}
      (pa : p∈t.map output) (na : n∈t.map output) (pos : (w,true)∈p) (neg : (w,false)∈n) :
      Run F (.step p n w::t)
theorem record {F : Set C} {p : List C} (h : IsDerivation F p) : ∃ t, Run F t ∧ t.map output=p := by
  induction h with
  | nil => exact ⟨[], Run.nil,rfl⟩
  | @ax p c h raw ih =>
    obtain ⟨t,run,rfl⟩ := ih
    exact ⟨.ax c::t,run.ax raw,rfl⟩
  | @res t p n c h mp mn rs ih =>
    obtain ⟨u,run,rfl⟩ := ih
    obtain ⟨w,pp,nn,rfl⟩ := rs
    exact ⟨.step p n w::u,run.step mp mn pp nn,rfl⟩
def col (h : Fin 4) : C := Finset.univ.image (fun i : Fin 4 => ((i.castSucc,h),true))
def unit (h : Fin 4) : C := {((4,h),false)}
def rawCore : Set C := {c | c∈PHP 5 4 ∧ ∀ l∈c, l.1.1 ≠ 4}
def cross (z : Fin 4 × Fin 4) : C := {((z.1.castSucc,z.2),false),((4,z.2),false)}
def marked (c : C) : Bool := decide (∃ z : Fin 4 × Fin 4, c=cross z)
def deleted : Set C := {c | c∈rawCore ∨ marked c=true}
def price : Op → Bool
  | .ax c => !marked c
  | .step _ n _ => !marked n
def c1 : C := {((0,0),false), ((4,0),false)}
def c2 : C := {((1,0),true), ((2,0),true), ((3,0),true), ((4,0),false)}
def c3 : C := {((1,0),false), ((4,0),false)}
def c4 : C := {((2,0),true), ((3,0),true), ((4,0),false)}
def c5 : C := {((2,0),false), ((4,0),false)}
def c6 : C := {((3,0),true), ((4,0),false)}
def c7 : C := {((3,0),false), ((4,0),false)}
def c8 : C := {((4,0),false)}
def c9 : C := {((0,1),false), ((4,1),false)}
def c10 : C := {((1,1),true), ((2,1),true), ((3,1),true), ((4,1),false)}
def c11 : C := {((1,1),false), ((4,1),false)}
def c12 : C := {((2,1),true), ((3,1),true), ((4,1),false)}
def c13 : C := {((2,1),false), ((4,1),false)}
def c14 : C := {((3,1),true), ((4,1),false)}
def c15 : C := {((3,1),false), ((4,1),false)}
def c16 : C := {((4,1),false)}
def c17 : C := {((0,2),false), ((4,2),false)}
def c18 : C := {((1,2),true), ((2,2),true), ((3,2),true), ((4,2),false)}
def c19 : C := {((1,2),false), ((4,2),false)}
def c20 : C := {((2,2),true), ((3,2),true), ((4,2),false)}
def c21 : C := {((2,2),false), ((4,2),false)}
def c22 : C := {((3,2),true), ((4,2),false)}
def c23 : C := {((3,2),false), ((4,2),false)}
def c24 : C := {((4,2),false)}
def c25 : C := {((0,3),false), ((4,3),false)}
def c26 : C := {((1,3),true), ((2,3),true), ((3,3),true), ((4,3),false)}
def c27 : C := {((1,3),false), ((4,3),false)}
def c28 : C := {((2,3),true), ((3,3),true), ((4,3),false)}
def c29 : C := {((2,3),false), ((4,3),false)}
def c30 : C := {((3,3),true), ((4,3),false)}
def c31 : C := {((3,3),false), ((4,3),false)}
def c32 : C := {((4,3),false)}
def suffix : List C := [c32, c31, c30, c29, c28, c27, c26, c25, c24, c23, c22, c21, c20, c19, c18, c17, c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]

theorem widen {π : List C} (d : IsDerivation rawCore π) : IsDerivation deleted π := by
  induction d with
  | nil => exact .nil
  | ax _ raw ih => exact .ax ih (Or.inl raw)
  | res _ mp mn rule ih => exact .res ih mp mn rule
set_option maxHeartbeats 3200000 in
theorem build (π : List C) (d : IsDerivation rawCore π) (cols : ∀ h, col h∈π) :
    IsDerivation deleted (suffix++π) := by
  have der:=widen d
  let l1 := c1 :: π
  have d1 : IsDerivation deleted l1 := .ax der (Or.inr (by decide +kernel))
  let l2 := c2 :: l1
  have d2 : IsDerivation deleted l2 := .res d1 (List.mem_cons_of_mem c1 (cols 0)) ((show c1 ∈ _ :: _ from List.mem_cons_self)) ⟨(0,0), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l3 := c3 :: l2
  have d3 : IsDerivation deleted l3 := .ax d2 (Or.inr (by decide +kernel))
  let l4 := c4 :: l3
  have d4 : IsDerivation deleted l4 := .res d3 (List.mem_cons_of_mem c3 ((show c2 ∈ _ :: _ from List.mem_cons_self))) ((show c3 ∈ _ :: _ from List.mem_cons_self)) ⟨(1,0), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l5 := c5 :: l4
  have d5 : IsDerivation deleted l5 := .ax d4 (Or.inr (by decide +kernel))
  let l6 := c6 :: l5
  have d6 : IsDerivation deleted l6 := .res d5 (List.mem_cons_of_mem c5 ((show c4 ∈ _ :: _ from List.mem_cons_self))) ((show c5 ∈ _ :: _ from List.mem_cons_self)) ⟨(2,0), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l7 := c7 :: l6
  have d7 : IsDerivation deleted l7 := .ax d6 (Or.inr (by decide +kernel))
  let l8 := c8 :: l7
  have d8 : IsDerivation deleted l8 := .res d7 (List.mem_cons_of_mem c7 ((show c6 ∈ _ :: _ from List.mem_cons_self))) ((show c7 ∈ _ :: _ from List.mem_cons_self)) ⟨(3,0), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l9 := c9 :: l8
  have d9 : IsDerivation deleted l9 := .ax d8 (Or.inr (by decide +kernel))
  let l10 := c10 :: l9
  have d10 : IsDerivation deleted l10 := .res d9 (List.mem_cons_of_mem c9 (List.mem_cons_of_mem c8 (List.mem_cons_of_mem c7 (List.mem_cons_of_mem c6 (List.mem_cons_of_mem c5 (List.mem_cons_of_mem c4 (List.mem_cons_of_mem c3 (List.mem_cons_of_mem c2 (List.mem_cons_of_mem c1 (cols 1)))))))))) ((show c9 ∈ _ :: _ from List.mem_cons_self)) ⟨(0,1), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l11 := c11 :: l10
  have d11 : IsDerivation deleted l11 := .ax d10 (Or.inr (by decide +kernel))
  let l12 := c12 :: l11
  have d12 : IsDerivation deleted l12 := .res d11 (List.mem_cons_of_mem c11 ((show c10 ∈ _ :: _ from List.mem_cons_self))) ((show c11 ∈ _ :: _ from List.mem_cons_self)) ⟨(1,1), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l13 := c13 :: l12
  have d13 : IsDerivation deleted l13 := .ax d12 (Or.inr (by decide +kernel))
  let l14 := c14 :: l13
  have d14 : IsDerivation deleted l14 := .res d13 (List.mem_cons_of_mem c13 ((show c12 ∈ _ :: _ from List.mem_cons_self))) ((show c13 ∈ _ :: _ from List.mem_cons_self)) ⟨(2,1), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l15 := c15 :: l14
  have d15 : IsDerivation deleted l15 := .ax d14 (Or.inr (by decide +kernel))
  let l16 := c16 :: l15
  have d16 : IsDerivation deleted l16 := .res d15 (List.mem_cons_of_mem c15 ((show c14 ∈ _ :: _ from List.mem_cons_self))) ((show c15 ∈ _ :: _ from List.mem_cons_self)) ⟨(3,1), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l17 := c17 :: l16
  have d17 : IsDerivation deleted l17 := .ax d16 (Or.inr (by decide +kernel))
  let l18 := c18 :: l17
  have d18 : IsDerivation deleted l18 := .res d17 (List.mem_cons_of_mem c17 (List.mem_cons_of_mem c16 (List.mem_cons_of_mem c15 (List.mem_cons_of_mem c14 (List.mem_cons_of_mem c13 (List.mem_cons_of_mem c12 (List.mem_cons_of_mem c11 (List.mem_cons_of_mem c10 (List.mem_cons_of_mem c9 (List.mem_cons_of_mem c8 (List.mem_cons_of_mem c7 (List.mem_cons_of_mem c6 (List.mem_cons_of_mem c5 (List.mem_cons_of_mem c4 (List.mem_cons_of_mem c3 (List.mem_cons_of_mem c2 (List.mem_cons_of_mem c1 (cols 2)))))))))))))))))) ((show c17 ∈ _ :: _ from List.mem_cons_self)) ⟨(0,2), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l19 := c19 :: l18
  have d19 : IsDerivation deleted l19 := .ax d18 (Or.inr (by decide +kernel))
  let l20 := c20 :: l19
  have d20 : IsDerivation deleted l20 := .res d19 (List.mem_cons_of_mem c19 ((show c18 ∈ _ :: _ from List.mem_cons_self))) ((show c19 ∈ _ :: _ from List.mem_cons_self)) ⟨(1,2), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l21 := c21 :: l20
  have d21 : IsDerivation deleted l21 := .ax d20 (Or.inr (by decide +kernel))
  let l22 := c22 :: l21
  have d22 : IsDerivation deleted l22 := .res d21 (List.mem_cons_of_mem c21 ((show c20 ∈ _ :: _ from List.mem_cons_self))) ((show c21 ∈ _ :: _ from List.mem_cons_self)) ⟨(2,2), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l23 := c23 :: l22
  have d23 : IsDerivation deleted l23 := .ax d22 (Or.inr (by decide +kernel))
  let l24 := c24 :: l23
  have d24 : IsDerivation deleted l24 := .res d23 (List.mem_cons_of_mem c23 ((show c22 ∈ _ :: _ from List.mem_cons_self))) ((show c23 ∈ _ :: _ from List.mem_cons_self)) ⟨(3,2), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l25 := c25 :: l24
  have d25 : IsDerivation deleted l25 := .ax d24 (Or.inr (by decide +kernel))
  let l26 := c26 :: l25
  have d26 : IsDerivation deleted l26 := .res d25 (List.mem_cons_of_mem c25 (List.mem_cons_of_mem c24 (List.mem_cons_of_mem c23 (List.mem_cons_of_mem c22 (List.mem_cons_of_mem c21 (List.mem_cons_of_mem c20 (List.mem_cons_of_mem c19 (List.mem_cons_of_mem c18 (List.mem_cons_of_mem c17 (List.mem_cons_of_mem c16 (List.mem_cons_of_mem c15 (List.mem_cons_of_mem c14 (List.mem_cons_of_mem c13 (List.mem_cons_of_mem c12 (List.mem_cons_of_mem c11 (List.mem_cons_of_mem c10 (List.mem_cons_of_mem c9 (List.mem_cons_of_mem c8 (List.mem_cons_of_mem c7 (List.mem_cons_of_mem c6 (List.mem_cons_of_mem c5 (List.mem_cons_of_mem c4 (List.mem_cons_of_mem c3 (List.mem_cons_of_mem c2 (List.mem_cons_of_mem c1 (cols 3)))))))))))))))))))))))))) ((show c25 ∈ _ :: _ from List.mem_cons_self)) ⟨(0,3), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l27 := c27 :: l26
  have d27 : IsDerivation deleted l27 := .ax d26 (Or.inr (by decide +kernel))
  let l28 := c28 :: l27
  have d28 : IsDerivation deleted l28 := .res d27 (List.mem_cons_of_mem c27 ((show c26 ∈ _ :: _ from List.mem_cons_self))) ((show c27 ∈ _ :: _ from List.mem_cons_self)) ⟨(1,3), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l29 := c29 :: l28
  have d29 : IsDerivation deleted l29 := .ax d28 (Or.inr (by decide +kernel))
  let l30 := c30 :: l29
  have d30 : IsDerivation deleted l30 := .res d29 (List.mem_cons_of_mem c29 ((show c28 ∈ _ :: _ from List.mem_cons_self))) ((show c29 ∈ _ :: _ from List.mem_cons_self)) ⟨(2,3), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l31 := c31 :: l30
  have d31 : IsDerivation deleted l31 := .ax d30 (Or.inr (by decide +kernel))
  let l32 := c32 :: l31
  have d32 : IsDerivation deleted l32 := .res d31 (List.mem_cons_of_mem c31 ((show c30 ∈ _ :: _ from List.mem_cons_self))) ((show c31 ∈ _ :: _ from List.mem_cons_self)) ⟨(3,3), by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact d32

set_option maxHeartbeats 3200000 in
theorem from_columns {π : List C} (d : IsDerivation rawCore π) (c : ∀ j, col j∈π) :
    ∃ t, IsDerivation deleted t ∧ t.length=π.length+32 ∧ ∀ j, unit j∈t := by
  have size : suffix.length=32 := rfl
  refine ⟨suffix++π,build _ d c,by rw [List.length_append,size,Nat.add_comm],fun j=>?_⟩
  apply List.mem_append_left
  fin_cases j <;> decide +kernel

end PEqualNP.Outside.L_pcx_169_aux.Marker
