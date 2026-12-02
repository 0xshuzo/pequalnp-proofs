import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_167.PairUpper
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]
theorem sat_res {C D R : Clause V} (r : IsResolvent C D R) (a : V → Bool)
    (hc : ClauseSat a C) (hd : ClauseSat a D) : ClauseSat a R := by
  obtain ⟨v,_,_,rfl⟩ := r
  cases hv : a v with
  | false =>
    obtain ⟨l,hl,ev⟩ := hc
    have ne : l ≠ (v,true) := by
      intro e
      subst l
      simp [hv] at ev
    exact ⟨l, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ne,hl⟩), ev⟩
  | true =>
    obtain ⟨l,hl,ev⟩ := hd
    have ne : l ≠ (v,false) := by
      intro e
      subst l
      simp [hv] at ev
    exact ⟨l, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne,hl⟩), ev⟩


inductive Paid (B : List (Clause V)) : List (Clause V) → Prop where
  | base : Paid B B
  | step {p : List (Clause V)} {c d r : Clause V} (der : Paid B p)
      (cp : c ∈ p) (dp : d ∈ p) (rule : IsResolvent c d r) : Paid B (r::p)

abbrev C := Clause (Fin 5 × Fin 4)
def c0 : C := {((0,0),true),((0,1),true),((0,2),true),((0,3),true)}
def c1 : C := {((2,0),true),((2,1),true),((2,2),true),((2,3),true)}
def c2 : C := {((4,0),true),((4,1),true),((4,2),true),((4,3),true)}
def c3 : C := {((0,0),false),((3,0),false)}
def c4 : C := {((2,0),false),((3,0),false)}
def c5 : C := {((3,0),false),((4,0),false)}
def c6 : C := {((0,1),false),((2,1),false)}
def c7 : C := {((2,1),false),((4,1),false)}
def c8 : C := {((0,2),false),((1,2),false)}
def c9 : C := {((1,2),false),((2,2),false)}
def c10 : C := {((1,2),false),((3,2),false)}
def c11 : C := {((0,2),false),((4,2),false)}
def c12 : C := {((1,2),false),((4,2),false)}
def c13 : C := {((0,3),false),((1,3),false)}
def c14 : C := {((1,3),false),((2,3),false)}
def c15 : C := {((1,3),false),((3,3),false)}
def c16 : C := {((0,3),false),((4,3),false)}
def c17 : C := {((1,3),false),((4,3),false)}
def c18 : C := {((1,2),true),((1,3),true),((3,2),true),((3,3),true)}
def c19 : C := {((2,2),true),((2,3),true),((3,0),true),((3,2),true),((3,3),true)}
def c20 : C := {((2,2),true),((2,3),true),((3,2),true),((3,3),true),((2,0),false)}
private theorem r20 : IsResolvent c19 c4 c20 := ⟨(3,0),by decide,by decide,by decide⟩
def c21 : C := {((2,1),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true)}
private theorem r21 : IsResolvent c1 c20 c21 := ⟨(2,0),by decide,by decide,by decide⟩
def c22 : C := {((0,0),true),((0,2),true),((0,3),true),((2,1),false)}
private theorem r22 : IsResolvent c0 c6 c22 := ⟨(0,1),by decide,by decide,by decide⟩
def c23 : C := {((0,2),true),((0,3),true),((2,1),false),((3,0),false)}
private theorem r23 : IsResolvent c22 c3 c23 := ⟨(0,0),by decide,by decide,by decide⟩
def c24 : C := {((0,2),true),((1,3),false),((2,1),false),((3,0),false)}
private theorem r24 : IsResolvent c23 c13 c24 := ⟨(0,3),by decide,by decide,by decide⟩
def c25 : C := {((0,2),true),((1,2),true),((3,2),true),((3,3),true),((2,1),false),((3,0),false)}
private theorem r25 : IsResolvent c18 c24 c25 := ⟨(1,3),by decide,by decide,by decide⟩
def c26 : C := {((0,2),true),((3,2),true),((3,3),true),((2,1),false),((3,0),false),((4,2),false)}
private theorem r26 : IsResolvent c25 c12 c26 := ⟨(1,2),by decide,by decide,by decide⟩
def c27 : C := {((3,2),true),((3,3),true),((2,1),false),((3,0),false),((4,2),false)}
private theorem r27 : IsResolvent c26 c11 c27 := ⟨(0,2),by decide,by decide,by decide⟩
def c28 : C := {((3,2),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true),((2,1),false),((3,0),false)}
private theorem r28 : IsResolvent c2 c27 c28 := ⟨(4,2),by decide,by decide,by decide⟩
def c29 : C := {((3,2),true),((3,3),true),((4,0),true),((4,3),true),((2,1),false),((3,0),false)}
private theorem r29 : IsResolvent c28 c7 c29 := ⟨(4,1),by decide,by decide,by decide⟩
def c30 : C := {((3,2),true),((3,3),true),((4,3),true),((2,1),false),((3,0),false)}
private theorem r30 : IsResolvent c29 c5 c30 := ⟨(4,0),by decide,by decide,by decide⟩
def c31 : C := {((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,3),true),((2,1),false)}
private theorem r31 : IsResolvent c19 c30 c31 := ⟨(3,0),by decide,by decide,by decide⟩
def c32 : C := {((0,2),true),((0,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((2,1),false)}
private theorem r32 : IsResolvent c19 c23 c32 := ⟨(3,0),by decide,by decide,by decide⟩
def c33 : C := {((0,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((1,2),false),((2,1),false)}
private theorem r33 : IsResolvent c32 c8 c33 := ⟨(0,2),by decide,by decide,by decide⟩
def c34 : C := {((0,3),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((2,1),false)}
private theorem r34 : IsResolvent c18 c33 c34 := ⟨(1,2),by decide,by decide,by decide⟩
def c35 : C := {((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((2,1),false),((4,3),false)}
private theorem r35 : IsResolvent c34 c16 c35 := ⟨(0,3),by decide,by decide,by decide⟩
def c36 : C := {((2,2),true),((2,3),true),((3,2),true),((3,3),true),((2,1),false),((4,3),false)}
private theorem r36 : IsResolvent c35 c17 c36 := ⟨(1,3),by decide,by decide,by decide⟩
def c37 : C := {((2,2),true),((2,3),true),((3,2),true),((3,3),true),((2,1),false)}
private theorem r37 : IsResolvent c31 c36 c37 := ⟨(4,3),by decide,by decide,by decide⟩
def c38 : C := {((2,2),true),((2,3),true),((3,2),true),((3,3),true)}
private theorem r38 : IsResolvent c21 c37 c38 := ⟨(2,1),by decide,by decide,by decide⟩
def c39 : C := {((2,3),true),((3,2),true),((3,3),true),((1,2),false)}
private theorem r39 : IsResolvent c38 c9 c39 := ⟨(2,2),by decide,by decide,by decide⟩
def c40 : C := {((2,3),true),((3,3),true),((1,2),false)}
private theorem r40 : IsResolvent c39 c10 c40 := ⟨(3,2),by decide,by decide,by decide⟩
def c41 : C := {((2,2),true),((2,3),true),((3,2),true),((1,3),false)}
private theorem r41 : IsResolvent c38 c15 c41 := ⟨(3,3),by decide,by decide,by decide⟩
def c42 : C := {((2,2),true),((3,2),true),((1,3),false)}
private theorem r42 : IsResolvent c41 c14 c42 := ⟨(2,3),by decide,by decide,by decide⟩
def basis : List C := [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19]
def tape20 : List C := c20 :: basis
def tape21 : List C := c21 :: tape20
def tape22 : List C := c22 :: tape21
def tape23 : List C := c23 :: tape22
def tape24 : List C := c24 :: tape23
def tape25 : List C := c25 :: tape24
def tape26 : List C := c26 :: tape25
def tape27 : List C := c27 :: tape26
def tape28 : List C := c28 :: tape27
def tape29 : List C := c29 :: tape28
def tape30 : List C := c30 :: tape29
def tape31 : List C := c31 :: tape30
def tape32 : List C := c32 :: tape31
def tape33 : List C := c33 :: tape32
def tape34 : List C := c34 :: tape33
def tape35 : List C := c35 :: tape34
def tape36 : List C := c36 :: tape35
def tape37 : List C := c37 :: tape36
def tape38 : List C := c38 :: tape37
def tape39 : List C := c39 :: tape38
def tape40 : List C := c40 :: tape39
def tape41 : List C := c41 :: tape40
def tape42 : List C := c42 :: tape41
theorem joint : ∃ π : List C, Paid basis π ∧ c40 ∈ π ∧ c42 ∈ π ∧ π.length = basis.length + 23 := by
  have start : Paid basis basis := Paid.base
  have h20 : Paid basis tape20 := Paid.step start (by decide +kernel) (by decide +kernel) r20
  have h21 : Paid basis tape21 := Paid.step h20 (by decide +kernel) (by decide +kernel) r21
  have h22 : Paid basis tape22 := Paid.step h21 (by decide +kernel) (by decide +kernel) r22
  have h23 : Paid basis tape23 := Paid.step h22 (by decide +kernel) (by decide +kernel) r23
  have h24 : Paid basis tape24 := Paid.step h23 (by decide +kernel) (by decide +kernel) r24
  have h25 : Paid basis tape25 := Paid.step h24 (by decide +kernel) (by decide +kernel) r25
  have h26 : Paid basis tape26 := Paid.step h25 (by decide +kernel) (by decide +kernel) r26
  have h27 : Paid basis tape27 := Paid.step h26 (by decide +kernel) (by decide +kernel) r27
  have h28 : Paid basis tape28 := Paid.step h27 (by decide +kernel) (by decide +kernel) r28
  have h29 : Paid basis tape29 := Paid.step h28 (by decide +kernel) (by decide +kernel) r29
  have h30 : Paid basis tape30 := Paid.step h29 (by decide +kernel) (by decide +kernel) r30
  have h31 : Paid basis tape31 := Paid.step h30 (by decide +kernel) (by decide +kernel) r31
  have h32 : Paid basis tape32 := Paid.step h31 (by decide +kernel) (by decide +kernel) r32
  have h33 : Paid basis tape33 := Paid.step h32 (by decide +kernel) (by decide +kernel) r33
  have h34 : Paid basis tape34 := Paid.step h33 (by decide +kernel) (by decide +kernel) r34
  have h35 : Paid basis tape35 := Paid.step h34 (by decide +kernel) (by decide +kernel) r35
  have h36 : Paid basis tape36 := Paid.step h35 (by decide +kernel) (by decide +kernel) r36
  have h37 : Paid basis tape37 := Paid.step h36 (by decide +kernel) (by decide +kernel) r37
  have h38 : Paid basis tape38 := Paid.step h37 (by decide +kernel) (by decide +kernel) r38
  have h39 : Paid basis tape39 := Paid.step h38 (by decide +kernel) (by decide +kernel) r39
  have h40 : Paid basis tape40 := Paid.step h39 (by decide +kernel) (by decide +kernel) r40
  have h41 : Paid basis tape41 := Paid.step h40 (by decide +kernel) (by decide +kernel) r41
  have h42 : Paid basis tape42 := Paid.step h41 (by decide +kernel) (by decide +kernel) r42
  exact ⟨tape42,h42,by decide,by decide,by decide⟩
end PEqualNP.Outside.L_pcx_167.PairUpper
