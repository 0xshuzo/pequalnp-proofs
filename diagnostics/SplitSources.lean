import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_167_aux.SplitHole
open PEqualNP.ProofComplexity
abbrev V := Fin 5 × Fin 4
abbrev C := Clause V
def raw : Fin 39 → C := ![{((0,0),true),((0,1),true),((0,2),true),((0,3),true)},{((1,0),true),((1,1),true),((1,2),true),((1,3),true)},{((2,0),true),((2,1),true),((2,2),true),((2,3),true)},{((3,0),true),((3,1),true),((3,2),true),((3,3),true)},{((4,0),true),((4,1),true),((4,2),true),((4,3),true)},{((0,0),false),((1,0),false)},{((2,0),false),((3,0),false)},{((2,0),false),((4,0),false)},{((3,0),false),((4,0),false)},{((0,1),false),((1,1),false)},{((0,1),false),((2,1),false)},{((0,1),false),((3,1),false)},{((0,1),false),((4,1),false)},{((1,1),false),((2,1),false)},{((1,1),false),((3,1),false)},{((1,1),false),((4,1),false)},{((2,1),false),((3,1),false)},{((2,1),false),((4,1),false)},{((3,1),false),((4,1),false)},{((0,2),false),((1,2),false)},{((0,2),false),((2,2),false)},{((0,2),false),((3,2),false)},{((0,2),false),((4,2),false)},{((1,2),false),((2,2),false)},{((1,2),false),((3,2),false)},{((1,2),false),((4,2),false)},{((2,2),false),((3,2),false)},{((2,2),false),((4,2),false)},{((3,2),false),((4,2),false)},{((0,3),false),((1,3),false)},{((0,3),false),((2,3),false)},{((0,3),false),((3,3),false)},{((0,3),false),((4,3),false)},{((1,3),false),((2,3),false)},{((1,3),false),((3,3),false)},{((1,3),false),((4,3),false)},{((2,3),false),((3,3),false)},{((2,3),false),((4,3),false)},{((3,3),false),((4,3),false)}]
def bank : Set C := Set.range raw
def assignment (w : Nat) (v : V) := w.testBit (4*v.1.val+v.2.val)
def meets (w : Nat) (c : C) := c.any (fun l => assignment w l.1 == l.2)
theorem meets_iff (w : Nat) (c : C) : meets w c=true ↔ ClauseSat (assignment w) c := by
  simp [meets,ClauseSat]
theorem sound_res {c d r : C} (w : Nat) (h : IsResolvent c d r)
    (a : ClauseSat (assignment w) c) (b : ClauseSat (assignment w) d) : ClauseSat (assignment w) r := by
  obtain ⟨v,_,_,rfl⟩ := h
  cases e : assignment w v with
  | false =>
    obtain ⟨l,m,t⟩ := a
    have ne : l≠(v,true) := by rintro rfl;simp [e] at t
    exact ⟨l,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ne,m⟩),t⟩
  | true =>
    obtain ⟨l,m,t⟩ := b
    have ne : l≠(v,false) := by rintro rfl;simp [e] at t
    exact ⟨l,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne,m⟩),t⟩
theorem private_source {π : List C} (d : IsDerivation bank π) {i : Fin 39} {w : Nat}
    (models : ∀ j : Fin 39, j=i ∨ meets w (raw j)=true) :
    raw i∈π ∨ ∀a∈π, ClauseSat (assignment w) a := by
  induction d with
  | nil => simp
  | @ax t c _ inc ih =>
    rcases ih with yes|prior
    · exact Or.inl (List.mem_cons_of_mem _ yes)
    · obtain ⟨j,rfl⟩:=inc
      rcases models j with rfl|s
      · exact Or.inl List.mem_cons_self
      · right
        intro a m
        rcases List.mem_cons.mp m with rfl|old
        · exact (meets_iff _ _).mp s
        · exact prior a old
  | @res t c e r _ mc me rs ih =>
    rcases ih with yes|prior
    · exact Or.inl (List.mem_cons_of_mem _ yes)
    · right
      intro a m
      rcases List.mem_cons.mp m with rfl|old
      · exact sound_res w rs (prior c mc) (prior e me)
      · exact prior a old

def goalTwo : C := {((0,0),true),((1,0),true)}
def idxTwo : Fin 38 → Fin 39 := ![0,1,2,3,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38]
def wordTwo : Fin 38 → Nat := ![74880,74760,73800,66120,4680,135496,74056,70216,84002,82562,74882,136322,82472,74792,136232,74312,135752,139592,75844,74884,82564,266884,74824,82504,266824,82984,267304,278824,74888,75848,98888,528968,75908,98948,529028,100388,530468,557348]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem certTwo : ∀ k : Fin 38, meets (wordTwo k) goalTwo=false ∧
    ∀ j : Fin 39, j=idxTwo k ∨ meets (wordTwo k) (raw j)=true := by decide +kernel
theorem needTwo {π : List C} (d : IsDerivation bank π) (h : goalTwo∈π) :
    ∀ k : Fin 38,raw (idxTwo k)∈π := by
  intro k
  obtain ⟨no,cert⟩ := certTwo k
  rcases private_source d cert with yes|ok
  · exact yes
  · have t := (meets_iff _ _).mpr (ok _ h)
    simp [no] at t
def goalThree : C := {((2,0),true),((3,0),true),((4,0),true)}
def idxThree : Fin 33 → Fin 39 := ![0,1,2,3,4,5,10,11,12,13,14,15,16,17,18,20,21,22,23,24,25,26,27,28,30,31,32,33,34,35,36,37,38]
def wordThree : Fin 33 → Nat := ![149520,149505,147480,132120,9240,149521,295442,272402,149522,295457,272417,149537,270872,147992,140312,164884,149524,272404,164929,149569,272449,148504,271384,279064,149528,164888,533528,149633,164993,533633,165908,534548,557588]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem certThree : ∀ k : Fin 33, meets (wordThree k) goalThree=false ∧
    ∀ j : Fin 39, j=idxThree k ∨ meets (wordThree k) (raw j)=true := by decide +kernel
theorem needThree {π : List C} (d : IsDerivation bank π) (h : goalThree∈π) :
    ∀ k : Fin 33,raw (idxThree k)∈π := by
  intro k
  obtain ⟨no,cert⟩ := certThree k
  rcases private_source d cert with yes|ok
  · exact yes
  · have t := (meets_iff _ _).mpr (ok _ h)
    simp [no] at t
theorem joint_coverage : (Finset.univ.image (fun k => raw (idxTwo k))).card=38 ∧
    (Finset.univ.image (fun k => raw (idxThree k))).card=33 ∧
    ((Finset.univ.image (fun k => raw (idxTwo k))) ∩ (Finset.univ.image (fun k => raw (idxThree k)))).card=32 := by decide +kernel
def c02 : C := {((0,0),false),((2,0),false)}
def c03 : C := {((0,0),false),((3,0),false)}
def c04 : C := {((0,0),false),((4,0),false)}
def c12 : C := {((1,0),false),((2,0),false)}
def c13 : C := {((1,0),false),((3,0),false)}
def c14 : C := {((1,0),false),((4,0),false)}
def d02 : C := {((3,0),true),((4,0),true),((0,0),false)}
theorem rd02 : IsResolvent goalThree c02 d02 := ⟨(2,0),by decide,by decide,by decide⟩
def d03 : C := {((4,0),true),((0,0),false)}
theorem rd03 : IsResolvent d02 c03 d03 := ⟨(3,0),by decide,by decide,by decide⟩
def d04 : C := {((0,0),false)}
theorem rd04 : IsResolvent d03 c04 d04 := ⟨(4,0),by decide,by decide,by decide⟩
def f0 : C := {((1,0),true)}
theorem rf0 : IsResolvent goalTwo d04 f0 := ⟨(0,0),by decide,by decide,by decide⟩
def d12 : C := {((3,0),true),((4,0),true),((1,0),false)}
theorem rd12 : IsResolvent goalThree c12 d12 := ⟨(2,0),by decide,by decide,by decide⟩
def d13 : C := {((4,0),true),((1,0),false)}
theorem rd13 : IsResolvent d12 c13 d13 := ⟨(3,0),by decide,by decide,by decide⟩
def d14 : C := {((1,0),false)}
theorem rd14 : IsResolvent d13 c14 d14 := ⟨(4,0),by decide,by decide,by decide⟩
def f1 : C := ∅
theorem rf1 : IsResolvent f0 d14 f1 := ⟨(1,0),by decide,by decide,by decide⟩
theorem finish {π : List C} (d : IsDerivation (PHP 5 4) π)
    (mTwo : goalTwo∈π) (mThree : goalThree∈π) :
    ∃ t : List C, t.length=14 ∧ IsRefutation (PHP 5 4) (t++π) := by
  have hc02 : IsDerivation (PHP 5 4) (c02::π) := .ax d (Or.inr ⟨0,2,0,by decide,by decide⟩)
  have hc03 : IsDerivation (PHP 5 4) (c03::c02::π) := .ax hc02 (Or.inr ⟨0,3,0,by decide,by decide⟩)
  have hc04 : IsDerivation (PHP 5 4) (c04::c03::c02::π) := .ax hc03 (Or.inr ⟨0,4,0,by decide,by decide⟩)
  have hc12 : IsDerivation (PHP 5 4) (c12::c04::c03::c02::π) := .ax hc04 (Or.inr ⟨1,2,0,by decide,by decide⟩)
  have hc13 : IsDerivation (PHP 5 4) (c13::c12::c04::c03::c02::π) := .ax hc12 (Or.inr ⟨1,3,0,by decide,by decide⟩)
  have hc14 : IsDerivation (PHP 5 4) (c14::c13::c12::c04::c03::c02::π) := .ax hc13 (Or.inr ⟨1,4,0,by decide,by decide⟩)
  have hd02 : IsDerivation (PHP 5 4) (d02::c14::c13::c12::c04::c03::c02::π) := .res hc14 (by simp [mTwo,mThree]) (by simp [mTwo,mThree]) rd02
  have hd03 : IsDerivation (PHP 5 4) (d03::d02::c14::c13::c12::c04::c03::c02::π) := .res hd02 (by simp [mTwo,mThree]) (by simp [mTwo,mThree]) rd03
  have hd04 : IsDerivation (PHP 5 4) (d04::d03::d02::c14::c13::c12::c04::c03::c02::π) := .res hd03 (by simp [mTwo,mThree]) (by simp [mTwo,mThree]) rd04
  have hf0 : IsDerivation (PHP 5 4) (f0::d04::d03::d02::c14::c13::c12::c04::c03::c02::π) := .res hd04 (by simp [mTwo,mThree]) (by simp [mTwo,mThree]) rf0
  have hd12 : IsDerivation (PHP 5 4) (d12::f0::d04::d03::d02::c14::c13::c12::c04::c03::c02::π) := .res hf0 (by simp [mTwo,mThree]) (by simp [mTwo,mThree]) rd12
  have hd13 : IsDerivation (PHP 5 4) (d13::d12::f0::d04::d03::d02::c14::c13::c12::c04::c03::c02::π) := .res hd12 (by simp [mTwo,mThree]) (by simp [mTwo,mThree]) rd13
  have hd14 : IsDerivation (PHP 5 4) (d14::d13::d12::f0::d04::d03::d02::c14::c13::c12::c04::c03::c02::π) := .res hd13 (by simp [mTwo,mThree]) (by simp [mTwo,mThree]) rd14
  have hf1 : IsDerivation (PHP 5 4) (f1::d14::d13::d12::f0::d04::d03::d02::c14::c13::c12::c04::c03::c02::π) := .res hd14 (by simp [mTwo,mThree]) (by simp [mTwo,mThree]) rf1
  exact ⟨[f1,d14,d13,d12,f0,d04,d03,d02,c14,c13,c12,c04,c03,c02],rfl,hf1,List.mem_cons_self⟩
end PEqualNP.Outside.L_pcx_167_aux.SplitHole
