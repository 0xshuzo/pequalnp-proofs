import Mathlib
import Std.Tactic.BVDecide
namespace CubeTest
def g0 : Fin 5 → Fin 27 := ![0, 1, 2, 3, 4]
def g1 : Fin 4 → Fin 27 := ![5, 6, 7, 8]
def g2 : Fin 5 → Fin 27 := ![9, 10, 11, 12, 13]
def g3 : Fin 4 → Fin 27 := ![14, 15, 16, 17]
def g4 : Fin 4 → Fin 27 := ![18, 19, 20, 21]
def g5 : Fin 5 → Fin 27 := ![22, 23, 24, 25, 26]
def ChoiceRows (v0 : Fin 5) (v1 : Fin 4) (v2 : Fin 5) (v3 : Fin 4) (v4 : Fin 4) (v5 : Fin 5) : List (Fin 27) := [g0 v0, g1 v1, g2 v2, g3 v3, g4 v4, g5 v5]
private structure Rule where
  j : Fin 37
  a : Fin 75
  s : Fin 27
  t : Fin 27
  v : Fin 27
private def rules : Fin 175 → Rule := ![
⟨0,27,8,9,14⟩,
⟨0,29,8,18,22⟩,
⟨0,31,2,14,21⟩,
⟨0,33,3,15,18⟩,
⟨0,35,5,21,23⟩,
⟨0,37,5,12,15⟩,
⟨1,27,0,17,19⟩,
⟨1,29,0,16,20⟩,
⟨1,31,6,10,17⟩,
⟨1,33,6,20,25⟩,
⟨1,35,7,10,16⟩,
⟨1,37,7,19,25⟩,
⟨2,27,4,14,21⟩,
⟨2,29,4,15,18⟩,
⟨2,31,8,13,14⟩,
⟨2,33,8,18,24⟩,
⟨2,35,5,13,15⟩,
⟨2,37,5,21,24⟩,
⟨3,27,1,17,19⟩,
⟨3,29,1,16,20⟩,
⟨3,31,6,11,17⟩,
⟨3,33,6,20,26⟩,
⟨3,35,7,11,16⟩,
⟨3,37,7,19,26⟩,
⟨4,27,5,9,14⟩,
⟨4,29,5,18,22⟩,
⟨4,31,2,14,18⟩,
⟨4,33,3,14,18⟩,
⟨4,35,5,18,23⟩,
⟨4,37,5,12,14⟩,
⟨5,27,6,9,16⟩,
⟨5,29,6,19,22⟩,
⟨5,31,2,16,19⟩,
⟨5,33,3,16,19⟩,
⟨5,35,6,19,23⟩,
⟨5,37,6,12,16⟩,
⟨6,27,7,9,17⟩,
⟨6,29,7,20,22⟩,
⟨6,31,2,17,20⟩,
⟨6,33,3,17,20⟩,
⟨6,35,7,20,23⟩,
⟨6,37,7,12,17⟩,
⟨7,27,8,9,17⟩,
⟨7,29,8,20,22⟩,
⟨7,31,2,17,21⟩,
⟨7,33,3,15,20⟩,
⟨7,35,7,21,23⟩,
⟨7,37,7,12,15⟩,
⟨8,27,6,9,17⟩,
⟨8,29,6,20,22⟩,
⟨8,31,2,17,19⟩,
⟨8,33,3,16,20⟩,
⟨8,35,7,19,23⟩,
⟨8,37,7,12,16⟩,
⟨9,27,7,13,15⟩,
⟨9,29,7,21,24⟩,
⟨9,31,4,15,20⟩,
⟨9,33,4,17,21⟩,
⟨9,35,8,20,24⟩,
⟨9,37,8,13,17⟩,
⟨10,27,0,14,19⟩,
⟨10,29,0,16,18⟩,
⟨10,31,6,10,14⟩,
⟨10,33,6,18,25⟩,
⟨10,35,5,10,16⟩,
⟨10,37,5,19,25⟩,
⟨11,27,7,9,14⟩,
⟨11,29,7,18,22⟩,
⟨11,31,2,14,20⟩,
⟨11,33,3,17,18⟩,
⟨11,35,5,20,23⟩,
⟨11,37,5,12,17⟩,
⟨12,27,1,14,19⟩,
⟨12,29,1,16,18⟩,
⟨12,31,6,11,14⟩,
⟨12,33,6,18,26⟩,
⟨12,35,5,11,16⟩,
⟨12,37,5,19,26⟩,
⟨13,27,7,12,14⟩,
⟨13,29,7,18,23⟩,
⟨13,31,3,14,20⟩,
⟨13,33,2,17,18⟩,
⟨13,35,5,20,22⟩,
⟨13,37,5,9,17⟩,
⟨14,27,6,9,14⟩,
⟨14,29,6,18,22⟩,
⟨14,31,2,14,19⟩,
⟨14,33,3,16,18⟩,
⟨14,35,5,19,23⟩,
⟨14,37,5,12,16⟩,
⟨15,27,6,15,21⟩,
⟨15,31,8,15,19⟩,
⟨15,33,8,16,21⟩,
⟨16,27,7,13,14⟩,
⟨16,29,7,18,24⟩,
⟨16,31,4,14,20⟩,
⟨16,33,4,17,18⟩,
⟨16,35,5,20,24⟩,
⟨16,37,5,13,17⟩,
⟨17,27,6,12,14⟩,
⟨17,29,6,18,23⟩,
⟨17,31,3,14,19⟩,
⟨17,33,2,16,18⟩,
⟨17,35,5,19,22⟩,
⟨17,37,5,9,16⟩,
⟨18,27,7,9,16⟩,
⟨18,29,7,19,22⟩,
⟨18,31,2,16,20⟩,
⟨18,33,3,17,19⟩,
⟨18,35,6,20,23⟩,
⟨18,37,6,12,17⟩,
⟨19,27,0,11,14⟩,
⟨19,29,0,18,26⟩,
⟨19,31,1,10,14⟩,
⟨19,33,1,18,25⟩,
⟨19,35,5,10,26⟩,
⟨19,37,5,11,25⟩,
⟨20,27,8,15,21⟩,
⟨21,27,7,15,21⟩,
⟨21,31,8,15,20⟩,
⟨21,33,8,17,21⟩,
⟨22,27,6,13,14⟩,
⟨22,29,6,18,24⟩,
⟨22,31,4,14,19⟩,
⟨22,33,4,16,18⟩,
⟨22,35,5,19,24⟩,
⟨22,37,5,13,16⟩,
⟨23,27,8,14,21⟩,
⟨23,29,8,15,18⟩,
⟨23,35,5,15,21⟩,
⟨24,27,6,20,24⟩,
⟨24,29,6,13,17⟩,
⟨24,31,7,19,24⟩,
⟨24,33,7,13,16⟩,
⟨24,35,4,17,19⟩,
⟨24,37,4,16,20⟩,
⟨25,27,0,16,19⟩,
⟨25,31,6,10,16⟩,
⟨25,33,6,19,25⟩,
⟨26,27,1,16,19⟩,
⟨26,31,6,11,16⟩,
⟨26,33,6,19,26⟩,
⟨27,27,0,11,17⟩,
⟨27,29,0,20,26⟩,
⟨27,31,1,10,17⟩,
⟨27,33,1,20,25⟩,
⟨27,35,7,10,26⟩,
⟨27,37,7,11,25⟩,
⟨28,27,6,19,24⟩,
⟨28,29,6,13,16⟩,
⟨28,35,4,16,19⟩,
⟨29,27,0,10,14⟩,
⟨29,29,0,18,25⟩,
⟨29,35,5,10,25⟩,
⟨30,27,4,14,18⟩,
⟨30,31,5,13,14⟩,
⟨30,33,5,18,24⟩,
⟨31,27,7,20,24⟩,
⟨31,29,7,13,17⟩,
⟨31,35,4,17,20⟩,
⟨32,27,1,11,14⟩,
⟨32,29,1,18,26⟩,
⟨32,35,5,11,26⟩,
⟨33,27,0,10,17⟩,
⟨33,29,0,20,25⟩,
⟨33,35,7,10,25⟩,
⟨34,27,0,12,23⟩,
⟨34,31,3,10,22⟩,
⟨34,33,2,9,25⟩,
⟨35,27,1,12,23⟩,
⟨35,31,3,11,22⟩,
⟨35,33,2,9,26⟩,
⟨36,27,1,11,17⟩,
⟨36,29,1,20,26⟩,
⟨36,35,7,11,26⟩]
private def enc {n : Nat} (i : Fin n) : BitVec 3 := BitVec.ofNat 3 i.val
private theorem encBound4 : ∀ i : Fin 4, enc i < 4 := by decide +kernel
private theorem encInj4 : ∀ i j : Fin 4, enc i=enc j → i=j := by decide +kernel
private theorem encBound5 : ∀ i : Fin 5, enc i < 5 := by decide +kernel
private theorem encInj5 : ∀ i j : Fin 5, enc i=enc j → i=j := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem cubeExcl (v0 v1 v2 v3 v4 v5 : BitVec 3)
  (bound0 : v0<5) (bound1 : v1<4) (bound2 : v2<5) (bound3 : v3<4) (bound4 : v4<4) (bound5 : v5<5)
  (q0 : ¬(v1=3 ∧ v2=0 ∧ v3=0))
  (q1 : ¬(v1=3 ∧ v4=0 ∧ v5=0))
  (q2 : ¬(v0=2 ∧ v3=0 ∧ v4=3))
  (q3 : ¬(v0=3 ∧ v3=1 ∧ v4=0))
  (q4 : ¬(v1=0 ∧ v4=3 ∧ v5=1))
  (q5 : ¬(v1=0 ∧ v2=3 ∧ v3=1))
  (q6 : ¬(v0=0 ∧ v3=3 ∧ v4=1))
  (q7 : ¬(v0=0 ∧ v3=2 ∧ v4=2))
  (q8 : ¬(v1=1 ∧ v2=1 ∧ v3=3))
  (q9 : ¬(v1=1 ∧ v4=2 ∧ v5=3))
  (q10 : ¬(v1=2 ∧ v2=1 ∧ v3=2))
  (q11 : ¬(v1=2 ∧ v4=1 ∧ v5=3))
  (q12 : ¬(v0=4 ∧ v3=0 ∧ v4=3))
  (q13 : ¬(v0=4 ∧ v3=1 ∧ v4=0))
  (q14 : ¬(v1=3 ∧ v2=4 ∧ v3=0))
  (q15 : ¬(v1=3 ∧ v4=0 ∧ v5=2))
  (q16 : ¬(v1=0 ∧ v2=4 ∧ v3=1))
  (q17 : ¬(v1=0 ∧ v4=3 ∧ v5=2))
  (q18 : ¬(v0=1 ∧ v3=3 ∧ v4=1))
  (q19 : ¬(v0=1 ∧ v3=2 ∧ v4=2))
  (q20 : ¬(v1=1 ∧ v2=2 ∧ v3=3))
  (q21 : ¬(v1=1 ∧ v4=2 ∧ v5=4))
  (q22 : ¬(v1=2 ∧ v2=2 ∧ v3=2))
  (q23 : ¬(v1=2 ∧ v4=1 ∧ v5=4))
  (q24 : ¬(v1=0 ∧ v2=0 ∧ v3=0))
  (q25 : ¬(v1=0 ∧ v4=0 ∧ v5=0))
  (q26 : ¬(v0=2 ∧ v3=0 ∧ v4=0))
  (q27 : ¬(v0=3 ∧ v3=0 ∧ v4=0))
  (q28 : ¬(v1=0 ∧ v4=0 ∧ v5=1))
  (q29 : ¬(v1=0 ∧ v2=3 ∧ v3=0))
  (q30 : ¬(v1=1 ∧ v2=0 ∧ v3=2))
  (q31 : ¬(v1=1 ∧ v4=1 ∧ v5=0))
  (q32 : ¬(v0=2 ∧ v3=2 ∧ v4=1))
  (q33 : ¬(v0=3 ∧ v3=2 ∧ v4=1))
  (q34 : ¬(v1=1 ∧ v4=1 ∧ v5=1))
  (q35 : ¬(v1=1 ∧ v2=3 ∧ v3=2))
  (q36 : ¬(v1=2 ∧ v2=0 ∧ v3=3))
  (q37 : ¬(v1=2 ∧ v4=2 ∧ v5=0))
  (q38 : ¬(v0=2 ∧ v3=3 ∧ v4=2))
  (q39 : ¬(v0=3 ∧ v3=3 ∧ v4=2))
  (q40 : ¬(v1=2 ∧ v4=2 ∧ v5=1))
  (q41 : ¬(v1=2 ∧ v2=3 ∧ v3=3))
  (q42 : ¬(v1=3 ∧ v2=0 ∧ v3=3))
  (q43 : ¬(v1=3 ∧ v4=2 ∧ v5=0))
  (q44 : ¬(v0=2 ∧ v3=3 ∧ v4=3))
  (q45 : ¬(v0=3 ∧ v3=1 ∧ v4=2))
  (q46 : ¬(v1=2 ∧ v4=3 ∧ v5=1))
  (q47 : ¬(v1=2 ∧ v2=3 ∧ v3=1))
  (q48 : ¬(v1=1 ∧ v2=0 ∧ v3=3))
  (q49 : ¬(v1=1 ∧ v4=2 ∧ v5=0))
  (q50 : ¬(v0=2 ∧ v3=3 ∧ v4=1))
  (q51 : ¬(v0=3 ∧ v3=2 ∧ v4=2))
  (q52 : ¬(v1=2 ∧ v4=1 ∧ v5=1))
  (q53 : ¬(v1=2 ∧ v2=3 ∧ v3=2))
  (q54 : ¬(v1=2 ∧ v2=4 ∧ v3=1))
  (q55 : ¬(v1=2 ∧ v4=3 ∧ v5=2))
  (q56 : ¬(v0=4 ∧ v3=1 ∧ v4=2))
  (q57 : ¬(v0=4 ∧ v3=3 ∧ v4=3))
  (q58 : ¬(v1=3 ∧ v4=2 ∧ v5=2))
  (q59 : ¬(v1=3 ∧ v2=4 ∧ v3=3))
  (q60 : ¬(v0=0 ∧ v3=0 ∧ v4=1))
  (q61 : ¬(v0=0 ∧ v3=2 ∧ v4=0))
  (q62 : ¬(v1=1 ∧ v2=1 ∧ v3=0))
  (q63 : ¬(v1=1 ∧ v4=0 ∧ v5=3))
  (q64 : ¬(v1=0 ∧ v2=1 ∧ v3=2))
  (q65 : ¬(v1=0 ∧ v4=1 ∧ v5=3))
  (q66 : ¬(v1=2 ∧ v2=0 ∧ v3=0))
  (q67 : ¬(v1=2 ∧ v4=0 ∧ v5=0))
  (q68 : ¬(v0=2 ∧ v3=0 ∧ v4=2))
  (q69 : ¬(v0=3 ∧ v3=3 ∧ v4=0))
  (q70 : ¬(v1=0 ∧ v4=2 ∧ v5=1))
  (q71 : ¬(v1=0 ∧ v2=3 ∧ v3=3))
  (q72 : ¬(v0=1 ∧ v3=0 ∧ v4=1))
  (q73 : ¬(v0=1 ∧ v3=2 ∧ v4=0))
  (q74 : ¬(v1=1 ∧ v2=2 ∧ v3=0))
  (q75 : ¬(v1=1 ∧ v4=0 ∧ v5=4))
  (q76 : ¬(v1=0 ∧ v2=2 ∧ v3=2))
  (q77 : ¬(v1=0 ∧ v4=1 ∧ v5=4))
  (q78 : ¬(v1=2 ∧ v2=3 ∧ v3=0))
  (q79 : ¬(v1=2 ∧ v4=0 ∧ v5=1))
  (q80 : ¬(v0=3 ∧ v3=0 ∧ v4=2))
  (q81 : ¬(v0=2 ∧ v3=3 ∧ v4=0))
  (q82 : ¬(v1=0 ∧ v4=2 ∧ v5=0))
  (q83 : ¬(v1=0 ∧ v2=0 ∧ v3=3))
  (q84 : ¬(v1=1 ∧ v2=0 ∧ v3=0))
  (q85 : ¬(v1=1 ∧ v4=0 ∧ v5=0))
  (q86 : ¬(v0=2 ∧ v3=0 ∧ v4=1))
  (q87 : ¬(v0=3 ∧ v3=2 ∧ v4=0))
  (q88 : ¬(v1=0 ∧ v4=1 ∧ v5=1))
  (q89 : ¬(v1=0 ∧ v2=3 ∧ v3=2))
  (q90 : ¬(v1=1 ∧ v3=1 ∧ v4=3))
  (q91 : ¬(v1=3 ∧ v3=1 ∧ v4=1))
  (q92 : ¬(v1=3 ∧ v3=2 ∧ v4=3))
  (q93 : ¬(v1=2 ∧ v2=4 ∧ v3=0))
  (q94 : ¬(v1=2 ∧ v4=0 ∧ v5=2))
  (q95 : ¬(v0=4 ∧ v3=0 ∧ v4=2))
  (q96 : ¬(v0=4 ∧ v3=3 ∧ v4=0))
  (q97 : ¬(v1=0 ∧ v4=2 ∧ v5=2))
  (q98 : ¬(v1=0 ∧ v2=4 ∧ v3=3))
  (q99 : ¬(v1=1 ∧ v2=3 ∧ v3=0))
  (q100 : ¬(v1=1 ∧ v4=0 ∧ v5=1))
  (q101 : ¬(v0=3 ∧ v3=0 ∧ v4=1))
  (q102 : ¬(v0=2 ∧ v3=2 ∧ v4=0))
  (q103 : ¬(v1=0 ∧ v4=1 ∧ v5=0))
  (q104 : ¬(v1=0 ∧ v2=0 ∧ v3=2))
  (q105 : ¬(v1=2 ∧ v2=0 ∧ v3=2))
  (q106 : ¬(v1=2 ∧ v4=1 ∧ v5=0))
  (q107 : ¬(v0=2 ∧ v3=2 ∧ v4=2))
  (q108 : ¬(v0=3 ∧ v3=3 ∧ v4=1))
  (q109 : ¬(v1=1 ∧ v4=2 ∧ v5=1))
  (q110 : ¬(v1=1 ∧ v2=3 ∧ v3=3))
  (q111 : ¬(v0=0 ∧ v2=2 ∧ v3=0))
  (q112 : ¬(v0=0 ∧ v4=0 ∧ v5=4))
  (q113 : ¬(v0=1 ∧ v2=1 ∧ v3=0))
  (q114 : ¬(v0=1 ∧ v4=0 ∧ v5=3))
  (q115 : ¬(v1=0 ∧ v2=1 ∧ v5=4))
  (q116 : ¬(v1=0 ∧ v2=2 ∧ v5=3))
  (q117 : ¬(v1=3 ∧ v3=1 ∧ v4=3))
  (q118 : ¬(v1=2 ∧ v3=1 ∧ v4=3))
  (q119 : ¬(v1=3 ∧ v3=1 ∧ v4=2))
  (q120 : ¬(v1=3 ∧ v3=3 ∧ v4=3))
  (q121 : ¬(v1=1 ∧ v2=4 ∧ v3=0))
  (q122 : ¬(v1=1 ∧ v4=0 ∧ v5=2))
  (q123 : ¬(v0=4 ∧ v3=0 ∧ v4=1))
  (q124 : ¬(v0=4 ∧ v3=2 ∧ v4=0))
  (q125 : ¬(v1=0 ∧ v4=1 ∧ v5=2))
  (q126 : ¬(v1=0 ∧ v2=4 ∧ v3=2))
  (q127 : ¬(v1=3 ∧ v3=0 ∧ v4=3))
  (q128 : ¬(v1=3 ∧ v3=1 ∧ v4=0))
  (q129 : ¬(v1=0 ∧ v3=1 ∧ v4=3))
  (q130 : ¬(v1=1 ∧ v4=2 ∧ v5=2))
  (q131 : ¬(v1=1 ∧ v2=4 ∧ v3=3))
  (q132 : ¬(v1=2 ∧ v4=1 ∧ v5=2))
  (q133 : ¬(v1=2 ∧ v2=4 ∧ v3=2))
  (q134 : ¬(v0=4 ∧ v3=3 ∧ v4=1))
  (q135 : ¬(v0=4 ∧ v3=2 ∧ v4=2))
  (q136 : ¬(v0=0 ∧ v3=2 ∧ v4=1))
  (q137 : ¬(v1=1 ∧ v2=1 ∧ v3=2))
  (q138 : ¬(v1=1 ∧ v4=1 ∧ v5=3))
  (q139 : ¬(v0=1 ∧ v3=2 ∧ v4=1))
  (q140 : ¬(v1=1 ∧ v2=2 ∧ v3=2))
  (q141 : ¬(v1=1 ∧ v4=1 ∧ v5=4))
  (q142 : ¬(v0=0 ∧ v2=2 ∧ v3=3))
  (q143 : ¬(v0=0 ∧ v4=2 ∧ v5=4))
  (q144 : ¬(v0=1 ∧ v2=1 ∧ v3=3))
  (q145 : ¬(v0=1 ∧ v4=2 ∧ v5=3))
  (q146 : ¬(v1=2 ∧ v2=1 ∧ v5=4))
  (q147 : ¬(v1=2 ∧ v2=2 ∧ v5=3))
  (q148 : ¬(v1=1 ∧ v4=1 ∧ v5=2))
  (q149 : ¬(v1=1 ∧ v2=4 ∧ v3=2))
  (q150 : ¬(v0=4 ∧ v3=2 ∧ v4=1))
  (q151 : ¬(v0=0 ∧ v2=1 ∧ v3=0))
  (q152 : ¬(v0=0 ∧ v4=0 ∧ v5=3))
  (q153 : ¬(v1=0 ∧ v2=1 ∧ v5=3))
  (q154 : ¬(v0=4 ∧ v3=0 ∧ v4=0))
  (q155 : ¬(v1=0 ∧ v2=4 ∧ v3=0))
  (q156 : ¬(v1=0 ∧ v4=0 ∧ v5=2))
  (q157 : ¬(v1=2 ∧ v4=2 ∧ v5=2))
  (q158 : ¬(v1=2 ∧ v2=4 ∧ v3=3))
  (q159 : ¬(v0=4 ∧ v3=3 ∧ v4=2))
  (q160 : ¬(v0=1 ∧ v2=2 ∧ v3=0))
  (q161 : ¬(v0=1 ∧ v4=0 ∧ v5=4))
  (q162 : ¬(v1=0 ∧ v2=2 ∧ v5=4))
  (q163 : ¬(v0=0 ∧ v2=1 ∧ v3=3))
  (q164 : ¬(v0=0 ∧ v4=2 ∧ v5=3))
  (q165 : ¬(v1=2 ∧ v2=1 ∧ v5=3))
  (q166 : ¬(v0=0 ∧ v2=3 ∧ v5=1))
  (q167 : ¬(v0=3 ∧ v2=1 ∧ v5=0))
  (q168 : ¬(v0=2 ∧ v2=0 ∧ v5=3))
  (q169 : ¬(v0=1 ∧ v2=3 ∧ v5=1))
  (q170 : ¬(v0=3 ∧ v2=2 ∧ v5=0))
  (q171 : ¬(v0=2 ∧ v2=0 ∧ v5=4))
  (q172 : ¬(v0=1 ∧ v2=2 ∧ v3=3))
  (q173 : ¬(v0=1 ∧ v4=2 ∧ v5=4))
  (q174 : ¬(v1=2 ∧ v2=2 ∧ v5=4))
  : False := by bv_decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem allChoices (v0 : Fin 5) (v1 : Fin 4) (v2 : Fin 5) (v3 : Fin 4) (v4 : Fin 4) (v5 : Fin 5) : ∃ k : Fin 175,
  let r := rules k; let v := ChoiceRows v0 v1 v2 v3 v4 v5; r.s∈v ∧ r.t∈v ∧ r.v∈v := by
  classical
  by_contra no
  have h0 (a : Fin 5) (eqn : enc v0=enc a) : g0 a∈ChoiceRows v0 v1 v2 v3 v4 v5 := by
    rw [←encInj5 _ _ eqn]
    simp [ChoiceRows]
  have h1 (a : Fin 4) (eqn : enc v1=enc a) : g1 a∈ChoiceRows v0 v1 v2 v3 v4 v5 := by
    rw [←encInj4 _ _ eqn]
    simp [ChoiceRows]
  have h2 (a : Fin 5) (eqn : enc v2=enc a) : g2 a∈ChoiceRows v0 v1 v2 v3 v4 v5 := by
    rw [←encInj5 _ _ eqn]
    simp [ChoiceRows]
  have h3 (a : Fin 4) (eqn : enc v3=enc a) : g3 a∈ChoiceRows v0 v1 v2 v3 v4 v5 := by
    rw [←encInj4 _ _ eqn]
    simp [ChoiceRows]
  have h4 (a : Fin 4) (eqn : enc v4=enc a) : g4 a∈ChoiceRows v0 v1 v2 v3 v4 v5 := by
    rw [←encInj4 _ _ eqn]
    simp [ChoiceRows]
  have h5 (a : Fin 5) (eqn : enc v5=enc a) : g5 a∈ChoiceRows v0 v1 v2 v3 v4 v5 := by
    rw [←encInj5 _ _ eqn]
    simp [ChoiceRows]
  apply cubeExcl (enc v0) (enc v1) (enc v2) (enc v3) (enc v4) (enc v5) (encBound5 v0) (encBound4 v1) (encBound5 v2) (encBound4 v3) (encBound4 v4) (encBound5 v5)
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨0,h1 3 e0,h2 0 e1,h3 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨1,h1 3 e0,h4 0 e1,h5 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨2,h0 2 e0,h3 0 e1,h4 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨3,h0 3 e0,h3 1 e1,h4 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨4,h1 0 e0,h4 3 e1,h5 1 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨5,h1 0 e0,h2 3 e1,h3 1 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨6,h0 0 e0,h3 3 e1,h4 1 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨7,h0 0 e0,h3 2 e1,h4 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨8,h1 1 e0,h2 1 e1,h3 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨9,h1 1 e0,h4 2 e1,h5 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨10,h1 2 e0,h2 1 e1,h3 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨11,h1 2 e0,h4 1 e1,h5 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨12,h0 4 e0,h3 0 e1,h4 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨13,h0 4 e0,h3 1 e1,h4 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨14,h1 3 e0,h2 4 e1,h3 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨15,h1 3 e0,h4 0 e1,h5 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨16,h1 0 e0,h2 4 e1,h3 1 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨17,h1 0 e0,h4 3 e1,h5 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨18,h0 1 e0,h3 3 e1,h4 1 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨19,h0 1 e0,h3 2 e1,h4 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨20,h1 1 e0,h2 2 e1,h3 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨21,h1 1 e0,h4 2 e1,h5 4 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨22,h1 2 e0,h2 2 e1,h3 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨23,h1 2 e0,h4 1 e1,h5 4 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨24,h1 0 e0,h2 0 e1,h3 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨25,h1 0 e0,h4 0 e1,h5 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨26,h0 2 e0,h3 0 e1,h4 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨27,h0 3 e0,h3 0 e1,h4 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨28,h1 0 e0,h4 0 e1,h5 1 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨29,h1 0 e0,h2 3 e1,h3 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨30,h1 1 e0,h2 0 e1,h3 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨31,h1 1 e0,h4 1 e1,h5 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨32,h0 2 e0,h3 2 e1,h4 1 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨33,h0 3 e0,h3 2 e1,h4 1 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨34,h1 1 e0,h4 1 e1,h5 1 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨35,h1 1 e0,h2 3 e1,h3 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨36,h1 2 e0,h2 0 e1,h3 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨37,h1 2 e0,h4 2 e1,h5 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨38,h0 2 e0,h3 3 e1,h4 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨39,h0 3 e0,h3 3 e1,h4 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨40,h1 2 e0,h4 2 e1,h5 1 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨41,h1 2 e0,h2 3 e1,h3 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨42,h1 3 e0,h2 0 e1,h3 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨43,h1 3 e0,h4 2 e1,h5 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨44,h0 2 e0,h3 3 e1,h4 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨45,h0 3 e0,h3 1 e1,h4 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨46,h1 2 e0,h4 3 e1,h5 1 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨47,h1 2 e0,h2 3 e1,h3 1 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨48,h1 1 e0,h2 0 e1,h3 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨49,h1 1 e0,h4 2 e1,h5 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨50,h0 2 e0,h3 3 e1,h4 1 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨51,h0 3 e0,h3 2 e1,h4 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨52,h1 2 e0,h4 1 e1,h5 1 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨53,h1 2 e0,h2 3 e1,h3 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨54,h1 2 e0,h2 4 e1,h3 1 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨55,h1 2 e0,h4 3 e1,h5 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨56,h0 4 e0,h3 1 e1,h4 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨57,h0 4 e0,h3 3 e1,h4 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨58,h1 3 e0,h4 2 e1,h5 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨59,h1 3 e0,h2 4 e1,h3 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨60,h0 0 e0,h3 0 e1,h4 1 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨61,h0 0 e0,h3 2 e1,h4 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨62,h1 1 e0,h2 1 e1,h3 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨63,h1 1 e0,h4 0 e1,h5 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨64,h1 0 e0,h2 1 e1,h3 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨65,h1 0 e0,h4 1 e1,h5 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨66,h1 2 e0,h2 0 e1,h3 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨67,h1 2 e0,h4 0 e1,h5 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨68,h0 2 e0,h3 0 e1,h4 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨69,h0 3 e0,h3 3 e1,h4 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨70,h1 0 e0,h4 2 e1,h5 1 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨71,h1 0 e0,h2 3 e1,h3 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨72,h0 1 e0,h3 0 e1,h4 1 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨73,h0 1 e0,h3 2 e1,h4 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨74,h1 1 e0,h2 2 e1,h3 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨75,h1 1 e0,h4 0 e1,h5 4 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨76,h1 0 e0,h2 2 e1,h3 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨77,h1 0 e0,h4 1 e1,h5 4 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨78,h1 2 e0,h2 3 e1,h3 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨79,h1 2 e0,h4 0 e1,h5 1 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨80,h0 3 e0,h3 0 e1,h4 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨81,h0 2 e0,h3 3 e1,h4 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨82,h1 0 e0,h4 2 e1,h5 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨83,h1 0 e0,h2 0 e1,h3 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨84,h1 1 e0,h2 0 e1,h3 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨85,h1 1 e0,h4 0 e1,h5 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨86,h0 2 e0,h3 0 e1,h4 1 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨87,h0 3 e0,h3 2 e1,h4 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨88,h1 0 e0,h4 1 e1,h5 1 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨89,h1 0 e0,h2 3 e1,h3 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨90,h1 1 e0,h3 1 e1,h4 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨91,h1 3 e0,h3 1 e1,h4 1 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨92,h1 3 e0,h3 2 e1,h4 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨93,h1 2 e0,h2 4 e1,h3 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨94,h1 2 e0,h4 0 e1,h5 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨95,h0 4 e0,h3 0 e1,h4 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨96,h0 4 e0,h3 3 e1,h4 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨97,h1 0 e0,h4 2 e1,h5 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨98,h1 0 e0,h2 4 e1,h3 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨99,h1 1 e0,h2 3 e1,h3 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨100,h1 1 e0,h4 0 e1,h5 1 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨101,h0 3 e0,h3 0 e1,h4 1 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨102,h0 2 e0,h3 2 e1,h4 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨103,h1 0 e0,h4 1 e1,h5 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨104,h1 0 e0,h2 0 e1,h3 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨105,h1 2 e0,h2 0 e1,h3 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨106,h1 2 e0,h4 1 e1,h5 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨107,h0 2 e0,h3 2 e1,h4 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨108,h0 3 e0,h3 3 e1,h4 1 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨109,h1 1 e0,h4 2 e1,h5 1 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨110,h1 1 e0,h2 3 e1,h3 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨111,h0 0 e0,h2 2 e1,h3 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨112,h0 0 e0,h4 0 e1,h5 4 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨113,h0 1 e0,h2 1 e1,h3 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨114,h0 1 e0,h4 0 e1,h5 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨115,h1 0 e0,h2 1 e1,h5 4 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨116,h1 0 e0,h2 2 e1,h5 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨117,h1 3 e0,h3 1 e1,h4 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨118,h1 2 e0,h3 1 e1,h4 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨119,h1 3 e0,h3 1 e1,h4 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨120,h1 3 e0,h3 3 e1,h4 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨121,h1 1 e0,h2 4 e1,h3 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨122,h1 1 e0,h4 0 e1,h5 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨123,h0 4 e0,h3 0 e1,h4 1 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨124,h0 4 e0,h3 2 e1,h4 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨125,h1 0 e0,h4 1 e1,h5 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨126,h1 0 e0,h2 4 e1,h3 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨127,h1 3 e0,h3 0 e1,h4 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨128,h1 3 e0,h3 1 e1,h4 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨129,h1 0 e0,h3 1 e1,h4 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨130,h1 1 e0,h4 2 e1,h5 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨131,h1 1 e0,h2 4 e1,h3 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨132,h1 2 e0,h4 1 e1,h5 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨133,h1 2 e0,h2 4 e1,h3 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨134,h0 4 e0,h3 3 e1,h4 1 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨135,h0 4 e0,h3 2 e1,h4 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨136,h0 0 e0,h3 2 e1,h4 1 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨137,h1 1 e0,h2 1 e1,h3 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨138,h1 1 e0,h4 1 e1,h5 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨139,h0 1 e0,h3 2 e1,h4 1 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨140,h1 1 e0,h2 2 e1,h3 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨141,h1 1 e0,h4 1 e1,h5 4 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨142,h0 0 e0,h2 2 e1,h3 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨143,h0 0 e0,h4 2 e1,h5 4 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨144,h0 1 e0,h2 1 e1,h3 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨145,h0 1 e0,h4 2 e1,h5 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨146,h1 2 e0,h2 1 e1,h5 4 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨147,h1 2 e0,h2 2 e1,h5 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨148,h1 1 e0,h4 1 e1,h5 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨149,h1 1 e0,h2 4 e1,h3 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨150,h0 4 e0,h3 2 e1,h4 1 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨151,h0 0 e0,h2 1 e1,h3 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨152,h0 0 e0,h4 0 e1,h5 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨153,h1 0 e0,h2 1 e1,h5 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨154,h0 4 e0,h3 0 e1,h4 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨155,h1 0 e0,h2 4 e1,h3 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨156,h1 0 e0,h4 0 e1,h5 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨157,h1 2 e0,h4 2 e1,h5 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨158,h1 2 e0,h2 4 e1,h3 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨159,h0 4 e0,h3 3 e1,h4 2 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨160,h0 1 e0,h2 2 e1,h3 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨161,h0 1 e0,h4 0 e1,h5 4 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨162,h1 0 e0,h2 2 e1,h5 4 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨163,h0 0 e0,h2 1 e1,h3 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨164,h0 0 e0,h4 2 e1,h5 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨165,h1 2 e0,h2 1 e1,h5 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨166,h0 0 e0,h2 3 e1,h5 1 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨167,h0 3 e0,h2 1 e1,h5 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨168,h0 2 e0,h2 0 e1,h5 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨169,h0 1 e0,h2 3 e1,h5 1 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨170,h0 3 e0,h2 2 e1,h5 0 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨171,h0 2 e0,h2 0 e1,h5 4 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨172,h0 1 e0,h2 2 e1,h3 3 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨173,h0 1 e0,h4 2 e1,h5 4 e2⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨174,h1 2 e0,h2 2 e1,h5 4 e2⟩


end CubeTest
