import PEqualNP.Defs
import Mathlib.Data.List.Sublists


namespace PEqualNP.Outside.L_lib_27765_aux
namespace L_lib_27765FoldCert

def rows : List (List Nat) :=
  [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 20, 22], [24, 26, 0], [28, 6, 30], [24, 32, 6], [28, 18, 34], [28, 36, 14], [38, 34, 40], [28, 42, 44], [4, 26, 36], [4, 32, 46], [2, 20, 16], [2, 30, 48], [4, 50, 52], [2, 54, 40], [4, 56, 42], [0, 42, 38], [58, 6, 54], [26, 22, 52], [58, 52, 38], [8, 14, 56], [8, 60, 16], [10, 22, 62], [10, 50, 42], [8, 34, 24], [10, 64, 0], [14, 60, 48], [12, 18, 66], [12, 36, 44], [14, 54, 24], [16, 56, 18], [16, 48, 0], [62, 68, 66], [40, 32, 42], [62, 18, 44], [60, 34, 4], [62, 52, 30], [40, 48, 36], [40, 64, 58], [32, 22, 28], [44, 30, 22], [68, 46, 30], [22, 50, 0], [20, 34, 26], [30, 54, 26], [36, 42, 34], [50, 64, 46], [48, 64, 62]]

def occurrences (R : List (List Nat)) (v : Nat) : List Nat :=
  (List.range 50).filter (fun i => (R.getD i []).any (fun lit => lit / 2 == v))

def choices (R : List (List Nat)) (n : Nat) : List (Nat × List Nat) :=
  (List.range n).flatMap (fun v =>
    (((occurrences R v).drop 1).sublists.filter (fun s => !s.isEmpty)).map
      (fun selected => (v, selected)))

def splitRows (R : List (List Nat)) (v fresh : Nat) (selected : List Nat) :
    List (List Nat) :=
  (List.range 50).map (fun i =>
    (R.getD i []).map (fun lit =>
      if selected.contains i && lit / 2 == v then 2 * fresh + lit % 2 else lit))

def literalValue (assignment lit : Nat) : Bool :=
  (assignment / 2 ^ (lit / 2) % 2 == 1) != (lit % 2 == 1)

def rowSat (assignment : Nat) (row : List Nat) : Bool :=
  (literalValue assignment (row.getD 0 0) !=
    literalValue assignment (row.getD 1 0)) ||
  (literalValue assignment (row.getD 0 0) !=
    literalValue assignment (row.getD 2 0))

def satRows (R : List (List Nat)) (assignment : Nat) : Bool :=
  R.all (rowSat assignment)

def naeL (R : List (List Nat)) (A : Nat → Bool) (c : Nat) : Prop :=
  ∃ p : Nat, p < (R.getD c []).length ∧ ∃ q : Nat,
    q < (R.getD c []).length ∧
      (A ((R.getD c []).getD p 0 / 2) !=
        ((R.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((R.getD c []).getD q 0 / 2) !=
        ((R.getD c []).getD q 0 % 2 == 1))

theorem satRows_sound (R : List (List Nat)) (assignment : Nat)
    (hlen : ∀ c : Nat, c < R.length → (R.getD c []).length = 3)
    (hsat : satRows R assignment = true) :
    ∀ c : Nat, c < R.length →
      naeL R (fun v => assignment / 2 ^ v % 2 == 1) c := by
  have row_all : ∀ (rs : List (List Nat)),
      rs.all (rowSat assignment) = true →
      ∀ k : Nat, k < rs.length → rowSat assignment (rs.getD k []) = true := by
    intro rs
    induction rs with
    | nil =>
        intro _ k hk
        simp at hk
    | cons head tail ih =>
        intro h k hk
        have hpair : rowSat assignment head && tail.all (rowSat assignment) = true := h
        have hfirst : rowSat assignment head = true := (Bool.and_eq_true_iff.mp hpair).1
        have hrest : tail.all (rowSat assignment) = true := (Bool.and_eq_true_iff.mp hpair).2
        cases k with
        | zero => simpa using hfirst
        | succ k =>
            have hk' : k < tail.length := by simpa using hk
            simpa using ih hrest k hk'
  intro c hc
  let row := R.getD c []
  let x := literalValue assignment (row.getD 0 0)
  let y := literalValue assignment (row.getD 1 0)
  let z := literalValue assignment (row.getD 2 0)
  have hrow : rowSat assignment row = true := row_all R hsat c hc
  have hcheck : (x != y) || (x != z) = true := hrow
  have hne : x ≠ y ∨ x ≠ z := by
    cases hx : x <;> cases hy : y <;> cases hz : z <;>
      simp [hx, hy, hz] at hcheck ⊢
  have hzero : 0 < (R.getD c []).length := by rw [hlen c hc]; decide
  have hone : 1 < (R.getD c []).length := by rw [hlen c hc]; decide
  have htwo : 2 < (R.getD c []).length := by rw [hlen c hc]; decide
  rcases hne with hxy | hxz
  · refine ⟨0, hzero, 1, hone, ?_⟩
    change x ≠ y
    exact hxy
  · refine ⟨0, hzero, 2, htwo, ?_⟩
    change x ≠ z
    exact hxz

structure SatCert where
  varId : Nat
  selected : List Nat
  assignment : Nat

structure FirstCert where
  varId : Nat
  selected : List Nat
  assignment : Option Nat

private def exceptions : List (Nat × List Nat) := []

private def firstEntries_ok (cert : FirstCert) : Bool :=
  match cert.assignment with
  | some a => satRows (splitRows rows cert.varId 35 cert.selected) a
  | none => exceptions.contains (cert.varId, cert.selected)

private def firstEntriesPart0 : List FirstCert := [
  ⟨0, [4], some 2729506517⟩,
  ⟨0, [18], some 3803030163⟩,
  ⟨0, [4, 18], some 2729506517⟩,
  ⟨0, [27], some 13091309493⟩,
  ⟨0, [4, 27], some 2695952117⟩,
  ⟨0, [18, 27], some 8089608923⟩,
  ⟨0, [4, 18, 27], some 2713253493⟩,
  ⟨0, [33], some 2377145693⟩,
  ⟨0, [4, 33], some 2377145693⟩,
  ⟨0, [18, 33], some 2310565213⟩,
  ⟨0, [4, 18, 33], some 2176351581⟩,
  ⟨0, [27, 33], some 2647807333⟩,
  ⟨0, [4, 27, 33], some 2647807333⟩,
  ⟨0, [18, 27, 33], some 14458639649⟩,
  ⟨0, [4, 18, 27, 33], some 2713253237⟩,
  ⟨0, [44], some 2745379547⟩,
  ⟨0, [4, 44], some 2729506517⟩,
  ⟨0, [18, 44], some 2745838299⟩,
  ⟨0, [4, 18, 44], some 2730030805⟩,
  ⟨0, [27, 44], some 7954291797⟩,
  ⟨0, [4, 27, 44], some 4069848417⟩,
  ⟨0, [18, 27, 44], some 7997250643⟩,
  ⟨0, [4, 18, 27, 44], some 4061000291⟩,
  ⟨0, [33, 44], some 2377271645⟩,
  ⟨0, [4, 33, 44], some 2377145693⟩,
  ⟨0, [18, 33, 44], some 2344118621⟩,
  ⟨0, [4, 18, 33, 44], some 2176351581⟩,
  ⟨0, [27, 33, 44], some 9090260333⟩,
  ⟨0, [4, 27, 33, 44], some 4069848417⟩,
  ⟨0, [18, 27, 33, 44], some 14468109601⟩,
  ⟨0, [4, 18, 27, 33, 44], some 4062049633⟩,
  ⟨1, [13], some 4070372706⟩
]

private theorem firstEntriesPart0_sound : firstEntriesPart0.all firstEntries_ok = true := by decide

private def firstEntriesPart1 : List FirstCert := [
  ⟨1, [14], some 2745410259⟩,
  ⟨1, [13, 14], some 4086166626⟩,
  ⟨1, [16], some 3702803547⟩,
  ⟨1, [13, 16], some 4070372706⟩,
  ⟨1, [14, 16], some 21528881886⟩,
  ⟨1, [13, 14, 16], some 4070372706⟩,
  ⟨2, [11], some 2696194973⟩,
  ⟨2, [12], some 2647868533⟩,
  ⟨2, [11, 12], some 2696194973⟩,
  ⟨2, [15], some 2681357405⟩,
  ⟨2, [11, 15], some 4062049636⟩,
  ⟨2, [12, 15], some 2681357405⟩,
  ⟨2, [11, 12, 15], some 4070372708⟩,
  ⟨2, [17], some 2645576797⟩,
  ⟨2, [11, 17], some 4062049636⟩,
  ⟨2, [12, 17], some 2645576797⟩,
  ⟨2, [11, 12, 17], some 4070438244⟩,
  ⟨2, [15, 17], some 2645576797⟩,
  ⟨2, [11, 15, 17], some 4070372708⟩,
  ⟨2, [12, 15, 17], some 2645576797⟩,
  ⟨2, [11, 12, 15, 17], some 4070372708⟩,
  ⟨2, [37], some 4258419813⟩,
  ⟨2, [11, 37], some 4070372708⟩,
  ⟨2, [12, 37], some 2647868533⟩,
  ⟨2, [11, 12, 37], some 4070372708⟩,
  ⟨2, [15, 37], some 2681357405⟩,
  ⟨2, [11, 15, 37], some 4070372708⟩,
  ⟨2, [12, 15, 37], some 2681357405⟩,
  ⟨2, [11, 12, 15, 37], some 4070372708⟩,
  ⟨2, [17, 37], some 2645707869⟩,
  ⟨2, [11, 17, 37], some 4038384725⟩,
  ⟨2, [12, 17, 37], some 2645707869⟩
]

private theorem firstEntriesPart1_sound : firstEntriesPart1.all firstEntries_ok = true := by decide

private def firstEntriesPart2 : List FirstCert := [
  ⟨2, [11, 12, 17, 37], some 4038384725⟩,
  ⟨2, [15, 17, 37], some 2681357405⟩,
  ⟨2, [11, 15, 17, 37], some 4070372708⟩,
  ⟨2, [12, 15, 17, 37], some 2681357405⟩,
  ⟨2, [11, 12, 15, 17, 37], some 4070372708⟩,
  ⟨3, [5], some 2729502429⟩,
  ⟨3, [6], some 7552742282⟩,
  ⟨3, [5, 6], some 7552744330⟩,
  ⟨3, [19], some 12830835883⟩,
  ⟨3, [5, 19], some 2746279645⟩,
  ⟨3, [6, 19], some 8089613194⟩,
  ⟨3, [5, 6, 19], some 8089615242⟩,
  ⟨4, [22], some 9626420401⟩,
  ⟨4, [23], some 3769949525⟩,
  ⟨4, [22, 23], some 7552740250⟩,
  ⟨4, [26], some 2647807093⟩,
  ⟨4, [22, 26], some 2647807093⟩,
  ⟨4, [23, 26], some 3904167253⟩,
  ⟨4, [22, 23, 26], some 7954292052⟩,
  ⟨5, [24], some 2377145716⟩,
  ⟨5, [25], some 2746282868⟩,
  ⟨5, [24, 25], some 2377670004⟩,
  ⟨5, [27], some 14468109601⟩,
  ⟨5, [24, 27], some 4170505333⟩,
  ⟨5, [25, 27], some 8089613218⟩,
  ⟨5, [24, 25, 27], some 8089613218⟩,
  ⟨6, [29], some 9155705716⟩,
  ⟨6, [30], some 3217507409⟩,
  ⟨6, [29, 30], some 12680262770⟩,
  ⟨7, [8], some 11286142357⟩,
  ⟨7, [22], some 9651586737⟩,
  ⟨7, [8, 22], some 4069385875⟩
]

private theorem firstEntriesPart2_sound : firstEntriesPart2.all firstEntries_ok = true := by decide

private def firstEntriesPart3 : List FirstCert := [
  ⟨7, [28], some 10599473835⟩,
  ⟨7, [8, 28], some 10565919403⟩,
  ⟨7, [22, 28], some 10567754411⟩,
  ⟨7, [8, 22, 28], some 4069385427⟩,
  ⟨7, [31], some 13118348206⟩,
  ⟨7, [8, 31], some 15202049428⟩,
  ⟨7, [22, 31], some 9659974833⟩,
  ⟨7, [8, 22, 31], some 12797699251⟩,
  ⟨7, [28, 31], some 8823905196⟩,
  ⟨7, [8, 28, 31], some 12830856355⟩,
  ⟨7, [22, 28, 31], some 10700162209⟩,
  ⟨7, [8, 22, 28, 31], some 9626420401⟩,
  ⟨8, [13], some 4070372706⟩,
  ⟨8, [23], some 3904167253⟩,
  ⟨8, [13, 23], some 4061001058⟩,
  ⟨8, [32], some 4070372194⟩,
  ⟨8, [13, 32], some 4069389154⟩,
  ⟨8, [23, 32], some 4069389170⟩,
  ⟨8, [13, 23, 32], some 4069389682⟩,
  ⟨8, [33], some 2377145693⟩,
  ⟨8, [13, 33], some 2377145693⟩,
  ⟨8, [23, 33], some 2377271645⟩,
  ⟨8, [13, 23, 33], some 2377145685⟩,
  ⟨8, [32, 33], some 2647807333⟩,
  ⟨8, [13, 32, 33], some 2647803245⟩,
  ⟨8, [23, 32, 33], some 9182618549⟩,
  ⟨8, [13, 23, 32, 33], some 12797699379⟩,
  ⟨9, [7], some 4069778147⟩,
  ⟨9, [29], some 9155181428⟩,
  ⟨9, [7, 29], some 4061389539⟩,
  ⟨9, [32], some 4069389154⟩,
  ⟨9, [7, 32], some 4069778147⟩
]

private theorem firstEntriesPart3_sound : firstEntriesPart3.all firstEntries_ok = true := by decide

private def firstEntriesPart4 : List FirstCert := [
  ⟨9, [29, 32], some 4070372194⟩,
  ⟨9, [7, 29, 32], some 4070372194⟩,
  ⟨9, [36], some 2783126235⟩,
  ⟨9, [7, 36], some 2723390389⟩,
  ⟨9, [29, 36], some 2816680667⟩,
  ⟨9, [7, 29, 36], some 3150668402⟩,
  ⟨9, [32, 36], some 2496865195⟩,
  ⟨9, [7, 32, 36], some 2530681771⟩,
  ⟨9, [29, 32, 36], some 4070372194⟩,
  ⟨9, [7, 29, 32, 36], some 3150144115⟩,
  ⟨10, [13], some 4069389666⟩,
  ⟨10, [45], some 2647876721⟩,
  ⟨10, [13, 45], some 3150668914⟩,
  ⟨11, [20], some 2243046107⟩,
  ⟨11, [24], some 2377145716⟩,
  ⟨11, [20, 24], some 2243046107⟩,
  ⟨11, [41], some 13385029922⟩,
  ⟨11, [20, 41], some 3181602899⟩,
  ⟨11, [24, 41], some 2377145716⟩,
  ⟨11, [20, 24, 41], some 2377153396⟩,
  ⟨11, [42], some 9159489956⟩,
  ⟨11, [20, 42], some 4109510859⟩,
  ⟨11, [24, 42], some 2310593908⟩,
  ⟨11, [20, 24, 42], some 2713254772⟩,
  ⟨11, [41, 42], some 13728983458⟩,
  ⟨11, [20, 41, 42], some 16413337994⟩,
  ⟨11, [24, 41, 42], some 2310593908⟩,
  ⟨11, [20, 24, 41, 42], some 3016456546⟩,
  ⟨11, [44], some 2729618139⟩,
  ⟨11, [20, 44], some 2276600539⟩,
  ⟨11, [24, 44], some 2729618139⟩,
  ⟨11, [20, 24, 44], some 2276600539⟩
]

private theorem firstEntriesPart4_sound : firstEntriesPart4.all firstEntries_ok = true := by decide

private def firstEntriesPart5 : List FirstCert := [
  ⟨11, [41, 44], some 3138243669⟩,
  ⟨11, [20, 41, 44], some 2778933979⟩,
  ⟨11, [24, 41, 44], some 2745379547⟩,
  ⟨11, [20, 24, 41, 44], some 2778933979⟩,
  ⟨11, [42, 44], some 2729618139⟩,
  ⟨11, [20, 42, 44], some 2729618139⟩,
  ⟨11, [24, 42, 44], some 2729618139⟩,
  ⟨11, [20, 24, 42, 44], some 2729618139⟩,
  ⟨11, [41, 42, 44], some 3138243669⟩,
  ⟨11, [20, 41, 42, 44], some 3217254483⟩,
  ⟨11, [24, 41, 42, 44], some 2869812596⟩,
  ⟨11, [20, 24, 41, 42, 44], some 3183700083⟩,
  ⟨12, [6], some 8089615242⟩,
  ⟨12, [26], some 2647807093⟩,
  ⟨12, [6, 26], some 14441978154⟩,
  ⟨12, [31], some 8823905708⟩,
  ⟨12, [6, 31], some 8089613194⟩,
  ⟨12, [26, 31], some 2647807093⟩,
  ⟨12, [6, 26, 31], some 13385013546⟩,
  ⟨13, [11], some 2696194973⟩,
  ⟨13, [20], some 2243046107⟩,
  ⟨13, [11, 20], some 2696194973⟩,
  ⟨13, [45], some 2681431153⟩,
  ⟨13, [11, 45], some 4062049636⟩,
  ⟨13, [20, 45], some 2647876721⟩,
  ⟨13, [11, 20, 45], some 13250800042⟩,
  ⟨13, [46], some 4203602515⟩,
  ⟨13, [11, 46], some 3138249844⟩,
  ⟨13, [20, 46], some 3719326809⟩,
  ⟨13, [11, 20, 46], some 2696194973⟩,
  ⟨13, [45, 46], some 2647876721⟩,
  ⟨13, [11, 45, 46], some 3142837365⟩
]

private theorem firstEntriesPart5_sound : firstEntriesPart5.all firstEntries_ok = true := by decide

private def firstEntriesPart6 : List FirstCert := [
  ⟨13, [20, 45, 46], some 2645716057⟩,
  ⟨13, [11, 20, 45, 46], some 13368240554⟩,
  ⟨14, [7], some 4061389539⟩,
  ⟨14, [8], some 11286142357⟩,
  ⟨14, [7, 8], some 4069516003⟩,
  ⟨14, [10], some 3723519065⟩,
  ⟨14, [7, 10], some 9226475189⟩,
  ⟨14, [8, 10], some 16122411406⟩,
  ⟨14, [7, 8, 10], some 9226475189⟩,
  ⟨14, [41], some 14441994530⟩,
  ⟨14, [7, 41], some 4069778147⟩,
  ⟨14, [8, 41], some 11286142357⟩,
  ⟨14, [7, 8, 41], some 4061389539⟩,
  ⟨14, [10, 41], some 13385029922⟩,
  ⟨14, [7, 10, 41], some 14441994530⟩,
  ⟨14, [8, 10, 41], some 16122411406⟩,
  ⟨14, [7, 8, 10, 41], some 12864406691⟩,
  ⟨15, [14], some 2737021659⟩,
  ⟨15, [38], some 2377176693⟩,
  ⟨15, [14, 38], some 2377176693⟩,
  ⟨15, [42], some 15339596170⟩,
  ⟨15, [14, 42], some 12943145630⟩,
  ⟨15, [38, 42], some 4105493585⟩,
  ⟨15, [14, 38, 42], some 4105493587⟩,
  ⟨15, [43], some 18885957237⟩,
  ⟨15, [14, 43], some 2745410267⟩,
  ⟨15, [38, 43], some 2377176661⟩,
  ⟨15, [14, 38, 43], some 2377176693⟩,
  ⟨15, [42, 43], some 14375771428⟩,
  ⟨15, [14, 42, 43], some 12967909774⟩,
  ⟨15, [38, 42, 43], some 4105493587⟩,
  ⟨15, [14, 38, 42, 43], some 4105493587⟩
]

private theorem firstEntriesPart6_sound : firstEntriesPart6.all firstEntries_ok = true := by decide

private def firstEntriesPart7 : List FirstCert := [
  ⟨15, [46], some 4220380753⟩,
  ⟨15, [14, 46], some 2745410267⟩,
  ⟨15, [38, 46], some 2377176661⟩,
  ⟨15, [14, 38, 46], some 2377176693⟩,
  ⟨15, [42, 46], some 13102124445⟩,
  ⟨15, [14, 42, 46], some 13613247126⟩,
  ⟨15, [38, 42, 46], some 4239711313⟩,
  ⟨15, [14, 38, 42, 46], some 12856034467⟩,
  ⟨15, [43, 46], some 4203602547⟩,
  ⟨15, [14, 43, 46], some 2745410267⟩,
  ⟨15, [38, 43, 46], some 2377176661⟩,
  ⟨15, [14, 38, 43, 46], some 2377176661⟩,
  ⟨15, [42, 43, 46], some 13051276204⟩,
  ⟨15, [14, 42, 43, 46], some 12901202846⟩,
  ⟨15, [38, 42, 43, 46], some 4239711313⟩,
  ⟨15, [14, 38, 42, 43, 46], some 9359827635⟩,
  ⟨16, [12], some 2647868533⟩,
  ⟨16, [35], some 2729681619⟩,
  ⟨16, [12, 35], some 2647868533⟩,
  ⟨16, [41], some 14441994530⟩,
  ⟨16, [12, 41], some 2647868533⟩,
  ⟨16, [35, 41], some 2737956565⟩,
  ⟨16, [12, 35, 41], some 2647868533⟩,
  ⟨17, [9], some 12924461996⟩,
  ⟨17, [26], some 2647807093⟩,
  ⟨17, [9, 26], some 2647807093⟩,
  ⟨17, [37], some 3721544813⟩,
  ⟨17, [9, 37], some 4258419813⟩,
  ⟨17, [26, 37], some 2647807093⟩,
  ⟨17, [9, 26, 37], some 2648331381⟩,
  ⟨17, [45], some 2681431153⟩,
  ⟨17, [9, 45], some 2614781292⟩
]

private theorem firstEntriesPart7_sound : firstEntriesPart7.all firstEntries_ok = true := by decide

private def firstEntriesPart8 : List FirstCert := [
  ⟨17, [26, 45], some 2681431153⟩,
  ⟨17, [9, 26, 45], some 2346349940⟩,
  ⟨17, [37, 45], some 4090197090⟩,
  ⟨17, [9, 37, 45], some 2614781292⟩,
  ⟨17, [26, 37, 45], some 2647807093⟩,
  ⟨17, [9, 26, 37, 45], some 2346349940⟩,
  ⟨17, [47], some 2696317853⟩,
  ⟨17, [9, 47], some 2696317853⟩,
  ⟨17, [26, 47], some 2696317853⟩,
  ⟨17, [9, 26, 47], some 2696317853⟩,
  ⟨17, [37, 47], some 2696317853⟩,
  ⟨17, [9, 37, 47], some 2696317853⟩,
  ⟨17, [26, 37, 47], some 2696317853⟩,
  ⟨17, [9, 26, 37, 47], some 2696317853⟩,
  ⟨17, [45, 47], some 2728896147⟩,
  ⟨17, [9, 45, 47], some 7552871306⟩,
  ⟨17, [26, 45, 47], some 3181796433⟩,
  ⟨17, [9, 26, 45, 47], some 7016004498⟩,
  ⟨17, [37, 45, 47], some 4071072971⟩,
  ⟨17, [9, 37, 45, 47], some 7552871306⟩,
  ⟨17, [26, 37, 45, 47], some 3802637971⟩,
  ⟨17, [9, 26, 37, 45, 47], some 16118619532⟩,
  ⟨18, [11], some 2696194973⟩,
  ⟨18, [30], some 4224545890⟩,
  ⟨18, [11, 30], some 4224541777⟩,
  ⟨18, [39], some 3719584841⟩,
  ⟨18, [11, 39], some 2736649588⟩,
  ⟨18, [30, 39], some 3755758697⟩,
  ⟨18, [11, 30, 39], some 3554440556⟩,
  ⟨18, [47], some 2696317853⟩,
  ⟨18, [11, 47], some 2728895387⟩,
  ⟨18, [30, 47], some 2728895187⟩
]

private theorem firstEntriesPart8_sound : firstEntriesPart8.all firstEntries_ok = true := by decide

private def firstEntriesPart9 : List FirstCert := [
  ⟨18, [11, 30, 47], some 2728895195⟩,
  ⟨18, [39, 47], some 2645970009⟩,
  ⟨18, [11, 39, 47], some 2696326045⟩,
  ⟨18, [30, 39, 47], some 2645970009⟩,
  ⟨18, [11, 30, 39, 47], some 21529148252⟩,
  ⟨19, [18], some 3803031251⟩,
  ⟨19, [21], some 19311482465⟩,
  ⟨19, [18, 21], some 3803031251⟩,
  ⟨20, [16], some 3702807627⟩,
  ⟨20, [35], some 2729681627⟩,
  ⟨20, [16, 35], some 2729681619⟩,
  ⟨20, [39], some 3719584841⟩,
  ⟨20, [16, 39], some 3719580763⟩,
  ⟨20, [35, 39], some 2737956565⟩,
  ⟨20, [16, 35, 39], some 4239678547⟩,
  ⟨20, [40], some 15585126814⟩,
  ⟨20, [16, 40], some 4239678547⟩,
  ⟨20, [35, 40], some 2729681619⟩,
  ⟨20, [16, 35, 40], some 2721293011⟩,
  ⟨20, [39, 40], some 4256455761⟩,
  ⟨20, [16, 39, 40], some 4256455761⟩,
  ⟨20, [35, 39, 40], some 2737956565⟩,
  ⟨20, [16, 35, 39, 40], some 4256455763⟩,
  ⟨21, [17], some 2645707869⟩,
  ⟨21, [18], some 3803030227⟩,
  ⟨21, [17, 18], some 2579029077⟩,
  ⟨21, [25], some 2746808052⟩,
  ⟨21, [17, 25], some 4072207716⟩,
  ⟨21, [18, 25], some 3803034530⟩,
  ⟨21, [17, 18, 25], some 4063819108⟩,
  ⟨21, [35], some 2729681619⟩,
  ⟨21, [17, 35], some 2645707869⟩
]

private theorem firstEntriesPart9_sound : firstEntriesPart9.all firstEntries_ok = true := by decide

private def firstEntriesPart10 : List FirstCert := [
  ⟨21, [18, 35], some 2201593565⟩,
  ⟨21, [17, 18, 35], some 2201593565⟩,
  ⟨21, [25, 35], some 2737956565⟩,
  ⟨21, [17, 25, 35], some 4071858923⟩,
  ⟨21, [18, 25, 35], some 2184816349⟩,
  ⟨21, [17, 18, 25, 35], some 2184816349⟩,
  ⟨21, [47], some 2696317853⟩,
  ⟨21, [17, 47], some 2645707869⟩,
  ⟨21, [18, 47], some 2728895187⟩,
  ⟨21, [17, 18, 47], some 2645707869⟩,
  ⟨21, [25, 47], some 3802637011⟩,
  ⟨21, [17, 25, 47], some 4062683851⟩,
  ⟨21, [18, 25, 47], some 2728895219⟩,
  ⟨21, [17, 18, 25, 47], some 4071072483⟩,
  ⟨21, [35, 47], some 2696317853⟩,
  ⟨21, [17, 35, 47], some 2645707869⟩,
  ⟨21, [18, 35, 47], some 2728895187⟩,
  ⟨21, [17, 18, 35, 47], some 2645707869⟩,
  ⟨21, [25, 35, 47], some 3803555537⟩,
  ⟨21, [17, 25, 35, 47], some 4063470315⟩,
  ⟨21, [18, 25, 35, 47], some 2729681651⟩,
  ⟨21, [17, 18, 25, 35, 47], some 4071858915⟩,
  ⟨22, [30], some 3217507409⟩,
  ⟨22, [36], some 2783126235⟩,
  ⟨22, [30, 36], some 2783126235⟩,
  ⟨22, [42], some 12901202830⟩,
  ⟨22, [30, 42], some 9626422385⟩,
  ⟨22, [36, 42], some 2723390365⟩,
  ⟨22, [30, 36, 42], some 4073956043⟩,
  ⟨23, [43], some 17812215541⟩,
  ⟨23, [48], some 7963703626⟩,
  ⟨23, [43, 48], some 7561067402⟩
]

private theorem firstEntriesPart10_sound : firstEntriesPart10.all firstEntries_ok = true := by decide

private def firstEntriesPart11 : List FirstCert := [
  ⟨24, [28], some 10565919403⟩,
  ⟨24, [33], some 2377141597⟩,
  ⟨24, [28, 33], some 9090239917⟩,
  ⟨24, [39], some 3719584841⟩,
  ⟨24, [28, 39], some 3719580761⟩,
  ⟨24, [33, 39], some 2377272669⟩,
  ⟨24, [28, 33, 39], some 3719585097⟩,
  ⟨24, [49], some 7006726878⟩,
  ⟨24, [28, 49], some 7545043678⟩,
  ⟨24, [33, 49], some 2377141597⟩,
  ⟨24, [28, 33, 49], some 12847629601⟩,
  ⟨24, [39, 49], some 3719584841⟩,
  ⟨24, [28, 39, 49], some 3719580761⟩,
  ⟨24, [33, 39, 49], some 2377272669⟩,
  ⟨24, [28, 33, 39, 49], some 3719585097⟩,
  ⟨25, [25], some 2746282868⟩,
  ⟨25, [44], some 3803212507⟩,
  ⟨25, [25, 44], some 3803212507⟩,
  ⟨25, [48], some 7828437322⟩,
  ⟨25, [25, 48], some 2746807156⟩,
  ⟨25, [44, 48], some 3803212507⟩,
  ⟨25, [25, 44, 48], some 3803212507⟩,
  ⟨26, [20], some 2243046107⟩,
  ⟨26, [21], some 19311478385⟩,
  ⟨26, [20, 21], some 2778933979⟩,
  ⟨26, [38], some 2377176693⟩,
  ⟨26, [20, 38], some 2243046107⟩,
  ⟨26, [21, 38], some 3179791473⟩,
  ⟨26, [20, 21, 38], some 2778933979⟩,
  ⟨27, [19], some 12864390315⟩,
  ⟨27, [31], some 13118872460⟩,
  ⟨27, [19, 31], some 12830835883⟩
]

private theorem firstEntriesPart11_sound : firstEntriesPart11.all firstEntries_ok = true := by decide

private def firstEntriesPart12 : List FirstCert := [
  ⟨27, [46], some 4220380753⟩,
  ⟨27, [19, 46], some 4211991633⟩,
  ⟨27, [31, 46], some 9316311988⟩,
  ⟨27, [19, 31, 46], some 9316311980⟩,
  ⟨28, [22], some 9659974833⟩,
  ⟨28, [32], some 4069389154⟩,
  ⟨28, [22, 32], some 9626420913⟩,
  ⟨29, [21], some 19311478385⟩,
  ⟨29, [40], some 15585126798⟩,
  ⟨29, [21, 40], some 22065773396⟩,
  ⟨30, [28], some 10567754411⟩,
  ⟨30, [37], some 3721548909⟩,
  ⟨30, [28, 37], some 3721548909⟩,
  ⟨31, [34], some 33727392010⟩,
  ⟨31, [36], some 2783126235⟩,
  ⟨31, [34, 36], some 12697412267⟩,
  ⟨31, [38], some 2377176661⟩,
  ⟨31, [34, 38], some 12877026401⟩,
  ⟨31, [36, 38], some 2377176693⟩,
  ⟨31, [34, 36, 38], some 11757127073⟩,
  ⟨31, [49], some 6630726996⟩,
  ⟨31, [34, 49], some 16603962442⟩,
  ⟨31, [36, 49], some 2749571803⟩,
  ⟨31, [34, 36, 49], some 11406615195⟩,
  ⟨31, [38, 49], some 2377176693⟩,
  ⟨31, [34, 38, 49], some 11803280465⟩,
  ⟨31, [36, 38, 49], some 2377176661⟩,
  ⟨31, [34, 36, 38, 49], some 11373060763⟩,
  ⟨32, [40], some 15585130894⟩,
  ⟨32, [48], some 7562115978⟩,
  ⟨32, [40, 48], some 8365308234⟩,
  ⟨32, [49], some 7006726878⟩
]

private theorem firstEntriesPart12_sound : firstEntriesPart12.all firstEntries_ok = true := by decide

private def firstEntriesPart13 : List FirstCert := [
  ⟨32, [40, 49], some 7007775454⟩,
  ⟨32, [48, 49], some 6906607946⟩,
  ⟨32, [40, 48, 49], some 8365308234⟩,
  ⟨33, [34], some 33727392010⟩,
  ⟨34, [43], some 17812215541⟩
]

private theorem firstEntriesPart13_sound : firstEntriesPart13.all firstEntries_ok = true := by decide

private def firstEntries : List FirstCert := firstEntriesPart0 ++ firstEntriesPart1 ++ firstEntriesPart2 ++ firstEntriesPart3 ++ firstEntriesPart4 ++ firstEntriesPart5 ++ firstEntriesPart6 ++ firstEntriesPart7 ++ firstEntriesPart8 ++ firstEntriesPart9 ++ firstEntriesPart10 ++ firstEntriesPart11 ++ firstEntriesPart12 ++ firstEntriesPart13

private theorem firstEntries_sound : firstEntries.all firstEntries_ok = true := by
  simp only [firstEntries, List.all_append, firstEntriesPart0_sound, firstEntriesPart1_sound, firstEntriesPart2_sound, firstEntriesPart3_sound, firstEntriesPart4_sound, firstEntriesPart5_sound, firstEntriesPart6_sound, firstEntriesPart7_sound, firstEntriesPart8_sound, firstEntriesPart9_sound, firstEntriesPart10_sound, firstEntriesPart11_sound, firstEntriesPart12_sound, firstEntriesPart13_sound, Bool.true_and]

set_option maxRecDepth 3368 in
private theorem first_complete :
    firstEntries.map (fun cert => (cert.varId, cert.selected)) =
      choices rows 35 := by decide

private theorem second_covers (v : Nat) (selected : List Nat)
    (certs : List SatCert)
    (hcomplete : certs.map (fun cert => (cert.varId, cert.selected)) =
      choices (splitRows rows v 35 selected) 36)
    (hsound : certs.all (fun cert =>
      satRows (splitRows (splitRows rows v 35 selected) cert.varId 36 cert.selected)
        cert.assignment) = true) :
    ∀ w selected2, (w, selected2) ∈ choices (splitRows rows v 35 selected) 36 →
      ∃ assignment, satRows
        (splitRows (splitRows rows v 35 selected) w 36 selected2) assignment = true := by
  intro w selected2 hchoice
  have hmapped : (w, selected2) ∈
      certs.map (fun cert => (cert.varId, cert.selected)) := by
    rw [hcomplete]
    exact hchoice
  obtain ⟨cert, hcert, heq⟩ := List.mem_map.mp hmapped
  have hv : cert.varId = w := congrArg Prod.fst heq
  have hs : cert.selected = selected2 := congrArg Prod.snd heq
  have hmodel := (List.all_eq_true.mp hsound) cert hcert
  refine ⟨cert.assignment, ?_⟩
  simpa only [hv, hs] using hmodel

theorem certificate_covers (v : Nat) (selected : List Nat)
    (hchoice : (v, selected) ∈ choices rows 35) :
    (∃ assignment, satRows (splitRows rows v 35 selected) assignment = true) ∨
    (∀ w selected2,
      (w, selected2) ∈ choices (splitRows rows v 35 selected) 36 →
      ∃ assignment,
        satRows (splitRows (splitRows rows v 35 selected) w 36 selected2)
          assignment = true) := by
  have hmapped : (v, selected) ∈
      firstEntries.map (fun cert => (cert.varId, cert.selected)) := by
    rw [first_complete]
    exact hchoice
  obtain ⟨cert, hcert, heq⟩ := List.mem_map.mp hmapped
  have hv : cert.varId = v := congrArg Prod.fst heq
  have hs : cert.selected = selected := congrArg Prod.snd heq
  have hgood := (List.all_eq_true.mp firstEntries_sound) cert hcert
  unfold firstEntries_ok at hgood
  cases hmodel : cert.assignment with
  | some assignment =>
      left
      refine ⟨assignment, ?_⟩
      simpa only [hmodel, hv, hs] using hgood
  | none =>
      right
      have hex : (cert.varId, cert.selected) ∈ exceptions := by
        apply List.contains_iff_mem.mp
        simpa only [hmodel] using hgood
      rw [hv, hs] at hex
      simp [exceptions, Prod.mk.injEq] at hex

end L_lib_27765FoldCert

namespace L_lib_27765FoldKernel

private def value (A : ℕ → Bool) (l : ℕ) : Bool :=
  A (l / 2) != (l % 2 == 1)

private def img (f : ℕ → ℕ) (l : ℕ) : ℕ :=
  2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

private def pull (A : ℕ → Bool) (f : ℕ → ℕ) (v : ℕ) : Bool :=
  A (f v / 2) != (f v % 2 == 1)

private theorem value_pull (A : ℕ → Bool) (f : ℕ → ℕ) (l : ℕ) :
    value (pull A f) l = value A (img f l) := by
  have hq : (img f l) / 2 = f (l / 2) / 2 := by
    simp only [img]
    omega
  have hr : (img f l) % 2 = (f (l / 2) % 2 + l % 2) % 2 := by
    simp only [img]
    omega
  simp only [value, pull, hq, hr]
  have hf : f (l / 2) % 2 = 0 ∨ f (l / 2) % 2 = 1 := by omega
  have hl : l % 2 = 0 ∨ l % 2 = 1 := by omega
  rcases hf with hf | hf <;> rcases hl with hl | hl <;>
    simp [hf, hl] <;> cases A (f (l / 2) / 2) <;> decide

private theorem value_recode (B : ℕ → Bool) (f r : ℕ → ℕ) (l : ℕ) :
    value (fun v => B (r v) != (f v % 2 == 1)) l =
      value B (2 * r (l / 2) + (img f l) % 2) := by
  let f' (v : ℕ) : ℕ := 2 * r v + f v % 2
  have hf' (v : ℕ) : f' v / 2 = r v ∧ f' v % 2 = f v % 2 := by
    dsimp [f']
    omega
  have heq : (fun v => B (r v) != (f v % 2 == 1)) = pull B f' := by
    funext v
    simp only [pull, (hf' v).1, (hf' v).2]
  rw [heq, value_pull]
  have himg : img f' l = 2 * r (l / 2) + (img f l) % 2 := by
    simp only [img, (hf' (l / 2)).1, (hf' (l / 2)).2]
    omega
  rw [himg]

private def naeClause (cl : List ℕ) (A : ℕ → Bool) : Prop :=
  ∃ p : ℕ, p < cl.length ∧ ∃ q : ℕ, q < cl.length ∧
    value A (cl.getD p 0) ≠ value A (cl.getD q 0)

private theorem getD_map (cl : List ℕ) (f : ℕ → ℕ) (p : ℕ) (hp : p < cl.length) :
    (cl.map (img f)).getD p 0 = img f (cl.getD p 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]

private theorem nae_pull_clause (cl : List ℕ) (A : ℕ → Bool) (f : ℕ → ℕ)
    (h : naeClause (cl.map (img f)) A) : naeClause cl (pull A f) := by
  obtain ⟨p, hp, q, hq, hpq⟩ := h
  have hp' : p < cl.length := by simpa using hp
  have hq' : q < cl.length := by simpa using hq
  refine ⟨p, hp', q, hq', ?_⟩
  rw [getD_map cl f p hp', getD_map cl f q hq'] at hpq
  simpa only [value_pull] using hpq


private def nae (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) : Prop :=
  naeClause (F.getD c []) A

private theorem must_cover (Cp Cl : List (List ℕ)) (f : ℕ → ℕ)
    (hbad : ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < Cp.length → nae Cp A c)
    (honto : ∀ c : ℕ, c < Cp.length →
      ∃ d : ℕ, d < Cl.length ∧ (Cp.getD c []).map (img f) = Cl.getD d [])
    (hdel : ∀ d : ℕ, d < Cl.length →
      ∃ A : ℕ → Bool, ∀ e : ℕ, e < Cl.length → e ≠ d → nae Cl A e) :
    ∀ d : ℕ, d < Cl.length →
      ∃ c : ℕ, c < Cp.length ∧ (Cp.getD c []).map (img f) = Cl.getD d [] := by
  intro d hd
  by_contra hnone
  obtain ⟨A, hA⟩ := hdel d hd
  apply hbad
  refine ⟨pull A f, ?_⟩
  intro c hc
  obtain ⟨e, he, himg⟩ := honto c hc
  have hed : e ≠ d := by
    intro heq
    apply hnone
    exact ⟨c, hc, by simpa only [heq] using himg⟩
  apply nae_pull_clause
  rw [himg]
  exact hA e he hed

private def maskValue (mask lit : ℕ) : Bool :=
  Nat.testBit mask (lit / 2) != (lit % 2 == 1)

private def minCheck (F : List (List ℕ)) (masks : List ℕ) : Bool :=
  (List.range F.length).all (fun c =>
    (List.range F.length).all (fun d =>
      decide (c = d) ||
        (List.range (F.getD d []).length).any (fun p =>
          (List.range (F.getD d []).length).any (fun q =>
            decide (maskValue (masks.getD c 0) ((F.getD d []).getD p 0) ≠
                    maskValue (masks.getD c 0) ((F.getD d []).getD q 0))))))

private theorem all_mem_true {α : Type} (f : α → Bool) :
    ∀ (xs : List α), xs.all f = true → ∀ x ∈ xs, f x = true := by
  intro xs
  induction xs with
  | nil => intro _ x hx; cases hx
  | cons a xs ih =>
      intro hall x hx
      change f a && xs.all f = true at hall
      obtain ⟨ha, ht⟩ := Bool.and_eq_true_iff.mp hall
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ha
      · exact ih ht x hx

private theorem any_mem_true {α : Type} (f : α → Bool) :
    ∀ (xs : List α), xs.any f = true → ∃ x ∈ xs, f x = true := by
  intro xs
  induction xs with
  | nil => intro h; cases h
  | cons a xs ih =>
      intro h
      change f a || xs.any f = true at h
      rcases Bool.or_eq_true_iff.mp h with ha | ht
      · exact ⟨a, List.Mem.head _, ha⟩
      · obtain ⟨x, hx, hfx⟩ := ih ht
        exact ⟨x, List.Mem.tail _ hx, hfx⟩

private theorem minCheck_sound (F : List (List ℕ)) (masks : List ℕ)
    (h : minCheck F masks = true) :
    ∀ c : ℕ, c < F.length →
      ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → nae F A d := by
  intro c hc
  refine ⟨fun v => Nat.testBit (masks.getD c 0) v, ?_⟩
  intro d hd hdc
  have hcB := all_mem_true _ _ h c (List.mem_range.mpr hc)
  have hdB := all_mem_true _ _ hcB d (List.mem_range.mpr hd)
  have hneq : c ≠ d := Ne.symm hdc
  have hneqB : decide (c = d) = false := by simp [hneq]
  simp only [hneqB, Bool.false_or] at hdB
  obtain ⟨p, hp, hpB⟩ := any_mem_true _ _ hdB
  obtain ⟨q, hq, hqB⟩ := any_mem_true _ _ hpB
  exact ⟨p, List.mem_range.mp hp, q, List.mem_range.mp hq, of_decide_eq_true hqB⟩

theorem two_extra_labels (r : Fin 35 → Fin 50) :
    ∃ v₁ v₂ : Fin 50, v₁ ≠ v₂ ∧
      (∀ x : Fin 35, r x ≠ v₁) ∧
      (∀ x : Fin 35, r x ≠ v₂) := by
  classical
  let s : Finset (Fin 50) := Finset.univ.image r
  have hcard : s.card ≤ 35 := by
    simpa [s] using
      (Finset.card_image_le (s := (Finset.univ : Finset (Fin 35))) (f := r))
  have htwo : 1 < (Finset.univ \ s).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s)]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := Finset.one_lt_card.mp htwo
  refine ⟨v₁, v₂, hne, ?_, ?_⟩
  · intro x heq
    have hmem : r x ∈ s := Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
    exact (Finset.mem_sdiff.mp hv₁).2 (heq ▸ hmem)
  · intro x heq
    have hmem : r x ∈ s := Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
    exact (Finset.mem_sdiff.mp hv₂).2 (heq ▸ hmem)

private def sourceRows : List (List ℕ) := L_lib_27765FoldCert.rows
private def deletionMasks : List ℕ := [2695932639, 2647803005, 2695932893, 2377256669, 2695952117, 2712725213, 2647802997, 4069778147, 11286142357, 4255407185, 4070023819, 2645707865, 2647868533, 2377255645, 2745410267, 2681357405, 3702807627, 2645707869, 3803031251, 12830835883, 2243046107, 15048255902, 7528282958, 2647802989, 2377145716, 2647802973, 2647807093, 2176350556, 2830163285, 9155181428, 3217507409, 4069909587, 2381450461, 2377141597, 229693045, 2729681619, 2783126235, 3721544813, 2377176693, 2728633043, 15585126814, 2729616091, 2242930397, 16547522954, 2713253236, 2681431153, 4203602515, 2346218868, 7830272330, 7006726878]

private theorem sourceDeletion : ∀ c : ℕ, c < sourceRows.length →
    ∃ A : ℕ → Bool, ∀ d : ℕ, d < sourceRows.length → d ≠ c → nae sourceRows A d := by
  exact minCheck_sound sourceRows deletionMasks (by decide)

private def sourceFlat (p : Fin 150) : Fin 35 :=
  ⟨((sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0) / 2, by fin_cases p <;> decide⟩
private def firstPos (x : Fin 35) : Fin 150 :=
  Fin.ofNat 150 (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 19, 23, 25, 27, 29, 31, 32, 38, 44, 46, 47, 49, 52, 57, 70, 74, 82, 89, 103] : List ℕ).getD x.val 0)
private theorem sourceFirst (x : Fin 35) : sourceFlat (firstPos x) = x := by
  fin_cases x <;> decide

private theorem sourceRows_injective :
    Function.Injective (fun d : Fin 50 => sourceRows.getD d.val []) := by decide

theorem tight_rows_length {Cp : List (List ℕ)}
    (hbound : Cp.length ≤ 50)
    (rowImage : Fin Cp.length → Fin 50)
    (hsurj : Function.Surjective rowImage) : Cp.length = 50 := by
  have hcard := Fintype.card_le_of_surjective rowImage hsurj
  simp only [Fintype.card_fin] at hcard
  omega


private theorem sourceRows_length : sourceRows.length = 50 := by decide
private theorem sourceRows_ternary (d : Fin 50) :
    (sourceRows.getD d.val []).length = 3 := by fin_cases d <;> decide

private theorem candidate_rows_permutation
    (Cp : List (List ℕ)) (f : ℕ → ℕ)
    (hbad : ¬ ∃ A : ℕ → Bool, ∀ c, c < Cp.length → nae Cp A c)
    (honto : ∀ c, c < Cp.length → ∃ d, d < sourceRows.length ∧
      (Cp.getD c []).map (img f) = sourceRows.getD d [])
    (hbound : Cp.length ≤ 50) :
    ∃ row : Fin Cp.length → Fin 50,
      Function.Bijective row ∧ Cp.length = 50 ∧
      ∀ c, (Cp.getD c.val []).map (img f) =
        sourceRows.getD (row c).val [] := by
  classical
  let im (c : Fin Cp.length) : List ℕ :=
    (Cp.getD c.val []).map (img f)
  let src (d : Fin 50) : List ℕ := sourceRows.getD d.val []
  have honto' : ∀ c : Fin Cp.length, ∃ d : Fin 50, im c = src d := by
    intro c
    obtain ⟨d, hd, heq⟩ := honto c.val c.isLt
    exact ⟨⟨d, by simpa only [sourceRows_length] using hd⟩, heq⟩
  have hcover' : ∀ d : Fin 50, ∃ c : Fin Cp.length, im c = src d := by
    intro d
    obtain ⟨c, hc, heq⟩ := must_cover Cp sourceRows f hbad honto
      sourceDeletion d.val (by simpa only [sourceRows_length] using d.isLt)
    exact ⟨⟨c, hc⟩, heq⟩
  let row (c : Fin Cp.length) : Fin 50 := Classical.choose (honto' c)
  have hrow (c : Fin Cp.length) : im c = src (row c) :=
    Classical.choose_spec (honto' c)
  have hsurj : Function.Surjective row := by
    intro d
    obtain ⟨c, hc⟩ := hcover' d
    refine ⟨c, ?_⟩
    apply sourceRows_injective
    exact (hrow c).symm.trans hc
  have hlen : Cp.length = 50 := tight_rows_length hbound row hsurj
  have hinj : Function.Injective row :=
    ((Fintype.bijective_iff_surjective_and_card row).2
      ⟨hsurj, by simp [hlen]⟩).1
  exact ⟨row, ⟨hinj, hsurj⟩, hlen, hrow⟩


private theorem occ_source_ternary (d : Fin 50) :
    (sourceRows.getD d.val []).length = 3 := by
  fin_cases d <;> decide

private theorem occ_source_var_bound (d : Fin 50) (k : Fin 3) :
    ((sourceRows.getD d.val []).getD k.val 0) / 2 < 35 := by
  fin_cases d <;> fin_cases k <;> decide

private theorem candidate_occurrences
    (Cp : List (List ℕ)) (f : ℕ → ℕ)
    (hsq : (∀ c, c < Cp.length → ∀ k, k < (Cp.getD c []).length →
                (Cp.getD c []).getD k 0 / 2 < Cp.length) ∧
           (∀ v, v < Cp.length → ∃ c, c < Cp.length ∧ ∃ k,
                k < (Cp.getD c []).length ∧ (Cp.getD c []).getD k 0 / 2 = v))
    (row : Fin Cp.length → Fin 50) (hbij : Function.Bijective row)
    (hlen : Cp.length = 50)
    (hrow : ∀ c, (Cp.getD c.val []).map (img f) =
              sourceRows.getD (row c).val []) :
    ∃ (copyFlat : Fin 150 → Fin 50) (base : Fin 50 → Fin 35)
      (rowInv : Fin 50 → Fin Cp.length) (candidateLit : Fin 150 → Nat),
      (∀ d, row (rowInv d) = d) ∧
      (∀ p, candidateLit p =
        (Cp.getD (rowInv ⟨p.val / 3, by omega⟩).val []).getD (p.val % 3) 0) ∧
      (∀ p, img f (candidateLit p) =
        (sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0) ∧
      (∀ p, (copyFlat p).val = candidateLit p / 2) ∧
      (∀ p, base (copyFlat p) = sourceFlat p) ∧
      (∀ v : Fin 50, ∃ p, copyFlat p = v) := by
  classical
  let rowInv (d : Fin 50) : Fin Cp.length := Classical.choose (hbij.2 d)
  have hrowInv (d : Fin 50) : row (rowInv d) = d :=
    Classical.choose_spec (hbij.2 d)
  have hinv (c : Fin Cp.length) : rowInv (row c) = c :=
    hbij.1 (hrowInv (row c))
  have hlength (c : Fin Cp.length) : (Cp.getD c.val []).length = 3 := by
    have h := congrArg List.length (hrow c)
    simpa only [List.length_map] using
      (h.trans (occ_source_ternary (row c)))
  have hrow_literal (c : Fin Cp.length) (k : ℕ)
      (hk : k < (Cp.getD c.val []).length) :
      img f ((Cp.getD c.val []).getD k 0) =
        (sourceRows.getD (row c).val []).getD k 0 := by
    have hm := getD_map (Cp.getD c.val []) f k hk
    have hr := congrArg (fun xs : List ℕ => xs.getD k 0) (hrow c)
    exact hm.symm.trans hr
  let orig (p : Fin 150) : Fin 50 := ⟨p.val / 3, by omega⟩
  let col (p : Fin 150) : Fin 3 := ⟨p.val % 3, by omega⟩
  let candidateLit (p : Fin 150) : ℕ :=
    (Cp.getD (rowInv (orig p)).val []).getD (col p).val 0
  have hcol (p : Fin 150) :
      (col p).val < (Cp.getD (rowInv (orig p)).val []).length := by
    rw [hlength (rowInv (orig p))]
    exact (col p).isLt
  have hsquare (p : Fin 150) : candidateLit p / 2 < 50 := by
    have h := hsq.1 (rowInv (orig p)).val (rowInv (orig p)).isLt
      (col p).val (hcol p)
    change candidateLit p / 2 < Cp.length at h
    rw [hlen] at h
    exact h
  let copyFlat (p : Fin 150) : Fin 50 :=
    ⟨candidateLit p / 2, hsquare p⟩
  have hbase_bound (v : Fin 50) : f v.val / 2 < 35 := by
    have hv : v.val < Cp.length := by omega
    obtain ⟨c, hc, k, hk, heq⟩ := hsq.2 v.val hv
    let cc : Fin Cp.length := ⟨c, hc⟩
    have hk3 : k < 3 := by
      rw [← hlength cc]
      exact hk
    have hsrc := occ_source_var_bound (row cc) ⟨k, hk3⟩
    have hlit := hrow_literal cc k hk
    have hquot : img f ((Cp.getD c []).getD k 0) / 2 =
        f (((Cp.getD c []).getD k 0) / 2) / 2 := by
      simp only [img]
      omega
    have hfv : f v.val / 2 =
        ((sourceRows.getD (row cc).val []).getD k 0) / 2 := by
      calc
        f v.val / 2 = f (((Cp.getD c []).getD k 0) / 2) / 2 := by rw [heq]
        _ = img f ((Cp.getD c []).getD k 0) / 2 := hquot.symm
        _ = ((sourceRows.getD (row cc).val []).getD k 0) / 2 :=
          congrArg (fun n : ℕ => n / 2) hlit
    calc
      f v.val / 2 = ((sourceRows.getD (row cc).val []).getD k 0) / 2 := hfv
      _ < 35 := hsrc
  let base (v : Fin 50) : Fin 35 := ⟨f v.val / 2, hbase_bound v⟩
  have hlookup (p : Fin 150) : img f (candidateLit p) =
      (sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0 := by
    have h := hrow_literal (rowInv (orig p)) (col p).val (hcol p)
    rw [hrowInv (orig p)] at h
    change img f (candidateLit p) =
      (sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0 at h
    exact h
  have hmap (p : Fin 150) : base (copyFlat p) = sourceFlat p := by
    apply Fin.ext
    change f (candidateLit p / 2) / 2 =
      ((sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0) / 2
    have hquot : img f (candidateLit p) / 2 =
        f (candidateLit p / 2) / 2 := by
      simp only [img]
      omega
    calc
      f (candidateLit p / 2) / 2 = img f (candidateLit p) / 2 := hquot.symm
      _ = ((sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0) / 2 :=
        congrArg (fun n : ℕ => n / 2) (hlookup p)
  have hused (v : Fin 50) : ∃ p : Fin 150, copyFlat p = v := by
    have hv : v.val < Cp.length := by omega
    obtain ⟨c, hc, k, hk, heq⟩ := hsq.2 v.val hv
    let cc : Fin Cp.length := ⟨c, hc⟩
    have hk3 : k < 3 := by
      rw [← hlength cc]
      exact hk
    let p : Fin 150 := ⟨3 * (row cc).val + k, by
      have hd := (row cc).isLt
      omega⟩
    have hpRow : orig p = row cc := by
      apply Fin.ext
      change (3 * (row cc).val + k) / 3 = (row cc).val
      omega
    have hpCol : (col p).val = k := by
      change (3 * (row cc).val + k) % 3 = k
      omega
    have hcp : rowInv (orig p) = cc := by
      rw [hpRow]
      exact hinv cc
    refine ⟨p, Fin.ext ?_⟩
    change (Cp.getD (rowInv (orig p)).val []).getD (col p).val 0 / 2 = v.val
    rw [hcp, hpCol]
    exact heq
  refine ⟨copyFlat, base, rowInv, candidateLit, hrowInv, ?_, hlookup, ?_, hmap, hused⟩
  · intro p
    rfl
  · intro p
    rfl

open L_lib_27765FoldCert

private def copySelected (R : List (List Nat)) (copy : Fin 150 → Fin 50)
    (x : Fin 35) (v : Fin 50) : List Nat :=
  ((occurrences R x.val).drop 1).filter (fun i =>
    decide (∃ p : Fin 150, p.val / 3 = i ∧ copy p = v))

private theorem copySelected_mem_choices
    (R : List (List Nat)) (copy : Fin 150 → Fin 50)
    (x : Fin 35) (v : Fin 50)
    (hocc : ∀ p, copy p = v → p.val / 3 ∈ occurrences R x.val)
    (hfirst : ∃ j tail, occurrences R x.val = j :: tail ∧
      ∀ p, copy p = v → p.val / 3 ≠ j)
    (hused : ∃ p, copy p = v) :
    (x.val, copySelected R copy x v) ∈ choices R 35 := by
  classical
  obtain ⟨p, hp⟩ := hused
  obtain ⟨j, tail, hhead, havoid⟩ := hfirst
  have hrow : p.val / 3 ∈ occurrences R x.val := hocc p hp
  have htail : p.val / 3 ∈ (occurrences R x.val).drop 1 := by
    rw [hhead] at hrow ⊢
    have hne : p.val / 3 ≠ j := havoid p hp
    have hin : p.val / 3 ∈ tail := by
      rcases List.mem_cons.mp hrow with heq | hin
      · exact False.elim (hne heq)
      · exact hin
    simpa using hin
  have hselected : p.val / 3 ∈ copySelected R copy x v := by
    change p.val / 3 ∈ ((occurrences R x.val).drop 1).filter (fun i =>
      decide (∃ q : Fin 150, q.val / 3 = i ∧ copy q = v))
    apply List.mem_filter.mpr
    refine ⟨htail, ?_⟩
    exact decide_eq_true ⟨p, rfl, hp⟩
  have hnonempty : copySelected R copy x v ≠ [] := by
    intro he
    simpa [he] using hselected
  have hbool : !(copySelected R copy x v).isEmpty = true := by
    cases h : copySelected R copy x v with
    | nil => exact False.elim (hnonempty h)
    | cons a tail => rfl
  have hsub : (copySelected R copy x v).Sublist
      ((occurrences R x.val).drop 1) := by
    exact List.filter_sublist
  have hinSublists : copySelected R copy x v ∈
      ((occurrences R x.val).drop 1).sublists :=
    List.mem_sublists.mpr hsub
  have hinFilter : copySelected R copy x v ∈
      (((occurrences R x.val).drop 1).sublists.filter
        (fun s => !s.isEmpty)) :=
    List.mem_filter.mpr ⟨hinSublists, hbool⟩
  have hinMap : (x.val, copySelected R copy x v) ∈
      (((occurrences R x.val).drop 1).sublists.filter
        (fun s => !s.isEmpty)).map (fun selected => (x.val, selected)) :=
    List.mem_map.mpr ⟨copySelected R copy x v, hinFilter, rfl⟩
  change (x.val, copySelected R copy x v) ∈
    (List.range 35).flatMap (fun y =>
      (((occurrences R y).drop 1).sublists.filter
        (fun s => !s.isEmpty)).map (fun selected => (y, selected)))
  exact List.mem_flatMap.mpr ⟨x.val, List.mem_range.mpr x.isLt, hinMap⟩

private theorem extraCopy_mem_choices
    (R : List (List Nat)) (source : Fin 150 → Fin 35)
    (copy : Fin 150 → Fin 50) (base : Fin 50 → Fin 35)
    (first : Fin 35 → Fin 150) (v : Fin 50)
    (hmap : ∀ p, base (copy p) = source p)
    (hfirstRow : ∃ tail,
      occurrences R (base v).val = (first (base v)).val / 3 :: tail)
    (hfirstUnique : ∀ x p, source p = x →
      p.val / 3 = (first x).val / 3 → p = first x)
    (hextra : ∀ x, copy (first x) ≠ v)
    (hseen : ∀ p, copy p = v →
      p.val / 3 ∈ occurrences R (base v).val)
    (hused : ∃ p, copy p = v) :
    ((base v).val, copySelected R copy (base v) v) ∈ choices R 35 := by
  obtain ⟨tail, hhead⟩ := hfirstRow
  apply copySelected_mem_choices R copy (base v) v hseen
    ⟨(first (base v)).val / 3, tail, hhead, ?_⟩ hused
  intro p hp hrow
  have hsource : source p = base v := by
    calc
      source p = base (copy p) := (hmap p).symm
      _ = base v := congrArg base hp
  have heq : p = first (base v) := hfirstUnique (base v) p hsource hrow
  exact hextra (base v) (heq ▸ hp)

private theorem copySelected_grid_test
    (R : List (List Nat)) (source : Fin 150 → Fin 35)
    (copy : Fin 150 → Fin 50) (base : Fin 50 → Fin 35)
    (first : Fin 35 → Fin 150) (v : Fin 50)
    (hmap : ∀ p, base (copy p) = source p)
    (hfirstSource : ∀ x, source (first x) = x)
    (hfirstRow : ∃ tail,
      occurrences R (base v).val = (first (base v)).val / 3 :: tail)
    (hrowUnique : ∀ x p q, source p = x → source q = x →
      p.val / 3 = q.val / 3 → p = q)
    (hextra : ∀ x, copy (first x) ≠ v)
    (hseen : ∀ p, copy p = v →
      p.val / 3 ∈ occurrences R (base v).val) (p : Fin 150) :
    ((copySelected R copy (base v) v).contains (p.val / 3) &&
      ((source p).val == (base v).val)) = decide (copy p = v) := by
  classical
  let x := base v
  let selected := copySelected R copy x v
  obtain ⟨tail, hhead⟩ := hfirstRow
  have hsource (q : Fin 150) (hq : copy q = v) : source q = x := by
    calc
      source q = base (copy q) := (hmap q).symm
      _ = x := congrArg base hq
  have hlater (q : Fin 150) (hq : copy q = v) :
      q.val / 3 ∈ (occurrences R x.val).drop 1 := by
    have hm : q.val / 3 ∈ occurrences R x.val := hseen q hq
    have hnotfirst : q.val / 3 ≠ (first x).val / 3 := by
      intro heq
      have hqeq : q = first x :=
        hrowUnique x q (first x) (hsource q hq) (hfirstSource x) heq
      exact hextra x (hqeq ▸ hq)
    rw [hhead] at hm ⊢
    rcases List.mem_cons.mp hm with heq | ht
    · exact False.elim (hnotfirst heq)
    · simpa using ht
  have hforward (q : Fin 150) :
      q.val / 3 ∈ selected → source q = x → copy q = v := by
    intro hselected hsame
    have htest := (List.mem_filter.mp hselected).2
    obtain ⟨r, hr, hcopy⟩ :
        ∃ r : Fin 150, r.val / 3 = q.val / 3 ∧ copy r = v :=
      of_decide_eq_true htest
    have heq : q = r := hrowUnique x q r hsame (hsource r hcopy) hr.symm
    simpa only [heq] using hcopy
  have hbackward (q : Fin 150) (hq : copy q = v) :
      q.val / 3 ∈ selected ∧ source q = x := by
    constructor
    · apply List.mem_filter.mpr
      refine ⟨hlater q hq, ?_⟩
      exact decide_eq_true ⟨q, rfl, hq⟩
    · exact hsource q hq
  change (selected.contains (p.val / 3) &&
    ((source p).val == x.val)) = decide (copy p = v)
  by_cases hp : copy p = v
  · obtain ⟨hm, hs⟩ := hbackward p hp
    have hb : selected.contains (p.val / 3) = true :=
      List.contains_iff_mem.mpr hm
    rw [hb]
    simp [hs, hp]
  · by_cases hs : source p = x
    · have hnotmem : p.val / 3 ∉ selected := by
        intro hm
        exact hp (hforward p hm hs)
      have hb : selected.contains (p.val / 3) = false := by
        cases h : selected.contains (p.val / 3) with
        | false => rfl
        | true => exact False.elim (hnotmem (List.contains_iff_mem.mp h))
      rw [hb]
      simp [hp]
    · have hne : (source p).val ≠ x.val := by
        intro heq
        exact hs (Fin.ext heq)
      have hb : ((source p).val == x.val) = false := by simp [hne]
      simp [hb, hp]

private theorem second_copySelected_grid_test
    (R₁ : List (List Nat)) (source : Fin 150 → Fin 35)
    (copy : Fin 150 → Fin 50) (base : Fin 50 → Fin 35)
    (first : Fin 35 → Fin 150) (v₁ v₂ : Fin 50)
    (hne : v₁ ≠ v₂)
    (hmap : ∀ p, base (copy p) = source p)
    (hfirstSource : ∀ x, source (first x) = x)
    (hfirstRow : ∃ tail,
      occurrences R₁ (base v₂).val = (first (base v₂)).val / 3 :: tail)
    (hrowUnique : ∀ x p q, source p = x → source q = x →
      p.val / 3 = q.val / 3 → p = q)
    (hextra : ∀ x, copy (first x) ≠ v₂)
    (hseen : ∀ p, copy p = v₂ →
      p.val / 3 ∈ occurrences R₁ (base v₂).val)
    (hR₁var : ∀ p,
      ((R₁.getD (p.val / 3) []).getD (p.val % 3) 0) / 2 =
        if copy p = v₁ then 35 else (source p).val)
    (p : Fin 150) :
    ((copySelected R₁ copy (base v₂) v₂).contains (p.val / 3) &&
      (((R₁.getD (p.val / 3) []).getD (p.val % 3) 0) / 2 ==
        (base v₂).val)) = decide (copy p = v₂) := by
  have hp := copySelected_grid_test R₁ source copy base first v₂
    hmap hfirstSource hfirstRow hrowUnique hextra hseen p
  rw [hR₁var p]
  by_cases h₁ : copy p = v₁
  · have h₂ : copy p ≠ v₂ := by
      intro heq
      exact hne (h₁.symm.trans heq)
    have h14 : 35 ≠ (base v₂).val := by
      have hb := (base v₂).isLt
      omega
    have h14b : (35 == (base v₂).val) = false := by simp [h14]
    simp only [if_pos h₁, h14b, Bool.and_false]
    simp [h₂]
  · simpa [h₁] using hp

private theorem occ_source_row_var_unique (d : Fin 50) (k l : Fin 3) :
    ((sourceRows.getD d.val []).getD k.val 0) / 2 =
      ((sourceRows.getD d.val []).getD l.val 0) / 2 → k = l := by
  fin_cases d <;> fin_cases k <;> fin_cases l <;> decide

private theorem occ_source_flat_row_unique (x : Fin 35) (p q : Fin 150)
    (hp : sourceFlat p = x) (hq : sourceFlat q = x)
    (hrow : p.val / 3 = q.val / 3) : p = q := by
  let d : Fin 50 := ⟨p.val / 3, by omega⟩
  let k : Fin 3 := ⟨p.val % 3, by omega⟩
  let l : Fin 3 := ⟨q.val % 3, by omega⟩
  have hv : (sourceFlat p).val = (sourceFlat q).val := by
    rw [hp, hq]
  change ((sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0) / 2 =
    ((sourceRows.getD (q.val / 3) []).getD (q.val % 3) 0) / 2 at hv
  rw [← hrow] at hv
  have hkl : k = l := occ_source_row_var_unique d k l hv
  have hmod : p.val % 3 = q.val % 3 := congrArg Fin.val hkl
  apply Fin.ext
  omega

private theorem occ_source_first_row (x : Fin 35) :
    ∃ tail, occurrences sourceRows x.val = (firstPos x).val / 3 :: tail := by
  refine ⟨(occurrences sourceRows x.val).drop 1, ?_⟩
  fin_cases x <;> decide

private theorem occ_source_row_seen (p : Fin 150) :
    p.val / 3 ∈ occurrences sourceRows (sourceFlat p).val := by
  fin_cases p <;> decide

private theorem occ_first_choice
    (copy : Fin 150 → Fin 50) (base : Fin 50 → Fin 35)
    (hmap : ∀ p, base (copy p) = sourceFlat p)
    (hused : ∀ v : Fin 50, ∃ p, copy p = v)
    (v : Fin 50) (hextra : ∀ x : Fin 35, copy (firstPos x) ≠ v) :
    ∃ selected : List Nat,
      ((base v).val, selected) ∈ choices sourceRows 35 ∧
      (∀ p : Fin 150,
        (selected.contains (p.val / 3) &&
          ((sourceFlat p).val == (base v).val)) = decide (copy p = v)) := by
  let selected := copySelected sourceRows copy (base v) v
  have hfirst := occ_source_first_row (base v)
  have hunique (x : Fin 35) (p : Fin 150)
      (hp : sourceFlat p = x)
      (hrow : p.val / 3 = (firstPos x).val / 3) : p = firstPos x :=
    occ_source_flat_row_unique x p (firstPos x) hp (sourceFirst x) hrow
  have hrowUnique (x : Fin 35) (p q : Fin 150)
      (hp : sourceFlat p = x) (hq : sourceFlat q = x)
      (hrow : p.val / 3 = q.val / 3) : p = q :=
    occ_source_flat_row_unique x p q hp hq hrow
  have hseen (p : Fin 150) (hp : copy p = v) :
      p.val / 3 ∈ occurrences sourceRows (base v).val := by
    have hsource : sourceFlat p = base v := by
      calc
        sourceFlat p = base (copy p) := (hmap p).symm
        _ = base v := congrArg base hp
    simpa only [hsource] using occ_source_row_seen p
  refine ⟨selected, ?_, ?_⟩
  · exact extraCopy_mem_choices sourceRows sourceFlat copy base firstPos v
      hmap hfirst hunique hextra hseen (hused v)
  · intro p
    exact copySelected_grid_test sourceRows sourceFlat copy base firstPos v
      hmap sourceFirst hfirst hrowUnique hextra hseen p

private theorem occ_any_of_getD (row : List Nat) (k x : Nat)
    (hk : k < row.length) (hcell : row.getD k 0 / 2 = x) :
    row.any (fun lit => lit / 2 == x) = true := by
  induction row generalizing k with
  | nil => simp at hk
  | cons a rest ih =>
    cases k with
    | zero =>
      have ha : a / 2 = x := by simpa using hcell
      simp [ha]
    | succ j =>
      have hj : j < rest.length := by simpa using hk
      have hrest : rest.getD j 0 / 2 = x := by simpa using hcell
      have hh := ih j hj hrest
      simpa [List.any, hh]

private theorem occ_grid_row_seen (R : List (List Nat)) (p : Fin 150)
    (x : Nat)
    (hthree : (R.getD (p.val / 3) []).length = 3)
    (hcell : ((R.getD (p.val / 3) []).getD (p.val % 3) 0) / 2 = x) :
    p.val / 3 ∈ occurrences R x := by
  have hk : p.val % 3 < (R.getD (p.val / 3) []).length := by
    rw [hthree]
    omega
  have hr : p.val / 3 < 50 := by omega
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hr,
    occ_any_of_getD (R.getD (p.val / 3) []) (p.val % 3) x hk hcell⟩

private theorem occ_second_row_seen
    (R₁ : List (List Nat)) (copy : Fin 150 → Fin 50)
    (base : Fin 50 → Fin 35) (v₁ v₂ : Fin 50) (hne : v₁ ≠ v₂)
    (hmap : ∀ p, base (copy p) = sourceFlat p)
    (hthree : ∀ d : Fin 50, (R₁.getD d.val []).length = 3)
    (hvar : ∀ p : Fin 150,
      ((R₁.getD (p.val / 3) []).getD (p.val % 3) 0) / 2 =
        if copy p = v₁ then 35 else (sourceFlat p).val)
    (p : Fin 150) (hp : copy p = v₂) :
    p.val / 3 ∈ occurrences R₁ (base v₂).val := by
  have hnot : copy p ≠ v₁ := by
    intro heq
    exact hne (heq.symm.trans hp)
  have hcell : ((R₁.getD (p.val / 3) []).getD (p.val % 3) 0) / 2 =
      (base v₂).val := by
    rw [hvar p]
    simp only [if_neg hnot]
    rw [← hmap p, hp]
  exact occ_grid_row_seen R₁ p (base v₂).val
    (hthree ⟨p.val / 3, by omega⟩) hcell

private theorem occ_second_choice_of_first_row
    (R₁ : List (List Nat)) (copy : Fin 150 → Fin 50)
    (base : Fin 50 → Fin 35) (v₁ v₂ : Fin 50) (hne : v₁ ≠ v₂)
    (hmap : ∀ p, base (copy p) = sourceFlat p)
    (hused : ∀ v : Fin 50, ∃ p, copy p = v)
    (hextra₂ : ∀ x : Fin 35, copy (firstPos x) ≠ v₂)
    (hthree : ∀ d : Fin 50, (R₁.getD d.val []).length = 3)
    (hvar : ∀ p : Fin 150,
      ((R₁.getD (p.val / 3) []).getD (p.val % 3) 0) / 2 =
        if copy p = v₁ then 35 else (sourceFlat p).val)
    (hfirstRow : ∃ tail,
      occurrences R₁ (base v₂).val =
        (firstPos (base v₂)).val / 3 :: tail) :
    ∃ selected₂ : List Nat,
      ((base v₂).val, selected₂) ∈ choices R₁ 35 ∧
      (∀ p : Fin 150,
        (selected₂.contains (p.val / 3) &&
          ((sourceFlat p).val == (base v₂).val)) = decide (copy p = v₂)) := by
  let selected₂ := copySelected R₁ copy (base v₂) v₂
  have hseen (p : Fin 150) (hp : copy p = v₂) :
      p.val / 3 ∈ occurrences R₁ (base v₂).val :=
    occ_second_row_seen R₁ copy base v₁ v₂ hne hmap hthree hvar p hp
  have hunique (x : Fin 35) (p : Fin 150)
      (hp : sourceFlat p = x)
      (hrow : p.val / 3 = (firstPos x).val / 3) : p = firstPos x :=
    occ_source_flat_row_unique x p (firstPos x) hp (sourceFirst x) hrow
  have hrowUnique (x : Fin 35) (p q : Fin 150)
      (hp : sourceFlat p = x) (hq : sourceFlat q = x)
      (hrow : p.val / 3 = q.val / 3) : p = q :=
    occ_source_flat_row_unique x p q hp hq hrow
  refine ⟨selected₂, ?_, ?_⟩
  · exact extraCopy_mem_choices R₁ sourceFlat copy base firstPos v₂
      hmap hfirstRow hunique hextra₂ hseen (hused v₂)
  · intro p
    exact copySelected_grid_test R₁ sourceFlat copy base firstPos v₂
      hmap sourceFirst hfirstRow hrowUnique hextra₂ hseen p

private theorem occ_selected_avoids_first
    (copy : Fin 150 → Fin 50) (base : Fin 50 → Fin 35)
    (v : Fin 50) (selected : List Nat)
    (hextra : ∀ x : Fin 35, copy (firstPos x) ≠ v)
    (hpred : ∀ p : Fin 150,
      (selected.contains (p.val / 3) &&
        ((sourceFlat p).val == (base v).val)) = decide (copy p = v)) :
    (firstPos (base v)).val / 3 ∉ selected := by
  have hfalse := hpred (firstPos (base v))
  have hb : selected.contains ((firstPos (base v)).val / 3) = false := by
    simpa [sourceFirst (base v), hextra (base v)] using hfalse
  intro hm
  have ht : selected.contains ((firstPos (base v)).val / 3) = true :=
    List.contains_iff_mem.mpr hm
  rw [hb] at ht
  cases ht

private theorem occ_cons_of_head {xs : List Nat} {j : Nat}
    (h : xs.head? = some j) : ∃ tail, xs = j :: tail := by
  cases xs with
  | nil => simp at h
  | cons a tail =>
    have ha : a = j := by simpa using h
    exact ⟨tail, by simp [ha]⟩

private theorem occ_second_first_row_from_head
    (R₁ : List (List Nat)) (base : Fin 50 → Fin 35) (v₂ : Fin 50)
    (hhead : (occurrences R₁ (base v₂).val).head? =
      some ((firstPos (base v₂)).val / 3)) :
    ∃ tail, occurrences R₁ (base v₂).val =
      (firstPos (base v₂)).val / 3 :: tail :=
  occ_cons_of_head hhead

set_option maxRecDepth 4096 in
theorem sourceFirst_unique :
    ∀ x : Fin 35, ∀ p : Fin 150,
      sourceFlat p = x →
      p.val / 3 = (firstPos x).val / 3 →
      p = firstPos x := by
  have uniqueAt : ∀ p : Fin 150,
      p.val / 3 = (firstPos (sourceFlat p)).val / 3 → p = firstPos (sourceFlat p) := by
    decide
  intro x p hp hrow
  subst x
  exact uniqueAt p hrow

theorem sourceOccurrences_head :
    ∀ x : Fin 35,
      (occurrences sourceRows x.val).head? = some ((firstPos x).val / 3) := by
  decide

private theorem old_literal_of_split (lit : ℕ) (x y : Fin 35) (move : Bool)
    (h : (if move && lit / 2 == y.val then 70 + lit % 2 else lit) / 2 = x.val) :
    lit / 2 = x.val := by
  cases hm : (move && lit / 2 == y.val) with
  | false => simpa [hm] using h
  | true =>
      have hx : x.val < 35 := x.isLt
      have hfresh : (70 + lit % 2) / 2 = 35 := by omega
      simp only [hm, ite_true, hfresh] at h
      omega

private theorem row_old_of_split (row : List ℕ) (x y : Fin 35) (move : Bool)
    (h : (row.map (fun lit =>
      if move && lit / 2 == y.val then 70 + lit % 2 else lit)).any
      (fun lit => lit / 2 == x.val) = true) :
    row.any (fun lit => lit / 2 == x.val) = true := by
  obtain ⟨mapped, hm, hx⟩ := List.any_eq_true.mp h
  obtain ⟨lit, hlit, heq⟩ := List.mem_map.mp hm
  have hnew : (if move && lit / 2 == y.val then 70 + lit % 2 else lit) / 2 =
      x.val := by
    rw [heq]
    simpa only [Nat.beq_eq_true_eq] using hx
  have hold := old_literal_of_split lit x y move hnew
  apply List.any_eq_true.mpr
  exact ⟨lit, hlit, by simpa only [Nat.beq_eq_true_eq] using hold⟩

private theorem row_keeps_old (row : List ℕ) (x y : Fin 35) (move : Bool)
    (hguard : move = false ∨ x ≠ y)
    (hrow : row.any (fun lit => lit / 2 == x.val) = true) :
    (row.map (fun lit =>
      if move && lit / 2 == y.val then 70 + lit % 2 else lit)).any
      (fun lit => lit / 2 == x.val) = true := by
  obtain ⟨lit, hlit, hx⟩ := List.any_eq_true.mp hrow
  have hvar : lit / 2 = x.val := by
    simpa only [Nat.beq_eq_true_eq] using hx
  have hnotmove : (move && lit / 2 == y.val) = false := by
    rcases hguard with hm | hxy
    · simp [hm]
    · have hxy' : x.val ≠ y.val := fun heq => hxy (Fin.ext heq)
      have : lit / 2 ≠ y.val := by omega
      simp [this]
  apply List.any_eq_true.mpr
  refine ⟨lit, List.mem_map.mpr ⟨lit, hlit, by simp [hnotmove]⟩, hx⟩

private theorem first_filter_stable (xs : List ℕ) (P Q : ℕ → Bool) (b : ℕ)
    (hhead : (xs.filter P).head? = some b)
    (hmono : ∀ i ∈ xs, Q i = true → P i = true)
    (hkeep : Q b = true) : (xs.filter Q).head? = some b := by
  have hfind : xs.find? P = some b := by simpa only [List.head?_filter] using hhead
  obtain ⟨_, as, bs, hsplit, hpre⟩ := List.find?_eq_some_iff_append.mp hfind
  rw [List.head?_filter]
  apply List.find?_eq_some_iff_append.mpr
  refine ⟨hkeep, as, bs, hsplit, ?_⟩
  intro i hi
  have hmem : i ∈ xs := by rw [hsplit]; simp [hi]
  cases hq : Q i with
  | false => simp [hq]
  | true =>
      have hp : P i = true := hmono i hmem hq
      have hn := hpre i hi
      simp [hp] at hn

private theorem source_split_row (v : ℕ) (selected : List ℕ) (i : Fin 50) :
    (splitRows sourceRows v 35 selected).getD i.val [] =
      (sourceRows.getD i.val []).map (fun lit =>
        if selected.contains i.val && lit / 2 == v then 70 + lit % 2 else lit) := by
  fin_cases i <;> rfl

theorem sourceOccurrences_head_after_split
    (x y : Fin 35) (selected : List ℕ)
    (hfirst : (firstPos y).val / 3 ∉ selected) :
    (occurrences (splitRows sourceRows y.val 35 selected) x.val).head? =
      some ((firstPos x).val / 3) := by
  have hselected : selected.contains ((firstPos y).val / 3) = false := by
    cases h : selected.contains ((firstPos y).val / 3) with
    | false => rfl
    | true =>
        exfalso
        exact hfirst (List.contains_iff_mem.mp h)
  let b : ℕ := (firstPos x).val / 3
  let P : ℕ → Bool := fun i => (sourceRows.getD i []).any (fun lit => lit / 2 == x.val)
  let Q : ℕ → Bool := fun i =>
    ((splitRows sourceRows y.val 35 selected).getD i []).any
      (fun lit => lit / 2 == x.val)
  have hsrc : ((List.range 50).filter P).head? = some b := by
    simpa only [occurrences, P, b] using sourceOccurrences_head x
  have hmono : ∀ i ∈ List.range 50, Q i = true → P i = true := by
    intro i hi hq
    let fi : Fin 50 := ⟨i, List.mem_range.mp hi⟩
    change ((splitRows sourceRows y.val 35 selected).getD i []).any
      (fun lit => lit / 2 == x.val) = true at hq
    rw [show i = fi.val from rfl, source_split_row y.val selected fi] at hq
    exact row_old_of_split (sourceRows.getD fi.val []) x y (selected.contains fi.val) hq
  have hsource_b : P b = true := by fin_cases x <;> decide
  have hguard : selected.contains b = false ∨ x ≠ y := by
    by_cases heq : x = y
    · left
      subst y
      simpa only [b] using hselected
    · exact Or.inr heq
  have hkeep : Q b = true := by
    have hb : b < 50 := by fin_cases x <;> decide
    let fi : Fin 50 := ⟨b, hb⟩
    change ((splitRows sourceRows y.val 35 selected).getD b []).any
      (fun lit => lit / 2 == x.val) = true
    rw [show b = fi.val from rfl, source_split_row y.val selected fi]
    exact row_keeps_old (sourceRows.getD fi.val []) x y (selected.contains fi.val)
      hguard hsource_b
  change ((List.range 50).filter Q).head? = some b
  exact first_filter_stable (List.range 50) P Q b hsrc hmono hkeep

private theorem choices_mono (R : List (List Nat)) {n m : Nat}
    (hnm : n ≤ m) : choices R n ⊆ choices R m := by
  intro pair hpair
  unfold choices at hpair ⊢
  obtain ⟨v, hv, hp⟩ := List.mem_flatMap.mp hpair
  apply List.mem_flatMap.mpr
  exact ⟨v, List.mem_range.mpr
    (lt_of_lt_of_le (List.mem_range.mp hv) hnm), hp⟩

private theorem splitRows_getD
    (R : List (List Nat)) (x fresh : Nat) (selected : List Nat)
    (d : Fin 50) (k : Fin 3)
    (hthree : (R.getD d.val []).length = 3) :
    ((L_lib_27765FoldCert.splitRows R x fresh selected).getD d.val []).getD
        k.val 0 =
      if selected.contains d.val &&
          (((R.getD d.val []).getD k.val 0) / 2 == x) then
        2 * fresh + ((R.getD d.val []).getD k.val 0) % 2
      else (R.getD d.val []).getD k.val 0 := by
  have hk : k.val < (R.getD d.val []).length := by
    rw [hthree]
    exact k.isLt
  let F (i : Nat) : List Nat :=
    (R.getD i []).map (fun lit =>
      if selected.contains i && lit / 2 == x then
        2 * fresh + lit % 2 else lit)
  have houter :
      (L_lib_27765FoldCert.splitRows R x fresh selected).getD d.val [] =
        F d.val := by
    have hm : d.val < ((List.range 50).map F).length := by
      simpa using d.isLt
    change ((List.range 50).map F).getD d.val [] = F d.val
    simp [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hm, F]
  rw [houter]
  let row := R.getD d.val []
  let g (lit : Nat) : Nat :=
    if selected.contains d.val && lit / 2 == x then
      2 * fresh + lit % 2 else lit
  have hinner : (row.map g).getD k.val 0 = g (row.getD k.val 0) := by
    have hm : k.val < (row.map g).length := by
      simpa only [List.length_map] using hk
    rw [List.getD_eq_getElem (row.map g) 0 hm,
      List.getD_eq_getElem row 0 hk]
    simp only [List.getElem_map]
  change (row.map g).getD k.val 0 = g (row.getD k.val 0)
  exact hinner

private theorem first_split_getD
    (copy : Fin 150 → Fin 50) (base : Fin 50 → Fin 35)
    (hmap : ∀ p, base (copy p) = sourceFlat p)
    (v : Fin 50) (selected : List Nat)
    (hpred : ∀ p : Fin 150,
      (selected.contains (p.val / 3) &&
        ((sourceFlat p).val == (base v).val)) = decide (copy p = v))
    (p : Fin 150) :
    ((L_lib_27765FoldCert.splitRows sourceRows (base v).val 35 selected).getD
        (p.val / 3) []).getD (p.val % 3) 0 =
      if copy p = v then
        2 * 35 + (sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0 % 2
      else (sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0 := by
  let d : Fin 50 := ⟨p.val / 3, by omega⟩
  let k : Fin 3 := ⟨p.val % 3, by omega⟩
  have hquot :
      ((sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0) / 2 =
        (sourceFlat p).val := rfl
  have hh := splitRows_getD sourceRows (base v).val 35 selected d k
    (occ_source_ternary d)
  change ((L_lib_27765FoldCert.splitRows sourceRows (base v).val 35 selected).getD
        (p.val / 3) []).getD (p.val % 3) 0 =
      (if selected.contains (p.val / 3) &&
          (((sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0) / 2 ==
            (base v).val) then
        2 * 35 + (sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0 % 2
      else (sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0) at hh
  rw [hquot, hpred p] at hh
  by_cases h : copy p = v <;> simpa [h] using hh

private theorem second_split_getD
    (copy : Fin 150 → Fin 50) (base : Fin 50 → Fin 35)
    (hmap : ∀ p, base (copy p) = sourceFlat p)
    (v₁ v₂ : Fin 50) (hne : v₁ ≠ v₂)
    (selected₁ selected₂ : List Nat)
    (hpred₁ : ∀ p : Fin 150,
      (selected₁.contains (p.val / 3) &&
        ((sourceFlat p).val == (base v₁).val)) = decide (copy p = v₁))
    (hpred₂ : ∀ p : Fin 150,
      (selected₂.contains (p.val / 3) &&
        ((sourceFlat p).val == (base v₂).val)) = decide (copy p = v₂))
    (p : Fin 150) :
    let R₁ := L_lib_27765FoldCert.splitRows sourceRows (base v₁).val 35 selected₁
    let R₂ := L_lib_27765FoldCert.splitRows R₁ (base v₂).val 36 selected₂
    (R₂.getD (p.val / 3) []).getD (p.val % 3) 0 =
      if copy p = v₂ then
        2 * 36 + (sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0 % 2
      else if copy p = v₁ then
        2 * 35 + (sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0 % 2
      else (sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0 := by
  let R₁ := L_lib_27765FoldCert.splitRows sourceRows (base v₁).val 35 selected₁
  let R₂ := L_lib_27765FoldCert.splitRows R₁ (base v₂).val 36 selected₂
  let sourceLit := (sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0
  let lit₁ := (R₁.getD (p.val / 3) []).getD (p.val % 3) 0
  have hf : lit₁ = if copy p = v₁ then 2 * 35 + sourceLit % 2 else sourceLit :=
    first_split_getD copy base hmap v₁ selected₁ hpred₁ p
  have hsource : sourceLit / 2 = (sourceFlat p).val := rfl
  have hquot : lit₁ / 2 = if copy p = v₁ then 35 else (sourceFlat p).val := by
    rw [hf]
    split_ifs <;> omega
  have hguard :
      (selected₂.contains (p.val / 3) && (lit₁ / 2 == (base v₂).val)) =
        decide (copy p = v₂) := by
    rw [hquot]
    by_cases h₁ : copy p = v₁
    · have h₂ : copy p ≠ v₂ := by
        intro e
        exact hne (h₁.symm.trans e)
      have hnNat : 35 ≠ (base v₂).val := by
        have hb := (base v₂).isLt
        omega
      have hn : (35 == (base v₂).val) = false := by simp [hnNat]
      simp [h₁, h₂, hn, hnNat, hne]
    · simpa [h₁] using hpred₂ p
  let d : Fin 50 := ⟨p.val / 3, by omega⟩
  let k : Fin 3 := ⟨p.val % 3, by omega⟩
  have hlen : (R₁.getD d.val []).length = 3 := by
    have heq : (R₁.getD d.val []).length =
        (sourceRows.getD d.val []).length := by
      simp [R₁, L_lib_27765FoldCert.splitRows,
        List.getD_eq_getElem?_getD]
    rw [heq]
    exact occ_source_ternary d
  have hs := splitRows_getD R₁ (base v₂).val 36 selected₂ d k hlen
  change (R₂.getD (p.val / 3) []).getD (p.val % 3) 0 =
    (if selected₂.contains (p.val / 3) && (lit₁ / 2 == (base v₂).val) then
      2 * 36 + lit₁ % 2 else lit₁) at hs
  rw [hguard] at hs
  change (R₂.getD (p.val / 3) []).getD (p.val % 3) 0 =
    (if copy p = v₂ then 2 * 36 + sourceLit % 2 else
      if copy p = v₁ then 2 * 35 + sourceLit % 2 else sourceLit)
  by_cases h₂ : copy p = v₂
  · have hp : lit₁ % 2 = sourceLit % 2 := by
      rw [hf]
      split_ifs <;> omega
    simp [h₂] at hs ⊢
    rw [hp] at hs
    exact hs
  · simp [h₂] at hs ⊢
    rw [hf] at hs
    exact hs

private def codeFirst (f : Nat → Nat) (v₁ : Fin 50) (u : Nat) : Nat :=
  if u = v₁.val then 35 else f u / 2

private def codeSecond (f : Nat → Nat) (v₁ v₂ : Fin 50) (u : Nat) : Nat :=
  if u = v₂.val then 36 else if u = v₁.val then 35 else f u / 2

private theorem signed_grid_first
    (f : Nat → Nat) (copy : Fin 150 → Fin 50)
    (base : Fin 50 → Fin 35) (candidateLit : Fin 150 → Nat)
    (v₁ : Fin 50) (selected : List Nat)
    (hmap : ∀ p, base (copy p) = sourceFlat p)
    (hlookup : ∀ p, img f (candidateLit p) =
      (sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0)
    (hcopy : ∀ p, (copy p).val = candidateLit p / 2)
    (hpred : ∀ p : Fin 150,
      (selected.contains (p.val / 3) &&
        ((sourceFlat p).val == (base v₁).val)) = decide (copy p = v₁))
    (p : Fin 150) :
    ((L_lib_27765FoldCert.splitRows sourceRows (base v₁).val 35 selected).getD
      (p.val / 3) []).getD (p.val % 3) 0 =
    2 * codeFirst f v₁ (candidateLit p / 2) + (img f (candidateLit p)) % 2 := by
  let l := candidateLit p
  let s := (sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0
  have hs : img f l = s := hlookup p
  have hq : f (l / 2) / 2 = s / 2 := by
    have hh : img f l / 2 = f (l / 2) / 2 := by simp only [img]; omega
    rw [hs] at hh
    exact hh.symm
  have hcode : codeFirst f v₁ (l / 2) =
      if copy p = v₁ then 35 else f (l / 2) / 2 := by
    have hv : l / 2 = (copy p).val := (hcopy p).symm
    rw [hv]
    by_cases h : copy p = v₁
    · simp [codeFirst, h, congrArg Fin.val h]
    · have hn : (copy p).val ≠ v₁.val := fun e => h (Fin.ext e)
      simp [codeFirst, h, hn]
  have hfirst := first_split_getD copy base hmap v₁ selected hpred p
  change ((L_lib_27765FoldCert.splitRows sourceRows (base v₁).val 35 selected).getD
      (p.val / 3) []).getD (p.val % 3) 0 =
    (if copy p = v₁ then 2 * 35 + s % 2 else s) at hfirst
  rw [hfirst, hs, hcode]
  split_ifs <;> omega

private theorem signed_grid_second
    (f : Nat → Nat) (copy : Fin 150 → Fin 50)
    (base : Fin 50 → Fin 35) (candidateLit : Fin 150 → Nat)
    (v₁ v₂ : Fin 50) (hne : v₁ ≠ v₂) (selected₁ selected₂ : List Nat)
    (hmap : ∀ p, base (copy p) = sourceFlat p)
    (hlookup : ∀ p, img f (candidateLit p) =
      (sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0)
    (hcopy : ∀ p, (copy p).val = candidateLit p / 2)
    (hpred₁ : ∀ p : Fin 150,
      (selected₁.contains (p.val / 3) &&
        ((sourceFlat p).val == (base v₁).val)) = decide (copy p = v₁))
    (hpred₂ : ∀ p : Fin 150,
      (selected₂.contains (p.val / 3) &&
        ((sourceFlat p).val == (base v₂).val)) = decide (copy p = v₂))
    (p : Fin 150) :
    let R₁ := L_lib_27765FoldCert.splitRows sourceRows (base v₁).val 35 selected₁
    let R₂ := L_lib_27765FoldCert.splitRows R₁ (base v₂).val 36 selected₂
    (R₂.getD (p.val / 3) []).getD (p.val % 3) 0 =
      2 * codeSecond f v₁ v₂ (candidateLit p / 2) +
        (img f (candidateLit p)) % 2 := by
  let l := candidateLit p
  let s := (sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0
  have hs : img f l = s := hlookup p
  have hq : f (l / 2) / 2 = s / 2 := by
    have hh : img f l / 2 = f (l / 2) / 2 := by simp only [img]; omega
    rw [hs] at hh
    exact hh.symm
  have hcode : codeSecond f v₁ v₂ (l / 2) =
      if copy p = v₂ then 36 else if copy p = v₁ then 35
        else f (l / 2) / 2 := by
    have hv : l / 2 = (copy p).val := (hcopy p).symm
    rw [hv]
    by_cases h₂ : copy p = v₂
    · have hval : (copy p).val = v₂.val := congrArg Fin.val h₂
      simp [codeSecond, h₂, hval]
    · have hn₂ : (copy p).val ≠ v₂.val := fun e => h₂ (Fin.ext e)
      by_cases h₁ : copy p = v₁
      · have hval : (copy p).val = v₁.val := congrArg Fin.val h₁
        have hvne : v₁.val ≠ v₂.val := fun e => hne (Fin.ext e)
        simp [codeSecond, h₂, hn₂, h₁, hval, hne, hvne]
      · have hn₁ : (copy p).val ≠ v₁.val := fun e => h₁ (Fin.ext e)
        simp [codeSecond, h₂, hn₂, h₁, hn₁]
  have hsecond := second_split_getD copy base hmap v₁ v₂ hne
    selected₁ selected₂ hpred₁ hpred₂ p
  change ((L_lib_27765FoldCert.splitRows
      (L_lib_27765FoldCert.splitRows sourceRows (base v₁).val 35 selected₁)
      (base v₂).val 36 selected₂).getD (p.val / 3) []).getD (p.val % 3) 0 =
    (if copy p = v₂ then 2 * 36 + s % 2 else
      if copy p = v₁ then 2 * 35 + s % 2 else s) at hsecond
  change ((L_lib_27765FoldCert.splitRows
      (L_lib_27765FoldCert.splitRows sourceRows (base v₁).val 35 selected₁)
      (base v₂).val 36 selected₂).getD (p.val / 3) []).getD (p.val % 3) 0 =
    2 * codeSecond f v₁ v₂ (l / 2) + (img f l) % 2
  rw [hsecond, hs, hcode]
  split_ifs <;> omega

private theorem grid_value_transport
    (Cp R : List (List Nat)) (f r : Nat → Nat) (B : Nat → Bool)
    (row : Fin Cp.length → Fin 50)
    (hgrid : ∀ (c : Fin Cp.length) (k : Fin 3),
      (R.getD (row c).val []).getD k.val 0 =
        2 * r (((Cp.getD c.val []).getD k.val 0) / 2) +
          (img f ((Cp.getD c.val []).getD k.val 0)) % 2) :
    ∀ (c : Fin Cp.length) (k : Fin 3),
      value (fun v => B (r v) != (f v % 2 == 1))
        ((Cp.getD c.val []).getD k.val 0) =
      value B ((R.getD (row c).val []).getD k.val 0) := by
  intro c k
  let l := (Cp.getD c.val []).getD k.val 0
  calc
    value (fun v => B (r v) != (f v % 2 == 1)) l =
        value B (2 * r (l / 2) + (img f l) % 2) := value_recode B f r l
    _ = value B ((R.getD (row c).val []).getD k.val 0) :=
        congrArg (value B) (hgrid c k).symm

private theorem nae_transport_rows
    (Cp R : List (List Nat)) (A B : Nat → Bool)
    (row : Fin Cp.length → Fin 50)
    (hRlen : R.length = 50)
    (hCp3 : ∀ c : Fin Cp.length, (Cp.getD c.val []).length = 3)
    (hR3 : ∀ d : Fin 50, (R.getD d.val []).length = 3)
    (hvalue : ∀ (c : Fin Cp.length) (k : Fin 3),
      value A ((Cp.getD c.val []).getD k.val 0) =
        value B ((R.getD (row c).val []).getD k.val 0))
    (hSat : ∀ d : Nat, d < R.length → nae R B d) :
    ∀ c : Nat, c < Cp.length → nae Cp A c := by
  intro c hc
  let cc : Fin Cp.length := ⟨c, hc⟩
  have hr : (row cc).val < R.length := by
    rw [hRlen]
    exact (row cc).isLt
  obtain ⟨p, hp, q, hq, hpq⟩ := hSat (row cc).val hr
  have hp3 : p < 3 := by simpa only [hR3 (row cc)] using hp
  have hq3 : q < 3 := by simpa only [hR3 (row cc)] using hq
  have hpCp : p < (Cp.getD c []).length := by
    change p < (Cp.getD cc.val []).length
    rw [hCp3 cc]
    exact hp3
  have hqCp : q < (Cp.getD c []).length := by
    change q < (Cp.getD cc.val []).length
    rw [hCp3 cc]
    exact hq3
  refine ⟨p, hpCp, q, hqCp, ?_⟩
  change value A ((Cp.getD c []).getD p 0) ≠
    value A ((Cp.getD c []).getD q 0)
  rw [hvalue cc ⟨p, hp3⟩, hvalue cc ⟨q, hq3⟩]
  exact hpq

private theorem splitRows_shape (R : List (List Nat)) (x fresh : Nat)
    (selected : List Nat)
    (hR3 : ∀ d : Fin 50, (R.getD d.val []).length = 3) :
    (L_lib_27765FoldCert.splitRows R x fresh selected).length = 50 ∧
      ∀ d : Fin 50,
        ((L_lib_27765FoldCert.splitRows R x fresh selected).getD d.val []).length =
          3 := by
  constructor
  · simp [L_lib_27765FoldCert.splitRows]
  · intro d
    simpa [L_lib_27765FoldCert.splitRows,
      List.getD_eq_getElem?_getD] using hR3 d

private theorem final_reduction_given_choices
    (Cp : List (List Nat)) (f : Nat → Nat)
    (hbad : ¬ ∃ A : Nat → Bool, ∀ c, c < Cp.length → nae Cp A c)
    (row : Fin Cp.length → Fin 50) (hbij : Function.Bijective row)
    (hCp3 : ∀ c : Fin Cp.length, (Cp.getD c.val []).length = 3)
    (copy : Fin 150 → Fin 50) (base : Fin 50 → Fin 35)
    (rowInv : Fin 50 → Fin Cp.length) (candidateLit : Fin 150 → Nat)
    (hrowInv : ∀ d, row (rowInv d) = d)
    (hcandidateLit : ∀ p, candidateLit p =
      (Cp.getD (rowInv ⟨p.val / 3, by omega⟩).val []).getD (p.val % 3) 0)
    (hlookup : ∀ p, img f (candidateLit p) =
      (sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0)
    (hcopy : ∀ p, (copy p).val = candidateLit p / 2)
    (hmap : ∀ p, base (copy p) = sourceFlat p)
    (hchoices₁ : ∀ v : Fin 50,
      (∀ x : Fin 35, copy (firstPos x) ≠ v) →
      ∃ selected₁ : List Nat,
        ((base v).val, selected₁) ∈
          L_lib_27765FoldCert.choices sourceRows 35 ∧
        (∀ p : Fin 150,
          (selected₁.contains (p.val / 3) &&
            ((sourceFlat p).val == (base v).val)) = decide (copy p = v)))
    (hchoices₂ : ∀ (v₁ v₂ : Fin 50), v₁ ≠ v₂ →
      (∀ x : Fin 35, copy (firstPos x) ≠ v₁) →
      (∀ x : Fin 35, copy (firstPos x) ≠ v₂) →
      ∀ selected₁ : List Nat,
        (∀ p : Fin 150,
          (selected₁.contains (p.val / 3) &&
            ((sourceFlat p).val == (base v₁).val)) = decide (copy p = v₁)) →
      let R₁ := L_lib_27765FoldCert.splitRows sourceRows
        (base v₁).val 35 selected₁
      ∃ selected₂ : List Nat,
        ((base v₂).val, selected₂) ∈
          L_lib_27765FoldCert.choices R₁ 36 ∧
        (∀ p : Fin 150,
          (selected₂.contains (p.val / 3) &&
            ((sourceFlat p).val == (base v₂).val)) = decide (copy p = v₂))) :
    False := by
  classical
  let r : Fin 35 → Fin 50 := fun x => copy (firstPos x)
  obtain ⟨v₁, v₂, hne, hextra₁, hextra₂⟩ := two_extra_labels r
  obtain ⟨selected₁, hchoice₁, hpred₁⟩ := hchoices₁ v₁ hextra₁
  let R₁ := L_lib_27765FoldCert.splitRows sourceRows
    (base v₁).val 35 selected₁
  have hshape₁ := splitRows_shape sourceRows (base v₁).val 35 selected₁
    occ_source_ternary
  have hrows : sourceRows = L_lib_27765FoldCert.rows := by decide
  have hchoice₁' : ((base v₁).val, selected₁) ∈
      L_lib_27765FoldCert.choices L_lib_27765FoldCert.rows 35 := by
    simpa only [← hrows] using hchoice₁
  have hcell (c : Fin Cp.length) (k : Fin 3) :
      ∃ p : Fin 150, p.val / 3 = (row c).val ∧
        p.val % 3 = k.val ∧
        candidateLit p = (Cp.getD c.val []).getD k.val 0 := by
    let p : Fin 150 := ⟨3 * (row c).val + k.val, by
      have h := (row c).isLt
      have hk := k.isLt
      omega⟩
    have hr : p.val / 3 = (row c).val := by
      change (3 * (row c).val + k.val) / 3 = (row c).val
      have hk := k.isLt
      omega
    have hk : p.val % 3 = k.val := by
      change (3 * (row c).val + k.val) % 3 = k.val
      have hk := k.isLt
      omega
    refine ⟨p, hr, hk, ?_⟩
    have hpFin : (⟨p.val / 3, by omega⟩ : Fin 50) = row c :=
      Fin.ext hr
    rw [hcandidateLit p, hpFin, hk]
    have hrowBack : rowInv (row c) = c := hbij.1 (hrowInv (row c))
    rw [hrowBack]
  have hmodel_transport (R : List (List Nat)) (code : Nat → Nat)
      (hshape : R.length = 50 ∧
        ∀ d : Fin 50, (R.getD d.val []).length = 3)
      (hgrid : ∀ p : Fin 150,
        (R.getD (p.val / 3) []).getD (p.val % 3) 0 =
          2 * code (candidateLit p / 2) + (img f (candidateLit p)) % 2)
      (mask : Nat) (hmask : L_lib_27765FoldCert.satRows R mask = true) :
      False := by
    let B : Nat → Bool := fun u => mask / 2 ^ u % 2 == 1
    let A : Nat → Bool := fun u => B (code u) != (f u % 2 == 1)
    have hvalue : ∀ (c : Fin Cp.length) (k : Fin 3),
        value A ((Cp.getD c.val []).getD k.val 0) =
          value B ((R.getD (row c).val []).getD k.val 0) := by
      intro c k
      obtain ⟨p, hpRow, hpCol, hpLit⟩ := hcell c k
      have hv := grid_value_transport Cp R f code B row (by
        intro c' k'
        obtain ⟨q, hqRow, hqCol, hqLit⟩ := hcell c' k'
        have heq := hgrid q
        rw [hqRow, hqCol, hqLit] at heq
        exact heq)
      exact hv c k
    have hSat : ∀ d : Nat, d < R.length → nae R B d := by
      have hs := L_lib_27765FoldCert.satRows_sound R mask (by
        intro d hd
        exact hshape.2 ⟨d, by simpa only [hshape.1] using hd⟩) hmask
      exact hs
    apply hbad
    exact ⟨A, nae_transport_rows Cp R A B row hshape.1 hCp3
      hshape.2 hvalue hSat⟩
  have hcover := L_lib_27765FoldCert.certificate_covers
    (base v₁).val selected₁ hchoice₁'
  rcases hcover with ⟨mask, hmask⟩ | hsecond
  · have hmask' : L_lib_27765FoldCert.satRows R₁ mask = true := by
      simpa only [R₁, ← hrows] using hmask
    apply hmodel_transport R₁ (codeFirst f v₁) hshape₁
      (signed_grid_first f copy base candidateLit v₁ selected₁
        hmap hlookup hcopy hpred₁) mask hmask'
  · obtain ⟨selected₂, hchoice₂, hpred₂⟩ :=
      hchoices₂ v₁ v₂ hne hextra₁ hextra₂ selected₁ hpred₁
    let R₂ := L_lib_27765FoldCert.splitRows R₁
      (base v₂).val 36 selected₂
    have hshape₂ := splitRows_shape R₁ (base v₂).val 36 selected₂
      hshape₁.2
    have hchoice₂' : ((base v₂).val, selected₂) ∈
        L_lib_27765FoldCert.choices
          (L_lib_27765FoldCert.splitRows L_lib_27765FoldCert.rows
            (base v₁).val 35 selected₁) 36 := by
      simpa only [R₁, ← hrows] using hchoice₂
    obtain ⟨mask, hmask⟩ := hsecond (base v₂).val selected₂ hchoice₂'
    have hmask' : L_lib_27765FoldCert.satRows R₂ mask = true := by
      simpa only [R₂, R₁, ← hrows] using hmask
    apply hmodel_transport R₂ (codeSecond f v₁ v₂) hshape₂
      (signed_grid_second f copy base candidateLit v₁ v₂ hne
        selected₁ selected₂ hmap hlookup hcopy hpred₁ hpred₂) mask hmask'

private theorem final_choices_first
    (copy : Fin 150 → Fin 50) (base : Fin 50 → Fin 35)
    (hmap : ∀ p, base (copy p) = sourceFlat p)
    (hused : ∀ v : Fin 50, ∃ p, copy p = v) :
    ∀ v : Fin 50,
      (∀ x : Fin 35, copy (firstPos x) ≠ v) →
      ∃ selected₁ : List Nat,
        ((base v).val, selected₁) ∈
          L_lib_27765FoldCert.choices sourceRows 35 ∧
        (∀ p : Fin 150,
          (selected₁.contains (p.val / 3) &&
            ((sourceFlat p).val == (base v).val)) = decide (copy p = v)) := by
  intro v hv
  exact occ_first_choice
    copy base hmap hused v hv

private theorem final_choices_second
    (copy : Fin 150 → Fin 50) (base : Fin 50 → Fin 35)
    (hmap : ∀ p, base (copy p) = sourceFlat p)
    (hused : ∀ v : Fin 50, ∃ p, copy p = v) :
    ∀ (v₁ v₂ : Fin 50), v₁ ≠ v₂ →
      (∀ x : Fin 35, copy (firstPos x) ≠ v₁) →
      (∀ x : Fin 35, copy (firstPos x) ≠ v₂) →
      ∀ selected₁ : List Nat,
        (∀ p : Fin 150,
          (selected₁.contains (p.val / 3) &&
            ((sourceFlat p).val == (base v₁).val)) = decide (copy p = v₁)) →
      let R₁ := L_lib_27765FoldCert.splitRows sourceRows
        (base v₁).val 35 selected₁
      ∃ selected₂ : List Nat,
        ((base v₂).val, selected₂) ∈
          L_lib_27765FoldCert.choices R₁ 36 ∧
        (∀ p : Fin 150,
          (selected₂.contains (p.val / 3) &&
            ((sourceFlat p).val == (base v₂).val)) = decide (copy p = v₂)) := by
  intro v₁ v₂ hne hextra₁ hextra₂ selected₁ hpred₁
  let R₁ := L_lib_27765FoldCert.splitRows sourceRows
    (base v₁).val 35 selected₁
  have hshape := splitRows_shape sourceRows (base v₁).val 35 selected₁
    occ_source_ternary
  have hvar (p : Fin 150) :
      ((R₁.getD (p.val / 3) []).getD (p.val % 3) 0) / 2 =
        if copy p = v₁ then 35 else (sourceFlat p).val := by
    have hf := first_split_getD copy base hmap v₁ selected₁ hpred₁ p
    change (R₁.getD (p.val / 3) []).getD (p.val % 3) 0 =
      (if copy p = v₁ then
        2 * 35 + (sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0 % 2
      else (sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0) at hf
    rw [hf]
    have hsource : ((sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0) / 2 =
        (sourceFlat p).val := rfl
    split_ifs <;> omega
  have havoid : (firstPos (base v₁)).val / 3 ∉ selected₁ :=
    occ_selected_avoids_first copy base v₁
      selected₁ hextra₁ hpred₁
  have hhead :
      (L_lib_27765FoldCert.occurrences R₁ (base v₂).val).head? =
        some ((firstPos (base v₂)).val / 3) := by
    simpa only [R₁] using sourceOccurrences_head_after_split
      (base v₂) (base v₁) selected₁ havoid
  have hfirstRow : ∃ tail,
      L_lib_27765FoldCert.occurrences R₁ (base v₂).val =
        (firstPos (base v₂)).val / 3 :: tail :=
    occ_second_first_row_from_head
      R₁ base v₂ hhead
  obtain ⟨selected₂, hchoice14, hpred₂⟩ :=
    occ_second_choice_of_first_row
      R₁ copy base v₁ v₂ hne hmap hused hextra₂ hshape.2 hvar
      hfirstRow
  refine ⟨selected₂, ?_, hpred₂⟩
  exact choices_mono R₁
    (show 35 ≤ 36 by omega) hchoice14

private theorem final_reduction_from_occurrences
    (Cp : List (List Nat)) (f : Nat → Nat)
    (hbad : ¬ ∃ A : Nat → Bool, ∀ c, c < Cp.length → nae Cp A c)
    (row : Fin Cp.length → Fin 50) (hbij : Function.Bijective row)
    (hCp3 : ∀ c : Fin Cp.length, (Cp.getD c.val []).length = 3)
    (copy : Fin 150 → Fin 50) (base : Fin 50 → Fin 35)
    (rowInv : Fin 50 → Fin Cp.length) (candidateLit : Fin 150 → Nat)
    (hrowInv : ∀ d, row (rowInv d) = d)
    (hcandidateLit : ∀ p, candidateLit p =
      (Cp.getD (rowInv ⟨p.val / 3, by omega⟩).val []).getD (p.val % 3) 0)
    (hlookup : ∀ p, img f (candidateLit p) =
      (sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0)
    (hcopy : ∀ p, (copy p).val = candidateLit p / 2)
    (hmap : ∀ p, base (copy p) = sourceFlat p)
    (hused : ∀ v : Fin 50, ∃ p, copy p = v) : False := by
  exact final_reduction_given_choices Cp f hbad row hbij hCp3
    copy base rowInv candidateLit hrowInv hcandidateLit hlookup hcopy hmap
    (final_choices_first copy base hmap hused)
    (final_choices_second copy base hmap hused)

private theorem internal_refute : ¬ (
∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 20, 22], [24, 26, 0], [28, 6, 30], [24, 32, 6], [28, 18, 34], [28, 36, 14], [38, 34, 40], [28, 42, 44], [4, 26, 36], [4, 32, 46], [2, 20, 16], [2, 30, 48], [4, 50, 52], [2, 54, 40], [4, 56, 42], [0, 42, 38], [58, 6, 54], [26, 22, 52], [58, 52, 38], [8, 14, 56], [8, 60, 16], [10, 22, 62], [10, 50, 42], [8, 34, 24], [10, 64, 0], [14, 60, 48], [12, 18, 66], [12, 36, 44], [14, 54, 24], [16, 56, 18], [16, 48, 0], [62, 68, 66], [40, 32, 42], [62, 18, 44], [60, 34, 4], [62, 52, 30], [40, 48, 36], [40, 64, 58], [32, 22, 28], [44, 30, 22], [68, 46, 30], [22, 50, 0], [20, 34, 26], [30, 54, 26], [36, 42, 34], [50, 64, 46], [48, 64, 62]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
  let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
    ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 50
) := by
  intro h
  obtain ⟨Cp, f, hfold, hbound⟩ := h sourceRows rfl
  obtain ⟨hsq, hbad, _hminl, honto⟩ := hfold
  have hsq' :
      (∀ c : Nat, c < Cp.length → ∀ k : Nat,
        k < (Cp.getD c []).length →
          (Cp.getD c []).getD k 0 / 2 < Cp.length) ∧
      (∀ v : Nat, v < Cp.length → ∃ c : Nat, c < Cp.length ∧
        ∃ k : Nat, k < (Cp.getD c []).length ∧
          (Cp.getD c []).getD k 0 / 2 = v) := hsq
  have hbad' : ¬ ∃ A : Nat → Bool,
      ∀ c : Nat, c < Cp.length → nae Cp A c := hbad
  have honto' : ∀ c : Nat, c < Cp.length →
      ∃ d : Nat, d < sourceRows.length ∧
        (Cp.getD c []).map (img f) = sourceRows.getD d [] := honto
  obtain ⟨row, hbij, hlen, hrow⟩ :=
    candidate_rows_permutation Cp f hbad' honto' hbound
  have hCp3 (c : Fin Cp.length) :
      (Cp.getD c.val []).length = 3 := by
    have hh := congrArg List.length (hrow c)
    simpa only [List.length_map] using
      (hh.trans (occ_source_ternary (row c)))
  obtain ⟨copy, base, rowInv, candidateLit, hrowInv, hcand,
    hlookup, hcopy, hmap, hused⟩ :=
    candidate_occurrences Cp f hsq' row hbij hlen hrow
  exact final_reduction_from_occurrences Cp f hbad' row hbij hCp3
    copy base rowInv candidateLit hrowInv hcand hlookup hcopy hmap hused

end L_lib_27765FoldKernel
end PEqualNP.Outside.L_lib_27765_aux

theorem PEqualNP.Outside.L_lib_27765 : ¬ (
∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 20, 22], [24, 26, 0], [28, 6, 30], [24, 32, 6], [28, 18, 34], [28, 36, 14], [38, 34, 40], [28, 42, 44], [4, 26, 36], [4, 32, 46], [2, 20, 16], [2, 30, 48], [4, 50, 52], [2, 54, 40], [4, 56, 42], [0, 42, 38], [58, 6, 54], [26, 22, 52], [58, 52, 38], [8, 14, 56], [8, 60, 16], [10, 22, 62], [10, 50, 42], [8, 34, 24], [10, 64, 0], [14, 60, 48], [12, 18, 66], [12, 36, 44], [14, 54, 24], [16, 56, 18], [16, 48, 0], [62, 68, 66], [40, 32, 42], [62, 18, 44], [60, 34, 4], [62, 52, 30], [40, 48, 36], [40, 64, 58], [32, 22, 28], [44, 30, 22], [68, 46, 30], [22, 50, 0], [20, 34, 26], [30, 54, 26], [36, 42, 34], [50, 64, 46], [48, 64, 62]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
  let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
    ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 50
) := PEqualNP.Outside.L_lib_27765_aux.L_lib_27765FoldKernel.internal_refute
