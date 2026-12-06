import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Function.Iterate

namespace PEqualNP.Outside.L_lib_28963

def base : List (List ℕ) := [[5, 6], [2, 3], [3, 7], [4, 8], [0, 9], [1, 2, 6], [1, 2], [3, 4], [0, 4], [0, 1]]

def Extends (M : List (List ℕ)) : Prop :=
  ∀ vertex : ℕ, vertex < 10 → ∀ target ∈ base.getD vertex [], target ∈ M.getD vertex []

def Hit (M : List (List ℕ)) (vertex : ℕ) (targets : List ℕ) : Prop :=
  ∃ target ∈ targets, target ∈ M.getD vertex []

def Result (M : List (List ℕ)) : Prop :=
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 6 ∧
    (∀ index : ℕ, p (index + 1) ∈ M.getD (p index) [] ∧
      q (index + 1) ∈ M.getD (q index) []) ∧
    (∀ first second : ℕ, p first ≠ q second)

theorem hit_of_card (M : List (List ℕ)) (vertex : ℕ) (targets : List ℕ)
    (other : Finset ℕ) (hcard : 3 ≤ (M.getD vertex []).toFinset.card)
    (hother : other.card ≤ 2)
    (hcover : ∀ target ∈ M.getD vertex [], target ∈ targets ∨ target ∈ other) :
    Hit M vertex targets := by
  by_contra hnone
  have hsubset : (M.getD vertex []).toFinset ⊆ other := by
    intro target htarget
    have hmem := List.mem_toFinset.mp htarget
    rcases hcover target hmem with hleft | hright
    · exact False.elim (hnone ⟨target, hleft, hmem⟩)
    · exact hright
  have hsmall := (Finset.card_le_card hsubset).trans hother
  omega

theorem row (M : List (List ℕ)) (mask vertex : ℕ) (targets : List ℕ)
    (hvalid : ∀ target ∈ targets, target < 10 ∧
      mask.testBit target = mask.testBit vertex)
    (hhit : Hit M vertex targets) :
    ∃ target : Fin 10, target.val ∈ M.getD vertex [] ∧
      mask.testBit target.val = mask.testBit vertex := by
  obtain ⟨target, htarget, hmem⟩ := hhit
  exact ⟨⟨target, (hvalid target htarget).1⟩, hmem, (hvalid target htarget).2⟩

theorem walks (M : List (List ℕ)) (colour : Fin 10 → Bool)
    (hdifferent : colour 4 ≠ colour 6)
    (hnext : ∀ vertex : Fin 10, ∃ target : Fin 10,
      target.val ∈ M.getD vertex.val [] ∧ colour target = colour vertex) :
    Result M := by
  classical
  let next : Fin 10 → Fin 10 := fun vertex => Classical.choose (hnext vertex)
  have hmem (vertex : Fin 10) : (next vertex).val ∈ M.getD vertex.val [] :=
    (Classical.choose_spec (hnext vertex)).1
  have hcolour (vertex : Fin 10) : colour (next vertex) = colour vertex :=
    (Classical.choose_spec (hnext vertex)).2
  have hinvariant (count : ℕ) (vertex : Fin 10) :
      colour (next^[count] vertex) = colour vertex := by
    induction count with
    | zero => rfl
    | succ count inductionHypothesis =>
      rw [Function.iterate_succ_apply', hcolour, inductionHypothesis]
  refine ⟨fun index => (next^[index] 4).val,
    fun index => (next^[index] 6).val, rfl, rfl, ?_, ?_⟩
  · intro index
    simpa only [Function.iterate_succ_apply'] using
      And.intro (hmem (next^[index] 4)) (hmem (next^[index] 6))
  · intro first second hequal
    apply hdifferent
    exact (hinvariant first 4).symm.trans
      ((congrArg colour (Fin.ext hequal)).trans (hinvariant second 6))


theorem colour17 (M : List (List ℕ)) (hbase : Extends M)
    (h0 : Hit M 0 [4])
    (h8 : Hit M 8 [1, 2, 3, 5, 6, 7, 9])
    : Result M := by
  apply walks M (fun vertex => (17 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact row M 17 0 [4] (by decide) h0
  · exact ⟨2, hbase 1 (by decide) 2 (by decide), by decide⟩
  · exact ⟨3, hbase 2 (by decide) 3 (by decide), by decide⟩
  · exact ⟨8, hbase 3 (by decide) 8 (by decide), by decide⟩
  · exact ⟨0, hbase 4 (by decide) 0 (by decide), by decide⟩
  · exact ⟨1, hbase 5 (by decide) 1 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact row M 17 8 [1, 2, 3, 5, 6, 7, 9] (by decide) h8
  · exact ⟨1, hbase 9 (by decide) 1 (by decide), by decide⟩

theorem colour19 (M : List (List ℕ)) (hbase : Extends M)
    (h0 : Hit M 0 [1, 4])
    (h1 : Hit M 1 [0, 4])
    (h8 : Hit M 8 [2, 3, 5, 6, 7, 9])
    (h9 : Hit M 9 [2, 3, 5, 6, 7, 8])
    : Result M := by
  apply walks M (fun vertex => (19 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact row M 19 0 [1, 4] (by decide) h0
  · exact row M 19 1 [0, 4] (by decide) h1
  · exact ⟨3, hbase 2 (by decide) 3 (by decide), by decide⟩
  · exact ⟨8, hbase 3 (by decide) 8 (by decide), by decide⟩
  · exact ⟨0, hbase 4 (by decide) 0 (by decide), by decide⟩
  · exact ⟨2, hbase 5 (by decide) 2 (by decide), by decide⟩
  · exact ⟨2, hbase 6 (by decide) 2 (by decide), by decide⟩
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact row M 19 8 [2, 3, 5, 6, 7, 9] (by decide) h8
  · exact row M 19 9 [2, 3, 5, 6, 7, 8] (by decide) h9

theorem colour20 (M : List (List ℕ)) (hbase : Extends M)
    (h2 : Hit M 2 [4])
    (h4 : Hit M 4 [2])
    : Result M := by
  apply walks M (fun vertex => (20 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨5, hbase 0 (by decide) 5 (by decide), by decide⟩
  · exact ⟨3, hbase 1 (by decide) 3 (by decide), by decide⟩
  · exact row M 20 2 [4] (by decide) h2
  · exact ⟨8, hbase 3 (by decide) 8 (by decide), by decide⟩
  · exact row M 20 4 [2] (by decide) h4
  · exact ⟨1, hbase 5 (by decide) 1 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact ⟨0, hbase 9 (by decide) 0 (by decide), by decide⟩

theorem colour21 (M : List (List ℕ)) (hbase : Extends M)
    (h0 : Hit M 0 [2, 4])
    (h2 : Hit M 2 [0, 4])
    (h8 : Hit M 8 [1, 3, 5, 6, 7, 9])
    : Result M := by
  apply walks M (fun vertex => (21 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact row M 21 0 [2, 4] (by decide) h0
  · exact ⟨3, hbase 1 (by decide) 3 (by decide), by decide⟩
  · exact row M 21 2 [0, 4] (by decide) h2
  · exact ⟨8, hbase 3 (by decide) 8 (by decide), by decide⟩
  · exact ⟨0, hbase 4 (by decide) 0 (by decide), by decide⟩
  · exact ⟨1, hbase 5 (by decide) 1 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact row M 21 8 [1, 3, 5, 6, 7, 9] (by decide) h8
  · exact ⟨1, hbase 9 (by decide) 1 (by decide), by decide⟩

theorem colour23 (M : List (List ℕ)) (hbase : Extends M)
    (h0 : Hit M 0 [1, 2, 4])
    (h2 : Hit M 2 [0, 1, 4])
    (h6 : Hit M 6 [3, 5, 7, 8, 9])
    (h8 : Hit M 8 [3, 5, 6, 7, 9])
    (h9 : Hit M 9 [3, 5, 6, 7, 8])
    : Result M := by
  apply walks M (fun vertex => (23 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact row M 23 0 [1, 2, 4] (by decide) h0
  · exact ⟨2, hbase 1 (by decide) 2 (by decide), by decide⟩
  · exact row M 23 2 [0, 1, 4] (by decide) h2
  · exact ⟨8, hbase 3 (by decide) 8 (by decide), by decide⟩
  · exact ⟨0, hbase 4 (by decide) 0 (by decide), by decide⟩
  · exact ⟨6, hbase 5 (by decide) 6 (by decide), by decide⟩
  · exact row M 23 6 [3, 5, 7, 8, 9] (by decide) h6
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact row M 23 8 [3, 5, 6, 7, 9] (by decide) h8
  · exact row M 23 9 [3, 5, 6, 7, 8] (by decide) h9

theorem colour24 (M : List (List ℕ)) (hbase : Extends M)
    (h4 : Hit M 4 [3])
    (h7 : Hit M 7 [0, 1, 2, 5, 6, 8, 9])
    : Result M := by
  apply walks M (fun vertex => (24 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨5, hbase 0 (by decide) 5 (by decide), by decide⟩
  · exact ⟨2, hbase 1 (by decide) 2 (by decide), by decide⟩
  · exact ⟨7, hbase 2 (by decide) 7 (by decide), by decide⟩
  · exact ⟨4, hbase 3 (by decide) 4 (by decide), by decide⟩
  · exact row M 24 4 [3] (by decide) h4
  · exact ⟨1, hbase 5 (by decide) 1 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact row M 24 7 [0, 1, 2, 5, 6, 8, 9] (by decide) h7
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact ⟨0, hbase 9 (by decide) 0 (by decide), by decide⟩

theorem colour26 (M : List (List ℕ)) (hbase : Extends M)
    (h4 : Hit M 4 [1, 3])
    (h7 : Hit M 7 [0, 2, 5, 6, 8, 9])
    : Result M := by
  apply walks M (fun vertex => (26 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨5, hbase 0 (by decide) 5 (by decide), by decide⟩
  · exact ⟨3, hbase 1 (by decide) 3 (by decide), by decide⟩
  · exact ⟨7, hbase 2 (by decide) 7 (by decide), by decide⟩
  · exact ⟨4, hbase 3 (by decide) 4 (by decide), by decide⟩
  · exact row M 26 4 [1, 3] (by decide) h4
  · exact ⟨2, hbase 5 (by decide) 2 (by decide), by decide⟩
  · exact ⟨2, hbase 6 (by decide) 2 (by decide), by decide⟩
  · exact row M 26 7 [0, 2, 5, 6, 8, 9] (by decide) h7
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact ⟨0, hbase 9 (by decide) 0 (by decide), by decide⟩

theorem colour51 (M : List (List ℕ)) (hbase : Extends M)
    (h1 : Hit M 1 [0, 4, 5])
    (h8 : Hit M 8 [2, 3, 6, 7, 9])
    (h9 : Hit M 9 [2, 3, 6, 7, 8])
    : Result M := by
  apply walks M (fun vertex => (51 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨5, hbase 0 (by decide) 5 (by decide), by decide⟩
  · exact row M 51 1 [0, 4, 5] (by decide) h1
  · exact ⟨3, hbase 2 (by decide) 3 (by decide), by decide⟩
  · exact ⟨8, hbase 3 (by decide) 8 (by decide), by decide⟩
  · exact ⟨0, hbase 4 (by decide) 0 (by decide), by decide⟩
  · exact ⟨1, hbase 5 (by decide) 1 (by decide), by decide⟩
  · exact ⟨2, hbase 6 (by decide) 2 (by decide), by decide⟩
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact row M 51 8 [2, 3, 6, 7, 9] (by decide) h8
  · exact row M 51 9 [2, 3, 6, 7, 8] (by decide) h9

theorem colour52 (M : List (List ℕ)) (hbase : Extends M)
    (h2 : Hit M 2 [4, 5])
    (h4 : Hit M 4 [2, 5])
    : Result M := by
  apply walks M (fun vertex => (52 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨6, hbase 0 (by decide) 6 (by decide), by decide⟩
  · exact ⟨3, hbase 1 (by decide) 3 (by decide), by decide⟩
  · exact row M 52 2 [4, 5] (by decide) h2
  · exact ⟨8, hbase 3 (by decide) 8 (by decide), by decide⟩
  · exact row M 52 4 [2, 5] (by decide) h4
  · exact ⟨2, hbase 5 (by decide) 2 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact ⟨0, hbase 9 (by decide) 0 (by decide), by decide⟩

theorem colour53 (M : List (List ℕ)) (hbase : Extends M)
    (h2 : Hit M 2 [0, 4, 5])
    (h8 : Hit M 8 [1, 3, 6, 7, 9])
    : Result M := by
  apply walks M (fun vertex => (53 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨5, hbase 0 (by decide) 5 (by decide), by decide⟩
  · exact ⟨3, hbase 1 (by decide) 3 (by decide), by decide⟩
  · exact row M 53 2 [0, 4, 5] (by decide) h2
  · exact ⟨8, hbase 3 (by decide) 8 (by decide), by decide⟩
  · exact ⟨0, hbase 4 (by decide) 0 (by decide), by decide⟩
  · exact ⟨2, hbase 5 (by decide) 2 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact row M 53 8 [1, 3, 6, 7, 9] (by decide) h8
  · exact ⟨1, hbase 9 (by decide) 1 (by decide), by decide⟩

theorem colour144 (M : List (List ℕ)) (hbase : Extends M)
    (h4 : Hit M 4 [7])
    : Result M := by
  apply walks M (fun vertex => (144 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨5, hbase 0 (by decide) 5 (by decide), by decide⟩
  · exact ⟨2, hbase 1 (by decide) 2 (by decide), by decide⟩
  · exact ⟨3, hbase 2 (by decide) 3 (by decide), by decide⟩
  · exact ⟨8, hbase 3 (by decide) 8 (by decide), by decide⟩
  · exact row M 144 4 [7] (by decide) h4
  · exact ⟨1, hbase 5 (by decide) 1 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact ⟨4, hbase 7 (by decide) 4 (by decide), by decide⟩
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact ⟨0, hbase 9 (by decide) 0 (by decide), by decide⟩

theorem colour145 (M : List (List ℕ)) (hbase : Extends M)
    (h0 : Hit M 0 [4, 7])
    (h8 : Hit M 8 [1, 2, 3, 5, 6, 9])
    : Result M := by
  apply walks M (fun vertex => (145 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact row M 145 0 [4, 7] (by decide) h0
  · exact ⟨2, hbase 1 (by decide) 2 (by decide), by decide⟩
  · exact ⟨3, hbase 2 (by decide) 3 (by decide), by decide⟩
  · exact ⟨8, hbase 3 (by decide) 8 (by decide), by decide⟩
  · exact ⟨0, hbase 4 (by decide) 0 (by decide), by decide⟩
  · exact ⟨1, hbase 5 (by decide) 1 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact ⟨4, hbase 7 (by decide) 4 (by decide), by decide⟩
  · exact row M 145 8 [1, 2, 3, 5, 6, 9] (by decide) h8
  · exact ⟨1, hbase 9 (by decide) 1 (by decide), by decide⟩

theorem colour148 (M : List (List ℕ)) (hbase : Extends M)
    (h4 : Hit M 4 [2, 7])
    : Result M := by
  apply walks M (fun vertex => (148 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨5, hbase 0 (by decide) 5 (by decide), by decide⟩
  · exact ⟨3, hbase 1 (by decide) 3 (by decide), by decide⟩
  · exact ⟨7, hbase 2 (by decide) 7 (by decide), by decide⟩
  · exact ⟨8, hbase 3 (by decide) 8 (by decide), by decide⟩
  · exact row M 148 4 [2, 7] (by decide) h4
  · exact ⟨1, hbase 5 (by decide) 1 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact ⟨4, hbase 7 (by decide) 4 (by decide), by decide⟩
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact ⟨0, hbase 9 (by decide) 0 (by decide), by decide⟩

theorem colour149 (M : List (List ℕ)) (hbase : Extends M)
    (h0 : Hit M 0 [2, 4, 7])
    (h8 : Hit M 8 [1, 3, 5, 6, 9])
    : Result M := by
  apply walks M (fun vertex => (149 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact row M 149 0 [2, 4, 7] (by decide) h0
  · exact ⟨3, hbase 1 (by decide) 3 (by decide), by decide⟩
  · exact ⟨7, hbase 2 (by decide) 7 (by decide), by decide⟩
  · exact ⟨8, hbase 3 (by decide) 8 (by decide), by decide⟩
  · exact ⟨0, hbase 4 (by decide) 0 (by decide), by decide⟩
  · exact ⟨1, hbase 5 (by decide) 1 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact ⟨4, hbase 7 (by decide) 4 (by decide), by decide⟩
  · exact row M 149 8 [1, 3, 5, 6, 9] (by decide) h8
  · exact ⟨1, hbase 9 (by decide) 1 (by decide), by decide⟩

theorem colour150 (M : List (List ℕ)) (hbase : Extends M)
    (h4 : Hit M 4 [1, 2, 7])
    (h6 : Hit M 6 [0, 3, 5, 8, 9])
    : Result M := by
  apply walks M (fun vertex => (150 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨5, hbase 0 (by decide) 5 (by decide), by decide⟩
  · exact ⟨2, hbase 1 (by decide) 2 (by decide), by decide⟩
  · exact ⟨7, hbase 2 (by decide) 7 (by decide), by decide⟩
  · exact ⟨8, hbase 3 (by decide) 8 (by decide), by decide⟩
  · exact row M 150 4 [1, 2, 7] (by decide) h4
  · exact ⟨6, hbase 5 (by decide) 6 (by decide), by decide⟩
  · exact row M 150 6 [0, 3, 5, 8, 9] (by decide) h6
  · exact ⟨4, hbase 7 (by decide) 4 (by decide), by decide⟩
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact ⟨0, hbase 9 (by decide) 0 (by decide), by decide⟩

theorem colour151 (M : List (List ℕ)) (hbase : Extends M)
    (h0 : Hit M 0 [1, 2, 4, 7])
    (h6 : Hit M 6 [3, 5, 8, 9])
    (h8 : Hit M 8 [3, 5, 6, 9])
    (h9 : Hit M 9 [3, 5, 6, 8])
    : Result M := by
  apply walks M (fun vertex => (151 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact row M 151 0 [1, 2, 4, 7] (by decide) h0
  · exact ⟨2, hbase 1 (by decide) 2 (by decide), by decide⟩
  · exact ⟨7, hbase 2 (by decide) 7 (by decide), by decide⟩
  · exact ⟨8, hbase 3 (by decide) 8 (by decide), by decide⟩
  · exact ⟨0, hbase 4 (by decide) 0 (by decide), by decide⟩
  · exact ⟨6, hbase 5 (by decide) 6 (by decide), by decide⟩
  · exact row M 151 6 [3, 5, 8, 9] (by decide) h6
  · exact ⟨4, hbase 7 (by decide) 4 (by decide), by decide⟩
  · exact row M 151 8 [3, 5, 6, 9] (by decide) h8
  · exact row M 151 9 [3, 5, 6, 8] (by decide) h9

theorem colour154 (M : List (List ℕ)) (hbase : Extends M)
    (h2 : Hit M 2 [0, 5, 6, 8, 9])
    (h4 : Hit M 4 [1, 3, 7])
    : Result M := by
  apply walks M (fun vertex => (154 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨5, hbase 0 (by decide) 5 (by decide), by decide⟩
  · exact ⟨3, hbase 1 (by decide) 3 (by decide), by decide⟩
  · exact row M 154 2 [0, 5, 6, 8, 9] (by decide) h2
  · exact ⟨4, hbase 3 (by decide) 4 (by decide), by decide⟩
  · exact row M 154 4 [1, 3, 7] (by decide) h4
  · exact ⟨2, hbase 5 (by decide) 2 (by decide), by decide⟩
  · exact ⟨2, hbase 6 (by decide) 2 (by decide), by decide⟩
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact ⟨0, hbase 9 (by decide) 0 (by decide), by decide⟩

theorem colour155 (M : List (List ℕ)) (hbase : Extends M)
    (h0 : Hit M 0 [1, 3, 4, 7])
    (h2 : Hit M 2 [5, 6, 8, 9])
    (h8 : Hit M 8 [2, 5, 6, 9])
    (h9 : Hit M 9 [2, 5, 6, 8])
    : Result M := by
  apply walks M (fun vertex => (155 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact row M 155 0 [1, 3, 4, 7] (by decide) h0
  · exact ⟨3, hbase 1 (by decide) 3 (by decide), by decide⟩
  · exact row M 155 2 [5, 6, 8, 9] (by decide) h2
  · exact ⟨4, hbase 3 (by decide) 4 (by decide), by decide⟩
  · exact ⟨0, hbase 4 (by decide) 0 (by decide), by decide⟩
  · exact ⟨2, hbase 5 (by decide) 2 (by decide), by decide⟩
  · exact ⟨2, hbase 6 (by decide) 2 (by decide), by decide⟩
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact row M 155 8 [2, 5, 6, 9] (by decide) h8
  · exact row M 155 9 [2, 5, 6, 8] (by decide) h9

theorem colour157 (M : List (List ℕ)) (hbase : Extends M)
    (h0 : Hit M 0 [2, 3, 4, 7])
    (h1 : Hit M 1 [5, 6, 8, 9])
    (h8 : Hit M 8 [1, 5, 6, 9])
    : Result M := by
  apply walks M (fun vertex => (157 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact row M 157 0 [2, 3, 4, 7] (by decide) h0
  · exact row M 157 1 [5, 6, 8, 9] (by decide) h1
  · exact ⟨3, hbase 2 (by decide) 3 (by decide), by decide⟩
  · exact ⟨4, hbase 3 (by decide) 4 (by decide), by decide⟩
  · exact ⟨0, hbase 4 (by decide) 0 (by decide), by decide⟩
  · exact ⟨1, hbase 5 (by decide) 1 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact row M 157 8 [1, 5, 6, 9] (by decide) h8
  · exact ⟨1, hbase 9 (by decide) 1 (by decide), by decide⟩

theorem colour180 (M : List (List ℕ)) (hbase : Extends M)
    (h4 : Hit M 4 [2, 5, 7])
    : Result M := by
  apply walks M (fun vertex => (180 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨6, hbase 0 (by decide) 6 (by decide), by decide⟩
  · exact ⟨3, hbase 1 (by decide) 3 (by decide), by decide⟩
  · exact ⟨7, hbase 2 (by decide) 7 (by decide), by decide⟩
  · exact ⟨8, hbase 3 (by decide) 8 (by decide), by decide⟩
  · exact row M 180 4 [2, 5, 7] (by decide) h4
  · exact ⟨2, hbase 5 (by decide) 2 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact ⟨4, hbase 7 (by decide) 4 (by decide), by decide⟩
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact ⟨0, hbase 9 (by decide) 0 (by decide), by decide⟩

theorem colour181 (M : List (List ℕ)) (hbase : Extends M)
    (h8 : Hit M 8 [1, 3, 6, 9])
    : Result M := by
  apply walks M (fun vertex => (181 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨5, hbase 0 (by decide) 5 (by decide), by decide⟩
  · exact ⟨3, hbase 1 (by decide) 3 (by decide), by decide⟩
  · exact ⟨7, hbase 2 (by decide) 7 (by decide), by decide⟩
  · exact ⟨8, hbase 3 (by decide) 8 (by decide), by decide⟩
  · exact ⟨0, hbase 4 (by decide) 0 (by decide), by decide⟩
  · exact ⟨2, hbase 5 (by decide) 2 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact ⟨4, hbase 7 (by decide) 4 (by decide), by decide⟩
  · exact row M 181 8 [1, 3, 6, 9] (by decide) h8
  · exact ⟨1, hbase 9 (by decide) 1 (by decide), by decide⟩

theorem colour187 (M : List (List ℕ)) (hbase : Extends M)
    (h2 : Hit M 2 [6, 8, 9])
    (h8 : Hit M 8 [2, 6, 9])
    (h9 : Hit M 9 [2, 6, 8])
    : Result M := by
  apply walks M (fun vertex => (187 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨5, hbase 0 (by decide) 5 (by decide), by decide⟩
  · exact ⟨3, hbase 1 (by decide) 3 (by decide), by decide⟩
  · exact row M 187 2 [6, 8, 9] (by decide) h2
  · exact ⟨4, hbase 3 (by decide) 4 (by decide), by decide⟩
  · exact ⟨0, hbase 4 (by decide) 0 (by decide), by decide⟩
  · exact ⟨1, hbase 5 (by decide) 1 (by decide), by decide⟩
  · exact ⟨2, hbase 6 (by decide) 2 (by decide), by decide⟩
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact row M 187 8 [2, 6, 9] (by decide) h8
  · exact row M 187 9 [2, 6, 8] (by decide) h9

theorem colour272 (M : List (List ℕ)) (hbase : Extends M)
    (h3 : Hit M 3 [0, 1, 2, 5, 6, 7, 9])
    (h4 : Hit M 4 [8])
    : Result M := by
  apply walks M (fun vertex => (272 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨5, hbase 0 (by decide) 5 (by decide), by decide⟩
  · exact ⟨2, hbase 1 (by decide) 2 (by decide), by decide⟩
  · exact ⟨3, hbase 2 (by decide) 3 (by decide), by decide⟩
  · exact row M 272 3 [0, 1, 2, 5, 6, 7, 9] (by decide) h3
  · exact row M 272 4 [8] (by decide) h4
  · exact ⟨1, hbase 5 (by decide) 1 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact ⟨4, hbase 8 (by decide) 4 (by decide), by decide⟩
  · exact ⟨0, hbase 9 (by decide) 0 (by decide), by decide⟩

theorem colour273 (M : List (List ℕ)) (hbase : Extends M)
    (h0 : Hit M 0 [4, 8])
    (h3 : Hit M 3 [1, 2, 5, 6, 7, 9])
    : Result M := by
  apply walks M (fun vertex => (273 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact row M 273 0 [4, 8] (by decide) h0
  · exact ⟨2, hbase 1 (by decide) 2 (by decide), by decide⟩
  · exact ⟨3, hbase 2 (by decide) 3 (by decide), by decide⟩
  · exact row M 273 3 [1, 2, 5, 6, 7, 9] (by decide) h3
  · exact ⟨0, hbase 4 (by decide) 0 (by decide), by decide⟩
  · exact ⟨1, hbase 5 (by decide) 1 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact ⟨1, hbase 9 (by decide) 1 (by decide), by decide⟩

theorem colour274 (M : List (List ℕ)) (hbase : Extends M)
    (h1 : Hit M 1 [4, 8])
    (h3 : Hit M 3 [0, 2, 5, 6, 7, 9])
    (h4 : Hit M 4 [1, 8])
    : Result M := by
  apply walks M (fun vertex => (274 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨5, hbase 0 (by decide) 5 (by decide), by decide⟩
  · exact row M 274 1 [4, 8] (by decide) h1
  · exact ⟨3, hbase 2 (by decide) 3 (by decide), by decide⟩
  · exact row M 274 3 [0, 2, 5, 6, 7, 9] (by decide) h3
  · exact row M 274 4 [1, 8] (by decide) h4
  · exact ⟨2, hbase 5 (by decide) 2 (by decide), by decide⟩
  · exact ⟨2, hbase 6 (by decide) 2 (by decide), by decide⟩
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact ⟨4, hbase 8 (by decide) 4 (by decide), by decide⟩
  · exact ⟨0, hbase 9 (by decide) 0 (by decide), by decide⟩

theorem colour275 (M : List (List ℕ)) (hbase : Extends M)
    (h0 : Hit M 0 [1, 4, 8])
    (h1 : Hit M 1 [0, 4, 8])
    (h3 : Hit M 3 [2, 5, 6, 7, 9])
    (h9 : Hit M 9 [2, 3, 5, 6, 7])
    : Result M := by
  apply walks M (fun vertex => (275 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact row M 275 0 [1, 4, 8] (by decide) h0
  · exact row M 275 1 [0, 4, 8] (by decide) h1
  · exact ⟨3, hbase 2 (by decide) 3 (by decide), by decide⟩
  · exact row M 275 3 [2, 5, 6, 7, 9] (by decide) h3
  · exact ⟨0, hbase 4 (by decide) 0 (by decide), by decide⟩
  · exact ⟨2, hbase 5 (by decide) 2 (by decide), by decide⟩
  · exact ⟨2, hbase 6 (by decide) 2 (by decide), by decide⟩
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact row M 275 9 [2, 3, 5, 6, 7] (by decide) h9

theorem colour277 (M : List (List ℕ)) (hbase : Extends M)
    (h0 : Hit M 0 [2, 4, 8])
    (h2 : Hit M 2 [0, 4, 8])
    (h3 : Hit M 3 [1, 5, 6, 7, 9])
    : Result M := by
  apply walks M (fun vertex => (277 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact row M 277 0 [2, 4, 8] (by decide) h0
  · exact ⟨3, hbase 1 (by decide) 3 (by decide), by decide⟩
  · exact row M 277 2 [0, 4, 8] (by decide) h2
  · exact row M 277 3 [1, 5, 6, 7, 9] (by decide) h3
  · exact ⟨0, hbase 4 (by decide) 0 (by decide), by decide⟩
  · exact ⟨1, hbase 5 (by decide) 1 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact ⟨1, hbase 9 (by decide) 1 (by decide), by decide⟩

theorem colour281 (M : List (List ℕ)) (hbase : Extends M)
    (h0 : Hit M 0 [3, 4, 8])
    (h7 : Hit M 7 [1, 2, 5, 6, 9])
    : Result M := by
  apply walks M (fun vertex => (281 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact row M 281 0 [3, 4, 8] (by decide) h0
  · exact ⟨2, hbase 1 (by decide) 2 (by decide), by decide⟩
  · exact ⟨7, hbase 2 (by decide) 7 (by decide), by decide⟩
  · exact ⟨4, hbase 3 (by decide) 4 (by decide), by decide⟩
  · exact ⟨0, hbase 4 (by decide) 0 (by decide), by decide⟩
  · exact ⟨1, hbase 5 (by decide) 1 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact row M 281 7 [1, 2, 5, 6, 9] (by decide) h7
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact ⟨1, hbase 9 (by decide) 1 (by decide), by decide⟩

theorem colour283 (M : List (List ℕ)) (hbase : Extends M)
    (h0 : Hit M 0 [1, 3, 4, 8])
    (h7 : Hit M 7 [2, 5, 6, 9])
    (h9 : Hit M 9 [2, 5, 6, 7])
    : Result M := by
  apply walks M (fun vertex => (283 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact row M 283 0 [1, 3, 4, 8] (by decide) h0
  · exact ⟨3, hbase 1 (by decide) 3 (by decide), by decide⟩
  · exact ⟨7, hbase 2 (by decide) 7 (by decide), by decide⟩
  · exact ⟨4, hbase 3 (by decide) 4 (by decide), by decide⟩
  · exact ⟨0, hbase 4 (by decide) 0 (by decide), by decide⟩
  · exact ⟨2, hbase 5 (by decide) 2 (by decide), by decide⟩
  · exact ⟨2, hbase 6 (by decide) 2 (by decide), by decide⟩
  · exact row M 283 7 [2, 5, 6, 9] (by decide) h7
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact row M 283 9 [2, 5, 6, 7] (by decide) h9

theorem colour307 (M : List (List ℕ)) (hbase : Extends M)
    (h1 : Hit M 1 [0, 4, 5, 8])
    (h3 : Hit M 3 [2, 6, 7, 9])
    (h9 : Hit M 9 [2, 3, 6, 7])
    : Result M := by
  apply walks M (fun vertex => (307 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨5, hbase 0 (by decide) 5 (by decide), by decide⟩
  · exact row M 307 1 [0, 4, 5, 8] (by decide) h1
  · exact ⟨3, hbase 2 (by decide) 3 (by decide), by decide⟩
  · exact row M 307 3 [2, 6, 7, 9] (by decide) h3
  · exact ⟨0, hbase 4 (by decide) 0 (by decide), by decide⟩
  · exact ⟨1, hbase 5 (by decide) 1 (by decide), by decide⟩
  · exact ⟨2, hbase 6 (by decide) 2 (by decide), by decide⟩
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact row M 307 9 [2, 3, 6, 7] (by decide) h9

theorem colour309 (M : List (List ℕ)) (hbase : Extends M)
    (h2 : Hit M 2 [0, 4, 5, 8])
    (h3 : Hit M 3 [1, 6, 7, 9])
    : Result M := by
  apply walks M (fun vertex => (309 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨5, hbase 0 (by decide) 5 (by decide), by decide⟩
  · exact ⟨3, hbase 1 (by decide) 3 (by decide), by decide⟩
  · exact row M 309 2 [0, 4, 5, 8] (by decide) h2
  · exact row M 309 3 [1, 6, 7, 9] (by decide) h3
  · exact ⟨0, hbase 4 (by decide) 0 (by decide), by decide⟩
  · exact ⟨2, hbase 5 (by decide) 2 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact ⟨1, hbase 9 (by decide) 1 (by decide), by decide⟩

theorem colour401 (M : List (List ℕ)) (hbase : Extends M)
    (h0 : Hit M 0 [4, 7, 8])
    (h3 : Hit M 3 [1, 2, 5, 6, 9])
    : Result M := by
  apply walks M (fun vertex => (401 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact row M 401 0 [4, 7, 8] (by decide) h0
  · exact ⟨2, hbase 1 (by decide) 2 (by decide), by decide⟩
  · exact ⟨3, hbase 2 (by decide) 3 (by decide), by decide⟩
  · exact row M 401 3 [1, 2, 5, 6, 9] (by decide) h3
  · exact ⟨0, hbase 4 (by decide) 0 (by decide), by decide⟩
  · exact ⟨1, hbase 5 (by decide) 1 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact ⟨4, hbase 7 (by decide) 4 (by decide), by decide⟩
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact ⟨1, hbase 9 (by decide) 1 (by decide), by decide⟩

theorem colour405 (M : List (List ℕ)) (hbase : Extends M)
    (h0 : Hit M 0 [2, 4, 7, 8])
    (h3 : Hit M 3 [1, 5, 6, 9])
    : Result M := by
  apply walks M (fun vertex => (405 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact row M 405 0 [2, 4, 7, 8] (by decide) h0
  · exact ⟨3, hbase 1 (by decide) 3 (by decide), by decide⟩
  · exact ⟨7, hbase 2 (by decide) 7 (by decide), by decide⟩
  · exact row M 405 3 [1, 5, 6, 9] (by decide) h3
  · exact ⟨0, hbase 4 (by decide) 0 (by decide), by decide⟩
  · exact ⟨1, hbase 5 (by decide) 1 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact ⟨4, hbase 7 (by decide) 4 (by decide), by decide⟩
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact ⟨1, hbase 9 (by decide) 1 (by decide), by decide⟩

theorem colour409 (M : List (List ℕ)) (hbase : Extends M)
    (h0 : Hit M 0 [3, 4, 7, 8])
    (h2 : Hit M 2 [1, 5, 6, 9])
    : Result M := by
  apply walks M (fun vertex => (409 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact row M 409 0 [3, 4, 7, 8] (by decide) h0
  · exact ⟨2, hbase 1 (by decide) 2 (by decide), by decide⟩
  · exact row M 409 2 [1, 5, 6, 9] (by decide) h2
  · exact ⟨4, hbase 3 (by decide) 4 (by decide), by decide⟩
  · exact ⟨0, hbase 4 (by decide) 0 (by decide), by decide⟩
  · exact ⟨1, hbase 5 (by decide) 1 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact ⟨1, hbase 9 (by decide) 1 (by decide), by decide⟩

theorem colour437 (M : List (List ℕ)) (hbase : Extends M)
    (h3 : Hit M 3 [1, 6, 9])
    : Result M := by
  apply walks M (fun vertex => (437 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨5, hbase 0 (by decide) 5 (by decide), by decide⟩
  · exact ⟨3, hbase 1 (by decide) 3 (by decide), by decide⟩
  · exact ⟨7, hbase 2 (by decide) 7 (by decide), by decide⟩
  · exact row M 437 3 [1, 6, 9] (by decide) h3
  · exact ⟨0, hbase 4 (by decide) 0 (by decide), by decide⟩
  · exact ⟨2, hbase 5 (by decide) 2 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact ⟨4, hbase 7 (by decide) 4 (by decide), by decide⟩
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact ⟨1, hbase 9 (by decide) 1 (by decide), by decide⟩

theorem colour443 (M : List (List ℕ)) (hbase : Extends M)
    (h2 : Hit M 2 [6, 9])
    (h9 : Hit M 9 [2, 6])
    : Result M := by
  apply walks M (fun vertex => (443 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨5, hbase 0 (by decide) 5 (by decide), by decide⟩
  · exact ⟨3, hbase 1 (by decide) 3 (by decide), by decide⟩
  · exact row M 443 2 [6, 9] (by decide) h2
  · exact ⟨4, hbase 3 (by decide) 4 (by decide), by decide⟩
  · exact ⟨0, hbase 4 (by decide) 0 (by decide), by decide⟩
  · exact ⟨1, hbase 5 (by decide) 1 (by decide), by decide⟩
  · exact ⟨2, hbase 6 (by decide) 2 (by decide), by decide⟩
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact row M 443 9 [2, 6] (by decide) h9

theorem colour445 (M : List (List ℕ)) (hbase : Extends M)
    (h1 : Hit M 1 [6, 9])
    : Result M := by
  apply walks M (fun vertex => (445 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨5, hbase 0 (by decide) 5 (by decide), by decide⟩
  · exact row M 445 1 [6, 9] (by decide) h1
  · exact ⟨3, hbase 2 (by decide) 3 (by decide), by decide⟩
  · exact ⟨4, hbase 3 (by decide) 4 (by decide), by decide⟩
  · exact ⟨0, hbase 4 (by decide) 0 (by decide), by decide⟩
  · exact ⟨2, hbase 5 (by decide) 2 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact ⟨1, hbase 9 (by decide) 1 (by decide), by decide⟩

theorem colour447 (M : List (List ℕ)) (hbase : Extends M)
    (h6 : Hit M 6 [9])
    (h9 : Hit M 9 [6])
    : Result M := by
  apply walks M (fun vertex => (447 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨5, hbase 0 (by decide) 5 (by decide), by decide⟩
  · exact ⟨2, hbase 1 (by decide) 2 (by decide), by decide⟩
  · exact ⟨3, hbase 2 (by decide) 3 (by decide), by decide⟩
  · exact ⟨4, hbase 3 (by decide) 4 (by decide), by decide⟩
  · exact ⟨0, hbase 4 (by decide) 0 (by decide), by decide⟩
  · exact ⟨1, hbase 5 (by decide) 1 (by decide), by decide⟩
  · exact row M 447 6 [9] (by decide) h6
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact row M 447 9 [6] (by decide) h9

theorem colour528 (M : List (List ℕ)) (hbase : Extends M)
    (h9 : Hit M 9 [4])
    : Result M := by
  apply walks M (fun vertex => (528 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨5, hbase 0 (by decide) 5 (by decide), by decide⟩
  · exact ⟨2, hbase 1 (by decide) 2 (by decide), by decide⟩
  · exact ⟨3, hbase 2 (by decide) 3 (by decide), by decide⟩
  · exact ⟨8, hbase 3 (by decide) 8 (by decide), by decide⟩
  · exact ⟨9, hbase 4 (by decide) 9 (by decide), by decide⟩
  · exact ⟨1, hbase 5 (by decide) 1 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact row M 528 9 [4] (by decide) h9

theorem colour529 (M : List (List ℕ)) (hbase : Extends M)
    (h0 : Hit M 0 [4, 9])
    (h8 : Hit M 8 [1, 2, 3, 5, 6, 7])
    : Result M := by
  apply walks M (fun vertex => (529 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact row M 529 0 [4, 9] (by decide) h0
  · exact ⟨2, hbase 1 (by decide) 2 (by decide), by decide⟩
  · exact ⟨3, hbase 2 (by decide) 3 (by decide), by decide⟩
  · exact ⟨8, hbase 3 (by decide) 8 (by decide), by decide⟩
  · exact ⟨0, hbase 4 (by decide) 0 (by decide), by decide⟩
  · exact ⟨1, hbase 5 (by decide) 1 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact row M 529 8 [1, 2, 3, 5, 6, 7] (by decide) h8
  · exact ⟨0, hbase 9 (by decide) 0 (by decide), by decide⟩

theorem colour530 (M : List (List ℕ)) (hbase : Extends M)
    (h1 : Hit M 1 [4, 9])
    : Result M := by
  apply walks M (fun vertex => (530 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨5, hbase 0 (by decide) 5 (by decide), by decide⟩
  · exact row M 530 1 [4, 9] (by decide) h1
  · exact ⟨3, hbase 2 (by decide) 3 (by decide), by decide⟩
  · exact ⟨8, hbase 3 (by decide) 8 (by decide), by decide⟩
  · exact ⟨9, hbase 4 (by decide) 9 (by decide), by decide⟩
  · exact ⟨2, hbase 5 (by decide) 2 (by decide), by decide⟩
  · exact ⟨2, hbase 6 (by decide) 2 (by decide), by decide⟩
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact ⟨1, hbase 9 (by decide) 1 (by decide), by decide⟩

theorem colour532 (M : List (List ℕ)) (hbase : Extends M)
    (h2 : Hit M 2 [4, 9])
    (h9 : Hit M 9 [2, 4])
    : Result M := by
  apply walks M (fun vertex => (532 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨5, hbase 0 (by decide) 5 (by decide), by decide⟩
  · exact ⟨3, hbase 1 (by decide) 3 (by decide), by decide⟩
  · exact row M 532 2 [4, 9] (by decide) h2
  · exact ⟨8, hbase 3 (by decide) 8 (by decide), by decide⟩
  · exact ⟨9, hbase 4 (by decide) 9 (by decide), by decide⟩
  · exact ⟨1, hbase 5 (by decide) 1 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact row M 532 9 [2, 4] (by decide) h9

theorem colour533 (M : List (List ℕ)) (hbase : Extends M)
    (h0 : Hit M 0 [2, 4, 9])
    (h2 : Hit M 2 [0, 4, 9])
    (h8 : Hit M 8 [1, 3, 5, 6, 7])
    : Result M := by
  apply walks M (fun vertex => (533 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact row M 533 0 [2, 4, 9] (by decide) h0
  · exact ⟨3, hbase 1 (by decide) 3 (by decide), by decide⟩
  · exact row M 533 2 [0, 4, 9] (by decide) h2
  · exact ⟨8, hbase 3 (by decide) 8 (by decide), by decide⟩
  · exact ⟨0, hbase 4 (by decide) 0 (by decide), by decide⟩
  · exact ⟨1, hbase 5 (by decide) 1 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact row M 533 8 [1, 3, 5, 6, 7] (by decide) h8
  · exact ⟨0, hbase 9 (by decide) 0 (by decide), by decide⟩

theorem colour534 (M : List (List ℕ)) (hbase : Extends M)
    (h2 : Hit M 2 [1, 4, 9])
    (h6 : Hit M 6 [0, 3, 5, 7, 8])
    : Result M := by
  apply walks M (fun vertex => (534 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨5, hbase 0 (by decide) 5 (by decide), by decide⟩
  · exact ⟨2, hbase 1 (by decide) 2 (by decide), by decide⟩
  · exact row M 534 2 [1, 4, 9] (by decide) h2
  · exact ⟨8, hbase 3 (by decide) 8 (by decide), by decide⟩
  · exact ⟨9, hbase 4 (by decide) 9 (by decide), by decide⟩
  · exact ⟨6, hbase 5 (by decide) 6 (by decide), by decide⟩
  · exact row M 534 6 [0, 3, 5, 7, 8] (by decide) h6
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact ⟨1, hbase 9 (by decide) 1 (by decide), by decide⟩

theorem colour538 (M : List (List ℕ)) (hbase : Extends M)
    (h7 : Hit M 7 [0, 2, 5, 6, 8])
    : Result M := by
  apply walks M (fun vertex => (538 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨5, hbase 0 (by decide) 5 (by decide), by decide⟩
  · exact ⟨3, hbase 1 (by decide) 3 (by decide), by decide⟩
  · exact ⟨7, hbase 2 (by decide) 7 (by decide), by decide⟩
  · exact ⟨4, hbase 3 (by decide) 4 (by decide), by decide⟩
  · exact ⟨9, hbase 4 (by decide) 9 (by decide), by decide⟩
  · exact ⟨2, hbase 5 (by decide) 2 (by decide), by decide⟩
  · exact ⟨2, hbase 6 (by decide) 2 (by decide), by decide⟩
  · exact row M 538 7 [0, 2, 5, 6, 8] (by decide) h7
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact ⟨1, hbase 9 (by decide) 1 (by decide), by decide⟩

theorem colour562 (M : List (List ℕ)) (hbase : Extends M)
    (h1 : Hit M 1 [4, 5, 9])
    : Result M := by
  apply walks M (fun vertex => (562 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨6, hbase 0 (by decide) 6 (by decide), by decide⟩
  · exact row M 562 1 [4, 5, 9] (by decide) h1
  · exact ⟨3, hbase 2 (by decide) 3 (by decide), by decide⟩
  · exact ⟨8, hbase 3 (by decide) 8 (by decide), by decide⟩
  · exact ⟨9, hbase 4 (by decide) 9 (by decide), by decide⟩
  · exact ⟨1, hbase 5 (by decide) 1 (by decide), by decide⟩
  · exact ⟨2, hbase 6 (by decide) 2 (by decide), by decide⟩
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact ⟨1, hbase 9 (by decide) 1 (by decide), by decide⟩

theorem colour564 (M : List (List ℕ)) (hbase : Extends M)
    (h2 : Hit M 2 [4, 5, 9])
    (h9 : Hit M 9 [2, 4, 5])
    : Result M := by
  apply walks M (fun vertex => (564 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨6, hbase 0 (by decide) 6 (by decide), by decide⟩
  · exact ⟨3, hbase 1 (by decide) 3 (by decide), by decide⟩
  · exact row M 564 2 [4, 5, 9] (by decide) h2
  · exact ⟨8, hbase 3 (by decide) 8 (by decide), by decide⟩
  · exact ⟨9, hbase 4 (by decide) 9 (by decide), by decide⟩
  · exact ⟨2, hbase 5 (by decide) 2 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact row M 564 9 [2, 4, 5] (by decide) h9

theorem colour565 (M : List (List ℕ)) (hbase : Extends M)
    (h2 : Hit M 2 [0, 4, 5, 9])
    (h8 : Hit M 8 [1, 3, 6, 7])
    : Result M := by
  apply walks M (fun vertex => (565 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨5, hbase 0 (by decide) 5 (by decide), by decide⟩
  · exact ⟨3, hbase 1 (by decide) 3 (by decide), by decide⟩
  · exact row M 565 2 [0, 4, 5, 9] (by decide) h2
  · exact ⟨8, hbase 3 (by decide) 8 (by decide), by decide⟩
  · exact ⟨0, hbase 4 (by decide) 0 (by decide), by decide⟩
  · exact ⟨2, hbase 5 (by decide) 2 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact row M 565 8 [1, 3, 6, 7] (by decide) h8
  · exact ⟨0, hbase 9 (by decide) 0 (by decide), by decide⟩

theorem colour566 (M : List (List ℕ)) (hbase : Extends M)
    (h2 : Hit M 2 [1, 4, 5, 9])
    (h6 : Hit M 6 [0, 3, 7, 8])
    : Result M := by
  apply walks M (fun vertex => (566 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨6, hbase 0 (by decide) 6 (by decide), by decide⟩
  · exact ⟨2, hbase 1 (by decide) 2 (by decide), by decide⟩
  · exact row M 566 2 [1, 4, 5, 9] (by decide) h2
  · exact ⟨8, hbase 3 (by decide) 8 (by decide), by decide⟩
  · exact ⟨9, hbase 4 (by decide) 9 (by decide), by decide⟩
  · exact ⟨1, hbase 5 (by decide) 1 (by decide), by decide⟩
  · exact row M 566 6 [0, 3, 7, 8] (by decide) h6
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact ⟨1, hbase 9 (by decide) 1 (by decide), by decide⟩

theorem colour656 (M : List (List ℕ)) (hbase : Extends M)
    (h9 : Hit M 9 [4, 7])
    : Result M := by
  apply walks M (fun vertex => (656 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨5, hbase 0 (by decide) 5 (by decide), by decide⟩
  · exact ⟨2, hbase 1 (by decide) 2 (by decide), by decide⟩
  · exact ⟨3, hbase 2 (by decide) 3 (by decide), by decide⟩
  · exact ⟨8, hbase 3 (by decide) 8 (by decide), by decide⟩
  · exact ⟨9, hbase 4 (by decide) 9 (by decide), by decide⟩
  · exact ⟨1, hbase 5 (by decide) 1 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact ⟨4, hbase 7 (by decide) 4 (by decide), by decide⟩
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact row M 656 9 [4, 7] (by decide) h9

theorem colour658 (M : List (List ℕ)) (hbase : Extends M)
    (h1 : Hit M 1 [4, 7, 9])
    : Result M := by
  apply walks M (fun vertex => (658 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨5, hbase 0 (by decide) 5 (by decide), by decide⟩
  · exact row M 658 1 [4, 7, 9] (by decide) h1
  · exact ⟨3, hbase 2 (by decide) 3 (by decide), by decide⟩
  · exact ⟨8, hbase 3 (by decide) 8 (by decide), by decide⟩
  · exact ⟨9, hbase 4 (by decide) 9 (by decide), by decide⟩
  · exact ⟨2, hbase 5 (by decide) 2 (by decide), by decide⟩
  · exact ⟨2, hbase 6 (by decide) 2 (by decide), by decide⟩
  · exact ⟨4, hbase 7 (by decide) 4 (by decide), by decide⟩
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact ⟨1, hbase 9 (by decide) 1 (by decide), by decide⟩

theorem colour660 (M : List (List ℕ)) (hbase : Extends M)
    (h9 : Hit M 9 [2, 4, 7])
    : Result M := by
  apply walks M (fun vertex => (660 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨5, hbase 0 (by decide) 5 (by decide), by decide⟩
  · exact ⟨3, hbase 1 (by decide) 3 (by decide), by decide⟩
  · exact ⟨7, hbase 2 (by decide) 7 (by decide), by decide⟩
  · exact ⟨8, hbase 3 (by decide) 8 (by decide), by decide⟩
  · exact ⟨9, hbase 4 (by decide) 9 (by decide), by decide⟩
  · exact ⟨1, hbase 5 (by decide) 1 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact ⟨4, hbase 7 (by decide) 4 (by decide), by decide⟩
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact row M 660 9 [2, 4, 7] (by decide) h9

theorem colour662 (M : List (List ℕ)) (hbase : Extends M)
    (h6 : Hit M 6 [0, 3, 5, 8])
    : Result M := by
  apply walks M (fun vertex => (662 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨5, hbase 0 (by decide) 5 (by decide), by decide⟩
  · exact ⟨2, hbase 1 (by decide) 2 (by decide), by decide⟩
  · exact ⟨7, hbase 2 (by decide) 7 (by decide), by decide⟩
  · exact ⟨8, hbase 3 (by decide) 8 (by decide), by decide⟩
  · exact ⟨9, hbase 4 (by decide) 9 (by decide), by decide⟩
  · exact ⟨6, hbase 5 (by decide) 6 (by decide), by decide⟩
  · exact row M 662 6 [0, 3, 5, 8] (by decide) h6
  · exact ⟨4, hbase 7 (by decide) 4 (by decide), by decide⟩
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact ⟨1, hbase 9 (by decide) 1 (by decide), by decide⟩

theorem colour664 (M : List (List ℕ)) (hbase : Extends M)
    (h2 : Hit M 2 [0, 1, 5, 6, 8])
    (h9 : Hit M 9 [3, 4, 7])
    : Result M := by
  apply walks M (fun vertex => (664 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨5, hbase 0 (by decide) 5 (by decide), by decide⟩
  · exact ⟨2, hbase 1 (by decide) 2 (by decide), by decide⟩
  · exact row M 664 2 [0, 1, 5, 6, 8] (by decide) h2
  · exact ⟨4, hbase 3 (by decide) 4 (by decide), by decide⟩
  · exact ⟨9, hbase 4 (by decide) 9 (by decide), by decide⟩
  · exact ⟨1, hbase 5 (by decide) 1 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact row M 664 9 [3, 4, 7] (by decide) h9

theorem colour666 (M : List (List ℕ)) (hbase : Extends M)
    (h2 : Hit M 2 [0, 5, 6, 8])
    : Result M := by
  apply walks M (fun vertex => (666 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨5, hbase 0 (by decide) 5 (by decide), by decide⟩
  · exact ⟨3, hbase 1 (by decide) 3 (by decide), by decide⟩
  · exact row M 666 2 [0, 5, 6, 8] (by decide) h2
  · exact ⟨4, hbase 3 (by decide) 4 (by decide), by decide⟩
  · exact ⟨9, hbase 4 (by decide) 9 (by decide), by decide⟩
  · exact ⟨2, hbase 5 (by decide) 2 (by decide), by decide⟩
  · exact ⟨2, hbase 6 (by decide) 2 (by decide), by decide⟩
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact ⟨1, hbase 9 (by decide) 1 (by decide), by decide⟩

theorem colour668 (M : List (List ℕ)) (hbase : Extends M)
    (h1 : Hit M 1 [0, 5, 6, 8])
    (h9 : Hit M 9 [2, 3, 4, 7])
    : Result M := by
  apply walks M (fun vertex => (668 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨5, hbase 0 (by decide) 5 (by decide), by decide⟩
  · exact row M 668 1 [0, 5, 6, 8] (by decide) h1
  · exact ⟨3, hbase 2 (by decide) 3 (by decide), by decide⟩
  · exact ⟨4, hbase 3 (by decide) 4 (by decide), by decide⟩
  · exact ⟨9, hbase 4 (by decide) 9 (by decide), by decide⟩
  · exact ⟨1, hbase 5 (by decide) 1 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact row M 668 9 [2, 3, 4, 7] (by decide) h9

theorem colour692 (M : List (List ℕ)) (hbase : Extends M)
    (h9 : Hit M 9 [2, 4, 5, 7])
    : Result M := by
  apply walks M (fun vertex => (692 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨6, hbase 0 (by decide) 6 (by decide), by decide⟩
  · exact ⟨3, hbase 1 (by decide) 3 (by decide), by decide⟩
  · exact ⟨7, hbase 2 (by decide) 7 (by decide), by decide⟩
  · exact ⟨8, hbase 3 (by decide) 8 (by decide), by decide⟩
  · exact ⟨9, hbase 4 (by decide) 9 (by decide), by decide⟩
  · exact ⟨2, hbase 5 (by decide) 2 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact ⟨4, hbase 7 (by decide) 4 (by decide), by decide⟩
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact row M 692 9 [2, 4, 5, 7] (by decide) h9

theorem colour784 (M : List (List ℕ)) (hbase : Extends M)
    (h3 : Hit M 3 [0, 1, 2, 5, 6, 7])
    (h9 : Hit M 9 [4, 8])
    : Result M := by
  apply walks M (fun vertex => (784 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨5, hbase 0 (by decide) 5 (by decide), by decide⟩
  · exact ⟨2, hbase 1 (by decide) 2 (by decide), by decide⟩
  · exact ⟨3, hbase 2 (by decide) 3 (by decide), by decide⟩
  · exact row M 784 3 [0, 1, 2, 5, 6, 7] (by decide) h3
  · exact ⟨9, hbase 4 (by decide) 9 (by decide), by decide⟩
  · exact ⟨1, hbase 5 (by decide) 1 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact ⟨4, hbase 8 (by decide) 4 (by decide), by decide⟩
  · exact row M 784 9 [4, 8] (by decide) h9

theorem colour785 (M : List (List ℕ)) (hbase : Extends M)
    (h0 : Hit M 0 [4, 8, 9])
    (h3 : Hit M 3 [1, 2, 5, 6, 7])
    : Result M := by
  apply walks M (fun vertex => (785 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact row M 785 0 [4, 8, 9] (by decide) h0
  · exact ⟨2, hbase 1 (by decide) 2 (by decide), by decide⟩
  · exact ⟨3, hbase 2 (by decide) 3 (by decide), by decide⟩
  · exact row M 785 3 [1, 2, 5, 6, 7] (by decide) h3
  · exact ⟨0, hbase 4 (by decide) 0 (by decide), by decide⟩
  · exact ⟨1, hbase 5 (by decide) 1 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact ⟨0, hbase 9 (by decide) 0 (by decide), by decide⟩

theorem colour786 (M : List (List ℕ)) (hbase : Extends M)
    (h1 : Hit M 1 [4, 8, 9])
    (h3 : Hit M 3 [0, 2, 5, 6, 7])
    : Result M := by
  apply walks M (fun vertex => (786 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨5, hbase 0 (by decide) 5 (by decide), by decide⟩
  · exact row M 786 1 [4, 8, 9] (by decide) h1
  · exact ⟨3, hbase 2 (by decide) 3 (by decide), by decide⟩
  · exact row M 786 3 [0, 2, 5, 6, 7] (by decide) h3
  · exact ⟨9, hbase 4 (by decide) 9 (by decide), by decide⟩
  · exact ⟨2, hbase 5 (by decide) 2 (by decide), by decide⟩
  · exact ⟨2, hbase 6 (by decide) 2 (by decide), by decide⟩
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact ⟨4, hbase 8 (by decide) 4 (by decide), by decide⟩
  · exact ⟨1, hbase 9 (by decide) 1 (by decide), by decide⟩

theorem colour920 (M : List (List ℕ)) (hbase : Extends M)
    (h2 : Hit M 2 [0, 1, 5, 6])
    (h9 : Hit M 9 [3, 4, 7, 8])
    : Result M := by
  apply walks M (fun vertex => (920 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨5, hbase 0 (by decide) 5 (by decide), by decide⟩
  · exact ⟨2, hbase 1 (by decide) 2 (by decide), by decide⟩
  · exact row M 920 2 [0, 1, 5, 6] (by decide) h2
  · exact ⟨4, hbase 3 (by decide) 4 (by decide), by decide⟩
  · exact ⟨9, hbase 4 (by decide) 9 (by decide), by decide⟩
  · exact ⟨1, hbase 5 (by decide) 1 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact ⟨4, hbase 8 (by decide) 4 (by decide), by decide⟩
  · exact row M 920 9 [3, 4, 7, 8] (by decide) h9

theorem colour921 (M : List (List ℕ)) (hbase : Extends M)
    (h0 : Hit M 0 [3, 4, 7, 8, 9])
    (h2 : Hit M 2 [1, 5, 6])
    : Result M := by
  apply walks M (fun vertex => (921 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact row M 921 0 [3, 4, 7, 8, 9] (by decide) h0
  · exact ⟨2, hbase 1 (by decide) 2 (by decide), by decide⟩
  · exact row M 921 2 [1, 5, 6] (by decide) h2
  · exact ⟨4, hbase 3 (by decide) 4 (by decide), by decide⟩
  · exact ⟨0, hbase 4 (by decide) 0 (by decide), by decide⟩
  · exact ⟨1, hbase 5 (by decide) 1 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact ⟨0, hbase 8 (by decide) 0 (by decide), by decide⟩
  · exact ⟨0, hbase 9 (by decide) 0 (by decide), by decide⟩

theorem colour924 (M : List (List ℕ)) (hbase : Extends M)
    (h1 : Hit M 1 [0, 5, 6])
    (h9 : Hit M 9 [2, 3, 4, 7, 8])
    : Result M := by
  apply walks M (fun vertex => (924 : ℕ).testBit vertex.val) (by decide)
  intro vertex
  fin_cases vertex
  · exact ⟨5, hbase 0 (by decide) 5 (by decide), by decide⟩
  · exact row M 924 1 [0, 5, 6] (by decide) h1
  · exact ⟨3, hbase 2 (by decide) 3 (by decide), by decide⟩
  · exact ⟨4, hbase 3 (by decide) 4 (by decide), by decide⟩
  · exact ⟨9, hbase 4 (by decide) 9 (by decide), by decide⟩
  · exact ⟨1, hbase 5 (by decide) 1 (by decide), by decide⟩
  · exact ⟨1, hbase 6 (by decide) 1 (by decide), by decide⟩
  · exact ⟨3, hbase 7 (by decide) 3 (by decide), by decide⟩
  · exact ⟨4, hbase 8 (by decide) 4 (by decide), by decide⟩
  · exact row M 924 9 [2, 3, 4, 7, 8] (by decide) h9

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem cover (M : List (List ℕ)) (hbase : Extends M)
    (h0 : Hit M 0 [1, 2, 3, 4, 7, 8, 9])
    (h1 : Hit M 1 [0, 4, 5, 6, 7, 8, 9])
    (h2 : Hit M 2 [0, 1, 4, 5, 6, 8, 9])
    (h3 : Hit M 3 [0, 1, 2, 5, 6, 7, 9])
    (h4 : Hit M 4 [1, 2, 3, 5, 6, 7, 8])
    (h6 : Hit M 6 [0, 3, 4, 5, 7, 8, 9])
    (h7 : Hit M 7 [0, 1, 2, 5, 6, 8, 9])
    (h8 : Hit M 8 [1, 2, 3, 5, 6, 7, 9])
    (h9 : Hit M 9 [2, 3, 4, 5, 6, 7, 8])
    : Result M := by
  have a0 := h0
  simp only [Hit, List.mem_cons, List.not_mem_nil, or_false, or_and_right, exists_or, exists_eq_left] at h0
  have a1 := h1
  simp only [Hit, List.mem_cons, List.not_mem_nil, or_false, or_and_right, exists_or, exists_eq_left] at h1
  have a2 := h2
  simp only [Hit, List.mem_cons, List.not_mem_nil, or_false, or_and_right, exists_or, exists_eq_left] at h2
  have a3 := h3
  simp only [Hit, List.mem_cons, List.not_mem_nil, or_false, or_and_right, exists_or, exists_eq_left] at h3
  have a4 := h4
  simp only [Hit, List.mem_cons, List.not_mem_nil, or_false, or_and_right, exists_or, exists_eq_left] at h4
  have a6 := h6
  simp only [Hit, List.mem_cons, List.not_mem_nil, or_false, or_and_right, exists_or, exists_eq_left] at h6
  have a7 := h7
  simp only [Hit, List.mem_cons, List.not_mem_nil, or_false, or_and_right, exists_or, exists_eq_left] at h7
  have a8 := h8
  simp only [Hit, List.mem_cons, List.not_mem_nil, or_false, or_and_right, exists_or, exists_eq_left] at h8
  have a9 := h9
  simp only [Hit, List.mem_cons, List.not_mem_nil, or_false, or_and_right, exists_or, exists_eq_left] at h9
  rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 | h1
  · rcases h6 with h6 | h6 | h6 | h6 | h6 | h6 | h6
    · exact colour662 M hbase ⟨0, by decide, h6⟩
    · exact colour662 M hbase ⟨3, by decide, h6⟩
    · rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2
      · exact colour666 M hbase ⟨0, by decide, h2⟩
      · rcases h9 with h9 | h9 | h9 | h9 | h9 | h9 | h9
        · exact colour660 M hbase ⟨2, by decide, h9⟩
        · exact colour664 M hbase ⟨1, by decide, h2⟩ ⟨3, by decide, h9⟩
        · exact colour528 M hbase ⟨4, by decide, h9⟩
        · exact colour692 M hbase ⟨5, by decide, h9⟩
        · rcases h4 with h4 | h4 | h4 | h4 | h4 | h4 | h4
          · rcases h0 with h0 | h0 | h0 | h0 | h0 | h0 | h0
            · rcases h7 with h7 | h7 | h7 | h7 | h7 | h7 | h7
              · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨0, by decide, h7⟩
              · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
                · rcases h8 with h8 | h8 | h8 | h8 | h8 | h8 | h8
                  · exact colour181 M hbase ⟨1, by decide, h8⟩
                  · exact colour19 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨2, by decide, h8⟩ ⟨6, by decide, h9⟩
                  · exact colour19 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨3, by decide, h8⟩ ⟨6, by decide, h9⟩
                  · exact colour19 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨5, by decide, h8⟩ ⟨6, by decide, h9⟩
                  · exact colour19 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨6, by decide, h8⟩ ⟨6, by decide, h9⟩
                  · exact colour19 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨7, by decide, h8⟩ ⟨6, by decide, h9⟩
                  · exact colour19 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨9, by decide, h8⟩ ⟨6, by decide, h9⟩
                · exact colour437 M hbase ⟨1, by decide, h3⟩
                · exact colour275 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨2, by decide, h3⟩ ⟨6, by decide, h9⟩
                · exact colour275 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨5, by decide, h3⟩ ⟨6, by decide, h9⟩
                · exact colour275 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨6, by decide, h3⟩ ⟨6, by decide, h9⟩
                · exact colour275 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨7, by decide, h3⟩ ⟨6, by decide, h9⟩
                · exact colour275 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨9, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨2, by decide, h7⟩
              · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨5, by decide, h7⟩
              · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨6, by decide, h7⟩
              · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨8, by decide, h7⟩
              · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨9, by decide, h7⟩
            · rcases h7 with h7 | h7 | h7 | h7 | h7 | h7 | h7
              · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨0, by decide, h7⟩
              · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
                · rcases h8 with h8 | h8 | h8 | h8 | h8 | h8 | h8
                  · exact colour149 M hbase ⟨2, by decide, h0⟩ ⟨1, by decide, h8⟩
                  · exact colour51 M hbase ⟨0, by decide, h1⟩ ⟨2, by decide, h8⟩ ⟨6, by decide, h9⟩
                  · exact colour51 M hbase ⟨0, by decide, h1⟩ ⟨3, by decide, h8⟩ ⟨6, by decide, h9⟩
                  · exact colour149 M hbase ⟨2, by decide, h0⟩ ⟨5, by decide, h8⟩
                  · exact colour51 M hbase ⟨0, by decide, h1⟩ ⟨6, by decide, h8⟩ ⟨6, by decide, h9⟩
                  · exact colour51 M hbase ⟨0, by decide, h1⟩ ⟨7, by decide, h8⟩ ⟨6, by decide, h9⟩
                  · exact colour51 M hbase ⟨0, by decide, h1⟩ ⟨9, by decide, h8⟩ ⟨6, by decide, h9⟩
                · exact colour405 M hbase ⟨2, by decide, h0⟩ ⟨1, by decide, h3⟩
                · exact colour307 M hbase ⟨0, by decide, h1⟩ ⟨2, by decide, h3⟩ ⟨6, by decide, h9⟩
                · exact colour405 M hbase ⟨2, by decide, h0⟩ ⟨5, by decide, h3⟩
                · exact colour307 M hbase ⟨0, by decide, h1⟩ ⟨6, by decide, h3⟩ ⟨6, by decide, h9⟩
                · exact colour307 M hbase ⟨0, by decide, h1⟩ ⟨7, by decide, h3⟩ ⟨6, by decide, h9⟩
                · exact colour307 M hbase ⟨0, by decide, h1⟩ ⟨9, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨2, by decide, h7⟩
              · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨5, by decide, h7⟩
              · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨6, by decide, h7⟩
              · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨8, by decide, h7⟩
              · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨9, by decide, h7⟩
            · exact colour409 M hbase ⟨3, by decide, h0⟩ ⟨1, by decide, h2⟩
            · exact colour17 M hbase ⟨4, by decide, h0⟩ a8
            · exact colour409 M hbase ⟨7, by decide, h0⟩ ⟨1, by decide, h2⟩
            · exact colour409 M hbase ⟨8, by decide, h0⟩ ⟨1, by decide, h2⟩
            · exact colour921 M hbase ⟨9, by decide, h0⟩ ⟨1, by decide, h2⟩
          · exact colour148 M hbase ⟨2, by decide, h4⟩
          · exact colour24 M hbase ⟨3, by decide, h4⟩ a7
          · exact colour180 M hbase ⟨5, by decide, h4⟩
          · rcases h0 with h0 | h0 | h0 | h0 | h0 | h0 | h0
            · rcases h7 with h7 | h7 | h7 | h7 | h7 | h7 | h7
              · exact colour538 M hbase ⟨0, by decide, h7⟩
              · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
                · rcases h8 with h8 | h8 | h8 | h8 | h8 | h8 | h8
                  · exact colour181 M hbase ⟨1, by decide, h8⟩
                  · exact colour19 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨2, by decide, h8⟩ ⟨6, by decide, h9⟩
                  · exact colour19 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨3, by decide, h8⟩ ⟨6, by decide, h9⟩
                  · exact colour19 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨5, by decide, h8⟩ ⟨6, by decide, h9⟩
                  · exact colour19 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨6, by decide, h8⟩ ⟨6, by decide, h9⟩
                  · exact colour19 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨7, by decide, h8⟩ ⟨6, by decide, h9⟩
                  · exact colour19 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨9, by decide, h8⟩ ⟨6, by decide, h9⟩
                · exact colour437 M hbase ⟨1, by decide, h3⟩
                · exact colour275 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨2, by decide, h3⟩ ⟨6, by decide, h9⟩
                · exact colour275 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨5, by decide, h3⟩ ⟨6, by decide, h9⟩
                · exact colour275 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨6, by decide, h3⟩ ⟨6, by decide, h9⟩
                · exact colour275 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨7, by decide, h3⟩ ⟨6, by decide, h9⟩
                · exact colour275 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨9, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour283 M hbase ⟨1, by decide, h0⟩ ⟨2, by decide, h7⟩ ⟨6, by decide, h9⟩
              · exact colour283 M hbase ⟨1, by decide, h0⟩ ⟨5, by decide, h7⟩ ⟨6, by decide, h9⟩
              · exact colour283 M hbase ⟨1, by decide, h0⟩ ⟨6, by decide, h7⟩ ⟨6, by decide, h9⟩
              · exact colour538 M hbase ⟨8, by decide, h7⟩
              · exact colour283 M hbase ⟨1, by decide, h0⟩ ⟨9, by decide, h7⟩ ⟨6, by decide, h9⟩
            · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
              · rcases h8 with h8 | h8 | h8 | h8 | h8 | h8 | h8
                · exact colour149 M hbase ⟨2, by decide, h0⟩ ⟨1, by decide, h8⟩
                · exact colour51 M hbase ⟨0, by decide, h1⟩ ⟨2, by decide, h8⟩ ⟨6, by decide, h9⟩
                · exact colour51 M hbase ⟨0, by decide, h1⟩ ⟨3, by decide, h8⟩ ⟨6, by decide, h9⟩
                · exact colour149 M hbase ⟨2, by decide, h0⟩ ⟨5, by decide, h8⟩
                · exact colour51 M hbase ⟨0, by decide, h1⟩ ⟨6, by decide, h8⟩ ⟨6, by decide, h9⟩
                · exact colour51 M hbase ⟨0, by decide, h1⟩ ⟨7, by decide, h8⟩ ⟨6, by decide, h9⟩
                · exact colour51 M hbase ⟨0, by decide, h1⟩ ⟨9, by decide, h8⟩ ⟨6, by decide, h9⟩
              · exact colour405 M hbase ⟨2, by decide, h0⟩ ⟨1, by decide, h3⟩
              · exact colour307 M hbase ⟨0, by decide, h1⟩ ⟨2, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour405 M hbase ⟨2, by decide, h0⟩ ⟨5, by decide, h3⟩
              · exact colour307 M hbase ⟨0, by decide, h1⟩ ⟨6, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour307 M hbase ⟨0, by decide, h1⟩ ⟨7, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour307 M hbase ⟨0, by decide, h1⟩ ⟨9, by decide, h3⟩ ⟨6, by decide, h9⟩
            · exact colour409 M hbase ⟨3, by decide, h0⟩ ⟨1, by decide, h2⟩
            · exact colour17 M hbase ⟨4, by decide, h0⟩ a8
            · exact colour409 M hbase ⟨7, by decide, h0⟩ ⟨1, by decide, h2⟩
            · exact colour409 M hbase ⟨8, by decide, h0⟩ ⟨1, by decide, h2⟩
            · exact colour921 M hbase ⟨9, by decide, h0⟩ ⟨1, by decide, h2⟩
          · exact colour144 M hbase ⟨7, by decide, h4⟩
          · exact colour272 M hbase a3 ⟨8, by decide, h4⟩
        · exact colour656 M hbase ⟨7, by decide, h9⟩
        · exact colour920 M hbase ⟨1, by decide, h2⟩ ⟨8, by decide, h9⟩
      · rcases h4 with h4 | h4 | h4 | h4 | h4 | h4 | h4
        · rcases h9 with h9 | h9 | h9 | h9 | h9 | h9 | h9
          · exact colour532 M hbase ⟨4, by decide, h2⟩ ⟨2, by decide, h9⟩
          · exact colour668 M hbase ⟨0, by decide, h1⟩ ⟨3, by decide, h9⟩
          · exact colour528 M hbase ⟨4, by decide, h9⟩
          · exact colour564 M hbase ⟨4, by decide, h2⟩ ⟨5, by decide, h9⟩
          · rcases h0 with h0 | h0 | h0 | h0 | h0 | h0 | h0
            · rcases h7 with h7 | h7 | h7 | h7 | h7 | h7 | h7
              · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨0, by decide, h7⟩
              · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
                · rcases h8 with h8 | h8 | h8 | h8 | h8 | h8 | h8
                  · exact colour53 M hbase ⟨4, by decide, h2⟩ ⟨1, by decide, h8⟩
                  · exact colour19 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨2, by decide, h8⟩ ⟨6, by decide, h9⟩
                  · exact colour19 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨3, by decide, h8⟩ ⟨6, by decide, h9⟩
                  · exact colour19 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨5, by decide, h8⟩ ⟨6, by decide, h9⟩
                  · exact colour19 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨6, by decide, h8⟩ ⟨6, by decide, h9⟩
                  · exact colour19 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨7, by decide, h8⟩ ⟨6, by decide, h9⟩
                  · exact colour19 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨9, by decide, h8⟩ ⟨6, by decide, h9⟩
                · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨1, by decide, h3⟩
                · exact colour275 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨2, by decide, h3⟩ ⟨6, by decide, h9⟩
                · exact colour275 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨5, by decide, h3⟩ ⟨6, by decide, h9⟩
                · exact colour275 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨6, by decide, h3⟩ ⟨6, by decide, h9⟩
                · exact colour275 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨7, by decide, h3⟩ ⟨6, by decide, h9⟩
                · exact colour275 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨9, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨2, by decide, h7⟩
              · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨5, by decide, h7⟩
              · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨6, by decide, h7⟩
              · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨8, by decide, h7⟩
              · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨9, by decide, h7⟩
            · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
              · rcases h8 with h8 | h8 | h8 | h8 | h8 | h8 | h8
                · exact colour21 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨1, by decide, h8⟩
                · exact colour51 M hbase ⟨0, by decide, h1⟩ ⟨2, by decide, h8⟩ ⟨6, by decide, h9⟩
                · exact colour21 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨3, by decide, h8⟩
                · exact colour21 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨5, by decide, h8⟩
                · exact colour21 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨6, by decide, h8⟩
                · exact colour21 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨7, by decide, h8⟩
                · exact colour21 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨9, by decide, h8⟩
              · exact colour277 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨1, by decide, h3⟩
              · exact colour307 M hbase ⟨0, by decide, h1⟩ ⟨2, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour277 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨5, by decide, h3⟩
              · exact colour277 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨6, by decide, h3⟩
              · exact colour277 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨7, by decide, h3⟩
              · exact colour277 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨9, by decide, h3⟩
            · rcases h7 with h7 | h7 | h7 | h7 | h7 | h7 | h7
              · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨0, by decide, h7⟩
              · exact colour281 M hbase ⟨3, by decide, h0⟩ ⟨1, by decide, h7⟩
              · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨2, by decide, h7⟩
              · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨5, by decide, h7⟩
              · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨6, by decide, h7⟩
              · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨8, by decide, h7⟩
              · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨9, by decide, h7⟩
            · exact colour17 M hbase ⟨4, by decide, h0⟩ a8
            · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
              · rcases h8 with h8 | h8 | h8 | h8 | h8 | h8 | h8
                · exact colour53 M hbase ⟨4, by decide, h2⟩ ⟨1, by decide, h8⟩
                · exact colour51 M hbase ⟨0, by decide, h1⟩ ⟨2, by decide, h8⟩ ⟨6, by decide, h9⟩
                · exact colour51 M hbase ⟨0, by decide, h1⟩ ⟨3, by decide, h8⟩ ⟨6, by decide, h9⟩
                · exact colour145 M hbase ⟨7, by decide, h0⟩ ⟨5, by decide, h8⟩
                · exact colour51 M hbase ⟨0, by decide, h1⟩ ⟨6, by decide, h8⟩ ⟨6, by decide, h9⟩
                · exact colour51 M hbase ⟨0, by decide, h1⟩ ⟨7, by decide, h8⟩ ⟨6, by decide, h9⟩
                · exact colour51 M hbase ⟨0, by decide, h1⟩ ⟨9, by decide, h8⟩ ⟨6, by decide, h9⟩
              · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨1, by decide, h3⟩
              · exact colour307 M hbase ⟨0, by decide, h1⟩ ⟨2, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour401 M hbase ⟨7, by decide, h0⟩ ⟨5, by decide, h3⟩
              · exact colour307 M hbase ⟨0, by decide, h1⟩ ⟨6, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour307 M hbase ⟨0, by decide, h1⟩ ⟨7, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour307 M hbase ⟨0, by decide, h1⟩ ⟨9, by decide, h3⟩ ⟨6, by decide, h9⟩
            · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
              · rcases h7 with h7 | h7 | h7 | h7 | h7 | h7 | h7
                · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨0, by decide, h7⟩
                · exact colour281 M hbase ⟨8, by decide, h0⟩ ⟨1, by decide, h7⟩
                · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨2, by decide, h7⟩
                · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨5, by decide, h7⟩
                · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨6, by decide, h7⟩
                · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨8, by decide, h7⟩
                · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨9, by decide, h7⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨1, by decide, h3⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨2, by decide, h3⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨5, by decide, h3⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨6, by decide, h3⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨7, by decide, h3⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨9, by decide, h3⟩
            · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
              · rcases h8 with h8 | h8 | h8 | h8 | h8 | h8 | h8
                · exact colour53 M hbase ⟨4, by decide, h2⟩ ⟨1, by decide, h8⟩
                · exact colour51 M hbase ⟨0, by decide, h1⟩ ⟨2, by decide, h8⟩ ⟨6, by decide, h9⟩
                · exact colour51 M hbase ⟨0, by decide, h1⟩ ⟨3, by decide, h8⟩ ⟨6, by decide, h9⟩
                · exact colour529 M hbase ⟨9, by decide, h0⟩ ⟨5, by decide, h8⟩
                · exact colour51 M hbase ⟨0, by decide, h1⟩ ⟨6, by decide, h8⟩ ⟨6, by decide, h9⟩
                · exact colour51 M hbase ⟨0, by decide, h1⟩ ⟨7, by decide, h8⟩ ⟨6, by decide, h9⟩
                · exact colour51 M hbase ⟨0, by decide, h1⟩ ⟨9, by decide, h8⟩ ⟨6, by decide, h9⟩
              · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨1, by decide, h3⟩
              · exact colour307 M hbase ⟨0, by decide, h1⟩ ⟨2, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour785 M hbase ⟨9, by decide, h0⟩ ⟨5, by decide, h3⟩
              · exact colour307 M hbase ⟨0, by decide, h1⟩ ⟨6, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour307 M hbase ⟨0, by decide, h1⟩ ⟨7, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour307 M hbase ⟨0, by decide, h1⟩ ⟨9, by decide, h3⟩ ⟨6, by decide, h9⟩
          · exact colour656 M hbase ⟨7, by decide, h9⟩
          · exact colour924 M hbase ⟨0, by decide, h1⟩ ⟨8, by decide, h9⟩
        · exact colour20 M hbase ⟨4, by decide, h2⟩ ⟨2, by decide, h4⟩
        · exact colour24 M hbase ⟨3, by decide, h4⟩ a7
        · exact colour52 M hbase ⟨4, by decide, h2⟩ ⟨5, by decide, h4⟩
        · rcases h9 with h9 | h9 | h9 | h9 | h9 | h9 | h9
          · exact colour532 M hbase ⟨4, by decide, h2⟩ ⟨2, by decide, h9⟩
          · exact colour668 M hbase ⟨0, by decide, h1⟩ ⟨3, by decide, h9⟩
          · exact colour528 M hbase ⟨4, by decide, h9⟩
          · exact colour564 M hbase ⟨4, by decide, h2⟩ ⟨5, by decide, h9⟩
          · rcases h0 with h0 | h0 | h0 | h0 | h0 | h0 | h0
            · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
              · rcases h8 with h8 | h8 | h8 | h8 | h8 | h8 | h8
                · exact colour53 M hbase ⟨4, by decide, h2⟩ ⟨1, by decide, h8⟩
                · exact colour19 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨2, by decide, h8⟩ ⟨6, by decide, h9⟩
                · exact colour19 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨3, by decide, h8⟩ ⟨6, by decide, h9⟩
                · exact colour19 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨5, by decide, h8⟩ ⟨6, by decide, h9⟩
                · exact colour19 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨6, by decide, h8⟩ ⟨6, by decide, h9⟩
                · exact colour19 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨7, by decide, h8⟩ ⟨6, by decide, h9⟩
                · exact colour19 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨9, by decide, h8⟩ ⟨6, by decide, h9⟩
              · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨1, by decide, h3⟩
              · exact colour275 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨2, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour275 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨5, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour275 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨6, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour275 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨7, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour275 M hbase ⟨1, by decide, h0⟩ ⟨0, by decide, h1⟩ ⟨9, by decide, h3⟩ ⟨6, by decide, h9⟩
            · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
              · rcases h8 with h8 | h8 | h8 | h8 | h8 | h8 | h8
                · exact colour21 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨1, by decide, h8⟩
                · exact colour51 M hbase ⟨0, by decide, h1⟩ ⟨2, by decide, h8⟩ ⟨6, by decide, h9⟩
                · exact colour21 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨3, by decide, h8⟩
                · exact colour21 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨5, by decide, h8⟩
                · exact colour21 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨6, by decide, h8⟩
                · exact colour21 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨7, by decide, h8⟩
                · exact colour21 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨9, by decide, h8⟩
              · exact colour277 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨1, by decide, h3⟩
              · exact colour307 M hbase ⟨0, by decide, h1⟩ ⟨2, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour277 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨5, by decide, h3⟩
              · exact colour277 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨6, by decide, h3⟩
              · exact colour277 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨7, by decide, h3⟩
              · exact colour277 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨9, by decide, h3⟩
            · rcases h7 with h7 | h7 | h7 | h7 | h7 | h7 | h7
              · exact colour538 M hbase ⟨0, by decide, h7⟩
              · exact colour281 M hbase ⟨3, by decide, h0⟩ ⟨1, by decide, h7⟩
              · exact colour281 M hbase ⟨3, by decide, h0⟩ ⟨2, by decide, h7⟩
              · exact colour281 M hbase ⟨3, by decide, h0⟩ ⟨5, by decide, h7⟩
              · exact colour281 M hbase ⟨3, by decide, h0⟩ ⟨6, by decide, h7⟩
              · exact colour538 M hbase ⟨8, by decide, h7⟩
              · exact colour281 M hbase ⟨3, by decide, h0⟩ ⟨9, by decide, h7⟩
            · exact colour17 M hbase ⟨4, by decide, h0⟩ a8
            · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
              · rcases h8 with h8 | h8 | h8 | h8 | h8 | h8 | h8
                · exact colour53 M hbase ⟨4, by decide, h2⟩ ⟨1, by decide, h8⟩
                · exact colour51 M hbase ⟨0, by decide, h1⟩ ⟨2, by decide, h8⟩ ⟨6, by decide, h9⟩
                · exact colour51 M hbase ⟨0, by decide, h1⟩ ⟨3, by decide, h8⟩ ⟨6, by decide, h9⟩
                · exact colour145 M hbase ⟨7, by decide, h0⟩ ⟨5, by decide, h8⟩
                · exact colour51 M hbase ⟨0, by decide, h1⟩ ⟨6, by decide, h8⟩ ⟨6, by decide, h9⟩
                · exact colour51 M hbase ⟨0, by decide, h1⟩ ⟨7, by decide, h8⟩ ⟨6, by decide, h9⟩
                · exact colour51 M hbase ⟨0, by decide, h1⟩ ⟨9, by decide, h8⟩ ⟨6, by decide, h9⟩
              · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨1, by decide, h3⟩
              · exact colour307 M hbase ⟨0, by decide, h1⟩ ⟨2, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour401 M hbase ⟨7, by decide, h0⟩ ⟨5, by decide, h3⟩
              · exact colour307 M hbase ⟨0, by decide, h1⟩ ⟨6, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour307 M hbase ⟨0, by decide, h1⟩ ⟨7, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour307 M hbase ⟨0, by decide, h1⟩ ⟨9, by decide, h3⟩ ⟨6, by decide, h9⟩
            · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
              · rcases h7 with h7 | h7 | h7 | h7 | h7 | h7 | h7
                · exact colour538 M hbase ⟨0, by decide, h7⟩
                · exact colour281 M hbase ⟨8, by decide, h0⟩ ⟨1, by decide, h7⟩
                · exact colour281 M hbase ⟨8, by decide, h0⟩ ⟨2, by decide, h7⟩
                · exact colour281 M hbase ⟨8, by decide, h0⟩ ⟨5, by decide, h7⟩
                · exact colour281 M hbase ⟨8, by decide, h0⟩ ⟨6, by decide, h7⟩
                · exact colour538 M hbase ⟨8, by decide, h7⟩
                · exact colour281 M hbase ⟨8, by decide, h0⟩ ⟨9, by decide, h7⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨1, by decide, h3⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨2, by decide, h3⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨5, by decide, h3⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨6, by decide, h3⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨7, by decide, h3⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨9, by decide, h3⟩
            · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
              · rcases h8 with h8 | h8 | h8 | h8 | h8 | h8 | h8
                · exact colour53 M hbase ⟨4, by decide, h2⟩ ⟨1, by decide, h8⟩
                · exact colour51 M hbase ⟨0, by decide, h1⟩ ⟨2, by decide, h8⟩ ⟨6, by decide, h9⟩
                · exact colour51 M hbase ⟨0, by decide, h1⟩ ⟨3, by decide, h8⟩ ⟨6, by decide, h9⟩
                · exact colour529 M hbase ⟨9, by decide, h0⟩ ⟨5, by decide, h8⟩
                · exact colour51 M hbase ⟨0, by decide, h1⟩ ⟨6, by decide, h8⟩ ⟨6, by decide, h9⟩
                · exact colour51 M hbase ⟨0, by decide, h1⟩ ⟨7, by decide, h8⟩ ⟨6, by decide, h9⟩
                · exact colour51 M hbase ⟨0, by decide, h1⟩ ⟨9, by decide, h8⟩ ⟨6, by decide, h9⟩
              · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨1, by decide, h3⟩
              · exact colour307 M hbase ⟨0, by decide, h1⟩ ⟨2, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour785 M hbase ⟨9, by decide, h0⟩ ⟨5, by decide, h3⟩
              · exact colour307 M hbase ⟨0, by decide, h1⟩ ⟨6, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour307 M hbase ⟨0, by decide, h1⟩ ⟨7, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour307 M hbase ⟨0, by decide, h1⟩ ⟨9, by decide, h3⟩ ⟨6, by decide, h9⟩
          · exact colour656 M hbase ⟨7, by decide, h9⟩
          · exact colour924 M hbase ⟨0, by decide, h1⟩ ⟨8, by decide, h9⟩
        · exact colour144 M hbase ⟨7, by decide, h4⟩
        · exact colour272 M hbase a3 ⟨8, by decide, h4⟩
      · exact colour666 M hbase ⟨5, by decide, h2⟩
      · exact colour666 M hbase ⟨6, by decide, h2⟩
      · exact colour666 M hbase ⟨8, by decide, h2⟩
      · rcases h4 with h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact colour154 M hbase ⟨9, by decide, h2⟩ ⟨1, by decide, h4⟩
        · exact colour148 M hbase ⟨2, by decide, h4⟩
        · exact colour24 M hbase ⟨3, by decide, h4⟩ a7
        · exact colour180 M hbase ⟨5, by decide, h4⟩
        · rcases h9 with h9 | h9 | h9 | h9 | h9 | h9 | h9
          · exact colour443 M hbase ⟨9, by decide, h2⟩ ⟨2, by decide, h9⟩
          · exact colour668 M hbase ⟨0, by decide, h1⟩ ⟨3, by decide, h9⟩
          · exact colour528 M hbase ⟨4, by decide, h9⟩
          · exact colour564 M hbase ⟨9, by decide, h2⟩ ⟨5, by decide, h9⟩
          · exact colour443 M hbase ⟨9, by decide, h2⟩ ⟨6, by decide, h9⟩
          · exact colour656 M hbase ⟨7, by decide, h9⟩
          · exact colour924 M hbase ⟨0, by decide, h1⟩ ⟨8, by decide, h9⟩
        · exact colour144 M hbase ⟨7, by decide, h4⟩
        · exact colour272 M hbase a3 ⟨8, by decide, h4⟩
    · exact colour662 M hbase ⟨5, by decide, h6⟩
    · rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2
      · exact colour666 M hbase ⟨0, by decide, h2⟩
      · exact colour534 M hbase ⟨1, by decide, h2⟩ ⟨7, by decide, h6⟩
      · exact colour534 M hbase ⟨4, by decide, h2⟩ ⟨7, by decide, h6⟩
      · exact colour566 M hbase ⟨5, by decide, h2⟩ ⟨7, by decide, h6⟩
      · exact colour666 M hbase ⟨6, by decide, h2⟩
      · exact colour666 M hbase ⟨8, by decide, h2⟩
      · exact colour534 M hbase ⟨9, by decide, h2⟩ ⟨7, by decide, h6⟩
    · exact colour662 M hbase ⟨8, by decide, h6⟩
    · rcases h9 with h9 | h9 | h9 | h9 | h9 | h9 | h9
      · exact colour660 M hbase ⟨2, by decide, h9⟩
      · exact colour668 M hbase ⟨0, by decide, h1⟩ ⟨3, by decide, h9⟩
      · exact colour528 M hbase ⟨4, by decide, h9⟩
      · exact colour692 M hbase ⟨5, by decide, h9⟩
      · exact colour447 M hbase ⟨9, by decide, h6⟩ ⟨6, by decide, h9⟩
      · exact colour656 M hbase ⟨7, by decide, h9⟩
      · exact colour924 M hbase ⟨0, by decide, h1⟩ ⟨8, by decide, h9⟩
  · exact colour530 M hbase ⟨4, by decide, h1⟩
  · exact colour562 M hbase ⟨5, by decide, h1⟩
  · exact colour445 M hbase ⟨6, by decide, h1⟩
  · exact colour658 M hbase ⟨7, by decide, h1⟩
  · rcases h6 with h6 | h6 | h6 | h6 | h6 | h6 | h6
    · exact colour662 M hbase ⟨0, by decide, h6⟩
    · exact colour662 M hbase ⟨3, by decide, h6⟩
    · rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2
      · exact colour666 M hbase ⟨0, by decide, h2⟩
      · rcases h4 with h4 | h4 | h4 | h4 | h4 | h4 | h4
        · rcases h9 with h9 | h9 | h9 | h9 | h9 | h9 | h9
          · exact colour660 M hbase ⟨2, by decide, h9⟩
          · exact colour664 M hbase ⟨1, by decide, h2⟩ ⟨3, by decide, h9⟩
          · exact colour528 M hbase ⟨4, by decide, h9⟩
          · exact colour692 M hbase ⟨5, by decide, h9⟩
          · rcases h0 with h0 | h0 | h0 | h0 | h0 | h0 | h0
            · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨0, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour437 M hbase ⟨1, by decide, h3⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨2, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨5, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨6, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨7, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨9, by decide, h3⟩ ⟨1, by decide, h4⟩
            · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨0, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour405 M hbase ⟨2, by decide, h0⟩ ⟨1, by decide, h3⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨2, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨5, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨6, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨7, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨9, by decide, h3⟩ ⟨1, by decide, h4⟩
            · exact colour409 M hbase ⟨3, by decide, h0⟩ ⟨1, by decide, h2⟩
            · exact colour17 M hbase ⟨4, by decide, h0⟩ a8
            · exact colour409 M hbase ⟨7, by decide, h0⟩ ⟨1, by decide, h2⟩
            · exact colour409 M hbase ⟨8, by decide, h0⟩ ⟨1, by decide, h2⟩
            · exact colour921 M hbase ⟨9, by decide, h0⟩ ⟨1, by decide, h2⟩
          · exact colour656 M hbase ⟨7, by decide, h9⟩
          · exact colour920 M hbase ⟨1, by decide, h2⟩ ⟨8, by decide, h9⟩
        · exact colour148 M hbase ⟨2, by decide, h4⟩
        · exact colour24 M hbase ⟨3, by decide, h4⟩ a7
        · exact colour180 M hbase ⟨5, by decide, h4⟩
        · rcases h9 with h9 | h9 | h9 | h9 | h9 | h9 | h9
          · exact colour660 M hbase ⟨2, by decide, h9⟩
          · exact colour664 M hbase ⟨1, by decide, h2⟩ ⟨3, by decide, h9⟩
          · exact colour528 M hbase ⟨4, by decide, h9⟩
          · exact colour692 M hbase ⟨5, by decide, h9⟩
          · rcases h0 with h0 | h0 | h0 | h0 | h0 | h0 | h0
            · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
              · exact colour786 M hbase ⟨8, by decide, h1⟩ ⟨0, by decide, h3⟩
              · exact colour437 M hbase ⟨1, by decide, h3⟩
              · exact colour275 M hbase ⟨1, by decide, h0⟩ ⟨8, by decide, h1⟩ ⟨2, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour275 M hbase ⟨1, by decide, h0⟩ ⟨8, by decide, h1⟩ ⟨5, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour275 M hbase ⟨1, by decide, h0⟩ ⟨8, by decide, h1⟩ ⟨6, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour275 M hbase ⟨1, by decide, h0⟩ ⟨8, by decide, h1⟩ ⟨7, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour275 M hbase ⟨1, by decide, h0⟩ ⟨8, by decide, h1⟩ ⟨9, by decide, h3⟩ ⟨6, by decide, h9⟩
            · rcases h8 with h8 | h8 | h8 | h8 | h8 | h8 | h8
              · exact colour149 M hbase ⟨2, by decide, h0⟩ ⟨1, by decide, h8⟩
              · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
                · exact colour786 M hbase ⟨8, by decide, h1⟩ ⟨0, by decide, h3⟩
                · exact colour405 M hbase ⟨2, by decide, h0⟩ ⟨1, by decide, h3⟩
                · exact colour307 M hbase ⟨8, by decide, h1⟩ ⟨2, by decide, h3⟩ ⟨6, by decide, h9⟩
                · exact colour405 M hbase ⟨2, by decide, h0⟩ ⟨5, by decide, h3⟩
                · exact colour307 M hbase ⟨8, by decide, h1⟩ ⟨6, by decide, h3⟩ ⟨6, by decide, h9⟩
                · exact colour307 M hbase ⟨8, by decide, h1⟩ ⟨7, by decide, h3⟩ ⟨6, by decide, h9⟩
                · exact colour307 M hbase ⟨8, by decide, h1⟩ ⟨9, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour149 M hbase ⟨2, by decide, h0⟩ ⟨3, by decide, h8⟩
              · exact colour149 M hbase ⟨2, by decide, h0⟩ ⟨5, by decide, h8⟩
              · exact colour149 M hbase ⟨2, by decide, h0⟩ ⟨6, by decide, h8⟩
              · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
                · exact colour786 M hbase ⟨8, by decide, h1⟩ ⟨0, by decide, h3⟩
                · exact colour405 M hbase ⟨2, by decide, h0⟩ ⟨1, by decide, h3⟩
                · exact colour307 M hbase ⟨8, by decide, h1⟩ ⟨2, by decide, h3⟩ ⟨6, by decide, h9⟩
                · exact colour405 M hbase ⟨2, by decide, h0⟩ ⟨5, by decide, h3⟩
                · exact colour307 M hbase ⟨8, by decide, h1⟩ ⟨6, by decide, h3⟩ ⟨6, by decide, h9⟩
                · exact colour307 M hbase ⟨8, by decide, h1⟩ ⟨7, by decide, h3⟩ ⟨6, by decide, h9⟩
                · exact colour307 M hbase ⟨8, by decide, h1⟩ ⟨9, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour149 M hbase ⟨2, by decide, h0⟩ ⟨9, by decide, h8⟩
            · exact colour409 M hbase ⟨3, by decide, h0⟩ ⟨1, by decide, h2⟩
            · exact colour17 M hbase ⟨4, by decide, h0⟩ a8
            · exact colour409 M hbase ⟨7, by decide, h0⟩ ⟨1, by decide, h2⟩
            · exact colour409 M hbase ⟨8, by decide, h0⟩ ⟨1, by decide, h2⟩
            · exact colour921 M hbase ⟨9, by decide, h0⟩ ⟨1, by decide, h2⟩
          · exact colour656 M hbase ⟨7, by decide, h9⟩
          · exact colour920 M hbase ⟨1, by decide, h2⟩ ⟨8, by decide, h9⟩
        · exact colour144 M hbase ⟨7, by decide, h4⟩
        · exact colour272 M hbase a3 ⟨8, by decide, h4⟩
      · rcases h4 with h4 | h4 | h4 | h4 | h4 | h4 | h4
        · rcases h9 with h9 | h9 | h9 | h9 | h9 | h9 | h9
          · exact colour532 M hbase ⟨4, by decide, h2⟩ ⟨2, by decide, h9⟩
          · exact colour668 M hbase ⟨8, by decide, h1⟩ ⟨3, by decide, h9⟩
          · exact colour528 M hbase ⟨4, by decide, h9⟩
          · exact colour564 M hbase ⟨4, by decide, h2⟩ ⟨5, by decide, h9⟩
          · rcases h0 with h0 | h0 | h0 | h0 | h0 | h0 | h0
            · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨0, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨1, by decide, h3⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨2, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨5, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨6, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨7, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨9, by decide, h3⟩ ⟨1, by decide, h4⟩
            · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨0, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour277 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨1, by decide, h3⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨2, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨5, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨6, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨7, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨9, by decide, h3⟩ ⟨1, by decide, h4⟩
            · rcases h7 with h7 | h7 | h7 | h7 | h7 | h7 | h7
              · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨0, by decide, h7⟩
              · exact colour281 M hbase ⟨3, by decide, h0⟩ ⟨1, by decide, h7⟩
              · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨2, by decide, h7⟩
              · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨5, by decide, h7⟩
              · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨6, by decide, h7⟩
              · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨8, by decide, h7⟩
              · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨9, by decide, h7⟩
            · exact colour17 M hbase ⟨4, by decide, h0⟩ a8
            · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨0, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨1, by decide, h3⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨2, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨5, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨6, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨7, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨9, by decide, h3⟩ ⟨1, by decide, h4⟩
            · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨0, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨1, by decide, h3⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨2, by decide, h3⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨5, by decide, h3⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨6, by decide, h3⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨7, by decide, h3⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨9, by decide, h3⟩
            · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨0, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨1, by decide, h3⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨2, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨5, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨6, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨7, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨9, by decide, h3⟩ ⟨1, by decide, h4⟩
          · exact colour656 M hbase ⟨7, by decide, h9⟩
          · rcases h0 with h0 | h0 | h0 | h0 | h0 | h0 | h0
            · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨0, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨1, by decide, h3⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨2, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨5, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨6, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨7, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨9, by decide, h3⟩ ⟨1, by decide, h4⟩
            · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨0, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour277 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨1, by decide, h3⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨2, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨5, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨6, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨7, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨9, by decide, h3⟩ ⟨1, by decide, h4⟩
            · rcases h7 with h7 | h7 | h7 | h7 | h7 | h7 | h7
              · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨0, by decide, h7⟩
              · exact colour281 M hbase ⟨3, by decide, h0⟩ ⟨1, by decide, h7⟩
              · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨2, by decide, h7⟩
              · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨5, by decide, h7⟩
              · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨6, by decide, h7⟩
              · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨8, by decide, h7⟩
              · exact colour26 M hbase ⟨1, by decide, h4⟩ ⟨9, by decide, h7⟩
            · exact colour17 M hbase ⟨4, by decide, h0⟩ a8
            · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨0, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨1, by decide, h3⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨2, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨5, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨6, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨7, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨9, by decide, h3⟩ ⟨1, by decide, h4⟩
            · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨0, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨1, by decide, h3⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨2, by decide, h3⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨5, by decide, h3⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨6, by decide, h3⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨7, by decide, h3⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨9, by decide, h3⟩
            · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨0, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨1, by decide, h3⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨2, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨5, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨6, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨7, by decide, h3⟩ ⟨1, by decide, h4⟩
              · exact colour274 M hbase ⟨8, by decide, h1⟩ ⟨9, by decide, h3⟩ ⟨1, by decide, h4⟩
        · exact colour20 M hbase ⟨4, by decide, h2⟩ ⟨2, by decide, h4⟩
        · exact colour24 M hbase ⟨3, by decide, h4⟩ a7
        · exact colour52 M hbase ⟨4, by decide, h2⟩ ⟨5, by decide, h4⟩
        · rcases h9 with h9 | h9 | h9 | h9 | h9 | h9 | h9
          · exact colour532 M hbase ⟨4, by decide, h2⟩ ⟨2, by decide, h9⟩
          · exact colour668 M hbase ⟨8, by decide, h1⟩ ⟨3, by decide, h9⟩
          · exact colour528 M hbase ⟨4, by decide, h9⟩
          · exact colour564 M hbase ⟨4, by decide, h2⟩ ⟨5, by decide, h9⟩
          · rcases h0 with h0 | h0 | h0 | h0 | h0 | h0 | h0
            · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
              · exact colour786 M hbase ⟨8, by decide, h1⟩ ⟨0, by decide, h3⟩
              · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨1, by decide, h3⟩
              · exact colour275 M hbase ⟨1, by decide, h0⟩ ⟨8, by decide, h1⟩ ⟨2, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour275 M hbase ⟨1, by decide, h0⟩ ⟨8, by decide, h1⟩ ⟨5, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour275 M hbase ⟨1, by decide, h0⟩ ⟨8, by decide, h1⟩ ⟨6, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour275 M hbase ⟨1, by decide, h0⟩ ⟨8, by decide, h1⟩ ⟨7, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour275 M hbase ⟨1, by decide, h0⟩ ⟨8, by decide, h1⟩ ⟨9, by decide, h3⟩ ⟨6, by decide, h9⟩
            · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
              · exact colour786 M hbase ⟨8, by decide, h1⟩ ⟨0, by decide, h3⟩
              · exact colour277 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨1, by decide, h3⟩
              · exact colour307 M hbase ⟨8, by decide, h1⟩ ⟨2, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour277 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨5, by decide, h3⟩
              · exact colour277 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨6, by decide, h3⟩
              · exact colour277 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨7, by decide, h3⟩
              · exact colour277 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨9, by decide, h3⟩
            · rcases h7 with h7 | h7 | h7 | h7 | h7 | h7 | h7
              · exact colour538 M hbase ⟨0, by decide, h7⟩
              · exact colour281 M hbase ⟨3, by decide, h0⟩ ⟨1, by decide, h7⟩
              · exact colour281 M hbase ⟨3, by decide, h0⟩ ⟨2, by decide, h7⟩
              · exact colour281 M hbase ⟨3, by decide, h0⟩ ⟨5, by decide, h7⟩
              · exact colour281 M hbase ⟨3, by decide, h0⟩ ⟨6, by decide, h7⟩
              · exact colour538 M hbase ⟨8, by decide, h7⟩
              · exact colour281 M hbase ⟨3, by decide, h0⟩ ⟨9, by decide, h7⟩
            · exact colour17 M hbase ⟨4, by decide, h0⟩ a8
            · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
              · exact colour786 M hbase ⟨8, by decide, h1⟩ ⟨0, by decide, h3⟩
              · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨1, by decide, h3⟩
              · exact colour307 M hbase ⟨8, by decide, h1⟩ ⟨2, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour401 M hbase ⟨7, by decide, h0⟩ ⟨5, by decide, h3⟩
              · exact colour307 M hbase ⟨8, by decide, h1⟩ ⟨6, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour307 M hbase ⟨8, by decide, h1⟩ ⟨7, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour307 M hbase ⟨8, by decide, h1⟩ ⟨9, by decide, h3⟩ ⟨6, by decide, h9⟩
            · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
              · exact colour786 M hbase ⟨8, by decide, h1⟩ ⟨0, by decide, h3⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨1, by decide, h3⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨2, by decide, h3⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨5, by decide, h3⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨6, by decide, h3⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨7, by decide, h3⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨9, by decide, h3⟩
            · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
              · exact colour786 M hbase ⟨8, by decide, h1⟩ ⟨0, by decide, h3⟩
              · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨1, by decide, h3⟩
              · exact colour307 M hbase ⟨8, by decide, h1⟩ ⟨2, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour785 M hbase ⟨9, by decide, h0⟩ ⟨5, by decide, h3⟩
              · exact colour307 M hbase ⟨8, by decide, h1⟩ ⟨6, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour307 M hbase ⟨8, by decide, h1⟩ ⟨7, by decide, h3⟩ ⟨6, by decide, h9⟩
              · exact colour307 M hbase ⟨8, by decide, h1⟩ ⟨9, by decide, h3⟩ ⟨6, by decide, h9⟩
          · exact colour656 M hbase ⟨7, by decide, h9⟩
          · rcases h0 with h0 | h0 | h0 | h0 | h0 | h0 | h0
            · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
              · exact colour784 M hbase ⟨0, by decide, h3⟩ ⟨8, by decide, h9⟩
              · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨1, by decide, h3⟩
              · exact colour784 M hbase ⟨2, by decide, h3⟩ ⟨8, by decide, h9⟩
              · exact colour784 M hbase ⟨5, by decide, h3⟩ ⟨8, by decide, h9⟩
              · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨6, by decide, h3⟩
              · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨7, by decide, h3⟩
              · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨9, by decide, h3⟩
            · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
              · exact colour784 M hbase ⟨0, by decide, h3⟩ ⟨8, by decide, h9⟩
              · exact colour277 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨1, by decide, h3⟩
              · exact colour784 M hbase ⟨2, by decide, h3⟩ ⟨8, by decide, h9⟩
              · exact colour277 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨5, by decide, h3⟩
              · exact colour277 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨6, by decide, h3⟩
              · exact colour277 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨7, by decide, h3⟩
              · exact colour277 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨9, by decide, h3⟩
            · rcases h7 with h7 | h7 | h7 | h7 | h7 | h7 | h7
              · exact colour538 M hbase ⟨0, by decide, h7⟩
              · exact colour281 M hbase ⟨3, by decide, h0⟩ ⟨1, by decide, h7⟩
              · exact colour281 M hbase ⟨3, by decide, h0⟩ ⟨2, by decide, h7⟩
              · exact colour281 M hbase ⟨3, by decide, h0⟩ ⟨5, by decide, h7⟩
              · exact colour281 M hbase ⟨3, by decide, h0⟩ ⟨6, by decide, h7⟩
              · exact colour538 M hbase ⟨8, by decide, h7⟩
              · exact colour281 M hbase ⟨3, by decide, h0⟩ ⟨9, by decide, h7⟩
            · exact colour17 M hbase ⟨4, by decide, h0⟩ a8
            · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
              · exact colour784 M hbase ⟨0, by decide, h3⟩ ⟨8, by decide, h9⟩
              · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨1, by decide, h3⟩
              · exact colour401 M hbase ⟨7, by decide, h0⟩ ⟨2, by decide, h3⟩
              · exact colour401 M hbase ⟨7, by decide, h0⟩ ⟨5, by decide, h3⟩
              · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨6, by decide, h3⟩
              · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨7, by decide, h3⟩
              · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨9, by decide, h3⟩
            · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
              · exact colour784 M hbase ⟨0, by decide, h3⟩ ⟨8, by decide, h9⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨1, by decide, h3⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨2, by decide, h3⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨5, by decide, h3⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨6, by decide, h3⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨7, by decide, h3⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨9, by decide, h3⟩
            · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
              · exact colour784 M hbase ⟨0, by decide, h3⟩ ⟨8, by decide, h9⟩
              · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨1, by decide, h3⟩
              · exact colour784 M hbase ⟨2, by decide, h3⟩ ⟨8, by decide, h9⟩
              · exact colour784 M hbase ⟨5, by decide, h3⟩ ⟨8, by decide, h9⟩
              · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨6, by decide, h3⟩
              · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨7, by decide, h3⟩
              · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨9, by decide, h3⟩
        · exact colour144 M hbase ⟨7, by decide, h4⟩
        · exact colour272 M hbase a3 ⟨8, by decide, h4⟩
      · exact colour666 M hbase ⟨5, by decide, h2⟩
      · exact colour666 M hbase ⟨6, by decide, h2⟩
      · exact colour666 M hbase ⟨8, by decide, h2⟩
      · rcases h4 with h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact colour154 M hbase ⟨9, by decide, h2⟩ ⟨1, by decide, h4⟩
        · exact colour148 M hbase ⟨2, by decide, h4⟩
        · exact colour24 M hbase ⟨3, by decide, h4⟩ a7
        · exact colour180 M hbase ⟨5, by decide, h4⟩
        · rcases h9 with h9 | h9 | h9 | h9 | h9 | h9 | h9
          · exact colour443 M hbase ⟨9, by decide, h2⟩ ⟨2, by decide, h9⟩
          · exact colour668 M hbase ⟨8, by decide, h1⟩ ⟨3, by decide, h9⟩
          · exact colour528 M hbase ⟨4, by decide, h9⟩
          · exact colour564 M hbase ⟨9, by decide, h2⟩ ⟨5, by decide, h9⟩
          · exact colour443 M hbase ⟨9, by decide, h2⟩ ⟨6, by decide, h9⟩
          · exact colour656 M hbase ⟨7, by decide, h9⟩
          · rcases h0 with h0 | h0 | h0 | h0 | h0 | h0 | h0
            · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
              · exact colour784 M hbase ⟨0, by decide, h3⟩ ⟨8, by decide, h9⟩
              · exact colour437 M hbase ⟨1, by decide, h3⟩
              · exact colour784 M hbase ⟨2, by decide, h3⟩ ⟨8, by decide, h9⟩
              · exact colour784 M hbase ⟨5, by decide, h3⟩ ⟨8, by decide, h9⟩
              · exact colour437 M hbase ⟨6, by decide, h3⟩
              · exact colour784 M hbase ⟨7, by decide, h3⟩ ⟨8, by decide, h9⟩
              · exact colour437 M hbase ⟨9, by decide, h3⟩
            · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
              · exact colour784 M hbase ⟨0, by decide, h3⟩ ⟨8, by decide, h9⟩
              · exact colour405 M hbase ⟨2, by decide, h0⟩ ⟨1, by decide, h3⟩
              · exact colour784 M hbase ⟨2, by decide, h3⟩ ⟨8, by decide, h9⟩
              · exact colour405 M hbase ⟨2, by decide, h0⟩ ⟨5, by decide, h3⟩
              · exact colour405 M hbase ⟨2, by decide, h0⟩ ⟨6, by decide, h3⟩
              · exact colour784 M hbase ⟨7, by decide, h3⟩ ⟨8, by decide, h9⟩
              · exact colour405 M hbase ⟨2, by decide, h0⟩ ⟨9, by decide, h3⟩
            · exact colour409 M hbase ⟨3, by decide, h0⟩ ⟨9, by decide, h2⟩
            · exact colour17 M hbase ⟨4, by decide, h0⟩ a8
            · exact colour409 M hbase ⟨7, by decide, h0⟩ ⟨9, by decide, h2⟩
            · exact colour409 M hbase ⟨8, by decide, h0⟩ ⟨9, by decide, h2⟩
            · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
              · exact colour784 M hbase ⟨0, by decide, h3⟩ ⟨8, by decide, h9⟩
              · exact colour437 M hbase ⟨1, by decide, h3⟩
              · exact colour784 M hbase ⟨2, by decide, h3⟩ ⟨8, by decide, h9⟩
              · exact colour784 M hbase ⟨5, by decide, h3⟩ ⟨8, by decide, h9⟩
              · exact colour437 M hbase ⟨6, by decide, h3⟩
              · exact colour784 M hbase ⟨7, by decide, h3⟩ ⟨8, by decide, h9⟩
              · exact colour437 M hbase ⟨9, by decide, h3⟩
        · exact colour144 M hbase ⟨7, by decide, h4⟩
        · exact colour272 M hbase a3 ⟨8, by decide, h4⟩
    · exact colour662 M hbase ⟨5, by decide, h6⟩
    · rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2
      · exact colour666 M hbase ⟨0, by decide, h2⟩
      · exact colour534 M hbase ⟨1, by decide, h2⟩ ⟨7, by decide, h6⟩
      · exact colour534 M hbase ⟨4, by decide, h2⟩ ⟨7, by decide, h6⟩
      · exact colour566 M hbase ⟨5, by decide, h2⟩ ⟨7, by decide, h6⟩
      · exact colour666 M hbase ⟨6, by decide, h2⟩
      · exact colour666 M hbase ⟨8, by decide, h2⟩
      · exact colour534 M hbase ⟨9, by decide, h2⟩ ⟨7, by decide, h6⟩
    · exact colour662 M hbase ⟨8, by decide, h6⟩
    · rcases h9 with h9 | h9 | h9 | h9 | h9 | h9 | h9
      · exact colour660 M hbase ⟨2, by decide, h9⟩
      · exact colour668 M hbase ⟨8, by decide, h1⟩ ⟨3, by decide, h9⟩
      · exact colour528 M hbase ⟨4, by decide, h9⟩
      · exact colour692 M hbase ⟨5, by decide, h9⟩
      · exact colour447 M hbase ⟨9, by decide, h6⟩ ⟨6, by decide, h9⟩
      · exact colour656 M hbase ⟨7, by decide, h9⟩
      · rcases h4 with h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact colour150 M hbase ⟨1, by decide, h4⟩ ⟨9, by decide, h6⟩
        · exact colour148 M hbase ⟨2, by decide, h4⟩
        · exact colour24 M hbase ⟨3, by decide, h4⟩ a7
        · exact colour180 M hbase ⟨5, by decide, h4⟩
        · rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2
          · exact colour666 M hbase ⟨0, by decide, h2⟩
          · exact colour920 M hbase ⟨1, by decide, h2⟩ ⟨8, by decide, h9⟩
          · rcases h0 with h0 | h0 | h0 | h0 | h0 | h0 | h0
            · rcases h8 with h8 | h8 | h8 | h8 | h8 | h8 | h8
              · exact colour53 M hbase ⟨4, by decide, h2⟩ ⟨1, by decide, h8⟩
              · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
                · exact colour784 M hbase ⟨0, by decide, h3⟩ ⟨8, by decide, h9⟩
                · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨1, by decide, h3⟩
                · exact colour784 M hbase ⟨2, by decide, h3⟩ ⟨8, by decide, h9⟩
                · exact colour784 M hbase ⟨5, by decide, h3⟩ ⟨8, by decide, h9⟩
                · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨6, by decide, h3⟩
                · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨7, by decide, h3⟩
                · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨9, by decide, h3⟩
              · exact colour23 M hbase ⟨1, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨9, by decide, h6⟩ ⟨3, by decide, h8⟩ ⟨8, by decide, h9⟩
              · exact colour23 M hbase ⟨1, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨9, by decide, h6⟩ ⟨5, by decide, h8⟩ ⟨8, by decide, h9⟩
              · exact colour23 M hbase ⟨1, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨9, by decide, h6⟩ ⟨6, by decide, h8⟩ ⟨8, by decide, h9⟩
              · exact colour23 M hbase ⟨1, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨9, by decide, h6⟩ ⟨7, by decide, h8⟩ ⟨8, by decide, h9⟩
              · exact colour23 M hbase ⟨1, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨9, by decide, h6⟩ ⟨9, by decide, h8⟩ ⟨8, by decide, h9⟩
            · rcases h8 with h8 | h8 | h8 | h8 | h8 | h8 | h8
              · exact colour21 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨1, by decide, h8⟩
              · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
                · exact colour784 M hbase ⟨0, by decide, h3⟩ ⟨8, by decide, h9⟩
                · exact colour277 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨1, by decide, h3⟩
                · exact colour784 M hbase ⟨2, by decide, h3⟩ ⟨8, by decide, h9⟩
                · exact colour277 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨5, by decide, h3⟩
                · exact colour277 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨6, by decide, h3⟩
                · exact colour277 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨7, by decide, h3⟩
                · exact colour277 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨9, by decide, h3⟩
              · exact colour21 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨3, by decide, h8⟩
              · exact colour21 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨5, by decide, h8⟩
              · exact colour21 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨6, by decide, h8⟩
              · exact colour21 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨7, by decide, h8⟩
              · exact colour21 M hbase ⟨2, by decide, h0⟩ ⟨4, by decide, h2⟩ ⟨9, by decide, h8⟩
            · rcases h8 with h8 | h8 | h8 | h8 | h8 | h8 | h8
              · exact colour53 M hbase ⟨4, by decide, h2⟩ ⟨1, by decide, h8⟩
              · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
                · exact colour784 M hbase ⟨0, by decide, h3⟩ ⟨8, by decide, h9⟩
                · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨1, by decide, h3⟩
                · exact colour784 M hbase ⟨2, by decide, h3⟩ ⟨8, by decide, h9⟩
                · exact colour784 M hbase ⟨5, by decide, h3⟩ ⟨8, by decide, h9⟩
                · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨6, by decide, h3⟩
                · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨7, by decide, h3⟩
                · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨9, by decide, h3⟩
              · exact colour53 M hbase ⟨4, by decide, h2⟩ ⟨3, by decide, h8⟩
              · exact colour157 M hbase ⟨3, by decide, h0⟩ ⟨8, by decide, h1⟩ ⟨5, by decide, h8⟩
              · exact colour53 M hbase ⟨4, by decide, h2⟩ ⟨6, by decide, h8⟩
              · exact colour53 M hbase ⟨4, by decide, h2⟩ ⟨7, by decide, h8⟩
              · exact colour53 M hbase ⟨4, by decide, h2⟩ ⟨9, by decide, h8⟩
            · exact colour17 M hbase ⟨4, by decide, h0⟩ a8
            · rcases h8 with h8 | h8 | h8 | h8 | h8 | h8 | h8
              · exact colour53 M hbase ⟨4, by decide, h2⟩ ⟨1, by decide, h8⟩
              · exact colour145 M hbase ⟨7, by decide, h0⟩ ⟨2, by decide, h8⟩
              · exact colour53 M hbase ⟨4, by decide, h2⟩ ⟨3, by decide, h8⟩
              · exact colour145 M hbase ⟨7, by decide, h0⟩ ⟨5, by decide, h8⟩
              · exact colour53 M hbase ⟨4, by decide, h2⟩ ⟨6, by decide, h8⟩
              · exact colour53 M hbase ⟨4, by decide, h2⟩ ⟨7, by decide, h8⟩
              · exact colour53 M hbase ⟨4, by decide, h2⟩ ⟨9, by decide, h8⟩
            · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
              · exact colour784 M hbase ⟨0, by decide, h3⟩ ⟨8, by decide, h9⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨1, by decide, h3⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨2, by decide, h3⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨5, by decide, h3⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨6, by decide, h3⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨7, by decide, h3⟩
              · exact colour273 M hbase ⟨8, by decide, h0⟩ ⟨9, by decide, h3⟩
            · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
              · exact colour784 M hbase ⟨0, by decide, h3⟩ ⟨8, by decide, h9⟩
              · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨1, by decide, h3⟩
              · exact colour784 M hbase ⟨2, by decide, h3⟩ ⟨8, by decide, h9⟩
              · exact colour784 M hbase ⟨5, by decide, h3⟩ ⟨8, by decide, h9⟩
              · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨6, by decide, h3⟩
              · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨7, by decide, h3⟩
              · exact colour309 M hbase ⟨4, by decide, h2⟩ ⟨9, by decide, h3⟩
          · exact colour666 M hbase ⟨5, by decide, h2⟩
          · exact colour666 M hbase ⟨6, by decide, h2⟩
          · exact colour666 M hbase ⟨8, by decide, h2⟩
          · rcases h0 with h0 | h0 | h0 | h0 | h0 | h0 | h0
            · rcases h8 with h8 | h8 | h8 | h8 | h8 | h8 | h8
              · exact colour181 M hbase ⟨1, by decide, h8⟩
              · exact colour155 M hbase ⟨1, by decide, h0⟩ ⟨9, by decide, h2⟩ ⟨2, by decide, h8⟩ ⟨8, by decide, h9⟩
              · exact colour151 M hbase ⟨1, by decide, h0⟩ ⟨9, by decide, h6⟩ ⟨3, by decide, h8⟩ ⟨8, by decide, h9⟩
              · exact colour151 M hbase ⟨1, by decide, h0⟩ ⟨9, by decide, h6⟩ ⟨5, by decide, h8⟩ ⟨8, by decide, h9⟩
              · exact colour151 M hbase ⟨1, by decide, h0⟩ ⟨9, by decide, h6⟩ ⟨6, by decide, h8⟩ ⟨8, by decide, h9⟩
              · exact colour565 M hbase ⟨9, by decide, h2⟩ ⟨7, by decide, h8⟩
              · exact colour151 M hbase ⟨1, by decide, h0⟩ ⟨9, by decide, h6⟩ ⟨9, by decide, h8⟩ ⟨8, by decide, h9⟩
            · rcases h8 with h8 | h8 | h8 | h8 | h8 | h8 | h8
              · exact colour149 M hbase ⟨2, by decide, h0⟩ ⟨1, by decide, h8⟩
              · exact colour187 M hbase ⟨9, by decide, h2⟩ ⟨2, by decide, h8⟩ ⟨8, by decide, h9⟩
              · exact colour149 M hbase ⟨2, by decide, h0⟩ ⟨3, by decide, h8⟩
              · exact colour149 M hbase ⟨2, by decide, h0⟩ ⟨5, by decide, h8⟩
              · exact colour149 M hbase ⟨2, by decide, h0⟩ ⟨6, by decide, h8⟩
              · exact colour533 M hbase ⟨2, by decide, h0⟩ ⟨9, by decide, h2⟩ ⟨7, by decide, h8⟩
              · exact colour149 M hbase ⟨2, by decide, h0⟩ ⟨9, by decide, h8⟩
            · exact colour409 M hbase ⟨3, by decide, h0⟩ ⟨9, by decide, h2⟩
            · exact colour17 M hbase ⟨4, by decide, h0⟩ a8
            · exact colour409 M hbase ⟨7, by decide, h0⟩ ⟨9, by decide, h2⟩
            · exact colour409 M hbase ⟨8, by decide, h0⟩ ⟨9, by decide, h2⟩
            · rcases h8 with h8 | h8 | h8 | h8 | h8 | h8 | h8
              · exact colour181 M hbase ⟨1, by decide, h8⟩
              · exact colour187 M hbase ⟨9, by decide, h2⟩ ⟨2, by decide, h8⟩ ⟨8, by decide, h9⟩
              · exact colour181 M hbase ⟨3, by decide, h8⟩
              · exact colour529 M hbase ⟨9, by decide, h0⟩ ⟨5, by decide, h8⟩
              · exact colour181 M hbase ⟨6, by decide, h8⟩
              · exact colour529 M hbase ⟨9, by decide, h0⟩ ⟨7, by decide, h8⟩
              · exact colour181 M hbase ⟨9, by decide, h8⟩
        · exact colour144 M hbase ⟨7, by decide, h4⟩
        · exact colour272 M hbase a3 ⟨8, by decide, h4⟩
  · exact colour445 M hbase ⟨9, by decide, h1⟩

end PEqualNP.Outside.L_lib_28963

theorem PEqualNP.Outside.L_lib_28963 : (let N : List (List ℕ) := [[5, 6], [2, 3], [3, 7], [4, 8], [0, 9], [1, 2, 6], [1, 2], [3, 4], [0, 4], [0, 1]]
∀ M : List (List ℕ), M.length = 10 →
  (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  change ∀ M : List (List ℕ), M.length = 10 →
    (∀ vertex : ℕ, vertex < 10 →
      (∀ target ∈ PEqualNP.Outside.L_lib_28963.base.getD vertex [], target ∈ M.getD vertex []) ∧
      (∀ target ∈ M.getD vertex [], target < 10 ∧ target ≠ vertex) ∧
      3 ≤ (M.getD vertex []).toFinset.card) → PEqualNP.Outside.L_lib_28963.Result M
  intro M hlength hgraph
  apply PEqualNP.Outside.L_lib_28963.cover M (fun vertex hvertex => (hgraph vertex hvertex).1)
  · apply PEqualNP.Outside.L_lib_28963.hit_of_card M 0 [1, 2, 3, 4, 7, 8, 9]
      [5, 6].toFinset (hgraph 0 (by decide)).2.2 (by decide)
    intro target htarget
    have hvalid := (hgraph 0 (by decide)).2.1 target htarget
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_toFinset]
    omega
  · apply PEqualNP.Outside.L_lib_28963.hit_of_card M 1 [0, 4, 5, 6, 7, 8, 9]
      [2, 3].toFinset (hgraph 1 (by decide)).2.2 (by decide)
    intro target htarget
    have hvalid := (hgraph 1 (by decide)).2.1 target htarget
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_toFinset]
    omega
  · apply PEqualNP.Outside.L_lib_28963.hit_of_card M 2 [0, 1, 4, 5, 6, 8, 9]
      [3, 7].toFinset (hgraph 2 (by decide)).2.2 (by decide)
    intro target htarget
    have hvalid := (hgraph 2 (by decide)).2.1 target htarget
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_toFinset]
    omega
  · apply PEqualNP.Outside.L_lib_28963.hit_of_card M 3 [0, 1, 2, 5, 6, 7, 9]
      [4, 8].toFinset (hgraph 3 (by decide)).2.2 (by decide)
    intro target htarget
    have hvalid := (hgraph 3 (by decide)).2.1 target htarget
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_toFinset]
    omega
  · apply PEqualNP.Outside.L_lib_28963.hit_of_card M 4 [1, 2, 3, 5, 6, 7, 8]
      [0, 9].toFinset (hgraph 4 (by decide)).2.2 (by decide)
    intro target htarget
    have hvalid := (hgraph 4 (by decide)).2.1 target htarget
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_toFinset]
    omega
  · apply PEqualNP.Outside.L_lib_28963.hit_of_card M 6 [0, 3, 4, 5, 7, 8, 9]
      [1, 2].toFinset (hgraph 6 (by decide)).2.2 (by decide)
    intro target htarget
    have hvalid := (hgraph 6 (by decide)).2.1 target htarget
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_toFinset]
    omega
  · apply PEqualNP.Outside.L_lib_28963.hit_of_card M 7 [0, 1, 2, 5, 6, 8, 9]
      [3, 4].toFinset (hgraph 7 (by decide)).2.2 (by decide)
    intro target htarget
    have hvalid := (hgraph 7 (by decide)).2.1 target htarget
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_toFinset]
    omega
  · apply PEqualNP.Outside.L_lib_28963.hit_of_card M 8 [1, 2, 3, 5, 6, 7, 9]
      [0, 4].toFinset (hgraph 8 (by decide)).2.2 (by decide)
    intro target htarget
    have hvalid := (hgraph 8 (by decide)).2.1 target htarget
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_toFinset]
    omega
  · apply PEqualNP.Outside.L_lib_28963.hit_of_card M 9 [2, 3, 4, 5, 6, 7, 8]
      [0, 1].toFinset (hgraph 9 (by decide)).2.2 (by decide)
    intro target htarget
    have hvalid := (hgraph 9 (by decide)).2.1 target htarget
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_toFinset]
    omega
