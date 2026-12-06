import PEqualNP.Defs
import Mathlib.Data.List.GetD

namespace PEqualNP.Outside.L_lib_25861

def cp : List (List ℕ) :=
  [[1,3,5],[4,7,1],[1,6,9],[12,14,9],[3,17,13],[3,16,14],[18,13,5],[11,21,23],
   [4,22,21],[21,24,19],[27,3,24],[32,27,30],[1,37,35],[18,36,39],[28,39,25],
   [3,32,34],[30,29,8],[26,28,11],[3,1,10],[57,55,53],[50,52,57],[44,52,55],
   [58,53,40],[3,60,62],[65,67,51],[1,66,69],[1,71,68],[70,2,62],[61,43,64],
   [60,51,58],[51,3,72],[75,72,49],[44,76,75],[50,76,79],[79,75,77],[48,47,45],
   [3,82,80],[3,83,47],[46,80,41],[44,43,1],[1,42,41],[85,40,2],[1,84,87],
   [1,89,86],[3,92,90],[94,90,41],[3,93,95],[88,2,90]]

def proj : List ℕ :=
  [0,2,4,30,32,22,28,18,26,6,20,12,14,24,12,34,26,18,8,10,32,30,4,28,6,
   24,12,20,22,34,26,18,38,36,8,16,14,20,12,22,18,26,36,8,16,18,26,28]

def masks : List ℕ :=
  [90745445026048,90745445025028,90745445025036,90745445025052,90745445024924,
   90745445025180,90745445024860,90745445548636,90745445550684,90745445549660,
   90745444898396,90745444906588,90745444841052,90745445103196,90745445627484,
   90745444972124,90745444939356,90745445643868,90745445622396,172134771984641,
   172134503549185,172134637766913,172134570658049,172081420437761,172139402496257,
   172130812561665,172113632692481,172079272954113,172135107528961,172134033787137,
   171790268631297,171721549154561,171858988108033,172133866014977,171584110201089,
   171721532377345,175020058872065,172821035616513,173920547244289,172134616795393,
   172135084460289,103965354100993,99567307589889,90771214567681,172959475239170,
   102590731061506,243328219416834,67406358972674]

inductive Tree where
  | leaf (c : ℕ)
  | branch (v : ℕ) (lo hi : Tree)

def tree : Tree :=
  (.branch 1 (.branch 2 (.leaf 0) (.branch 3 (.leaf 1) (.branch 4 (.leaf 2)
    (.branch 5 (.branch 6 (.branch 7 (.leaf 3) (.branch 8 (.leaf 4) (.leaf 5)))
    (.branch 9 (.leaf 6) (.branch 10 (.branch 11 (.leaf 7) (.leaf 8)) (.branch 12
    (.leaf 9) (.branch 13 (.leaf 10) (.branch 14 (.branch 15 (.branch 16 (.leaf 11)
    (.branch 17 (.branch 18 (.leaf 12) (.branch 19 (.leaf 13) (.leaf 14))) (.leaf 15)))
    (.leaf 16)) (.leaf 17))))))) (.leaf 18))))) (.branch 20 (.branch 21 (.branch 22
    (.branch 23 (.branch 24 (.branch 25 (.branch 26 (.branch 27 (.branch 28 (.leaf 19)
    (.leaf 20)) (.leaf 21)) (.branch 29 (.leaf 22) (.branch 30 (.branch 31 (.leaf 23)
    (.branch 32 (.branch 33 (.leaf 24) (.branch 34 (.leaf 25) (.branch 35 (.leaf 26)
    (.leaf 27)))) (.leaf 28))) (.leaf 29)))) (.branch 36 (.leaf 30) (.branch 37
    (.leaf 31) (.branch 38 (.leaf 32) (.branch 39 (.leaf 33) (.leaf 34)))))) (.leaf 35))
    (.branch 40 (.branch 41 (.leaf 36) (.leaf 37)) (.leaf 38))) (.leaf 39)) (.leaf 40))
    (.branch 42 (.leaf 41) (.branch 43 (.leaf 42) (.branch 44 (.leaf 43) (.branch 45
    (.branch 46 (.leaf 44) (.branch 47 (.leaf 45) (.leaf 46))) (.leaf 47)))))))

def lit (A : ℕ → Bool) (x : ℕ) := A (x / 2) != (x % 2 == 1)

def good (C : List ℕ) (A : ℕ → Bool) : Prop :=
  ∃ p, p < C.length ∧ ∃ q, q < C.length ∧ lit A (C.getD p 0) ≠ lit A (C.getD q 0)

def Tree.valid (F : List (List ℕ)) (base : Bool) (path : List (ℕ × Bool)) : Tree → Bool
  | .leaf c => decide (c < F.length) && [false, true].any fun b =>
      (F.getD c []).all fun x => decide ((x / 2, b != (x % 2 == 1)) ∈ path)
  | .branch v l r => l.valid F base ((v,base)::path) && r.valid F base ((v,!base)::path)

theorem invalidAssignment {F : List (List ℕ)} {A : ℕ → Bool} {base : Bool}
    (satisfies : ∀ c, c < F.length → good (F.getD c []) A)
    (t : Tree) (path : List (ℕ × Bool)) (ok : t.valid F base path = true)
    (agrees : ∀ z ∈ path, A z.1 = z.2) : False := by
  induction t generalizing path with
  | leaf c =>
    obtain ⟨hc, b, _, hall⟩ := (Bool.and_eq_true_iff.mp ok)
      |> fun h => And.intro (of_decide_eq_true h.1) (List.any_eq_true.mp h.2)
    have mono (i : ℕ) (hi : i < (F.getD c []).length) :
        lit A ((F.getD c []).getD i 0) = b := by
      let x := (F.getD c []).getD i 0
      have hx : x ∈ F.getD c [] := by
        dsimp [x]; rw [List.getD_eq_getElem _ 0 hi]; exact List.getElem_mem ..
      have hz := agrees _ (of_decide_eq_true (List.all_eq_true.mp hall x hx))
      change A (x / 2) = (b != (x % 2 == 1)) at hz
      change (A (x / 2) != (x % 2 == 1)) = b
      rw [hz]; cases b <;> cases (x % 2 == 1) <;> rfl
    obtain ⟨p,hp,q,hq,hne⟩ := satisfies c hc
    exact hne ((mono p hp).trans (mono q hq).symm)
  | branch v l r ihl ihr =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ok
    by_cases h : A v = base
    · apply ihl _ hl
      simpa only [List.forall_mem_cons] using And.intro h agrees
    · have hn : A v = !base := by cases he : A v <;> cases base <;> simp_all
      apply ihr _ hr
      simpa only [List.forall_mem_cons] using And.intro hn agrees

theorem allFin {n : ℕ} {P : ℕ → Prop} :
    (∀ i, i < n → P i) ↔ ∀ i : Fin n, P i := ⟨fun h i => h i i.isLt, fun h i hi => h ⟨i,hi⟩⟩

theorem exFin {n : ℕ} {P : ℕ → Prop} :
    (∃ i, i < n ∧ P i) ↔ ∃ i : Fin n, P i := by
  constructor
  · rintro ⟨i,hi,h⟩; exact ⟨⟨i,hi⟩,h⟩
  · rintro ⟨i,h⟩; exact ⟨i,i.isLt,h⟩

theorem deletion : ∀ c, c < cp.length → ∀ d, d < cp.length → d ≠ c →
    good (cp.getD d []) ((masks.getD c 0).testBit) := by
  simp only [good, allFin, exFin]
  decide +kernel

end PEqualNP.Outside.L_lib_25861

open PEqualNP.Outside.L_lib_25861

theorem PEqualNP.Outside.L_lib_25861 : (∀ (Cl : List (List ℕ)),
  Cl = [[1, 3, 5], [6, 8, 11], [12, 11, 15], [16, 2, 18], [4, 12, 21], [3, 1, 22], [1, 17, 8], [1, 9, 19], [24, 12, 23], [23, 21, 13], [3, 27, 29], [21, 14, 7], [6, 29, 5], [1, 30, 33], [26, 25, 34], [25, 3, 14], [1, 36, 9], [34, 13, 32], [28, 18, 33], [27, 31, 38], [3, 26, 18], [39, 37, 25], [4, 31, 1], [37, 32, 2]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 48) := by
  intro Cl h
  subst Cl
  refine ⟨cp, fun i => proj.getD i 0, ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, by decide⟩
  · simp only [allFin]
    decide +kernel
  · simp only [allFin, exFin]
    decide +kernel
  · rintro ⟨A, hA⟩
    have ok : ∀ b : Bool, tree.valid cp b [(0,b)] = true := by decide +kernel
    apply invalidAssignment hA tree [(0,A 0)] (ok (A 0))
    simp
  · intro c hc
    exact ⟨_, deletion c hc⟩
  · simp only [allFin, exFin]
    decide +kernel
