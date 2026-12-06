import PEqualNP.Defs
import Mathlib.Data.List.Sublists


namespace PEqualNP.Outside.L_lib_27745_aux
namespace L_lib_27745FoldCert

def rows : List (List Nat) :=
  [[1, 3, 5], [7, 3, 8], [11, 12, 15], [16, 5, 18], [15, 20, 22], [25, 12, 1], [14, 4, 16], [21, 1, 27], [25, 12, 27], [21, 7, 19], [0, 14, 3], [15, 3, 6], [8, 29, 30], [13, 23, 4], [30, 33, 18], [35, 22, 37], [37, 34, 10], [34, 18, 17], [10, 24, 32], [31, 15, 36], [29, 3, 9], [24, 39, 6], [39, 30, 9]]

def occurrences (R : List (List Nat)) (v : Nat) : List Nat :=
  (List.range 23).filter (fun i => (R.getD i []).any (fun lit => lit / 2 == v))

def choices (R : List (List Nat)) (n : Nat) : List (Nat × List Nat) :=
  (List.range n).flatMap (fun v =>
    (((occurrences R v).drop 1).sublists.filter (fun s => !s.isEmpty)).map
      (fun selected => (v, selected)))

def splitRows (R : List (List Nat)) (v fresh : Nat) (selected : List Nat) :
    List (List Nat) :=
  (List.range 23).map (fun i =>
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
  | some a => satRows (splitRows rows cert.varId 20 cert.selected) a
  | none => exceptions.contains (cert.varId, cert.selected)

private def firstEntriesPart0 : List FirstCert := [
  ⟨0, [5], some 136467⟩,
  ⟨0, [7], some 9467⟩,
  ⟨0, [5, 7], some 136467⟩,
  ⟨0, [10], some 387837⟩,
  ⟨0, [5, 10], some 510361⟩,
  ⟨0, [7, 10], some 9467⟩,
  ⟨0, [5, 7, 10], some 518553⟩,
  ⟨1, [1], some 791787⟩,
  ⟨1, [10], some 5734⟩,
  ⟨1, [1, 10], some 5990⟩,
  ⟨1, [11], some 5250⟩,
  ⟨1, [1, 11], some 5250⟩,
  ⟨1, [10, 11], some 5250⟩,
  ⟨1, [1, 10, 11], some 5250⟩,
  ⟨1, [20], some 247059⟩,
  ⟨1, [1, 20], some 518299⟩,
  ⟨1, [10, 20], some 6006⟩,
  ⟨1, [1, 10, 20], some 452923⟩,
  ⟨1, [11, 20], some 5266⟩,
  ⟨1, [1, 11, 20], some 511131⟩,
  ⟨1, [10, 11, 20], some 5266⟩,
  ⟨1, [1, 10, 11, 20], some 518554⟩,
  ⟨2, [3], some 519324⟩,
  ⟨2, [6], some 207774⟩,
  ⟨2, [3, 6], some 518300⟩,
  ⟨2, [13], some 709892⟩,
  ⟨2, [3, 13], some 518300⟩,
  ⟨2, [6, 13], some 207774⟩,
  ⟨2, [3, 6, 13], some 518300⟩,
  ⟨3, [9], some 75418⟩,
  ⟨3, [11], some 8829⟩,
  ⟨3, [9, 11], some 25213⟩
]

private theorem firstEntriesPart0_sound : firstEntriesPart0.all firstEntries_ok = true := by decide

private def firstEntriesPart1 : List FirstCert := [
  ⟨3, [21], some 5274⟩,
  ⟨3, [9, 21], some 5274⟩,
  ⟨3, [11, 21], some 12924⟩,
  ⟨3, [9, 11, 21], some 5884⟩,
  ⟨4, [12], some 230675⟩,
  ⟨4, [20], some 247059⟩,
  ⟨4, [12, 20], some 247059⟩,
  ⟨4, [22], some 801532⟩,
  ⟨4, [12, 22], some 824571⟩,
  ⟨4, [20, 22], some 817916⟩,
  ⟨4, [12, 20, 22], some 1026459⟩,
  ⟨5, [16], some 132411⟩,
  ⟨5, [18], some 916220⟩,
  ⟨5, [16, 18], some 136547⟩,
  ⟨6, [5], some 9466⟩,
  ⟨6, [8], some 1275⟩,
  ⟨6, [5, 8], some 1274⟩,
  ⟨6, [13], some 403707⟩,
  ⟨6, [5, 13], some 9466⟩,
  ⟨6, [8, 13], some 1275⟩,
  ⟨6, [5, 8, 13], some 1275⟩,
  ⟨7, [4], some 8955⟩,
  ⟨7, [6], some 224156⟩,
  ⟨7, [4, 6], some 224156⟩,
  ⟨7, [10], some 518553⟩,
  ⟨7, [4, 10], some 8443⟩,
  ⟨7, [6, 10], some 207772⟩,
  ⟨7, [4, 6, 10], some 8957⟩,
  ⟨7, [11], some 5250⟩,
  ⟨7, [4, 11], some 5250⟩,
  ⟨7, [6, 11], some 5862⟩,
  ⟨7, [4, 6, 11], some 5862⟩
]

private theorem firstEntriesPart1_sound : firstEntriesPart1.all firstEntries_ok = true := by decide

private def firstEntriesPart2 : List FirstCert := [
  ⟨7, [10, 11], some 5315⟩,
  ⟨7, [4, 10, 11], some 5315⟩,
  ⟨7, [6, 10, 11], some 136643⟩,
  ⟨7, [4, 6, 10, 11], some 136643⟩,
  ⟨7, [19], some 652996⟩,
  ⟨7, [4, 19], some 8955⟩,
  ⟨7, [6, 19], some 256924⟩,
  ⟨7, [4, 6, 19], some 256924⟩,
  ⟨7, [10, 19], some 115865⟩,
  ⟨7, [4, 10, 19], some 8443⟩,
  ⟨7, [6, 10, 19], some 224156⟩,
  ⟨7, [4, 6, 10, 19], some 25341⟩,
  ⟨7, [11, 19], some 5250⟩,
  ⟨7, [4, 11, 19], some 5250⟩,
  ⟨7, [6, 11, 19], some 5862⟩,
  ⟨7, [4, 6, 11, 19], some 5862⟩,
  ⟨7, [10, 11, 19], some 5315⟩,
  ⟨7, [4, 10, 11, 19], some 5315⟩,
  ⟨7, [6, 10, 11, 19], some 136643⟩,
  ⟨7, [4, 6, 10, 11, 19], some 136643⟩,
  ⟨8, [6], some 519580⟩,
  ⟨8, [17], some 315⟩,
  ⟨8, [6, 17], some 519580⟩,
  ⟨9, [9], some 75418⟩,
  ⟨9, [14], some 850668⟩,
  ⟨9, [9, 14], some 850684⟩,
  ⟨9, [17], some 223900⟩,
  ⟨9, [9, 17], some 75418⟩,
  ⟨9, [14, 17], some 518812⟩,
  ⟨9, [9, 14, 17], some 511644⟩,
  ⟨10, [7], some 9467⟩,
  ⟨10, [9], some 67227⟩
]

private theorem firstEntriesPart2_sound : firstEntriesPart2.all firstEntries_ok = true := by decide

private def firstEntriesPart3 : List FirstCert := [
  ⟨10, [7, 9], some 9467⟩,
  ⟨11, [13], some 403707⟩,
  ⟨11, [15], some 92828⟩,
  ⟨11, [13, 15], some 11003⟩,
  ⟨12, [8], some 785156⟩,
  ⟨12, [18], some 644965⟩,
  ⟨12, [8, 18], some 916220⟩,
  ⟨12, [21], some 5274⟩,
  ⟨12, [8, 21], some 5274⟩,
  ⟨12, [18, 21], some 5370⟩,
  ⟨12, [8, 18, 21], some 13562⟩,
  ⟨13, [8], some 1047300⟩,
  ⟨14, [20], some 254235⟩,
  ⟨15, [14], some 850684⟩,
  ⟨15, [19], some 652996⟩,
  ⟨15, [14, 19], some 850684⟩,
  ⟨15, [22], some 123493⟩,
  ⟨15, [14, 22], some 57957⟩,
  ⟨15, [19, 22], some 123493⟩,
  ⟨15, [14, 19, 22], some 57957⟩,
  ⟨16, [18], some 916220⟩,
  ⟨17, [16], some 132411⟩,
  ⟨17, [17], some 518812⟩,
  ⟨17, [16, 17], some 223900⟩,
  ⟨18, [16], some 387740⟩,
  ⟨18, [19], some 395579⟩,
  ⟨18, [16, 19], some 330395⟩,
  ⟨19, [22], some 801534⟩
]

private theorem firstEntriesPart3_sound : firstEntriesPart3.all firstEntries_ok = true := by decide

private def firstEntries : List FirstCert := firstEntriesPart0 ++ firstEntriesPart1 ++ firstEntriesPart2 ++ firstEntriesPart3

private theorem firstEntries_sound : firstEntries.all firstEntries_ok = true := by
  simp only [firstEntries, List.all_append, firstEntriesPart0_sound, firstEntriesPart1_sound, firstEntriesPart2_sound, firstEntriesPart3_sound, Bool.true_and]

private theorem first_complete :
    firstEntries.map (fun cert => (cert.varId, cert.selected)) =
      choices rows 20 := by decide

private theorem second_covers (v : Nat) (selected : List Nat)
    (certs : List SatCert)
    (hcomplete : certs.map (fun cert => (cert.varId, cert.selected)) =
      choices (splitRows rows v 20 selected) 21)
    (hsound : certs.all (fun cert =>
      satRows (splitRows (splitRows rows v 20 selected) cert.varId 21 cert.selected)
        cert.assignment) = true) :
    ∀ w selected2, (w, selected2) ∈ choices (splitRows rows v 20 selected) 21 →
      ∃ assignment, satRows
        (splitRows (splitRows rows v 20 selected) w 21 selected2) assignment = true := by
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
    (hchoice : (v, selected) ∈ choices rows 20) :
    (∃ assignment, satRows (splitRows rows v 20 selected) assignment = true) ∨
    (∀ w selected2,
      (w, selected2) ∈ choices (splitRows rows v 20 selected) 21 →
      ∃ assignment,
        satRows (splitRows (splitRows rows v 20 selected) w 21 selected2)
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

end L_lib_27745FoldCert

namespace L_lib_27745FoldKernel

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

theorem two_extra_labels (r : Fin 20 → Fin 23) :
    ∃ v₁ v₂ : Fin 23, v₁ ≠ v₂ ∧
      (∀ x : Fin 20, r x ≠ v₁) ∧
      (∀ x : Fin 20, r x ≠ v₂) := by
  classical
  let s : Finset (Fin 23) := Finset.univ.image r
  have hcard : s.card ≤ 20 := by
    simpa [s] using
      (Finset.card_image_le (s := (Finset.univ : Finset (Fin 20))) (f := r))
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

private def sourceRows : List (List ℕ) := L_lib_27745FoldCert.rows
private def deletionMasks : List ℕ := [5991, 5876, 1211, 803, 8955, 9466, 59, 9467, 1275, 75418, 5990, 5250, 25189, 403963, 66715, 92828, 132411, 315, 1179, 395579, 5860, 5274, 123493]

private theorem sourceDeletion : ∀ c : ℕ, c < sourceRows.length →
    ∃ A : ℕ → Bool, ∀ d : ℕ, d < sourceRows.length → d ≠ c → nae sourceRows A d := by
  exact minCheck_sound sourceRows deletionMasks (by decide)

private def sourceFlat (p : Fin 69) : Fin 20 :=
  ⟨((sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0) / 2, by fin_cases p <;> decide⟩
private def firstPos (x : Fin 20) : Fin 69 :=
  Fin.ofNat 69 (([0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 13, 14, 15, 23, 37, 38, 43, 45, 47, 64] : List ℕ).getD x.val 0)
private theorem sourceFirst (x : Fin 20) : sourceFlat (firstPos x) = x := by
  fin_cases x <;> decide

private theorem sourceRows_injective :
    Function.Injective (fun d : Fin 23 => sourceRows.getD d.val []) := by decide

theorem tight_rows_length {Cp : List (List ℕ)}
    (hbound : Cp.length ≤ 23)
    (rowImage : Fin Cp.length → Fin 23)
    (hsurj : Function.Surjective rowImage) : Cp.length = 23 := by
  have hcard := Fintype.card_le_of_surjective rowImage hsurj
  simp only [Fintype.card_fin] at hcard
  omega


private theorem sourceRows_length : sourceRows.length = 23 := by decide
private theorem sourceRows_ternary (d : Fin 23) :
    (sourceRows.getD d.val []).length = 3 := by fin_cases d <;> decide

private theorem candidate_rows_permutation
    (Cp : List (List ℕ)) (f : ℕ → ℕ)
    (hbad : ¬ ∃ A : ℕ → Bool, ∀ c, c < Cp.length → nae Cp A c)
    (honto : ∀ c, c < Cp.length → ∃ d, d < sourceRows.length ∧
      (Cp.getD c []).map (img f) = sourceRows.getD d [])
    (hbound : Cp.length ≤ 23) :
    ∃ row : Fin Cp.length → Fin 23,
      Function.Bijective row ∧ Cp.length = 23 ∧
      ∀ c, (Cp.getD c.val []).map (img f) =
        sourceRows.getD (row c).val [] := by
  classical
  let im (c : Fin Cp.length) : List ℕ :=
    (Cp.getD c.val []).map (img f)
  let src (d : Fin 23) : List ℕ := sourceRows.getD d.val []
  have honto' : ∀ c : Fin Cp.length, ∃ d : Fin 23, im c = src d := by
    intro c
    obtain ⟨d, hd, heq⟩ := honto c.val c.isLt
    exact ⟨⟨d, by simpa only [sourceRows_length] using hd⟩, heq⟩
  have hcover' : ∀ d : Fin 23, ∃ c : Fin Cp.length, im c = src d := by
    intro d
    obtain ⟨c, hc, heq⟩ := must_cover Cp sourceRows f hbad honto
      sourceDeletion d.val (by simpa only [sourceRows_length] using d.isLt)
    exact ⟨⟨c, hc⟩, heq⟩
  let row (c : Fin Cp.length) : Fin 23 := Classical.choose (honto' c)
  have hrow (c : Fin Cp.length) : im c = src (row c) :=
    Classical.choose_spec (honto' c)
  have hsurj : Function.Surjective row := by
    intro d
    obtain ⟨c, hc⟩ := hcover' d
    refine ⟨c, ?_⟩
    apply sourceRows_injective
    exact (hrow c).symm.trans hc
  have hlen : Cp.length = 23 := tight_rows_length hbound row hsurj
  have hinj : Function.Injective row :=
    ((Fintype.bijective_iff_surjective_and_card row).2
      ⟨hsurj, by simp [hlen]⟩).1
  exact ⟨row, ⟨hinj, hsurj⟩, hlen, hrow⟩


private theorem occ_source_ternary (d : Fin 23) :
    (sourceRows.getD d.val []).length = 3 := by
  fin_cases d <;> decide

private theorem occ_source_var_bound (d : Fin 23) (k : Fin 3) :
    ((sourceRows.getD d.val []).getD k.val 0) / 2 < 20 := by
  fin_cases d <;> fin_cases k <;> decide

private theorem candidate_occurrences
    (Cp : List (List ℕ)) (f : ℕ → ℕ)
    (hsq : (∀ c, c < Cp.length → ∀ k, k < (Cp.getD c []).length →
                (Cp.getD c []).getD k 0 / 2 < Cp.length) ∧
           (∀ v, v < Cp.length → ∃ c, c < Cp.length ∧ ∃ k,
                k < (Cp.getD c []).length ∧ (Cp.getD c []).getD k 0 / 2 = v))
    (row : Fin Cp.length → Fin 23) (hbij : Function.Bijective row)
    (hlen : Cp.length = 23)
    (hrow : ∀ c, (Cp.getD c.val []).map (img f) =
              sourceRows.getD (row c).val []) :
    ∃ (copyFlat : Fin 69 → Fin 23) (base : Fin 23 → Fin 20)
      (rowInv : Fin 23 → Fin Cp.length) (candidateLit : Fin 69 → Nat),
      (∀ d, row (rowInv d) = d) ∧
      (∀ p, candidateLit p =
        (Cp.getD (rowInv ⟨p.val / 3, by omega⟩).val []).getD (p.val % 3) 0) ∧
      (∀ p, img f (candidateLit p) =
        (sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0) ∧
      (∀ p, (copyFlat p).val = candidateLit p / 2) ∧
      (∀ p, base (copyFlat p) = sourceFlat p) ∧
      (∀ v : Fin 23, ∃ p, copyFlat p = v) := by
  classical
  let rowInv (d : Fin 23) : Fin Cp.length := Classical.choose (hbij.2 d)
  have hrowInv (d : Fin 23) : row (rowInv d) = d :=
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
  let orig (p : Fin 69) : Fin 23 := ⟨p.val / 3, by omega⟩
  let col (p : Fin 69) : Fin 3 := ⟨p.val % 3, by omega⟩
  let candidateLit (p : Fin 69) : ℕ :=
    (Cp.getD (rowInv (orig p)).val []).getD (col p).val 0
  have hcol (p : Fin 69) :
      (col p).val < (Cp.getD (rowInv (orig p)).val []).length := by
    rw [hlength (rowInv (orig p))]
    exact (col p).isLt
  have hsquare (p : Fin 69) : candidateLit p / 2 < 23 := by
    have h := hsq.1 (rowInv (orig p)).val (rowInv (orig p)).isLt
      (col p).val (hcol p)
    change candidateLit p / 2 < Cp.length at h
    rw [hlen] at h
    exact h
  let copyFlat (p : Fin 69) : Fin 23 :=
    ⟨candidateLit p / 2, hsquare p⟩
  have hbase_bound (v : Fin 23) : f v.val / 2 < 20 := by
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
      _ < 20 := hsrc
  let base (v : Fin 23) : Fin 20 := ⟨f v.val / 2, hbase_bound v⟩
  have hlookup (p : Fin 69) : img f (candidateLit p) =
      (sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0 := by
    have h := hrow_literal (rowInv (orig p)) (col p).val (hcol p)
    rw [hrowInv (orig p)] at h
    change img f (candidateLit p) =
      (sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0 at h
    exact h
  have hmap (p : Fin 69) : base (copyFlat p) = sourceFlat p := by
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
  have hused (v : Fin 23) : ∃ p : Fin 69, copyFlat p = v := by
    have hv : v.val < Cp.length := by omega
    obtain ⟨c, hc, k, hk, heq⟩ := hsq.2 v.val hv
    let cc : Fin Cp.length := ⟨c, hc⟩
    have hk3 : k < 3 := by
      rw [← hlength cc]
      exact hk
    let p : Fin 69 := ⟨3 * (row cc).val + k, by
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

open L_lib_27745FoldCert

private def copySelected (R : List (List Nat)) (copy : Fin 69 → Fin 23)
    (x : Fin 20) (v : Fin 23) : List Nat :=
  ((occurrences R x.val).drop 1).filter (fun i =>
    decide (∃ p : Fin 69, p.val / 3 = i ∧ copy p = v))

private theorem copySelected_mem_choices
    (R : List (List Nat)) (copy : Fin 69 → Fin 23)
    (x : Fin 20) (v : Fin 23)
    (hocc : ∀ p, copy p = v → p.val / 3 ∈ occurrences R x.val)
    (hfirst : ∃ j tail, occurrences R x.val = j :: tail ∧
      ∀ p, copy p = v → p.val / 3 ≠ j)
    (hused : ∃ p, copy p = v) :
    (x.val, copySelected R copy x v) ∈ choices R 20 := by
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
      decide (∃ q : Fin 69, q.val / 3 = i ∧ copy q = v))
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
    (List.range 20).flatMap (fun y =>
      (((occurrences R y).drop 1).sublists.filter
        (fun s => !s.isEmpty)).map (fun selected => (y, selected)))
  exact List.mem_flatMap.mpr ⟨x.val, List.mem_range.mpr x.isLt, hinMap⟩

private theorem extraCopy_mem_choices
    (R : List (List Nat)) (source : Fin 69 → Fin 20)
    (copy : Fin 69 → Fin 23) (base : Fin 23 → Fin 20)
    (first : Fin 20 → Fin 69) (v : Fin 23)
    (hmap : ∀ p, base (copy p) = source p)
    (hfirstRow : ∃ tail,
      occurrences R (base v).val = (first (base v)).val / 3 :: tail)
    (hfirstUnique : ∀ x p, source p = x →
      p.val / 3 = (first x).val / 3 → p = first x)
    (hextra : ∀ x, copy (first x) ≠ v)
    (hseen : ∀ p, copy p = v →
      p.val / 3 ∈ occurrences R (base v).val)
    (hused : ∃ p, copy p = v) :
    ((base v).val, copySelected R copy (base v) v) ∈ choices R 20 := by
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
    (R : List (List Nat)) (source : Fin 69 → Fin 20)
    (copy : Fin 69 → Fin 23) (base : Fin 23 → Fin 20)
    (first : Fin 20 → Fin 69) (v : Fin 23)
    (hmap : ∀ p, base (copy p) = source p)
    (hfirstSource : ∀ x, source (first x) = x)
    (hfirstRow : ∃ tail,
      occurrences R (base v).val = (first (base v)).val / 3 :: tail)
    (hrowUnique : ∀ x p q, source p = x → source q = x →
      p.val / 3 = q.val / 3 → p = q)
    (hextra : ∀ x, copy (first x) ≠ v)
    (hseen : ∀ p, copy p = v →
      p.val / 3 ∈ occurrences R (base v).val) (p : Fin 69) :
    ((copySelected R copy (base v) v).contains (p.val / 3) &&
      ((source p).val == (base v).val)) = decide (copy p = v) := by
  classical
  let x := base v
  let selected := copySelected R copy x v
  obtain ⟨tail, hhead⟩ := hfirstRow
  have hsource (q : Fin 69) (hq : copy q = v) : source q = x := by
    calc
      source q = base (copy q) := (hmap q).symm
      _ = x := congrArg base hq
  have hlater (q : Fin 69) (hq : copy q = v) :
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
  have hforward (q : Fin 69) :
      q.val / 3 ∈ selected → source q = x → copy q = v := by
    intro hselected hsame
    have htest := (List.mem_filter.mp hselected).2
    obtain ⟨r, hr, hcopy⟩ :
        ∃ r : Fin 69, r.val / 3 = q.val / 3 ∧ copy r = v :=
      of_decide_eq_true htest
    have heq : q = r := hrowUnique x q r hsame (hsource r hcopy) hr.symm
    simpa only [heq] using hcopy
  have hbackward (q : Fin 69) (hq : copy q = v) :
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
    (R₁ : List (List Nat)) (source : Fin 69 → Fin 20)
    (copy : Fin 69 → Fin 23) (base : Fin 23 → Fin 20)
    (first : Fin 20 → Fin 69) (v₁ v₂ : Fin 23)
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
        if copy p = v₁ then 20 else (source p).val)
    (p : Fin 69) :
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
    have h14 : 20 ≠ (base v₂).val := by
      have hb := (base v₂).isLt
      omega
    have h14b : (20 == (base v₂).val) = false := by simp [h14]
    simp only [if_pos h₁, h14b, Bool.and_false]
    simp [h₂]
  · simpa [h₁] using hp

private theorem occ_source_row_var_unique (d : Fin 23) (k l : Fin 3) :
    ((sourceRows.getD d.val []).getD k.val 0) / 2 =
      ((sourceRows.getD d.val []).getD l.val 0) / 2 → k = l := by
  fin_cases d <;> fin_cases k <;> fin_cases l <;> decide

private theorem occ_source_flat_row_unique (x : Fin 20) (p q : Fin 69)
    (hp : sourceFlat p = x) (hq : sourceFlat q = x)
    (hrow : p.val / 3 = q.val / 3) : p = q := by
  let d : Fin 23 := ⟨p.val / 3, by omega⟩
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

private theorem occ_source_first_row (x : Fin 20) :
    ∃ tail, occurrences sourceRows x.val = (firstPos x).val / 3 :: tail := by
  refine ⟨(occurrences sourceRows x.val).drop 1, ?_⟩
  fin_cases x <;> decide

private theorem occ_source_row_seen (p : Fin 69) :
    p.val / 3 ∈ occurrences sourceRows (sourceFlat p).val := by
  fin_cases p <;> decide

private theorem occ_first_choice
    (copy : Fin 69 → Fin 23) (base : Fin 23 → Fin 20)
    (hmap : ∀ p, base (copy p) = sourceFlat p)
    (hused : ∀ v : Fin 23, ∃ p, copy p = v)
    (v : Fin 23) (hextra : ∀ x : Fin 20, copy (firstPos x) ≠ v) :
    ∃ selected : List Nat,
      ((base v).val, selected) ∈ choices sourceRows 20 ∧
      (∀ p : Fin 69,
        (selected.contains (p.val / 3) &&
          ((sourceFlat p).val == (base v).val)) = decide (copy p = v)) := by
  let selected := copySelected sourceRows copy (base v) v
  have hfirst := occ_source_first_row (base v)
  have hunique (x : Fin 20) (p : Fin 69)
      (hp : sourceFlat p = x)
      (hrow : p.val / 3 = (firstPos x).val / 3) : p = firstPos x :=
    occ_source_flat_row_unique x p (firstPos x) hp (sourceFirst x) hrow
  have hrowUnique (x : Fin 20) (p q : Fin 69)
      (hp : sourceFlat p = x) (hq : sourceFlat q = x)
      (hrow : p.val / 3 = q.val / 3) : p = q :=
    occ_source_flat_row_unique x p q hp hq hrow
  have hseen (p : Fin 69) (hp : copy p = v) :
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

private theorem occ_grid_row_seen (R : List (List Nat)) (p : Fin 69)
    (x : Nat)
    (hthree : (R.getD (p.val / 3) []).length = 3)
    (hcell : ((R.getD (p.val / 3) []).getD (p.val % 3) 0) / 2 = x) :
    p.val / 3 ∈ occurrences R x := by
  have hk : p.val % 3 < (R.getD (p.val / 3) []).length := by
    rw [hthree]
    omega
  have hr : p.val / 3 < 23 := by omega
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hr,
    occ_any_of_getD (R.getD (p.val / 3) []) (p.val % 3) x hk hcell⟩

private theorem occ_second_row_seen
    (R₁ : List (List Nat)) (copy : Fin 69 → Fin 23)
    (base : Fin 23 → Fin 20) (v₁ v₂ : Fin 23) (hne : v₁ ≠ v₂)
    (hmap : ∀ p, base (copy p) = sourceFlat p)
    (hthree : ∀ d : Fin 23, (R₁.getD d.val []).length = 3)
    (hvar : ∀ p : Fin 69,
      ((R₁.getD (p.val / 3) []).getD (p.val % 3) 0) / 2 =
        if copy p = v₁ then 20 else (sourceFlat p).val)
    (p : Fin 69) (hp : copy p = v₂) :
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
    (R₁ : List (List Nat)) (copy : Fin 69 → Fin 23)
    (base : Fin 23 → Fin 20) (v₁ v₂ : Fin 23) (hne : v₁ ≠ v₂)
    (hmap : ∀ p, base (copy p) = sourceFlat p)
    (hused : ∀ v : Fin 23, ∃ p, copy p = v)
    (hextra₂ : ∀ x : Fin 20, copy (firstPos x) ≠ v₂)
    (hthree : ∀ d : Fin 23, (R₁.getD d.val []).length = 3)
    (hvar : ∀ p : Fin 69,
      ((R₁.getD (p.val / 3) []).getD (p.val % 3) 0) / 2 =
        if copy p = v₁ then 20 else (sourceFlat p).val)
    (hfirstRow : ∃ tail,
      occurrences R₁ (base v₂).val =
        (firstPos (base v₂)).val / 3 :: tail) :
    ∃ selected₂ : List Nat,
      ((base v₂).val, selected₂) ∈ choices R₁ 20 ∧
      (∀ p : Fin 69,
        (selected₂.contains (p.val / 3) &&
          ((sourceFlat p).val == (base v₂).val)) = decide (copy p = v₂)) := by
  let selected₂ := copySelected R₁ copy (base v₂) v₂
  have hseen (p : Fin 69) (hp : copy p = v₂) :
      p.val / 3 ∈ occurrences R₁ (base v₂).val :=
    occ_second_row_seen R₁ copy base v₁ v₂ hne hmap hthree hvar p hp
  have hunique (x : Fin 20) (p : Fin 69)
      (hp : sourceFlat p = x)
      (hrow : p.val / 3 = (firstPos x).val / 3) : p = firstPos x :=
    occ_source_flat_row_unique x p (firstPos x) hp (sourceFirst x) hrow
  have hrowUnique (x : Fin 20) (p q : Fin 69)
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
    (copy : Fin 69 → Fin 23) (base : Fin 23 → Fin 20)
    (v : Fin 23) (selected : List Nat)
    (hextra : ∀ x : Fin 20, copy (firstPos x) ≠ v)
    (hpred : ∀ p : Fin 69,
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
    (R₁ : List (List Nat)) (base : Fin 23 → Fin 20) (v₂ : Fin 23)
    (hhead : (occurrences R₁ (base v₂).val).head? =
      some ((firstPos (base v₂)).val / 3)) :
    ∃ tail, occurrences R₁ (base v₂).val =
      (firstPos (base v₂)).val / 3 :: tail :=
  occ_cons_of_head hhead

set_option maxRecDepth 4096 in
theorem sourceFirst_unique :
    ∀ x : Fin 20, ∀ p : Fin 69,
      sourceFlat p = x →
      p.val / 3 = (firstPos x).val / 3 →
      p = firstPos x := by
  have uniqueAt : ∀ p : Fin 69,
      p.val / 3 = (firstPos (sourceFlat p)).val / 3 → p = firstPos (sourceFlat p) := by
    decide
  intro x p hp hrow
  subst x
  exact uniqueAt p hrow

theorem sourceOccurrences_head :
    ∀ x : Fin 20,
      (occurrences sourceRows x.val).head? = some ((firstPos x).val / 3) := by
  decide

private theorem old_literal_of_split (lit : ℕ) (x y : Fin 20) (move : Bool)
    (h : (if move && lit / 2 == y.val then 40 + lit % 2 else lit) / 2 = x.val) :
    lit / 2 = x.val := by
  cases hm : (move && lit / 2 == y.val) with
  | false => simpa [hm] using h
  | true =>
      have hx : x.val < 20 := x.isLt
      have hfresh : (40 + lit % 2) / 2 = 20 := by omega
      simp only [hm, ite_true, hfresh] at h
      omega

private theorem row_old_of_split (row : List ℕ) (x y : Fin 20) (move : Bool)
    (h : (row.map (fun lit =>
      if move && lit / 2 == y.val then 40 + lit % 2 else lit)).any
      (fun lit => lit / 2 == x.val) = true) :
    row.any (fun lit => lit / 2 == x.val) = true := by
  obtain ⟨mapped, hm, hx⟩ := List.any_eq_true.mp h
  obtain ⟨lit, hlit, heq⟩ := List.mem_map.mp hm
  have hnew : (if move && lit / 2 == y.val then 40 + lit % 2 else lit) / 2 =
      x.val := by
    rw [heq]
    simpa only [Nat.beq_eq_true_eq] using hx
  have hold := old_literal_of_split lit x y move hnew
  apply List.any_eq_true.mpr
  exact ⟨lit, hlit, by simpa only [Nat.beq_eq_true_eq] using hold⟩

private theorem row_keeps_old (row : List ℕ) (x y : Fin 20) (move : Bool)
    (hguard : move = false ∨ x ≠ y)
    (hrow : row.any (fun lit => lit / 2 == x.val) = true) :
    (row.map (fun lit =>
      if move && lit / 2 == y.val then 40 + lit % 2 else lit)).any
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

private theorem source_split_row (v : ℕ) (selected : List ℕ) (i : Fin 23) :
    (splitRows sourceRows v 20 selected).getD i.val [] =
      (sourceRows.getD i.val []).map (fun lit =>
        if selected.contains i.val && lit / 2 == v then 40 + lit % 2 else lit) := by
  fin_cases i <;> rfl

theorem sourceOccurrences_head_after_split
    (x y : Fin 20) (selected : List ℕ)
    (hfirst : (firstPos y).val / 3 ∉ selected) :
    (occurrences (splitRows sourceRows y.val 20 selected) x.val).head? =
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
    ((splitRows sourceRows y.val 20 selected).getD i []).any
      (fun lit => lit / 2 == x.val)
  have hsrc : ((List.range 23).filter P).head? = some b := by
    simpa only [occurrences, P, b] using sourceOccurrences_head x
  have hmono : ∀ i ∈ List.range 23, Q i = true → P i = true := by
    intro i hi hq
    let fi : Fin 23 := ⟨i, List.mem_range.mp hi⟩
    change ((splitRows sourceRows y.val 20 selected).getD i []).any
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
    have hb : b < 23 := by fin_cases x <;> decide
    let fi : Fin 23 := ⟨b, hb⟩
    change ((splitRows sourceRows y.val 20 selected).getD b []).any
      (fun lit => lit / 2 == x.val) = true
    rw [show b = fi.val from rfl, source_split_row y.val selected fi]
    exact row_keeps_old (sourceRows.getD fi.val []) x y (selected.contains fi.val)
      hguard hsource_b
  change ((List.range 23).filter Q).head? = some b
  exact first_filter_stable (List.range 23) P Q b hsrc hmono hkeep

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
    (d : Fin 23) (k : Fin 3)
    (hthree : (R.getD d.val []).length = 3) :
    ((L_lib_27745FoldCert.splitRows R x fresh selected).getD d.val []).getD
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
      (L_lib_27745FoldCert.splitRows R x fresh selected).getD d.val [] =
        F d.val := by
    have hm : d.val < ((List.range 23).map F).length := by
      simpa using d.isLt
    change ((List.range 23).map F).getD d.val [] = F d.val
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
    (copy : Fin 69 → Fin 23) (base : Fin 23 → Fin 20)
    (hmap : ∀ p, base (copy p) = sourceFlat p)
    (v : Fin 23) (selected : List Nat)
    (hpred : ∀ p : Fin 69,
      (selected.contains (p.val / 3) &&
        ((sourceFlat p).val == (base v).val)) = decide (copy p = v))
    (p : Fin 69) :
    ((L_lib_27745FoldCert.splitRows sourceRows (base v).val 20 selected).getD
        (p.val / 3) []).getD (p.val % 3) 0 =
      if copy p = v then
        2 * 20 + (sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0 % 2
      else (sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0 := by
  let d : Fin 23 := ⟨p.val / 3, by omega⟩
  let k : Fin 3 := ⟨p.val % 3, by omega⟩
  have hquot :
      ((sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0) / 2 =
        (sourceFlat p).val := rfl
  have hh := splitRows_getD sourceRows (base v).val 20 selected d k
    (occ_source_ternary d)
  change ((L_lib_27745FoldCert.splitRows sourceRows (base v).val 20 selected).getD
        (p.val / 3) []).getD (p.val % 3) 0 =
      (if selected.contains (p.val / 3) &&
          (((sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0) / 2 ==
            (base v).val) then
        2 * 20 + (sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0 % 2
      else (sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0) at hh
  rw [hquot, hpred p] at hh
  by_cases h : copy p = v <;> simpa [h] using hh

private theorem second_split_getD
    (copy : Fin 69 → Fin 23) (base : Fin 23 → Fin 20)
    (hmap : ∀ p, base (copy p) = sourceFlat p)
    (v₁ v₂ : Fin 23) (hne : v₁ ≠ v₂)
    (selected₁ selected₂ : List Nat)
    (hpred₁ : ∀ p : Fin 69,
      (selected₁.contains (p.val / 3) &&
        ((sourceFlat p).val == (base v₁).val)) = decide (copy p = v₁))
    (hpred₂ : ∀ p : Fin 69,
      (selected₂.contains (p.val / 3) &&
        ((sourceFlat p).val == (base v₂).val)) = decide (copy p = v₂))
    (p : Fin 69) :
    let R₁ := L_lib_27745FoldCert.splitRows sourceRows (base v₁).val 20 selected₁
    let R₂ := L_lib_27745FoldCert.splitRows R₁ (base v₂).val 21 selected₂
    (R₂.getD (p.val / 3) []).getD (p.val % 3) 0 =
      if copy p = v₂ then
        2 * 21 + (sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0 % 2
      else if copy p = v₁ then
        2 * 20 + (sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0 % 2
      else (sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0 := by
  let R₁ := L_lib_27745FoldCert.splitRows sourceRows (base v₁).val 20 selected₁
  let R₂ := L_lib_27745FoldCert.splitRows R₁ (base v₂).val 21 selected₂
  let sourceLit := (sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0
  let lit₁ := (R₁.getD (p.val / 3) []).getD (p.val % 3) 0
  have hf : lit₁ = if copy p = v₁ then 2 * 20 + sourceLit % 2 else sourceLit :=
    first_split_getD copy base hmap v₁ selected₁ hpred₁ p
  have hsource : sourceLit / 2 = (sourceFlat p).val := rfl
  have hquot : lit₁ / 2 = if copy p = v₁ then 20 else (sourceFlat p).val := by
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
      have hnNat : 20 ≠ (base v₂).val := by
        have hb := (base v₂).isLt
        omega
      have hn : (20 == (base v₂).val) = false := by simp [hnNat]
      simp [h₁, h₂, hn, hnNat, hne]
    · simpa [h₁] using hpred₂ p
  let d : Fin 23 := ⟨p.val / 3, by omega⟩
  let k : Fin 3 := ⟨p.val % 3, by omega⟩
  have hlen : (R₁.getD d.val []).length = 3 := by
    have heq : (R₁.getD d.val []).length =
        (sourceRows.getD d.val []).length := by
      simp [R₁, L_lib_27745FoldCert.splitRows,
        List.getD_eq_getElem?_getD]
    rw [heq]
    exact occ_source_ternary d
  have hs := splitRows_getD R₁ (base v₂).val 21 selected₂ d k hlen
  change (R₂.getD (p.val / 3) []).getD (p.val % 3) 0 =
    (if selected₂.contains (p.val / 3) && (lit₁ / 2 == (base v₂).val) then
      2 * 21 + lit₁ % 2 else lit₁) at hs
  rw [hguard] at hs
  change (R₂.getD (p.val / 3) []).getD (p.val % 3) 0 =
    (if copy p = v₂ then 2 * 21 + sourceLit % 2 else
      if copy p = v₁ then 2 * 20 + sourceLit % 2 else sourceLit)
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

private def codeFirst (f : Nat → Nat) (v₁ : Fin 23) (u : Nat) : Nat :=
  if u = v₁.val then 20 else f u / 2

private def codeSecond (f : Nat → Nat) (v₁ v₂ : Fin 23) (u : Nat) : Nat :=
  if u = v₂.val then 21 else if u = v₁.val then 20 else f u / 2

private theorem signed_grid_first
    (f : Nat → Nat) (copy : Fin 69 → Fin 23)
    (base : Fin 23 → Fin 20) (candidateLit : Fin 69 → Nat)
    (v₁ : Fin 23) (selected : List Nat)
    (hmap : ∀ p, base (copy p) = sourceFlat p)
    (hlookup : ∀ p, img f (candidateLit p) =
      (sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0)
    (hcopy : ∀ p, (copy p).val = candidateLit p / 2)
    (hpred : ∀ p : Fin 69,
      (selected.contains (p.val / 3) &&
        ((sourceFlat p).val == (base v₁).val)) = decide (copy p = v₁))
    (p : Fin 69) :
    ((L_lib_27745FoldCert.splitRows sourceRows (base v₁).val 20 selected).getD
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
      if copy p = v₁ then 20 else f (l / 2) / 2 := by
    have hv : l / 2 = (copy p).val := (hcopy p).symm
    rw [hv]
    by_cases h : copy p = v₁
    · simp [codeFirst, h, congrArg Fin.val h]
    · have hn : (copy p).val ≠ v₁.val := fun e => h (Fin.ext e)
      simp [codeFirst, h, hn]
  have hfirst := first_split_getD copy base hmap v₁ selected hpred p
  change ((L_lib_27745FoldCert.splitRows sourceRows (base v₁).val 20 selected).getD
      (p.val / 3) []).getD (p.val % 3) 0 =
    (if copy p = v₁ then 2 * 20 + s % 2 else s) at hfirst
  rw [hfirst, hs, hcode]
  split_ifs <;> omega

private theorem signed_grid_second
    (f : Nat → Nat) (copy : Fin 69 → Fin 23)
    (base : Fin 23 → Fin 20) (candidateLit : Fin 69 → Nat)
    (v₁ v₂ : Fin 23) (hne : v₁ ≠ v₂) (selected₁ selected₂ : List Nat)
    (hmap : ∀ p, base (copy p) = sourceFlat p)
    (hlookup : ∀ p, img f (candidateLit p) =
      (sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0)
    (hcopy : ∀ p, (copy p).val = candidateLit p / 2)
    (hpred₁ : ∀ p : Fin 69,
      (selected₁.contains (p.val / 3) &&
        ((sourceFlat p).val == (base v₁).val)) = decide (copy p = v₁))
    (hpred₂ : ∀ p : Fin 69,
      (selected₂.contains (p.val / 3) &&
        ((sourceFlat p).val == (base v₂).val)) = decide (copy p = v₂))
    (p : Fin 69) :
    let R₁ := L_lib_27745FoldCert.splitRows sourceRows (base v₁).val 20 selected₁
    let R₂ := L_lib_27745FoldCert.splitRows R₁ (base v₂).val 21 selected₂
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
      if copy p = v₂ then 21 else if copy p = v₁ then 20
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
  change ((L_lib_27745FoldCert.splitRows
      (L_lib_27745FoldCert.splitRows sourceRows (base v₁).val 20 selected₁)
      (base v₂).val 21 selected₂).getD (p.val / 3) []).getD (p.val % 3) 0 =
    (if copy p = v₂ then 2 * 21 + s % 2 else
      if copy p = v₁ then 2 * 20 + s % 2 else s) at hsecond
  change ((L_lib_27745FoldCert.splitRows
      (L_lib_27745FoldCert.splitRows sourceRows (base v₁).val 20 selected₁)
      (base v₂).val 21 selected₂).getD (p.val / 3) []).getD (p.val % 3) 0 =
    2 * codeSecond f v₁ v₂ (l / 2) + (img f l) % 2
  rw [hsecond, hs, hcode]
  split_ifs <;> omega

private theorem grid_value_transport
    (Cp R : List (List Nat)) (f r : Nat → Nat) (B : Nat → Bool)
    (row : Fin Cp.length → Fin 23)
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
    (row : Fin Cp.length → Fin 23)
    (hRlen : R.length = 23)
    (hCp3 : ∀ c : Fin Cp.length, (Cp.getD c.val []).length = 3)
    (hR3 : ∀ d : Fin 23, (R.getD d.val []).length = 3)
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
    (hR3 : ∀ d : Fin 23, (R.getD d.val []).length = 3) :
    (L_lib_27745FoldCert.splitRows R x fresh selected).length = 23 ∧
      ∀ d : Fin 23,
        ((L_lib_27745FoldCert.splitRows R x fresh selected).getD d.val []).length =
          3 := by
  constructor
  · simp [L_lib_27745FoldCert.splitRows]
  · intro d
    simpa [L_lib_27745FoldCert.splitRows,
      List.getD_eq_getElem?_getD] using hR3 d

private theorem final_reduction_given_choices
    (Cp : List (List Nat)) (f : Nat → Nat)
    (hbad : ¬ ∃ A : Nat → Bool, ∀ c, c < Cp.length → nae Cp A c)
    (row : Fin Cp.length → Fin 23) (hbij : Function.Bijective row)
    (hCp3 : ∀ c : Fin Cp.length, (Cp.getD c.val []).length = 3)
    (copy : Fin 69 → Fin 23) (base : Fin 23 → Fin 20)
    (rowInv : Fin 23 → Fin Cp.length) (candidateLit : Fin 69 → Nat)
    (hrowInv : ∀ d, row (rowInv d) = d)
    (hcandidateLit : ∀ p, candidateLit p =
      (Cp.getD (rowInv ⟨p.val / 3, by omega⟩).val []).getD (p.val % 3) 0)
    (hlookup : ∀ p, img f (candidateLit p) =
      (sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0)
    (hcopy : ∀ p, (copy p).val = candidateLit p / 2)
    (hmap : ∀ p, base (copy p) = sourceFlat p)
    (hchoices₁ : ∀ v : Fin 23,
      (∀ x : Fin 20, copy (firstPos x) ≠ v) →
      ∃ selected₁ : List Nat,
        ((base v).val, selected₁) ∈
          L_lib_27745FoldCert.choices sourceRows 20 ∧
        (∀ p : Fin 69,
          (selected₁.contains (p.val / 3) &&
            ((sourceFlat p).val == (base v).val)) = decide (copy p = v)))
    (hchoices₂ : ∀ (v₁ v₂ : Fin 23), v₁ ≠ v₂ →
      (∀ x : Fin 20, copy (firstPos x) ≠ v₁) →
      (∀ x : Fin 20, copy (firstPos x) ≠ v₂) →
      ∀ selected₁ : List Nat,
        (∀ p : Fin 69,
          (selected₁.contains (p.val / 3) &&
            ((sourceFlat p).val == (base v₁).val)) = decide (copy p = v₁)) →
      let R₁ := L_lib_27745FoldCert.splitRows sourceRows
        (base v₁).val 20 selected₁
      ∃ selected₂ : List Nat,
        ((base v₂).val, selected₂) ∈
          L_lib_27745FoldCert.choices R₁ 21 ∧
        (∀ p : Fin 69,
          (selected₂.contains (p.val / 3) &&
            ((sourceFlat p).val == (base v₂).val)) = decide (copy p = v₂))) :
    False := by
  classical
  let r : Fin 20 → Fin 23 := fun x => copy (firstPos x)
  obtain ⟨v₁, v₂, hne, hextra₁, hextra₂⟩ := two_extra_labels r
  obtain ⟨selected₁, hchoice₁, hpred₁⟩ := hchoices₁ v₁ hextra₁
  let R₁ := L_lib_27745FoldCert.splitRows sourceRows
    (base v₁).val 20 selected₁
  have hshape₁ := splitRows_shape sourceRows (base v₁).val 20 selected₁
    occ_source_ternary
  have hrows : sourceRows = L_lib_27745FoldCert.rows := by decide
  have hchoice₁' : ((base v₁).val, selected₁) ∈
      L_lib_27745FoldCert.choices L_lib_27745FoldCert.rows 20 := by
    simpa only [← hrows] using hchoice₁
  have hcell (c : Fin Cp.length) (k : Fin 3) :
      ∃ p : Fin 69, p.val / 3 = (row c).val ∧
        p.val % 3 = k.val ∧
        candidateLit p = (Cp.getD c.val []).getD k.val 0 := by
    let p : Fin 69 := ⟨3 * (row c).val + k.val, by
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
    have hpFin : (⟨p.val / 3, by omega⟩ : Fin 23) = row c :=
      Fin.ext hr
    rw [hcandidateLit p, hpFin, hk]
    have hrowBack : rowInv (row c) = c := hbij.1 (hrowInv (row c))
    rw [hrowBack]
  have hmodel_transport (R : List (List Nat)) (code : Nat → Nat)
      (hshape : R.length = 23 ∧
        ∀ d : Fin 23, (R.getD d.val []).length = 3)
      (hgrid : ∀ p : Fin 69,
        (R.getD (p.val / 3) []).getD (p.val % 3) 0 =
          2 * code (candidateLit p / 2) + (img f (candidateLit p)) % 2)
      (mask : Nat) (hmask : L_lib_27745FoldCert.satRows R mask = true) :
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
      have hs := L_lib_27745FoldCert.satRows_sound R mask (by
        intro d hd
        exact hshape.2 ⟨d, by simpa only [hshape.1] using hd⟩) hmask
      exact hs
    apply hbad
    exact ⟨A, nae_transport_rows Cp R A B row hshape.1 hCp3
      hshape.2 hvalue hSat⟩
  have hcover := L_lib_27745FoldCert.certificate_covers
    (base v₁).val selected₁ hchoice₁'
  rcases hcover with ⟨mask, hmask⟩ | hsecond
  · have hmask' : L_lib_27745FoldCert.satRows R₁ mask = true := by
      simpa only [R₁, ← hrows] using hmask
    apply hmodel_transport R₁ (codeFirst f v₁) hshape₁
      (signed_grid_first f copy base candidateLit v₁ selected₁
        hmap hlookup hcopy hpred₁) mask hmask'
  · obtain ⟨selected₂, hchoice₂, hpred₂⟩ :=
      hchoices₂ v₁ v₂ hne hextra₁ hextra₂ selected₁ hpred₁
    let R₂ := L_lib_27745FoldCert.splitRows R₁
      (base v₂).val 21 selected₂
    have hshape₂ := splitRows_shape R₁ (base v₂).val 21 selected₂
      hshape₁.2
    have hchoice₂' : ((base v₂).val, selected₂) ∈
        L_lib_27745FoldCert.choices
          (L_lib_27745FoldCert.splitRows L_lib_27745FoldCert.rows
            (base v₁).val 20 selected₁) 21 := by
      simpa only [R₁, ← hrows] using hchoice₂
    obtain ⟨mask, hmask⟩ := hsecond (base v₂).val selected₂ hchoice₂'
    have hmask' : L_lib_27745FoldCert.satRows R₂ mask = true := by
      simpa only [R₂, R₁, ← hrows] using hmask
    apply hmodel_transport R₂ (codeSecond f v₁ v₂) hshape₂
      (signed_grid_second f copy base candidateLit v₁ v₂ hne
        selected₁ selected₂ hmap hlookup hcopy hpred₁ hpred₂) mask hmask'

private theorem final_choices_first
    (copy : Fin 69 → Fin 23) (base : Fin 23 → Fin 20)
    (hmap : ∀ p, base (copy p) = sourceFlat p)
    (hused : ∀ v : Fin 23, ∃ p, copy p = v) :
    ∀ v : Fin 23,
      (∀ x : Fin 20, copy (firstPos x) ≠ v) →
      ∃ selected₁ : List Nat,
        ((base v).val, selected₁) ∈
          L_lib_27745FoldCert.choices sourceRows 20 ∧
        (∀ p : Fin 69,
          (selected₁.contains (p.val / 3) &&
            ((sourceFlat p).val == (base v).val)) = decide (copy p = v)) := by
  intro v hv
  exact occ_first_choice
    copy base hmap hused v hv

private theorem final_choices_second
    (copy : Fin 69 → Fin 23) (base : Fin 23 → Fin 20)
    (hmap : ∀ p, base (copy p) = sourceFlat p)
    (hused : ∀ v : Fin 23, ∃ p, copy p = v) :
    ∀ (v₁ v₂ : Fin 23), v₁ ≠ v₂ →
      (∀ x : Fin 20, copy (firstPos x) ≠ v₁) →
      (∀ x : Fin 20, copy (firstPos x) ≠ v₂) →
      ∀ selected₁ : List Nat,
        (∀ p : Fin 69,
          (selected₁.contains (p.val / 3) &&
            ((sourceFlat p).val == (base v₁).val)) = decide (copy p = v₁)) →
      let R₁ := L_lib_27745FoldCert.splitRows sourceRows
        (base v₁).val 20 selected₁
      ∃ selected₂ : List Nat,
        ((base v₂).val, selected₂) ∈
          L_lib_27745FoldCert.choices R₁ 21 ∧
        (∀ p : Fin 69,
          (selected₂.contains (p.val / 3) &&
            ((sourceFlat p).val == (base v₂).val)) = decide (copy p = v₂)) := by
  intro v₁ v₂ hne hextra₁ hextra₂ selected₁ hpred₁
  let R₁ := L_lib_27745FoldCert.splitRows sourceRows
    (base v₁).val 20 selected₁
  have hshape := splitRows_shape sourceRows (base v₁).val 20 selected₁
    occ_source_ternary
  have hvar (p : Fin 69) :
      ((R₁.getD (p.val / 3) []).getD (p.val % 3) 0) / 2 =
        if copy p = v₁ then 20 else (sourceFlat p).val := by
    have hf := first_split_getD copy base hmap v₁ selected₁ hpred₁ p
    change (R₁.getD (p.val / 3) []).getD (p.val % 3) 0 =
      (if copy p = v₁ then
        2 * 20 + (sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0 % 2
      else (sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0) at hf
    rw [hf]
    have hsource : ((sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0) / 2 =
        (sourceFlat p).val := rfl
    split_ifs <;> omega
  have havoid : (firstPos (base v₁)).val / 3 ∉ selected₁ :=
    occ_selected_avoids_first copy base v₁
      selected₁ hextra₁ hpred₁
  have hhead :
      (L_lib_27745FoldCert.occurrences R₁ (base v₂).val).head? =
        some ((firstPos (base v₂)).val / 3) := by
    simpa only [R₁] using sourceOccurrences_head_after_split
      (base v₂) (base v₁) selected₁ havoid
  have hfirstRow : ∃ tail,
      L_lib_27745FoldCert.occurrences R₁ (base v₂).val =
        (firstPos (base v₂)).val / 3 :: tail :=
    occ_second_first_row_from_head
      R₁ base v₂ hhead
  obtain ⟨selected₂, hchoice14, hpred₂⟩ :=
    occ_second_choice_of_first_row
      R₁ copy base v₁ v₂ hne hmap hused hextra₂ hshape.2 hvar
      hfirstRow
  refine ⟨selected₂, ?_, hpred₂⟩
  exact choices_mono R₁
    (show 20 ≤ 21 by omega) hchoice14

private theorem final_reduction_from_occurrences
    (Cp : List (List Nat)) (f : Nat → Nat)
    (hbad : ¬ ∃ A : Nat → Bool, ∀ c, c < Cp.length → nae Cp A c)
    (row : Fin Cp.length → Fin 23) (hbij : Function.Bijective row)
    (hCp3 : ∀ c : Fin Cp.length, (Cp.getD c.val []).length = 3)
    (copy : Fin 69 → Fin 23) (base : Fin 23 → Fin 20)
    (rowInv : Fin 23 → Fin Cp.length) (candidateLit : Fin 69 → Nat)
    (hrowInv : ∀ d, row (rowInv d) = d)
    (hcandidateLit : ∀ p, candidateLit p =
      (Cp.getD (rowInv ⟨p.val / 3, by omega⟩).val []).getD (p.val % 3) 0)
    (hlookup : ∀ p, img f (candidateLit p) =
      (sourceRows.getD (p.val / 3) []).getD (p.val % 3) 0)
    (hcopy : ∀ p, (copy p).val = candidateLit p / 2)
    (hmap : ∀ p, base (copy p) = sourceFlat p)
    (hused : ∀ v : Fin 23, ∃ p, copy p = v) : False := by
  exact final_reduction_given_choices Cp f hbad row hbij hCp3
    copy base rowInv candidateLit hrowInv hcandidateLit hlookup hcopy hmap
    (final_choices_first copy base hmap hused)
    (final_choices_second copy base hmap hused)

private theorem internal_refute : ¬ (
∀ (Cl : List (List ℕ)),
  Cl = [[1, 3, 5], [7, 3, 8], [11, 12, 15], [16, 5, 18], [15, 20, 22], [25, 12, 1], [14, 4, 16], [21, 1, 27], [25, 12, 27], [21, 7, 19], [0, 14, 3], [15, 3, 6], [8, 29, 30], [13, 23, 4], [30, 33, 18], [35, 22, 37], [37, 34, 10], [34, 18, 17], [10, 24, 32], [31, 15, 36], [29, 3, 9], [24, 39, 6], [39, 30, 9]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 23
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

end L_lib_27745FoldKernel
end PEqualNP.Outside.L_lib_27745_aux

theorem PEqualNP.Outside.L_lib_27745 : ¬ (
∀ (Cl : List (List ℕ)),
  Cl = [[1, 3, 5], [7, 3, 8], [11, 12, 15], [16, 5, 18], [15, 20, 22], [25, 12, 1], [14, 4, 16], [21, 1, 27], [25, 12, 27], [21, 7, 19], [0, 14, 3], [15, 3, 6], [8, 29, 30], [13, 23, 4], [30, 33, 18], [35, 22, 37], [37, 34, 10], [34, 18, 17], [10, 24, 32], [31, 15, 36], [29, 3, 9], [24, 39, 6], [39, 30, 9]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 23
) := PEqualNP.Outside.L_lib_27745_aux.L_lib_27745FoldKernel.internal_refute
