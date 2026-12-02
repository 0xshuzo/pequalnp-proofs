import PEqualNP.Defs

namespace PEqualNP.Outside.ThreeDependentControl

open PEqualNP.ProofComplexity PEqualNP.Search

variable {V : Type} [DecidableEq V]

def replay (db : List (List (Literal V))) (fs : List (Literal V)) : List Nat → Bool
  | [] => false
  | i :: trail =>
    match db[i]? with
    | none => false
    | some d =>
      match d.filter (fun l => !fs.contains l) with
      | [] => true
      | [l] => replay db (negLit l :: fs) trail
      | _ => false

theorem replay_sound (db : List (List (Literal V))) (Γ : Set (Clause V))
    (A : Set (Literal V)) (hd : ∀ d ∈ db, d.toFinset ∈ Γ)
    (trail : List Nat) (fs : List (Literal V))
    (hf : ∀ l ∈ fs, UPForces Γ A (negLit l)) (h : replay db fs trail = true) :
    ∃ D ∈ Γ, ∀ l ∈ D, UPForces Γ A (negLit l) := by
  induction trail generalizing fs with
  | nil => simp [replay] at h
  | cons i trail ih =>
    simp only [replay] at h
    split at h
    · contradiction
    next d he =>
      have hm := hd d (List.mem_of_getElem? he)
      split at h
      next hnil =>
        refine ⟨d.toFinset, hm, ?_⟩
        intro l hl
        have hld : l ∈ d := List.mem_toFinset.mp hl
        apply hf
        by_contra hn
        have : l ∈ d.filter (fun l => !fs.contains l) := by simp [hld, hn]
        rw [hnil] at this
        exact List.not_mem_nil this
      next l hsingle =>
        have hld : l ∈ d.filter (fun v => !fs.contains v) := by
          rw [hsingle]
          exact List.mem_cons_self
        have hu : UPForces Γ A l := by
          apply UPForces.unit hm (List.mem_toFinset.mpr (List.mem_filter.mp hld).1)
          intro v hv hne
          apply hf
          by_contra hn
          have hvd : v ∈ d := List.mem_toFinset.mp hv
          have : v ∈ d.filter (fun x => !fs.contains x) := by simp [hvd, hn]
          rw [hsingle] at this
          exact hne (List.mem_singleton.mp this)
        apply ih (negLit l :: fs) _ h
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · simpa [negLit] using hu
        · exact hf v hv
      next => contradiction

def verify (db : List (List (Literal V))) :
    List (List (Literal V) × List Nat) → Bool
  | [] => true
  | (c, trail) :: steps => replay db c trail && verify (db ++ [c]) steps

def learned (s : List (List (Literal V) × List Nat)) (ρ : List (Clause V)) :=
  s.foldl (fun acc p => p.1.toFinset :: acc) ρ

theorem verify_sound (F : Set (Clause V)) (steps : List (List (Literal V) × List Nat))
    (db : List (List (Literal V))) (ρ : List (Clause V)) (hr : IsRUPRun F ρ)
    (hd : ∀ d ∈ db, d.toFinset ∈ F ∪ {D | D ∈ ρ}) (h : verify db steps = true) :
    IsRUPRun F (learned steps ρ) := by
  induction steps generalizing db ρ with
  | nil => exact hr
  | cons head steps ih =>
    obtain ⟨c, trail⟩ := head
    have ⟨ht, hs⟩ := Bool.and_eq_true_iff.mp h
    have hc : IsRUP (F ∪ {D | D ∈ ρ}) c.toFinset := by
      apply replay_sound db _ _ hd trail c _ ht
      intro l hl
      exact UPForces.hyp ⟨l, List.mem_toFinset.mpr hl, rfl⟩
    apply ih (db ++ [c]) (c.toFinset :: ρ) (IsRUPRun.learn hr hc) _ hs
    intro d hmem
    rcases List.mem_append.mp hmem with hm | hm
    · rcases hd d hm with hF | hρ
      · exact Or.inl hF
      · exact Or.inr (List.mem_cons_of_mem _ hρ)
    · have he : d = c := by simpa using hm
      exact Or.inr (he ▸ List.mem_cons_self)

abbrev Board := Fin 5 × Fin 4

def row (p : Fin 5) : List (Literal Board) :=
  (List.finRange 4).map (fun h => ((p, h), true))

def block (p q : Fin 5) (h : Fin 4) : List (Literal Board) :=
  [((p, h), false), ((q, h), false)]

def input : List (List (Literal Board)) :=
  (List.finRange 5).map row ++ (List.finRange 4).flatMap (fun h =>
    (List.finRange 5).flatMap (fun p =>
      ((List.finRange 5).filter (fun q => p < q)).map (fun q => block p q h)))

theorem input_sound (d : List (Literal Board)) (hd : d ∈ input) :
    d.toFinset ∈ PHP 5 4 := by
  rcases List.mem_append.mp hd with hr | hb
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
    left
    refine ⟨p, ?_⟩
    ext l
    simp [row]
  · obtain ⟨h, _, hh⟩ := List.mem_flatMap.mp hb
    obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hh
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    right
    exact ⟨p, q, h, ne_of_lt (of_decide_eq_true (List.mem_filter.mp hq).2), by simp [block]⟩

def readLiteral (k : Nat) : Literal Board :=
  ((Fin.ofNat 5 (k / 2 / 4), Fin.ofNat 4 (k / 2)), decide (k % 2 = 0))

def rawFees : List (List (Literal Board) × List Nat) :=
  ([([16, 18, 31, 32],[37, 40, 42, 2, 26, 29, 32, 33, 44, 4, 18, 0, 5, 1, 7, 20, 21]),([16, 18, 29, 32],[27, 30, 32, 2, 34, 36, 39, 42, 43, 4, 18, 0, 5, 1, 7, 20, 21]),([0, 8, 10, 39],[38, 41, 1, 25, 0, 16, 17, 18, 29, 30, 31, 43, 2, 12, 3, 13, 44]),([2, 24, 26, 39],[38, 41, 43, 44, 3, 27, 0, 5, 6, 8, 30, 1, 19, 2, 21, 32]),([16, 22, 24, 28, 30, 32],[3, 17, 20, 22, 2, 24, 26, 29, 33, 4, 38, 0, 5, 1, 41]),([0, 2, 23, 34],[36, 0, 25, 26, 27, 28, 39, 42, 43, 4, 11, 1, 13, 14, 3, 19, 20]),([0, 2, 16, 18, 22, 34],[2, 26, 0, 29, 32, 33, 35, 37, 38, 4, 11, 1, 14, 3, 20]),([0, 8, 10, 31],[37, 40, 1, 25, 0, 16, 17, 18, 29, 30, 31, 42, 2, 12, 13, 4, 44]),([0, 8, 10, 29],[27, 30, 1, 32, 34, 35, 0, 16, 17, 18, 39, 2, 12, 13, 4, 40, 41]),([17, 28, 30, 38],[6, 9, 12, 3, 13, 17, 20, 22, 24, 4, 28, 0, 31, 1, 33, 35]),([19, 28, 30, 38],[16, 19, 22, 3, 7, 10, 12, 14, 23, 4, 28, 0, 31, 1, 33, 35]),([0, 8, 10, 14, 16, 18],[1, 25, 29, 2, 30, 31, 36, 0, 17, 18, 42, 3, 14, 4, 43])] : List (List Nat × List Nat)).map (fun p => (p.1.map readLiteral,p.2))
def steps : List (List (Literal Board) × List Nat) :=
  ([([16, 18, 31, 32],[37, 40, 42, 2, 26, 29, 32, 33, 44, 4, 18, 0, 5, 1, 7, 20, 21]),([16, 18, 29, 32],[27, 30, 32, 2, 34, 36, 39, 42, 43, 4, 18, 0, 5, 1, 7, 20, 21]),([0, 8, 10, 39],[38, 41, 1, 25, 0, 16, 17, 18, 29, 30, 31, 43, 2, 12, 3, 13, 44]),([2, 24, 26, 39],[38, 41, 43, 44, 3, 27, 0, 5, 6, 8, 30, 1, 19, 2, 21, 32]),([16, 22, 24, 28, 30, 32],[3, 17, 20, 22, 2, 24, 26, 29, 33, 4, 38, 0, 5, 1, 41]),([0, 2, 23, 34],[36, 0, 25, 26, 27, 28, 39, 42, 43, 4, 11, 1, 13, 14, 3, 19, 20]),([0, 2, 16, 18, 22, 34],[2, 26, 0, 29, 32, 33, 35, 37, 38, 4, 11, 1, 14, 3, 20]),([0, 8, 10, 31],[37, 40, 1, 25, 0, 16, 17, 18, 29, 30, 31, 42, 2, 12, 13, 4, 44]),([0, 8, 10, 29],[27, 30, 1, 32, 34, 35, 0, 16, 17, 18, 39, 2, 12, 13, 4, 40, 41]),([17, 28, 30, 38],[6, 9, 12, 3, 13, 17, 20, 22, 24, 4, 28, 0, 31, 1, 33, 35]),([19, 28, 30, 38],[16, 19, 22, 3, 7, 10, 12, 14, 23, 4, 28, 0, 31, 1, 33, 35]),([0, 8, 10, 14, 16, 18],[1, 25, 29, 2, 30, 31, 36, 0, 17, 18, 42, 3, 14, 4, 43]),([0, 11],[15, 19, 20, 21, 50, 51, 9, 12, 13, 48, 4, 28, 0, 31, 33, 34, 3, 35, 37]),([16, 19, 24, 32],[16, 19, 22, 23, 48, 4, 28, 31, 33, 34, 3, 37, 0, 5, 1, 39, 40]),([0, 9, 10],[9, 10, 11, 58, 45, 46, 3, 17, 24, 49, 36, 0, 25, 26, 28, 4, 39, 43]),([0],[57, 59, 47, 52, 53, 54, 55, 56, 35, 39, 2, 26, 0, 17, 3, 14, 18, 4, 29, 33]),([],[60, 5, 6, 7, 8, 58, 45, 46, 3, 17, 20, 24, 49, 36, 39, 1, 25, 29, 31, 4, 43])] : List (List Nat × List Nat)).map (fun p => (p.1.map readLiteral,p.2))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem checked : verify input steps = true := by decide +kernel

theorem run : IsRUPRun (PHP 5 4) (learned steps []) :=
  verify_sound _ _ _ _ IsRUPRun.nil (fun d hd => Or.inl (input_sound d hd)) checked

theorem containsEmpty : (∅ : Clause Board) ∈ learned steps [] := by decide +kernel

theorem count : (learned steps []).length = 17 := by decide +kernel

theorem separateTickets : rawFees.all (fun pair => replay input pair.1 pair.2)=true := by decide +kernel
theorem independent (pair) (mem : pair∈rawFees) : IsRUP (PHP 5 4) pair.1.toFinset :=
  replay_sound input (PHP 5 4) _ input_sound pair.2 pair.1 (fun l h => .hyp ⟨l,List.mem_toFinset.mpr h,rfl⟩) (List.all_eq_true.mp separateTickets pair mem)
theorem agree : (steps.take 12).map Prod.fst=rawFees.map Prod.fst := by decide +kernel
end PEqualNP.Outside.ThreeDependentControl
