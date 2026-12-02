import PEqualNP.Defs
open PEqualNP.ProofComplexity PEqualNP.Search
namespace PEqualNP.Outside.L_meta_9248.PairPrices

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



def endpoints (j : Fin 9) : List (List (Literal Board)) :=
  [[readLiteral (if j.val % 3 = 2 then 0 else 1)],
   [readLiteral (([1,4,5] : List Nat)[j.val/3]! * 2 + (if j.val % 3 = 0 then 1 else 0))]]
def bound (j : Fin 9) := [9, 5, 2, 9, 5, 1, 10, 4, 2][j.val]!
def tickets (j : Fin 9) : List (List (Literal Board) × List Nat) :=
  (([
[([8, 10, 37],[28, 31, 1, 33, 34, 35, 39, 40, 41, 45, 0, 16, 2, 12, 3, 13, 17]),
([18, 29],[27, 30, 32, 34, 45, 46, 0, 35, 36, 2, 9, 1, 12, 13, 20, 21, 4, 37, 38]),
([20, 22, 25],[7, 10, 12, 2, 14, 16, 19, 22, 23, 47, 4, 38, 0, 25, 1, 27, 40, 41]),
([37],[28, 31, 33, 34, 45, 46, 0, 35, 36, 37, 38, 49, 3, 20, 1, 9, 2, 11, 22]),
([13],[25, 29, 30, 31, 45, 46, 0, 35, 36, 37, 38, 49, 3, 20, 22, 2, 9, 13, 4, 24]),
([39],[38, 41, 43, 44, 45, 46, 0, 25, 26, 27, 28, 49, 3, 20, 1, 9, 2, 11, 22]),
([15],[35, 39, 40, 41, 45, 46, 0, 25, 26, 27, 28, 49, 3, 20, 22, 2, 9, 13, 4, 24]),
([35],[18, 21, 23, 24, 45, 48, 50, 51, 52, 53, 1, 9, 10, 3, 11, 37, 0, 26, 2, 42]),
([],[45, 46, 50, 51, 52, 53, 54, 4, 11, 1, 13, 14, 19, 20, 48, 3, 37, 0, 26, 2, 42])],
[([4, 20, 31],[37, 40, 42, 44, 45, 0, 15, 16, 2, 9, 1, 12, 13, 17, 18, 4, 30, 31]),
([37],[28, 31, 33, 34, 45, 46, 15, 16, 17, 18, 47, 3, 10, 1, 12, 2, 14, 35, 39]),
([13],[25, 29, 30, 31, 45, 46, 15, 16, 17, 18, 47, 3, 10, 12, 2, 14, 4, 36, 39, 43]),
([39],[38, 41, 43, 44, 45, 46, 15, 16, 17, 18, 48, 49, 1, 9, 2, 10, 3, 11, 26, 32]),
([],[45, 46, 15, 16, 17, 18, 48, 49, 50, 4, 11, 1, 13, 14, 35, 39, 2, 26, 32, 3, 40])],
[([37],[28, 31, 33, 34, 45, 5, 6, 7, 8, 46, 15, 1, 16, 2, 17, 3, 18, 35, 39]),
([],[45, 5, 6, 7, 8, 46, 15, 16, 17, 18, 47, 4, 38, 41, 1, 25, 29, 2, 30, 3, 42])],
[([2, 26, 13],[25, 29, 30, 31, 45, 0, 35, 36, 37, 3, 10, 12, 2, 14, 19, 23, 4, 38]),
([6, 30, 13],[25, 29, 30, 31, 45, 0, 15, 16, 17, 3, 10, 12, 2, 14, 18, 4, 39, 43]),
([4, 28, 15],[35, 39, 40, 41, 45, 0, 15, 16, 17, 3, 10, 12, 2, 14, 18, 4, 29, 33]),
([37],[28, 31, 33, 34, 45, 46, 49, 1, 15, 0, 19, 20, 21, 36, 2, 12, 3, 13, 37]),
([21],[26, 29, 32, 33, 45, 46, 49, 1, 15, 0, 19, 20, 21, 36, 37, 3, 12, 14, 4, 38]),
([39],[38, 41, 43, 44, 45, 46, 48, 1, 15, 0, 19, 20, 21, 26, 2, 12, 3, 13, 27]),
([23],[36, 39, 42, 43, 45, 46, 48, 1, 15, 0, 19, 20, 21, 26, 27, 3, 12, 14, 4, 28]),
([35],[18, 21, 23, 24, 45, 46, 47, 1, 35, 0, 26, 27, 28, 39, 2, 12, 3, 13, 40]),
([],[45, 46, 50, 51, 52, 53, 54, 4, 13, 2, 14, 16, 19, 22, 47, 1, 35, 0, 27, 3, 40])],
[([12, 20, 31],[37, 40, 42, 44, 45, 46, 9, 2, 10, 11, 16, 0, 19, 22, 23, 4, 27, 28]),
([37],[28, 31, 33, 34, 45, 46, 9, 10, 11, 47, 3, 17, 0, 20, 22, 2, 24, 35, 36]),
([5],[25, 26, 27, 28, 45, 46, 9, 10, 11, 47, 3, 17, 20, 22, 2, 24, 4, 36, 39, 43]),
([39],[38, 41, 43, 44, 45, 46, 9, 10, 11, 48, 49, 0, 15, 16, 2, 17, 3, 18, 29, 32]),
([],[45, 46, 9, 10, 11, 48, 49, 50, 4, 18, 0, 21, 23, 24, 35, 36, 2, 29, 32, 3, 37])],
[([],[45, 5, 6, 7, 8, 46])],
[([4, 20, 27],[17, 20, 22, 24, 45, 0, 35, 36, 2, 9, 1, 12, 13, 30, 31, 4, 37, 38]),
([6, 22, 27],[17, 20, 22, 24, 45, 0, 25, 26, 2, 9, 1, 12, 13, 27, 28, 4, 40, 41]),
([18, 22, 25],[7, 10, 12, 2, 14, 26, 29, 32, 33, 46, 1, 35, 0, 17, 18, 4, 40, 41]),
([18, 22, 26, 30],[45, 46, 49, 3, 27, 30, 32, 2, 9, 1, 13, 34, 35, 0, 18, 4, 41]),
([2, 18, 31],[37, 40, 42, 44, 45, 0, 25, 26, 2, 9, 1, 12, 13, 20, 21, 4, 27, 28]),
([35],[18, 21, 23, 24, 45, 51, 50, 36, 0, 25, 26, 27, 3, 10, 1, 12, 14, 28, 39]),
([39],[38, 41, 43, 44, 45, 46, 48, 50, 16, 0, 23, 25, 1, 9, 10, 3, 11, 26, 27]),
([15],[35, 39, 40, 41, 45, 46, 48, 50, 16, 0, 23, 25, 26, 27, 3, 10, 12, 14, 4, 28]),
([37],[28, 31, 33, 34, 45, 46, 47, 52, 53, 54, 1, 9, 10, 3, 11, 37, 0, 16, 2, 42]),
([],[45, 46, 52, 53, 54, 55, 4, 11, 1, 13, 14, 25, 29, 30, 47, 3, 37, 0, 16, 2, 42])],
[([14, 22, 29],[27, 30, 32, 34, 45, 46, 15, 0, 19, 2, 9, 12, 13, 20, 21, 4, 37, 38]),
([12, 20, 31],[37, 40, 42, 44, 45, 46, 15, 0, 19, 2, 9, 12, 13, 20, 21, 4, 27, 28]),
([5],[25, 26, 27, 28, 45, 46, 15, 19, 20, 21, 48, 3, 10, 12, 2, 14, 4, 36, 39, 43]),
([],[45, 46, 15, 19, 20, 21, 49, 0, 35, 36, 37, 38, 47, 3, 10, 12, 2, 14, 4, 29, 33])],
[([37],[28, 31, 33, 34, 45, 5, 6, 7, 8, 46, 15, 19, 2, 20, 3, 21, 36, 39, 42]),
([],[45, 5, 6, 7, 8, 46, 15, 19, 20, 21, 47, 4, 38, 41, 43, 2, 26, 29, 32, 3, 44])]
] : List (List (List Nat × List Nat)))[j.val]!).map (fun p => (p.1.map readLiteral,p.2))
def conditional (j : Fin 9) : Set (Clause Board) := PHP 5 4 ∪ {c | ∃ d∈endpoints j, c=d.toFinset}
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem allOK : ∀ j : Fin 9, verify (input ++ endpoints j) (tickets j) = true := by decide +kernel
theorem physical (j : Fin 9) : ∃ cs : List (Clause Board),
    IsRUPRun (conditional j) cs ∧ (∅ : Clause Board)∈cs ∧ cs.length=bound j := by
  refine ⟨learned (tickets j) [],verify_sound _ _ _ _ IsRUPRun.nil ?_ (allOK j),?_,?_⟩
  · intro d hd
    apply Or.inl
    rcases List.mem_append.mp hd with h|h
    · exact Or.inl (input_sound d h)
    · exact Or.inr ⟨d,h,rfl⟩
  · fin_cases j <;> decide +kernel
  · fin_cases j <;> decide +kernel
end PEqualNP.Outside.L_meta_9248.PairPrices
