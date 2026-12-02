import PEqualNP.Defs

namespace PEqualNP.Outside.Paid4CoverDec02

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

def steps : List (List (Literal Board) × List Nat) :=
  ([([0, 2, 10, 32, 34, 38], [4, 28, 0, 31, 33, 34, 35, 1, 9, 10, 36, 2, 22, 3, 37]),
  ([0, 2, 8, 22, 30, 32, 34, 36, 39], [38, 0, 25, 26, 27, 41, 1, 19, 2, 12, 3, 20]),
  ([4, 6, 12, 18, 26, 32, 35, 36, 38], [18, 0, 5, 6, 7, 21, 1, 39, 2, 32, 3, 40]),
  ([4, 6, 14, 34, 36, 38], [4, 8, 0, 11, 13, 14, 15, 1, 16, 17, 29, 2, 30, 3, 42])] : List (List Nat × List Nat)).map (fun p => (p.1.map readLiteral,p.2))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem checked : verify input steps = true := by decide +kernel

theorem run : IsRUPRun (PHP 5 4) (learned steps []) :=
  verify_sound _ _ _ _ IsRUPRun.nil (fun d hd => Or.inl (input_sound d hd)) checked

theorem paidCount : (learned steps []).length = 4 := by decide +kernel

abbrev B := Fin 5 → Option (Fin 4)
def value (x : B) (v : Board) : Bool := decide (x v.1 = some v.2)
def blank (x : B) (p : Fin 5) := (x p).isNone
def repeated (x : B) (v : Board) := (List.finRange 5).any (fun q => decide (q≠v.1) && value x (q,v.2))
def misses (x : B) := (List.finRange 5).any (blank x)
def captures (x : B) : List Board → Bool
  | [] => misses x
  | v::vs => blank x v.1 || (value x v && (repeated x v || captures x vs))
def reduced (x : B) (a b c : Board) := blank x a.1 || (value x a &&
    (repeated x a || blank x b.1 || (value x b && (repeated x b || blank x c.1 || value x c))))
def owned : List (List Board) := [[(4,2),(0,3),(1,0),(2,1)],[(4,3),(0,2),(1,1),(2,0)],[(4,1),(0,0),(1,3),(2,2)],[(4,0),(0,1),(1,2),(2,3)]]
def later : List (Nat × List Board) := [(3,[(2,0),(1,1),(4,2),(0,3)]),(2,[(2,1),(1,0),(4,3),(0,2)]),(0,[(2,2),(1,3),(4,0),(0,1)]),(0,[(3,0),(1,1),(4,2),(0,3)]),(0,[(3,1),(1,0),(4,3),(0,2)]),(0,[(3,2),(1,3),(4,0),(0,1)]),(0,[(3,3),(1,2),(0,1),(2,0)]),(0,[(2,3),(1,2),(0,1),(3,0)])]
def pivot : Board := (2,0)
def terminalCover (x : B) : Bool := later.any (fun o => captures x o.2 &&
  (if o.1 = 2 then !(value x pivot) else if o.1 = 3 then value x pivot else true))
def firstFailed (x : B) : List (List (Literal Board) × List Board) → Bool
  | [] => terminalCover x
  | (cl,k)::tail => if cl.any (fun l => value x l.1 == l.2) then firstFailed x tail else captures x k
def covers (x : B) := firstFailed x ((steps.map Prod.fst).zip owned)
def someH (n : Fin 5) : Option (Fin 4) := if h : n.val < 4 then some ⟨n.val,h⟩ else none
def five (a b c d e : Fin 5) : B := ![someH a,someH b,someH c,someH d,someH e]
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem all0 : ∀ b c d e, covers (five 0 b c d e) = true := by decide +kernel
theorem all1 : ∀ b c d e, covers (five 1 b c d e) = true := by decide +kernel
theorem all2 : ∀ b c d e, covers (five 2 b c d e) = true := by decide +kernel
theorem all3 : ∀ b c d e, covers (five 3 b c d e) = true := by decide +kernel
theorem all4 : ∀ b c d e, covers (five 4 b c d e) = true := by decide +kernel
theorem literal : ∀ a b c d e, covers (five a b c d e) = true := by
  intro a
  fin_cases a
  · exact all0
  · exact all1
  · exact all2
  · exact all3
  · exact all4
def genuineChart (ls : List Board) : Bool :=
  decide (ls.length = 4) && decide ((ls.map Prod.fst).Nodup) && decide ((ls.map Prod.snd).Nodup)
theorem shapes : (owned ++ later.map Prod.snd).all genuineChart = true ∧
    owned.length = steps.length ∧ owned.length + later.length = 12 := by decide +kernel
end PEqualNP.Outside.Paid4CoverDec02
