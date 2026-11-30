import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9471.StrictOwner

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

abbrev Board := Fin 6 × Fin 5

def row (p : Fin 6) : List (Literal Board) :=
  (List.finRange 5).map (fun h => ((p, h), true))

def block (p q : Fin 6) (h : Fin 5) : List (Literal Board) :=
  [((p, h), false), ((q, h), false)]

def input : List (List (Literal Board)) :=
  (List.finRange 6).map row ++ (List.finRange 5).flatMap (fun h =>
    (List.finRange 6).flatMap (fun p =>
      ((List.finRange 6).filter (fun q => p < q)).map (fun q => block p q h)))

theorem input_sound (d : List (Literal Board)) (hd : d ∈ input) :
    d.toFinset ∈ PHP 6 5 := by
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
  ((Fin.ofNat 6 (k / 2 / 5), Fin.ofNat 5 (k / 2)), decide (k % 2 = 0))

def firstC : List (Literal Board) := [2, 4, 6, 8, 10, 14, 16, 18, 26, 28, 32, 38, 37].map readLiteral
def secondC : List (Literal Board) := [2, 6, 8, 10, 14, 16, 18, 26, 28, 38, 37].map readLiteral
def steps : List (List (Literal Board) × List Nat) := [(firstC,[0, 1, 7, 8, 9, 10, 26, 2, 28, 29, 45, 46, 47, 63, 4, 64, 5, 80]),(secondC,[1, 26, 27, 28, 29, 63, 64, 81, 37, 2, 7, 15, 16, 17, 38, 39, 4, 40, 5, 80])]

set_option maxRecDepth 40000
set_option maxHeartbeats 3000000

theorem paid : IsRUPRun (PHP 6 5) (learned steps []) := verify_sound (PHP 6 5) steps input [] .nil
    (fun d hd => Or.inl (input_sound d hd)) (by decide +kernel)

abbrev X := Board → Bool
def present (x : X) (p : Fin 6) := (List.finRange 5).any (fun h => x (p,h))
def other (x : X) (p : Fin 6) (h : Fin 5) :=
  (List.finRange 6).any (fun q => decide (q ≠ p) && x (q,h))
def owns (x : X) : List Board → Bool
  | [] => (List.finRange 6).any (fun p => !(present x p))
  | (p,h)::ch => !(present x p) || (x (p,h) && (other x p h || owns x ch))
def chart : List Board := [(0,2),(1,1),(2,0),(3,3),(4,4)]
def sat (x : X) (c : List (Literal Board)) := c.any (fun l => x l.1 == l.2)
def firstFailed (x : X) := sat x firstC && !(sat x secondC)
def thinBoard (f : Fin 6 → Fin 6) : X := fun v => decide ((f v.1).val = v.2.val)
def wrong (f : Fin 6 → Fin 6) := firstFailed (thinBoard f) && !(owns (thinBoard f) chart)

theorem nonemptyThin : firstFailed (thinBoard (fun p => if p=0 then 2 else if p=3 then 3 else 5)) = true := by
  decide +kernel

def obstruction : X := fun v => decide (v=(0,0) ∨ v=(3,1) ∨ v=(3,3))
theorem fullMiss : firstFailed obstruction = true ∧ owns obstruction chart = false := by decide +kernel

theorem difference : ∀ l : Literal Board, l ∈ firstC →
    l∈secondC ∨ l=((0,2),true) ∨ l=((3,1),true) := by decide +kernel
theorem thirdBit : (((3,3),false) : Literal Board) ∈ secondC := by decide +kernel

theorem thinHeading {x : X}
    (uniqueRow : x (3,1)=true → x (3,3)≠true) (owner : firstFailed x=true) :
    x (0,2)=true := by
  have h : sat x firstC=true ∧ sat x secondC=false := by simpa [firstFailed] using owner
  have bad (l : Literal Board) (mem : l∈secondC) (yes : x l.1=l.2) : False := by
    have hit : sat x secondC=true := List.any_eq_true.mpr ⟨l,mem,by simp [yes]⟩
    rw [h.2] at hit
    contradiction
  have forced : x (3,3)=true := by
    cases e : x (3,3) with
    | true => rfl
    | false => exact (bad ((3,3),false) thirdBit e).elim
  obtain ⟨l,mem,lit⟩ := List.any_eq_true.mp h.1
  have eqn : x l.1=l.2 := by simpa using lit
  rcases difference l mem with same|rfl|rfl
  · exact (bad l same eqn).elim
  · exact eqn
  · exact (uniqueRow eqn forced).elim

theorem fullHeadingDenied (tail : List Board) :
    firstFailed obstruction=true ∧ owns obstruction ((0,2)::tail)=false :=
  ⟨fullMiss.1,by rfl⟩
end PEqualNP.Outside.L_meta_9471.StrictOwner
