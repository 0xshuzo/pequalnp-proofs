import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9248.CornerPair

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


abbrev F : Set (Clause Board) := PHP 5 4 ∪ {{(((0,0) : Board),false)}}
def input0 := input ++ [[(((0,0) : Board),false)]]
theorem inF : ∀ c∈input0,c.toFinset∈F := by
  intro c mem
  rcases List.mem_append.mp mem with old|unit
  · exact Or.inl (input_sound c old)
  · obtain rfl := List.mem_singleton.mp unit
    exact Or.inr (by simp)

def decode (s : List (List Nat × List Nat)) : List (List (Literal Board) × List Nat) :=
  s.map (fun q => (q.1.map readLiteral,q.2))
def alone := decode [
  ([2, 13, 18],[25, 29, 30, 31, 45, 0, 35, 36, 2, 9, 12, 13, 37, 3, 20, 24, 4, 38]),
  ([10, 18, 20, 31],[37, 40, 42, 2, 6, 9, 1, 12, 13, 25, 0, 17, 18, 30, 31, 4, 44]),
  ([2, 24, 26, 30, 34],[3, 27, 30, 32, 34, 45, 0, 35, 36, 38, 4, 11, 1, 13, 2, 19]),
  ([2, 25, 34, 38],[7, 10, 12, 14, 4, 28, 0, 31, 33, 34, 35, 1, 19, 2, 20, 36]),
  ([4, 6, 24, 32, 36],[45, 0, 15, 16, 17, 18, 4, 41, 43, 44, 3, 30, 1, 9, 2, 32]),
  ([10, 12, 18, 25],[7, 10, 1, 12, 14, 35, 39, 2, 26, 0, 17, 18, 32, 33, 4, 40, 41]),
  ([2, 26, 39],[38, 41, 43, 44, 45, 0, 25, 26, 27, 3, 10, 1, 12, 2, 14, 19]),
  ([10, 12, 18, 33],[8, 11, 1, 13, 14, 35, 39, 2, 26, 0, 17, 18, 32, 3, 33, 40]),
  ([6, 24, 37],[28, 31, 33, 34, 45, 0, 15, 16, 17, 3, 18, 40, 1, 9, 2, 11, 42]),
  ([7, 10, 12, 18],[35, 1, 5, 9, 10, 11, 36, 2, 26, 32, 33, 37, 3, 17, 24, 4, 38])]
def hist := decode [
  ([2, 13, 18],[25, 29, 30, 31, 45, 0, 35, 36, 2, 9, 12, 13, 37, 3, 20, 24, 4, 38]),
  ([10, 18, 20, 31],[37, 40, 42, 2, 6, 9, 1, 12, 13, 25, 0, 17, 18, 30, 31, 4, 44]),
  ([2, 24, 26, 30, 34],[3, 27, 30, 32, 34, 45, 0, 35, 36, 38, 4, 11, 1, 13, 2, 19]),
  ([2, 25, 34, 38],[7, 10, 12, 14, 4, 28, 0, 31, 33, 34, 35, 1, 19, 2, 20, 36]),
  ([4, 6, 24, 32, 36],[45, 0, 15, 16, 17, 18, 4, 41, 43, 44, 3, 30, 1, 9, 2, 32]),
  ([10, 12, 18, 25],[7, 10, 1, 12, 14, 35, 39, 2, 26, 0, 17, 18, 32, 33, 4, 40, 41]),
  ([2, 26, 39],[38, 41, 43, 44, 45, 0, 25, 26, 27, 3, 10, 1, 12, 2, 14, 19]),
  ([10, 12, 18, 33],[8, 11, 1, 13, 14, 35, 39, 2, 26, 0, 17, 18, 32, 3, 33, 40]),
  ([6, 24, 37],[28, 31, 33, 34, 45, 0, 15, 16, 17, 3, 18, 40, 1, 9, 2, 11, 42]),
  ([7, 10, 12, 18],[35, 1, 5, 9, 10, 11, 36, 2, 26, 32, 33, 37, 3, 17, 24, 4, 38]),
  ([10, 13, 18],[25, 29, 30, 31, 45, 46, 17, 18, 47, 3, 10, 12, 2, 14, 4, 36, 39, 43]),
  ([10, 19],[16, 22, 23, 45, 52, 49, 48, 37, 0, 25, 26, 27, 28, 4, 11, 1, 13, 39, 40])]
def onHint := decode [
  ([10],[45, 57, 56, 51, 53, 55, 54, 50, 26, 27, 47, 3, 17, 24, 4, 41, 1, 9, 2, 43])]
def offHint := decode [
  ([11],[15, 19, 20, 21, 45, 46, 52, 49, 48, 37, 0, 26, 27, 28, 4, 11, 13, 2, 39, 42])]

def first : Clause Board := ([10, 13, 18].map readLiteral).toFinset
def second : Clause Board := ([10, 19].map readLiteral).toFinset
def old : List (Clause Board) := (alone.map (fun e => e.1.toFinset)).reverse
def point : Board := (1,1)
def runSteps (s : Bool) := hist ++ (if s then onHint else offHint)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem checkAll : alone.all (fun e => replay input0 e.1 e.2)=true := by decide +kernel

theorem raw : ∀ c∈old,IsRUP F c := by
  intro c m
  have mapped : c∈alone.map (fun e => e.1.toFinset) := by simpa [old] using m
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp mapped
  apply replay_sound input0 F _ inF e.2 e.1 _ (List.all_eq_true.mp checkAll e mem)
  intro l ml
  exact UPForces.hyp ⟨l,List.mem_toFinset.mpr ml,rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem checks : ∀ s, verify input0 (runSteps s)=true := by decide +kernel
theorem endEq : ∀ s,learned (runSteps s) [] = {(point,s)} :: second :: first :: old := by decide +kernel
theorem full (s : Bool) : IsRUPRun F ({(point,s)}::second::first::old) := by
  rw [←endEq s]
  exact verify_sound _ _ _ _ IsRUPRun.nil (fun d hd => Or.inl (inF d hd)) (checks s)

theorem physicalTwo : ∃ cs : List (Clause Board), ∃ a b : Clause Board, ∃ x : Board,
    cs.length=10 ∧ (∀ c∈cs,IsRUP F c) ∧ IsRUPRun F (b::a::cs) ∧
    ∀ s : Bool, IsRUP (F∪{d | d∈b::a::cs}) {(x,s)} := by
  refine ⟨old,first,second,point,by decide +kernel,raw,?_,?_⟩
  · cases full true with
    | learn prev _ => exact prev
  · intro s
    cases full s with
    | learn _ pay => exact pay
end PEqualNP.Outside.L_meta_9248.CornerPair
