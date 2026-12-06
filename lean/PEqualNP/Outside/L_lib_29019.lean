import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29019_aux

def base : List (List ℕ) := [[6, 7], [2, 4], [3, 5], [8, 9], [2, 3], [0, 1], [1, 2, 7], [1, 2], [0, 5, 9], [0, 5]]

inductive Node where
  | leaf : List ℕ → List ℕ → Node
  | branch : ℕ → List ℕ → List (ℕ × ℕ) → Node

inductive NDB where
  | empty : NDB
  | leaf : Node → NDB
  | branch : NDB → NDB → NDB

def ndbGet : ℕ → NDB → ℕ → Option Node
  | _, .empty, _ => none
  | 0, .leaf v, _ => some v
  | d + 1, .branch l r, n => if n % 2 = 0 then ndbGet d l (n / 2) else ndbGet d r (n / 2)
  | _, _, _ => none

def ndbSet : ℕ → NDB → ℕ → Node → NDB
  | 0, _, _, x => .leaf x
  | d + 1, .empty, n, x =>
      if n % 2 = 0 then .branch (ndbSet d .empty (n / 2) x) .empty
      else .branch .empty (ndbSet d .empty (n / 2) x)
  | d + 1, .leaf _, n, x =>
      if n % 2 = 0 then .branch (ndbSet d .empty (n / 2) x) .empty
      else .branch .empty (ndbSet d .empty (n / 2) x)
  | d + 1, .branch l r, n, x =>
      if n % 2 = 0 then .branch (ndbSet d l (n / 2) x) r
      else .branch l (ndbSet d r (n / 2) x)

def ndbOfList (d : ℕ) (t : NDB) (idx : ℕ) : List Node → NDB
  | [] => t
  | x :: rest => ndbOfList d (ndbSet d t idx x) (idx + 1) rest

def hasEdge (extra : List (ℕ × ℕ)) (v w : ℕ) : Bool :=
  (decide (v < 10) && (base.getD v []).any (· == w)) || extra.any (fun p => p.1 == v && p.2 == w)

theorem hasEdge_sound {M : List (List ℕ)} {extra : List (ℕ × ℕ)}
    (hb : ∀ v < 10, ∀ w ∈ base.getD v [], w ∈ M.getD v [])
    (he : ∀ v w, (v, w) ∈ extra → w ∈ M.getD v [])
    {v w : ℕ} (h : hasEdge extra v w = true) : w ∈ M.getD v [] := by
  unfold hasEdge at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with ⟨⟨hv, ⟨u, hu, heq⟩⟩⟩ | ⟨p, hp, hpeq⟩
  · have hwu : u = w := beq_iff_eq.mp heq
    subst hwu
    exact hb v hv u hu
  · simp only [beq_iff_eq] at hpeq
    rcases hpeq with ⟨rfl, rfl⟩
    exact he p.1 p.2 hp

def checkLeaf (extra : List (ℕ × ℕ)) (S T : List ℕ) : Bool :=
  S.any (· == 4) &&
  T.any (· == 9) &&
  S.all (fun v => !T.any (· == v)) &&
  S.all (fun v => S.any (fun w => hasEdge extra v w)) &&
  T.all (fun v => T.any (fun w => hasEdge extra v w))

theorem walk (M : List (List ℕ)) (S : List ℕ) (a : ℕ) (ha : a ∈ S)
    (hs : ∀ v ∈ S, ∃ w ∈ S, w ∈ M.getD v []) :
    ∃ p : ℕ → ℕ, p 0 = a ∧ (∀ i, p i ∈ S) ∧ (∀ i, p (i + 1) ∈ M.getD (p i) []) := by
  have step (v : {x : ℕ // x ∈ S}) : ∃ w : {x : ℕ // x ∈ S}, w.val ∈ M.getD v.val [] := by
    obtain ⟨w, hw, hEdge⟩ := hs v.val v.property
    exact ⟨⟨w, hw⟩, hEdge⟩
  let f : ℕ → {x : ℕ // x ∈ S} := Nat.rec ⟨a, ha⟩ (fun _ v => Classical.choose (step v))
  refine ⟨fun i => (f i).val, rfl, fun i => (f i).property, ?_⟩
  intro i
  exact Classical.choose_spec (step (f i))

theorem checkLeaf_sound {M : List (List ℕ)} {extra : List (ℕ × ℕ)}
    (hb : ∀ v < 10, ∀ w ∈ base.getD v [], w ∈ M.getD v [])
    (he : ∀ v w, (v, w) ∈ extra → w ∈ M.getD v [])
    {S T : List ℕ} (hc : checkLeaf extra S T = true) :
    ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 9 ∧
      (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  unfold checkLeaf at hc
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨a, ha, haEq⟩, ⟨b, hb0, hbEq⟩⟩, hdisj⟩, hs⟩, ht⟩
  have hs0 : 4 ∈ S := haEq ▸ ha
  have ht0 : 9 ∈ T := hbEq ▸ hb0
  have hS_step : ∀ v ∈ S, ∃ w ∈ S, w ∈ M.getD v [] := by
    intro v hv
    obtain ⟨w, hw, hwe⟩ := hs v hv
    exact ⟨w, hw, hasEdge_sound hb he hwe⟩
  have hT_step : ∀ v ∈ T, ∃ w ∈ T, w ∈ M.getD v [] := by
    intro v hv
    obtain ⟨w, hw, hwe⟩ := ht v hv
    exact ⟨w, hw, hasEdge_sound hb he hwe⟩
  obtain ⟨p, hp0, hpS, hpE⟩ := walk M S 4 hs0 hS_step
  obtain ⟨q, hq0, hqT, hqE⟩ := walk M T 9 ht0 hT_step
  refine ⟨p, q, hp0, hq0, fun i => ⟨hpE i, hqE i⟩, ?_⟩
  intro i j heq
  have hnot : (T.any (fun x => x == p i)) = false := hdisj (p i) (hpS i)
  have htrue : (T.any (fun x => x == p i)) = true :=
    List.any_eq_true.mpr ⟨p i, heq ▸ hqT j, beq_self_eq_true (p i)⟩
  rw [hnot] at htrue
  cases htrue

theorem extraNeighborGen (M : List (List ℕ)) (v : ℕ) (known : List ℕ)
    (hlen : known.length < 3) (hcard : 3 ≤ (M.getD v []).toFinset.card) :
    ∃ w, w ∈ M.getD v [] ∧ w ∉ known := by
  by_contra h
  have hsub : (M.getD v []).toFinset ⊆ known.toFinset := by
    intro w hw
    by_cases hk : w ∈ known
    · exact List.mem_toFinset.mpr hk
    · exact (h ⟨w, List.mem_toFinset.mp hw, hk⟩).elim
  have h1 : (M.getD v []).toFinset.card ≤ known.toFinset.card := Finset.card_le_card hsub
  have h2 : known.toFinset.card ≤ known.length := List.toFinset_card_le known
  omega

def findChild : List (ℕ × ℕ) → ℕ → Option ℕ
  | [], _ => none
  | (w, ci) :: rest, target => if w == target then some ci else findChild rest target

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def nd0 : List Node := [
  Node.leaf [1,2,3,4,5,8] [0,6,7,9],
  Node.leaf [1,2,4,5] [0,3,6,7,9],
  Node.leaf [0,3,4,6,7,8] [1,2,5,9],
  Node.leaf [1,3,4,5,8] [0,2,6,9],
  Node.leaf [1,2,4] [0,5,6,7,9],
  Node.leaf [2,4] [0,5,6,7,9],
  Node.leaf [2,4,6] [0,5,7,9],
  Node.leaf [1,3,4,5,8] [0,2,6,7,9],
  Node.leaf [2,3,4,5,8] [0,1,6,9],
  Node.leaf [2,3,4,5,6,8] [0,1,7,9],
  Node.leaf [2,3,4,5,7,8] [0,1,6,9],
  Node.leaf [0,2,3,4,6] [5,9],
  Node.branch 5 [0,1] [(2,8),(3,8),(4,8),(6,9),(7,10),(8,8),(9,11)],
  Node.leaf [0,2,4,6,8] [1,3,5,9],
  Node.leaf [0,2,3,4,6] [1,5,9],
  Node.leaf [0,2,3,4,7] [1,5,6,9],
  Node.leaf [0,2,3,4,6] [1,5,7,9],
  Node.leaf [0,2,3,4,6] [1,5,8,9],
  Node.branch 1 [2,4] [(0,12),(3,13),(5,14),(6,15),(7,16),(8,17),(9,14)],
  Node.leaf [1,2,3,4] [0,5,6,7,9],
  Node.leaf [2,3,4] [0,5,6,7,9],
  Node.leaf [1,3,4,5] [0,2,6,8,9],
  Node.leaf [2,3,4,6] [0,5,7,9],
  Node.leaf [1,3,4,7] [0,2,5,6,9],
  Node.branch 3 [8,9] [(0,18),(1,19),(2,20),(4,20),(5,21),(6,22),(7,23)],
  Node.branch 2 [3,5] [(0,3),(1,4),(4,5),(6,6),(7,7),(8,24),(9,3)],
  Node.leaf [1,2,4,5] [0,6,7,8,9],
  Node.branch 7 [1,2] [(0,0),(3,1),(4,2),(5,25),(6,0),(8,26),(9,0)]
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def allNodes : List Node := nd0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def ndb : NDB := ndbOfList 6 .empty 0 allNodes

set_option maxRecDepth 200000 in
def checkNode : ℕ → List (ℕ × ℕ) → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, extra, idx =>
      match ndbGet 6 ndb idx with
      | none => false
      | some (Node.leaf S T) => checkLeaf extra S T
      | some (Node.branch v known ch) =>
          decide (v < 10) &&
          decide (known.length < 3) &&
          (List.range 10).all (fun w =>
            w == v || known.any (· == w) ||
            match findChild ch w with
            | some ci => checkNode fuel ((v, w) :: extra) ci
            | none => false)

theorem checkNode_sound (M : List (List ℕ))
    (h : ∀ v : ℕ, v < 10 →
      (∀ w ∈ base.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧
      3 ≤ (M.getD v []).toFinset.card) :
    ∀ (fuel : ℕ) (extra : List (ℕ × ℕ)) (idx : ℕ),
      (∀ a b, (a, b) ∈ extra → b ∈ M.getD a []) →
      checkNode fuel extra idx = true →
      ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 9 ∧
        (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ hc; simp [checkNode] at hc
  | succ fuel ih =>
    intro extra idx he hc
    unfold checkNode at hc
    cases hnd : ndbGet 6 ndb idx with
    | none => simp [hnd] at hc
    | some nd =>
      rw [hnd] at hc
      cases nd with
      | leaf S T =>
        exact checkLeaf_sound (fun v hv => (h v hv).1) he hc
      | branch v known ch =>
        dsimp only at hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
          beq_iff_eq, List.any_eq_true] at hc
        rcases hc with ⟨⟨hv, hlen⟩, hall⟩
        obtain ⟨w, hwM, hwNotKnown⟩ := extraNeighborGen M v known hlen (h v hv).2.2
        obtain ⟨hwLt, hwNe⟩ := (h v hv).2.1 w hwM
        have hwRule := hall w (List.mem_range.mpr hwLt)
        rcases hwRule with (hweqv | ⟨k, hk, hkeq⟩) | hch
        · exact absurd hweqv hwNe
        · have : w ∈ known := hkeq ▸ hk
          exact absurd this hwNotKnown
        · cases hf : findChild ch w with
          | none => simp [hf] at hch
          | some ci =>
            simp [hf] at hch
            have he' : ∀ a b, (a, b) ∈ (v, w) :: extra → b ∈ M.getD a [] := by
              intro a b hab
              rcases List.mem_cons.mp hab with hEq | hTail
              · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
                exact hwM
              · exact he a b hTail
            exact ih ((v, w) :: extra) ci he' hch

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem hcert : checkNode 7 [] 27 = true := by decide +kernel

end PEqualNP.Outside.L_lib_29019_aux

theorem PEqualNP.Outside.L_lib_29019 : (let N : List (List ℕ) := [[6, 7], [2, 4], [3, 5], [8, 9], [2, 3], [0, 1], [1, 2, 7], [1, 2], [0, 5, 9], [0, 5]]
∀ M : List (List ℕ), M.length = 10 →
  (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_29019_aux.checkNode_sound M h 7 [] 27 (fun _ _ hx => by cases hx) PEqualNP.Outside.L_lib_29019_aux.hcert
