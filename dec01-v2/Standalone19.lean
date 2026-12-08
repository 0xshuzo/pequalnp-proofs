import Std

namespace Graph19Certificate

def N : List (List Nat) := [[11,12],[2,13],[3,14],[15,16],[5,6],[6,7],[7,17],[8,9],[9,10],[0,10],[0,18],[1,2,12],[1,2],[2,3],[3,4],[4,5,16],[4,5],[7,8],[0,1]]
abbrev Dom := Nat → List Nat

def needs (v : Nat) : Bool := ((N[v]?).getD []).length < 3
def initial (v : Nat) : List Nat :=
  if needs v then (List.range 19).filter (fun w=>decide (w ≠ v ∧ w ∉ (N[v]?).getD [])) else [0]
def home (m v w : Nat) : Bool := m.testBit v == m.testBit w
def good (m v w : Nat) : Bool := ((N[v]?).getD []).any (home m v) || (needs v && home m v w)
def secure (d : Dom) (m ex : Nat) : Bool :=
  m.testBit 3 && !(m.testBit 8) &&
    (List.range 19).all (fun v=>v == ex || (d v).all (good m v))

def fits (f : Nat→Nat) (d : Dom) := ∀ (v : Nat), v < 19 → f v∈d v
def solves (f : Nat→Nat) (m : Nat) := m.testBit 3=true ∧ m.testBit 8=false ∧
  ∀ (v : Nat), v < 19 → good m v (f v)=true

def upd (d : Dom) (v : Nat) (a : List Nat) : Dom := fun j=>if j=v then a else d j
theorem updateFit {f : Nat→Nat} {d : Dom} (h : fits f d) (v : Nat) (a : List Nat)
    (one : v<19 → f v∈a) : fits f (upd d v a) := by
  intro j hj
  by_cases eq : j=v
  · subst j;simpa [upd] using one hj
  · simpa [upd,eq] using h j hj

theorem claim {f : Nat→Nat} {m ex : Nat} {d : Dom} (h : fits f d) (s : secure d m ex=true)
    (one : ex<19 → good m ex (f ex)=true) : solves f m := by
  have hs : (m.testBit 3=true ∧ m.testBit 8=false) ∧
      (List.range 19).all (fun v=>v == ex || (d v).all (good m v))=true := by
    simpa [secure,and_assoc] using s
  refine ⟨hs.1.1,hs.1.2,?_⟩
  intro v hv
  by_cases eq : v=ex
  · subst v;exact one hv
  · have ha := List.all_eq_true.mp hs.2 v (List.mem_range.mpr hv)
    have hb : (d v).all (good m v)=true := by simpa [eq] using ha
    exact List.all_eq_true.mp hb (f v) (h v hv)

abbrev Program := Array (Nat × Nat × Nat × Nat)
def word (p : Program) (i : Nat) := p[i]?.getD (3,0,0,0)

def visit (p : Program) : Nat → Nat → Dom → Bool
  | 0,_,_ => false
  | k+1,i,d =>
    let a := word p i
    let v := a.2.1
    let m := a.2.2.1
    if a.1=0 then secure d v 19
    else if a.1=1 then secure d m v && visit p k (i+1) (upd d v ((d v).filter (fun w=> !(good m v w))))
    else if a.1=2 then visit p k (i+1) (upd d v [m]) &&
      visit p k a.2.2.2 (upd d v ((d v).filter (fun w=>w != m)))
    else false

theorem visitSound (p : Program) (k i : Nat) (f : Nat→Nat) (d : Dom) (h : fits f d)
    (ok : visit p k i d=true) : ∃m,solves f m := by
  induction k generalizing i d with
  | zero => simp [visit] at ok
  | succ k ih =>
    let a := word p i
    let v := a.2.1
    let m := a.2.2.1
    change (if a.1=0 then secure d v 19 else if a.1=1 then
      secure d m v && visit p k (i+1) (upd d v ((d v).filter (fun w=> !(good m v w))))
      else if a.1=2 then visit p k (i+1) (upd d v [m]) &&
        visit p k a.2.2.2 (upd d v ((d v).filter (fun w=>w != m))) else false)=true at ok
    by_cases z : a.1=0
    · have s : secure d v 19=true := by simpa only [z,if_true] using ok
      exact ⟨v,claim h s (by omega)⟩
    by_cases t : a.1=1
    · have both : secure d m v=true ∧ visit p k (i+1) (upd d v ((d v).filter (fun w=> !(good m v w))))=true := by
        rw [if_neg z,if_pos t] at ok
        exact Bool.and_eq_true_iff.mp ok
      by_cases one : v<19 → good m v (f v)=true
      · exact ⟨m,claim h both.1 one⟩
      · apply ih _ _ (updateFit h v _ ?_) both.2
        intro hv
        apply List.mem_filter.mpr
        refine ⟨h v hv,?_⟩
        cases val : good m v (f v)
        · rfl
        · exact (one (fun _=>val)).elim
    by_cases b : a.1=2
    · have both : visit p k (i+1) (upd d v [m])=true ∧
          visit p k a.2.2.2 (upd d v ((d v).filter (fun w=>w != m)))=true := by
        rw [if_neg z,if_neg t,if_pos b] at ok
        exact Bool.and_eq_true_iff.mp ok
      by_cases eq : f v=m
      · exact ih _ _ (updateFit h v _ (fun _=>by simp [eq])) both.1
      · exact ih _ _ (updateFit h v _ (fun hv=>List.mem_filter.mpr ⟨h v hv,by simp [eq]⟩)) both.2
    · simp [z,t,b] at ok

set_option maxRecDepth 5000 in
private def witness : Program := #[
  (1,13,35501,0),
  (1,9,43690,0),
  (1,1,43693,0),
  (1,5,45098,0),
  (1,7,45226,0),
  (1,12,45737,0),
  (1,9,45738,0),
  (1,18,45739,0),
  (1,7,65704,0),
  (1,9,66216,0),
  (1,13,68269,0),
  (1,16,98312,0),
  (1,9,303786,0),
  (1,5,304170,0),
  (1,7,304298,0),
  (1,10,305835,0),
  (1,10,307883,0),
  (1,8,337578,0),
  (1,18,35499,0),
  (1,7,41134,0),
  (1,9,41646,0),
  (1,8,42666,0),
  (1,4,49180,0),
  (1,16,81932,0),
  (1,4,81948,0),
  (1,6,98408,0),
  (1,7,164008,0),
  (1,17,184412,0),
  (1,17,213084,0),
  (1,13,248061,0),
  (1,18,260351,0),
  (1,8,296616,0),
  (1,7,306347,0),
  (1,12,385278,0),
  (1,10,391423,0),
  (1,9,392447,0),
  (1,8,523903,0),
  (1,6,49756,0),
  (1,12,124158,0),
  (1,17,180828,0),
  (1,13,377084,0),
  (1,6,51293,0),
  (1,16,68109,0),
  (1,17,182365,0),
  (1,4,435306,0),
  (1,14,500858,0),
  (1,2,517242,0),
  (1,7,33000,0),
  (1,9,33512,0),
  (1,12,37609,0),
  (2,7,4,77),
  (1,14,98488,0),
  (2,8,3,73),
  (2,9,4,68),
  (2,12,4,63),
  (2,13,5,60),
  (1,16,68237,0),
  (1,14,32952,0),
  (1,4,182941,0),
  (0,337050,0,0),
  (1,17,245884,0),
  (1,14,435290,0),
  (0,468058,0,0),
  (1,2,86697,0),
  (1,4,320538,0),
  (1,5,49368,0),
  (1,13,51260,0),
  (0,182941,0,0),
  (1,2,82600,0),
  (1,4,320538,0),
  (1,5,49368,0),
  (1,13,51260,0),
  (0,182941,0,0),
  (1,4,327199,0),
  (1,5,327391,0),
  (1,13,51773,0),
  (0,182941,0,0),
  (1,2,82088,0),
  (1,4,320538,0),
  (1,5,49368,0),
  (1,13,51260,0),
  (0,182941,0,0)
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem pass : visit witness 82 0 initial=true := by decide

theorem certify (f : Nat→Nat) (h : fits f initial) : ∃m,solves f m := visitSound witness 82 0 f initial h pass

/-- Every legal choice of one extra target on each deficient row admits a
two-colouring which separates 3 from 8 and provides a same-colour outgoing
edge at every vertex. On the other two rows the dummy target is 0. -/
theorem separatingColor (f : Nat → Nat) (legal : fits f initial) :
    ∃ color : Nat → Bool, color 3 = true ∧ color 8 = false ∧
      ∀ (v : Nat), v < 19 →
        (∃ w, w ∈ (N[v]?).getD [] ∧ color v = color w) ∨
        (needs v = true ∧ color v = color (f v)) := by
  obtain ⟨m, h3, h8, wins⟩ := certify f legal
  refine ⟨m.testBit, h3, h8, ?_⟩
  intro v hv
  have hw : ((N[v]?).getD []).any (home m v) = true ∨
      (needs v = true ∧ home m v (f v) = true) := by
    simpa [good] using wins v hv
  rcases hw with old | ⟨deficient, same⟩
  · obtain ⟨w, edge, same⟩ := List.any_eq_true.mp old
    exact Or.inl ⟨w, edge, by simpa [home] using same⟩
  · exact Or.inr ⟨deficient, by simpa [home] using same⟩

end Graph19Certificate
